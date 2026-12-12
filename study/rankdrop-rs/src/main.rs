//! rankdrop: the scale-critical core of rank_drop_locus.py.
//!
//! Input: an export in analyze.py's format (prime, values = one witness h, fixed, targets, rows with
//! terms {wire, coefficient}; wire -1 is the constant). Output (JSON on stdout):
//!   * rank and nullity of the augmented Jacobian M(h) = [E_F; J(h)], by exact sparse elimination in
//!     row order with smallest-index pivots (fixed rows first), and the rows independent at h;
//!   * when M(h) has full column rank: a Hopcroft-Karp perfect matching of the support pattern of the
//!     selected rows, the strongly connected components of the column digraph in dependency order
//!     (Tarjan, iterative), and for every block of size at most 8 its determinant as a polynomial;
//!     the non-constant determinants are the degeneracy conditions.
//! The cone solving and completion stay in Python; this binary replaces the parts whose cost grows
//! with the circuit.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

type Form = (BigUint, Vec<(usize, BigUint)>); // constant, (wire, coefficient)

struct Rel {
    p: BigUint,
    n: usize,
    h: Vec<BigUint>,
    fixed: Vec<usize>,
    rows: Vec<[Form; 3]>,
}

fn md(x: &BigUint, p: &BigUint) -> BigUint {
    x % p
}

fn parse_big(v: &serde_json::Value) -> BigUint {
    match v {
        serde_json::Value::String(s) => s.parse::<BigUint>().expect("big integer"),
        serde_json::Value::Number(n) => BigUint::from(n.as_u64().expect("u64")),
        _ => panic!("bad number"),
    }
}

fn load(path: &str) -> Rel {
    let raw = std::fs::read_to_string(path).expect("read export");
    let v: serde_json::Value = serde_json::from_str(&raw).expect("json");
    let p = parse_big(&v["prime"]);
    let h: Vec<BigUint> = v["values"].as_array().unwrap().iter().map(|x| md(&parse_big(x), &p)).collect();
    let n = h.len();
    let fixed: Vec<usize> = v["fixed"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap() as usize).collect();
    let mut rows = Vec::new();
    for r in v["rows"].as_array().unwrap() {
        let mut forms: Vec<Form> = Vec::with_capacity(3);
        for key in ["l", "r", "o"] {
            let mut c0 = BigUint::zero();
            let mut acc: BTreeMap<usize, BigUint> = BTreeMap::new();
            for t in r[key].as_array().unwrap() {
                let w = t["wire"].as_i64().unwrap();
                let c = md(&parse_big(&t["coefficient"]), &p);
                if w < 0 {
                    c0 = (c0 + c) % &p;
                } else {
                    let e = acc.entry(w as usize).or_insert_with(BigUint::zero);
                    *e = (&*e + c) % &p;
                }
            }
            let terms: Vec<(usize, BigUint)> = acc.into_iter().filter(|(_, c)| !c.is_zero()).collect();
            forms.push((c0, terms));
        }
        let o = forms.pop().unwrap();
        let rr = forms.pop().unwrap();
        let l = forms.pop().unwrap();
        rows.push([l, rr, o]);
    }
    Rel { p, n, h, fixed, rows }
}

fn eval(f: &Form, h: &[BigUint], p: &BigUint) -> BigUint {
    let mut s = f.0.clone();
    for (w, c) in &f.1 {
        s = (s + c * &h[*w]) % p;
    }
    s
}

fn neg(x: &BigUint, p: &BigUint) -> BigUint {
    if x.is_zero() { BigUint::zero() } else { p - x }
}

fn inv(x: &BigUint, p: &BigUint) -> BigUint {
    x.modinv(p).expect("nonzero element of a prime field")
}

/// Numeric Jacobian row of constraint i at h: d(L R - O)/dx_j = L_j R(h) + R_j L(h) - O_j.
fn jac_row(row: &[Form; 3], h: &[BigUint], p: &BigUint) -> HashMap<usize, BigUint> {
    let lv = eval(&row[0], h, p);
    let rv = eval(&row[1], h, p);
    let mut out: HashMap<usize, BigUint> = HashMap::new();
    for (w, c) in &row[0].1 {
        let e = out.entry(*w).or_insert_with(BigUint::zero);
        *e = (&*e + c * &rv) % p;
    }
    for (w, c) in &row[1].1 {
        let e = out.entry(*w).or_insert_with(BigUint::zero);
        *e = (&*e + c * &lv) % p;
    }
    for (w, c) in &row[2].1 {
        let e = out.entry(*w).or_insert_with(BigUint::zero);
        *e = (&*e + neg(c, p)) % p;
    }
    out.retain(|_, c| !c.is_zero());
    out
}

/// Elimination in row order (fixed rows, then constraints), smallest-index pivots. Returns the rank
/// and the indices (in the augmented order) of the rows that contribute pivots.
fn independent_rows(rel: &Rel) -> (usize, Vec<usize>) {
    let p = &rel.p;
    let mut pivots: HashMap<usize, HashMap<usize, BigUint>> = HashMap::new();
    let mut keep = Vec::new();
    let nfix = rel.fixed.len();
    let total = nfix + rel.rows.len();
    for idx in 0..total {
        let mut row: HashMap<usize, BigUint> = if idx < nfix {
            let mut m = HashMap::new();
            m.insert(rel.fixed[idx], BigUint::one());
            m
        } else {
            jac_row(&rel.rows[idx - nfix], &rel.h, p)
        };
        loop {
            let j = match row.keys().min() {
                Some(j) => *j,
                None => break,
            };
            if let Some(piv) = pivots.get(&j) {
                let f = row[&j].clone();
                for (k, c) in piv {
                    let old = row.get(k).cloned().unwrap_or_else(BigUint::zero);
                    let v = (old + neg(&((&f * c) % p), p)) % p;
                    if v.is_zero() { row.remove(k); } else { row.insert(*k, v); }
                }
            } else {
                let iv = inv(&row[&j], p);
                let normalized: HashMap<usize, BigUint> = row.into_iter().map(|(k, c)| (k, (c * &iv) % p)).collect();
                pivots.insert(j, normalized);
                keep.push(idx);
                break;
            }
        }
        if keep.len() == rel.n { break; }
    }
    (pivots.len(), keep)
}

fn support(rel: &Rel, idx: usize) -> Vec<usize> {
    let nfix = rel.fixed.len();
    if idx < nfix { return vec![rel.fixed[idx]]; }
    let r = &rel.rows[idx - nfix];
    let mut s: Vec<usize> = r.iter().flat_map(|f| f.1.iter().map(|(w, _)| *w)).collect();
    s.sort_unstable();
    s.dedup();
    s
}

/// Hopcroft-Karp on rows (left) x columns (right), iterative. Returns column -> row or None.
fn matching(adj: &[Vec<usize>], ncols: usize) -> Option<Vec<usize>> {
    let nrows = adj.len();
    const NIL: usize = usize::MAX;
    let mut match_r = vec![NIL; nrows];
    let mut match_c = vec![NIL; ncols];
    let mut dist = vec![0usize; nrows];
    loop {
        // BFS from free rows
        let mut queue = std::collections::VecDeque::new();
        for r in 0..nrows {
            if match_r[r] == NIL { dist[r] = 0; queue.push_back(r); } else { dist[r] = usize::MAX; }
        }
        let mut found = false;
        while let Some(r) = queue.pop_front() {
            for &c in &adj[r] {
                let r2 = match_c[c];
                if r2 == NIL { found = true; } else if dist[r2] == usize::MAX {
                    dist[r2] = dist[r] + 1;
                    queue.push_back(r2);
                }
            }
        }
        if !found { break; }
        // iterative DFS augmenting along layered graph
        let mut it = vec![0usize; nrows];
        for start in 0..nrows {
            if match_r[start] != NIL { continue; }
            let mut stack: Vec<usize> = vec![start];
            let mut path_cols: Vec<usize> = Vec::new();
            let mut done = false;
            while let Some(&r) = stack.last() {
                if done { break; }
                if it[r] < adj[r].len() {
                    let c = adj[r][it[r]];
                    it[r] += 1;
                    let r2 = match_c[c];
                    if r2 == NIL {
                        path_cols.push(c);
                        done = true;
                    } else if dist[r2] == dist[r] + 1 {
                        path_cols.push(c);
                        stack.push(r2);
                    }
                } else {
                    dist[r] = usize::MAX;
                    stack.pop();
                    path_cols.pop();
                }
            }
            if done {
                for (r, c) in stack.iter().zip(path_cols.iter()) {
                    match_r[*r] = *c;
                    match_c[*c] = *r;
                }
            }
        }
    }
    if match_c.iter().any(|&r| r == NIL) { None } else { Some(match_c) }
}

/// Tarjan's strongly connected components, iterative; components come out with every edge pointing
/// to the same or an earlier component (dependency order for edges "j depends on k").
fn tarjan(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    const UNV: usize = usize::MAX;
    let mut index = vec![UNV; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut st: Vec<usize> = Vec::new();
    let mut comps = Vec::new();
    let mut counter = 0usize;
    for root in 0..n {
        if index[root] != UNV { continue; }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = counter; low[root] = counter; counter += 1;
        st.push(root); on[root] = true;
        while let Some(&mut (v, ref mut i)) = call.last_mut() {
            if *i < adj[v].len() {
                let w = adj[v][*i];
                *i += 1;
                if index[w] == UNV {
                    index[w] = counter; low[w] = counter; counter += 1;
                    st.push(w); on[w] = true;
                    call.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() { low[u] = low[u].min(low[v]); }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    loop {
                        let w = st.pop().unwrap();
                        on[w] = false;
                        comp.push(w);
                        if w == v { break; }
                    }
                    comp.sort_unstable();
                    comps.push(comp);
                }
            }
        }
    }
    comps
}

// polynomials: monomial (sorted wire list) -> coefficient
type Poly = BTreeMap<Vec<usize>, BigUint>;

fn padd(a: &Poly, b: &Poly, p: &BigUint) -> Poly {
    let mut out = a.clone();
    for (m, c) in b {
        let e = out.entry(m.clone()).or_insert_with(BigUint::zero);
        *e = (&*e + c) % p;
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn pmul(a: &Poly, b: &Poly, p: &BigUint) -> Poly {
    let mut out: Poly = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let mut m: Vec<usize> = m1.iter().chain(m2.iter()).cloned().collect();
            m.sort_unstable();
            let e = out.entry(m).or_insert_with(BigUint::zero);
            *e = (&*e + c1 * c2) % p;
        }
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn pscale(a: &Poly, s: &BigUint, p: &BigUint) -> Poly {
    let mut out: Poly = a.iter().map(|(m, c)| (m.clone(), (c * s) % p)).collect();
    out.retain(|_, c| !c.is_zero());
    out
}

fn form_poly(f: &Form) -> Poly {
    let mut out: Poly = BTreeMap::new();
    if !f.0.is_zero() { out.insert(vec![], f.0.clone()); }
    for (w, c) in &f.1 { out.insert(vec![*w], c.clone()); }
    out
}

fn entry(rel: &Rel, idx: usize, j: usize) -> Poly {
    let nfix = rel.fixed.len();
    let p = &rel.p;
    if idx < nfix {
        let mut out = BTreeMap::new();
        if rel.fixed[idx] == j { out.insert(vec![], BigUint::one()); }
        return out;
    }
    let r = &rel.rows[idx - nfix];
    let coef = |f: &Form| f.1.iter().find(|(w, _)| *w == j).map(|(_, c)| c.clone());
    let mut e: Poly = BTreeMap::new();
    if let Some(c) = coef(&r[0]) { e = padd(&e, &pscale(&form_poly(&r[1]), &c, p), p); }
    if let Some(c) = coef(&r[1]) { e = padd(&e, &pscale(&form_poly(&r[0]), &c, p), p); }
    if let Some(c) = coef(&r[2]) {
        let mut t = BTreeMap::new();
        t.insert(vec![], neg(&c, p));
        e = padd(&e, &t, p);
    }
    e
}

fn pdet(m: &[Vec<Poly>], p: &BigUint) -> Poly {
    let n = m.len();
    if n == 1 { return m[0][0].clone(); }
    let mut out: Poly = BTreeMap::new();
    for j in 0..n {
        if m[0][j].is_empty() { continue; }
        let minor: Vec<Vec<Poly>> = m[1..].iter().map(|r| {
            r.iter().enumerate().filter(|(k, _)| *k != j).map(|(_, x)| x.clone()).collect()
        }).collect();
        let mut t = pmul(&m[0][j], &pdet(&minor, p), p);
        if j % 2 == 1 { t = pscale(&t, &(p - BigUint::one()), p); }
        out = padd(&out, &t, p);
    }
    out
}

/// The global-uniqueness fixpoint of Proposition globalunique (rank_drop_locus.global_uniqueness):
/// a block joins the determined set when its matched rows use only determined wires and its own,
/// are linear in its own wires, and its determinant is constant (non-constant determinants are not
/// accepted here: their conditions need the cone solver); bit blocks b(b-1) = 0 join through a linear
/// row that recombines them at distinct powers of two (sum below p) from determined wires.
fn fold_one(f: &Form, one: Option<usize>, p: &BigUint) -> Form {
    match one {
        None => f.clone(),
        Some(o) => {
            let mut c0 = f.0.clone();
            let mut terms = Vec::new();
            for (w, c) in &f.1 {
                if *w == o { c0 = (c0 + c) % p; } else { terms.push((*w, c.clone())); }
            }
            (c0, terms)
        }
    }
}

fn uniqueness(rel: &Rel, blocks: &[Vec<usize>], col_row: &[usize], nonconst: &std::collections::HashSet<usize>)
              -> (bool, usize, usize) {
    let p = &rel.p;
    let n = rel.n;
    let nfix = rel.fixed.len();
    let one = if rel.fixed.contains(&0) && rel.h[0].is_one() { Some(0usize) } else { None };
    let mut det = vec![false; n];
    for &f in &rel.fixed { det[f] = true; }
    let mut is_bit = vec![false; n];
    // classify blocks
    struct B { cols: Vec<usize>, rows: Vec<usize>, ok: bool, bit: bool }
    let mut bl: Vec<B> = Vec::new();
    for (bi, b) in blocks.iter().enumerate() {
        if b.iter().all(|c| det[*c] && rel.fixed.contains(c)) { continue; }
        let rows: Vec<usize> = b.iter().map(|c| col_row[*c]).collect();
        let own: std::collections::HashSet<usize> = b.iter().cloned().collect();
        let mut lin = true;
        for &ri in &rows {
            if ri < nfix { continue; }
            let r = &rel.rows[ri - nfix];
            let lh = r[0].1.iter().any(|(w, _)| own.contains(w));
            let rh = r[1].1.iter().any(|(w, _)| own.contains(w));
            if lh && rh { lin = false; }
        }
        let ok = lin && !nonconst.contains(&bi);
        let mut bit = false;
        if b.len() == 1 && rows[0] >= nfix {
            let j = b[0];
            let r = &rel.rows[rows[0] - nfix];
            let (l, rr, o) = (fold_one(&r[0], one, p), fold_one(&r[1], one, p), fold_one(&r[2], one, p));
            if o.1.is_empty() && o.0.is_zero() && l.1.len() == 1 && rr.1.len() == 1 && l.1[0].0 == j && rr.1[0].0 == j {
                let root = |f: &Form| (neg(&f.0, p) * inv(&f.1[0].1, p)) % p;
                let mut roots = vec![root(&l), root(&rr)];
                roots.sort();
                bit = roots == vec![BigUint::zero(), BigUint::one()];
            }
        }
        if bit { is_bit[b[0]] = true; }
        bl.push(B { cols: b.clone(), rows, ok, bit });
    }
    // recomposition rows over bits
    let mut recomp: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    for r in &rel.rows {
        let (l, rr, o) = (fold_one(&r[0], one, p), fold_one(&r[1], one, p), fold_one(&r[2], one, p));
        if !l.1.is_empty() && !rr.1.is_empty() { continue; }
        let (side, fac) = if !l.1.is_empty() { (&l, &rr.0) } else { (&rr, &l.0) };
        let mut lin: BTreeMap<usize, BigUint> = BTreeMap::new();
        for (w, c) in &side.1 { let e = lin.entry(*w).or_insert_with(BigUint::zero); *e = (&*e + c * fac) % p; }
        for (w, c) in &o.1 { let e = lin.entry(*w).or_insert_with(BigUint::zero); *e = (&*e + neg(c, p)) % p; }
        lin.retain(|_, c| !c.is_zero());
        let bs: Vec<usize> = lin.keys().filter(|w| is_bit[**w]).cloned().collect();
        if bs.is_empty() { continue; }
        let others: Vec<usize> = lin.keys().filter(|w| !is_bit[**w]).cloned().collect();
        let mut good = false;
        for &base in &bs {
            let iu = inv(&lin[&base], p);
            let mut ks = Vec::new();
            let mut fine = true;
            for w in &bs {
                let q = (&lin[w] * &iu) % p;
                let k = q.bits().saturating_sub(1);
                if q != (BigUint::one() << k) { fine = false; break; }
                ks.push(k);
            }
            if !fine { continue; }
            let mut sorted = ks.clone(); sorted.sort(); sorted.dedup();
            if sorted.len() != ks.len() { continue; }
            let kmin = *ks.iter().min().unwrap();
            let sum: BigUint = ks.iter().map(|k| BigUint::one() << (k - kmin)).sum();
            if &sum < p { good = true; break; }
        }
        if good { recomp.push((bs, others)); }
    }
    let support_ok = |rows: &[usize], own: &std::collections::HashSet<usize>, det: &[bool]| -> bool {
        rows.iter().all(|&ri| {
            if ri < nfix { return true; }
            rel.rows[ri - nfix].iter().all(|f| f.1.iter().all(|(w, _)| det[*w] || own.contains(w) || Some(*w) == one))
        })
    };
    let mut progress = true;
    while progress {
        progress = false;
        for b in &bl {
            if b.bit || !b.ok || b.cols.iter().all(|c| det[*c]) { continue; }
            let own: std::collections::HashSet<usize> = b.cols.iter().cloned().collect();
            if support_ok(&b.rows, &own, &det) {
                for &c in &b.cols { det[c] = true; }
                progress = true;
            }
        }
        for (bs, others) in &recomp {
            if bs.iter().all(|w| det[*w]) { continue; }
            if others.iter().all(|w| det[*w] || Some(*w) == one) {
                for &w in bs { det[w] = true; }
                progress = true;
            }
        }
    }
    let undetermined = (0..n).filter(|w| !det[*w] && Some(*w) != one).count();
    (undetermined == 0, undetermined, is_bit.iter().filter(|x| **x).count())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = &args[1];
    let max_block: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(8);
    let t0 = Instant::now();
    let rel = load(path);
    let t_load = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let (rank, sel) = independent_rows(&rel);
    let t_rank = t1.elapsed().as_secs_f64();
    let n = rel.n;
    let mut out = serde_json::json!({
        "rows": rel.rows.len(), "wires": n, "fixed": rel.fixed.len(),
        "square": rel.rows.len() + rel.fixed.len() == n, "rank": rank, "nullity": n - rank,
        "seconds": {"load": t_load, "rank": t_rank}
    });
    if rank < n {
        out["status"] = serde_json::json!("rank-deficient-at-witness");
        println!("{}", out);
        return;
    }
    let t2 = Instant::now();
    let adj: Vec<Vec<usize>> = sel.iter().map(|&i| support(&rel, i)).collect();
    let col_row_local = matching(&adj, n).expect("perfect matching (det P(h) != 0 implies one)");
    let col_row: Vec<usize> = col_row_local.iter().map(|&r| sel[r]).collect();
    let dadj: Vec<Vec<usize>> = (0..n).map(|j| {
        support(&rel, col_row[j]).into_iter().filter(|&k| k != j).collect()
    }).collect();
    let blocks = tarjan(&dadj);
    let t_dm = t2.elapsed().as_secs_f64();
    let t3 = Instant::now();
    let mut hist: BTreeMap<usize, usize> = BTreeMap::new();
    let mut conds = Vec::new();
    let mut too_large = 0usize;
    for b in &blocks {
        *hist.entry(b.len()).or_insert(0) += 1;
        if b.len() > max_block {
            too_large += 1;
            conds.push(serde_json::json!({"columns": b, "rows": b.iter().map(|c| col_row[*c]).collect::<Vec<_>>(), "status": "block-too-large"}));
            continue;
        }
        let m: Vec<Vec<Poly>> = b.iter().map(|&c| b.iter().map(|&k| entry(&rel, col_row[c], k)).collect()).collect();
        let d = pdet(&m, &rel.p);
        if d.keys().all(|mono| mono.is_empty()) { continue; }
        let det: Vec<serde_json::Value> = d.iter().map(|(mono, c)| serde_json::json!([mono, c.to_string()])).collect();
        conds.push(serde_json::json!({"columns": b, "rows": b.iter().map(|c| col_row[*c]).collect::<Vec<_>>(), "det": det}));
    }
    let t_det = t3.elapsed().as_secs_f64();
    let nonconst: std::collections::HashSet<usize> = blocks.iter().enumerate()
        .filter(|(_, b)| conds.iter().any(|c| c["columns"].as_array().map(|a| a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.as_u64() == Some(*y as u64))).unwrap_or(false)))
        .map(|(i, _)| i).collect();
    let t4 = Instant::now();
    let (proved, undetermined, nbits) = uniqueness(&rel, &blocks, &col_row, &nonconst);
    out["seconds"]["uniqueness"] = serde_json::json!(t4.elapsed().as_secs_f64());
    out["global_uniqueness"] = serde_json::json!({"proved_without_conditions": proved, "undetermined": undetermined, "bits": nbits});
    out["status"] = serde_json::json!("full-rank");
    out["block_size_histogram"] = serde_json::json!(hist);
    out["nonconstant_blocks"] = serde_json::json!(conds.len() - too_large);
    out["blocks_too_large"] = serde_json::json!(too_large);
    out["seconds"]["dm"] = serde_json::json!(t_dm);
    out["seconds"]["det"] = serde_json::json!(t_det);
    out["block_order"] = serde_json::json!(blocks);
    out["col_row"] = serde_json::json!(col_row);
    out["conditions"] = serde_json::json!(conds);
    println!("{}", out);
}
