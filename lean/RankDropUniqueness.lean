import Mathlib

/-!
# The mathematical core of the uniqueness certificates

`check_uniqueness_cert.py` (papers/study-2026-10-03) accepts a certificate when every wire is
determined by a sequence of steps.  This file proves, kernel-checked, the two facts those steps rest on:

* `block_triangular_unique`: if every block is solved by a square linear system whose matrix and
  right-hand side depend only on the conditioned wires and earlier blocks, with a unit determinant at
  every solution, then two solutions agreeing on the conditioned wires are equal (the block step of
  Proposition globalunique);
* `two_pow_recomp_unique`, `two_pow_recomp_unique_unit`: bits in `ZMod p` recombined at distinct powers
  of two, the weights summing below `p`, are determined by the sum, also with a nonzero unit factor
  (the bit step; the checker's shifted exponents are the unit factor `u * 2 ^ k_min`).

Which determinants are units at every solution is what the certificate's refutations establish.
-/

open scoped BigOperators

/-- The wires in the conditioned set or in a strictly earlier block. -/
def earlier {ι : Type*} (F : Set ι) {s : ℕ}
    (B : Fin s → Finset ι) (a : Fin s) : Set ι :=
  F ∪ ⋃ (b : Fin s) (_ : b < a), (B b : Set ι)

private theorem mulVec_injective_of_unit_det
    {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (hM : IsUnit M.det) :
    Function.Injective M.mulVec := by
  intro v w h
  have h' := congrArg (fun z : n → K => M⁻¹.mulVec z) h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM,
    Matrix.one_mulVec] using h'

/-- Solutions agreeing on the conditioned wires agree everywhere when each block
is uniquely solved by a linear system depending only on earlier wires. -/
theorem block_triangular_unique
    {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Set (ι → K)) (F : Set ι) (s : ℕ)
    (B : Fin s → Finset ι)
    (A : (a : Fin s) → (ι → K) → Matrix (B a) (B a) K)
    (c : (a : Fin s) → (ι → K) → (B a → K))
    (hcover : ∀ i, i ∈ F ∨ ∃ a, i ∈ B a)
    (hdep : ∀ a x y, (∀ i ∈ earlier F B a, x i = y i) →
      A a x = A a y ∧ c a x = c a y)
    (hsys : ∀ a x, x ∈ S →
      (A a x).mulVec (fun j : B a => x j) = c a x)
    (hdet : ∀ a x, x ∈ S → IsUnit (A a x).det) :
    ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ F, x i = y i) → x = y := by
  classical
  intro x hx y hy hF
  have hagree : ∀ n : ℕ, ∀ a : Fin s, a.val = n →
      ∀ i ∈ earlier F B a ∪ (B a : Set ι), x i = y i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      have hprev : ∀ i ∈ earlier F B a, x i = y i := by
        intro i hi
        rcases hi with hi | hi
        · exact hF i hi
        · rcases Set.mem_iUnion.mp hi with ⟨b, hb⟩
          rcases Set.mem_iUnion.mp hb with ⟨hba, hib⟩
          have hbn : b.val < n := by
            rw [← ha]
            exact hba
          exact ih b.val hbn b rfl i (Or.inr hib)
      obtain ⟨hA, hc⟩ := hdep a x y hprev
      have hvec :
          (A a x).mulVec (fun j : B a => x j) =
          (A a x).mulVec (fun j : B a => y j) := by
        rw [hsys a x hx, hA, hsys a y hy, hc]
      have hblock : (fun j : B a => x j) = (fun j : B a => y j) :=
        mulVec_injective_of_unit_det (A a x) (hdet a x hx) hvec
      intro i hi
      rcases hi with hi | hi
      · exact hprev i hi
      · exact congrFun hblock ⟨i, hi⟩
  funext i
  rcases hcover i with hi | ⟨a, hi⟩
  · exact hF i hi
  · exact hagree a.val a rfl i (Or.inr hi)

/-- Bits are uniquely determined by a recomposition at distinct powers of two
when the sum of all weights is smaller than the modulus. -/
theorem two_pow_recomp_unique
    {p : ℕ} [Fact p.Prime] {r : ℕ}
    (k : Fin r → ℕ) (hk : Function.Injective k)
    (hsum : ∑ i, 2 ^ (k i) < p)
    (b b' : Fin r → ZMod p)
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hb' : ∀ i, b' i = 0 ∨ b' i = 1)
    (heq : ∑ i, b i * 2 ^ (k i) = ∑ i, b' i * 2 ^ (k i)) :
    b = b' := by
  classical
  let t : Finset (Fin r) := Finset.univ.filter (fun i => b i = 1)
  let t' : Finset (Fin r) := Finset.univ.filter (fun i => b' i = 1)

  -- Summing over the support implements the natural-number lift of the bits.
  have hcast (d : Fin r → ZMod p) (hd : ∀ i, d i = 0 ∨ d i = 1) :
      ((∑ i ∈ Finset.univ.filter (fun i => d i = 1), 2 ^ (k i) : ℕ) :
        ZMod p) = ∑ i, d i * 2 ^ (k i) := by
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases hd i with hi | hi <;> simp [hi]
  have hbound (q : Finset (Fin r)) : (∑ i ∈ q, 2 ^ (k i)) < p := by
    apply lt_of_le_of_lt _ hsum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ q)
      (fun _ _ _ => Nat.zero_le _)
  have hmod :
      ((∑ i ∈ t, 2 ^ (k i) : ℕ) : ZMod p) =
      ((∑ i ∈ t', 2 ^ (k i) : ℕ) : ZMod p) :=
    (hcast b hb).trans (heq.trans (hcast b' hb').symm)
  have hnat : (∑ i ∈ t, 2 ^ (k i)) = ∑ i ∈ t', 2 ^ (k i) := by
    have h := congrArg ZMod.val hmod
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hbound t),
      Nat.mod_eq_of_lt (hbound t')] using h

  -- Distinct powers of two determine their finite set of exponents.
  have himage :
      (∑ j ∈ t.image k, 2 ^ j) = ∑ j ∈ t'.image k, 2 ^ j := by
    rw [Finset.sum_image (fun i _ j _ h => hk h),
      Finset.sum_image (fun i _ j _ h => hk h)]
    exact hnat
  have ht : t = t' :=
    Finset.image_injective hk (Finset.geomSum_injective (by decide : 2 ≤ 2) himage)
  funext i
  have hiff : b i = 1 ↔ b' i = 1 := by
    have h := Finset.ext_iff.mp ht i
    simpa only [t, t', Finset.mem_filter, Finset.mem_univ, true_and] using h
  by_cases hi : b i = 1
  · exact hi.trans (hiff.mp hi).symm
  · have hi' : b' i ≠ 1 := fun h => hi (hiff.mpr h)
    exact ((hb i).resolve_right hi).trans ((hb' i).resolve_right hi').symm

/-- Multiplying every recomposition weight by the same nonzero field element
preserves uniqueness of the bits. -/
theorem two_pow_recomp_unique_unit
    {p : ℕ} [Fact p.Prime] {r : ℕ}
    (k : Fin r → ℕ) (hk : Function.Injective k)
    (hsum : ∑ i, 2 ^ (k i) < p)
    (u : ZMod p) (hu : u ≠ 0)
    (b b' : Fin r → ZMod p)
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hb' : ∀ i, b' i = 0 ∨ b' i = 1)
    (heq : ∑ i, u * 2 ^ (k i) * b i =
      ∑ i, u * 2 ^ (k i) * b' i) :
    b = b' := by
  apply two_pow_recomp_unique k hk hsum b b' hb hb'
  apply mul_left_cancel₀ hu
  simpa only [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using heq
