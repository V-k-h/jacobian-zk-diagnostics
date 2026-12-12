"""Analyse the GHSA-3mvx-pp85-pm65 advisory exports (items 2, 3, 7, 9) and check the witness pairs.

Usage: advisory_sweep.py <exporter-advisory-bls12377 exports> <exporter-advisory-v015 exports>
                         [<exporter-advisory-v0162 exports>]
The optional third directory holds the patched controls (gnark v0.16.2, items 3, 7 and 9); the
cases whose forging override the patched relation rejects have no export, and the rejection is
recorded in results/advisory-gadgets.log. Writes results/advisory-sweep.json. Every export is re-verified against all of its constraints by
analyze.analyze before any linear algebra.
"""
import json
import sys
from pathlib import Path

import analyze

KEEP = ['name', 'sha256', 'constraints', 'wires', 'rank', 'nullity', 'all_free_coordinates',
        'projected_target_dimension', 'moving_targets', 'line_vectors_checked', 'line_vectors_passed',
        'line_confirmed_targets', 'rank_seconds']


def pair(a_path, b_path):
    """Two assignments of one compiled system: equal on the conditioned wires, compared on targets."""
    a, b = json.loads(Path(a_path).read_text()), json.loads(Path(b_path).read_text())
    assert a['rows'] == b['rows'] and a['fixed'] == b['fixed'] and a['targets'] == b['targets']
    same_fixed = all(a['values'][j] == b['values'][j] for j in a['fixed'])
    differ_t = [j for j in a['targets'] if a['values'][j] != b['values'][j]]
    differ_all = sum(x != y for x, y in zip(a['values'], b['values']))
    return {'first': a['name'], 'second': b['name'], 'conditioned_equal': same_fixed,
            'targets': len(a['targets']), 'targets_differing': len(differ_t), 'wires_differing': differ_all}


def main():
    bls, v015 = Path(sys.argv[1]), Path(sys.argv[2])
    cases = [bls / 'item9-honest.json', bls / 'item9-div00-one.json',
             bls / 'item7-valid-honest.json', bls / 'item7-valid-zero.json', bls / 'item7-invalid-zero.json',
             v015 / 'item2-valid-honest.json', v015 / 'item2-invalid-forged.json',
             v015 / 'item3-honest.json', v015 / 'item3-forged.json']
    patched = Path(sys.argv[3]) if len(sys.argv) > 3 else None
    if patched:
        cases += [patched / 'item9-patched-honest.json', patched / 'item9-patched-div00-one.json',
                  patched / 'item7-patched-valid-honest.json', patched / 'item3-patched-honest.json']
    out = {'advisory': 'GHSA-3mvx-pp85-pm65', 'analyses': [], 'pairs': []}
    for c in cases:
        d = analyze.analyze(str(c))
        r = {k: d[k] for k in KEEP}
        r['moving_targets'] = len(r['moving_targets'])
        out['analyses'].append(r)
        print(r['name'], {k: r[k] for k in ('constraints', 'nullity', 'all_free_coordinates',
                                             'projected_target_dimension', 'line_vectors_passed')})
    pairs = [(bls / 'item9-honest.json', bls / 'item9-div00-one.json'),
             (v015 / 'item3-honest.json', v015 / 'item3-forged.json')]
    if patched:
        pairs.append((patched / 'item9-patched-honest.json', patched / 'item9-patched-div00-one.json'))
    for a, b in pairs:
        p = pair(a, b)
        out['pairs'].append(p)
        print('pair', p)
    Path('results').mkdir(exist_ok=True)
    Path('results/advisory-sweep.json').write_text(json.dumps(out, indent=1) + '\n')


if __name__ == '__main__':
    main()
