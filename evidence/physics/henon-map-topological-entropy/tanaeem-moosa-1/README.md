# Certified upper bound for the Hénon topological entropy: 0.46469 <= h <= 0.46495377

For the classical Hénon map $H(x, y) = (1 + y - \tfrac{7}{5}x^2, \tfrac{3}{10}x)$ on its set $K$ of bounded orbits, this certified program proves
$$
0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.46495377.
$$
The lower endpoint uses the published one-sided allowance (Newhouse, Berz, Grote and Makino, Contemp. Math. 469, 2008). The upper endpoint lowers the rigorous bound `0.46495406` of PR `#324848` by `2.9e-7` (and is far below `log 2 ≈ 0.69315`).

## Changes over PR `#324848`

1. **Part U standalone.** Uses the published lower bound `0.46469` so the entire runtime budget is dedicated to the certified upper bound (`Part U`).
2. **Finer fold subdivision (`DEPTH: 16 -> 22`, `TOL: 3e-6 -> 5e-7`) and wider core (`+0.004 -> +0.008`).**
   - Increases `core` states from `435` to `473` (`windows 4 10`: `488,607`, total refined states `1,386,577`, edges `2,363,213`), keeping `m + back + ahead = 35 <= 39`.
   - Cuts the critical-state count from `16,565` to `16,560` across `+42k` more refined states and drops the largest certified radius from `0.1775` to `0.1766`, lowering the exact spectral radius bound from `1.5919410424` to `1.5919405901` (`h <= 0.46495377`).
3. **Batched non-rigorous `search()`.**
   Accumulates newly detected critical states for up to `6` inner sweeps before re-running `choose_slopes()` and relaxes the non-rigorous search stopping tolerance from `1e-11` to `1e-9` (cutting outer rounds from `106` to `38` with zero change to `verify()` or `radius()`, both of which remain fully outward-rounded / exact integer checks).

## Proof structure (certified stage)

Unchanged from PR `#324848` (`magnusbjorklof`, Apache-2.0):
1. `graph()` builds the length-21 symbolic shift graph (`79,777` states, `127,037` edges) with outward-rounded IEEE double arithmetic (`up()`, `inv()`, `PAD`).
2. `refine()` lifts walks around the `2,793` fold centres (`back=3, ahead=8` on centres; `back=4, ahead=10` on the `473` core states meeting `CELL[:,1]` with margin `0.008`) and contracts every window via `window_box()` with `DEPTH=22, TOL=5e-7`, yielding `1,386,577` states and `2,363,213` edges.
3. `Certificate.verify()` runs `95` outward-rounded sweeps and confirms every hypothesis of the multiplicity lemma (`plain` and `critical` inequalities) on every state.
4. `radius()` certifies `rho(A) <= 1.5919405901428871` in exact Python integers via Collatz–Wielandt (`A x <= lam x`), and `mpmath.iv.log` (100-bit precision) certifies `h <= 0.46495377`.

## Verification & resource usage

- Local 1-CPU run (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0`, Python 3.12, `numpy==2.2.6`, `mpmath==1.3.0`, AMD Zen 2): `829.89 s` (`1.02x` baseline `Part U`'s `815.00 s`; est `~280–300 s` on the Docker runner where full `Part L + Part U` of PR `#324848` took `322 s`), peak RSS **`729.0 MB`** (limit `2048 MB`).
- Output: `{"interval": ["0.46469", "0.46495377"]}`.
- `tools/physics_evidence_check.py`: `OK: ready for its check`.

## Attribution (Apache-2.0)

Adapted under the [Apache-2.0 license](https://www.apache.org/licenses/LICENSE-2.0) from:
- `magnusbjorklof`, PR `#324848` (quadratic tail projection, directed-radius refinement, extreme-piece bisection, and standalone `Part U` verifier)
- `detochenko`, PR `#314132` (`78c1b61e9ff6461e9badff3855b653d2fc48e825`)
- `vladimir23904-afk`, PR `#307077` (`004b8da9`).
