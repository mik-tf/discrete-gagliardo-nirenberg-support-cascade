# Sharp Discrete L-infinity-L1-H1 Gagliardo-Nirenberg Inequality and Homogeneous Additive Support-Switching Cascade

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25837475](https://doi.org/10.5281/zenodo.25837475))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837475.svg)](https://doi.org/10.5281/zenodo.25837475)

On the finite lattice `{0, 1, ..., N}` (`N >= 1`) with left Dirichlet condition `u_0 = 0`, this research paper establishes exact sharp constants (and unique extremizers throughout the additive cascade and at generic multiplicative exponents outside coexistence jumps) for the scale-invariant additive inequality `||u||_inf^2 <= C_N^{add}(lambda) (E(u) + lambda ||u||_inf ||u||_1)` and the multiplicative discrete Gagliardo-Nirenberg inequality `||u||_inf^2 <= C_N(beta) ||u||_1^beta E(u)^(1 - beta/2)` (`beta in (0, 2)`).

## Main results

- **Homogeneous additive support-switching cascade.** For every `lambda >= 0`, the sharp constant is an exact rational function determined by the active support integer `s in {1, ..., N}` with `lambda in [lambda_s, lambda_{s-1})` (`lambda_s = 4/(s(s+1))` for `1 <= s <= N - 1`, `lambda_N = 0`, `lambda_0 = +inf`). The unique extremizer (up to nonzero scaling) is a compactly supported discrete free-boundary parabola on `{N - s + 1, ..., N}` whose profile varies continuously across `lambda_s` while `s` steps down from `N` to `1`.
- **Full-support versus lattice-freezing dichotomy.** For `0 < beta <= 2/3` (`N >= 2`), full support `s = N` is strictly forced and `C_N(2/3)` converges from below to the half-line Nagy constant `(9/4)^(2/3) = (3/2)^(4/3)`. For `beta > 2/3`, the discrete lattice stabilizes the optimal value at an `N`-independent support bound `s_0(beta)` (allowing isolated first-order coexistence jumps such as `beta_{3,2} ~ 0.8989275`).
- **Universal beta = 1 inequality.** For every `N >= 2`, `625 ||u||_inf^4 <= 640 ||u||_1^2 E(u)` (`C_N(1) = 8 sqrt(10) / 25`), uniquely attained up to scaling by `(0, ..., 0, 1/4, 1)`.
- **Kronecker-delta collapse.** Above `beta_1 ~ 1.028016306521174`, the optimal profile collapses to the single-site Kronecker delta with `C_N(beta) = 1`.

Finite one-dimensional chains with `u_0 = 0` and unnormalized norms define the scope of this work; higher-dimensional lattices, periodic boundary conditions, and higher-order difference seminorms lie outside its scope.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-gagliardo-nirenberg-support-cascade.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with `Challenge.lean` audit boundary |
| `code/` | zero-libm C99 certifier, 50-digit Python verifier, and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of the checks, C99 parity, Lean build, and file checksums |
| `PROVENANCE.md` | how the paper was made, unformalized-prose inventory, and priority audit |

## Verification

```text
pip install -r code/requirements.txt
make check      # 50-digit mpmath + exact rational + 21,368 nonzero signed trials (22,500 draws)
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan+ASan on GCC 15.2; -O0 == -O2 parity on GCC 13.3)
make figures    # redraws the three figures
make pdf        # compiles discrete-gagliardo-nirenberg-support-cascade.pdf and intro/intro.pdf via mdtexpdf
make lean       # builds Lean 4 project on Mathlib v4.36.0
```

The Lean 4 project builds with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), proving the homogeneous additive cascade (`additive_free_boundary_cascade`), exact attainment (`additive_extremizer_attains`), switch coincidence (`additive_switch_coincidence`), the universal `beta = 1` theorem (`gn_beta_one_universal_sharp`, `gn_beta_one_attained`), and the `B_s < 1` (`s >= 3`) barrier (`b_s_lt_one_barrier`). The numerical checks are finite-range sanity tests and are not part of any proof.

## Cite as

Michaël Perreault, *Sharp Discrete L-infinity-L1-H1 Gagliardo-Nirenberg Inequality and Homogeneous Additive Support-Switching Cascade*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
