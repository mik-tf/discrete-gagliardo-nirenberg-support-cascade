# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Milestone |
|:--|:--|
| 2026-12-30 | Dated literature check, local Lean Zulip archive search, and priority news check. |
| 2026-12-30 | Zero-libm C99 certifier (`certify_discrete_gn.c`), 50-digit Python verifier (`verify.py`), and collision-free figures (`make_figures.py`). |
| 2026-12-30 | Standalone Lean 4 development (`lean/Challenge.lean`, `lean/DiscreteGN/`) built cleanly with `leanchecker` and `lean-challenge-check`. |
| 2026-12-30 | Manuscript (`paper.md`), companion introduction (`intro/intro.md`), cross-family refereeing, and Part A verification. |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Qwen (Alibaba)`), verified by an independent cross-family referee (`MT-431`).

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Why not in Lean/C99 | Checked by independent referee family |
|:--|:--|:--|:--|
| Lemma 1 strict-loss uniqueness clause (`u_k >= 0` normalization) | new | Inequality reduction is in Lean; strict-loss equality characterization is elementary prose | ChatGPT (OpenAI) |
| Lemma 2 monotonicity (`0 <= v_{N-s} <= ... <= v_N = 1`) and strict interior positivity on `(lambda_s, lambda_{s-1})` | new | Quadratic formula, switch coincidence, and lower-bound attainment are in Lean; derivative-difference monotonicity and strict positivity are prose | ChatGPT (OpenAI) |
| Theorem 1 uniqueness (`u = +/- v`) | new | Inequality, attainment, and switch coincidence are in Lean; uniqueness via remainder telescoping is prose | ChatGPT (OpenAI) |
| Lemma 4 (Variational reduction on compact `K_N`) | new | Convexity along linear segments and KKT directional-derivative reduction on `K_N` are prose | ChatGPT (OpenAI) |
| Lemma 5 (Concavity of `B_s`, endpoint limits, and `max_t B_{s+1} < max_t B_s`) | new | `B_s < 1` (`s >= 3`) is in Lean; `B_s'' < 0` and strict monotonicity of maxima across `s >= 2` are prose | ChatGPT (OpenAI) |
| Theorem 2(1)-(2) (`beta <= 2/3` growth, Nagy limit, `beta > 2/3` freezing, switch non-minimality, `L/sqrt(E)` crossing uniqueness, coexistence jumps) | new | `N -> inf` asymptotics, switch monotonicity, envelope crossing bound, and branch coexistence (`beta_{3,2}`) are prose and 50-digit `mpmath` | ChatGPT (OpenAI) |
| Theorem 2(3) (strict `s >= 3` inequality, equality classification `u = +/- alpha v`, `N = 1` equality) | new | `625 ||u||_inf^4 <= 640 ||u||_1^2 E(u)` and `s = 2` attainment are in Lean; strictness on `s >= 3` and full equality classification are prose | ChatGPT (OpenAI) |
| Theorem 2(4) (`[0, 1/6]` exclusion for `N = 2`, `> beta_max` exclusion, and `g'(beta) > 0` monotonicity) | new | `B_s < 1` in Lean and `beta_1` Q60 bracket in C99; `g'(beta) > 0` envelope calculus is prose | ChatGPT (OpenAI) |
| Classical half-line Nagy and GN background (`[Szo41]`, `[Gag59]`, `[Nir59]`, `[DD02]`) | cited | Classical cited background theorems | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited: `[ILZ15]` (`doi:10.1007/s13373-014-0060-8`, `arXiv:1407.0675`), `[DD02]` (`doi:10.1016/S0021-7824(02)01266-7`), `[Dol21]` (`doi:10.1007/s00032-021-00341-y`), `[Dut26]` (`doi:10.5281/zenodo.22006384`), `[Szo41]`, `[Gag59]`, `[Nir59]`.
- Scope note: Inspected full proof bodies and intermediate estimates of `[ILZ15]`, `[DD02]`, `[Dol21]`, `[Nir59]`, and `[Szo41]` (`[Szo41]` yields Lemma 6 `(30)` via piecewise-linear interpolation, reflection, and zero extension, explicitly credited in `paper.md`). For `[Dut26]`, DataCite record metadata (`doi:10.5281/zenodo.22006384`) and Steps 2-5 of its continuous 1D `L^4-L^2-H^1` Lean 4 formalization were inspected directly, while the standalone Step 1 Zenodo download returned HTTP 429 and was not inspected directly. For `[Gag59]` (1959 Italian print, *Ricerche Mat.* **8**, 24-51), catalog metadata and the detailed reconstruction in Fiorenza et al. (`arXiv:1812.04281`, pp. 3-4, Theorem 7.I on bounded cone domains and whole-space Nirenberg reduction) were audited, while the original 1959 print scan was not directly obtained.
- Verdict: CLEAR on available evidence. `[ILZ15]` establishes discrete `L^infty-L^2-H^1` bounds on `Z^d` via Green's functions with a squared `l2` penalty and periodic comparisons for continuous functions; no inspected proof or intermediate estimate anticipates the finite-chain one-sided `l1-H1` free-boundary cascade, `beta > 2/3` lattice freezing, `8*sqrt(10)/25` at `beta = 1`, or Kronecker-delta collapse at `beta_1`.

## Not done

- No human referee has examined the proof.
- Higher-dimensional lattices, periodic boundary conditions, and higher-order difference seminorms are not covered.
- Numerical checks in `code/` test finite ranges only and are not part of any proof.
