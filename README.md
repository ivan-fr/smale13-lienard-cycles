# Certified Explicit Limit Cycles and Formalized Algebraic Structure for Smale's 13th Problem

[![CI](https://github.com/ivan-fr/smale13-lienard-cycles/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/smale13-lienard-cycles/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24942925.svg)](https://doi.org/10.5281/zenodo.24942925)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.00701-purple.svg)](https://hexagonmath.org/2612.00701)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher — ORCID `0009-0004-4124-1465`)
**AI Research Collaboration:** Crediting **Google Gemini Neon** for algebraic structure formalization, continuation strategy, and independent verification workflow assistance.

---

## Main Results

We publish and independently certify **four concrete, explicit, exact dyadic-rational classical polynomial Liénard systems**
$$\ddot{x} + f(x)\dot{x} + x = 0 \quad \Longleftrightarrow \quad \dot{x} = y - F(x), \quad \dot{y} = -x, \qquad F(x) = \sum_{k=1}^{n} a_k x^k$$
for **Smale's 13th problem**, certifying **20/20 strictly hyperbolic, minimal-period, pairwise-disjoint limit cycles** across degrees $n = 9, 8, 7, 6$:

| System | Degree $n$ | Certified Bound | Limit Cycles | Pairwise Disjoint Pairs | Origin $(0,0)$ | Stability Pattern (Inner $\to$ Outer) |
|---|---:|---|---:|---:|---|---|
| `deg9` | $9$ | $L(9) \ge 6$ | **6** (`C1..C6`) | $15 / 15$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S ⊂ U` |
| `deg8` | $8$ | $L(8) \ge 5$ | **5** (`C1..C5`) | $10 / 10$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S` |
| `deg7` | $7$ | $L(7) \ge 5$ | **5** (`C1..C5`) | $10 / 10$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S` |
| `deg6` | $6$ | $L(6) \ge 4$ | **4** (`C1..C4`) | $6 / 6$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U` |
| **Total** | — | — | **20 / 20** | **41 / 41** | All repelling | 100% Poincaré–Bendixson consistent |

> **Honest Literature Framing:** We do *not* claim to surpass asymptotic singular-perturbation existence bounds such as $L(n) \ge n - 2$ in the $\varepsilon \to 0$ slow–fast limit (De Maesschalck–Dumortier / De Maesschalck–Huzak / Huzak). Instead, this repository provides **concrete, explicit, exact dyadic-rational numerical witnesses** (fixed rational polynomials, as opposed to purely existential $\varepsilon \to 0$ theorems) with **complete outward-rounded interval-arithmetic certificates** for $L(9) \ge 6$, $L(8) \ge 5$, $L(7) \ge 5$, and $L(6) \ge 4$, paired with **pure-kernel Lean 4.36.0 formalizations** of classical algebraic properties of the $g(x) = x$ family.
>
> **Note on Cycle Amplitudes (Small-Amplitude Weak-Focus vs. Macroscopic Cycles):** While all four systems are concrete explicit polynomials with fixed rational coefficients, not every certified orbit is macroscopic in amplitude. In particular, on `deg9` ($a_1 = -6087280063461368 \cdot 2^{-88} \approx -1.97 \times 10^{-11}$), the two innermost cycles `C1` ($y_0 \approx 0.0170$, $\rho - 1 \approx -1.09 \times 10^{-10}$) and `C2` ($y_0 \approx 0.0572$, $\rho - 1 \approx +9.20 \times 10^{-10}$) are **near-degenerate weak-focus / small-amplitude cycles** (certified at 48-digit interval precision), whereas the outer cycles `C3..C6` (including `C6` at $y_0 \approx 4.99$ with $\rho - 1 \approx +367.7$) and the outer cycles of `deg8`, `deg7`, and `deg6` are macroscopic (with `deg7 C1` and `deg6 C1` also being small-amplitude inner cycles around the repelling origin).
>
> **Relationship to Companion Repository (`ivan-fr/hilbert16-certified-cycles`):** Explicit certified witnesses for $L(6) \ge 4$ and $L(7) \ge 5$ also appear in our companion repository [`ivan-fr/hilbert16-certified-cycles`](https://github.com/ivan-fr/hilbert16-certified-cycles) (Zenodo DOI [`10.5281/zenodo.24899668`](https://doi.org/10.5281/zenodo.24899668), HexagonMath `hexagon:2612.00558`) using **distinct polynomials**. This repository (`ivan-fr/smale13-lienard-cycles`) isolates the classical Liénard ($g(x) = x$) family specifically, provides dedicated pure-kernel Lean 4.36.0 formalizations for its algebraic structure, and extends explicit certified witnesses to degrees 8 and 9 ($L(8) \ge 5$ and $L(9) \ge 6$).

---

## Formalized Classical Algebraic Properties ($g(x) = x$) & Empirical Benchmark

Formalized in pure-kernel Lean 4.36.0 ([`lean/Smale13/System.lean`](lean/Smale13/System.lean)):

1. **Composition-center obstruction for $g(x) = x$ (`classical_lienard_composition_obstruction`) — Lean 4 formalization of a classical elementary result:**
   For classical Liénard systems ($g(x) = x$, potential $G(x) = \frac{1}{2}x^2$), the fact that any polynomial composition factorization $F = \tilde{F} \circ A$, $G = \tilde{G} \circ A$ with $\deg A \ge 2$ forces $\deg A = 2$, $\deg \tilde{G} = 1$, $A(x) = c x^2 + d$ ($c \ne 0$), and therefore $F$ strictly even (all odd coefficients vanish) is a **classical elementary algebraic fact** (Cherkas 1972; Christopher 1999). Our contribution here is strictly a clean, self-contained, zero-`sorry` Lean 4.36.0 formalization of this result rather than a new algebraic discovery.
2. **Exact reversibility characterization (`lienard_reversible_iff_even`):**
   $F(-x) = F(x)$ for all $x \in \mathbb{R}$ if and only if $a_{2k+1} = 0$ for all $k \ge 0$ (likewise a Lean 4 formalization of the standard parity characterization).
3. **Exact odd-part monomial basis decomposition (`lienard_odd_part_basis_bounds`) vs. empirical $\lfloor (n-1)/2 \rfloor + 2$ benchmark:**
   - **What Lean proves:** `lienard_odd_part_basis_bounds` proves the exact monomial basis decomposition of the odd part $F_{\mathrm{odd}}(x) = \frac{1}{2}(F(x) - F(-x))$: for $\deg F \le n$ ($n \ge 1$), $F_{\mathrm{odd}}$ is an explicit linear combination of the $\lfloor (n+1)/2 \rfloor$ odd monomials $\{x, x^3, \dots, x^{2\lfloor(n-1)/2\rfloor+1}\}$, dropping to $\lfloor (n-1)/2 \rfloor$ nonlinear odd monomials when $a_1 = 0$ (matching the classical small-amplitude weak-focus bound $k_{\max}(n) = \lfloor (n-1)/2 \rfloor$ of Blows–Lloyd 1984 and Christopher–Lynch 1999).
   - **What is empirical (NOT proved in Lean):** The count $\lfloor (n-1)/2 \rfloor + 2$ realized by our four explicit witnesses ($4, 5, 5, 6$ for $n = 6, 7, 8, 9$, matching the De Maesschalck–Dumortier 2011 lower bound for $n \ge 6$) is an **empirical / heuristic benchmark** observed for non-canard weak-focus + double-bulge unfoldings. We do **not** claim a proved upper bound on non-canard classical Liénard systems, nor a proof that exceeding $\lfloor (n-1)/2 \rfloor + 2$ mathematically requires slow–fast canards.

---

## All 20 Certified Limit Cycles (Section $\{x = 0, y > 0\}$)

| System | Cycle | $y_0$ ($x_0 = 0$) | Period $T$ | Floquet $\rho - 1$ | Stability | Precision (`dps`) | Regime Note |
|---|---|---:|---:|---:|:---:|---:|---|
| `deg9` | `C1` | `0.0170274979` | `6.3240892` | `-1.090e-10` | Stable | 48 | Small-amplitude / weak-focus |
| `deg9` | `C2` | `0.0571658232` | `6.5927901` | `+9.199e-10` | Unstable | 48 | Small-amplitude / weak-focus |
| `deg9` | `C3` | `3.4567688899` | `18.9534781` | `-5.344e-03` | Stable | 40 | Macroscopic |
| `deg9` | `C4` | `3.4644142510` | `18.7697182` | `+2.326e-03` | Unstable | 40 | Macroscopic |
| `deg9` | `C5` | `3.5044552939` | `18.5299585` | `-3.875e-03` | Stable | 40 | Macroscopic |
| `deg9` | `C6` | `4.9912914839` | `19.6264990` | `+3.677e+02` | Unstable | 40 | Macroscopic (strongly hyperbolic) |
| `deg8` | `C1` | `0.0435801001` | `15.1536835` | `-9.996e-01` | Stable | 40 | Macroscopic |
| `deg8` | `C2` | `0.0462815693` | `12.0424568` | `+2.745e-01` | Unstable | 40 | Macroscopic |
| `deg8` | `C3` | `0.0570212492` | `10.4733051` | `-2.622e-02` | Stable | 40 | Macroscopic |
| `deg8` | `C4` | `0.0692742856` | `9.7591659` | `+1.962e-02` | Unstable | 40 | Macroscopic |
| `deg8` | `C5` | `0.1342990946` | `8.4015549` | `-8.883e-02` | Stable | 40 | Macroscopic |
| `deg7` | `C1` | `0.0153277306` | `6.2975147` | `-1.117e-05` | Stable | 40 | Small-amplitude inner |
| `deg7` | `C2` | `3.2759676618` | `14.7003253` | `+3.582e-02` | Unstable | 40 | Macroscopic |
| `deg7` | `C3` | `3.3191858101` | `14.5403887` | `-7.380e-03` | Stable | 40 | Macroscopic |
| `deg7` | `C4` | `3.4117975775` | `14.5163282` | `+4.587e-03` | Unstable | 40 | Macroscopic |
| `deg7` | `C5` | `3.4828046213` | `14.5469501` | `-1.022e-02` | Stable | 40 | Macroscopic |
| `deg6` | `C1` | `0.0898603891` | `6.6748491` | `-5.197e-04` | Stable | 40 | Small-amplitude inner |
| `deg6` | `C2` | `3.2959072058` | `16.0463513` | `+1.125e+00` | Unstable | 40 | Macroscopic |
| `deg6` | `C3` | `3.3099770038` | `15.5939743` | `-1.192e-01` | Stable | 40 | Macroscopic |
| `deg6` | `C4` | `3.3368225751` | `15.4814854` | `+1.990e-01` | Unstable | 40 | Macroscopic |

---

## Independent Verification Scope (Honest Audit Boundary)

Verification is split cleanly into two independent, CI-enforced layers:

1. **Pure-Kernel Lean 4.36.0 (`lean/`, audited strictly on `[propext, Classical.choice, Quot.sound]`):**
   - Exact polynomial degrees `6, 7, 8, 9` (`lienard_exact_degrees`),
   - Unique equilibrium `(0, 0)` (`lienard_unique_equilibrium`, `lienard_four_systems_unique_equilibrium`),
   - Exact analytic partial derivatives (`lienard_hasDerivAt`),
   - Repelling focus linearization at `(0, 0)` for all four witnesses (`lienard_four_systems_origin_repelling`),
   - Reversibility iff even (`lienard_reversible_iff_even`),
   - Machine-checked formalization of the classical Cherkas–Christopher composition-center obstruction for $g(x) = x$ (`classical_lienard_composition_obstruction`),
   - Exact odd-part monomial basis decomposition (`lienard_odd_part_basis_bounds`),
   - General-dimension Krawczyk–Banach existence, uniqueness, and nonsingularity theorem (`krawczyk_exists_unique_regular_zero`).
   - *Note*: Lean does **not** execute the ODE interval integrator; the 20 periodic orbits and 41 pairwise disjointness pairs are independently certified by the standalone `mpmath.iv` verifier below.

2. **Standalone Read-Only Pure-Python `mpmath.iv` Verifier ([`verifier/verify_smale13.py`](verifier/verify_smale13.py)):**
   - Cross-checks exact dyadic equality of $F_n(x)$ against $(P, Q)$ in [`data/smale13_systems.json`](data/smale13_systems.json),
   - Certifies every cycle in outward-rounded `mpmath.iv` (40–48 decimal digits) via Taylor–Lohner QR multi-shooting, Krawczyk contraction $q < 1$, Liouville Floquet strict hyperbolicity ($1 \notin [\rho_{\mathrm{lo}}, \rho_{\mathrm{hi}}]$), minimal period, and strict pairwise disjointness across all $41/41$ pairs.

---

## Runtime & Reproduction

Because every step runs in arbitrary-precision outward-rounded interval arithmetic (`40–48` decimal digits) in pure Python (`mpmath.iv`) with multi-shooting QR enclosures, per-cycle runtimes vary from ~15 seconds for short small-amplitude orbits (`deg7 C1`, `deg9 C1`, `deg9 C2`, `deg6 C1`) up to ~15 minutes for the strongly hyperbolic outer cycle `deg9 C6` ($\rho - 1 \approx +367.7$).

| Verification Mode | Compute Profile | Expected Wall-Clock Time | Scope |
|---|---|---:|---|
| **GitHub Actions CI** (`.github/workflows/ci.yml`) | 20 parallel `mpmath.iv` matrix runners + disjointness + Lean 4.36.0 + Tectonic (23 jobs) | **~16–19 min** | Full audit: Lean 4 + all 20 cycles + 41/41 pairs + PDF |
| **Local workstation (parallel)** | 4 CPU cores (`--workers 4`) | **~30–40 min** | All 4 systems (20 cycles + 41/41 pairs) |
| **Local workstation (single-cycle spot check)** | 1 CPU core (`--system deg9 --cycle C1`) | **~15–20 sec** | Instant check of `deg9 C1` (48-digit precision) |
| **Local workstation (single system, e.g. `deg6`)** | 4 CPU cores (`--system deg6 --workers 4`) | **~3–5 min** | All 4 cycles of `deg6` + 6/6 disjoint pairs |

### CLI Commands

```bash
# 1. Verify SHA-256 checksums of the verifier and exact dyadic system data
sha256sum -c verifier/SHA256SUMS

# 2. Fast single-cycle spot checks (~15–20 seconds each)
python3 verifier/verify_smale13.py --system deg9 --cycle C1
python3 verifier/verify_smale13.py --system deg6 --cycle C1

# 3. Single-system certification (including intra-system pairwise disjointness)
python3 verifier/verify_smale13.py --system deg6 --workers 4

# 4. Full certification of all 4 systems (all 20 limit cycles + 41/41 pairwise disjointness pairs)
#    (Omitting --system and --cycle runs all systems; ~30–40 min on 4 cores.)
python3 verifier/verify_smale13.py --workers 4
```

---

## Acknowledgments

This work was carried out in collaboration with **Google Gemini Neon** (AI research assistant for algebraic structure formalization, continuation, and independent verification workflow engineering).

## License

MIT License — see [LICENSE](LICENSE).
