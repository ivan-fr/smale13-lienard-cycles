# Certified Explicit Limit Cycles and Algebraic Obstructions for Smale's 13th Problem

[![CI](https://github.com/ivan-fr/smale13-lienard-cycles/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/smale13-lienard-cycles/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24942925.svg)](https://doi.org/10.5281/zenodo.24942925)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher — ORCID `0009-0004-4124-1465`)
**AI Research Collaboration:** Crediting **Google Gemini Neon** for algebraic obstruction analysis, continuation strategy, and independent verification workflow assistance.

---

## Main Results

We publish and independently certify **four explicit exact dyadic-rational classical polynomial Liénard systems**
$$\ddot{x} + f(x)\dot{x} + x = 0 \quad \Longleftrightarrow \quad \dot{x} = y - F(x), \quad \dot{y} = -x, \qquad F(x) = \sum_{k=1}^{n} a_k x^k$$
for **Smale's 13th problem**, certifying **20/20 strictly hyperbolic, minimal-period, pairwise-disjoint finite-amplitude limit cycles** across degrees $n = 9, 8, 7, 6$:

| System | Degree $n$ | Certified Bound | Limit Cycles | Pairwise Disjoint Pairs | Origin $(0,0)$ | Stability Pattern (Inner $\to$ Outer) |
|---|---:|---|---:|---:|---|---|
| `deg9` | $9$ | $L(9) \ge 6$ | **6** (`C1..C6`) | $15 / 15$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S ⊂ U` |
| `deg8` | $8$ | $L(8) \ge 5$ | **5** (`C1..C5`) | $10 / 10$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S` |
| `deg7` | $7$ | $L(7) \ge 5$ | **5** (`C1..C5`) | $10 / 10$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U ⊂ S` |
| `deg6` | $6$ | $L(6) \ge 4$ | **4** (`C1..C4`) | $6 / 6$ | Repelling focus | `S ⊂ U ⊂ S ⊂ U` |
| **Total** | — | — | **20 / 20** | **41 / 41** | All repelling | 100% Poincaré–Bendixson consistent |

> **Honest Literature Framing:** We do *not* claim to surpass asymptotic singular-perturbation existence bounds such as $L(n) \ge n - 2$ (De Maesschalck–Dumortier / Huzak in the $\varepsilon \to 0$ slow–fast limit). Instead, this repository provides **concrete, explicit, exact dyadic-rational finite-amplitude witnesses** with **complete outward-rounded interval-arithmetic certificates** for $L(9) \ge 6$, $L(8) \ge 5$, $L(7) \ge 5$, $L(6) \ge 4$, paired with **pure-kernel Lean 4.36.0 proofs** of the exact algebraic structural obstructions for $g(x) = x$.

---

## Algebraic Structural Obstructions for Classical Liénard Systems ($g(x) = x$)

Formalized in pure-kernel Lean 4.36.0 ([`lean/Smale13/System.lean`](lean/Smale13/System.lean)):

1. **Non-existence of non-even Christopher composition centers (`classical_lienard_composition_obstruction`)**:
   Because $g(x) = x$ forces $G(x) = \frac{1}{2}x^2$ to have degree $2$, any polynomial composition factorization $F = \tilde{F} \circ A$, $G = \tilde{G} \circ A$ with $\deg A \ge 2$ forces $\deg A = 2$, $\deg \tilde{G} = 1$, $A(x) = c x^2 + d$ ($c \ne 0$), and therefore $F$ strictly even (all odd coefficients vanish).
2. **Exact reversibility characterization (`lienard_reversible_iff_even`)**:
   $F(-x) = F(x)$ for all $x \in \mathbb{R}$ if and only if $a_{2k+1} = 0$ for all $k \ge 0$.
3. **Center–focus Lyapunov ceiling $k_{\max}(n) = \lfloor (n-1)/2 \rfloor$ and near-reversible Melnikov ceiling $\lfloor (n-1)/2 \rfloor + 2$ (`lienard_odd_part_basis_bounds`)**:
   The odd part $F_{\mathrm{odd}}(x) = \frac{1}{2}(F(x) - F(-x))$ spans a space of exact dimension $\lfloor (n+1)/2 \rfloor$, dropping to $k_{\max}(n) = \lfloor (n-1)/2 \rfloor$ when $a_1 = 0$. All four certified witnesses attain the exact near-reversible ceiling $\lfloor (n-1)/2 \rfloor + 2$ ($4, 5, 5, 6$ for $n = 6, 7, 8, 9$), clarifying why exceeding $\lfloor (n-1)/2 \rfloor + 2$ in classical Liénard systems requires genuine slow–fast canard asymptotics ($\varepsilon \to 0$).

---

## All 20 Certified Limit Cycles (Section $\{x = 0, y > 0\}$)

| System | Cycle | $y_0$ ($x_0 = 0$) | Period $T$ | Floquet $\rho - 1$ | Stability |
|---|---|---:|---:|---:|:---:|
| `deg9` | `C1` | `0.0170274979` | `6.3240892` | `-1.090e-10` | Stable |
| `deg9` | `C2` | `0.0571658232` | `6.5927901` | `+9.199e-10` | Unstable |
| `deg9` | `C3` | `3.4567688899` | `18.9534781` | `-5.344e-03` | Stable |
| `deg9` | `C4` | `3.4644142510` | `18.7697182` | `+2.326e-03` | Unstable |
| `deg9` | `C5` | `3.5044552939` | `18.5299585` | `-3.875e-03` | Stable |
| `deg9` | `C6` | `4.9912914839` | `19.6264990` | `+3.677e+02` | Unstable |
| `deg8` | `C1` | `0.0435801001` | `15.1536835` | `-9.996e-01` | Stable |
| `deg8` | `C2` | `0.0462815693` | `12.0424568` | `+2.745e-01` | Unstable |
| `deg8` | `C3` | `0.0570212492` | `10.4733051` | `-2.622e-02` | Stable |
| `deg8` | `C4` | `0.0692742856` | `9.7591659` | `+1.962e-02` | Unstable |
| `deg8` | `C5` | `0.1342990946` | `8.4015549` | `-8.883e-02` | Stable |
| `deg7` | `C1` | `0.0153277306` | `6.2975147` | `-1.117e-05` | Stable |
| `deg7` | `C2` | `3.2759676618` | `14.7003253` | `+3.582e-02` | Unstable |
| `deg7` | `C3` | `3.3191858101` | `14.5403887` | `-7.380e-03` | Stable |
| `deg7` | `C4` | `3.4117975775` | `14.5163282` | `+4.587e-03` | Unstable |
| `deg7` | `C5` | `3.4828046213` | `14.5469501` | `-1.022e-02` | Stable |
| `deg6` | `C1` | `0.0898603891` | `6.6748491` | `-5.197e-04` | Stable |
| `deg6` | `C2` | `3.2959072058` | `16.0463513` | `+1.125e+00` | Unstable |
| `deg6` | `C3` | `3.3099770038` | `15.5939743` | `-1.192e-01` | Stable |
| `deg6` | `C4` | `3.3368225751` | `15.4814854` | `+1.990e-01` | Unstable |

---

## Independent Verification Scope (Honest Audit Boundary)

Verification is split cleanly into two independent, CI-enforced layers:

1. **Pure-Kernel Lean 4.36.0 (`lean/`, audited strictly on `[propext, Classical.choice, Quot.sound]`):**
   - Exact polynomial degrees `6, 7, 8, 9` (`lienard_exact_degrees`),
   - Unique equilibrium `(0, 0)` (`lienard_unique_equilibrium`, `lienard_four_systems_unique_equilibrium`),
   - Exact analytic partial derivatives (`lienard_hasDerivAt`),
   - Repelling focus linearization at `(0, 0)` for all four witnesses (`lienard_four_systems_origin_repelling`),
   - Reversibility iff even (`lienard_reversible_iff_even`),
   - Christopher composition-center obstruction for $g(x) = x$ (`classical_lienard_composition_obstruction`),
   - Odd-part basis dimension & center–focus bounds (`lienard_odd_part_basis_bounds`),
   - General-dimension Krawczyk–Banach existence, uniqueness, and nonsingularity theorem (`krawczyk_exists_unique_regular_zero`).
   - *Note*: Lean does **not** execute the ODE interval integrator; the 20 periodic orbits and 41 pairwise disjointness pairs are independently certified by the standalone `mpmath.iv` verifier below.

2. **Standalone Read-Only Pure-Python `mpmath.iv` Verifier ([`verifier/verify_smale13.py`](verifier/verify_smale13.py)):**
   - Cross-checks exact dyadic equality of $F_n(x)$ against $(P, Q)$ in [`data/smale13_systems.json`](data/smale13_systems.json),
   - Certifies every cycle in outward-rounded `mpmath.iv` (40–48 decimal digits) via Taylor–Lohner QR multi-shooting, Krawczyk contraction $q < 1$, Liouville Floquet strict hyperbolicity ($1 \notin [\rho_{\mathrm{lo}}, \rho_{\mathrm{hi}}]$), minimal period, and strict pairwise disjointness across all $41/41$ pairs.

### Run Locally

```bash
# Verify SHA-256 checksums
sha256sum -c verifier/SHA256SUMS

# Certify a single cycle
python3 verifier/verify_smale13.py --system deg6 --cycle C1

# Certify all 4 systems (20 limit cycles + 41/41 pairwise disjointness pairs)
python3 verifier/verify_smale13.py --workers 4
```

---

## Acknowledgments

This work was carried out in collaboration with **Google Gemini Neon** (AI research assistant for algebraic obstruction analysis, continuation, and independent verification workflow engineering).

## License

MIT License — see [LICENSE](LICENSE).
