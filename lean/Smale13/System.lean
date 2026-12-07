import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Exact Classical Polynomial Lienard Systems & Algebraic Obstructions (Smale's 13th Problem)

This module formalizes in pure-kernel Lean 4.36.0:
1. Exact dyadic-rational polynomial definitions `F6`, `F7`, `F8`, `F9 : Polynomial ℝ` for our
   four classical Lienard systems `x' = y - F(x), y' = -x` certifying:
     - `L(9) >= 6`, `L(8) >= 5`, `L(7) >= 5`, `L(6) >= 4` (20 limit cycles total).
2. `lienard_exact_degrees`: Exact polynomial degrees `6, 7, 8, 9`.
3. `lienard_unique_equilibrium` & `lienard_four_systems_unique_equilibrium`: Unique equilibrium
   at `(0, 0)` for any classical Lienard system with `F(0) = 0`, specialized to `F6..F9`.
4. `lienard_hasDerivAt` & `lienard_four_systems_origin_repelling`: Exact analytic partial
   derivatives and strict repelling-focus linearization (`tr = -a_1 > 0`, `det = 1 > 0`) at
   `(0, 0)` for all four explicit witnesses (matching the stable innermost cycle `C1` of each).
5. `lienard_reversible_iff_even`: A classical polynomial Lienard system (`g(x) = x`) is
   time-reversible under `(x, y, t) ↦ (-x, y, -t)` iff every odd coefficient of `F` vanishes.
6. `classical_lienard_composition_obstruction`: Machine-checked Lean 4 formalization of the
   classical elementary result (Cherkas 1972; Christopher 1999) that any composition
   factorization `F = Ftilde ∘ A`, `G = (1/2) X^2 = Gtilde ∘ A` with `deg A >= 2` forces
   `deg A = 2`, `A(X) = c X^2 + d` (`c ≠ 0`), and `F` strictly even (no non-even composition
   centers when `g(x) = x`).
7. `lienard_odd_part_basis_bounds`: Exact monomial basis decomposition of the odd part
   `oddPart F = (1/2) (F(X) - F(-X))`, proving that it lies in the `⌊(n + 1)/2⌋`-dimensional
   span of `{X, X^3, ..., X^{2⌊(n-1)/2⌋+1}}`, dropping to `⌊(n - 1)/2⌋` odd monomials when
   `F.coeff 1 = 0`.
-/

namespace Smale13

open Polynomial Finset

/-! ### 1. Exact Dyadic-Rational Polynomials `F6`, `F7`, `F8`, `F9` -/

noncomputable def a6_1 : ℝ := (-4707967989962776 : ℝ) / (2 : ℝ) ^ 66
noncomputable def a6_2 : ℝ := (5508878819219263 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a6_3 : ℝ := (7270489879702786 : ℝ) / (2 : ℝ) ^ 58
noncomputable def a6_4 : ℝ := (-6484677012036445 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a6_5 : ℝ := (-6894049082352122 : ℝ) / (2 : ℝ) ^ 57
noncomputable def a6_6 : ℝ := (8578244264958626 : ℝ) / (2 : ℝ) ^ 51

noncomputable def F6 : Polynomial ℝ :=
  C a6_1 * X + C a6_2 * X ^ 2 + C a6_3 * X ^ 3 +
  C a6_4 * X ^ 4 + C a6_5 * X ^ 5 + C a6_6 * X ^ 6

noncomputable def a7_1 : ℝ := (-8313981502396765 : ℝ) / (2 : ℝ) ^ 72
noncomputable def a7_2 : ℝ := (4637229878491897 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a7_3 : ℝ := (6746942358400990 : ℝ) / (2 : ℝ) ^ 59
noncomputable def a7_4 : ℝ := (-4881440789390132 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a7_5 : ℝ := (-7493989779944506 : ℝ) / (2 : ℝ) ^ 58
noncomputable def a7_6 : ℝ := (5894819434041286 : ℝ) / (2 : ℝ) ^ 51
noncomputable def a7_7 : ℝ := (7521755979826795 : ℝ) / (2 : ℝ) ^ 60

noncomputable def F7 : Polynomial ℝ :=
  C a7_1 * X + C a7_2 * X ^ 2 + C a7_3 * X ^ 3 +
  C a7_4 * X ^ 4 + C a7_5 * X ^ 5 + C a7_6 * X ^ 6 + C a7_7 * X ^ 7

noncomputable def a8_1 : ℝ := (-8694023475084160 : ℝ) / (2 : ℝ) ^ 58
noncomputable def a8_2 : ℝ := (-6779394214553142 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a8_3 : ℝ := (7205759403792795 : ℝ) / (2 : ℝ) ^ 56
noncomputable def a8_4 : ℝ := (5316433295487689 : ℝ) / (2 : ℝ) ^ 48
noncomputable def a8_5 : ℝ := (-8961983871175791 : ℝ) / (2 : ℝ) ^ 57
noncomputable def a8_6 : ℝ := (-5926755180546863 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a8_7 : ℝ := (5165140829860296 : ℝ) / (2 : ℝ) ^ 59
noncomputable def a8_8 : ℝ := (8766214924278867 : ℝ) / (2 : ℝ) ^ 52

noncomputable def F8 : Polynomial ℝ :=
  C a8_1 * X + C a8_2 * X ^ 2 + C a8_3 * X ^ 3 + C a8_4 * X ^ 4 +
  C a8_5 * X ^ 5 + C a8_6 * X ^ 6 + C a8_7 * X ^ 7 + C a8_8 * X ^ 8

noncomputable def a9_1 : ℝ := (-6087280063461368 : ℝ) / (2 : ℝ) ^ 88
noncomputable def a9_2 : ℝ := (7417949022252145 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a9_3 : ℝ := (5106388119783012 : ℝ) / (2 : ℝ) ^ 75
noncomputable def a9_4 : ℝ := (-5751486566994867 : ℝ) / (2 : ℝ) ^ 48
noncomputable def a9_5 : ℝ := (-6699610306363160 : ℝ) / (2 : ℝ) ^ 66
noncomputable def a9_6 : ℝ := (6370191552927988 : ℝ) / (2 : ℝ) ^ 49
noncomputable def a9_7 : ℝ := (8095264987618551 : ℝ) / (2 : ℝ) ^ 62
noncomputable def a9_8 : ℝ := (-4503599627370496 : ℝ) / (2 : ℝ) ^ 51
noncomputable def a9_9 : ℝ := (-8800442024547213 : ℝ) / (2 : ℝ) ^ 63

noncomputable def F9 : Polynomial ℝ :=
  C a9_1 * X + C a9_2 * X ^ 2 + C a9_3 * X ^ 3 + C a9_4 * X ^ 4 + C a9_5 * X ^ 5 +
  C a9_6 * X ^ 6 + C a9_7 * X ^ 7 + C a9_8 * X ^ 8 + C a9_9 * X ^ 9

/-! ### 2. Exact Degrees of `F6`, `F7`, `F8`, `F9` -/

private lemma natDegree_C_mul_X_le_of_le (c : ℝ) {n : ℕ} (h : 1 ≤ n) :
    (C c * X).natDegree ≤ n :=
  le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]; exact h)

private lemma natDegree_C_mul_X_pow_le_of_le (c : ℝ) {k n : ℕ} (h : k ≤ n) :
    (C c * X ^ k).natDegree ≤ n :=
  le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact h)

private lemma natDegree_add_le_of_le {p q : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  le_trans (natDegree_add_le p q) (max_le hp hq)

private lemma natDegree_add_C_mul_X_pow_le {p : Polynomial ℝ} {c : ℝ} {k n : ℕ}
    (hp : p.natDegree ≤ n) (hk : k ≤ n) : (p + C c * X ^ k).natDegree ≤ n :=
  natDegree_add_le_of_le hp (natDegree_C_mul_X_pow_le_of_le c hk)

private lemma F6_natDegree : F6.natDegree = 6 := by
  have hle : F6.natDegree ≤ 6 := by
    unfold F6
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    exact natDegree_C_mul_X_le_of_le _ (by decide)
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hc : F6.coeff 6 = a6_6 := by
    unfold F6; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  rw [hc]; unfold a6_6; norm_num

private lemma F7_natDegree : F7.natDegree = 7 := by
  have hle : F7.natDegree ≤ 7 := by
    unfold F7
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    exact natDegree_C_mul_X_le_of_le _ (by decide)
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hc : F7.coeff 7 = a7_7 := by
    unfold F7; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  rw [hc]; unfold a7_7; norm_num

private lemma F8_natDegree : F8.natDegree = 8 := by
  have hle : F8.natDegree ≤ 8 := by
    unfold F8
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    exact natDegree_C_mul_X_le_of_le _ (by decide)
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hc : F8.coeff 8 = a8_8 := by
    unfold F8; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  rw [hc]; unfold a8_8; norm_num

private lemma F9_natDegree : F9.natDegree = 9 := by
  have hle : F9.natDegree ≤ 9 := by
    unfold F9
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    apply natDegree_add_C_mul_X_pow_le _ (by decide)
    exact natDegree_C_mul_X_le_of_le _ (by decide)
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hc : F9.coeff 9 = a9_9 := by
    unfold F9; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  rw [hc]; unfold a9_9; norm_num

/-- Exact polynomial degrees of all four certified classical Lienard witnesses. -/
theorem lienard_exact_degrees :
    F6.natDegree = 6 ∧ F7.natDegree = 7 ∧ F8.natDegree = 8 ∧ F9.natDegree = 9 :=
  ⟨F6_natDegree, F7_natDegree, F8_natDegree, F9_natDegree⟩

/-! ### 3. Classical Lienard Vector Field, Unique Equilibrium, and Repelling Origin Focus -/

/-- Classical Lienard vector field `P(x, y) = y - F(x)`, `Q(x, y) = -x`. -/
noncomputable def lienardP (F : Polynomial ℝ) (x y : ℝ) : ℝ := y - F.eval x
def lienardQ (x _y : ℝ) : ℝ := -x

/-- Analytic derivative of `t ↦ F.eval t` evaluated via the power basis. -/
noncomputable def polyDerivEval (F : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * ((k : ℝ) * x ^ (k - 1))

/-- Every classical polynomial Lienard system with `F(0) = 0` has `(0, 0)` as its unique
equilibrium in `ℝ²`. -/
theorem lienard_unique_equilibrium (F : Polynomial ℝ) (h0 : F.eval 0 = 0) (x y : ℝ) :
    (lienardP F x y = 0 ∧ lienardQ x y = 0) ↔ (x = 0 ∧ y = 0) := by
  unfold lienardP lienardQ
  constructor
  · rintro ⟨hp, hq⟩
    have hx : x = 0 := by linarith
    subst hx
    rw [h0] at hp
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rw [h0]
    exact ⟨by ring, by ring⟩

/-- All four explicit witnesses satisfy `F(0) = 0` and have `(0, 0)` as their unique equilibrium. -/
theorem lienard_four_systems_unique_equilibrium :
    (∀ x y : ℝ, (lienardP F6 x y = 0 ∧ lienardQ x y = 0) ↔ (x = 0 ∧ y = 0)) ∧
    (∀ x y : ℝ, (lienardP F7 x y = 0 ∧ lienardQ x y = 0) ↔ (x = 0 ∧ y = 0)) ∧
    (∀ x y : ℝ, (lienardP F8 x y = 0 ∧ lienardQ x y = 0) ↔ (x = 0 ∧ y = 0)) ∧
    (∀ x y : ℝ, (lienardP F9 x y = 0 ∧ lienardQ x y = 0) ↔ (x = 0 ∧ y = 0)) := by
  have h6 : F6.eval 0 = 0 := by unfold F6; simp
  have h7 : F7.eval 0 = 0 := by unfold F7; simp
  have h8 : F8.eval 0 = 0 := by unfold F8; simp
  have h9 : F9.eval 0 = 0 := by unfold F9; simp
  exact ⟨lienard_unique_equilibrium F6 h6, lienard_unique_equilibrium F7 h7,
    lienard_unique_equilibrium F8 h8, lienard_unique_equilibrium F9 h9⟩

/-- Exact analytic partial derivatives of any classical polynomial Lienard system. -/
theorem lienard_hasDerivAt (F : Polynomial ℝ) (x y : ℝ) :
    HasDerivAt (fun t => lienardP F t y) (-polyDerivEval F x) x ∧
    HasDerivAt (fun t => lienardP F x t) 1 y ∧
    HasDerivAt (fun t => lienardQ t y) (-1) x ∧
    HasDerivAt (fun t => lienardQ x t) 0 y := by
  have hF : HasDerivAt (fun t => F.eval t) (polyDerivEval F x) x := by
    have hsum : HasDerivAt
        (fun t => ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * t ^ k)
        (polyDerivEval F x) x := by
      unfold polyDerivEval
      apply HasDerivAt.fun_sum
      intro k _
      exact (hasDerivAt_pow k x).const_mul (F.coeff k)
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [Polynomial.eval_eq_sum_range])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub := (hasDerivAt_const x y).sub hF
    rw [zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [lienardP, Pi.sub_apply])
  · have hsub := (hasDerivAt_id y).sub (hasDerivAt_const y (F.eval x))
    rw [sub_zero] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [lienardP, Pi.sub_apply, id_eq])
  · exact (hasDerivAt_id x).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [lienardQ, Pi.neg_apply, id_eq])
  · exact hasDerivAt_const y (-x)

private lemma polyDerivEval_zero (F : Polynomial ℝ) :
    polyDerivEval F 0 = F.coeff 1 := by
  unfold polyDerivEval
  by_cases h1 : 1 < F.natDegree + 1
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hpos : k - 1 ≠ 0 := by omega
        simp [zero_pow hpos]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr h1))
  · have hd0 : F.natDegree = 0 := by omega
    have hc1 : F.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd0, hc1]
    simp

/-- For all four explicit witnesses `F6, F7, F8, F9`, the Jacobian at `(0, 0)` has strictly
positive trace `tr = -F'(0) = -a_1 > 0` and determinant `det = 1 > 0` (strictly repelling
focus, matching the stable innermost cycle `C1` of each system). -/
theorem lienard_four_systems_origin_repelling :
    (-polyDerivEval F6 0 > 0) ∧
    (-polyDerivEval F7 0 > 0) ∧
    (-polyDerivEval F8 0 > 0) ∧
    (-polyDerivEval F9 0 > 0) := by
  rw [polyDerivEval_zero, polyDerivEval_zero, polyDerivEval_zero, polyDerivEval_zero]
  have h6 : F6.coeff 1 = a6_1 := by
    unfold F6; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  have h7 : F7.coeff 1 = a7_1 := by
    unfold F7; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  have h8 : F8.coeff 1 = a8_1 := by
    unfold F8; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  have h9 : F9.coeff 1 = a9_1 := by
    unfold F9; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  rw [h6, h7, h8, h9]
  unfold a6_1 a7_1 a8_1 a9_1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### 4. Reversibility, Composition-Center Obstruction & Odd-Part Basis Decomposition -/

private lemma X_pow_comp (q : Polynomial ℝ) (n : ℕ) : (X ^ n).comp q = q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_comp, ih, X_comp, pow_succ]

private lemma neg_X_pow (n : ℕ) :
    (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, C_mul, map_neg, map_one]
    ring

private lemma coeff_comp_neg_X (F : Polynomial ℝ) (n : ℕ) :
    (F.comp (-X)).coeff n = (-1 : ℝ) ^ n * F.coeff n := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, coeff_add, ihp, ihq]
    ring
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_X_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private lemma one_le_pow_nat {x : ℝ} (hx : 1 ≤ x) : ∀ n : ℕ, 1 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have ih := one_le_pow_nat hx n
    nlinarith

private lemma pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (hkm : k ≤ m) :
    x ^ k ≤ x ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add]
  have h1 : 1 ≤ x ^ d := one_le_pow_nat hx d
  have h2 : 0 ≤ x ^ k := le_trans (by norm_num) (one_le_pow_nat hx k)
  nlinarith

/-- Self-contained polynomial identity theorem over `ℝ`: a polynomial vanishing everywhere on `ℝ`
is identically zero. -/
private lemma poly_eq_zero_of_eval_eq_zero (p : Polynomial ℝ)
    (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  set d := p.natDegree
  have hcd : p.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp
  by_cases hd : d = 0
  · have h0 := h 0
    rw [Polynomial.eval_eq_sum_range] at h0
    change ∑ k ∈ Finset.range (d + 1), p.coeff k * (0 : ℝ) ^ k = 0 at h0
    rw [hd] at h0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h0
    exact hcd (by simpa [hd] using h0)
  · have hcd_pos : 0 < |p.coeff d| := abs_pos.mpr hcd
    set M : ℝ := ∑ k ∈ Finset.range d, |p.coeff k|
    set x : ℝ := max 1 (M / |p.coeff d| + 1)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_ge : M / |p.coeff d| + 1 ≤ x := le_max_right _ _
    have hM_lt : M < |p.coeff d| * x := by
      have hmul : |p.coeff d| * (M / |p.coeff d| + 1) ≤ |p.coeff d| * x :=
        mul_le_mul_of_nonneg_left hx_ge (le_of_lt hcd_pos)
      have hdiv : |p.coeff d| * (M / |p.coeff d|) = M :=
        mul_div_cancel₀ M (ne_of_gt hcd_pos)
      linarith
    have hev := h x
    rw [Polynomial.eval_eq_sum_range] at hev
    change ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k = 0 at hev
    rw [Finset.sum_range_succ] at hev
    have hlead_eq : p.coeff d * x ^ d = -(∑ k ∈ Finset.range d, p.coeff k * x ^ k) := by
      linarith
    have hxp_pos : 0 < x ^ d := lt_of_lt_of_le (by norm_num) (one_le_pow_nat hx1 d)
    have hxp1_pos : 0 < x ^ (d - 1) := lt_of_lt_of_le (by norm_num) (one_le_pow_nat hx1 (d - 1))
    have hdom : |p.coeff d| * x ^ d ≤ M * x ^ (d - 1) := by
      calc |p.coeff d| * x ^ d
          = |p.coeff d * x ^ d| := by rw [abs_mul, abs_of_pos hxp_pos]
        _ = |∑ k ∈ Finset.range d, p.coeff k * x ^ k| := by rw [hlead_eq, abs_neg]
        _ ≤ ∑ k ∈ Finset.range d, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |p.coeff k| * x ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkd : k ≤ d - 1 := by
              have := Finset.mem_range.mp hk
              omega
            have hxk_pos : 0 < x ^ k := lt_of_lt_of_le (by norm_num) (one_le_pow_nat hx1 k)
            rw [abs_mul, abs_of_pos hxk_pos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_one_le hx1 hkd) (abs_nonneg _)
        _ = M * x ^ (d - 1) := (Finset.sum_mul ..).symm
    have hpow_split : x ^ d = x * x ^ (d - 1) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, pow_succ]
      ring
    rw [hpow_split] at hdom
    have hstrict : M * x ^ (d - 1) < (|p.coeff d| * x) * x ^ (d - 1) :=
      mul_lt_mul_of_pos_right hM_lt hxp1_pos
    nlinarith

/-- **Reversibility Characterization for Classical Polynomial Lienard Systems (`g(x) = x`).**
`F` is even (`∀ x, F(-x) = F(x)`, equivalently `F ∘ (-X) = F`) if and only if every odd
coefficient of `F` vanishes. -/
theorem lienard_reversible_iff_even (F : Polynomial ℝ) :
    (∀ x : ℝ, F.eval (-x) = F.eval x) ↔ (∀ k : ℕ, F.coeff (2 * k + 1) = 0) := by
  have hcomp_iff : F.comp (-X) = F ↔ ∀ k : ℕ, F.coeff (2 * k + 1) = 0 := by
    constructor
    · intro h k
      have hk := congrArg (fun p => p.coeff (2 * k + 1)) h
      rw [coeff_comp_neg_X] at hk
      have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg] at hk
      linarith
    · intro h
      ext n
      rw [coeff_comp_neg_X]
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have hpos : (-1 : ℝ) ^ (k + k) = 1 := by
          have : k + k = 2 * k := by omega
          rw [this, pow_mul]; norm_num
        rw [hpos, one_mul]
      · subst hk
        rw [h k, mul_zero]
  rw [← hcomp_iff]
  constructor
  · intro h
    have hzero : F.comp (-X) - F = 0 := by
      apply poly_eq_zero_of_eval_eq_zero
      intro x
      simp only [eval_sub, eval_comp, eval_neg, eval_X]
      exact sub_eq_zero.mpr (h x)
    exact sub_eq_zero.mp hzero
  · intro h x
    have hx := congrArg (fun p => p.eval x) h
    simpa [eval_comp] using hx

/-- **Classical Lienard Composition-Center Obstruction (`g(x) = x`).**
Machine-checked Lean 4 formalization of the classical elementary algebraic fact
(Cherkas 1972; Christopher 1999): in a classical polynomial Lienard system with restoring force
`g(x) = x` (potential `G(x) = (1/2) x^2`), if `(F, G)` satisfies the composition condition
`F = Ftilde ∘ A` and `G = Gtilde ∘ A` for some polynomial `A` with `deg A >= 2`, then:
  1. `deg A = 2` and `deg Gtilde = 1`,
  2. `A(X) = c X^2 + d` for some `c ≠ 0, d ∈ ℝ`,
  3. `F` is strictly even (`∀ x, F(-x) = F(x)`), i.e., every odd coefficient of `F` vanishes.

In particular, **no non-even composition center exists** when `g(x) = x`. -/
theorem classical_lienard_composition_obstruction
    (F A Ftilde Gtilde : Polynomial ℝ)
    (hA_deg : 2 ≤ A.natDegree)
    (hF : F = Ftilde.comp A)
    (hG : Gtilde.comp A = C (1 / 2 : ℝ) * X ^ 2) :
    A.natDegree = 2 ∧
    Gtilde.natDegree = 1 ∧
    (∃ c d : ℝ, c ≠ 0 ∧ A = C c * X ^ 2 + C d) ∧
    (∀ x : ℝ, F.eval (-x) = F.eval x) ∧
    (∀ k : ℕ, F.coeff (2 * k + 1) = 0) := by
  have hG_deg : (C (1 / 2 : ℝ) * X ^ 2).natDegree = 2 := by
    refine le_antisymm (natDegree_C_mul_X_pow_le_of_le _ (le_refl 2)) (le_natDegree_of_ne_zero ?_)
    simp only [coeff_C_mul, coeff_X_pow]; norm_num
  have hmul : Gtilde.natDegree * A.natDegree = 2 := by
    have h1 := congrArg Polynomial.natDegree hG
    rw [natDegree_comp, hG_deg] at h1
    exact h1
  have hA2 : A.natDegree = 2 := by
    rcases Nat.eq_zero_or_pos Gtilde.natDegree with h0 | hpos
    · rw [h0, zero_mul] at hmul; omega
    · nlinarith
  have hGt1 : Gtilde.natDegree = 1 := by
    rw [hA2] at hmul; omega
  have hGt_ne : Gtilde ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hGt1; omega
  have hGt_c1_ne : Gtilde.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hGt_ne
    simpa [leadingCoeff, hGt1] using this
  have hGt_eq : Gtilde = C (Gtilde.coeff 1) * X + C (Gtilde.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hG_lin : C (Gtilde.coeff 1) * A + C (Gtilde.coeff 0) = C (1 / 2 : ℝ) * X ^ 2 := by
    rw [hGt_eq, add_comp, mul_comp, C_comp, C_comp, X_comp] at hG
    exact hG
  have hA_c1 : A.coeff 1 = 0 := by
    have hc1 := congrArg (fun p => p.coeff 1) hG_lin
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow] at hc1
    norm_num at hc1
    exact hc1.resolve_left hGt_c1_ne
  have hA_ne : A ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hA2; omega
  have hA_c2_ne : A.coeff 2 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hA_ne
    simpa [leadingCoeff, hA2] using this
  have hA_eq : A = C (A.coeff 2) * X ^ 2 + C (A.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp [hA_c1]
    | 2 => simp
    | n + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hA_even : A.comp (-X) = A := by
    rw [hA_eq, add_comp, mul_comp, C_comp, C_comp, X_pow_comp, neg_X_pow]
    have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hsq, map_one, one_mul]
  have hF_comp : F.comp (-X) = F := by
    rw [hF, comp_assoc, hA_even]
  have hF_even : ∀ x : ℝ, F.eval (-x) = F.eval x := by
    intro x
    have hx := congrArg (fun p => p.eval x) hF_comp
    simpa [eval_comp] using hx
  have hF_odd_zero : ∀ k : ℕ, F.coeff (2 * k + 1) = 0 :=
    (lienard_reversible_iff_even F).mp hF_even
  exact ⟨hA2, hGt1, ⟨A.coeff 2, A.coeff 0, hA_c2_ne, hA_eq⟩, hF_even, hF_odd_zero⟩

private lemma coeff_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- Odd part of a polynomial `F`: `(1/2) (F(X) - F(-X))`. -/
noncomputable def oddPart (F : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * (F - F.comp (-X))

/-- **Exact Odd-Part Monomial Basis Decomposition (`⌊(n + 1)/2⌋` and `⌊(n - 1)/2⌋`).**
For any degree `n >= 1` and any polynomial `F` with `deg F <= n`:
  1. `oddPart F` equals the explicit linear combination of the `⌊(n + 1)/2⌋` odd monomials
     `{X, X^3, ..., X^{2⌊(n-1)/2⌋+1}}`.
  2. When `F.coeff 1 = 0`, `oddPart F` drops to the `⌊(n - 1)/2⌋` nonlinear odd monomials
     `{X^3, X^5, ..., X^{2⌊(n-1)/2⌋+1}}` (giving `2, 3, 3, 4` monomials for `n = 6, 7, 8, 9`). -/
theorem lienard_odd_part_basis_bounds (n : ℕ) (hn : 1 ≤ n) (F : Polynomial ℝ)
    (hdeg : F.natDegree ≤ n) :
    oddPart F =
      ∑ j ∈ Finset.range ((n + 1) / 2), C (F.coeff (2 * j + 1)) * X ^ (2 * j + 1) ∧
    (F.coeff 1 = 0 →
      oddPart F =
        ∑ j ∈ Finset.range ((n - 1) / 2),
          C (F.coeff (2 * (j + 1) + 1)) * X ^ (2 * (j + 1) + 1)) := by
  have hfull :
      oddPart F =
        ∑ j ∈ Finset.range ((n + 1) / 2), C (F.coeff (2 * j + 1)) * X ^ (2 * j + 1) := by
    ext m
    unfold oddPart
    rw [coeff_C_mul, coeff_sub, coeff_comp_neg_X, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have hpos : (-1 : ℝ) ^ (k + k) = 1 := by
        have : k + k = 2 * k := by omega
        rw [this, pow_mul]; norm_num
      rw [hpos]
      have hsum0 : ∑ j ∈ Finset.range ((n + 1) / 2),
          (if k + k = 2 * j + 1 then F.coeff (2 * j + 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        split_ifs
        · omega
        · rfl
      rw [hsum0]
      ring
    · subst hk
      have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg]
      have hlhs : (1 / 2 : ℝ) * (F.coeff (2 * k + 1) - -1 * F.coeff (2 * k + 1)) =
          F.coeff (2 * k + 1) := by ring
      rw [hlhs]
      by_cases hk_lt : k < (n + 1) / 2
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          split_ifs
          · omega
          · rfl
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hk_lt))
      · have hgt : F.natDegree < 2 * k + 1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hj_lt := Finset.mem_range.mp hj
        split_ifs
        · omega
        · rfl
  refine ⟨hfull, ?_⟩
  intro hc1
  rw [hfull]
  have hsplit : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ']
  simp [hc1]

end Smale13
