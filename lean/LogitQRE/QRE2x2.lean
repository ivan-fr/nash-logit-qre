import LogitQRE.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Theorem 1: Sharp Upper Bound for `2 × 2` Logit QRE (`≤ 3`)

For ANY `2 × 2` bimatrix game `(A, B)` and ANY (possibly heterogeneous) rationality
parameters `lam1, lam2 : ℝ`, the set of Logit QREs has cardinality at most `3`.

The proof uses a zero-case-split log-concavity argument:
1. Any Logit QRE `((x, 1-x), (y, 1-y))` satisfies `x ∈ (0, 1)`, `y = σ(b x + c)`,
   and `h(x) = a₀ + a σ(b x + c) - log(x / (1 - x)) = 0`.
2. If `a * b ≤ 0`, then `h'(x) < 0` on `(0, 1)`, giving at most 1 root.
3. If `a * b > 0`, then `h'(x) = 0 ↔ Φ(x) = log((a b)⁻¹)` where
   `Φ(x) = log x + log(1 - x) + log(y(x)) + log(1 - y(x))`.
   Its derivative `Φ'(x) = 1/x - 1/(1 - x) + b - 2 b σ(b x + c)` is strictly decreasing
   on `(0, 1)`, so Rolle's theorem applied twice gives at most 2 zeros of `h'`
   and at most 3 zeros of `h`.
-/

namespace LogitQRE

open Set Matrix

section Helpers

/-- If `f` is differentiable on `(0, 1)` with derivative `f'`, and `x₁ < x₂` in `(0, 1)`
satisfy `f x₁ = f x₂`, then there exists `c ∈ (x₁, x₂)` with `f' c = 0`. -/
private lemma rolle_Ioo {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (0 : ℝ) 1)
    (hlt : x₁ < x₂) (heq : f x₁ = f x₂) :
    ∃ c ∈ Ioo x₁ x₂, f' c = 0 := by
  have hsub : Icc x₁ x₂ ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le hx₁.1 hx.1, lt_of_le_of_lt hx.2 hx₂.2⟩
  have hcont : ContinuousOn f (Icc x₁ x₂) := fun x hx =>
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  have hderiv' : ∀ x ∈ Ioo x₁ x₂, HasDerivAt f (f' x) x := fun x hx =>
    hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)
  exact exists_hasDerivAt_eq_zero hlt hcont heq hderiv'

/-- Extract 4 strictly increasing elements from a `Finset ℝ` of cardinality `≥ 4`. -/
private lemma exists_four_strictly_increasing {S : Finset ℝ} (hcard : 4 ≤ S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, ∃ x₄ ∈ S,
      x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ := by
  let e := S.orderIsoOfFin rfl
  have h0 : 0 < S.card := by omega
  have h1 : 1 < S.card := by omega
  have h2 : 2 < S.card := by omega
  have h3 : 3 < S.card := by omega
  refine ⟨e ⟨0, h0⟩, (e ⟨0, h0⟩).2, e ⟨1, h1⟩, (e ⟨1, h1⟩).2,
          e ⟨2, h2⟩, (e ⟨2, h2⟩).2, e ⟨3, h3⟩, (e ⟨3, h3⟩).2, ?_, ?_, ?_⟩
  · exact e.strictMono (show (⟨0, h0⟩ : Fin S.card) < ⟨1, h1⟩ by simp)
  · exact e.strictMono (show (⟨1, h1⟩ : Fin S.card) < ⟨2, h2⟩ by simp)
  · exact e.strictMono (show (⟨2, h2⟩ : Fin S.card) < ⟨3, h3⟩ by simp)

/-- Core 1D root bound: `h(x) = a₀ + a σ(b x + c) - log(x / (1 - x))` has at most 3
zeros in `(0, 1)` for arbitrary real parameters `a₀, a, b, c`. -/
theorem card_zeros_logit2x2_le_three (a₀ a b c : ℝ) (S : Finset ℝ)
    (hsub : ∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1)
    (hzero : ∀ x ∈ S, a₀ + a * sigma (b * x + c) - Real.log (x / (1 - x)) = 0) :
    S.card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ S.card := by omega
  obtain ⟨x₁, hx₁S, x₂, hx₂S, x₃, hx₃S, x₄, hx₄S, h12, h23, h34⟩ :=
    exists_four_strictly_increasing h4
  let h : ℝ → ℝ := fun x => a₀ + a * sigma (b * x + c) - Real.log (x / (1 - x))
  let h' : ℝ → ℝ := fun x =>
    a * b * sigma (b * x + c) * (1 - sigma (b * x + c)) - 1 / (x * (1 - x))
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have haff : HasDerivAt (fun t => b * t + c) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).add_const c
    have hsig : HasDerivAt (fun t => sigma (b * t + c))
        (sigma (b * x + c) * (1 - sigma (b * x + c)) * b) x :=
      HasDerivAt.comp (h₂ := sigma) x (hasDerivAt_sigma (b * x + c)) haff
    have hfirst : HasDerivAt (fun t => a₀ + a * sigma (b * t + c))
        (a * (sigma (b * x + c) * (1 - sigma (b * x + c)) * b)) x :=
      (hsig.const_mul a).const_add a₀
    have hlogx : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log (ne_of_gt hx0)
    have h1sub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hlog1x : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log (ne_of_gt hx1)).comp x h1sub
    have hlog_eq : ∀ᶠ t in nhds x, Real.log (t / (1 - t)) = Real.log t - Real.log (1 - t) := by
      have hopen : Ioo (0 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
      filter_upwards [hopen] with t ht
      exact Real.log_div (ne_of_gt ht.1) (ne_of_gt (sub_pos.mpr ht.2))
    have hlog : HasDerivAt (fun t => Real.log (t / (1 - t))) (x⁻¹ - (1 - x)⁻¹ * (-1)) x :=
      (hlogx.sub hlog1x).congr_of_eventuallyEq hlog_eq
    convert hfirst.sub hlog using 1
    dsimp only [h']
    have hxne : x ≠ 0 := ne_of_gt hx0
    have h1xne : 1 - x ≠ 0 := ne_of_gt hx1
    field_simp [hxne, h1xne]
    ring
  -- Rolle's theorem gives 3 strictly increasing zeros r₁ < r₂ < r₃ of h' in (0, 1)
  have hz1 : h x₁ = h x₂ := by dsimp only [h]; rw [hzero x₁ hx₁S, hzero x₂ hx₂S]
  have hz2 : h x₂ = h x₃ := by dsimp only [h]; rw [hzero x₂ hx₂S, hzero x₃ hx₃S]
  have hz3 : h x₃ = h x₄ := by dsimp only [h]; rw [hzero x₃ hx₃S, hzero x₄ hx₄S]
  obtain ⟨r₁, hr₁I, hr₁⟩ := rolle_Ioo hh_deriv (hsub x₁ hx₁S) (hsub x₂ hx₂S) h12 hz1
  obtain ⟨r₂, hr₂I, hr₂⟩ := rolle_Ioo hh_deriv (hsub x₂ hx₂S) (hsub x₃ hx₃S) h23 hz2
  obtain ⟨r₃, hr₃I, hr₃⟩ := rolle_Ioo hh_deriv (hsub x₃ hx₃S) (hsub x₄ hx₄S) h34 hz3
  have hr₁_in : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (hsub x₁ hx₁S).1 hr₁I.1, lt_trans hr₁I.2 (hsub x₂ hx₂S).2⟩
  have hr₂_in : r₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (hsub x₂ hx₂S).1 hr₂I.1, lt_trans hr₂I.2 (hsub x₃ hx₃S).2⟩
  have hr₃_in : r₃ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (hsub x₃ hx₃S).1 hr₃I.1, lt_trans hr₃I.2 (hsub x₄ hx₄S).2⟩
  have hr12 : r₁ < r₂ := lt_trans hr₁I.2 hr₂I.1
  have hr23 : r₂ < r₃ := lt_trans hr₂I.2 hr₃I.1
  -- Case split on sign of a * b
  by_cases hab : a * b ≤ 0
  · -- Case 1: a * b ≤ 0 implies h' r₁ < 0, contradicting h' r₁ = 0
    have hypos : 0 < sigma (b * r₁ + c) * (1 - sigma (b * r₁ + c)) :=
      mul_pos (sigma_pos _) (sub_pos.mpr (sigma_lt_one _))
    have hprod_le : a * b * sigma (b * r₁ + c) * (1 - sigma (b * r₁ + c)) ≤ 0 := by
      have : a * b * (sigma (b * r₁ + c) * (1 - sigma (b * r₁ + c))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hab hypos.le
      linarith
    have hinv_pos : 0 < 1 / (r₁ * (1 - r₁)) := by
      have h1 : 0 < r₁ * (1 - r₁) := mul_pos hr₁_in.1 (sub_pos.mpr hr₁_in.2)
      positivity
    dsimp only [h'] at hr₁
    linarith
  · -- Case 2: 0 < a * b; use strict log-concavity of Φ(x) = log(x(1-x)) + log(y(1-y))
    push Not at hab
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      exact lt_irrefl 0 hab
    let Φ : ℝ → ℝ := fun x =>
      Real.log x + Real.log (1 - x) +
      Real.log (sigma (b * x + c)) + Real.log (1 - sigma (b * x + c))
    let Φ' : ℝ → ℝ := fun x =>
      1 / x - 1 / (1 - x) + b - 2 * b * sigma (b * x + c)
    have hΦ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' x) x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      set y := sigma (b * x + c)
      have hy0 : 0 < y := sigma_pos _
      have hy1 : 0 < 1 - y := sub_pos.mpr (sigma_lt_one _)
      have hlogx : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log (ne_of_gt hx0)
      have hlog1x : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log (ne_of_gt hx1)).comp x (by simpa using (hasDerivAt_id x).const_sub 1)
      have haff : HasDerivAt (fun t => b * t + c) b x := by
        simpa using ((hasDerivAt_id x).const_mul b).add_const c
      have hy_deriv : HasDerivAt (fun t => sigma (b * t + c)) (y * (1 - y) * b) x :=
        HasDerivAt.comp (h₂ := sigma) x (hasDerivAt_sigma (b * x + c)) haff
      have hlogy : HasDerivAt (fun t => Real.log (sigma (b * t + c)))
          ((y * (1 - y) * b) / y) x :=
        hy_deriv.log (ne_of_gt hy0)
      have h1y_deriv : HasDerivAt (fun t => 1 - sigma (b * t + c)) (-(y * (1 - y) * b)) x := by
        simpa using hy_deriv.const_sub 1
      have hlog1y : HasDerivAt (fun t => Real.log (1 - sigma (b * t + c)))
          (-(y * (1 - y) * b) / (1 - y)) x :=
        h1y_deriv.log (ne_of_gt hy1)
      convert ((hlogx.add hlog1x).add hlogy).add hlog1y using 1
      have hyne : y ≠ 0 := ne_of_gt hy0
      have h1yne : 1 - y ≠ 0 := ne_of_gt hy1
      have hxne : x ≠ 0 := ne_of_gt hx0
      have h1xne : 1 - x ≠ 0 := ne_of_gt hx1
      have hty1 : y * (1 - y) * b / y = (1 - y) * b := by field_simp [hyne]
      have hty2 : -(y * (1 - y) * b) / (1 - y) = -(y * b) := by field_simp [h1yne]
      rw [hty1, hty2]
      dsimp only [Φ']
      change 1 / x - 1 / (1 - x) + b - 2 * b * y = _
      field_simp [hxne, h1xne]
      ring
    -- Every zero of h' in (0, 1) gives the same value Φ r = Real.log ((a * b)⁻¹)
    have hΦ_at_zero : ∀ r ∈ Ioo (0 : ℝ) 1, h' r = 0 → Φ r = Real.log ((a * b)⁻¹) := by
      intro r hr hr0
      have hr0pos : 0 < r := hr.1
      have hr1pos : 0 < 1 - r := sub_pos.mpr hr.2
      have hy0pos : 0 < sigma (b * r + c) := sigma_pos _
      have hy1pos : 0 < 1 - sigma (b * r + c) := sub_pos.mpr (sigma_lt_one _)
      have hprod : r * (1 - r) * sigma (b * r + c) * (1 - sigma (b * r + c)) = (a * b)⁻¹ := by
        dsimp only [h'] at hr0
        have hden : r * (1 - r) ≠ 0 := ne_of_gt (mul_pos hr0pos hr1pos)
        have h1 : a * b * sigma (b * r + c) * (1 - sigma (b * r + c)) = 1 / (r * (1 - r)) :=
          sub_eq_zero.mp hr0
        have h2 : a * b * (r * (1 - r) * sigma (b * r + c) * (1 - sigma (b * r + c))) = 1 := by
          have := congrArg (· * (r * (1 - r))) h1
          rw [div_mul_cancel₀ 1 hden] at this
          linarith
        exact eq_inv_of_mul_eq_one_right h2
      dsimp only [Φ]
      rw [← Real.log_mul (ne_of_gt hr0pos) (ne_of_gt hr1pos),
          ← Real.log_mul (ne_of_gt (mul_pos hr0pos hr1pos)) (ne_of_gt hy0pos),
          ← Real.log_mul (ne_of_gt (mul_pos (mul_pos hr0pos hr1pos) hy0pos)) (ne_of_gt hy1pos),
          hprod]
    have hΦ12 : Φ r₁ = Φ r₂ := by
      rw [hΦ_at_zero r₁ hr₁_in hr₁, hΦ_at_zero r₂ hr₂_in hr₂]
    have hΦ23 : Φ r₂ = Φ r₃ := by
      rw [hΦ_at_zero r₂ hr₂_in hr₂, hΦ_at_zero r₃ hr₃_in hr₃]
    -- Second application of Rolle's theorem gives s₁ < s₂ in (0, 1) with Φ' s₁ = Φ' s₂ = 0
    obtain ⟨s₁, hs₁I, hs₁⟩ := rolle_Ioo hΦ_deriv hr₁_in hr₂_in hr12 hΦ12
    obtain ⟨s₂, hs₂I, hs₂⟩ := rolle_Ioo hΦ_deriv hr₂_in hr₃_in hr23 hΦ23
    have hs₁_in : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hr₁_in.1 hs₁I.1, lt_trans hs₁I.2 hr₂_in.2⟩
    have hs₂_in : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hr₂_in.1 hs₂I.1, lt_trans hs₂I.2 hr₃_in.2⟩
    have hs12 : s₁ < s₂ := lt_trans hs₁I.2 hs₂I.1
    -- Strict monotonicity: Φ' s₂ < Φ' s₁
    have hterm1 : 1 / s₂ < 1 / s₁ := one_div_lt_one_div_of_lt hs₁_in.1 hs12
    have hterm2 : 1 / (1 - s₁) < 1 / (1 - s₂) :=
      one_div_lt_one_div_of_lt (sub_pos.mpr hs₂_in.2) (by linarith)
    have hterm3 : -(2 * b * sigma (b * s₂ + c)) < -(2 * b * sigma (b * s₁ + c)) := by
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · have harg : b * s₂ + c < b * s₁ + c := by
          have : b * s₂ < b * s₁ := mul_lt_mul_of_neg_left hs12 hb_neg
          linarith
        have hsig : sigma (b * s₂ + c) < sigma (b * s₁ + c) := strictMono_sigma harg
        have h2b : 0 < -(2 * b) := by linarith
        have hmul := mul_lt_mul_of_pos_left hsig h2b
        linarith
      · have harg : b * s₁ + c < b * s₂ + c := by
          have : b * s₁ < b * s₂ := mul_lt_mul_of_pos_left hs12 hb_pos
          linarith
        have hsig : sigma (b * s₁ + c) < sigma (b * s₂ + c) := strictMono_sigma harg
        have h2b : 0 < 2 * b := by linarith
        have hmul := mul_lt_mul_of_pos_left hsig h2b
        linarith
    have hΦ'_lt : Φ' s₂ < Φ' s₁ := by
      dsimp only [Φ']
      linarith
    linarith [hs₁, hs₂, hΦ'_lt]

end Helpers

/-- **Theorem 1 (`qre_2x2_at_most_three`):** For ANY `2 × 2` bimatrix game `(A, B)` and ANY
(possibly heterogeneous) rationality parameters `lam1, lam2 : ℝ`, every finite set of
Logit QREs has cardinality at most `3`. -/
theorem qre_2x2_at_most_three (A B : Matrix (Fin 2) (Fin 2) ℝ) (lam1 lam2 : ℝ)
    (S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQREHet A B lam1 lam2 pq.1 pq.2) :
    S.card ≤ 3 := by
  let a₀ : ℝ := lam1 * (A 0 1 - A 1 1)
  let a  : ℝ := lam1 * (A 0 0 - A 1 0 - A 0 1 + A 1 1)
  let b  : ℝ := lam2 * (B 0 0 - B 0 1 - B 1 0 + B 1 1)
  let c  : ℝ := lam2 * (B 1 0 - B 1 1)
  -- Express any 2x2 Logit QRE purely in terms of x = p 0
  have hchar : ∀ pq : (Fin 2 → ℝ) × (Fin 2 → ℝ), IsLogitQREHet A B lam1 lam2 pq.1 pq.2 →
      pq.1 0 ∈ Ioo (0 : ℝ) 1 ∧
      pq.1 1 = 1 - pq.1 0 ∧
      pq.2 0 = sigma (b * pq.1 0 + c) ∧
      pq.2 1 = 1 - sigma (b * pq.1 0 + c) ∧
      a₀ + a * sigma (b * pq.1 0 + c) - Real.log (pq.1 0 / (1 - pq.1 0)) = 0 := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    dsimp only at hp hq ⊢
    have hx0 : 0 < p 0 := by rw [hp]; exact softmax_pos _ 0
    have hx1 : p 0 < 1 := by rw [hp]; exact softmax_lt_one _ (by decide : (1 : Fin 2) ≠ 0)
    have hp1 : p 1 = 1 - p 0 := by
      have hsum : p 0 + p 1 = 1 := by
        rw [← Fin.sum_univ_two, hp]
        exact softmax_sum_one _
      linarith
    have hq0 : q 0 = sigma (b * p 0 + c) := by
      have h0 : q 0 = sigma ((lam2 • Bᵀ.mulVec p) 0 - (lam2 • Bᵀ.mulVec p) 1) := by
        rw [hq]
        exact softmax_fin2_zero _
      rw [h0]
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_two, hp1, b, c]
      ring
    have hq1 : q 1 = 1 - sigma (b * p 0 + c) := by
      have hsum : q 0 + q 1 = 1 := by
        rw [← Fin.sum_univ_two, hq]
        exact softmax_sum_one _
      linarith
    have hp0_eq : p 0 = sigma (a₀ + a * sigma (b * p 0 + c)) := by
      have h0 : p 0 = sigma ((lam1 • A.mulVec q) 0 - (lam1 • A.mulVec q) 1) := by
        rw [hp]
        exact softmax_fin2_zero _
      refine h0.trans ?_
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hq0, hq1, a₀, a]
      ring
    have hlog := (sigma_eq_iff_log hx0 hx1).mp hp0_eq
    exact ⟨⟨hx0, hx1⟩, hp1, hq0, hq1, sub_eq_zero.mpr hlog⟩
  -- Map S injectively into Finset ℝ via pq ↦ pq.1 0
  let proj : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun pq => pq.1 0
  have hinj : Set.InjOn proj (S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) := by
    intro pq₁ h₁ pq₂ h₂ heq
    have hc₁ := hchar pq₁ (hS pq₁ h₁)
    have hc₂ := hchar pq₂ (hS pq₂ h₂)
    have hx : pq₁.1 0 = pq₂.1 0 := heq
    ext i
    · fin_cases i
      · exact hx
      · change pq₁.1 1 = pq₂.1 1; rw [hc₁.2.1, hc₂.2.1, hx]
    · fin_cases i
      · change pq₁.2 0 = pq₂.2 0; rw [hc₁.2.2.1, hc₂.2.2.1, hx]
      · change pq₁.2 1 = pq₂.2 1; rw [hc₁.2.2.2.1, hc₂.2.2.2.1, hx]
  have hcard_eq : (S.image proj).card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard_eq]
  apply card_zeros_logit2x2_le_three a₀ a b c (S.image proj)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
    exact (hchar pq (hS pq hpq)).1
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
    exact (hchar pq (hS pq hpq)).2.2.2.2

/-- Set-cardinality form of Theorem 1: the set of all Logit QREs of any `2 × 2` game has
`encard ≤ 3` (hence is finite with `ncard ≤ 3`). -/
theorem qre_2x2_encard_le_three (A B : Matrix (Fin 2) (Fin 2) ℝ) (lam1 lam2 : ℝ) :
    {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQREHet A B lam1 lam2 pq.1 pq.2}.encard ≤ 3 := by
  let Q := {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQREHet A B lam1 lam2 pq.1 pq.2}
  change Q.encard ≤ 3
  by_cases hfin : Q.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast qre_2x2_at_most_three A B lam1 lam2 hfin.toFinset (fun pq hpq => hfin.mem_toFinset.mp hpq)
  · exfalso
    have hinf : Q.Infinite := hfin
    obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq 4
    have hle := qre_2x2_at_most_three A B lam1 lam2 S (fun pq hpq => hSsub hpq)
    omega

end LogitQRE
