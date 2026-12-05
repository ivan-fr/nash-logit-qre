import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Matrix.Block

/-!
# Logit Quantal Response Equilibrium: Core Definitions and Elementary Properties

First-principles definitions for:
- Probability vectors (`IsProbVec`) and the softmax map (`softmax`)
- Logistic sigmoid (`sigma`) and its monotonicity, inverse, and derivative
- Bimatrix games `(A, B)`: Nash equilibria (`IsNash`), strict dominance,
  heterogeneous and homogeneous Logit QRE (`IsLogitQREHet`, `IsLogitQRE`),
  and Jacobian regularity (`qreJacobian`, `IsRegularLogitQREHet`, `IsRegularLogitQRE`)
- Three-player binary (`2 × 2 × 2`) Logit QRE (`IsLogitQRE3`)
-/

namespace LogitQRE

open Matrix Finset

/-- A real vector `p : Fin n → ℝ` is a probability distribution on `Fin n`. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The standard softmax (logit choice) map on `Fin n → ℝ`. -/
noncomputable def softmax {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (v i) / ∑ j, Real.exp (v j)

lemma sum_exp_pos {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (v j) := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  exact Finset.sum_pos (fun j _ => Real.exp_pos (v j)) ⟨i₀, Finset.mem_univ i₀⟩

lemma softmax_pos {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 < softmax v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  exact div_pos (Real.exp_pos (v i)) (sum_exp_pos v)

lemma softmax_nonneg {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 ≤ softmax v i :=
  (softmax_pos v i).le

lemma softmax_sum_one {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    ∑ i : Fin n, softmax v i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos v))

lemma softmax_isProbVec {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    IsProbVec (softmax v) :=
  ⟨softmax_nonneg v, softmax_sum_one v⟩

lemma softmax_lt_one {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : j ≠ i) :
    softmax v i < 1 := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold softmax
  rw [div_lt_one (sum_exp_pos v)]
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have h1 : Real.exp (v i) + Real.exp (v j) ≤ ∑ k : Fin n, Real.exp (v k) := by
    calc
      Real.exp (v i) + Real.exp (v j)
          = ∑ k ∈ ({i, j} : Finset (Fin n)), Real.exp (v k) := by
              rw [Finset.sum_pair hij.symm]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), Real.exp (v k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (Real.exp_pos _).le)
  linarith [Real.exp_pos (v j)]

lemma softmax_shift_invariant {n : ℕ} (v : Fin n → ℝ) (c : ℝ) :
    softmax (fun i => v i + c) = softmax v := by
  funext i
  unfold softmax
  have hexp : ∀ j : Fin n, Real.exp (v j + c) = Real.exp (v j) * Real.exp c :=
    fun j => Real.exp_add (v j) c
  simp_rw [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))

lemma softmax_ratio {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    softmax v i / softmax v j = Real.exp (v i - v j) := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold softmax
  have hZ : ∑ k : Fin n, Real.exp (v k) ≠ 0 := ne_of_gt (sum_exp_pos v)
  rw [div_div_div_cancel_right₀ hZ, Real.exp_sub]

/-- Characterization of `p = softmax v` via positive weights proportional to `exp (v i)`. -/
lemma eq_softmax_of_ratio {n : ℕ} [Nonempty (Fin n)] (p v : Fin n → ℝ)
    (hsum : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i)
    (hratio : ∀ i j, p i / p j = Real.exp (v i - v j)) :
    p = softmax v := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  funext i
  have hp0 : p i₀ ≠ 0 := ne_of_gt (hpos i₀)
  have hpi : ∀ j, p j = p i₀ * Real.exp (v j - v i₀) := by
    intro j
    have h := hratio j i₀
    rw [div_eq_iff hp0] at h
    linarith
  have hsum_eq : p i₀ * ∑ j : Fin n, Real.exp (v j - v i₀) = 1 := by
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin n, p i₀ * Real.exp (v j - v i₀)
          = ∑ j : Fin n, p j := Finset.sum_congr rfl fun j _ => (hpi j).symm
      _ = 1 := hsum
  have hpi_form : p i = Real.exp (v i - v i₀) / ∑ j : Fin n, Real.exp (v j - v i₀) := by
    have hS : ∑ j : Fin n, Real.exp (v j - v i₀) ≠ 0 :=
      ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i₀, Finset.mem_univ i₀⟩)
    rw [eq_div_iff hS, hpi i]
    calc
      p i₀ * Real.exp (v i - v i₀) * ∑ j : Fin n, Real.exp (v j - v i₀)
          = (p i₀ * ∑ j : Fin n, Real.exp (v j - v i₀)) * Real.exp (v i - v i₀) := by ring
      _ = Real.exp (v i - v i₀) := by rw [hsum_eq, one_mul]
  rw [hpi_form]
  have hshift := congrFun (softmax_shift_invariant v (-v i₀)) i
  simpa [softmax, sub_eq_add_neg] using hshift

/-- The logistic sigmoid function `σ(t) = (1 + e^{-t})⁻¹`. -/
noncomputable def sigma (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

lemma sigma_pos (t : ℝ) : 0 < sigma t := by
  unfold sigma
  positivity

lemma sigma_lt_one (t : ℝ) : sigma t < 1 := by
  unfold sigma
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-t)]

lemma one_sub_sigma (t : ℝ) : 1 - sigma t = Real.exp (-t) * sigma t := by
  unfold sigma
  have hpos : (1 + Real.exp (-t)) ≠ 0 := by positivity
  field_simp [hpos]
  ring

lemma one_sub_sigma_eq_sigma_neg (t : ℝ) : 1 - sigma t = sigma (-t) := by
  unfold sigma
  have h1 : (1 + Real.exp (-t)) ≠ 0 := by positivity
  have h2 : (1 + Real.exp (- -t)) ≠ 0 := by positivity
  rw [neg_neg]
  field_simp [h1, h2]
  have hmul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

lemma sigma_eq_div_exp (t : ℝ) : sigma t = Real.exp t / (Real.exp t + 1) := by
  unfold sigma
  have h1 : (1 + Real.exp (-t)) ≠ 0 := by positivity
  have h2 : (Real.exp t + 1) ≠ 0 := by positivity
  rw [inv_eq_one_div, div_eq_div_iff h1 h2]
  have hmul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

lemma softmax_fin2_zero (v : Fin 2 → ℝ) :
    softmax v 0 = sigma (v 0 - v 1) := by
  unfold softmax sigma
  rw [Fin.sum_univ_two]
  have h1 : Real.exp (v 0) + Real.exp (v 1) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-(v 0 - v 1)) ≠ 0 := by positivity
  rw [inv_eq_one_div, div_eq_div_iff h1 h2]
  have hexp : Real.exp (v 0) * Real.exp (-(v 0 - v 1)) = Real.exp (v 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

lemma softmax_fin2_one (v : Fin 2 → ℝ) :
    softmax v 1 = 1 - sigma (v 0 - v 1) := by
  have hsum := softmax_sum_one v
  rw [Fin.sum_univ_two, softmax_fin2_zero] at hsum
  linarith

lemma sigma_eq_iff_log {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x = sigma t ↔ t = Real.log (x / (1 - x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : x * (1 + Real.exp (-t)) = 1 := by
      rw [h, sigma, inv_mul_cancel₀ hden]
    have hexp : Real.exp (-t) = (1 - x) / x := by
      field_simp [ne_of_gt hx0]
      linarith
    have hexpt : Real.exp t = x / (1 - x) := by
      have : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [this, hexp, inv_div]
    rw [← hexpt, Real.log_exp]
  · intro ht
    have hexpt : Real.exp t = x / (1 - x) := by
      rw [ht, Real.exp_log (div_pos hx0 h1x)]
    have hexpneg : Real.exp (-t) = (1 - x) / x := by
      rw [Real.exp_neg, hexpt, inv_div]
    unfold sigma
    rw [hexpneg]
    field_simp [ne_of_gt hx0]
    ring

lemma strictMono_sigma : StrictMono sigma := by
  intro a b hab
  unfold sigma
  have ha : 0 < 1 + Real.exp (-a) := by positivity
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  rw [inv_lt_inv₀ ha hb]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

lemma continuous_sigma : Continuous sigma := by
  unfold sigma
  exact Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun t => ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-t))))

lemma hasDerivAt_sigma (t : ℝ) :
    HasDerivAt sigma (sigma t * (1 - sigma t)) t := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have hneg : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t hneg
    simpa using hexp.const_add 1
  have hden : 1 + Real.exp (-t) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-t)))
  have hinv : HasDerivAt (fun s => (1 + Real.exp (-s))⁻¹)
      (-(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t :=
    h1.inv hden
  change HasDerivAt (fun s => (1 + Real.exp (-s))⁻¹) (sigma t * (1 - sigma t)) t
  convert hinv using 1
  rw [one_sub_sigma]
  unfold sigma
  field_simp [hden]

/-! ### Bimatrix Game Equilibria (Nash & Logit QRE) -/

/-- Heterogeneous-precision Logit QRE of a bimatrix game `(A, B)`. -/
def IsLogitQREHet {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  p = softmax (lam1 • A.mulVec q) ∧ q = softmax (lam2 • Bᵀ.mulVec p)

/-- Standard (homogeneous-precision) Logit QRE of a bimatrix game `(A, B)`. -/
def IsLogitQRE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsLogitQREHet A B lam lam p q

/-- Nash equilibrium of a bimatrix game `(A, B)`. -/
def IsNash {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsProbVec p ∧ IsProbVec q ∧
    (∀ i : Fin m, A.mulVec q i ≤ p ⬝ᵥ A.mulVec q) ∧
    (∀ j : Fin n, Bᵀ.mulVec p j ≤ q ⬝ᵥ Bᵀ.mulVec p)

/-- Row `i₀` strictly dominates row `i₁` for Player 1 in payoff matrix `A`. -/
def StrictlyDominatesRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i₀ i₁ : Fin m) : Prop :=
  ∀ j : Fin n, A i₁ j < A i₀ j

/-- Column `j₀` strictly dominates column `j₁` for Player 2 in payoff matrix `B`. -/
def StrictlyDominatesCol {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (j₀ j₁ : Fin n) : Prop :=
  ∀ i : Fin m, B i j₁ < B i j₀

/-- A strictly dominated row receives zero probability in any Nash equilibrium. -/
lemma nash_strictlyDominatedRow_eq_zero {m n : ℕ} [Nonempty (Fin n)]
    {A B : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hN : IsNash A B p q) {i₀ i₁ : Fin m} (hdom : StrictlyDominatesRow A i₀ i₁) :
    p i₁ = 0 := by
  rcases hN with ⟨⟨hp_nn, hp_sum⟩, ⟨hq_nn, hq_sum⟩, hp_br, _⟩
  have hstrict : A.mulVec q i₁ < A.mulVec q i₀ := by
    simp only [Matrix.mulVec, dotProduct]
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), A i₁ j * q j ≤ A i₀ j * q j :=
      fun j _ => mul_le_mul_of_nonneg_right (hdom j).le (hq_nn j)
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin n)), A i₁ j * q j < A i₀ j * q j := by
      by_contra h
      push Not at h
      have hq0 : ∀ j : Fin n, q j = 0 := by
        intro j
        by_contra hqj
        have hpos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hqj)
        have hlt := mul_lt_mul_of_pos_right (hdom j) hpos
        linarith [h j (Finset.mem_univ j)]
      simp [hq0] at hq_sum
    exact Finset.sum_lt_sum hle hex
  by_contra hpi1
  have hpi1_pos : 0 < p i₁ := lt_of_le_of_ne (hp_nn i₁) (Ne.symm hpi1)
  have hmax : p ⬝ᵥ A.mulVec q < A.mulVec q i₀ := by
    -- Wait: compare p ⬝ᵥ (A.mulVec q) against the max over i? Easier:
    -- since ∀ i, A.mulVec q i ≤ p ⬝ᵥ A.mulVec q, we have A.mulVec q i₁ < p ⬝ᵥ A.mulVec q
    -- which contradicts ∑ p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) = 0!
    exfalso
    have hgap_nn : ∀ i : Fin m, 0 ≤ p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
      fun i => mul_nonneg (hp_nn i) (sub_nonneg.mpr (hp_br i))
    have hgap_pos : 0 < p i₁ * (p ⬝ᵥ A.mulVec q - A.mulVec q i₁) :=
      mul_pos hpi1_pos (sub_pos.mpr (lt_of_lt_of_le hstrict (hp_br i₀)))
    have hsum_pos : 0 < ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
      Finset.sum_pos' (fun i _ => hgap_nn i) ⟨i₁, Finset.mem_univ i₁, hgap_pos⟩
    have hsum_zero : ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      change p ⬝ᵥ A.mulVec q - p ⬝ᵥ A.mulVec q = 0
      ring
    linarith
  linarith [hp_br i₀]

/-! ### Softmax Jacobian and Regularity of Logit QRE -/

/-- The Jacobian matrix `diag(x) - x xᵀ` of `softmax` evaluated at `x = softmax v`. -/
def softmaxJac {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => x i * ((if i = k then (1 : ℝ) else 0) - x k)

lemma softmaxJac_mulVec {n : ℕ} (x w : Fin n → ℝ) (i : Fin n) :
    (softmaxJac x).mulVec w i = x i * (w i - ∑ k : Fin n, x k * w k) := by
  simp only [Matrix.mulVec, dotProduct, softmaxJac]
  have h1 : ∑ k : Fin n, x i * ((if i = k then (1 : ℝ) else 0) - x k) * w k
      = x i * ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) * w k - x k * w k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, Finset.sum_sub_distrib]
  congr 1
  simp

/-- The Logit QRE fixed-point residual map
`G(p, q) = (p - softmax(λ₁ A q), q - softmax(λ₂ Bᵀ p))`. -/
noncomputable def qreResidual {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (z : Fin m ⊕ Fin n → ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim
    (fun i => z (Sum.inl i) - softmax (lam1 • A.mulVec (fun j => z (Sum.inr j))) i)
    (fun j => z (Sum.inr j) - softmax (lam2 • Bᵀ.mulVec (fun i => z (Sum.inl i))) j)

/-- The exact `(m + n) × (m + n)` Jacobian matrix of `qreResidual` at `(p, q)`. -/
def qreJacobian {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin m) (Fin m) ℝ)
    (-(lam1 • (softmaxJac p * A)))
    (-(lam2 • (softmaxJac q * Bᵀ)))
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- A heterogeneous Logit QRE `(p, q)` is regular if `det (qreJacobian A B lam1 lam2 p q) ≠ 0`. -/
def IsRegularLogitQREHet {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsLogitQREHet A B lam1 lam2 p q ∧ (qreJacobian A B lam1 lam2 p q).det ≠ 0

/-- A homogeneous Logit QRE `(p, q)` is regular if `det (qreJacobian A B lam lam p q) ≠ 0`. -/
def IsRegularLogitQRE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsRegularLogitQREHet A B lam lam p q

/-- Kernel criterion for Jacobian regularity: if `J *ᵥ z = 0 → z = 0`, then `J.det ≠ 0`. -/
lemma det_ne_zero_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hker : ∀ z : ι → ℝ, J.mulVec z = 0 → z = 0) :
    J.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toLin' J) := by
    intro x y hxy
    have hsub : J.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hker (x - y) hsub)
  have hbij : Function.Bijective (Matrix.toLin' J) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' J) hbij
  let K : Matrix ι ι ℝ := LinearMap.toMatrix' (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hKJ : K * J = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (K * J).mulVec v = (1 : Matrix ι ι ℝ).mulVec v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hK : K.mulVec (J.mulVec v) = e.symm (e v) := by
      change Matrix.toLin' K (Matrix.toLin' J v) = e.symm (e v)
      simp [K, e]
    rw [hK, e.symm_apply_apply]
  have hdet : K.det * J.det = 1 := by
    rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  intro hJ
  rw [hJ, mul_zero] at hdet
  exact zero_ne_one hdet

/-! ### Three-Player Binary (`2 × 2 × 2`) Logit QRE -/

/-- Player 1 expected payoff in a `2 × 2 × 2` game. -/
def payoff3_1 (U1 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (p2 p3 : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, U1 i j k * p2 j * p3 k

/-- Player 2 expected payoff in a `2 × 2 × 2` game. -/
def payoff3_2 (U2 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (p1 p3 : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  ∑ i : Fin 2, ∑ k : Fin 2, U2 i j k * p1 i * p3 k

/-- Player 3 expected payoff in a `2 × 2 × 2` game. -/
def payoff3_3 (U3 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (p1 p2 : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, U3 i j k * p1 i * p2 j

/-- Logit QRE of a three-player binary (`2 × 2 × 2`) game at precision `lam`. -/
def IsLogitQRE3 (U1 U2 U3 : Fin 2 → Fin 2 → Fin 2 → ℝ) (lam : ℝ)
    (p1 p2 p3 : Fin 2 → ℝ) : Prop :=
  p1 = softmax (lam • payoff3_1 U1 p2 p3) ∧
  p2 = softmax (lam • payoff3_2 U2 p1 p3) ∧
  p3 = softmax (lam • payoff3_3 U3 p1 p2)

end LogitQRE
