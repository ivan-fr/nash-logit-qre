import LogitQRE.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Theorem 3: Exponential Separation for the Anti-Identity Game (`3^n - 2^(n+1) + 2`)

For EVERY integer `n ≥ 2`, consider the `n × n` symmetric anti-identity potential game
`A = B = -M • I_n` (`antiIdentity n M`), with explicit choice `M = exp (100 * n) > 0`.

We prove:
1. **Theorem 3 (`anti_identity_at_least_3pow_n`):** There exist at least `3^n - 2^(n+1) + 2`
   pairwise distinct **strictly regular** (`det J ≠ 0`) Logit QREs at `λ = 1`:
   - The symmetric interior equilibrium `p_i = q_i = 1 / n` (regular since `M > n`);
   - One strictly regular block-structured equilibrium for every ordered partition
     `(S, T, U)` of `Fin n` with `S.Nonempty` and `T.Nonempty` (`3^n - 2^(n+1) + 1` in total),
     constructed uniformly (for both `U = ∅` and `U.Nonempty`) via an explicit 6-variable
     Banach contraction (`ContractingWith (1/2)`) on a closed box in `Fin 6 → ℝ`,
     with strict regularity proved algebraically via exact 2×2 Schur reduction.
2. **Asymptotic Dominance Corollary (`anti_identity_beats_mcmullen_base`):** For every `n ≥ 4`,
   `(3 * Real.sqrt 3 / 2) ^ n < (3 ^ n - 2 ^ (n + 1) + 2 : ℕ)`, strictly surpassing McMullen's
   universal asymptotic Nash upper-bound base `(3√3 / 2)^n ≈ 2.5981^n`.
-/

namespace LogitQRE

open Matrix Finset Set

/-- The `n × n` anti-identity payoff matrix `(-M) • I_n`. -/
def antiIdentity (n : ℕ) (M : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-M) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Explicit parameter `M₀(n) = exp (100 * n)` for Theorem 3. -/
noncomputable def antiIdentityM (n : ℕ) : ℝ :=
  Real.exp (100 * (n : ℝ))

lemma antiIdentityM_pos (n : ℕ) : 0 < antiIdentityM n :=
  Real.exp_pos _

lemma antiIdentity_mulVec {n : ℕ} (M : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (antiIdentity n M).mulVec v i = -M * v i := by
  simp [antiIdentity, Matrix.neg_mulVec, Matrix.smul_mulVec]

lemma antiIdentity_transpose (n : ℕ) (M : ℝ) :
    (antiIdentity n M)ᵀ = antiIdentity n M := by
  simp [antiIdentity]

/-! ### Part 1: Elementary Exponential, Logarithm, and MVT Estimates -/

section ElementaryBounds

/-- For `x ≥ 0`, `x ^ 4 ≤ exp (4 * x)` (via `Real.add_one_le_exp`). -/
private lemma pow_four_le_exp_four_mul {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 ≤ Real.exp (4 * x) := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h4 : x ^ 4 ≤ (Real.exp x) ^ 4 := pow_le_pow_left₀ hx h1 4
  have hexp : (Real.exp x) ^ 4 = Real.exp (4 * x) := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

/-- Lower bound `M ≥ 390625 * n^4` for `M = exp (100 * n)`. -/
private lemma antiIdentityM_ge_poly {n : ℕ} (hn : 2 ≤ n) :
    390625 * (n : ℝ) ^ 4 ≤ antiIdentityM n := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h4 := pow_four_le_exp_four_mul (x := 25 * (n : ℝ)) (by positivity)
  have h100 : (4 : ℝ) * (25 * (n : ℝ)) = 100 * (n : ℝ) := by ring
  rw [h100] at h4
  have hpow : (25 * (n : ℝ)) ^ 4 = 390625 * (n : ℝ) ^ 4 := by ring
  unfold antiIdentityM
  linarith

/-- Decay bound `exp (-M / (4 * n)) ≤ 1 / (5 * M^3)` for `n ≥ 2`. -/
private lemma exp_neg_M_div_4n_le {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(antiIdentityM n / (4 * (n : ℝ)))) ≤ 1 / (5 * (antiIdentityM n) ^ 3) := by
  set M := antiIdentityM n
  have hM_pos : 0 < M := antiIdentityM_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_ge : 390625 * (n : ℝ) ^ 4 ≤ M := antiIdentityM_ge_poly hn
  have h4 := pow_four_le_exp_four_mul (x := M / (16 * (n : ℝ))) (by positivity)
  have hmul : 4 * (M / (16 * (n : ℝ))) = M / (4 * (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]; ring
  rw [hmul] at h4
  have hge5 : 5 * M ^ 3 ≤ (M / (16 * (n : ℝ))) ^ 4 := by
    have hrewrite : (M / (16 * (n : ℝ))) ^ 4 = M ^ 4 / (65536 * (n : ℝ) ^ 4) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hrewrite, le_div_iff₀ (by positivity)]
    have h5 : 5 * (65536 * (n : ℝ) ^ 4) ≤ M := by linarith
    have hM3_pos : 0 < M ^ 3 := by positivity
    nlinarith
  have hexp_ge : 5 * M ^ 3 ≤ Real.exp (M / (4 * (n : ℝ))) := le_trans hge5 h4
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexp_ge

/-- 1D MVT Lipschitz bound for `t ↦ exp (-t)` on `[c, ∞)`. -/
private lemma abs_exp_neg_sub_le {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-c) * |a - b| := by
  suffices h : ∀ u v : ℝ, c ≤ u → u ≤ v →
      |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-c) * (v - u) by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      exact h a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hb hba
  intro u v hcu huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hderiv : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
      simpa using h1.exp
    have hcont : ContinuousOn (fun s => Real.exp (-s)) (Icc u v) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξI, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => Real.exp (-s))
      (fun t => -Real.exp (-t)) hlt hcont (fun t _ => hderiv t)
    have hdiff : Real.exp (-v) - Real.exp (-u) = -Real.exp (-ξ) * (v - u) := by
      have hne : v - u ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      field_simp [hne] at hξ ⊢
      linarith
    have hsub : Real.exp (-u) - Real.exp (-v) = Real.exp (-ξ) * (v - u) := by linarith
    rw [hsub, abs_of_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hlt))]
    have hle_exp : Real.exp (-ξ) ≤ Real.exp (-c) :=
      Real.exp_le_exp.mpr (by linarith [hξI.1])
    exact mul_le_mul_of_nonneg_right hle_exp (sub_pos.mpr hlt).le

/-- 1D MVT Lipschitz bound for `Real.log` on `[c, ∞)` (`c > 0`). -/
private lemma abs_log_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ c⁻¹ * |a - b| := by
  suffices h : ∀ u v : ℝ, c ≤ u → u ≤ v →
      |Real.log u - Real.log v| ≤ c⁻¹ * (v - u) by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      exact h a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hb hba
  intro u v hcu huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hderiv : ∀ t ∈ Icc u v, HasDerivAt Real.log (t⁻¹) t :=
      fun t ht => Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hc (le_trans hcu ht.1)))
    have hcont : ContinuousOn Real.log (Icc u v) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξI, hξ⟩ := exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹)
      hlt hcont (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hdiff : Real.log v - Real.log u = ξ⁻¹ * (v - u) := by
      have hne : v - u ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      field_simp [hne] at hξ ⊢
      linarith
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hc (le_trans hcu hξI.1.le)
    rw [abs_sub_comm, hdiff, abs_of_pos (mul_pos (inv_pos.mpr hξ_pos) (sub_pos.mpr hlt))]
    have hinv : ξ⁻¹ ≤ c⁻¹ := inv_anti₀ hc (le_trans hcu hξI.1.le)
    exact mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hlt).le

end ElementaryBounds

/-! ### Part 2: Symmetric Interior Equilibrium & Its Strict Regularity -/

/-- Helper: explicit action of `qreJacobian` on a block vector `z : Fin n ⊕ Fin n → ℝ`
for the anti-identity game `A = B = -M • I_n` at `λ = 1`. -/
private lemma qreJacobian_antiIdentity_inl {n : ℕ} (M : ℝ) (p q : Fin n → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).mulVec z (Sum.inl i) =
      z (Sum.inl i) + M * p i * (z (Sum.inr i) - ∑ k : Fin n, p k * z (Sum.inr k)) := by
  have hblk : (-(1 : ℝ) • (softmaxJac p * antiIdentity n M)) = M • softmaxJac p := by
    simp [antiIdentity, Matrix.mul_smul, smul_smul]
  have h1 : (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).mulVec z (Sum.inl i) =
      z (Sum.inl i) + (M • softmaxJac p).mulVec (z ∘ Sum.inr) i := by
    unfold qreJacobian
    rw [Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec]
    have hneg : -((1 : ℝ) • (softmaxJac p * antiIdentity n M)) = M • softmaxJac p := by
      simpa using hblk
    rw [hneg]
    rfl
  rw [h1, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, softmaxJac_mulVec]
  simp only [Function.comp_apply]
  ring

private lemma qreJacobian_antiIdentity_inr {n : ℕ} (M : ℝ) (p q : Fin n → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).mulVec z (Sum.inr i) =
      z (Sum.inr i) + M * q i * (z (Sum.inl i) - ∑ k : Fin n, q k * z (Sum.inl k)) := by
  have hblk : -((1 : ℝ) • (softmaxJac q * (antiIdentity n M)ᵀ)) = M • softmaxJac q := by
    rw [antiIdentity_transpose]
    simp [antiIdentity, Matrix.mul_smul, smul_smul]
  have h1 : (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).mulVec z (Sum.inr i) =
      (M • softmaxJac q).mulVec (z ∘ Sum.inl) i + z (Sum.inr i) := by
    unfold qreJacobian
    rw [Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, Matrix.one_mulVec, hblk]
    rfl
  rw [h1, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, softmaxJac_mulVec]
  simp only [Function.comp_apply]
  ring

/-- The uniform distribution `(1/n, ..., 1/n)` on `Fin n`. -/
noncomputable def unifVec (n : ℕ) : Fin n → ℝ :=
  fun _ => 1 / (n : ℝ)

/-- For any `n ≥ 1` and `M > n`, `(unifVec n, unifVec n)` is a strictly regular Logit QRE
of `antiIdentity n M` at `λ = 1`. -/
theorem antiIdentity_unif_isRegularLogitQRE {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : (n : ℝ) < M) :
    IsRegularLogitQRE (antiIdentity n M) (antiIdentity n M) 1 (unifVec n) (unifVec n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hqre : IsLogitQRE (antiIdentity n M) (antiIdentity n M) 1 (unifVec n) (unifVec n) := by
    have heq : unifVec n = softmax ((1 : ℝ) • (antiIdentity n M).mulVec (unifVec n)) := by
      apply eq_softmax_of_ratio
      · simp [unifVec, Finset.sum_const, nsmul_eq_mul, ne_of_gt hn_pos]
      · intro i; unfold unifVec; positivity
      · intro i j
        simp [unifVec, antiIdentity_mulVec, ne_of_gt hn_pos]
    exact ⟨heq, by rwa [antiIdentity_transpose]⟩
  refine ⟨hqre, ?_⟩
  apply det_ne_zero_of_mulVec_injective
  intro z hz
  -- Split z into v (left) and w (right)
  let v : Fin n → ℝ := fun i => z (Sum.inl i)
  let w : Fin n → ℝ := fun i => z (Sum.inr i)
  have h1 : ∀ i : Fin n, v i + (M / (n : ℝ)) * (w i - (1 / (n : ℝ)) * ∑ k, w k) = 0 := by
    intro i
    have hi := congrFun hz (Sum.inl i)
    simp only [Pi.zero_apply] at hi
    rw [qreJacobian_antiIdentity_inl] at hi
    unfold unifVec at hi
    have hsum_w : ∑ k : Fin n, 1 / (n : ℝ) * z (Sum.inr k) = (1 / (n : ℝ)) * ∑ k : Fin n, w k := by
      rw [Finset.mul_sum]
    rw [hsum_w] at hi
    have hMn : M * (1 / (n : ℝ)) = M / (n : ℝ) := by ring
    rw [hMn] at hi
    exact hi
  have h2 : ∀ i : Fin n, w i + (M / (n : ℝ)) * (v i - (1 / (n : ℝ)) * ∑ k, v k) = 0 := by
    intro i
    have hi := congrFun hz (Sum.inr i)
    simp only [Pi.zero_apply] at hi
    rw [qreJacobian_antiIdentity_inr] at hi
    unfold unifVec at hi
    have hsum_v : ∑ k : Fin n, 1 / (n : ℝ) * z (Sum.inl k) = (1 / (n : ℝ)) * ∑ k : Fin n, v k := by
      rw [Finset.mul_sum]
    rw [hsum_v] at hi
    have hMn : M * (1 / (n : ℝ)) = M / (n : ℝ) := by ring
    rw [hMn] at hi
    exact hi
  have hsum_v0 : ∑ i : Fin n, v i = 0 := by
    have hs : ∑ i : Fin n, (v i + (M / (n : ℝ)) * (w i - (1 / (n : ℝ)) * ∑ k, w k)) = 0 :=
      Finset.sum_eq_zero (fun i _ => h1 i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ∑ k : Fin n, w k) = ∑ k : Fin n, w k := by
      field_simp [ne_of_gt hn_pos]
    rw [hcancel, sub_self, mul_zero, add_zero] at hs
    exact hs
  have hsum_w0 : ∑ i : Fin n, w i = 0 := by
    have hs : ∑ i : Fin n, (w i + (M / (n : ℝ)) * (v i - (1 / (n : ℝ)) * ∑ k, v k)) = 0 :=
      Finset.sum_eq_zero (fun i _ => h2 i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ∑ k : Fin n, v k) = ∑ k : Fin n, v k := by
      field_simp [ne_of_gt hn_pos]
    rw [hcancel, sub_self, mul_zero, add_zero] at hs
    exact hs
  have hMn_gt : (1 : ℝ) < M / (n : ℝ) := (one_lt_div hn_pos).mpr hM
  funext idx
  cases idx with
  | inl i =>
    have hv := h1 i; have hw := h2 i
    rw [hsum_w0, mul_zero, sub_zero] at hv
    rw [hsum_v0, mul_zero, sub_zero] at hw
    have hprod : (1 - (M / (n : ℝ)) ^ 2) * v i = 0 := by nlinarith
    have hne : 1 - (M / (n : ℝ)) ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left hne
  | inr i =>
    have hv := h1 i; have hw := h2 i
    rw [hsum_w0, mul_zero, sub_zero] at hv
    rw [hsum_v0, mul_zero, sub_zero] at hw
    have hprod : (1 - (M / (n : ℝ)) ^ 2) * w i = 0 := by nlinarith
    have hne : 1 - (M / (n : ℝ)) ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left hne

/-! ### Part 3: Regularity Criterion via 2×2 Schur Reduction -/

/-- Algebraic strict-regularity lemma for any Logit QRE `(p, q)` of `antiIdentity n M`
whose block products `d_i = M^2 p_i q_i` satisfy `d_i < 1/4` on `S ∪ T` and `d_i ≥ 4` on `U`,
with `∑_{i ∈ T} q_i ≥ 3/4`, `∑_{i ∈ S} p_i ≥ 3/4`, and `p_i, q_i ≤ 1 / (4 * n)` on `U`. -/
private lemma antiIdentity_block_regular {n : ℕ} {M : ℝ} (hM : 8 * (n : ℝ) < M)
    (p q : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1)
    (f : Fin n → Fin 3)
    (hd_ST : ∀ i, f i ≠ 2 → M ^ 2 * p i * q i ≤ 1 / 4)
    (hd_U : ∀ i, f i = 2 → 4 ≤ M ^ 2 * p i * q i)
    (hp_S : 3 / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i => f i = 0), p i)
    (hq_T : 3 / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i => f i = 1), q i)
    (hp_U : ∀ i, f i = 2 → p i ≤ 1 / (4 * (n : ℝ)))
    (hq_U : ∀ i, f i = 2 → q i ≤ 1 / (4 * (n : ℝ))) :
    (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).det ≠ 0 := by
  have hM_pos : 0 < M := lt_of_le_of_lt (by positivity) hM
  apply det_ne_zero_of_mulVec_injective
  intro z hz
  let v : Fin n → ℝ := fun i => z (Sum.inl i)
  let w : Fin n → ℝ := fun i => z (Sum.inr i)
  let Vbar : ℝ := ∑ k : Fin n, q k * v k
  let Wbar : ℝ := ∑ k : Fin n, p k * w k
  let d : Fin n → ℝ := fun i => M ^ 2 * p i * q i
  have hv_eq : ∀ i : Fin n, v i = -M * p i * (w i - Wbar) := by
    intro i
    have hi := congrFun hz (Sum.inl i)
    simp only [Pi.zero_apply] at hi
    rw [qreJacobian_antiIdentity_inl] at hi
    dsimp only [v, w, Wbar]; linarith
  have hw_eq : ∀ i : Fin n, w i = -M * q i * (v i - Vbar) := by
    intro i
    have hi := congrFun hz (Sum.inr i)
    simp only [Pi.zero_apply] at hi
    rw [qreJacobian_antiIdentity_inr] at hi
    dsimp only [v, w, Vbar]; linarith
  have h1d_ne : ∀ i : Fin n, 1 - d i ≠ 0 := by
    intro i
    by_cases h2 : f i = 2
    · have := hd_U i h2; dsimp only [d]; linarith
    · have := hd_ST i h2; dsimp only [d]; linarith
  have hv_solve : ∀ i : Fin n, v i = (-d i * Vbar + M * p i * Wbar) / (1 - d i) := by
    intro i
    rw [eq_div_iff (h1d_ne i)]
    have hv_sub : v i = M ^ 2 * p i * q i * v i - M ^ 2 * p i * q i * Vbar + M * p i * Wbar := by
      calc
        v i = -M * p i * (w i - Wbar) := hv_eq i
        _ = -M * p i * (-M * q i * (v i - Vbar) - Wbar) := by rw [hw_eq i]
        _ = M ^ 2 * p i * q i * v i - M ^ 2 * p i * q i * Vbar + M * p i * Wbar := by ring
    dsimp only [d]
    linarith
  have hw_solve : ∀ i : Fin n, w i = (-d i * Wbar + M * q i * Vbar) / (1 - d i) := by
    intro i
    rw [eq_div_iff (h1d_ne i)]
    have hw_sub : w i = M ^ 2 * p i * q i * w i - M ^ 2 * p i * q i * Wbar + M * q i * Vbar := by
      calc
        w i = -M * q i * (v i - Vbar) := hw_eq i
        _ = -M * q i * (-M * p i * (w i - Wbar) - Vbar) := by rw [hv_eq i]
        _ = M ^ 2 * p i * q i * w i - M ^ 2 * p i * q i * Wbar + M * q i * Vbar := by ring
    dsimp only [d]
    linarith
  -- Form the 2x2 Schur system in (Vbar, Wbar)
  let A11 : ℝ := ∑ i : Fin n, q i / (1 - d i)
  let A22 : ℝ := ∑ i : Fin n, p i / (1 - d i)
  let A12 : ℝ := -(1 / M) * ∑ i : Fin n, d i / (1 - d i)
  have hsys1 : A11 * Vbar + A12 * Wbar = 0 := by
    have hV : Vbar = ∑ i : Fin n, q i * ((-d i * Vbar + M * p i * Wbar) / (1 - d i)) := by
      dsimp only [Vbar]
      exact Finset.sum_congr rfl fun i _ => by rw [hv_solve i]
    have hsplit : ∑ i : Fin n, q i * ((-d i * Vbar + M * p i * Wbar) / (1 - d i)) =
        -(∑ i : Fin n, q i * d i / (1 - d i)) * Vbar +
        ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Wbar := by
      have hL : -(∑ i : Fin n, q i * d i / (1 - d i)) * Vbar =
          ∑ i : Fin n, -(q i * d i / (1 - d i) * Vbar) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hR : ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Wbar =
          ∑ i : Fin n, (1 / M) * (d i / (1 - d i)) * Wbar := by
        calc
          ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Wbar
              = (∑ i : Fin n, (1 / M) * (d i / (1 - d i))) * Wbar :=
                congrArg (· * Wbar) (Finset.mul_sum Finset.univ (fun i => d i / (1 - d i)) (1 / M))
          _ = ∑ i : Fin n, (1 / M) * (d i / (1 - d i)) * Wbar := Finset.sum_mul _ _ _
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [d]
      field_simp [ne_of_gt hM_pos, h1d_ne i]
    have hA11_eq : A11 = 1 + ∑ i : Fin n, q i * d i / (1 - d i) := by
      calc
        A11 = ∑ i : Fin n, (q i + q i * d i / (1 - d i)) := by
              dsimp only [A11]
              refine Finset.sum_congr rfl fun i _ => ?_
              field_simp [h1d_ne i]; ring
        _ = (∑ i : Fin n, q i) + ∑ i : Fin n, q i * d i / (1 - d i) := Finset.sum_add_distrib
        _ = 1 + ∑ i : Fin n, q i * d i / (1 - d i) := by rw [hq_sum]
    rw [hsplit] at hV
    rw [hA11_eq]
    dsimp only [A12]
    linarith
  have hsys2 : A12 * Vbar + A22 * Wbar = 0 := by
    have hW : Wbar = ∑ i : Fin n, p i * ((-d i * Wbar + M * q i * Vbar) / (1 - d i)) := by
      dsimp only [Wbar]
      exact Finset.sum_congr rfl fun i _ => by rw [hw_solve i]
    have hsplit : ∑ i : Fin n, p i * ((-d i * Wbar + M * q i * Vbar) / (1 - d i)) =
        -(∑ i : Fin n, p i * d i / (1 - d i)) * Wbar +
        ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Vbar := by
      have hL : -(∑ i : Fin n, p i * d i / (1 - d i)) * Wbar =
          ∑ i : Fin n, -(p i * d i / (1 - d i) * Wbar) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hR : ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Vbar =
          ∑ i : Fin n, (1 / M) * (d i / (1 - d i)) * Vbar := by
        calc
          ((1 / M) * ∑ i : Fin n, d i / (1 - d i)) * Vbar
              = (∑ i : Fin n, (1 / M) * (d i / (1 - d i))) * Vbar :=
                congrArg (· * Vbar) (Finset.mul_sum Finset.univ (fun i => d i / (1 - d i)) (1 / M))
          _ = ∑ i : Fin n, (1 / M) * (d i / (1 - d i)) * Vbar := Finset.sum_mul _ _ _
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [d]
      field_simp [ne_of_gt hM_pos, h1d_ne i]
    have hA22_eq : A22 = 1 + ∑ i : Fin n, p i * d i / (1 - d i) := by
      calc
        A22 = ∑ i : Fin n, (p i + p i * d i / (1 - d i)) := by
              dsimp only [A22]
              refine Finset.sum_congr rfl fun i _ => ?_
              field_simp [h1d_ne i]; ring
        _ = (∑ i : Fin n, p i) + ∑ i : Fin n, p i * d i / (1 - d i) := Finset.sum_add_distrib
        _ = 1 + ∑ i : Fin n, p i * d i / (1 - d i) := by rw [hp_sum]
    rw [hsplit] at hW
    rw [hA22_eq]
    dsimp only [A12]
    linarith
  -- Bounds: A11 > 1/2, A22 > 1/2, |A12| < 1/4
  have hd_pos_all : ∀ i : Fin n, 0 < d i := fun i => by
    dsimp only [d]; exact mul_pos (mul_pos (pow_pos hM_pos 2) (hp_pos i)) (hq_pos i)
  have hA11_gt : 1 / 2 < A11 := by
    have hterm : ∀ i : Fin n,
        (if f i = 1 then q i else if f i = 2 then -(1 / (12 * (n : ℝ))) else 0) ≤
        q i / (1 - d i) := by
      intro i
      by_cases h1 : f i = 1
      · rw [if_pos h1]
        have hd_le := hd_ST i (by rw [h1]; decide)
        have hd_pos : 0 < d i := hd_pos_all i
        have hden : 0 < 1 - d i := by linarith
        rw [le_div_iff₀ hden]
        nlinarith [hq_pos i]
      · rw [if_neg h1]
        by_cases h2 : f i = 2
        · rw [if_pos h2]
          have hd_ge := hd_U i h2
          have hq_le := hq_U i h2
          have h1' : -(q i / 3) ≤ q i / (1 - d i) := by
            rw [le_div_iff_of_neg (by linarith)]
            nlinarith [hq_pos i]
          have h2' : -(1 / (12 * (n : ℝ))) ≤ -(q i / 3) := by
            have : 1 / (4 * (n : ℝ)) / 3 = 1 / (12 * (n : ℝ)) := by ring
            linarith
          linarith
        · rw [if_neg h2]
          have hd_le := hd_ST i h2
          exact div_nonneg (hq_pos i).le (by linarith)
    have hsum_ge := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    -- Separate the lower-bound sum into T and U parts
    have hsplit_lb : ∑ i : Fin n, (if f i = 1 then q i else if f i = 2 then -(1 / (12 * (n : ℝ))) else 0) =
        (∑ i ∈ Finset.univ.filter (fun i => f i = 1), q i) -
        ∑ _i ∈ Finset.univ.filter (fun i => f i = 2), (1 / (12 * (n : ℝ))) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : f i = 1
      · have h2 : f i ≠ 2 := by rw [h1]; decide
        simp [h1, h2]
      · by_cases h2 : f i = 2 <;> simp [h1, h2]
    have hU_le : ∑ _i ∈ Finset.univ.filter (fun i => f i = 2), (1 / (12 * (n : ℝ))) ≤ 1 / 12 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun i : Fin n => f i = 2)).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (Finset.univ.filter (fun i : Fin n => f i = 2)).card ≤ n := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => f i = 2))
        exact_mod_cast h1
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        calc
          ((Finset.univ.filter (fun i : Fin n => f i = 2)).card : ℝ) * (1 / (12 * (n : ℝ)))
              ≤ (n : ℝ) * (1 / (12 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 1 / 12 := by field_simp [ne_of_gt hn_pos]
    dsimp only [A11]
    linarith
  have hA22_gt : 1 / 2 < A22 := by
    have hterm : ∀ i : Fin n,
        (if f i = 0 then p i else if f i = 2 then -(1 / (12 * (n : ℝ))) else 0) ≤
        p i / (1 - d i) := by
      intro i
      by_cases h0 : f i = 0
      · rw [if_pos h0]
        have hd_le := hd_ST i (by rw [h0]; decide)
        have hd_pos : 0 < d i := hd_pos_all i
        have hden : 0 < 1 - d i := by linarith
        rw [le_div_iff₀ hden]
        nlinarith [hp_pos i]
      · rw [if_neg h0]
        by_cases h2 : f i = 2
        · rw [if_pos h2]
          have hd_ge := hd_U i h2
          have hp_le := hp_U i h2
          have h1 : -(p i / 3) ≤ p i / (1 - d i) := by
            rw [le_div_iff_of_neg (by linarith)]
            nlinarith [hp_pos i]
          have h2' : -(1 / (12 * (n : ℝ))) ≤ -(p i / 3) := by
            have : 1 / (4 * (n : ℝ)) / 3 = 1 / (12 * (n : ℝ)) := by ring
            linarith
          linarith
        · rw [if_neg h2]
          have hd_le := hd_ST i h2
          exact div_nonneg (hp_pos i).le (by linarith)
    have hsum_ge := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsplit_lb : ∑ i : Fin n, (if f i = 0 then p i else if f i = 2 then -(1 / (12 * (n : ℝ))) else 0) =
        (∑ i ∈ Finset.univ.filter (fun i => f i = 0), p i) -
        ∑ _i ∈ Finset.univ.filter (fun i => f i = 2), (1 / (12 * (n : ℝ))) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : f i = 0
      · have h2 : f i ≠ 2 := by rw [h0]; decide
        simp [h0, h2]
      · by_cases h2 : f i = 2 <;> simp [h0, h2]
    have hU_le : ∑ _i ∈ Finset.univ.filter (fun i => f i = 2), (1 / (12 * (n : ℝ))) ≤ 1 / 12 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun i : Fin n => f i = 2)).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (Finset.univ.filter (fun i : Fin n => f i = 2)).card ≤ n := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => f i = 2))
        exact_mod_cast h1
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        calc
          ((Finset.univ.filter (fun i : Fin n => f i = 2)).card : ℝ) * (1 / (12 * (n : ℝ)))
              ≤ (n : ℝ) * (1 / (12 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 1 / 12 := by field_simp [ne_of_gt hn_pos]
    dsimp only [A22]
    linarith
  have hA12_lt : |A12| < 1 / 4 := by
    have hterm_abs : ∀ i : Fin n, |d i / (1 - d i)| ≤ 2 := by
      intro i
      have hd_pos : 0 < d i := hd_pos_all i
      by_cases h2 : f i = 2
      · have hd_ge := hd_U i h2
        rw [abs_div, abs_of_pos hd_pos, abs_of_neg (by linarith), div_le_iff₀ (by linarith)]
        linarith
      · have hd_le := hd_ST i h2
        rw [abs_div, abs_of_pos hd_pos, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
        linarith
    have hsum_abs : |∑ i : Fin n, d i / (1 - d i)| ≤ 2 * (n : ℝ) := by
      calc
        |∑ i : Fin n, d i / (1 - d i)|
            ≤ ∑ i : Fin n, |d i / (1 - d i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum (fun i _ => hterm_abs i)
        _ = 2 * (n : ℝ) := by simp [mul_comm]
    dsimp only [A12]
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hM_pos)]
    have h1 : (1 / M) * |∑ i : Fin n, d i / (1 - d i)| ≤ (1 / M) * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    have h2 : (1 / M) * (2 * (n : ℝ)) < 1 / 4 := by
      rw [one_div_mul_eq_div, div_lt_div_iff₀ hM_pos (by norm_num)]
      linarith
    linarith
  -- 2x2 determinant A11 * A22 - A12^2 > 0 forces Vbar = Wbar = 0!
  have hdet_pos : 0 < A11 * A22 - A12 ^ 2 := by
    have hsq : A12 ^ 2 < (1 / 4) ^ 2 := by
      rw [← sq_abs A12]
      exact pow_lt_pow_left₀ hA12_lt (abs_nonneg _) (by norm_num)
    nlinarith
  have hV0 : Vbar = 0 := by
    have hmul : (A11 * A22 - A12 ^ 2) * Vbar = 0 := by
      have hid : (A11 * A22 - A12 ^ 2) * Vbar =
          A22 * (A11 * Vbar + A12 * Wbar) - A12 * (A12 * Vbar + A22 * Wbar) := by ring
      rw [hid, hsys1, hsys2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdet_pos)
  have hW0 : Wbar = 0 := by
    have hmul : (A11 * A22 - A12 ^ 2) * Wbar = 0 := by
      have hid : (A11 * A22 - A12 ^ 2) * Wbar =
          A11 * (A12 * Vbar + A22 * Wbar) - A12 * (A11 * Vbar + A12 * Wbar) := by ring
      rw [hid, hsys1, hsys2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdet_pos)
  funext idx
  cases idx with
  | inl i =>
    have := hv_solve i
    rw [hV0, hW0] at this
    simpa [v] using this
  | inr i =>
    have := hw_solve i
    rw [hV0, hW0] at this
    simpa [w] using this

/-! ### Part 4: Unified 6-Variable Banach Contraction for Every Partition `(S, T, U)` -/

section Contraction

/-- Closed box `B ⊂ Fin 6 → ℝ` for block sizes `(s, t)` with `s ≥ 1, t ≥ 1, s + t ≤ n`.
Coordinates:
- `0`: `uS = 10 n xS ∈ [10 n / (2 s), 10 n / s]`
- `1`: `vT = 10 n yT ∈ [10 n / (2 t), 10 n / t]`
- `2`: `xT ∈ [0, 1 / (8 n)]`
- `3`: `yS ∈ [0, 1 / (8 n)]`
- `4`: `α = M xU ∈ [50 n, 200 n]`
- `5`: `β = M yU ∈ [50 n, 200 n]` -/
private def blockBox (n s t : ℕ) : Set (Fin 6 → ℝ) :=
  {z | z 0 ∈ Icc (10 * (n : ℝ) / (2 * (s : ℝ))) (10 * (n : ℝ) / (s : ℝ)) ∧
       z 1 ∈ Icc (10 * (n : ℝ) / (2 * (t : ℝ))) (10 * (n : ℝ) / (t : ℝ)) ∧
       z 2 ∈ Icc (0 : ℝ) (1 / (8 * (n : ℝ))) ∧
       z 3 ∈ Icc (0 : ℝ) (1 / (8 * (n : ℝ))) ∧
       z 4 ∈ Icc (50 * (n : ℝ)) (200 * (n : ℝ)) ∧
       z 5 ∈ Icc (50 * (n : ℝ)) (200 * (n : ℝ))}

private lemma isClosed_blockBox (n s t : ℕ) : IsClosed (blockBox n s t) := by
  have hc : ∀ k : Fin 6, Continuous (fun z : Fin 6 → ℝ => z k) := fun k => continuous_apply k
  have heq : blockBox n s t =
      ((fun z : Fin 6 → ℝ => z 0) ⁻¹' Icc (10 * (n : ℝ) / (2 * (s : ℝ))) (10 * (n : ℝ) / (s : ℝ))) ∩
      (((fun z : Fin 6 → ℝ => z 1) ⁻¹' Icc (10 * (n : ℝ) / (2 * (t : ℝ))) (10 * (n : ℝ) / (t : ℝ))) ∩
      (((fun z : Fin 6 → ℝ => z 2) ⁻¹' Icc (0 : ℝ) (1 / (8 * (n : ℝ)))) ∩
      (((fun z : Fin 6 → ℝ => z 3) ⁻¹' Icc (0 : ℝ) (1 / (8 * (n : ℝ)))) ∩
      (((fun z : Fin 6 → ℝ => z 4) ⁻¹' Icc (50 * (n : ℝ)) (200 * (n : ℝ))) ∩
       ((fun z : Fin 6 → ℝ => z 5) ⁻¹' Icc (50 * (n : ℝ)) (200 * (n : ℝ))))))) := by
    ext z; rfl
  rw [heq]
  exact (isClosed_Icc.preimage (hc 0)).inter
    ((isClosed_Icc.preimage (hc 1)).inter
      ((isClosed_Icc.preimage (hc 2)).inter
        ((isClosed_Icc.preimage (hc 3)).inter
          ((isClosed_Icc.preimage (hc 4)).inter
            (isClosed_Icc.preimage (hc 5))))))

/-- Explicit contraction map `Φ : (Fin 6 → ℝ) → (Fin 6 → ℝ)`. -/
private noncomputable def blockMap (n s t u : ℕ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let nr : ℝ := (n : ℝ)
  let L  : ℝ := 100 * nr
  let M  : ℝ := antiIdentityM n
  let xS : ℝ := z 0 / (10 * nr)
  let yT : ℝ := z 1 / (10 * nr)
  let xT : ℝ := z 2
  let yS : ℝ := z 3
  let α  : ℝ := z 4
  let β  : ℝ := z 5
  let Ey : ℝ := Real.exp (-M * (yT - yS))
  let Ex : ℝ := Real.exp (-M * (xS - xT))
  ![10 * nr * (1 - (u : ℝ) * α / M) / ((s : ℝ) + (t : ℝ) * Ey),
    10 * nr * (1 - (u : ℝ) * β / M) / ((t : ℝ) + (s : ℝ) * Ex),
    xS * Ey,
    yT * Ex,
    M * xS * Ey + L + Real.log yT - Real.log β,
    M * yT * Ex + L + Real.log xS - Real.log α]

private lemma blockBox_xy {n s t : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hsn : s ≤ n) (htn : t ≤ n) {z : Fin 6 → ℝ} (hz : z ∈ blockBox n s t) :
    1 / (2 * (s : ℝ)) ≤ z 0 / (10 * (n : ℝ)) ∧ z 0 / (10 * (n : ℝ)) ≤ 1 / (s : ℝ) ∧
    1 / (2 * (t : ℝ)) ≤ z 1 / (10 * (n : ℝ)) ∧ z 1 / (10 * (n : ℝ)) ≤ 1 / (t : ℝ) ∧
    1 / (4 * (n : ℝ)) ≤ z 0 / (10 * (n : ℝ)) - z 2 ∧
    1 / (4 * (n : ℝ)) ≤ z 1 / (10 * (n : ℝ)) - z 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hs_le : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have ht_le : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast htn
  rcases hz with ⟨h0, h1, h2, h3, _, _⟩
  have hxS_lo : 1 / (2 * (s : ℝ)) ≤ z 0 / (10 * (n : ℝ)) := by
    have := div_le_div_of_nonneg_right h0.1 (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))
    have heq : 10 * (n : ℝ) / (2 * (s : ℝ)) / (10 * (n : ℝ)) = 1 / (2 * (s : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hs_pos]
    linarith
  have hxS_hi : z 0 / (10 * (n : ℝ)) ≤ 1 / (s : ℝ) := by
    have := div_le_div_of_nonneg_right h0.2 (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))
    have heq : 10 * (n : ℝ) / (s : ℝ) / (10 * (n : ℝ)) = 1 / (s : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hs_pos]
    linarith
  have hyT_lo : 1 / (2 * (t : ℝ)) ≤ z 1 / (10 * (n : ℝ)) := by
    have := div_le_div_of_nonneg_right h1.1 (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))
    have heq : 10 * (n : ℝ) / (2 * (t : ℝ)) / (10 * (n : ℝ)) = 1 / (2 * (t : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
    linarith
  have hyT_hi : z 1 / (10 * (n : ℝ)) ≤ 1 / (t : ℝ) := by
    have := div_le_div_of_nonneg_right h1.2 (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))
    have heq : 10 * (n : ℝ) / (t : ℝ) / (10 * (n : ℝ)) = 1 / (t : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
    linarith
  have h2s : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * (s : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith)
  have h2t : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * (t : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith)
  have h48 : 1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ)) = 3 / (8 * (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]; ring
  have h38 : 1 / (4 * (n : ℝ)) ≤ 3 / (8 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
  exact ⟨hxS_lo, hxS_hi, hyT_lo, hyT_hi, by linarith [h2.2], by linarith [h3.2]⟩

private lemma blockMap_maps_to {n s t u : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) (hsum : s + t + u = n)
    {z : Fin 6 → ℝ} (hz : z ∈ blockBox n s t) :
    blockMap n s t u z ∈ blockBox n s t := by
  set nr : ℝ := (n : ℝ)
  set L  : ℝ := 100 * nr
  set M  : ℝ := antiIdentityM n
  have hn_pos : (0 : ℝ) < nr := by dsimp only [nr]; exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast hn
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hs_le : (s : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : s ≤ n)
  have ht_le : (t : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : t ≤ n)
  have hu_le : (u : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : u ≤ n)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by positivity
  have hM_pos : 0 < M := antiIdentityM_pos n
  have hM_ge : 390625 * nr ^ 4 ≤ M := antiIdentityM_ge_poly hn
  have hE_bound : Real.exp (-(M / (4 * nr))) ≤ 1 / (5 * M ^ 3) := exp_neg_M_div_4n_le hn
  have hnr2 : 4 ≤ nr ^ 2 := by nlinarith
  have hnr_le_sq : nr ≤ nr ^ 2 := by nlinarith
  have hnr4 : 4 * nr ^ 2 ≤ nr ^ 4 := by nlinarith
  have hM_ge_big : 1000 * nr ^ 2 ≤ M := by nlinarith
  have hM_ge_nr : 1000 * nr ≤ M := by linarith
  have hM_ge_100 : 100 ≤ M := by linarith
  have hM2_ge : 10000 ≤ M ^ 2 := by nlinarith
  have hM3_ge_M : 10000 * M ≤ M ^ 3 := by nlinarith
  have hxy := blockBox_xy hn hs ht (by omega) (by omega) hz
  rcases hz with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases hxy with ⟨hxS_lo, hxS_hi, hyT_lo, hyT_hi, hgap_x, hgap_y⟩
  set xS := z 0 / (10 * nr)
  set yT := z 1 / (10 * nr)
  set Ey := Real.exp (-M * (yT - z 3))
  set Ex := Real.exp (-M * (xS - z 2))
  have hEy_pos : 0 < Ey := Real.exp_pos _
  have hEx_pos : 0 < Ex := Real.exp_pos _
  have hEy_le : Ey ≤ 1 / (5 * M ^ 3) := by
    have harg : -M * (yT - z 3) ≤ -(M / (4 * nr)) := by
      have : M * (1 / (4 * nr)) ≤ M * (yT - z 3) := mul_le_mul_of_nonneg_left hgap_y hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) hE_bound
  have hEx_le : Ex ≤ 1 / (5 * M ^ 3) := by
    have harg : -M * (xS - z 2) ≤ -(M / (4 * nr)) := by
      have : M * (1 / (4 * nr)) ≤ M * (xS - z 2) := mul_le_mul_of_nonneg_left hgap_x hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) hE_bound
  have hM3_ge : 5 * M ^ 3 ≥ 8 * nr := by linarith
  have huα_le : (u : ℝ) * z 4 / M ≤ 1 / 4 := by
    rw [div_le_iff₀ hM_pos]
    have hz4_nn : 0 ≤ z 4 := by linarith [h4.1, hn_pos]
    have : (u : ℝ) * z 4 ≤ nr * (200 * nr) :=
      mul_le_mul hu_le h4.2 hz4_nn hn_pos.le
    linarith [hM_ge_big]
  have huβ_le : (u : ℝ) * z 5 / M ≤ 1 / 4 := by
    rw [div_le_iff₀ hM_pos]
    have hz5_nn : 0 ≤ z 5 := by linarith [h5.1, hn_pos]
    have : (u : ℝ) * z 5 ≤ nr * (200 * nr) :=
      mul_le_mul hu_le h5.2 hz5_nn hn_pos.le
    linarith [hM_ge_big]
  have htEy_le : (t : ℝ) * Ey ≤ (s : ℝ) / 4 := by
    have h1' : (t : ℝ) * Ey ≤ nr * (1 / (5 * M ^ 3)) :=
      mul_le_mul ht_le hEy_le hEy_pos.le hn_pos.le
    have h2' : nr * (1 / (5 * M ^ 3)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hsEx_le : (s : ℝ) * Ex ≤ (t : ℝ) / 4 := by
    have h1' : (s : ℝ) * Ex ≤ nr * (1 / (5 * M ^ 3)) :=
      mul_le_mul hs_le hEx_le hEx_pos.le hn_pos.le
    have h2' : nr * (1 / (5 * M ^ 3)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hlog_bound : ∀ (y b : ℝ), 1 / (2 * nr) ≤ y → y ≤ 1 → 50 * nr ≤ b → b ≤ 200 * nr →
      -(50 * nr) ≤ Real.log y - Real.log b ∧ Real.log y - Real.log b ≤ 0 := by
    intro y b hy_lo hy_hi hb_lo hb_hi
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
    have hb_pos : 0 < b := by linarith
    constructor
    · rw [← Real.log_div (ne_of_gt hy_pos) (ne_of_gt hb_pos)]
      have hby_le : b / y ≤ Real.exp (50 * nr) := by
        have h1' : b / y ≤ 400 * nr ^ 2 := by
          rw [div_le_iff₀ hy_pos]
          have h2' : 200 * nr = 400 * nr ^ 2 * (1 / (2 * nr)) := by
            field_simp [ne_of_gt hn_pos]; ring
          have h3' : 400 * nr ^ 2 * (1 / (2 * nr)) ≤ 400 * nr ^ 2 * y :=
            mul_le_mul_of_nonneg_left hy_lo (by positivity)
          linarith
        have h2' : 400 * nr ^ 2 ≤ (25 * nr) ^ 2 := by nlinarith
        have h3' : (25 * nr) ^ 2 ≤ Real.exp (50 * nr) := by
          have hlin : 25 * nr ≤ Real.exp (25 * nr) := by linarith [Real.add_one_le_exp (25 * nr)]
          have hsq : (25 * nr) ^ 2 ≤ (Real.exp (25 * nr)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
          have hexp : (Real.exp (25 * nr)) ^ 2 = Real.exp (50 * nr) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          linarith
        linarith
      have hlog_by : Real.log (b / y) ≤ 50 * nr := by
        calc
          Real.log (b / y) ≤ Real.log (Real.exp (50 * nr)) :=
            Real.log_le_log (div_pos hb_pos hy_pos) hby_le
          _ = 50 * nr := Real.log_exp _
      have hinv : Real.log (y / b) = -Real.log (b / y) := by
        rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hb_pos),
            Real.log_div (ne_of_gt hb_pos) (ne_of_gt hy_pos)]
        ring
      linarith
    · have hly : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy_hi
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      linarith
  have hxS_le1 : xS ≤ 1 := le_trans hxS_hi (div_le_one_of_le₀ hs_ge1 hs_pos.le)
  have hyT_le1 : yT ≤ 1 := le_trans hyT_hi (div_le_one_of_le₀ ht_ge1 ht_pos.le)
  have hxS_ge_2n : 1 / (2 * nr) ≤ xS :=
    le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith)) hxS_lo
  have hyT_ge_2n : 1 / (2 * nr) ≤ yT :=
    le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith)) hyT_lo
  have hlog_α := hlog_bound yT (z 5) hyT_ge_2n hyT_le1 h5.1 h5.2
  have hlog_β := hlog_bound xS (z 4) hxS_ge_2n hxS_le1 h4.1 h4.2
  have hMEy_le1 : M * xS * Ey ≤ 1 := by
    have h1a : M * xS ≤ M := by
      calc M * xS ≤ M * 1 := mul_le_mul_of_nonneg_left hxS_le1 hM_pos.le
      _ = M := mul_one M
    have h1' : M * xS * Ey ≤ M * (1 / (5 * M ^ 3)) :=
      mul_le_mul h1a hEy_le hEy_pos.le hM_pos.le
    have h2' : M * (1 / (5 * M ^ 3)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith [hM3_ge_M, hM_ge_100]
    linarith
  have hMEx_le1 : M * yT * Ex ≤ 1 := by
    have h1a : M * yT ≤ M := by
      calc M * yT ≤ M * 1 := mul_le_mul_of_nonneg_left hyT_le1 hM_pos.le
      _ = M := mul_one M
    have h1' : M * yT * Ex ≤ M * (1 / (5 * M ^ 3)) :=
      mul_le_mul h1a hEx_le hEx_pos.le hM_pos.le
    have h2' : M * (1 / (5 * M ^ 3)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith [hM3_ge_M, hM_ge_100]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Coord 0: uS'
    change 10 * nr * (1 - (u : ℝ) * z 4 / M) / ((s : ℝ) + (t : ℝ) * Ey) ∈
      Icc (10 * nr / (2 * (s : ℝ))) (10 * nr / (s : ℝ))
    have hden_pos : 0 < (s : ℝ) + (t : ℝ) * Ey := add_pos hs_pos (mul_pos ht_pos hEy_pos)
    have h10nr : 0 ≤ 10 * nr := by linarith only [hn_pos]
    have h2s : 0 ≤ 2 * (s : ℝ) := by linarith only [hs_pos]
    constructor
    · rw [div_le_div_iff₀ (mul_pos zero_lt_two hs_pos) hden_pos]
      have h1' : (s : ℝ) + (t : ℝ) * Ey ≤ 5 / 4 * (s : ℝ) := by linarith only [htEy_le]
      have h2' : 3 / 4 ≤ 1 - (u : ℝ) * z 4 / M := by linarith only [huα_le]
      have hnrs : 0 < nr * (s : ℝ) := mul_pos hn_pos hs_pos
      calc
        10 * nr * ((s : ℝ) + (t : ℝ) * Ey)
            ≤ 10 * nr * (5 / 4 * (s : ℝ)) := mul_le_mul_of_nonneg_left h1' h10nr
        _ ≤ 10 * nr * (3 / 4) * (2 * (s : ℝ)) := by linarith only [hnrs]
        _ ≤ 10 * nr * (1 - (u : ℝ) * z 4 / M) * (2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' h10nr) h2s
    · rw [div_le_div_iff₀ hden_pos hs_pos]
      have huα_nn : 0 ≤ (u : ℝ) * z 4 / M :=
        div_nonneg (mul_nonneg hu_nn (by linarith only [h4.1, hn_pos])) hM_pos.le
      have h1' : 1 - (u : ℝ) * z 4 / M ≤ 1 := by linarith only [huα_nn]
      have h2' : (s : ℝ) ≤ (s : ℝ) + (t : ℝ) * Ey := by linarith only [mul_pos ht_pos hEy_pos]
      calc
        10 * nr * (1 - (u : ℝ) * z 4 / M) * (s : ℝ)
            ≤ 10 * nr * 1 * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' h10nr) hs_pos.le
        _ = 10 * nr * (s : ℝ) := by ring
        _ ≤ 10 * nr * ((s : ℝ) + (t : ℝ) * Ey) := mul_le_mul_of_nonneg_left h2' h10nr
  · -- Coord 1: vT'
    change 10 * nr * (1 - (u : ℝ) * z 5 / M) / ((t : ℝ) + (s : ℝ) * Ex) ∈
      Icc (10 * nr / (2 * (t : ℝ))) (10 * nr / (t : ℝ))
    have hden_pos : 0 < (t : ℝ) + (s : ℝ) * Ex := add_pos ht_pos (mul_pos hs_pos hEx_pos)
    have h10nr : 0 ≤ 10 * nr := by linarith only [hn_pos]
    have h2t : 0 ≤ 2 * (t : ℝ) := by linarith only [ht_pos]
    constructor
    · rw [div_le_div_iff₀ (mul_pos zero_lt_two ht_pos) hden_pos]
      have h1' : (t : ℝ) + (s : ℝ) * Ex ≤ 5 / 4 * (t : ℝ) := by linarith only [hsEx_le]
      have h2' : 3 / 4 ≤ 1 - (u : ℝ) * z 5 / M := by linarith only [huβ_le]
      have hnrt : 0 < nr * (t : ℝ) := mul_pos hn_pos ht_pos
      calc
        10 * nr * ((t : ℝ) + (s : ℝ) * Ex)
            ≤ 10 * nr * (5 / 4 * (t : ℝ)) := mul_le_mul_of_nonneg_left h1' h10nr
        _ ≤ 10 * nr * (3 / 4) * (2 * (t : ℝ)) := by linarith only [hnrt]
        _ ≤ 10 * nr * (1 - (u : ℝ) * z 5 / M) * (2 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' h10nr) h2t
    · rw [div_le_div_iff₀ hden_pos ht_pos]
      have huβ_nn : 0 ≤ (u : ℝ) * z 5 / M :=
        div_nonneg (mul_nonneg hu_nn (by linarith only [h5.1, hn_pos])) hM_pos.le
      have h1' : 1 - (u : ℝ) * z 5 / M ≤ 1 := by linarith only [huβ_nn]
      have h2' : (t : ℝ) ≤ (t : ℝ) + (s : ℝ) * Ex := by linarith only [mul_pos hs_pos hEx_pos]
      calc
        10 * nr * (1 - (u : ℝ) * z 5 / M) * (t : ℝ)
            ≤ 10 * nr * 1 * (t : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' h10nr) ht_pos.le
        _ = 10 * nr * (t : ℝ) := by ring
        _ ≤ 10 * nr * ((t : ℝ) + (s : ℝ) * Ex) := mul_le_mul_of_nonneg_left h2' h10nr
  · -- Coord 2: xT'
    change xS * Ey ∈ Icc (0 : ℝ) (1 / (8 * nr))
    constructor
    · exact mul_nonneg (by linarith only [hxS_ge_2n, one_div_pos.mpr (mul_pos zero_lt_two hn_pos)]) hEy_pos.le
    · calc
        xS * Ey ≤ 1 * (1 / (5 * M ^ 3)) := mul_le_mul hxS_le1 hEy_le hEy_pos.le zero_le_one
        _ ≤ 1 / (8 * nr) := by rw [one_mul]; exact one_div_le_one_div_of_le (mul_pos (by norm_num) hn_pos) hM3_ge
  · -- Coord 3: yS'
    change yT * Ex ∈ Icc (0 : ℝ) (1 / (8 * nr))
    constructor
    · exact mul_nonneg (by linarith only [hyT_ge_2n, one_div_pos.mpr (mul_pos zero_lt_two hn_pos)]) hEx_pos.le
    · calc
        yT * Ex ≤ 1 * (1 / (5 * M ^ 3)) := mul_le_mul hyT_le1 hEx_le hEx_pos.le zero_le_one
        _ ≤ 1 / (8 * nr) := by rw [one_mul]; exact one_div_le_one_div_of_le (mul_pos (by norm_num) hn_pos) hM3_ge
  · -- Coord 4: α'
    change M * xS * Ey + L + Real.log yT - Real.log (z 5) ∈ Icc (50 * nr) (200 * nr)
    have hxS_nn : 0 ≤ xS := le_trans (one_div_nonneg.mpr (by linarith only [hn_pos])) hxS_ge_2n
    have hMEy_nn : 0 ≤ M * xS * Ey := mul_nonneg (mul_nonneg hM_pos.le hxS_nn) hEy_pos.le
    dsimp only [L]
    exact ⟨by linarith only [hMEy_nn, hlog_α.1], by linarith only [hMEy_le1, hlog_α.2, hn_ge2]⟩
  · -- Coord 5: β'
    change M * yT * Ex + L + Real.log xS - Real.log (z 4) ∈ Icc (50 * nr) (200 * nr)
    have hyT_nn : 0 ≤ yT := le_trans (one_div_nonneg.mpr (by linarith only [hn_pos])) hyT_ge_2n
    have hMEx_nn : 0 ≤ M * yT * Ex := mul_nonneg (mul_nonneg hM_pos.le hyT_nn) hEx_pos.le
    dsimp only [L]
    exact ⟨by linarith only [hMEx_nn, hlog_β.1], by linarith only [hMEx_le1, hlog_β.2, hn_ge2]⟩

/-- Quotient Lipschitz helper: `|N₁/D₁ - N₂/D₂| ≤ |N₁ - N₂| + |D₁ - D₂|` when `D₁, D₂ ≥ 1` and `|N₂| ≤ 1`. -/
private lemma abs_div_sub_div_le {N1 N2 D1 D2 : ℝ} (hD1 : 1 ≤ D1) (hD2 : 1 ≤ D2) (hN2 : |N2| ≤ 1) :
    |N1 / D1 - N2 / D2| ≤ |N1 - N2| + |D1 - D2| := by
  have hD1_pos : 0 < D1 := by linarith
  have hD2_pos : 0 < D2 := by linarith
  have hid : N1 / D1 - N2 / D2 = ((N1 - N2) * D2 + N2 * (D2 - D1)) / (D1 * D2) := by
    field_simp [ne_of_gt hD1_pos, ne_of_gt hD2_pos]; ring
  rw [hid, abs_div, abs_of_pos (mul_pos hD1_pos hD2_pos)]
  have hnum : |(N1 - N2) * D2 + N2 * (D2 - D1)| ≤ |N1 - N2| * D2 + |D1 - D2| := by
    calc
      |(N1 - N2) * D2 + N2 * (D2 - D1)|
          ≤ |(N1 - N2) * D2| + |N2 * (D2 - D1)| := abs_add_le _ _
      _ = |N1 - N2| * D2 + |N2| * |D1 - D2| := by
          rw [abs_mul, abs_of_pos hD2_pos, abs_mul, abs_sub_comm D2 D1]
      _ ≤ |N1 - N2| * D2 + 1 * |D1 - D2| := by gcongr
      _ = |N1 - N2| * D2 + |D1 - D2| := by rw [one_mul]
  rw [div_le_iff₀ (mul_pos hD1_pos hD2_pos)]
  have h1' : |N1 - N2| * D2 ≤ |N1 - N2| * (D1 * D2) := by
    have : D2 ≤ D1 * D2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have h2' : |D1 - D2| ≤ |D1 - D2| * (D1 * D2) := by
    have : 1 ≤ D1 * D2 := by nlinarith
    exact le_mul_of_one_le_right (abs_nonneg _) this
  linarith

private lemma blockMap_lip {n s t u : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) (hsum : s + t + u = n)
    {z w : Fin 6 → ℝ} (hz : z ∈ blockBox n s t) (hw : w ∈ blockBox n s t) :
    dist (blockMap n s t u z) (blockMap n s t u w) ≤ (1 / 2 : ℝ) * dist z w := by
  set nr : ℝ := (n : ℝ)
  set L  : ℝ := 100 * nr
  set M  : ℝ := antiIdentityM n
  have hn_pos : (0 : ℝ) < nr := by dsimp only [nr]; exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast hn
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hs_le : (s : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : s ≤ n)
  have ht_le : (t : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : t ≤ n)
  have hu_le : (u : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : u ≤ n)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by positivity
  have hM_pos : 0 < M := antiIdentityM_pos n
  have hM_ge : 390625 * nr ^ 4 ≤ M := antiIdentityM_ge_poly hn
  have hE_bound : Real.exp (-(M / (4 * nr))) ≤ 1 / (5 * M ^ 3) := exp_neg_M_div_4n_le hn
  have hnr2 : 4 ≤ nr ^ 2 := by nlinarith
  have hnr_le_sq : nr ≤ nr ^ 2 := by nlinarith
  have hnr4 : 4 * nr ^ 2 ≤ nr ^ 4 := by nlinarith
  have hM_ge_big : 1000 * nr ^ 2 ≤ M := by nlinarith
  have hM_ge_nr : 1000 * nr ≤ M := by linarith
  have hM_ge_100 : 100 ≤ M := by linarith
  have hM2_ge : 10000 ≤ M ^ 2 := by nlinarith
  have hd_nn : 0 ≤ dist z w := dist_nonneg
  have hcoord : ∀ k : Fin 6, |z k - w k| ≤ dist z w := fun k => by
    simpa [Real.dist_eq] using dist_le_pi_dist z w k
  have hxz := blockBox_xy hn hs ht (by omega) (by omega) hz
  have hxw := blockBox_xy hn hs ht (by omega) (by omega) hw
  set xSz := z 0 / (10 * nr); set yTz := z 1 / (10 * nr)
  set xSw := w 0 / (10 * nr); set yTw := w 1 / (10 * nr)
  set Eyz := Real.exp (-M * (yTz - z 3)); set Eyw := Real.exp (-M * (yTw - w 3))
  set Exz := Real.exp (-M * (xSz - z 2)); set Exw := Real.exp (-M * (xSw - w 2))
  have hEyz_le : Eyz ≤ 1 / (5 * M ^ 3) := by
    have : -M * (yTz - z 3) ≤ -(M / (4 * nr)) := by
      have := mul_le_mul_of_nonneg_left hxz.2.2.2.2.2 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr this) hE_bound
  have hExz_le : Exz ≤ 1 / (5 * M ^ 3) := by
    have : -M * (xSz - z 2) ≤ -(M / (4 * nr)) := by
      have := mul_le_mul_of_nonneg_left hxz.2.2.2.2.1 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr this) hE_bound
  have hEy_lip : |Eyz - Eyw| ≤ (2 / (5 * M ^ 2)) * dist z w := by
    have ha : M / (4 * nr) ≤ M * (yTz - z 3) := by
      have := mul_le_mul_of_nonneg_left hxz.2.2.2.2.2 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    have hb : M / (4 * nr) ≤ M * (yTw - w 3) := by
      have := mul_le_mul_of_nonneg_left hxw.2.2.2.2.2 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    have h1 := abs_exp_neg_sub_le ha hb
    have harg_eq1 : -(M * (yTz - z 3)) = -M * (yTz - z 3) := by ring
    have harg_eq2 : -(M * (yTw - w 3)) = -M * (yTw - w 3) := by ring
    rw [harg_eq1, harg_eq2] at h1
    have harg_diff : |M * (yTz - z 3) - M * (yTw - w 3)| ≤ 2 * M * dist z w := by
      have hid : M * (yTz - z 3) - M * (yTw - w 3) =
          M * ((z 1 - w 1) / (10 * nr) - (z 3 - w 3)) := by
        dsimp only [yTz, yTw]; ring
      rw [hid, abs_mul, abs_of_pos hM_pos]
      have htri : |(z 1 - w 1) / (10 * nr) - (z 3 - w 3)| ≤
          |(z 1 - w 1) / (10 * nr)| + |z 3 - w 3| := abs_sub _ _
      have h1a : |(z 1 - w 1) / (10 * nr)| ≤ dist z w := by
        rw [abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
        have h10 : (1 : ℝ) ≤ 10 * nr := by linarith only [hn_ge2]
        calc
          |z 1 - w 1| / (10 * nr) ≤ dist z w / 1 :=
            div_le_div₀ hd_nn (hcoord 1) zero_lt_one h10
          _ = dist z w := div_one _
      have h1b : |z 3 - w 3| ≤ dist z w := hcoord 3
      have hsum2 : |(z 1 - w 1) / (10 * nr) - (z 3 - w 3)| ≤ 2 * dist z w := by
        linarith only [htri, h1a, h1b]
      calc
        M * |(z 1 - w 1) / (10 * nr) - (z 3 - w 3)| ≤ M * (2 * dist z w) :=
          mul_le_mul_of_nonneg_left hsum2 hM_pos.le
        _ = 2 * M * dist z w := by ring
    calc
      |Eyz - Eyw| ≤ Real.exp (-(M / (4 * nr))) * |M * (yTz - z 3) - M * (yTw - w 3)| := h1
      _ ≤ (1 / (5 * M ^ 3)) * (2 * M * dist z w) :=
          mul_le_mul hE_bound harg_diff (abs_nonneg _) (by positivity)
      _ = (2 / (5 * M ^ 2)) * dist z w := by field_simp [ne_of_gt hM_pos]
  have hEx_lip : |Exz - Exw| ≤ (2 / (5 * M ^ 2)) * dist z w := by
    have ha : M / (4 * nr) ≤ M * (xSz - z 2) := by
      have := mul_le_mul_of_nonneg_left hxz.2.2.2.2.1 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    have hb : M / (4 * nr) ≤ M * (xSw - w 2) := by
      have := mul_le_mul_of_nonneg_left hxw.2.2.2.2.1 hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    have h1 := abs_exp_neg_sub_le ha hb
    have harg_eq1 : -(M * (xSz - z 2)) = -M * (xSz - z 2) := by ring
    have harg_eq2 : -(M * (xSw - w 2)) = -M * (xSw - w 2) := by ring
    rw [harg_eq1, harg_eq2] at h1
    have harg_diff : |M * (xSz - z 2) - M * (xSw - w 2)| ≤ 2 * M * dist z w := by
      have hid : M * (xSz - z 2) - M * (xSw - w 2) =
          M * ((z 0 - w 0) / (10 * nr) - (z 2 - w 2)) := by
        dsimp only [xSz, xSw]; ring
      rw [hid, abs_mul, abs_of_pos hM_pos]
      have htri : |(z 0 - w 0) / (10 * nr) - (z 2 - w 2)| ≤
          |(z 0 - w 0) / (10 * nr)| + |z 2 - w 2| := abs_sub _ _
      have h1a : |(z 0 - w 0) / (10 * nr)| ≤ dist z w := by
        rw [abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
        have h10 : (1 : ℝ) ≤ 10 * nr := by linarith only [hn_ge2]
        calc
          |z 0 - w 0| / (10 * nr) ≤ dist z w / 1 :=
            div_le_div₀ hd_nn (hcoord 0) zero_lt_one h10
          _ = dist z w := div_one _
      have h1b : |z 2 - w 2| ≤ dist z w := hcoord 2
      have hsum2 : |(z 0 - w 0) / (10 * nr) - (z 2 - w 2)| ≤ 2 * dist z w := by
        linarith only [htri, h1a, h1b]
      calc
        M * |(z 0 - w 0) / (10 * nr) - (z 2 - w 2)| ≤ M * (2 * dist z w) :=
          mul_le_mul_of_nonneg_left hsum2 hM_pos.le
        _ = 2 * M * dist z w := by ring
    calc
      |Exz - Exw| ≤ Real.exp (-(M / (4 * nr))) * |M * (xSz - z 2) - M * (xSw - w 2)| := h1
      _ ≤ (1 / (5 * M ^ 3)) * (2 * M * dist z w) :=
          mul_le_mul hE_bound harg_diff (abs_nonneg _) (by positivity)
      _ = (2 / (5 * M ^ 2)) * dist z w := by field_simp [ne_of_gt hM_pos]
  have hxSw_le1 : xSw ≤ 1 := le_trans hxw.2.1 (div_le_one_of_le₀ hs_ge1 hs_pos.le)
  have hyTw_le1 : yTw ≤ 1 := le_trans hxw.2.2.2.1 (div_le_one_of_le₀ ht_ge1 ht_pos.le)
  have hxSw_nn : 0 ≤ xSw := le_trans (one_div_nonneg.mpr (by linarith only [hs_pos])) hxw.1
  have hyTw_nn : 0 ≤ yTw := le_trans (one_div_nonneg.mpr (by linarith only [ht_pos])) hxw.2.2.1
  -- Product lipschitz bounds |xS*Ey(z) - xS*Ey(w)| and |yT*Ex(z) - yT*Ex(w)|
  have hxTEy_lip : |xSz * Eyz - xSw * Eyw| ≤ (1 / M ^ 2) * dist z w := by
    have hid : xSz * Eyz - xSw * Eyw = (xSz - xSw) * Eyz + xSw * (Eyz - Eyw) := by ring
    rw [hid]
    have htri : |(xSz - xSw) * Eyz + xSw * (Eyz - Eyw)| ≤
        |xSz - xSw| * Eyz + xSw * |Eyz - Eyw| := by
      calc
        |(xSz - xSw) * Eyz + xSw * (Eyz - Eyw)|
            ≤ |(xSz - xSw) * Eyz| + |xSw * (Eyz - Eyw)| := abs_add_le _ _
        _ = |xSz - xSw| * Eyz + xSw * |Eyz - Eyw| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hxSw_nn]
    have hdx : |xSz - xSw| ≤ dist z w := by
      have : xSz - xSw = (z 0 - w 0) / (10 * nr) := by dsimp only [xSz, xSw]; ring
      rw [this, abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
      calc
        |z 0 - w 0| / (10 * nr) ≤ dist z w / 1 :=
          div_le_div₀ hd_nn (hcoord 0) zero_lt_one (by linarith only [hn_ge2])
        _ = dist z w := div_one _
    have h1' : |xSz - xSw| * Eyz ≤ (1 / (5 * M ^ 3)) * dist z w := by
      calc
        |xSz - xSw| * Eyz ≤ dist z w * (1 / (5 * M ^ 3)) :=
          mul_le_mul hdx hEyz_le (Real.exp_pos _).le hd_nn
        _ = (1 / (5 * M ^ 3)) * dist z w := mul_comm _ _
    have h2' : xSw * |Eyz - Eyw| ≤ (2 / (5 * M ^ 2)) * dist z w := by
      calc
        xSw * |Eyz - Eyw| ≤ 1 * ((2 / (5 * M ^ 2)) * dist z w) :=
          mul_le_mul hxSw_le1 hEy_lip (abs_nonneg _) zero_le_one
        _ = (2 / (5 * M ^ 2)) * dist z w := one_mul _
    have hsum_c : 1 / (5 * M ^ 3) + 2 / (5 * M ^ 2) ≤ 1 / M ^ 2 := by
      have hid : 1 / (5 * M ^ 3) + 2 / (5 * M ^ 2) = (1 + 2 * M) / (5 * M ^ 3) := by
        field_simp [ne_of_gt hM_pos]
      rw [hid, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hM_pos 3)) (pow_pos hM_pos 2)]
      have : (1 + 2 * M) * M ^ 2 ≤ 5 * M ^ 3 := by nlinarith only [hM_ge_100, hM2_ge]
      linarith only [this]
    have hmul_c : (1 / (5 * M ^ 3) + 2 / (5 * M ^ 2)) * dist z w ≤ (1 / M ^ 2) * dist z w :=
      mul_le_mul_of_nonneg_right hsum_c hd_nn
    linarith only [htri, h1', h2', hmul_c]
  have hySEx_lip : |yTz * Exz - yTw * Exw| ≤ (1 / M ^ 2) * dist z w := by
    have hid : yTz * Exz - yTw * Exw = (yTz - yTw) * Exz + yTw * (Exz - Exw) := by ring
    rw [hid]
    have htri : |(yTz - yTw) * Exz + yTw * (Exz - Exw)| ≤
        |yTz - yTw| * Exz + yTw * |Exz - Exw| := by
      calc
        |(yTz - yTw) * Exz + yTw * (Exz - Exw)|
            ≤ |(yTz - yTw) * Exz| + |yTw * (Exz - Exw)| := abs_add_le _ _
        _ = |yTz - yTw| * Exz + yTw * |Exz - Exw| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hyTw_nn]
    have hdy : |yTz - yTw| ≤ dist z w := by
      have : yTz - yTw = (z 1 - w 1) / (10 * nr) := by dsimp only [yTz, yTw]; ring
      rw [this, abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
      calc
        |z 1 - w 1| / (10 * nr) ≤ dist z w / 1 :=
          div_le_div₀ hd_nn (hcoord 1) zero_lt_one (by linarith only [hn_ge2])
        _ = dist z w := div_one _
    have h1' : |yTz - yTw| * Exz ≤ (1 / (5 * M ^ 3)) * dist z w := by
      calc
        |yTz - yTw| * Exz ≤ dist z w * (1 / (5 * M ^ 3)) :=
          mul_le_mul hdy hExz_le (Real.exp_pos _).le hd_nn
        _ = (1 / (5 * M ^ 3)) * dist z w := mul_comm _ _
    have h2' : yTw * |Exz - Exw| ≤ (2 / (5 * M ^ 2)) * dist z w := by
      calc
        yTw * |Exz - Exw| ≤ 1 * ((2 / (5 * M ^ 2)) * dist z w) :=
          mul_le_mul hyTw_le1 hEx_lip (abs_nonneg _) zero_le_one
        _ = (2 / (5 * M ^ 2)) * dist z w := one_mul _
    have hsum_c : 1 / (5 * M ^ 3) + 2 / (5 * M ^ 2) ≤ 1 / M ^ 2 := by
      have hid : 1 / (5 * M ^ 3) + 2 / (5 * M ^ 2) = (1 + 2 * M) / (5 * M ^ 3) := by
        field_simp [ne_of_gt hM_pos]
      rw [hid, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hM_pos 3)) (pow_pos hM_pos 2)]
      have : (1 + 2 * M) * M ^ 2 ≤ 5 * M ^ 3 := by nlinarith only [hM_ge_100, hM2_ge]
      linarith only [this]
    have hmul_c : (1 / (5 * M ^ 3) + 2 / (5 * M ^ 2)) * dist z w ≤ (1 / M ^ 2) * dist z w :=
      mul_le_mul_of_nonneg_right hsum_c hd_nn
    linarith only [htri, h1', h2', hmul_c]
  -- Check all 6 coordinates via dist_pi_le_iff
  rw [dist_pi_le_iff (by positivity)]
  intro k
  fin_cases k
  · -- Coord 0: uS'
    rw [Real.dist_eq]
    change |10 * nr * (1 - (u : ℝ) * z 4 / M) / ((s : ℝ) + (t : ℝ) * Eyz) -
            10 * nr * (1 - (u : ℝ) * w 4 / M) / ((s : ℝ) + (t : ℝ) * Eyw)| ≤ 1 / 2 * dist z w
    have hpull : 10 * nr * (1 - (u : ℝ) * z 4 / M) / ((s : ℝ) + (t : ℝ) * Eyz) -
        10 * nr * (1 - (u : ℝ) * w 4 / M) / ((s : ℝ) + (t : ℝ) * Eyw) =
        (10 * nr) * ((1 - (u : ℝ) * z 4 / M) / ((s : ℝ) + (t : ℝ) * Eyz) -
                     (1 - (u : ℝ) * w 4 / M) / ((s : ℝ) + (t : ℝ) * Eyw)) := by ring
    rw [hpull, abs_mul, abs_of_pos (mul_pos (by norm_num) hn_pos)]
    have hNw_le : |1 - (u : ℝ) * w 4 / M| ≤ 1 := by
      have hw4_nn : 0 ≤ w 4 := by linarith only [hw.2.2.2.2.1.1, hn_pos]
      have h1' : 0 ≤ (u : ℝ) * w 4 / M := div_nonneg (mul_nonneg hu_nn hw4_nn) hM_pos.le
      have h2' : (u : ℝ) * w 4 / M ≤ 1 := by
        rw [div_le_one hM_pos]
        have : (u : ℝ) * w 4 ≤ nr * (200 * nr) :=
          mul_le_mul hu_le hw.2.2.2.2.1.2 hw4_nn hn_pos.le
        linarith only [this, hM_ge_big, hnr2]
      rw [abs_le]; constructor <;> linarith only [h1', h2']
    have hq := abs_div_sub_div_le (N1 := 1 - (u : ℝ) * z 4 / M) (N2 := 1 - (u : ℝ) * w 4 / M)
      (D1 := (s : ℝ) + (t : ℝ) * Eyz) (D2 := (s : ℝ) + (t : ℝ) * Eyw)
      (by linarith only [hs_ge1, mul_nonneg ht_pos.le (Real.exp_pos (-M * (yTz - z 3))).le])
      (by linarith only [hs_ge1, mul_nonneg ht_pos.le (Real.exp_pos (-M * (yTw - w 3))).le])
      hNw_le
    have hdN : |(1 - (u : ℝ) * z 4 / M) - (1 - (u : ℝ) * w 4 / M)| ≤ (nr / M) * dist z w := by
      have : (1 - (u : ℝ) * z 4 / M) - (1 - (u : ℝ) * w 4 / M) = -((u : ℝ) / M) * (z 4 - w 4) := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hu_nn hM_pos.le)]
      exact mul_le_mul (div_le_div_of_nonneg_right hu_le hM_pos.le) (hcoord 4) (abs_nonneg _)
        (div_nonneg hn_pos.le hM_pos.le)
    have hdD : |((s : ℝ) + (t : ℝ) * Eyz) - ((s : ℝ) + (t : ℝ) * Eyw)| ≤
        (2 * nr / (5 * M ^ 2)) * dist z w := by
      have : ((s : ℝ) + (t : ℝ) * Eyz) - ((s : ℝ) + (t : ℝ) * Eyw) = (t : ℝ) * (Eyz - Eyw) := by ring
      rw [this, abs_mul, abs_of_pos ht_pos]
      calc
        (t : ℝ) * |Eyz - Eyw| ≤ nr * ((2 / (5 * M ^ 2)) * dist z w) :=
          mul_le_mul ht_le hEy_lip (abs_nonneg _) hn_pos.le
        _ = (2 * nr / (5 * M ^ 2)) * dist z w := by ring
    have hcoef : (10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2)) ≤ 1 / 2 := by
      have h1' : 10 * nr ^ 2 / M ≤ 1 / 4 := by
        rw [div_le_iff₀ hM_pos]; linarith only [hM_ge_big, hnr2]
      have h2' : 4 * nr ^ 2 / M ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hM_pos 2)]
        have : 16 * nr ^ 2 ≤ M ^ 2 := by nlinarith only [hM_ge_big, hM_ge_100, hnr2]
        linarith only [this]
      have hid : (10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2)) =
          10 * nr ^ 2 / M + 4 * nr ^ 2 / M ^ 2 := by
        field_simp [ne_of_gt hM_pos]; ring
      linarith only [hid, h1', h2']
    calc
      10 * nr * |(1 - (u : ℝ) * z 4 / M) / ((s : ℝ) + (t : ℝ) * Eyz) -
          (1 - (u : ℝ) * w 4 / M) / ((s : ℝ) + (t : ℝ) * Eyw)|
          ≤ 10 * nr * ((nr / M + 2 * nr / (5 * M ^ 2)) * dist z w) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith only [hn_pos])
            linarith only [hq, hdN, hdD]
      _ = ((10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2))) * dist z w := by ring
      _ ≤ (1 / 2) * dist z w := mul_le_mul_of_nonneg_right hcoef hd_nn
  · -- Coord 1: vT'
    rw [Real.dist_eq]
    change |10 * nr * (1 - (u : ℝ) * z 5 / M) / ((t : ℝ) + (s : ℝ) * Exz) -
            10 * nr * (1 - (u : ℝ) * w 5 / M) / ((t : ℝ) + (s : ℝ) * Exw)| ≤ 1 / 2 * dist z w
    have hpull : 10 * nr * (1 - (u : ℝ) * z 5 / M) / ((t : ℝ) + (s : ℝ) * Exz) -
        10 * nr * (1 - (u : ℝ) * w 5 / M) / ((t : ℝ) + (s : ℝ) * Exw) =
        (10 * nr) * ((1 - (u : ℝ) * z 5 / M) / ((t : ℝ) + (s : ℝ) * Exz) -
                     (1 - (u : ℝ) * w 5 / M) / ((t : ℝ) + (s : ℝ) * Exw)) := by ring
    rw [hpull, abs_mul, abs_of_pos (mul_pos (by norm_num) hn_pos)]
    have hNw_le : |1 - (u : ℝ) * w 5 / M| ≤ 1 := by
      have hw5_nn : 0 ≤ w 5 := by linarith only [hw.2.2.2.2.2.1, hn_pos]
      have h1' : 0 ≤ (u : ℝ) * w 5 / M := div_nonneg (mul_nonneg hu_nn hw5_nn) hM_pos.le
      have h2' : (u : ℝ) * w 5 / M ≤ 1 := by
        rw [div_le_one hM_pos]
        have : (u : ℝ) * w 5 ≤ nr * (200 * nr) :=
          mul_le_mul hu_le hw.2.2.2.2.2.2 hw5_nn hn_pos.le
        linarith only [this, hM_ge_big, hnr2]
      rw [abs_le]; constructor <;> linarith only [h1', h2']
    have hq := abs_div_sub_div_le (N1 := 1 - (u : ℝ) * z 5 / M) (N2 := 1 - (u : ℝ) * w 5 / M)
      (D1 := (t : ℝ) + (s : ℝ) * Exz) (D2 := (t : ℝ) + (s : ℝ) * Exw)
      (by linarith only [ht_ge1, mul_nonneg hs_pos.le (Real.exp_pos (-M * (xSz - z 2))).le])
      (by linarith only [ht_ge1, mul_nonneg hs_pos.le (Real.exp_pos (-M * (xSw - w 2))).le])
      hNw_le
    have hdN : |(1 - (u : ℝ) * z 5 / M) - (1 - (u : ℝ) * w 5 / M)| ≤ (nr / M) * dist z w := by
      have : (1 - (u : ℝ) * z 5 / M) - (1 - (u : ℝ) * w 5 / M) = -((u : ℝ) / M) * (z 5 - w 5) := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hu_nn hM_pos.le)]
      exact mul_le_mul (div_le_div_of_nonneg_right hu_le hM_pos.le) (hcoord 5) (abs_nonneg _)
        (div_nonneg hn_pos.le hM_pos.le)
    have hdD : |((t : ℝ) + (s : ℝ) * Exz) - ((t : ℝ) + (s : ℝ) * Exw)| ≤
        (2 * nr / (5 * M ^ 2)) * dist z w := by
      have : ((t : ℝ) + (s : ℝ) * Exz) - ((t : ℝ) + (s : ℝ) * Exw) = (s : ℝ) * (Exz - Exw) := by ring
      rw [this, abs_mul, abs_of_pos hs_pos]
      calc
        (s : ℝ) * |Exz - Exw| ≤ nr * ((2 / (5 * M ^ 2)) * dist z w) :=
          mul_le_mul hs_le hEx_lip (abs_nonneg _) hn_pos.le
        _ = (2 * nr / (5 * M ^ 2)) * dist z w := by ring
    have hcoef : (10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2)) ≤ 1 / 2 := by
      have h1' : 10 * nr ^ 2 / M ≤ 1 / 4 := by
        rw [div_le_iff₀ hM_pos]; linarith only [hM_ge_big, hnr2]
      have h2' : 4 * nr ^ 2 / M ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hM_pos 2)]
        have : 16 * nr ^ 2 ≤ M ^ 2 := by nlinarith only [hM_ge_big, hM_ge_100, hnr2]
        linarith only [this]
      have hid : (10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2)) =
          10 * nr ^ 2 / M + 4 * nr ^ 2 / M ^ 2 := by
        field_simp [ne_of_gt hM_pos]; ring
      linarith only [hid, h1', h2']
    calc
      10 * nr * |(1 - (u : ℝ) * z 5 / M) / ((t : ℝ) + (s : ℝ) * Exz) -
          (1 - (u : ℝ) * w 5 / M) / ((t : ℝ) + (s : ℝ) * Exw)|
          ≤ 10 * nr * ((nr / M + 2 * nr / (5 * M ^ 2)) * dist z w) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith only [hn_pos])
            linarith only [hq, hdN, hdD]
      _ = ((10 * nr) * (nr / M + 2 * nr / (5 * M ^ 2))) * dist z w := by ring
      _ ≤ (1 / 2) * dist z w := mul_le_mul_of_nonneg_right hcoef hd_nn
  · -- Coord 2: xT'
    rw [Real.dist_eq]
    change |xSz * Eyz - xSw * Eyw| ≤ 1 / 2 * dist z w
    have h1M2 : 1 / M ^ 2 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hM2_ge])
    exact le_trans hxTEy_lip (mul_le_mul_of_nonneg_right h1M2 hd_nn)
  · -- Coord 3: yS'
    rw [Real.dist_eq]
    change |yTz * Exz - yTw * Exw| ≤ 1 / 2 * dist z w
    have h1M2 : 1 / M ^ 2 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hM2_ge])
    exact le_trans hySEx_lip (mul_le_mul_of_nonneg_right h1M2 hd_nn)
  · -- Coord 4: α'
    rw [Real.dist_eq]
    change |(M * xSz * Eyz + L + Real.log yTz - Real.log (z 5)) -
            (M * xSw * Eyw + L + Real.log yTw - Real.log (w 5))| ≤ 1 / 2 * dist z w
    have hid : (M * xSz * Eyz + L + Real.log yTz - Real.log (z 5)) -
        (M * xSw * Eyw + L + Real.log yTw - Real.log (w 5)) =
        M * (xSz * Eyz - xSw * Eyw) + (Real.log yTz - Real.log yTw) +
        (Real.log (w 5) - Real.log (z 5)) := by ring
    rw [hid]
    have htri : |M * (xSz * Eyz - xSw * Eyw) + (Real.log yTz - Real.log yTw) +
        (Real.log (w 5) - Real.log (z 5))| ≤
        M * |xSz * Eyz - xSw * Eyw| + |Real.log yTz - Real.log yTw| +
        |Real.log (w 5) - Real.log (z 5)| := by
      calc
        |M * (xSz * Eyz - xSw * Eyw) + (Real.log yTz - Real.log yTw) +
            (Real.log (w 5) - Real.log (z 5))|
            ≤ |M * (xSz * Eyz - xSw * Eyw) + (Real.log yTz - Real.log yTw)| +
              |Real.log (w 5) - Real.log (z 5)| := abs_add_le _ _
        _ ≤ |M * (xSz * Eyz - xSw * Eyw)| + |Real.log yTz - Real.log yTw| +
            |Real.log (w 5) - Real.log (z 5)| := by gcongr; exact abs_add_le _ _
        _ = M * |xSz * Eyz - xSw * Eyw| + |Real.log yTz - Real.log yTw| +
            |Real.log (w 5) - Real.log (z 5)| := by rw [abs_mul, abs_of_pos hM_pos]
    have ht1 : M * |xSz * Eyz - xSw * Eyw| ≤ (1 / 100) * dist z w := by
      have h1' : M * |xSz * Eyz - xSw * Eyw| ≤ M * ((1 / M ^ 2) * dist z w) :=
        mul_le_mul_of_nonneg_left hxTEy_lip hM_pos.le
      have h2' : M * ((1 / M ^ 2) * dist z w) = (1 / M) * dist z w := by
        field_simp [ne_of_gt hM_pos]
      have h3' : (1 / M) * dist z w ≤ (1 / 100) * dist z w :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hM_ge_100) hd_nn
      linarith only [h1', h2', h3']
    have ht2 : |Real.log yTz - Real.log yTw| ≤ (1 / 5) * dist z w := by
      have hyTz_ge : 1 / (2 * nr) ≤ yTz :=
        le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith only [ht_le])) hxz.2.2.1
      have hyTw_ge : 1 / (2 * nr) ≤ yTw :=
        le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith only [ht_le])) hxw.2.2.1
      have hlog := abs_log_sub_le (c := 1 / (2 * nr)) (one_div_pos.mpr (mul_pos zero_lt_two hn_pos)) hyTz_ge hyTw_ge
      have hinv : (1 / (2 * nr))⁻¹ = 2 * nr := by field_simp [ne_of_gt hn_pos]
      rw [hinv] at hlog
      have hdy : |yTz - yTw| = |z 1 - w 1| / (10 * nr) := by
        have : yTz - yTw = (z 1 - w 1) / (10 * nr) := by dsimp only [yTz, yTw]; ring
        rw [this, abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
      rw [hdy] at hlog
      have heq : 2 * nr * (|z 1 - w 1| / (10 * nr)) = (1 / 5) * |z 1 - w 1| := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith only [hlog, heq, hcoord 1]
    have ht3 : |Real.log (w 5) - Real.log (z 5)| ≤ (1 / 100) * dist z w := by
      have hw5 : 100 ≤ w 5 := by linarith only [hw.2.2.2.2.2.1, hn_ge2]
      have hz5 : 100 ≤ z 5 := by linarith only [hz.2.2.2.2.2.1, hn_ge2]
      have hlog := abs_log_sub_le (a := w 5) (b := z 5) (c := 100) (by norm_num) hw5 hz5
      rw [abs_sub_comm (w 5) (z 5)] at hlog
      have : (100 : ℝ)⁻¹ * |z 5 - w 5| ≤ (1 / 100) * dist z w := by
        rw [one_div]; exact mul_le_mul_of_nonneg_left (hcoord 5) (by positivity)
      linarith only [hlog, this]
    linarith only [htri, ht1, ht2, ht3, hd_nn]
  · -- Coord 5: β'
    rw [Real.dist_eq]
    change |(M * yTz * Exz + L + Real.log xSz - Real.log (z 4)) -
            (M * yTw * Exw + L + Real.log xSw - Real.log (w 4))| ≤ 1 / 2 * dist z w
    have hid : (M * yTz * Exz + L + Real.log xSz - Real.log (z 4)) -
        (M * yTw * Exw + L + Real.log xSw - Real.log (w 4)) =
        M * (yTz * Exz - yTw * Exw) + (Real.log xSz - Real.log xSw) +
        (Real.log (w 4) - Real.log (z 4)) := by ring
    rw [hid]
    have htri : |M * (yTz * Exz - yTw * Exw) + (Real.log xSz - Real.log xSw) +
        (Real.log (w 4) - Real.log (z 4))| ≤
        M * |yTz * Exz - yTw * Exw| + |Real.log xSz - Real.log xSw| +
        |Real.log (w 4) - Real.log (z 4)| := by
      calc
        |M * (yTz * Exz - yTw * Exw) + (Real.log xSz - Real.log xSw) +
            (Real.log (w 4) - Real.log (z 4))|
            ≤ |M * (yTz * Exz - yTw * Exw) + (Real.log xSz - Real.log xSw)| +
              |Real.log (w 4) - Real.log (z 4)| := abs_add_le _ _
        _ ≤ |M * (yTz * Exz - yTw * Exw)| + |Real.log xSz - Real.log xSw| +
            |Real.log (w 4) - Real.log (z 4)| := by gcongr; exact abs_add_le _ _
        _ = M * |yTz * Exz - yTw * Exw| + |Real.log xSz - Real.log xSw| +
            |Real.log (w 4) - Real.log (z 4)| := by rw [abs_mul, abs_of_pos hM_pos]
    have ht1 : M * |yTz * Exz - yTw * Exw| ≤ (1 / 100) * dist z w := by
      have h1' : M * |yTz * Exz - yTw * Exw| ≤ M * ((1 / M ^ 2) * dist z w) :=
        mul_le_mul_of_nonneg_left hySEx_lip hM_pos.le
      have h2' : M * ((1 / M ^ 2) * dist z w) = (1 / M) * dist z w := by
        field_simp [ne_of_gt hM_pos]
      have h3' : (1 / M) * dist z w ≤ (1 / 100) * dist z w :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hM_ge_100) hd_nn
      linarith only [h1', h2', h3']
    have ht2 : |Real.log xSz - Real.log xSw| ≤ (1 / 5) * dist z w := by
      have hxSz_ge : 1 / (2 * nr) ≤ xSz :=
        le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith only [hs_le])) hxz.1
      have hxSw_ge : 1 / (2 * nr) ≤ xSw :=
        le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith only [hs_le])) hxw.1
      have hlog := abs_log_sub_le (c := 1 / (2 * nr)) (one_div_pos.mpr (mul_pos zero_lt_two hn_pos)) hxSz_ge hxSw_ge
      have hinv : (1 / (2 * nr))⁻¹ = 2 * nr := by field_simp [ne_of_gt hn_pos]
      rw [hinv] at hlog
      have hdx : |xSz - xSw| = |z 0 - w 0| / (10 * nr) := by
        have : xSz - xSw = (z 0 - w 0) / (10 * nr) := by dsimp only [xSz, xSw]; ring
        rw [this, abs_div, abs_of_pos (mul_pos (by norm_num) hn_pos)]
      rw [hdx] at hlog
      have heq : 2 * nr * (|z 0 - w 0| / (10 * nr)) = (1 / 5) * |z 0 - w 0| := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith only [hlog, heq, hcoord 0]
    have ht3 : |Real.log (w 4) - Real.log (z 4)| ≤ (1 / 100) * dist z w := by
      have hw4 : 100 ≤ w 4 := by linarith only [hw.2.2.2.2.1.1, hn_ge2]
      have hz4 : 100 ≤ z 4 := by linarith only [hz.2.2.2.2.1.1, hn_ge2]
      have hlog := abs_log_sub_le (a := w 4) (b := z 4) (c := 100) (by norm_num) hw4 hz4
      rw [abs_sub_comm (w 4) (z 4)] at hlog
      have : (100 : ℝ)⁻¹ * |z 4 - w 4| ≤ (1 / 100) * dist z w := by
        rw [one_div]; exact mul_le_mul_of_nonneg_left (hcoord 4) (by positivity)
      linarith only [hlog, this]
    linarith only [htri, ht1, ht2, ht3, hd_nn]
/-- Existence of a fixed point of `blockMap n s t u` inside `blockBox n s t` via
`ContractingWith.exists_fixedPoint` (handles both `u = 0` and `u ≥ 1` uniformly!). -/
private lemma exists_blockMap_fixedPoint {n s t u : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) (hsum : s + t + u = n) :
    ∃ z ∈ blockBox n s t, blockMap n s t u z = z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have : CompleteSpace (blockBox n s t) := (isClosed_blockBox n s t).completeSpace_coe
  let Φ : blockBox n s t → blockBox n s t :=
    fun z => ⟨blockMap n s t u z.1, blockMap_maps_to hn hs ht hsum z.2⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    exact blockMap_lip hn hs ht hsum z.2 w.2
  let z0 : Fin 6 → ℝ :=
    ![10 * (n : ℝ) / (s : ℝ), 10 * (n : ℝ) / (t : ℝ), 0, 0, 100 * (n : ℝ), 100 * (n : ℝ)]
  have hz0 : z0 ∈ blockBox n s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 10 * (n : ℝ) / (s : ℝ) ∈ Icc (10 * (n : ℝ) / (2 * (s : ℝ))) (10 * (n : ℝ) / (s : ℝ))
      exact ⟨by rw [div_le_div_iff₀ (mul_pos zero_lt_two hs_pos) hs_pos]; nlinarith, le_rfl⟩
    · change 10 * (n : ℝ) / (t : ℝ) ∈ Icc (10 * (n : ℝ) / (2 * (t : ℝ))) (10 * (n : ℝ) / (t : ℝ))
      exact ⟨by rw [div_le_div_iff₀ (mul_pos zero_lt_two ht_pos) ht_pos]; nlinarith, le_rfl⟩
    · change (0 : ℝ) ∈ Icc 0 (1 / (8 * (n : ℝ)))
      exact ⟨le_rfl, by positivity⟩
    · change (0 : ℝ) ∈ Icc 0 (1 / (8 * (n : ℝ)))
      exact ⟨le_rfl, by positivity⟩
    · change 100 * (n : ℝ) ∈ Icc (50 * (n : ℝ)) (200 * (n : ℝ))
      exact ⟨by linarith, by linarith⟩
    · change 100 * (n : ℝ) ∈ Icc (50 * (n : ℝ)) (200 * (n : ℝ))
      exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hy_fp, _, _⟩ := hcontract.exists_fixedPoint ⟨z0, hz0⟩ (edist_ne_top _ _)
  exact ⟨y.1, y.2, congrArg Subtype.val hy_fp⟩

end Contraction

/-! ### Part 5: Partition Counting and Main Theorem 3 -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Valid ordered partitions `(S, T, U)` of `Fin n` (`0 ↦ S, 1 ↦ T, 2 ↦ U`) with
`S` and `T` both nonempty. -/
def validPartitions (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun f => (∃ i : Fin n, f i = 0) ∧ (∃ j : Fin n, f j = 1))

/-- For every `n ≥ 2`, `2^(n+1) ≤ 3^n`. -/
lemma two_pow_succ_le_three_pow (n : ℕ) (hn : 2 ≤ n) : 2 ^ (n + 1) ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      _ ≤ 2 * 3 ^ k := by omega
      _ ≤ 3 * 3 ^ k := by omega
      _ = 3 ^ (k + 1) := by ring

/-- Exact inclusion-exclusion count: `|(validPartitions n)| = 3^n - 2^(n+1) + 1` for `n ≥ 2`. -/
lemma card_validPartitions {n : ℕ} (hn : 2 ≤ n) :
    (validPartitions n).card = 3 ^ n - 2 ^ (n + 1) + 1 := by
  classical
  let A : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f => ∀ i, f i ≠ 0)
  let B : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f => ∀ i, f i ≠ 1)
  have hcompl : validPartitions n = Finset.univ \ (A ∪ B) := by
    ext f
    simp only [validPartitions, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union, not_or, not_forall, Classical.not_not]
  have hcard_A : A.card = 2 ^ n := by
    let e : (Fin n → Fin 2) → (Fin n → Fin 3) := fun g i => if g i = 0 then 1 else 2
    have hinj : Function.Injective e := by
      intro g₁ g₂ h
      funext i
      have hi := congrFun h i
      dsimp only [e] at hi
      by_cases h1 : g₁ i = 0 <;> by_cases h2 : g₂ i = 0
      · rw [h1, h2]
      · simp [h1, h2] at hi
      · simp [h1, h2] at hi
      · have hg1 : g₁ i = 1 := (fin2_cases (g₁ i)).resolve_left h1
        have hg2 : g₂ i = 1 := (fin2_cases (g₂ i)).resolve_left h2
        rw [hg1, hg2]
    have himg : A = Finset.univ.image e := by
      ext f
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨fun i => if f i = 1 then 0 else 1, ?_⟩
        funext i
        have h0 := hf i
        dsimp only [e]
        rcases fin3_cases (f i) with hfi | hfi | hfi
        · exact absurd hfi h0
        · simp [hfi]
        · simp [hfi]
      · rintro ⟨g, rfl⟩ i
        dsimp only [e]
        split_ifs <;> decide
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_B : B.card = 2 ^ n := by
    let e : (Fin n → Fin 2) → (Fin n → Fin 3) := fun g i => if g i = 0 then 0 else 2
    have hinj : Function.Injective e := by
      intro g₁ g₂ h
      funext i
      have hi := congrFun h i
      dsimp only [e] at hi
      by_cases h1 : g₁ i = 0 <;> by_cases h2 : g₂ i = 0
      · rw [h1, h2]
      · simp [h1, h2] at hi
      · simp [h1, h2] at hi
      · have hg1 : g₁ i = 1 := (fin2_cases (g₁ i)).resolve_left h1
        have hg2 : g₂ i = 1 := (fin2_cases (g₂ i)).resolve_left h2
        rw [hg1, hg2]
    have himg : B = Finset.univ.image e := by
      ext f
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨fun i => if f i = 0 then 0 else 1, ?_⟩
        funext i
        have h1 := hf i
        dsimp only [e]
        rcases fin3_cases (f i) with hfi | hfi | hfi
        · simp [hfi]
        · exact absurd hfi h1
        · simp [hfi]
      · rintro ⟨g, rfl⟩ i
        dsimp only [e]
        split_ifs <;> decide
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_AB : (A ∩ B).card = 1 := by
    have heq : A ∩ B = {fun _ => (2 : Fin 3)} := by
      ext f
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1⟩
        funext i
        have hi0 := h0 i; have hi1 := h1 i
        rcases fin3_cases (f i) with hfi | hfi | hfi
        · exact absurd hfi hi0
        · exact absurd hfi hi1
        · exact hfi
      · rintro rfl
        exact ⟨fun _ => show (2 : Fin 3) ≠ 0 by decide, fun _ => show (2 : Fin 3) ≠ 1 by decide⟩
    rw [heq, Finset.card_singleton]
  have hcard_union : (A ∪ B).card = 2 ^ (n + 1) - 1 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hcard_A, hcard_B, hcard_AB] at h
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega
  have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
  have hcard_all : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_all, hcard_union]
  have h2le3 : 2 ^ (n + 1) ≤ 3 ^ n := two_pow_succ_le_three_pow n hn
  have h1le2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by norm_num)
  omega

/-- Every valid partition `f ∈ validPartitions n` yields a strictly regular Logit QRE `(p, q)`
of `antiIdentity n (antiIdentityM n)` whose support above `1 / (2 * n)` uniquely recovers `f`. -/
private lemma exists_regular_qre_of_partition {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → Fin 3) (hf : f ∈ validPartitions n) :
    ∃ pq : (Fin n → ℝ) × (Fin n → ℝ),
      IsRegularLogitQRE (antiIdentity n (antiIdentityM n)) (antiIdentity n (antiIdentityM n))
        1 pq.1 pq.2 ∧
      (∀ i : Fin n, f i = 0 → 1 / (2 * (n : ℝ)) ≤ pq.1 i ∧ pq.2 i < 1 / (2 * (n : ℝ))) ∧
      (∀ i : Fin n, f i = 1 → pq.1 i < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ pq.2 i) ∧
      (∀ i : Fin n, f i = 2 → pq.1 i < 1 / (2 * (n : ℝ)) ∧ pq.2 i < 1 / (2 * (n : ℝ))) := by
  classical
  set nr : ℝ := (n : ℝ)
  set L  : ℝ := 100 * nr
  set M  : ℝ := antiIdentityM n
  have hn_pos : (0 : ℝ) < nr := by dsimp only [nr]; exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast hn
  have hM_pos : 0 < M := antiIdentityM_pos n
  have hM_ge : 390625 * nr ^ 4 ≤ M := antiIdentityM_ge_poly hn
  have hnr2 : 4 ≤ nr ^ 2 := by nlinarith
  have hnr_le_sq : nr ≤ nr ^ 2 := by nlinarith
  have hnr4 : 4 * nr ^ 2 ≤ nr ^ 4 := by nlinarith
  have hM_ge_big : 2000 * nr ^ 2 ≤ M := by linarith
  have hM_ge_nr : 2000 * nr ≤ M := by linarith
  have hM_ge1 : (1 : ℝ) ≤ M := by linarith
  have hE_bound : Real.exp (-(M / (4 * nr))) ≤ 1 / (5 * M ^ 3) := exp_neg_M_div_4n_le hn
  let Sset := Finset.univ.filter (fun i : Fin n => f i = 0)
  let Tset := Finset.univ.filter (fun i : Fin n => f i = 1)
  let Uset := Finset.univ.filter (fun i : Fin n => f i = 2)
  set s := Sset.card
  set t := Tset.card
  set u := Uset.card
  have hf_mem := (Finset.mem_filter.mp hf).2
  have hs : 1 ≤ s := Finset.card_pos.mpr (by
    rcases hf_mem.1 with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have ht : 1 ≤ t := Finset.card_pos.mpr (by
    rcases hf_mem.2 with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hsum_stu : s + t + u = n := by
    have hdisjST : Disjoint Sset Tset := Finset.disjoint_filter.mpr (fun i _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide))
    have hdisjSTU : Disjoint (Sset ∪ Tset) Uset := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun i _ h0 h2 => by rw [h0] at h2; exact absurd h2 (by decide)),
             Finset.disjoint_filter.mpr (fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))⟩
    have hunion : (Sset ∪ Tset) ∪ Uset = Finset.univ := by
      ext i
      simp only [Sset, Tset, Uset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases fin3_cases (f i) with h | h | h <;> simp [h]
    have h1 := Finset.card_union_of_disjoint hdisjSTU
    have h2 := Finset.card_union_of_disjoint hdisjST
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨z, hz_box, hz_fp⟩ := exists_blockMap_fixedPoint hn hs ht hsum_stu
  -- Extract the 6 positive block values
  set xS : ℝ := z 0 / (10 * nr)
  set yT : ℝ := z 1 / (10 * nr)
  set xT : ℝ := z 2
  set yS : ℝ := z 3
  set α  : ℝ := z 4
  set β  : ℝ := z 5
  set xU : ℝ := α / M
  set yU : ℝ := β / M
  set Ey : ℝ := Real.exp (-M * (yT - yS))
  set Ex : ℝ := Real.exp (-M * (xS - xT))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hs_le : (s : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : s ≤ n)
  have ht_le : (t : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : t ≤ n)
  have hu_le : (u : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : u ≤ n)
  have hxS_lo : 1 / (2 * (s : ℝ)) ≤ xS := by
    have := div_le_div_of_nonneg_right hz_box.1.1 (by positivity : (0 : ℝ) ≤ 10 * nr)
    have heq : 10 * nr / (2 * (s : ℝ)) / (10 * nr) = 1 / (2 * (s : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hs_pos]
    linarith
  have hxS_hi : xS ≤ 1 / (s : ℝ) := by
    have := div_le_div_of_nonneg_right hz_box.1.2 (by positivity : (0 : ℝ) ≤ 10 * nr)
    have heq : 10 * nr / (s : ℝ) / (10 * nr) = 1 / (s : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hs_pos]
    linarith
  have hyT_lo : 1 / (2 * (t : ℝ)) ≤ yT := by
    have := div_le_div_of_nonneg_right hz_box.2.1.1 (by positivity : (0 : ℝ) ≤ 10 * nr)
    have heq : 10 * nr / (2 * (t : ℝ)) / (10 * nr) = 1 / (2 * (t : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
    linarith
  have hyT_hi : yT ≤ 1 / (t : ℝ) := by
    have := div_le_div_of_nonneg_right hz_box.2.1.2 (by positivity : (0 : ℝ) ≤ 10 * nr)
    have heq : 10 * nr / (t : ℝ) / (10 * nr) = 1 / (t : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
    linarith
  have hxS_pos : 0 < xS := lt_of_lt_of_le (by positivity) hxS_lo
  have hyT_pos : 0 < yT := lt_of_lt_of_le (by positivity) hyT_lo
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hz_box.2.2.2.2.1.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hz_box.2.2.2.2.2.1
  have hxU_pos : 0 < xU := div_pos hα_pos hM_pos
  have hyU_pos : 0 < yU := div_pos hβ_pos hM_pos
  -- Extract the 6 fixed-point equations
  have hfp0 : z 0 = 10 * nr * (1 - (u : ℝ) * α / M) / ((s : ℝ) + (t : ℝ) * Ey) :=
    (congrFun hz_fp 0).symm
  have hfp1 : z 1 = 10 * nr * (1 - (u : ℝ) * β / M) / ((t : ℝ) + (s : ℝ) * Ex) :=
    (congrFun hz_fp 1).symm
  have hfp2 : xT = xS * Ey := (congrFun hz_fp 2).symm
  have hfp3 : yS = yT * Ex := (congrFun hz_fp 3).symm
  have hfp4 : α = M * xS * Ey + L + Real.log yT - Real.log β := (congrFun hz_fp 4).symm
  have hfp5 : β = M * yT * Ex + L + Real.log xS - Real.log α := (congrFun hz_fp 5).symm
  have hxT_pos : 0 < xT := by rw [hfp2]; exact mul_pos hxS_pos (Real.exp_pos _)
  have hyS_pos : 0 < yS := by rw [hfp3]; exact mul_pos hyT_pos (Real.exp_pos _)
  -- Normalization equations: s*xS + t*xT + u*xU = 1 and s*yS + t*yT + u*yU = 1
  have hnorm_x : (s : ℝ) * xS + (t : ℝ) * xT + (u : ℝ) * xU = 1 := by
    have h1 : xS = (1 - (u : ℝ) * xU) / ((s : ℝ) + (t : ℝ) * Ey) := by
      dsimp only [xS, xU]
      rw [hfp0]
      field_simp [ne_of_gt hn_pos, ne_of_gt hM_pos]
    have hden : (s : ℝ) + (t : ℝ) * Ey ≠ 0 :=
      ne_of_gt (add_pos hs_pos (mul_pos ht_pos (Real.exp_pos _)))
    have h2 : xS * ((s : ℝ) + (t : ℝ) * Ey) = 1 - (u : ℝ) * xU := (eq_div_iff hden).mp h1
    rw [hfp2]
    linarith
  have hnorm_y : (s : ℝ) * yS + (t : ℝ) * yT + (u : ℝ) * yU = 1 := by
    have h1 : yT = (1 - (u : ℝ) * yU) / ((t : ℝ) + (s : ℝ) * Ex) := by
      dsimp only [yT, yU]
      rw [hfp1]
      field_simp [ne_of_gt hn_pos, ne_of_gt hM_pos]
    have hden : (t : ℝ) + (s : ℝ) * Ex ≠ 0 :=
      ne_of_gt (add_pos ht_pos (mul_pos hs_pos (Real.exp_pos _)))
    have h2 : yT * ((t : ℝ) + (s : ℝ) * Ex) = 1 - (u : ℝ) * yU := (eq_div_iff hden).mp h1
    rw [hfp3]
    linarith
  -- Ratio equations among xS, xT, xU and yS, yT, yU
  have hlogM : Real.log M = L := Real.log_exp L
  have hratio_xTxS : xT / xS = Real.exp (-M * (yT - yS)) := by
    rw [hfp2, mul_div_cancel_left₀ _ (ne_of_gt hxS_pos)]
  have hratio_ySyT : yS / yT = Real.exp (-M * (xS - xT)) := by
    rw [hfp3, mul_div_cancel_left₀ _ (ne_of_gt hyT_pos)]
  have hratio_yUyT : yU / yT = Real.exp (-M * (xU - xT)) := by
    have h1 : M * (xU - xT) = Real.log (yT / yU) := by
      have hMxU : M * xU = α := mul_div_cancel₀ α (ne_of_gt hM_pos)
      have hMxT : M * xT = M * xS * Ey := by rw [hfp2]; ring
      rw [Real.log_div (ne_of_gt hyT_pos) (ne_of_gt hyU_pos),
          show Real.log yU = Real.log β - L by
            rw [Real.log_div (ne_of_gt hβ_pos) (ne_of_gt hM_pos), hlogM]]
      linarith
    rw [show -M * (xU - xT) = -(M * (xU - xT)) by ring, h1, Real.exp_neg,
        Real.exp_log (div_pos hyT_pos hyU_pos), inv_div]
  have hratio_xUxS : xU / xS = Real.exp (-M * (yU - yS)) := by
    have h1 : M * (yU - yS) = Real.log (xS / xU) := by
      have hMyU : M * yU = β := mul_div_cancel₀ β (ne_of_gt hM_pos)
      have hMyS : M * yS = M * yT * Ex := by rw [hfp3]; ring
      rw [Real.log_div (ne_of_gt hxS_pos) (ne_of_gt hxU_pos),
          show Real.log xU = Real.log α - L by
            rw [Real.log_div (ne_of_gt hα_pos) (ne_of_gt hM_pos), hlogM]]
      linarith
    rw [show -M * (yU - yS) = -(M * (yU - yS)) by ring, h1, Real.exp_neg,
        Real.exp_log (div_pos hxS_pos hxU_pos), inv_div]
  -- Define the candidate equilibrium (p, q) on Fin n
  let p : Fin n → ℝ := fun i => if f i = 0 then xS else if f i = 1 then xT else xU
  let q : Fin n → ℝ := fun i => if f i = 0 then yS else if f i = 1 then yT else yU
  have hp_pos : ∀ i, 0 < p i := fun i => by dsimp only [p]; split_ifs <;> assumption
  have hq_pos : ∀ i, 0 < q i := fun i => by dsimp only [q]; split_ifs <;> assumption
  -- Helper: sum of block-constant function over Fin n
  have hsum_block : ∀ (c0 c1 c2 : ℝ),
      ∑ i : Fin n, (if f i = 0 then c0 else if f i = 1 then c1 else c2) =
      (s : ℝ) * c0 + (t : ℝ) * c1 + (u : ℝ) * c2 := by
    intro c0 c1 c2
    have h1 : ∀ i : Fin n, (if f i = 0 then c0 else if f i = 1 then c1 else c2) =
        (if f i = 0 then c0 else 0) + (if f i = 1 then c1 else 0) + (if f i = 2 then c2 else 0) := by
      intro i; rcases fin3_cases (f i) with h | h | h <;> simp [h]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hp_sum : ∑ i : Fin n, p i = 1 := by
    dsimp only [p]; rw [hsum_block, hnorm_x]
  have hq_sum : ∑ i : Fin n, q i = 1 := by
    dsimp only [q]; rw [hsum_block, hnorm_y]
  -- Verify all pairwise ratio identities for p and q
  have hratio_p : ∀ i j : Fin n, p i / p j = Real.exp (-M * q i - (-M * q j)) := by
    intro i j
    have hsimp : -M * q i - (-M * q j) = -M * (q i - q j) := by ring
    rw [hsimp]
    dsimp only [p, q]
    rcases fin3_cases (f i) with hi | hi | hi <;> rcases fin3_cases (f j) with hj | hj | hj <;>
      simp only [hi, hj, ↓reduceIte, Fin.isValue, Fin.reduceEq, sub_self, mul_zero,
        Real.exp_zero, div_self (ne_of_gt hxS_pos), div_self (ne_of_gt hxT_pos),
        div_self (ne_of_gt hxU_pos)]
    · -- (0, 1): xS / xT
      rw [show xS / xT = (xT / xS)⁻¹ by rw [inv_div], hratio_xTxS, ← Real.exp_neg]
      congr 1; ring
    · -- (0, 2): xS / xU
      rw [show xS / xU = (xU / xS)⁻¹ by rw [inv_div], hratio_xUxS, ← Real.exp_neg]
      congr 1; ring
    · -- (1, 0): xT / xS
      exact hratio_xTxS
    · -- (1, 2): xT / xU
      rw [show xT / xU = (xT / xS) / (xU / xS) by field_simp [ne_of_gt hxS_pos, ne_of_gt hxU_pos],
          hratio_xTxS, hratio_xUxS, ← Real.exp_sub]
      congr 1; ring
    · -- (2, 0): xU / xS
      exact hratio_xUxS
    · -- (2, 1): xU / xT
      rw [show xU / xT = (xU / xS) / (xT / xS) by field_simp [ne_of_gt hxS_pos, ne_of_gt hxT_pos],
          hratio_xUxS, hratio_xTxS, ← Real.exp_sub]
      congr 1; ring
  have hratio_q : ∀ i j : Fin n, q i / q j = Real.exp (-M * p i - (-M * p j)) := by
    intro i j
    have hsimp : -M * p i - (-M * p j) = -M * (p i - p j) := by ring
    rw [hsimp]
    dsimp only [p, q]
    rcases fin3_cases (f i) with hi | hi | hi <;> rcases fin3_cases (f j) with hj | hj | hj <;>
      simp only [hi, hj, ↓reduceIte, Fin.isValue, Fin.reduceEq, sub_self, mul_zero,
        Real.exp_zero, div_self (ne_of_gt hyS_pos), div_self (ne_of_gt hyT_pos),
        div_self (ne_of_gt hyU_pos)]
    · -- (0, 1): yS / yT
      exact hratio_ySyT
    · -- (0, 2): yS / yU
      rw [show yS / yU = (yS / yT) / (yU / yT) by field_simp [ne_of_gt hyT_pos, ne_of_gt hyU_pos],
          hratio_ySyT, hratio_yUyT, ← Real.exp_sub]
      congr 1; ring
    · -- (1, 0): yT / yS
      rw [show yT / yS = (yS / yT)⁻¹ by rw [inv_div], hratio_ySyT, ← Real.exp_neg]
      congr 1; ring
    · -- (1, 2): yT / yU
      rw [show yT / yU = (yU / yT)⁻¹ by rw [inv_div], hratio_yUyT, ← Real.exp_neg]
      congr 1; ring
    · -- (2, 0): yU / yS
      rw [show yU / yS = (yU / yT) / (yS / yT) by field_simp [ne_of_gt hyT_pos, ne_of_gt hyS_pos],
          hratio_yUyT, hratio_ySyT, ← Real.exp_sub]
      congr 1; ring
    · -- (2, 1): yU / yT
      exact hratio_yUyT
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hqre : IsLogitQRE (antiIdentity n M) (antiIdentity n M) 1 p q := by
    constructor
    · apply eq_softmax_of_ratio p _ hp_sum hp_pos
      intro i j; simpa [antiIdentity_mulVec] using hratio_p i j
    · apply eq_softmax_of_ratio q _ hq_sum hq_pos
      intro i j; simpa [antiIdentity_transpose, antiIdentity_mulVec] using hratio_q i j
  -- Decay bounds on Ey, Ex for regularity and separation
  have hEy_le : Ey ≤ 1 / (5 * M ^ 3) := by
    have h2t : 1 / (2 * nr) ≤ yT :=
      le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith)) hyT_lo
    have hgap : 1 / (4 * nr) ≤ yT - yS := by
      have h48 : 1 / (2 * nr) - 1 / (8 * nr) = 3 / (8 * nr) := by field_simp [ne_of_gt hn_pos]; ring
      have h38 : 1 / (4 * nr) ≤ 3 / (8 * nr) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
      linarith [hz_box.2.2.2.1.2]
    have harg : -M * (yT - yS) ≤ -(M / (4 * nr)) := by
      have := mul_le_mul_of_nonneg_left hgap hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) hE_bound
  have hEx_le : Ex ≤ 1 / (5 * M ^ 3) := by
    have h2s : 1 / (2 * nr) ≤ xS :=
      le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith)) hxS_lo
    have hgap : 1 / (4 * nr) ≤ xS - xT := by
      have h48 : 1 / (2 * nr) - 1 / (8 * nr) = 3 / (8 * nr) := by field_simp [ne_of_gt hn_pos]; ring
      have h38 : 1 / (4 * nr) ≤ 3 / (8 * nr) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
      linarith [hz_box.2.2.1.2]
    have harg : -M * (xS - xT) ≤ -(M / (4 * nr)) := by
      have := mul_le_mul_of_nonneg_left hgap hM_pos.le
      linarith [show M * (1 / (4 * nr)) = M / (4 * nr) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) hE_bound
  have hxU_le8 : xU ≤ 1 / (8 * nr) := by
    dsimp only [xU]
    rw [div_le_div_iff₀ hM_pos (mul_pos (by norm_num) hn_pos), one_mul]
    have hα : α ≤ 200 * nr := hz_box.2.2.2.2.1.2
    have hmul : α * (8 * nr) ≤ 1600 * nr ^ 2 := by
      calc
        α * (8 * nr) ≤ (200 * nr) * (8 * nr) :=
          mul_le_mul_of_nonneg_right hα (by linarith only [hn_pos])
        _ = 1600 * nr ^ 2 := by ring
    linarith only [hM_ge_big, hmul, hnr2]
  have hyU_le8 : yU ≤ 1 / (8 * nr) := by
    dsimp only [yU]
    rw [div_le_div_iff₀ hM_pos (mul_pos (by norm_num) hn_pos), one_mul]
    have hβ : β ≤ 200 * nr := hz_box.2.2.2.2.2.2
    have hmul : β * (8 * nr) ≤ 1600 * nr ^ 2 := by
      calc
        β * (8 * nr) ≤ (200 * nr) * (8 * nr) :=
          mul_le_mul_of_nonneg_right hβ (by linarith only [hn_pos])
        _ = 1600 * nr ^ 2 := by ring
    linarith only [hM_ge_big, hmul, hnr2]
  have h18_lt_14 : 1 / (8 * nr) ≤ 1 / (4 * nr) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
  have hxU_le : xU ≤ 1 / (4 * nr) := le_trans hxU_le8 h18_lt_14
  have hyU_le : yU ≤ 1 / (4 * nr) := le_trans hyU_le8 h18_lt_14
  have h14_lt_12 : 1 / (4 * nr) < 1 / (2 * nr) := by
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
  have h18_lt_12 : 1 / (8 * nr) < 1 / (2 * nr) := by
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hn_pos)]; linarith
  -- Regularity via antiIdentity_block_regular
  have hreg : (qreJacobian (antiIdentity n M) (antiIdentity n M) 1 1 p q).det ≠ 0 := by
    apply antiIdentity_block_regular (by linarith [hM_ge_nr])
      p q hp_pos hq_pos hp_sum hq_sum f
    · intro i hi2
      have hM2E : M ^ 2 * (1 / (5 * M ^ 3)) ≤ 1 / 4 := by
        have hid : M ^ 2 * (1 / (5 * M ^ 3)) = 1 / (5 * M) := by field_simp [ne_of_gt hM_pos]
        rw [hid, div_le_div_iff₀ (mul_pos (by norm_num) hM_pos) (by norm_num)]
        linarith [hM_ge1]
      dsimp only [p, q]
      rcases fin3_cases (f i) with hfi | hfi | hfi
      · simp only [hfi, ↓reduceIte]
        rw [hfp3]
        have hxS1 : xS ≤ 1 := le_trans hxS_hi (div_le_one_of_le₀ (by exact_mod_cast hs) hs_pos.le)
        have hyT1 : yT ≤ 1 := le_trans hyT_hi (div_le_one_of_le₀ (by exact_mod_cast ht) ht_pos.le)
        have hprod1 : xS * (yT * Ex) ≤ 1 / (5 * M ^ 3) := by
          have h1a : yT * Ex ≤ 1 * (1 / (5 * M ^ 3)) :=
            mul_le_mul hyT1 hEx_le (Real.exp_pos _).le zero_le_one
          have h1b : xS * (yT * Ex) ≤ 1 * (1 / (5 * M ^ 3)) :=
            mul_le_mul hxS1 (by linarith) (mul_nonneg hyT_pos.le (Real.exp_pos _).le) zero_le_one
          linarith
        have h1' : M ^ 2 * xS * (yT * Ex) ≤ M ^ 2 * (1 / (5 * M ^ 3)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod1 (sq_nonneg M)
        linarith
      · simp only [hfi, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [hfp2]
        have hxS1 : xS ≤ 1 := le_trans hxS_hi (div_le_one_of_le₀ (by exact_mod_cast hs) hs_pos.le)
        have hyT1 : yT ≤ 1 := le_trans hyT_hi (div_le_one_of_le₀ (by exact_mod_cast ht) ht_pos.le)
        have hprod1 : xS * Ey * yT ≤ 1 / (5 * M ^ 3) := by
          have h1a : xS * Ey ≤ 1 * (1 / (5 * M ^ 3)) :=
            mul_le_mul hxS1 hEy_le (Real.exp_pos _).le zero_le_one
          have h1b : (xS * Ey) * yT ≤ (1 / (5 * M ^ 3)) * 1 :=
            mul_le_mul (by linarith) hyT1 hyT_pos.le (by positivity)
          linarith
        have h1' : M ^ 2 * (xS * Ey) * yT ≤ M ^ 2 * (1 / (5 * M ^ 3)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod1 (sq_nonneg M)
        linarith
      · exact absurd hfi hi2
    · intro i hi2
      dsimp only [p, q]
      simp only [hi2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hprod : M ^ 2 * xU * yU = α * β := by
        dsimp only [xU, yU]; field_simp [ne_of_gt hM_pos]
      rw [hprod]
      have hα_ge : 50 * nr ≤ α := hz_box.2.2.2.2.1.1
      have hβ_ge : 50 * nr ≤ β := hz_box.2.2.2.2.2.1
      nlinarith only [hα_ge, hβ_ge, hn_ge2]
    · -- ∑_{i ∈ S} p i = s * xS = 1 - t * xT - u * xU ≥ 3/4
      have hsumS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = 0), p i = (s : ℝ) * xS := by
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = 0), p i = xS := by
          intro i hi; dsimp only [p]; rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsumS]
      have ht_xT : (t : ℝ) * xT ≤ 1 / 8 := by
        calc
          (t : ℝ) * xT ≤ nr * (1 / (8 * nr)) :=
            mul_le_mul ht_le hz_box.2.2.1.2 hxT_pos.le hn_pos.le
          _ = 1 / 8 := by field_simp [ne_of_gt hn_pos]
      have hu_xU : (u : ℝ) * xU ≤ 1 / 8 := by
        calc
          (u : ℝ) * xU ≤ nr * (1 / (8 * nr)) :=
            mul_le_mul hu_le hxU_le8 hxU_pos.le hn_pos.le
          _ = 1 / 8 := by field_simp [ne_of_gt hn_pos]
      linarith [hnorm_x, ht_xT, hu_xU]
    · -- ∑_{i ∈ T} q i = t * yT = 1 - s * yS - u * yU ≥ 3/4
      have hsumT : ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = 1), q i = (t : ℝ) * yT := by
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = 1), q i = yT := by
          intro i hi
          have hfi := (Finset.mem_filter.mp hi).2
          dsimp only [q]; rw [if_neg (by rw [hfi]; decide), if_pos hfi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsumT]
      have hs_yS : (s : ℝ) * yS ≤ 1 / 8 := by
        calc
          (s : ℝ) * yS ≤ nr * (1 / (8 * nr)) :=
            mul_le_mul hs_le hz_box.2.2.2.1.2 hyS_pos.le hn_pos.le
          _ = 1 / 8 := by field_simp [ne_of_gt hn_pos]
      have hu_yU : (u : ℝ) * yU ≤ 1 / 8 := by
        calc
          (u : ℝ) * yU ≤ nr * (1 / (8 * nr)) :=
            mul_le_mul hu_le hyU_le8 hyU_pos.le hn_pos.le
          _ = 1 / 8 := by field_simp [ne_of_gt hn_pos]
      linarith [hnorm_y, hs_yS, hu_yU]
    · intro i hi2; dsimp only [p]; rw [if_neg (by rw [hi2]; decide), if_neg (by rw [hi2]; decide)]
      exact hxU_le
    · intro i hi2; dsimp only [q]; rw [if_neg (by rw [hi2]; decide), if_neg (by rw [hi2]; decide)]
      exact hyU_le
  refine ⟨(p, q), ⟨hqre, hreg⟩, ?_, ?_, ?_⟩
  · intro i hi0
    dsimp only [p, q]; simp only [hi0, ↓reduceIte]
    exact ⟨le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two hs_pos) (by linarith only [hs_le])) hxS_lo,
           lt_of_le_of_lt hz_box.2.2.2.1.2 h18_lt_12⟩
  · intro i hi1
    dsimp only [p, q]; simp only [hi1, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact ⟨lt_of_le_of_lt hz_box.2.2.1.2 h18_lt_12,
           le_trans (one_div_le_one_div_of_le (mul_pos zero_lt_two ht_pos) (by linarith only [ht_le])) hyT_lo⟩
  · intro i hi2
    dsimp only [p, q]; simp only [hi2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact ⟨lt_of_le_of_lt hxU_le h14_lt_12, lt_of_le_of_lt hyU_le h14_lt_12⟩

/-- **Theorem 3 (`anti_identity_at_least_3pow_n`):**
For EVERY `n ≥ 2`, at explicit `M = antiIdentityM n = exp (100 * n) > 0`, the `n × n`
symmetric anti-identity game `A = B = -M • I_n` possesses at least `3^n - 2^(n+1) + 2`
pairwise distinct **strictly regular** (`det J ≠ 0`) Logit QREs at `λ = 1`. -/
theorem anti_identity_at_least_3pow_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 < M ∧
      ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        S.card = 3 ^ n - 2 ^ (n + 1) + 2 ∧
        ∀ pq ∈ S, IsRegularLogitQRE (antiIdentity n M) (antiIdentity n M) 1 pq.1 pq.2 := by
  classical
  refine ⟨antiIdentityM n, antiIdentityM_pos n, ?_⟩
  have hM_gt_n : (n : ℝ) < antiIdentityM n := by
    have hpoly := antiIdentityM_ge_poly hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_sq : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn_4 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
    nlinarith
  -- Choose one regular QRE for every valid partition f ∈ validPartitions n
  let P := validPartitions n
  have hex : ∀ f : P, ∃ pq : (Fin n → ℝ) × (Fin n → ℝ),
      IsRegularLogitQRE (antiIdentity n (antiIdentityM n)) (antiIdentity n (antiIdentityM n))
        1 pq.1 pq.2 ∧
      (∀ i : Fin n, f.1 i = 0 → 1 / (2 * (n : ℝ)) ≤ pq.1 i ∧ pq.2 i < 1 / (2 * (n : ℝ))) ∧
      (∀ i : Fin n, f.1 i = 1 → pq.1 i < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ pq.2 i) ∧
      (∀ i : Fin n, f.1 i = 2 → pq.1 i < 1 / (2 * (n : ℝ)) ∧ pq.2 i < 1 / (2 * (n : ℝ))) :=
    fun f => exists_regular_qre_of_partition hn f.1 f.2
  choose eqOf hreg hS_prop hT_prop hU_prop using hex
  -- Distinct partitions give distinct equilibria
  have hinj : Function.Injective eqOf := by
    intro f₁ f₂ heq
    apply Subtype.ext
    funext i
    have h1 := congrArg (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => pq.1 i) heq
    have h2 := congrArg (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => pq.2 i) heq
    rcases fin3_cases (f₁.1 i) with hf1 | hf1 | hf1 <;>
      rcases fin3_cases (f₂.1 i) with hf2 | hf2 | hf2
    · rw [hf1, hf2]
    · linarith [(hS_prop f₁ i hf1).1, (hT_prop f₂ i hf2).1]
    · linarith [(hS_prop f₁ i hf1).1, (hU_prop f₂ i hf2).1]
    · linarith [(hT_prop f₁ i hf1).1, (hS_prop f₂ i hf2).1]
    · rw [hf1, hf2]
    · linarith [(hT_prop f₁ i hf1).2, (hU_prop f₂ i hf2).2]
    · linarith [(hU_prop f₁ i hf1).1, (hS_prop f₂ i hf2).1]
    · linarith [(hU_prop f₁ i hf1).2, (hT_prop f₂ i hf2).2]
    · rw [hf1, hf2]
  -- Symmetric interior equilibrium is disjoint from all partition equilibria
  let symEq : (Fin n → ℝ) × (Fin n → ℝ) := (unifVec n, unifVec n)
  let partSet : Finset ((Fin n → ℝ) × (Fin n → ℝ)) := Finset.univ.image eqOf
  have hsym_not_mem : symEq ∉ partSet := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨f, _, hfeq⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1n_ge : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    rcases (Finset.mem_filter.mp f.2).2.1 with ⟨i0, hi0⟩
    have hq_eq : (eqOf f).2 i0 = 1 / (n : ℝ) := by
      have := congrArg (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => pq.2 i0) hfeq
      simpa [symEq, unifVec] using this
    linarith [(hS_prop f i0 hi0).2]
  refine ⟨insert symEq partSet, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hsym_not_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
    have hcardP : P.card = 3 ^ n - 2 ^ (n + 1) + 1 := card_validPartitions hn
    dsimp only [P] at hcardP ⊢
    omega
  · intro pq hpq
    rcases Finset.mem_insert.mp hpq with rfl | hmem
    · exact antiIdentity_unif_isRegularLogitQRE (by omega) hM_gt_n
    · rcases Finset.mem_image.mp hmem with ⟨f, _, rfl⟩
      exact hreg f

/-! ### Part 6: Asymptotic Dominance Over McMullen's Universal Nash Base `(3√3/2)^n` -/

/-- **Asymptotic Dominance Corollary (`anti_identity_beats_mcmullen_base`):**
For EVERY `n ≥ 4`, the explicit anti-identity Logit QRE lower bound `3^n - 2^(n+1) + 2`
strictly exceeds McMullen's universal asymptotic Nash upper-bound base `(3√3 / 2)^n`. -/
theorem anti_identity_beats_mcmullen_base (n : ℕ) (hn : 4 ≤ n) :
    (3 * Real.sqrt 3 / 2) ^ n < ((3 ^ n - 2 ^ (n + 1) + 2 : ℕ) : ℝ) := by
  -- Step 1: 3 * sqrt 3 / 2 < 13 / 5 (since 27/4 = 6.75 < 6.76 = 169/25)
  have hbase : 3 * Real.sqrt 3 / 2 < (13 : ℝ) / 5 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ 3 * Real.sqrt 3 / 2 := by positivity
    nlinarith [sq_nonneg (3 * Real.sqrt 3 / 2 - 13 / 5)]
  have hpow_lt : (3 * Real.sqrt 3 / 2) ^ n < ((13 : ℝ) / 5) ^ n :=
    pow_lt_pow_left₀ hbase (by positivity) (by omega)
  -- Step 2: By induction on n ≥ 4, (13/5)^n + 2^(n+1) < 3^n
  have hind : ∀ k : ℕ, 4 ≤ k → ((13 : ℝ) / 5) ^ k + (2 : ℝ) ^ (k + 1) < (3 : ℝ) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : ((13 : ℝ) / 5) ^ (m + 1) + (2 : ℝ) ^ (m + 1 + 1) =
          (13 / 5) * ((13 : ℝ) / 5) ^ m + 2 * (2 : ℝ) ^ (m + 1) := by ring
      have h2 : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
      have hpow2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      have hpow3_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      nlinarith
  have hcast : ((3 ^ n - 2 ^ (n + 1) + 2 : ℕ) : ℝ) = (3 : ℝ) ^ n - (2 : ℝ) ^ (n + 1) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub (two_pow_succ_le_three_pow n (by omega))]
    norm_cast
  rw [hcast]
  linarith [hind n hn]

end LogitQRE
