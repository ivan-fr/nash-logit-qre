import LogitQRE.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Theorem 2: Dominance-Solvable `2 × m` Staircase (`#Nash = 1`, `#LogitQRE ≥ 2m - 1`)

For every integer `m ≥ 2`, we construct an explicit polynomial-size rational `2 × m`
bimatrix game `(staircaseA m, staircaseB m)` such that:
1. Row 0 strictly dominates Row 1 for Player 1, and against Row 0, column `m - 1` is
   Player 2's unique strict best response. Hence the game has a **unique Nash equilibrium**
   (`staircase_2xm_unique_nash`).
2. At rationality parameter `λ = 1`, the game has **at least `2 * m - 1` pairwise distinct
   Logit QREs** (`staircase_2xm_dominance_solvable_ge_2m_minus_1`).
3. We also prove the exact nondegenerate `2 × m` Nash upper bound `≤ 2 * (m / 2) + 1`
   (`nash_2xm_upper_bound`), establishing the strict separation `2 * m - 1 > 2 * (m / 2) + 1`
   for every `m ≥ 3` (`staircase_beats_nash_ceiling`).
-/

namespace LogitQRE

open Matrix Finset Set

/-! ### Explicit Polynomial-Size `2 × m` Staircase Game -/

/-- Center points `r_j = 1/2 + (4j + 2) / (64 m²)`. -/
noncomputable def staircaseR (m : ℕ) (j : Fin m) : ℝ :=
  (1 : ℝ) / 2 + (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2)

/-- Player 1 row-0 payoffs `a_j = (4j + 2) / (16 m²)`. -/
noncomputable def staircasePayoffA (m : ℕ) (j : Fin m) : ℝ :=
  (4 * (j.val : ℝ) + 2) / (16 * (m : ℝ) ^ 2)

/-- Scaling constant `K_m = 4096 m⁶`. -/
noncomputable def staircaseK (m : ℕ) : ℝ :=
  4096 * (m : ℝ) ^ 6

/-- Player 1 payoff matrix `A_m` of size `2 × m`. -/
noncomputable def staircaseA (m : ℕ) : Matrix (Fin 2) (Fin m) ℝ :=
  fun i j => if i = 0 then staircasePayoffA m j else 0

/-- Player 2 payoff matrix `B_m` of size `2 × m`. -/
noncomputable def staircaseB (m : ℕ) : Matrix (Fin 2) (Fin m) ℝ :=
  fun i j =>
    staircaseK m *
      (if i = 0 then 2 * staircaseR m j - (staircaseR m j) ^ 2
       else -((staircaseR m j) ^ 2))

/-! ### Part 1: Strict Dominance and Unique Nash Equilibrium -/

lemma staircasePayoffA_pos {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    0 < staircasePayoffA m j := by
  unfold staircasePayoffA
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  positivity

theorem staircase_row0_strictly_dominates {m : ℕ} (hm : 2 ≤ m) :
    StrictlyDominatesRow (staircaseA m) 0 1 := by
  intro j
  simp only [staircaseA, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
  exact staircasePayoffA_pos hm j

lemma staircaseR_bounds {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (1 : ℝ) / 2 < staircaseR m j ∧ staircaseR m j < 1 := by
  unfold staircaseR
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj_lt : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · have : 0 < (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2) := by positivity
    linarith
  · have hnum : 4 * (j.val : ℝ) + 2 < 32 * (m : ℝ) ^ 2 := by nlinarith
    have hden : 0 < 64 * (m : ℝ) ^ 2 := by positivity
    have hdiv : (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

lemma staircaseR_strictMono {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (staircaseR m) := by
  intro j₁ j₂ hlt
  unfold staircaseR
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj : (j₁.val : ℝ) < (j₂.val : ℝ) := by exact_mod_cast hlt
  have hden : 0 < 64 * (m : ℝ) ^ 2 := by positivity
  have hdiv : (4 * (j₁.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2) <
      (4 * (j₂.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2) :=
    div_lt_div_of_pos_right (by linarith) hden
  linarith

/-- Unique Nash equilibrium of `(staircaseA m, staircaseB m)`: pure profile `(e_0, e_{m-1})`. -/
theorem staircase_2xm_unique_nash (m : ℕ) (hm : 2 ≤ m)
    (p : Fin 2 → ℝ) (q : Fin m → ℝ) :
    IsNash (staircaseA m) (staircaseB m) p q ↔
      p = ![1, 0] ∧ q = fun j => if j.val = m - 1 then 1 else 0 := by
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let jLast : Fin m := ⟨m - 1, by omega⟩
  have hB0_lt : ∀ j : Fin m, j ≠ jLast →
      staircaseB m 0 j < staircaseB m 0 jLast := by
    intro j hj
    have hjlt : j < jLast := by
      rw [Fin.lt_def]
      change j.val < m - 1
      have hne : j.val ≠ m - 1 := fun h => hj (Fin.ext h)
      omega
    have hr_lt : staircaseR m j < staircaseR m jLast := staircaseR_strictMono hm hjlt
    have hr1 := (staircaseR_bounds hm j).2
    have hr2 := (staircaseR_bounds hm jLast).2
    have hK : 0 < staircaseK m := by
      unfold staircaseK
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      positivity
    simp only [staircaseB, ↓reduceIte]
    apply mul_lt_mul_of_pos_left _ hK
    nlinarith
  constructor
  · intro hN
    have hp1 : p 1 = 0 :=
      nash_strictlyDominatedRow_eq_zero hN (staircase_row0_strictly_dominates hm)
    rcases hN with ⟨⟨hp_nn, hp_sum⟩, ⟨hq_nn, hq_sum⟩, _, hq_br⟩
    have hp0 : p 0 = 1 := by
      rw [Fin.sum_univ_two, hp1, add_zero] at hp_sum
      exact hp_sum
    have hp_eq : p = ![1, 0] := by
      funext i
      fin_cases i
      · exact hp0
      · exact hp1
    have hBvec : ∀ j : Fin m, (staircaseB m)ᵀ.mulVec p j = staircaseB m 0 j := by
      intro j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0, hp1]
    have hq_zero : ∀ j : Fin m, j ≠ jLast → q j = 0 := by
      intro j hj
      by_contra hqj
      have hqj_pos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hqj)
      have hgap_nn : ∀ k : Fin m,
          0 ≤ q k * (q ⬝ᵥ (staircaseB m)ᵀ.mulVec p - (staircaseB m)ᵀ.mulVec p k) :=
        fun k => mul_nonneg (hq_nn k) (sub_nonneg.mpr (hq_br k))
      have hgap_pos :
          0 < q j * (q ⬝ᵥ (staircaseB m)ᵀ.mulVec p - (staircaseB m)ᵀ.mulVec p j) := by
        apply mul_pos hqj_pos
        have hlt : (staircaseB m)ᵀ.mulVec p j < (staircaseB m)ᵀ.mulVec p jLast := by
          rw [hBvec j, hBvec jLast]
          exact hB0_lt j hj
        linarith [hq_br jLast]
      have hsum_pos :
          0 < ∑ k : Fin m, q k * (q ⬝ᵥ (staircaseB m)ᵀ.mulVec p - (staircaseB m)ᵀ.mulVec p k) :=
        Finset.sum_pos' (fun k _ => hgap_nn k) ⟨j, Finset.mem_univ j, hgap_pos⟩
      have hsum_zero :
          ∑ k : Fin m, q k * (q ⬝ᵥ (staircaseB m)ᵀ.mulVec p - (staircaseB m)ᵀ.mulVec p k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
        change q ⬝ᵥ (staircaseB m)ᵀ.mulVec p - q ⬝ᵥ (staircaseB m)ᵀ.mulVec p = 0
        ring
      linarith
    have hqLast : q jLast = 1 := by
      have hsingle : ∑ k : Fin m, q k = q jLast := by
        rw [Finset.sum_eq_single jLast]
        · intro k _ hk; exact hq_zero k hk
        · intro h; exact absurd (Finset.mem_univ jLast) h
      linarith
    have hq_eq : q = fun j => if j.val = m - 1 then 1 else 0 := by
      funext j
      by_cases hj : j.val = m - 1
      · have hjeq : j = jLast := Fin.ext hj
        rw [if_pos hj, hjeq, hqLast]
      · have hne : j ≠ jLast := fun h => hj (congrArg Fin.val h)
        rw [if_neg hj, hq_zero j hne]
    exact ⟨hp_eq, hq_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hq_eq_ite : (fun j : Fin m => if j.val = m - 1 then (1 : ℝ) else 0) =
        fun j : Fin m => if j = jLast then 1 else 0 := by
      funext j
      by_cases h : j.val = m - 1
      · have hjeq : j = jLast := Fin.ext h
        rw [if_pos h, if_pos hjeq]
      · have hne : j ≠ jLast := fun he => h (congrArg Fin.val he)
        rw [if_neg h, if_neg hne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
    · refine ⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [hq_eq_ite]
      simp
    · intro i
      have hmul : ∀ i' : Fin 2, (staircaseA m).mulVec
          (fun j : Fin m => if j.val = m - 1 then 1 else 0) i' = staircaseA m i' jLast := by
        intro i'
        rw [hq_eq_ite]
        simp [Matrix.mulVec, dotProduct]
      have hdot : (![(1 : ℝ), 0] : Fin 2 → ℝ) ⬝ᵥ (staircaseA m).mulVec
          (fun j : Fin m => if j.val = m - 1 then 1 else 0) = staircaseA m 0 jLast := by
        simp [dotProduct, Fin.sum_univ_two, hmul]
      rw [hmul i, hdot]
      fin_cases i
      · exact le_rfl
      · exact (staircase_row0_strictly_dominates hm jLast).le
    · intro j
      have hBvec : ∀ k : Fin m, (staircaseB m)ᵀ.mulVec ![1, 0] k = staircaseB m 0 k := by
        intro k
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hdot : (fun k : Fin m => if k.val = m - 1 then (1 : ℝ) else 0) ⬝ᵥ
          (staircaseB m)ᵀ.mulVec ![1, 0] = staircaseB m 0 jLast := by
        rw [hq_eq_ite]
        simp [dotProduct, hBvec]
      rw [hBvec j, hdot]
      by_cases hj : j = jLast
      · subst hj; exact le_rfl
      · exact (hB0_lt j hj).le

/-! ### Part 2: Elementary Logit Estimate and Softmax Dominance -/

/-- Mean-value linear estimate for `log((1/2 + t) / (1/2 - t))` on `[0, 1/(16 m)]`. -/
lemma logit_linear_bounds {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (16 * (m : ℝ))) :
    4 * t ≤ Real.log ((1 / 2 + t) / (1 / 2 - t)) ∧
      Real.log ((1 / 2 + t) / (1 / 2 - t)) ≤ 4 * t + 1 / (128 * (m : ℝ) ^ 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_lt : t < 1 / 2 := by
    have : 1 / (16 * (m : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let f : ℝ → ℝ := fun s => Real.log (1 + 2 * s) - Real.log (1 - 2 * s)
  have hf_eq : f t = Real.log ((1 / 2 + t) / (1 / 2 - t)) := by
    dsimp only [f]
    have h1 : 0 < 1 + 2 * t := by linarith
    have h2 : 0 < 1 - 2 * t := by linarith
    rw [← Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
    congr 1
    field_simp
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (4 / (1 - 4 * s ^ 2)) s := by
    intro s hs
    have hs_lt : s < 1 / 2 := lt_of_le_of_lt hs.2 ht_lt
    have h1 : 0 < 1 + 2 * s := by linarith [hs.1]
    have h2 : 0 < 1 - 2 * s := by linarith
    have hd1 : HasDerivAt (fun u => 1 + 2 * u) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
    have hd2 : HasDerivAt (fun u => 1 - 2 * u) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1
    have hlog1 : HasDerivAt (fun u => Real.log (1 + 2 * u)) (2 / (1 + 2 * s)) s :=
      hd1.log (ne_of_gt h1)
    have hlog2 : HasDerivAt (fun u => Real.log (1 - 2 * u)) (-2 / (1 - 2 * s)) s :=
      hd2.log (ne_of_gt h2)
    convert hlog1.sub hlog2 using 1
    have h1ne : 1 + 2 * s ≠ 0 := ne_of_gt h1
    have h2ne : 1 - 2 * s ≠ 0 := ne_of_gt h2
    have hsq : 1 - 4 * s ^ 2 = (1 + 2 * s) * (1 - 2 * s) := by ring
    rw [hsq]
    field_simp [h1ne, h2ne]
    ring
  rw [← hf_eq]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [hf0]
    constructor
    · linarith
    · positivity
  · have hcont : ContinuousOn f (Icc 0 t) := fun s hs =>
      (hf_deriv s hs).continuousAt.continuousWithinAt
    have hderiv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt f (4 / (1 - 4 * s ^ 2)) s :=
      fun s hs => hf_deriv s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope f (fun s => 4 / (1 - 4 * s ^ 2))
      ht_pos hcont hderiv_Ioo
    rw [hf0, sub_zero, sub_zero] at hc
    have hft : f t = 4 / (1 - 4 * c ^ 2) * t := by
      have hne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [hne] at hc ⊢
      linarith
    have hc0 : 0 ≤ c := hcI.1.le
    have hc_le : c ≤ 1 / (16 * (m : ℝ)) := le_trans hcI.2.le ht1
    have hc2_le : 4 * c ^ 2 ≤ 1 / (64 * (m : ℝ) ^ 2) := by
      have hsq : c ^ 2 ≤ (1 / (16 * (m : ℝ))) ^ 2 := by nlinarith
      calc
        4 * c ^ 2 ≤ 4 * (1 / (16 * (m : ℝ))) ^ 2 := by linarith
        _ = 1 / (64 * (m : ℝ) ^ 2) := by field_simp; ring
    have hden_ge : (1 : ℝ) / 2 ≤ 1 - 4 * c ^ 2 := by
      have h64 : 1 / (64 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hden_pos : 0 < 1 - 4 * c ^ 2 := by linarith
    have hden_le1 : 1 - 4 * c ^ 2 ≤ 1 := by nlinarith
    have hslope_ge : 4 ≤ 4 / (1 - 4 * c ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hslope_le : 4 / (1 - 4 * c ^ 2) ≤ 4 + 1 / (8 * (m : ℝ) ^ 2) := by
      have hid : 4 / (1 - 4 * c ^ 2) = 4 + 16 * c ^ 2 / (1 - 4 * c ^ 2) := by
        field_simp [ne_of_gt hden_pos]
        ring
      rw [hid]
      have h16 : 16 * c ^ 2 / (1 - 4 * c ^ 2) ≤ 32 * c ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      have h32 : 32 * c ^ 2 ≤ 1 / (8 * (m : ℝ) ^ 2) := by
        calc
          32 * c ^ 2 = 8 * (4 * c ^ 2) := by ring
          _ ≤ 8 * (1 / (64 * (m : ℝ) ^ 2)) := by linarith
          _ = 1 / (8 * (m : ℝ) ^ 2) := by field_simp; ring
      linarith
    rw [hft]
    constructor
    · nlinarith
    · have hprod : (1 / (8 * (m : ℝ) ^ 2)) * t ≤ 1 / (128 * (m : ℝ) ^ 3) := by
        calc
          (1 / (8 * (m : ℝ) ^ 2)) * t
              ≤ (1 / (8 * (m : ℝ) ^ 2)) * (1 / (16 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left ht1 (by positivity)
          _ = 1 / (128 * (m : ℝ) ^ 3) := by field_simp; ring
      nlinarith

/-- Player 2's expected payoff vector against `p = ![x, 1 - x]`. -/
noncomputable def staircasePayoff2 (m : ℕ) (x : ℝ) : Fin m → ℝ :=
  fun k => staircaseK m * (2 * staircaseR m k * x - (staircaseR m k) ^ 2)

lemma staircase_B_mulVec (m : ℕ) (x : ℝ) :
    (staircaseB m)ᵀ.mulVec ![x, 1 - x] = staircasePayoff2 m x := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, staircaseB, staircasePayoff2, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  ring

/-- Player 2's softmax response against `p = ![x, 1 - x]`. -/
noncomputable def staircaseY (m : ℕ) (x : ℝ) : Fin m → ℝ :=
  softmax (staircasePayoff2 m x)

/-- Player 1's expected row-0 minus row-1 payoff advantage `u(x) = ∑ a_k y_k(x)`. -/
noncomputable def staircaseU (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin m, staircasePayoffA m k * staircaseY m x k

/-- Sample grid `s_i = 1/2 + (2i + 1) / (64 m²)` for `i ∈ {0, ..., 2m - 1}`. -/
noncomputable def staircaseSample (m : ℕ) (i : ℕ) : ℝ :=
  (1 : ℝ) / 2 + (2 * (i : ℝ) + 1) / (64 * (m : ℝ) ^ 2)

lemma staircaseSample_strictMono {m : ℕ} (hm : 2 ≤ m) {i₁ i₂ : ℕ} (h : i₁ < i₂) :
    staircaseSample m i₁ < staircaseSample m i₂ := by
  unfold staircaseSample
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hi : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast h
  have hden : 0 < 64 * (m : ℝ) ^ 2 := by positivity
  have := div_lt_div_of_pos_right (show 2 * (i₁ : ℝ) + 1 < 2 * (i₂ : ℝ) + 1 by linarith) hden
  linarith

lemma staircaseSample_in_Ioo {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i < 2 * m) :
    staircaseSample m i ∈ Ioo ((1 : ℝ) / 2) ((1 : ℝ) / 2 + 1 / (16 * (m : ℝ))) := by
  unfold staircaseSample
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hi_le : (i : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have hden : 0 < 64 * (m : ℝ) ^ 2 := by positivity
  constructor
  · have : 0 < (2 * (i : ℝ) + 1) / (64 * (m : ℝ) ^ 2) := by positivity
    linarith
  · have hnum : 2 * (i : ℝ) + 1 < 4 * (m : ℝ) := by linarith
    have hdiv : (2 * (i : ℝ) + 1) / (64 * (m : ℝ) ^ 2) < 1 / (16 * (m : ℝ)) := by
      rw [div_lt_div_iff₀ hden (by positivity)]
      nlinarith
    linarith

/-- Softmax dominance at `x` with `|x - r_j| = 1 / (64 m²)`: `1 - y_j(x) < 1 / (8 m)`. -/
lemma staircase_softmax_dominance {m : ℕ} (hm : 2 ≤ m) (j : Fin m) {x : ℝ}
    (hdist : |x - staircaseR m j| = 1 / (64 * (m : ℝ) ^ 2)) :
    1 - staircaseY m x j < 1 / (8 * (m : ℝ)) := by
  have hm_pos_nat : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨j⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hden_pos : 0 < 64 * (m : ℝ) ^ 2 := by positivity
  have hgap : ∀ k : Fin m, k ≠ j →
      8 * (m : ℝ) ^ 2 ≤ staircasePayoff2 m x j - staircasePayoff2 m x k := by
    intro k hkj
    have hdiff_id : staircasePayoff2 m x j - staircasePayoff2 m x k =
        staircaseK m * ((x - staircaseR m k) ^ 2 - (x - staircaseR m j) ^ 2) := by
      unfold staircasePayoff2
      ring
    rw [hdiff_id]
    have hr_sep : 4 / (64 * (m : ℝ) ^ 2) ≤ |staircaseR m k - staircaseR m j| := by
      unfold staircaseR
      have hsub :
          (1 / 2 + (4 * (k.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2)) -
          (1 / 2 + (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2)) =
          4 * ((k.val : ℝ) - (j.val : ℝ)) / (64 * (m : ℝ) ^ 2) := by ring
      rw [hsub, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      apply div_le_div_of_nonneg_right _ hden_pos.le
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (j.val : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]
          linarith
      linarith
    have htri : 3 / (64 * (m : ℝ) ^ 2) ≤ |x - staircaseR m k| := by
      have h1 : |staircaseR m k - staircaseR m j| ≤
          |x - staircaseR m k| + |x - staircaseR m j| := by
        have : staircaseR m k - staircaseR m j = (x - staircaseR m j) - (x - staircaseR m k) := by
          ring
        rw [this]
        have := abs_sub (x - staircaseR m j) (x - staircaseR m k)
        linarith
      rw [hdist] at h1
      have h43 : 4 / (64 * (m : ℝ) ^ 2) - 1 / (64 * (m : ℝ) ^ 2) = 3 / (64 * (m : ℝ) ^ 2) := by ring
      linarith
    have hsq_k : (3 / (64 * (m : ℝ) ^ 2)) ^ 2 ≤ (x - staircaseR m k) ^ 2 := by
      rw [← sq_abs (x - staircaseR m k)]
      exact pow_le_pow_left₀ (by positivity) htri 2
    have hsq_j : (x - staircaseR m j) ^ 2 = (1 / (64 * (m : ℝ) ^ 2)) ^ 2 := by
      rw [← sq_abs (x - staircaseR m j), hdist]
    have hK_pos : 0 ≤ staircaseK m := by unfold staircaseK; positivity
    calc
      8 * (m : ℝ) ^ 2
          = staircaseK m * ((3 / (64 * (m : ℝ) ^ 2)) ^ 2 - (1 / (64 * (m : ℝ) ^ 2)) ^ 2) := by
              unfold staircaseK
              field_simp [ne_of_gt hm_pos]
              ring
      _ ≤ staircaseK m * ((x - staircaseR m k) ^ 2 - (x - staircaseR m j) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ hK_pos
              linarith
  -- Bound each ratio y_k / y_j < 1 / (8 m^2) via Real.add_one_le_exp
  have hratio_lt : ∀ k : Fin m, k ≠ j →
      staircaseY m x k / staircaseY m x j < 1 / (8 * (m : ℝ) ^ 2) := by
    intro k hkj
    unfold staircaseY
    rw [softmax_ratio]
    have hg := hgap k hkj
    have hexp_ge : 1 + 8 * (m : ℝ) ^ 2 ≤ Real.exp (staircasePayoff2 m x j - staircasePayoff2 m x k) := by
      have := Real.add_one_le_exp (staircasePayoff2 m x j - staircasePayoff2 m x k)
      linarith
    have hinv : Real.exp (staircasePayoff2 m x k - staircasePayoff2 m x j) =
        (Real.exp (staircasePayoff2 m x j - staircasePayoff2 m x k))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; ring
    rw [hinv, one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  -- Sum over k ≠ j
  have hyj_pos : 0 < staircaseY m x j := softmax_pos _ j
  have hyj_le1 : staircaseY m x j ≤ 1 := by
    have hsum : ∑ k : Fin m, staircaseY m x k = 1 := softmax_sum_one _
    have hle : staircaseY m x j ≤ ∑ k : Fin m, staircaseY m x k :=
      Finset.single_le_sum (fun k _ => softmax_nonneg _ k) (Finset.mem_univ j)
    linarith
  have h1sub : 1 - staircaseY m x j = ∑ k ∈ Finset.univ.erase j, staircaseY m x k := by
    have hsum : ∑ k : Fin m, staircaseY m x k = 1 := softmax_sum_one _
    have hadd := Finset.add_sum_erase Finset.univ (fun k => staircaseY m x k) (Finset.mem_univ j)
    linarith
  rw [h1sub]
  have hdiv_le : ∑ k ∈ Finset.univ.erase j, staircaseY m x k ≤
      ∑ k ∈ Finset.univ.erase j, staircaseY m x k / staircaseY m x j := by
    apply Finset.sum_le_sum
    intro k _
    rw [le_div_iff₀ hyj_pos]
    have hyk_nn : 0 ≤ staircaseY m x k := softmax_nonneg _ k
    nlinarith
  have hsum_lt : ∑ k ∈ Finset.univ.erase j, staircaseY m x k / staircaseY m x j <
      ∑ _k ∈ Finset.univ.erase j, (1 / (8 * (m : ℝ) ^ 2)) := by
    have hne_erase : (Finset.univ.erase j : Finset (Fin m)).Nonempty := by
      have hcard : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne_erase (fun k hk =>
      hratio_lt k (Finset.ne_of_mem_erase hk))
  have hcard_erase : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    have h1 : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by simp
    rw [h1, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hsum_lt
  have hfinal : ((m : ℝ) - 1) * (1 / (8 * (m : ℝ) ^ 2)) < 1 / (8 * (m : ℝ)) := by
    have : ((m : ℝ) - 1) * (1 / (8 * (m : ℝ) ^ 2)) =
        1 / (8 * (m : ℝ)) - 1 / (8 * (m : ℝ) ^ 2) := by
      field_simp [ne_of_gt hm_pos]
    rw [this]
    have : 0 < 1 / (8 * (m : ℝ) ^ 2) := by positivity
    linarith
  linarith

/-- Payoff approximation `|u(x) - a_j| < 1 / (32 m²)` whenever `|x - r_j| = 1 / (64 m²)`. -/
lemma staircase_u_approx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) {x : ℝ}
    (hdist : |x - staircaseR m j| = 1 / (64 * (m : ℝ) ^ 2)) :
    |staircaseU m x - staircasePayoffA m j| < 1 / (32 * (m : ℝ) ^ 2) := by
  have : Nonempty (Fin m) := ⟨j⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ha_bound : ∀ k : Fin m, |staircasePayoffA m k - staircasePayoffA m j| ≤ 1 / (4 * (m : ℝ)) := by
    intro k
    have hpos_k : 0 < staircasePayoffA m k := staircasePayoffA_pos hm k
    have hpos_j : 0 < staircasePayoffA m j := staircasePayoffA_pos hm j
    have hle_a : ∀ l : Fin m, staircasePayoffA m l ≤ 1 / (4 * (m : ℝ)) := by
      intro l
      unfold staircasePayoffA
      have hl : (l.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt l.isLt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor <;> linarith [hle_a k, hle_a j]
  have hsum_y : ∑ k : Fin m, staircaseY m x k = 1 := softmax_sum_one _
  have hrewrite : staircaseU m x - staircasePayoffA m j =
      ∑ k ∈ Finset.univ.erase j, (staircasePayoffA m k - staircasePayoffA m j) * staircaseY m x k := by
    unfold staircaseU
    have h1 : staircasePayoffA m j = ∑ k : Fin m, staircasePayoffA m j * staircaseY m x k := by
      rw [← Finset.mul_sum, hsum_y, mul_one]
    nth_rw 1 [h1]
    rw [← Finset.sum_sub_distrib]
    have h2 : ∑ k : Fin m, (staircasePayoffA m k * staircaseY m x k -
        staircasePayoffA m j * staircaseY m x k) =
      ∑ k : Fin m, (staircasePayoffA m k - staircasePayoffA m j) * staircaseY m x k := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp
  rw [hrewrite]
  have htri : |∑ k ∈ Finset.univ.erase j,
      (staircasePayoffA m k - staircasePayoffA m j) * staircaseY m x k| ≤
      ∑ k ∈ Finset.univ.erase j,
      |(staircasePayoffA m k - staircasePayoffA m j) * staircaseY m x k| :=
    Finset.abs_sum_le_sum_abs _ _
  have hbound_sum : ∑ k ∈ Finset.univ.erase j,
      |(staircasePayoffA m k - staircasePayoffA m j) * staircaseY m x k| ≤
      (1 / (4 * (m : ℝ))) * (1 - staircaseY m x j) := by
    have h1sub : 1 - staircaseY m x j = ∑ k ∈ Finset.univ.erase j, staircaseY m x k := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k => staircaseY m x k) (Finset.mem_univ j)
      linarith
    rw [h1sub, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hyk_nn : 0 ≤ staircaseY m x k := softmax_nonneg _ k
    rw [abs_mul, abs_of_nonneg hyk_nn]
    exact mul_le_mul_of_nonneg_right (ha_bound k) hyk_nn
  have hdom := staircase_softmax_dominance hm j hdist
  have hmul : (1 / (4 * (m : ℝ))) * (1 - staircaseY m x j) <
      (1 / (4 * (m : ℝ))) * (1 / (8 * (m : ℝ))) :=
    mul_lt_mul_of_pos_left hdom (by positivity)
  have heq : (1 / (4 * (m : ℝ))) * (1 / (8 * (m : ℝ))) = 1 / (32 * (m : ℝ) ^ 2) := by
    field_simp [ne_of_gt hm_pos]
    ring
  linarith

/-- The 1D Logit QRE residual `h(x) = u(x) - log(x / (1 - x))`. -/
noncomputable def staircaseResidual (m : ℕ) (x : ℝ) : ℝ :=
  staircaseU m x - Real.log (x / (1 - x))

lemma continuousOn_staircaseResidual {m : ℕ} (hm : 2 ≤ m) :
    ContinuousOn (staircaseResidual m) (Ioo 0 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  unfold staircaseResidual staircaseU staircaseY softmax staircasePayoff2
  have hcont_exp : ∀ k : Fin m,
      Continuous (fun x : ℝ => Real.exp (staircaseK m * (2 * staircaseR m k * x - (staircaseR m k) ^ 2))) :=
    fun k => Real.continuous_exp.comp (by fun_prop)
  have hcont_sum : Continuous (fun x : ℝ =>
      ∑ k : Fin m, Real.exp (staircaseK m * (2 * staircaseR m k * x - (staircaseR m k) ^ 2))) := by
    fun_prop
  have hcont_u : Continuous (fun x : ℝ =>
      ∑ k : Fin m, staircasePayoffA m k *
        (Real.exp (staircaseK m * (2 * staircaseR m k * x - (staircaseR m k) ^ 2)) /
         ∑ j : Fin m, Real.exp (staircaseK m * (2 * staircaseR m j * x - (staircaseR m j) ^ 2)))) := by
    have hterm : ∀ k : Fin m, Continuous (fun x : ℝ =>
        staircasePayoffA m k *
          (Real.exp (staircaseK m * (2 * staircaseR m k * x - (staircaseR m k) ^ 2)) /
           ∑ j : Fin m, Real.exp (staircaseK m * (2 * staircaseR m j * x - (staircaseR m j) ^ 2)))) :=
      fun k => continuous_const.mul ((hcont_exp k).div hcont_sum (fun x => ne_of_gt (sum_exp_pos _)))
    fun_prop
  have hcont_log : ContinuousOn (fun x : ℝ => Real.log (x / (1 - x))) (Ioo 0 1) := by
    intro x hx
    have hdiv : ContinuousAt (fun t : ℝ => t / (1 - t)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (ne_of_gt (sub_pos.mpr hx.2))
    have hpos : x / (1 - x) ≠ 0 := ne_of_gt (div_pos hx.1 (sub_pos.mpr hx.2))
    have hlog : ContinuousAt Real.log (x / (1 - x)) := Real.continuousAt_log hpos
    exact (ContinuousAt.comp (f := fun t : ℝ => t / (1 - t)) hlog hdiv).continuousWithinAt
  exact hcont_u.continuousOn.sub hcont_log

/-- Sign alternation at the `2m` sample points: positive at even indices, negative at odd indices. -/
lemma staircaseResidual_sign {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i < 2 * m) :
    (i % 2 = 0 → 0 < staircaseResidual m (staircaseSample m i)) ∧
    (i % 2 = 1 → staircaseResidual m (staircaseSample m i) < 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let j : Fin m := ⟨i / 2, by omega⟩
  have hmem := staircaseSample_in_Ioo hm hi
  set t : ℝ := (2 * (i : ℝ) + 1) / (64 * (m : ℝ) ^ 2)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / (16 * (m : ℝ)) := by
    have := hmem.2
    unfold staircaseSample at this
    linarith
  have hlog := logit_linear_bounds hm ht0 ht1
  have hsample_eq : staircaseSample m i = 1 / 2 + t := rfl
  have h1sub_eq : 1 - staircaseSample m i = 1 / 2 - t := by rw [hsample_eq]; ring
  have hlog_eq : Real.log (staircaseSample m i / (1 - staircaseSample m i)) =
      Real.log ((1 / 2 + t) / (1 / 2 - t)) := by
    congr 1
    rw [hsample_eq]
    ring
  constructor
  · intro heven
    have hi_eq : (i : ℝ) = 2 * (j.val : ℝ) := by exact_mod_cast (by omega : i = 2 * (i / 2))
    have hdist : |staircaseSample m i - staircaseR m j| = 1 / (64 * (m : ℝ) ^ 2) := by
      unfold staircaseSample staircaseR
      rw [hi_eq]
      have : (1 / 2 + (2 * (2 * (j.val : ℝ)) + 1) / (64 * (m : ℝ) ^ 2)) -
          (1 / 2 + (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2)) = -(1 / (64 * (m : ℝ) ^ 2)) := by
        ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    have hu := (abs_lt.mp (staircase_u_approx hm j hdist)).1
    have h4t : 4 * t = staircasePayoffA m j - 1 / (16 * (m : ℝ) ^ 2) := by
      dsimp only [t]; unfold staircasePayoffA; rw [hi_eq]
      field_simp [ne_of_gt hm_pos]; ring
    have hrem : 1 / (128 * (m : ℝ) ^ 3) < 1 / (32 * (m : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1632 : 1 / (16 * (m : ℝ) ^ 2) = 2 * (1 / (32 * (m : ℝ) ^ 2)) := by ring
    unfold staircaseResidual
    rw [hlog_eq]
    linarith [hlog.2]
  · intro hodd
    have hi_eq : (i : ℝ) = 2 * (j.val : ℝ) + 1 := by exact_mod_cast (by omega : i = 2 * (i / 2) + 1)
    have hdist : |staircaseSample m i - staircaseR m j| = 1 / (64 * (m : ℝ) ^ 2) := by
      unfold staircaseSample staircaseR
      rw [hi_eq]
      have : (1 / 2 + (2 * (2 * (j.val : ℝ) + 1) + 1) / (64 * (m : ℝ) ^ 2)) -
          (1 / 2 + (4 * (j.val : ℝ) + 2) / (64 * (m : ℝ) ^ 2)) = 1 / (64 * (m : ℝ) ^ 2) := by
        ring
      rw [this, abs_of_pos (by positivity)]
    have hu := (abs_lt.mp (staircase_u_approx hm j hdist)).2
    have h4t : 4 * t = staircasePayoffA m j + 1 / (16 * (m : ℝ) ^ 2) := by
      dsimp only [t]; unfold staircasePayoffA; rw [hi_eq]
      field_simp [ne_of_gt hm_pos]; ring
    have hgap : 1 / (32 * (m : ℝ) ^ 2) < 1 / (16 * (m : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    unfold staircaseResidual
    rw [hlog_eq]
    linarith [hlog.1]

/-- Every zero `x ∈ (0, 1)` of `staircaseResidual m` yields a Logit QRE at `λ = 1`. -/
lemma staircase_zero_gives_qre (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : staircaseResidual m x = 0) :
    IsLogitQRE (staircaseA m) (staircaseB m) 1 ![x, 1 - x] (staircaseY m x) := by
  have hlog : staircaseU m x = Real.log (x / (1 - x)) := sub_eq_zero.mp hz
  have hsig : x = sigma (staircaseU m x) := (sigma_eq_iff_log hx.1 hx.2).mpr hlog
  constructor
  · funext i
    have hv : (1 : ℝ) • (staircaseA m).mulVec (staircaseY m x) =
        ![staircaseU m x, 0] := by
      funext r
      fin_cases r
      · simp [Matrix.mulVec, dotProduct, staircaseA, staircaseU]
      · simp [Matrix.mulVec, dotProduct, staircaseA]
    rw [hv]
    fin_cases i
    · change x = softmax ![staircaseU m x, 0] 0
      rw [softmax_fin2_zero]
      simpa using hsig
    · change 1 - x = softmax ![staircaseU m x, 0] 1
      rw [softmax_fin2_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      rw [← hsig]
  · unfold staircaseY
    rw [one_smul, staircase_B_mulVec]

/-- **Theorem 2 (`staircase_2xm_dominance_solvable_ge_2m_minus_1`):**
For EVERY `m ≥ 2`, the explicit polynomial-size rational `2 × m` game
`(staircaseA m, staircaseB m)` has a unique Nash equilibrium (by 2-round strict dominance)
AND at least `2 * m - 1` pairwise distinct Logit QREs at `λ = 1`. -/
theorem staircase_2xm_dominance_solvable_ge_2m_minus_1 (m : ℕ) (hm : 2 ≤ m) :
    (∃! pq : (Fin 2 → ℝ) × (Fin m → ℝ), IsNash (staircaseA m) (staircaseB m) pq.1 pq.2) ∧
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin m → ℝ)),
      S.card = 2 * m - 1 ∧
      ∀ pq ∈ S, IsLogitQRE (staircaseA m) (staircaseB m) 1 pq.1 pq.2 := by
  constructor
  · refine ⟨(![1, 0], fun j => if j.val = m - 1 then 1 else 0), ?_, ?_⟩
    · exact (staircase_2xm_unique_nash m hm _ _).mpr ⟨rfl, rfl⟩
    · rintro ⟨p, q⟩ hN
      rcases (staircase_2xm_unique_nash m hm p q).mp hN with ⟨rfl, rfl⟩
      rfl
  · -- Construct one root x_i ∈ (s_i, s_{i+1}) for each i : Fin (2*m - 1) via IVT
    have hex : ∀ i : Fin (2 * m - 1),
        ∃ x ∈ Ioo (staircaseSample m i.val) (staircaseSample m (i.val + 1)),
          staircaseResidual m x = 0 := by
      intro i
      have hi1 : i.val < 2 * m := by omega
      have hi2 : i.val + 1 < 2 * m := by omega
      have hs_lt : staircaseSample m i.val < staircaseSample m (i.val + 1) :=
        staircaseSample_strictMono hm (Nat.lt_succ_self i.val)
      have hsub : Icc (staircaseSample m i.val) (staircaseSample m (i.val + 1)) ⊆ Ioo (0 : ℝ) 1 := by
        intro x hx
        have h1 := staircaseSample_in_Ioo hm hi1
        have h2 := staircaseSample_in_Ioo hm hi2
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hupper : (1 : ℝ) / 2 + 1 / (16 * (m : ℝ)) < 1 := by
          have : 1 / (16 * (m : ℝ)) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h2.2, hupper]⟩
      have hcont : ContinuousOn (staircaseResidual m)
          (Icc (staircaseSample m i.val) (staircaseSample m (i.val + 1))) :=
        (continuousOn_staircaseResidual hm).mono hsub
      rcases Nat.mod_two_eq_zero_or_one i.val with heven | hodd
      · have hpos : 0 < staircaseResidual m (staircaseSample m i.val) :=
          (staircaseResidual_sign hm hi1).1 heven
        have hneg : staircaseResidual m (staircaseSample m (i.val + 1)) < 0 :=
          (staircaseResidual_sign hm hi2).2 (by omega)
        have h0mem : (0 : ℝ) ∈ Icc (staircaseResidual m (staircaseSample m (i.val + 1)))
            (staircaseResidual m (staircaseSample m i.val)) := ⟨hneg.le, hpos.le⟩
        obtain ⟨x, hxIcc, hxz⟩ := intermediate_value_Icc' hs_lt.le hcont h0mem
        have hne1 : x ≠ staircaseSample m i.val := fun h => by rw [h] at hxz; linarith
        have hne2 : x ≠ staircaseSample m (i.val + 1) := fun h => by rw [h] at hxz; linarith
        exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 hne1.symm, lt_of_le_of_ne hxIcc.2 hne2⟩, hxz⟩
      · have hneg : staircaseResidual m (staircaseSample m i.val) < 0 :=
          (staircaseResidual_sign hm hi1).2 hodd
        have hpos : 0 < staircaseResidual m (staircaseSample m (i.val + 1)) :=
          (staircaseResidual_sign hm hi2).1 (by omega)
        have h0mem : (0 : ℝ) ∈ Icc (staircaseResidual m (staircaseSample m i.val))
            (staircaseResidual m (staircaseSample m (i.val + 1))) := ⟨hneg.le, hpos.le⟩
        obtain ⟨x, hxIcc, hxz⟩ := intermediate_value_Icc hs_lt.le hcont h0mem
        have hne1 : x ≠ staircaseSample m i.val := fun h => by rw [h] at hxz; linarith
        have hne2 : x ≠ staircaseSample m (i.val + 1) := fun h => by rw [h] at hxz; linarith
        exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 hne1.symm, lt_of_le_of_ne hxIcc.2 hne2⟩, hxz⟩
    choose roots hroots_mem hroots_zero using hex
    let eqMap : Fin (2 * m - 1) → (Fin 2 → ℝ) × (Fin m → ℝ) :=
      fun i => (![roots i, 1 - roots i], staircaseY m (roots i))
    have hroots_strictMono : StrictMono roots := by
      intro i₁ i₂ hlt
      have h1 := (hroots_mem i₁).2
      have h2 := (hroots_mem i₂).1
      have hle : staircaseSample m (i₁.val + 1) ≤ staircaseSample m i₂.val := by
        have hsucc : i₁.val + 1 ≤ i₂.val := Nat.succ_le_of_lt hlt
        rcases eq_or_lt_of_le hsucc with heq | hlt'
        · rw [heq]
        · exact (staircaseSample_strictMono hm hlt').le
      linarith
    have hinj : Function.Injective eqMap := by
      intro i₁ i₂ heq
      have hx : roots i₁ = roots i₂ := by
        have := congrArg (fun pq : (Fin 2 → ℝ) × (Fin m → ℝ) => pq.1 0) heq
        simpa [eqMap] using this
      exact hroots_strictMono.injective hx
    refine ⟨Finset.univ.image eqMap, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨i, _, rfl⟩
      have hx_in : roots i ∈ Ioo (0 : ℝ) 1 := by
        have h1 := staircaseSample_in_Ioo hm (by omega : i.val < 2 * m)
        have h2 := staircaseSample_in_Ioo hm (by omega : i.val + 1 < 2 * m)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hupper : (1 : ℝ) / 2 + 1 / (16 * (m : ℝ)) < 1 := by
          have : 1 / (16 * (m : ℝ)) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        exact ⟨by linarith [(hroots_mem i).1, h1.1], by linarith [(hroots_mem i).2, h2.2, hupper]⟩
      exact staircase_zero_gives_qre m hx_in (hroots_zero i)

/-! ### Part 3: Companion Exact `2 × m` Nash Ceiling & Sharp Separation -/

/-- Exact arithmetic gap: for every `m ≥ 3`, `2 * m - 1 > 2 * (m / 2) + 1`. -/
theorem staircase_beats_nash_ceiling (m : ℕ) (hm : 3 ≤ m) :
    2 * (m / 2) + 1 < 2 * m - 1 := by
  omega

section Nash2xmCeiling

/-- Nondegeneracy condition for a `2 × m` bimatrix game `(A, B)`:
1. Player 1 has no column payoff ties (`A 0 j ≠ A 1 j`),
2. Distinct columns have distinct Player 2 slopes (`B 0 j - B 1 j`),
3. At `x = 0` and `x = 1`, Player 2 has a unique best response, and at any interior
   `x ∈ (0, 1)`, at most two columns are simultaneous best responses. -/
def IsNondegenerate2xm {m : ℕ} (A B : Matrix (Fin 2) (Fin m) ℝ) : Prop :=
  (∀ j : Fin m, A 0 j ≠ A 1 j) ∧
  (∀ j k : Fin m, j ≠ k → B 0 j - B 1 j ≠ B 0 k - B 1 k) ∧
  (∀ x : ℝ, (x = 0 ∨ x = 1) →
    ∀ j k : Fin m,
      (∀ l, x * B 0 l + (1 - x) * B 1 l ≤ x * B 0 j + (1 - x) * B 1 j) →
      (∀ l, x * B 0 l + (1 - x) * B 1 l ≤ x * B 0 k + (1 - x) * B 1 k) →
      j = k) ∧
  (∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 →
    ∀ j₁ j₂ j₃ : Fin m,
      (∀ l, x * B 0 l + (1 - x) * B 1 l ≤ x * B 0 j₁ + (1 - x) * B 1 j₁) →
      (∀ l, x * B 0 l + (1 - x) * B 1 l ≤ x * B 0 j₂ + (1 - x) * B 1 j₂) →
      (∀ l, x * B 0 l + (1 - x) * B 1 l ≤ x * B 0 j₃ + (1 - x) * B 1 j₃) →
      j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃)

/-- Number of transitions of `b : Fin m → Bool` over adjacent indices `i, i + 1` for `i ∈ [a, c)`. -/
private def transSum {m : ℕ} (b : Fin m → Bool) (a c : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a c,
    if h : i + 1 < m then (if b ⟨i, by omega⟩ ≠ b ⟨i + 1, h⟩ then 1 else 0) else 0

private lemma transSum_add {m : ℕ} (b : Fin m → Bool) {a d c : ℕ} (had : a ≤ d) (hdc : d ≤ c) :
    transSum b a d + transSum b d c = transSum b a c :=
  Finset.sum_Ico_consecutive _ had hdc

private lemma transSum_le {m : ℕ} (b : Fin m → Bool) (a c : ℕ) :
    transSum b a c ≤ c - a := by
  unfold transSum
  calc
    ∑ i ∈ Finset.Ico a c,
        (if h : i + 1 < m then (if b ⟨i, by omega⟩ ≠ b ⟨i + 1, h⟩ then 1 else 0) else 0)
        ≤ ∑ _i ∈ Finset.Ico a c, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro i _
            split_ifs <;> omega
    _ = c - a := by simp

private lemma transSum_mod_two {m : ℕ} (b : Fin m → Bool) :
    ∀ (d a : ℕ) (h : a + d < m),
      transSum b a (a + d) % 2 = if b ⟨a, by omega⟩ = b ⟨a + d, h⟩ then 0 else 1
  | 0, a, h => by simp [transSum]
  | d + 1, a, h => by
      have ih := transSum_mod_two b d a (by omega)
      have hsplit : transSum b a (a + (d + 1)) =
          transSum b a (a + d) + transSum b (a + d) (a + d + 1) := by
        have := transSum_add b (a := a) (d := a + d) (c := a + d + 1) (by omega) (by omega)
        simpa [Nat.add_assoc] using this.symm
      have hlast : transSum b (a + d) (a + d + 1) =
          if b ⟨a + d, by omega⟩ ≠ b ⟨a + d + 1, h⟩ then 1 else 0 := by
        unfold transSum
        rw [Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add]
        rw [dif_pos (by omega : a + d + 1 < m)]
      rw [hsplit, hlast]
      cases h1 : b ⟨a, by omega⟩ <;> cases h2 : b ⟨a + d, by omega⟩ <;>
        cases h3 : b ⟨a + d + 1, h⟩ <;> simp_all <;> omega

private lemma transSum_ge_one_of_ne {m : ℕ} (b : Fin m → Bool) {a c : ℕ}
    (ha : a < m) (hc : c < m) (hac : a ≤ c) (hne : b ⟨a, ha⟩ ≠ b ⟨c, hc⟩) :
    1 ≤ transSum b a c := by
  have hmod := transSum_mod_two b (c - a) a (by omega)
  have heq : a + (c - a) = c := by omega
  simp only [heq] at hmod
  have : transSum b a c % 2 = 1 := by
    rw [hmod]
    split_ifs with h
    · exact absurd h hne
    · rfl
  omega

/-- Number of strictly increasing sign-alternating pairs `(u_r, v_r)` in `{0, ..., m-1}`
with `u_r < v_r ≤ u_{r+1}` and `b (u_r) ≠ b (v_r)` plus boundary pure-strategy indicators
is at most `2 * (m / 2) + 1`. -/
private lemma alternating_pairs_score_le {m : ℕ} (hm : 1 ≤ m) (b : Fin m → Bool)
    (k : ℕ) (u v : Fin k → Fin m)
    (huv : ∀ r : Fin k, u r < v r)
    (hchain : ∀ r₁ r₂ : Fin k, r₁ < r₂ → v r₁ ≤ u r₂)
    (hdiff : ∀ r : Fin k, b (u r) ≠ b (v r))
    (p0 p1 : Bool)
    (hp0 : p0 = true → ∃ i0 : Fin m, b i0 = false ∧ ∀ r : Fin k, i0 ≤ u r)
    (hp1 : p1 = true → ∃ i1 : Fin m, b i1 = true ∧ ∀ r : Fin k, v r ≤ i1) :
    (if p0 then 1 else 0) + k + (if p1 then 1 else 0) ≤ 2 * (m / 2) + 1 := by
  have hchain_trans : ∀ (a c : ℕ) (hac : a ≤ c) (hc : c < m),
      (∀ r : Fin k, a ≤ (u r).val) →
      (∀ r : Fin k, (v r).val ≤ c) →
      k ≤ transSum b a c := by
    intro a c hac hc hau hvc
    have hgen : ∀ (j : ℕ) (hj : j ≤ k) (d : ℕ) (had : a ≤ d) (hd : d < m),
        (∀ r : Fin k, r.val < j → (v r).val ≤ d) →
        j ≤ transSum b a d := by
      intro j
      induction j with
      | zero => intro _ _ _ _ _; omega
      | succ j ih =>
        intro hj d had hd hvd
        let rj : Fin k := ⟨j, by omega⟩
        have hvu : (u rj).val < (v rj).val := huv rj
        have hvd_rj : (v rj).val ≤ d := hvd rj (Nat.lt_succ_self j)
        have ha_u : a ≤ (u rj).val := hau rj
        have hih : j ≤ transSum b a (u rj).val :=
          ih (by omega) (u rj).val ha_u (u rj).isLt (fun r hr => hchain r rj hr)
        have hstep : 1 ≤ transSum b (u rj).val (v rj).val :=
          transSum_ge_one_of_ne b (u rj).isLt (v rj).isLt hvu.le (hdiff rj)
        have hadd1 := transSum_add b ha_u hvu.le
        have hadd2 := transSum_add b (le_trans ha_u hvu.le) hvd_rj
        omega
    exact hgen k le_rfl c hac hc (fun r _ => hvc r)
  have hle_all : transSum b 0 (m - 1) ≤ m - 1 := by
    have := transSum_le b 0 (m - 1); omega
  have hmod_all : transSum b 0 (m - 1) % 2 =
      if b ⟨0, hm⟩ = b ⟨m - 1, by omega⟩ then 0 else 1 := by
    have h := transSum_mod_two b (m - 1) 0 (by omega)
    simpa using h
  -- Note: (if b 0 = false then 1 else 0) + transSum b 0 (m-1) + (if b (m-1) = true then 1 else 0) ≤ 2*(m/2) + 1
  have hscore_all :
      (if b ⟨0, hm⟩ = false then 1 else 0) + transSum b 0 (m - 1) +
      (if b ⟨m - 1, by omega⟩ = true then 1 else 0) ≤ 2 * (m / 2) + 1 := by
    cases hb0 : b ⟨0, hm⟩ <;> cases hbm : b ⟨m - 1, by omega⟩ <;>
      simp only [hb0, hbm, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hmod_all ⊢ <;> omega
  by_cases hp0t : p0 = true <;> by_cases hp1t : p1 = true
  · obtain ⟨i0, hi0_b, hi0_le⟩ := hp0 hp0t
    obtain ⟨i1, hi1_b, hi1_ge⟩ := hp1 hp1t
    by_cases hk0 : k = 0
    · rw [hp0t, hp1t, hk0]
      simp only [↓reduceIte]
      by_cases hm1 : m = 1
      · exfalso
        have : i0 = i1 := Fin.ext (by omega)
        rw [this, hi1_b] at hi0_b
        cases hi0_b
      · omega
    · have hr0 : (0 : ℕ) < k := by omega
      have hi01 : i0.val ≤ i1.val :=
        le_trans (hi0_le ⟨0, hr0⟩) (le_trans (huv ⟨0, hr0⟩).le (hi1_ge ⟨0, hr0⟩))
      have hmid := hchain_trans i0.val i1.val hi01 i1.isLt hi0_le hi1_ge
      have hadd1 := transSum_add b (Nat.zero_le i0.val) hi01
      have hadd2 := transSum_add b (Nat.zero_le i1.val) (by omega : i1.val ≤ m - 1)
      have hleft : (if b ⟨0, hm⟩ = true then 1 else 0) ≤ transSum b 0 i0.val := by
        split_ifs with h0
        · exact transSum_ge_one_of_ne b hm i0.isLt (Nat.zero_le _) (by rw [h0, hi0_b]; decide)
        · omega
      have hright : (if b ⟨m - 1, by omega⟩ = false then 1 else 0) ≤ transSum b i1.val (m - 1) := by
        split_ifs with hm_b
        · exact transSum_ge_one_of_ne b i1.isLt (by omega) (by omega : i1.val ≤ m - 1)
            (by rw [hi1_b, hm_b]; decide)
        · omega
      rw [hp0t, hp1t]
      cases hb0 : b ⟨0, hm⟩ <;> cases hbm : b ⟨m - 1, by omega⟩ <;>
        simp only [hb0, hbm, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hscore_all hleft hright ⊢ <;>
        omega
  · obtain ⟨i0, hi0_b, hi0_le⟩ := hp0 hp0t
    have hp1f : p1 = false := by cases p1 <;> simp_all
    have hmid := hchain_trans i0.val (m - 1) (by omega : i0.val ≤ m - 1) (by omega)
      hi0_le (fun r => by omega)
    have hadd := transSum_add b (Nat.zero_le i0.val) (by omega : i0.val ≤ m - 1)
    have hleft : (if b ⟨0, hm⟩ = true then 1 else 0) ≤ transSum b 0 i0.val := by
      split_ifs with h0
      · exact transSum_ge_one_of_ne b hm i0.isLt (Nat.zero_le _) (by rw [h0, hi0_b]; decide)
      · omega
    rw [hp0t, hp1f]
    cases hb0 : b ⟨0, hm⟩ <;>
      simp only [hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hscore_all hleft ⊢ <;>
      omega
  · obtain ⟨i1, hi1_b, hi1_ge⟩ := hp1 hp1t
    have hp0f : p0 = false := by cases p0 <;> simp_all
    have hmid := hchain_trans 0 i1.val (Nat.zero_le _) i1.isLt
      (fun r => Nat.zero_le _) hi1_ge
    have hadd := transSum_add b (Nat.zero_le i1.val) (by omega : i1.val ≤ m - 1)
    have hright : (if b ⟨m - 1, by omega⟩ = false then 1 else 0) ≤ transSum b i1.val (m - 1) := by
      split_ifs with hm_b
      · exact transSum_ge_one_of_ne b i1.isLt (by omega) (by omega : i1.val ≤ m - 1)
          (by rw [hi1_b, hm_b]; decide)
      · omega
    rw [hp0f, hp1t]
    cases hbm : b ⟨m - 1, by omega⟩ <;>
      simp only [hbm, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hscore_all hright ⊢ <;>
      omega
  · have hp0f : p0 = false := by cases p0 <;> simp_all
    have hp1f : p1 = false := by cases p1 <;> simp_all
    have hk_le : k ≤ transSum b 0 (m - 1) :=
      hchain_trans 0 (m - 1) (Nat.zero_le _) (by omega)
        (fun _ => Nat.zero_le _) (fun r => Nat.le_pred_of_lt (v r).isLt)
    rw [hp0f, hp1f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- **Exact `2 × m` Nash Ceiling (`nash_2xm_upper_bound`):**
Every nondegenerate `2 × m` bimatrix game (`m ≥ 1`) has at most `2 * (m / 2) + 1`
Nash equilibria. -/
theorem nash_2xm_upper_bound {m : ℕ} (hm : 1 ≤ m) (A B : Matrix (Fin 2) (Fin m) ℝ)
    (hnd : IsNondegenerate2xm A B) (S : Finset ((Fin 2 → ℝ) × (Fin m → ℝ)))
    (hS : ∀ pq ∈ S, IsNash A B pq.1 pq.2) :
    S.card ≤ 2 * (m / 2) + 1 := by
  classical
  rcases hnd with ⟨hA_ne, hB_slope, hB_end, hB_int⟩
  -- Helper: Player 2 payoff at x for column j
  let f : Fin m → ℝ → ℝ := fun j x => x * B 0 j + (1 - x) * B 1 j
  let slope : Fin m → ℝ := fun j => B 0 j - B 1 j
  have hf_eq : ∀ j x, f j x = slope j * x + B 1 j := fun j x => by dsimp only [f, slope]; ring
  have hBvec_eq : ∀ (p : Fin 2 → ℝ), IsProbVec p → ∀ j, Bᵀ.mulVec p j = f j (p 0) := by
    intro p ⟨_, hp_sum⟩ j
    have hp1 : p 1 = 1 - p 0 := by rw [Fin.sum_univ_two] at hp_sum; linarith
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hp1, f]
    ring
  -- Support of q lies in Player 2's best responses at x = p 0
  have hq_br_of_pos : ∀ {p : Fin 2 → ℝ} {q : Fin m → ℝ}, IsNash A B p q →
      ∀ j, 0 < q j → ∀ l, f l (p 0) ≤ f j (p 0) := by
    intro p q ⟨hp, ⟨hq_nn, hq_sum⟩, _, hq_br⟩ j hqj l
    by_contra hlt
    push Not at hlt
    have hgap_nn : ∀ k : Fin m, 0 ≤ q k * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p k) :=
      fun k => mul_nonneg (hq_nn k) (sub_nonneg.mpr (hq_br k))
    have hgap_pos : 0 < q j * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p j) := by
      apply mul_pos hqj
      have : Bᵀ.mulVec p j < Bᵀ.mulVec p l := by rw [hBvec_eq p hp j, hBvec_eq p hp l]; exact hlt
      linarith [hq_br l]
    have hsum_pos : 0 < ∑ k : Fin m, q k * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p k) :=
      Finset.sum_pos' (fun k _ => hgap_nn k) ⟨j, Finset.mem_univ j, hgap_pos⟩
    have hsum_zero : ∑ k : Fin m, q k * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
      change q ⬝ᵥ Bᵀ.mulVec p - q ⬝ᵥ Bᵀ.mulVec p = 0
      ring
    linarith
  -- Projection pq ↦ pq.1 0 is injective on S!
  have hinj_x : Set.InjOn (fun pq : (Fin 2 → ℝ) × (Fin m → ℝ) => pq.1 0) (S : Set _) := by
    intro pq₁ h₁ pq₂ h₂ hx
    rcases pq₁ with ⟨p₁, q₁⟩
    rcases pq₂ with ⟨p₂, q₂⟩
    dsimp only at hx
    have hN₁ : IsNash A B p₁ q₁ := hS (p₁, q₁) h₁
    have hN₂ : IsNash A B p₂ q₂ := hS (p₂, q₂) h₂
    have hp_eq : p₁ = p₂ := by
      funext i
      fin_cases i
      · exact hx
      · have h1 := hN₁.1.2; have h2 := hN₂.1.2
        rw [Fin.sum_univ_two] at h1 h2
        change p₁ 1 = p₂ 1; linarith
    have hx01 : p₁ 0 ∈ Icc (0 : ℝ) 1 := by
      have hsum := hN₁.1.2
      rw [Fin.sum_univ_two] at hsum
      exact ⟨hN₁.1.1 0, by linarith [hN₁.1.1 1]⟩
    -- Now prove q₁ = q₂
    have hq_eq : q₁ = q₂ := by
      by_cases hend : p₁ 0 = 0 ∨ p₁ 0 = 1
      · -- At x ∈ {0, 1}, unique best response forces q₁ = q₂ = e_{j₀}
        obtain ⟨j₁, hj₁⟩ : ∃ j, 0 < q₁ j := by
          by_contra h; push Not at h
          have hq0 : ∀ j, q₁ j = 0 := fun j => le_antisymm (h j) (hN₁.2.1.1 j)
          have hsum := hN₁.2.1.2; simp [hq0] at hsum
        have hbr₁ := hq_br_of_pos hN₁ j₁ hj₁
        have hq₁_only : ∀ j, j ≠ j₁ → q₁ j = 0 := by
          intro j hj; by_contra hne
          exact hj (hB_end (p₁ 0) hend j j₁
            (hq_br_of_pos hN₁ j (lt_of_le_of_ne (hN₁.2.1.1 j) (Ne.symm hne))) hbr₁)
        have hq₂_only : ∀ j, j ≠ j₁ → q₂ j = 0 := by
          intro j hj; by_contra hne
          have hbr₂ := hq_br_of_pos hN₂ j (lt_of_le_of_ne (hN₂.2.1.1 j) (Ne.symm hne))
          rw [← hx] at hbr₂
          exact hj (hB_end (p₁ 0) hend j j₁ hbr₂ hbr₁)
        have hq₁_j1 : q₁ j₁ = 1 := by
          have := hN₁.2.1.2
          rw [Finset.sum_eq_single j₁ (fun j _ hj => hq₁_only j hj) (by simp)] at this
          exact this
        have hq₂_j1 : q₂ j₁ = 1 := by
          have := hN₂.2.1.2
          rw [Finset.sum_eq_single j₁ (fun j _ hj => hq₂_only j hj) (by simp)] at this
          exact this
        funext j
        by_cases hj : j = j₁
        · rw [hj, hq₁_j1, hq₂_j1]
        · rw [hq₁_only j hj, hq₂_only j hj]
      · -- Interior x ∈ (0, 1): Player 1 indifferent -> at least 2 active columns, and ≤ 2 BRs total!
        have hx_int : p₁ 0 ∈ Ioo (0 : ℝ) 1 := by
          push Not at hend
          exact ⟨lt_of_le_of_ne hx01.1 (Ne.symm hend.1), lt_of_le_of_ne hx01.2 hend.2⟩
        have h1_indiff : ∀ {p : Fin 2 → ℝ} {q : Fin m → ℝ}, IsNash A B p q →
            p 0 ∈ Ioo (0 : ℝ) 1 → ∑ j : Fin m, (A 0 j - A 1 j) * q j = 0 := by
          intro p q ⟨⟨hp_nn, hp_sum⟩, _, hp_br, _⟩ hpx
          rw [Fin.sum_univ_two] at hp_sum
          have hp0_pos : 0 < p 0 := hpx.1
          have hp1_pos : 0 < p 1 := by linarith [hpx.2]
          have h0 : A.mulVec q 0 ≤ p 0 * A.mulVec q 0 + p 1 * A.mulVec q 1 := by
            simpa [dotProduct, Fin.sum_univ_two] using hp_br 0
          have h1 : A.mulVec q 1 ≤ p 0 * A.mulVec q 0 + p 1 * A.mulVec q 1 := by
            simpa [dotProduct, Fin.sum_univ_two] using hp_br 1
          have h0' : p 1 * (A.mulVec q 0 - A.mulVec q 1) ≤ 0 := by
            have : A.mulVec q 0 = (p 0 + p 1) * A.mulVec q 0 := by rw [hp_sum, one_mul]
            linarith
          have h1' : p 0 * (A.mulVec q 1 - A.mulVec q 0) ≤ 0 := by
            have : A.mulVec q 1 = (p 0 + p 1) * A.mulVec q 1 := by rw [hp_sum, one_mul]
            linarith
          have hle1 : A.mulVec q 0 ≤ A.mulVec q 1 := by nlinarith
          have hle2 : A.mulVec q 1 ≤ A.mulVec q 0 := by nlinarith
          have heq : A.mulVec q 0 = A.mulVec q 1 := le_antisymm hle1 hle2
          have hdiff : A.mulVec q 0 - A.mulVec q 1 = 0 := sub_eq_zero.mpr heq
          simpa [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul] using hdiff
        have hind₁ := h1_indiff hN₁ hx_int
        have hind₂ := h1_indiff hN₂ (by rwa [← hx])
        -- Find two distinct active columns j₁, j₂ of q₁ (one with A 0 j > A 1 j, one with A 0 j < A 1 j)
        have hex_pos : ∃ j, 0 < q₁ j ∧ A 1 j < A 0 j := by
          by_contra h; push Not at h
          have hle : ∀ j, (A 0 j - A 1 j) * q₁ j ≤ 0 := by
            intro j
            by_cases hqj : 0 < q₁ j
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h j hqj)) hqj.le
            · have : q₁ j = 0 := le_antisymm (not_lt.mp hqj) (hN₁.2.1.1 j)
              simp [this]
          have hex_nz : ∃ j, 0 < q₁ j := by
            by_contra h0; push Not at h0
            have h0' : ∀ j, q₁ j = 0 := fun j => le_antisymm (h0 j) (hN₁.2.1.1 j)
            have := hN₁.2.1.2; simp [h0'] at this
          obtain ⟨j0, hj0⟩ := hex_nz
          have hlt : (A 0 j0 - A 1 j0) * q₁ j0 < 0 :=
            mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0))) hj0
          have hsum_neg : ∑ j : Fin m, (A 0 j - A 1 j) * q₁ j < 0 :=
            Finset.sum_lt_sum (fun j _ => hle j) ⟨j0, Finset.mem_univ j0, hlt⟩ |> fun h' => by
              simpa using h'
          linarith
        have hex_neg : ∃ j, 0 < q₁ j ∧ A 0 j < A 1 j := by
          by_contra h; push Not at h
          have hge : ∀ j, 0 ≤ (A 0 j - A 1 j) * q₁ j := by
            intro j
            by_cases hqj : 0 < q₁ j
            · exact mul_nonneg (sub_nonneg.mpr (h j hqj)) hqj.le
            · have : q₁ j = 0 := le_antisymm (not_lt.mp hqj) (hN₁.2.1.1 j)
              simp [this]
          have hex_nz : ∃ j, 0 < q₁ j := by
            by_contra h0; push Not at h0
            have h0' : ∀ j, q₁ j = 0 := fun j => le_antisymm (h0 j) (hN₁.2.1.1 j)
            have := hN₁.2.1.2; simp [h0'] at this
          obtain ⟨j0, hj0⟩ := hex_nz
          have hgt : 0 < (A 0 j0 - A 1 j0) * q₁ j0 :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0).symm)) hj0
          have hsum_pos : 0 < ∑ j : Fin m, (A 0 j - A 1 j) * q₁ j :=
            Finset.sum_pos' (fun j _ => hge j) ⟨j0, Finset.mem_univ j0, hgt⟩
          linarith
        obtain ⟨j₁, hj₁_pos, hj₁_A⟩ := hex_pos
        obtain ⟨j₂, hj₂_pos, hj₂_A⟩ := hex_neg
        have hj12 : j₁ ≠ j₂ := fun h => by subst h; linarith
        have hbr₁ := hq_br_of_pos hN₁ j₁ hj₁_pos
        have hbr₂ := hq_br_of_pos hN₁ j₂ hj₂_pos
        have hsupp1 : ∀ j, j ≠ j₁ → j ≠ j₂ → q₁ j = 0 := by
          intro j h1 h2; by_contra hne
          have hbr := hq_br_of_pos hN₁ j (lt_of_le_of_ne (hN₁.2.1.1 j) (Ne.symm hne))
          rcases hB_int (p₁ 0) hx_int j₁ j₂ j hbr₁ hbr₂ hbr with h | h | h
          · exact hj12 h
          · exact h1 h.symm
          · exact h2 h.symm
        have hsupp2 : ∀ j, j ≠ j₁ → j ≠ j₂ → q₂ j = 0 := by
          intro j h1 h2; by_contra hne
          have hbr := hq_br_of_pos hN₂ j (lt_of_le_of_ne (hN₂.2.1.1 j) (Ne.symm hne))
          rw [← hx] at hbr
          rcases hB_int (p₁ 0) hx_int j₁ j₂ j hbr₁ hbr₂ hbr with h | h | h
          · exact hj12 h
          · exact h1 h.symm
          · exact h2 h.symm
        have hsum1 : q₁ j₁ + q₁ j₂ = 1 := by
          have h := hN₁.2.1.2
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))
            (fun j _ hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              exact hsupp1 j hj.1 hj.2), Finset.sum_pair hj12] at h
          exact h
        have hsum2 : q₂ j₁ + q₂ j₂ = 1 := by
          have h := hN₂.2.1.2
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))
            (fun j _ hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              exact hsupp2 j hj.1 hj.2), Finset.sum_pair hj12] at h
          exact h
        have hind1' : (A 0 j₁ - A 1 j₁) * q₁ j₁ + (A 0 j₂ - A 1 j₂) * q₁ j₂ = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))
            (fun j _ hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              rw [hsupp1 j hj.1 hj.2, mul_zero]), Finset.sum_pair hj12] at hind₁
          exact hind₁
        have hind2' : (A 0 j₁ - A 1 j₁) * q₂ j₁ + (A 0 j₂ - A 1 j₂) * q₂ j₂ = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))
            (fun j _ hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              rw [hsupp2 j hj.1 hj.2, mul_zero]), Finset.sum_pair hj12] at hind₂
          exact hind₂
        have hq_j1 : q₁ j₁ = q₂ j₁ := by
          have hcoef_ne : (A 0 j₁ - A 1 j₁) - (A 0 j₂ - A 1 j₂) ≠ 0 := by linarith
          have hmul : ((A 0 j₁ - A 1 j₁) - (A 0 j₂ - A 1 j₂)) * (q₁ j₁ - q₂ j₁) = 0 := by
            have h1 : q₁ j₂ = 1 - q₁ j₁ := by linarith
            have h2 : q₂ j₂ = 1 - q₂ j₁ := by linarith
            rw [h1] at hind1'; rw [h2] at hind2'
            linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef_ne)
        have hq_j2 : q₁ j₂ = q₂ j₂ := by linarith
        funext j
        by_cases h1 : j = j₁
        · rw [h1, hq_j1]
        · by_cases h2 : j = j₂
          · rw [h2, hq_j2]
          · rw [hsupp1 j h1 h2, hsupp2 j h1 h2]
    exact Prod.ext hp_eq hq_eq
  -- Sort columns by strictly increasing slope!
  let slopeImg : Finset ℝ := Finset.univ.image slope
  have hslope_inj : Function.Injective slope := by
    intro j k hjk
    by_contra hne
    exact hB_slope j k hne hjk
  have hcard_slope : slopeImg.card = m := by
    rw [Finset.card_image_of_injective _ hslope_inj, Finset.card_univ, Fintype.card_fin]
  let ordSlope : Fin m ≃o slopeImg := slopeImg.orderIsoOfFin hcard_slope
  -- Equiv Fin m ≃ Fin m ordering columns by increasing slope
  have hex_col : ∀ r : Fin m, ∃ j : Fin m, slope j = (ordSlope r).1 := by
    intro r
    rcases Finset.mem_image.mp (ordSlope r).2 with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose col hcol using hex_col
  have hcol_strictMono : ∀ {r₁ r₂ : Fin m}, r₁ < r₂ → slope (col r₁) < slope (col r₂) := by
    intro r₁ r₂ hlt
    rw [hcol r₁, hcol r₂]
    exact ordSlope.strictMono hlt
  have hcol_inj : Function.Injective col := by
    intro r₁ r₂ heq
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd (congrArg slope heq) (ne_of_lt (hcol_strictMono hlt))
    · rfl
    · exact absurd (congrArg slope heq) (ne_of_gt (hcol_strictMono hgt))
  have hcol_surj : Function.Surjective col := Finite.injective_iff_surjective.mp hcol_inj
  -- Slope monotonicity across optimal x values
  have hslope_le_of_lt : ∀ {x₁ x₂ : ℝ} {r₁ r₂ : Fin m}, x₁ < x₂ →
      (∀ l, f l x₁ ≤ f (col r₁) x₁) →
      (∀ l, f l x₂ ≤ f (col r₂) x₂) →
      r₁ ≤ r₂ := by
    intro x₁ x₂ r₁ r₂ hx hopt₁ hopt₂
    by_contra hgt
    push Not at hgt
    have hs : slope (col r₂) < slope (col r₁) := hcol_strictMono hgt
    have h1 := hopt₁ (col r₂)
    have h2 := hopt₂ (col r₁)
    rw [hf_eq, hf_eq] at h1 h2
    nlinarith
  -- Project S onto its distinct x-values in [0, 1]
  let X : Finset ℝ := S.image (fun pq => pq.1 0)
  have hX_card : X.card = S.card := Finset.card_image_of_injOn hinj_x
  let Xint : Finset ℝ := X.filter (fun x => 0 < x ∧ x < 1)
  let p0 : Bool := decide ((0 : ℝ) ∈ X)
  let p1 : Bool := decide ((1 : ℝ) ∈ X)
  have hX_sub : X ⊆ insert (0 : ℝ) (insert (1 : ℝ) Xint) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨p, q⟩, hpq, rfl⟩
    have hN := hS (p, q) hpq
    have hsum := hN.1.2
    rw [Fin.sum_univ_two] at hsum
    have h0 : 0 ≤ p 0 := hN.1.1 0
    have h1 : p 0 ≤ 1 := by linarith [hN.1.1 1]
    by_cases hz : p 0 = 0
    · simp [hz]
    · by_cases ho : p 0 = 1
      · simp [ho]
      · simp [Xint, hx, lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho]
  have hcard_split : X.card ≤ (if p0 then 1 else 0) + Xint.card + (if p1 then 1 else 0) := by
    have hsub : X ⊆ (if (0 : ℝ) ∈ X then {(0 : ℝ)} else ∅) ∪
        ((if (1 : ℝ) ∈ X then {(1 : ℝ)} else ∅) ∪ Xint) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨p, q⟩, hpq, rfl⟩
      have hN : IsNash A B p q := hS (p, q) hpq
      have hsum := hN.1.2; rw [Fin.sum_univ_two] at hsum
      have hp0 : 0 ≤ p 0 := hN.1.1 0
      have hp1 : p 0 ≤ 1 := by linarith [hN.1.1 1]
      by_cases hz : p 0 = 0
      · have h0X : (0 : ℝ) ∈ X := hz ▸ hx
        simp [Finset.mem_union, h0X, hz]
      · by_cases ho : p 0 = 1
        · have h1X : (1 : ℝ) ∈ X := ho ▸ hx
          simp [Finset.mem_union, h1X, ho]
        · have hint : p 0 ∈ Xint :=
            Finset.mem_filter.mpr ⟨hx, lt_of_le_of_ne hp0 (Ne.symm hz), lt_of_le_of_ne hp1 ho⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hint)
    calc
      X.card ≤ ((if (0 : ℝ) ∈ X then ({(0 : ℝ)} : Finset ℝ) else ∅) ∪
          ((if (1 : ℝ) ∈ X then ({(1 : ℝ)} : Finset ℝ) else ∅) ∪ Xint)).card :=
            Finset.card_le_card hsub
      _ ≤ (if (0 : ℝ) ∈ X then ({(0 : ℝ)} : Finset ℝ) else ∅).card +
          ((if (1 : ℝ) ∈ X then ({(1 : ℝ)} : Finset ℝ) else ∅) ∪ Xint).card :=
            Finset.card_union_le _ _
      _ ≤ (if (0 : ℝ) ∈ X then ({(0 : ℝ)} : Finset ℝ) else ∅).card +
          ((if (1 : ℝ) ∈ X then ({(1 : ℝ)} : Finset ℝ) else ∅).card + Xint.card) := by
            gcongr; exact Finset.card_union_le _ _
      _ = (if p0 then 1 else 0) + Xint.card + (if p1 then 1 else 0) := by
            simp only [p0, p1, decide_eq_true_eq]
            split_ifs <;> simp <;> omega
  -- Order the interior Nash x-values x_0 < x_1 < ... < x_{k-1}
  let k := Xint.card
  let ordX : Fin k ≃o Xint := Xint.orderIsoOfFin rfl
  let b : Fin m → Bool := fun r => decide (A 1 (col r) < A 0 (col r))
  -- At each interior Nash x = (ordX t).1, extract active columns u t < v t with b (u t) ≠ b (v t)
  have hex_uv : ∀ t : Fin k, ∃ u v : Fin m,
      u < v ∧ b u ≠ b v ∧
      (∀ l, f l (ordX t).1 ≤ f (col u) (ordX t).1) ∧
      (∀ l, f l (ordX t).1 ≤ f (col v) (ordX t).1) := by
    intro t
    have hmem := Finset.mem_filter.mp (ordX t).2
    rcases Finset.mem_image.mp hmem.1 with ⟨⟨p, q⟩, hpq, hx_eq⟩
    dsimp only at hx_eq
    have hN : IsNash A B p q := hS (p, q) hpq
    have hx_int : p 0 ∈ Ioo (0 : ℝ) 1 := by rw [hx_eq]; exact hmem.2
    have hind : ∑ j : Fin m, (A 0 j - A 1 j) * q j = 0 := by
      rcases hN with ⟨⟨hp_nn, hp_sum⟩, _, hp_br, _⟩
      rw [Fin.sum_univ_two] at hp_sum
      have hp0_pos : 0 < p 0 := hx_int.1
      have hp1_pos : 0 < p 1 := by linarith [hx_int.2]
      have h0 : A.mulVec q 0 ≤ p 0 * A.mulVec q 0 + p 1 * A.mulVec q 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hp_br 0
      have h1 : A.mulVec q 1 ≤ p 0 * A.mulVec q 0 + p 1 * A.mulVec q 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hp_br 1
      have h0' : p 1 * (A.mulVec q 0 - A.mulVec q 1) ≤ 0 := by
        have : A.mulVec q 0 = (p 0 + p 1) * A.mulVec q 0 := by rw [hp_sum, one_mul]
        linarith
      have h1' : p 0 * (A.mulVec q 1 - A.mulVec q 0) ≤ 0 := by
        have : A.mulVec q 1 = (p 0 + p 1) * A.mulVec q 1 := by rw [hp_sum, one_mul]
        linarith
      have hle1 : A.mulVec q 0 ≤ A.mulVec q 1 := by nlinarith
      have hle2 : A.mulVec q 1 ≤ A.mulVec q 0 := by nlinarith
      have heq : A.mulVec q 0 = A.mulVec q 1 := le_antisymm hle1 hle2
      simpa [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul] using sub_eq_zero.mpr heq
    have hex_pos : ∃ j, 0 < q j ∧ A 1 j < A 0 j := by
      by_contra h; push Not at h
      have hle : ∀ j, (A 0 j - A 1 j) * q j ≤ 0 := fun j =>
        if hqj : 0 < q j then mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h j hqj)) hqj.le
        else by rw [le_antisymm (not_lt.mp hqj) (hN.2.1.1 j), mul_zero]
      obtain ⟨j0, hj0⟩ : ∃ j, 0 < q j := by
        by_contra h0; push Not at h0
        have h0' : ∀ j, q j = 0 := fun j => le_antisymm (h0 j) (hN.2.1.1 j)
        have := hN.2.1.2; simp [h0'] at this
      have hlt : (A 0 j0 - A 1 j0) * q j0 < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0))) hj0
      have hsum_neg : ∑ j : Fin m, (A 0 j - A 1 j) * q j < 0 :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨j0, Finset.mem_univ j0, hlt⟩ |> fun h' => by
          simpa using h'
      linarith
    have hex_neg : ∃ j, 0 < q j ∧ A 0 j < A 1 j := by
      by_contra h; push Not at h
      have hge : ∀ j, 0 ≤ (A 0 j - A 1 j) * q j := fun j =>
        if hqj : 0 < q j then mul_nonneg (sub_nonneg.mpr (h j hqj)) hqj.le
        else by rw [le_antisymm (not_lt.mp hqj) (hN.2.1.1 j), mul_zero]
      obtain ⟨j0, hj0⟩ : ∃ j, 0 < q j := by
        by_contra h0; push Not at h0
        have h0' : ∀ j, q j = 0 := fun j => le_antisymm (h0 j) (hN.2.1.1 j)
        have := hN.2.1.2; simp [h0'] at this
      have hgt : 0 < (A 0 j0 - A 1 j0) * q j0 :=
        mul_pos (sub_pos.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0).symm)) hj0
      have hsum_pos : 0 < ∑ j : Fin m, (A 0 j - A 1 j) * q j :=
        Finset.sum_pos' (fun j _ => hge j) ⟨j0, Finset.mem_univ j0, hgt⟩
      linarith
    obtain ⟨j₁, hj₁_pos, hj₁_A⟩ := hex_pos
    obtain ⟨j₂, hj₂_pos, hj₂_A⟩ := hex_neg
    obtain ⟨r₁, rfl⟩ := hcol_surj j₁
    obtain ⟨r₂, rfl⟩ := hcol_surj j₂
    have hr12 : r₁ ≠ r₂ := fun h => by subst h; linarith
    have hbr₁ : ∀ l, f l (ordX t).1 ≤ f (col r₁) (ordX t).1 := by
      rw [← hx_eq]; exact hq_br_of_pos hN (col r₁) hj₁_pos
    have hbr₂ : ∀ l, f l (ordX t).1 ≤ f (col r₂) (ordX t).1 := by
      rw [← hx_eq]; exact hq_br_of_pos hN (col r₂) hj₂_pos
    have hb₁ : b r₁ = true := by simp [b, hj₁_A]
    have hb₂ : b r₂ = false := by simp [b, not_lt.mpr hj₂_A.le]
    rcases lt_or_gt_of_ne hr12 with hlt | hgt
    · exact ⟨r₁, r₂, hlt, by rw [hb₁, hb₂]; decide, hbr₁, hbr₂⟩
    · exact ⟨r₂, r₁, hgt, by rw [hb₁, hb₂]; decide, hbr₂, hbr₁⟩
  choose u v huv hdiff hu_opt hv_opt using hex_uv
  have hchain : ∀ r₁ r₂ : Fin k, r₁ < r₂ → v r₁ ≤ u r₂ := fun r₁ r₂ hlt =>
    hslope_le_of_lt (ordX.strictMono hlt) (hv_opt r₁) (hu_opt r₂)
  have hp0_spec : p0 = true → ∃ i0 : Fin m, b i0 = false ∧ ∀ r : Fin k, i0 ≤ u r := by
    intro hp0t
    have hmem : (0 : ℝ) ∈ X := of_decide_eq_true hp0t
    rcases Finset.mem_image.mp hmem with ⟨⟨p, q⟩, hpq, hx0⟩
    dsimp only at hx0
    have hN : IsNash A B p q := hS (p, q) hpq
    have hp1 : p 1 = 1 := by have := hN.1.2; rw [Fin.sum_univ_two, hx0] at this; linarith
    -- Against q, row 1 is a best response -> ∑ (A 0 j - A 1 j) q j ≤ 0 -> ∃ active j with A 0 j < A 1 j
    have hle0 : ∑ j : Fin m, (A 0 j - A 1 j) * q j ≤ 0 := by
      have hbr0 := hN.2.2.1 0
      simp only [dotProduct, Fin.sum_univ_two, hx0, zero_mul, hp1, one_mul, zero_add] at hbr0
      simpa [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul] using sub_nonpos.mpr hbr0
    have hex_neg : ∃ j, 0 < q j ∧ A 0 j < A 1 j := by
      by_contra h; push Not at h
      have hge : ∀ j, 0 ≤ (A 0 j - A 1 j) * q j := fun j =>
        if hqj : 0 < q j then mul_nonneg (sub_nonneg.mpr (h j hqj)) hqj.le
        else by rw [le_antisymm (not_lt.mp hqj) (hN.2.1.1 j), mul_zero]
      obtain ⟨j0, hj0⟩ : ∃ j, 0 < q j := by
        by_contra h0; push Not at h0
        have h0' : ∀ j, q j = 0 := fun j => le_antisymm (h0 j) (hN.2.1.1 j)
        have := hN.2.1.2; simp [h0'] at this
      have hgt : 0 < (A 0 j0 - A 1 j0) * q j0 :=
        mul_pos (sub_pos.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0).symm)) hj0
      have hsum_pos : 0 < ∑ j : Fin m, (A 0 j - A 1 j) * q j :=
        Finset.sum_pos' (fun j _ => hge j) ⟨j0, Finset.mem_univ j0, hgt⟩
      linarith
    obtain ⟨j0, hj0_pos, hj0_A⟩ := hex_neg
    obtain ⟨r0, rfl⟩ := hcol_surj j0
    have hbr0 : ∀ l, f l 0 ≤ f (col r0) 0 := by rw [← hx0]; exact hq_br_of_pos hN (col r0) hj0_pos
    refine ⟨r0, by simp [b, not_lt.mpr hj0_A.le], fun r => ?_⟩
    have hx_pos : (0 : ℝ) < (ordX r).1 := (Finset.mem_filter.mp (ordX r).2).2.1
    exact hslope_le_of_lt hx_pos hbr0 (hu_opt r)
  have hp1_spec : p1 = true → ∃ i1 : Fin m, b i1 = true ∧ ∀ r : Fin k, v r ≤ i1 := by
    intro hp1t
    have hmem : (1 : ℝ) ∈ X := of_decide_eq_true hp1t
    rcases Finset.mem_image.mp hmem with ⟨⟨p, q⟩, hpq, hx1⟩
    dsimp only at hx1
    have hN : IsNash A B p q := hS (p, q) hpq
    have hp1 : p 1 = 0 := by have := hN.1.2; rw [Fin.sum_univ_two, hx1] at this; linarith
    have hge0 : 0 ≤ ∑ j : Fin m, (A 0 j - A 1 j) * q j := by
      have hbr1 := hN.2.2.1 1
      simp only [dotProduct, Fin.sum_univ_two, hx1, one_mul, hp1, zero_mul, add_zero] at hbr1
      simpa [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul] using sub_nonneg.mpr hbr1
    have hex_pos : ∃ j, 0 < q j ∧ A 1 j < A 0 j := by
      by_contra h; push Not at h
      have hle : ∀ j, (A 0 j - A 1 j) * q j ≤ 0 := fun j =>
        if hqj : 0 < q j then mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h j hqj)) hqj.le
        else by rw [le_antisymm (not_lt.mp hqj) (hN.2.1.1 j), mul_zero]
      obtain ⟨j0, hj0⟩ : ∃ j, 0 < q j := by
        by_contra h0; push Not at h0
        have h0' : ∀ j, q j = 0 := fun j => le_antisymm (h0 j) (hN.2.1.1 j)
        have := hN.2.1.2; simp [h0'] at this
      have hlt : (A 0 j0 - A 1 j0) * q j0 < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (h j0 hj0) (hA_ne j0))) hj0
      have hsum_neg : ∑ j : Fin m, (A 0 j - A 1 j) * q j < 0 :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨j0, Finset.mem_univ j0, hlt⟩ |> fun h' => by
          simpa using h'
      linarith
    obtain ⟨j1, hj1_pos, hj1_A⟩ := hex_pos
    obtain ⟨r1, rfl⟩ := hcol_surj j1
    have hbr1 : ∀ l, f l 1 ≤ f (col r1) 1 := by rw [← hx1]; exact hq_br_of_pos hN (col r1) hj1_pos
    refine ⟨r1, by simp [b, hj1_A], fun r => ?_⟩
    have hx_lt1 : (ordX r).1 < 1 := (Finset.mem_filter.mp (ordX r).2).2.2
    exact hslope_le_of_lt hx_lt1 (hv_opt r) hbr1
  have hbound := alternating_pairs_score_le hm b k u v huv hchain hdiff p0 p1 hp0_spec hp1_spec
  omega

end Nash2xmCeiling

end LogitQRE
