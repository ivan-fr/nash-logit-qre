import LogitQRE.KrawczykQRE
import LogitQRE.QRE2x2

/-!
# Certified Small-Integer Logit QRE Witnesses (`2×2`, `2×3`, `3×3`, and `2×2×2`)

Pure-kernel certification of five flagship small-integer witnesses:
1. `2 × 2` dominance-solvable game (`#Nash = 1`, `#QRE = 3`, all strictly regular; exact equality
   with `qre_2x2_encard_le_three`).
2. `2 × 3` dominance-solvable game (`#Nash = 1`, `≥ 5` strictly regular Logit QREs).
3. `3 × 3` unique-Nash game (`#Nash = 1` at uniform `(1/3, 1/3, 1/3)`, `≥ 13` strictly regular QREs).
4. `3 × 3` generic game (`≥ 13` strictly regular Logit QREs).
5. `2 × 2 × 2` symmetric three-player game (`≥ 13` strictly regular Logit QREs).
-/

namespace LogitQRE

open Matrix Finset

section BoxConstructors

private def mkBox1 (c0 r00 : ℤ) : CertBox 1 :=
  ⟨fun _ => c0, fun _ _ => r00⟩

private def mkBox2 (c0 c1 r00 r01 r10 r11 : ℤ) : CertBox 2 :=
  ⟨fun i => match i.val with | 0 => c0 | _ => c1,
   fun i j => match i.val, j.val with
     | 0, 0 => r00 | 0, _ => r01
     | _, 0 => r10 | _, _ => r11⟩

private def mkBox3 (c0 c1 c2 r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℤ) : CertBox 3 :=
  ⟨fun i => match i.val with | 0 => c0 | 1 => c1 | _ => c2,
   fun i j => match i.val, j.val with
     | 0, 0 => r00 | 0, 1 => r01 | 0, _ => r02
     | 1, 0 => r10 | 1, 1 => r11 | 1, _ => r12
     | _, 0 => r20 | _, 1 => r21 | _, _ => r22⟩

end BoxConstructors

/-! ### 1. `2 × 2` Dominance-Solvable Witness (`#Nash = 1`, `#QRE = 3`) -/

def A_2x2_int : Matrix (Fin 2) (Fin 2) ℤ := ![![5, 1], ![0, 0]]
def B_2x2_int : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-16, 0]]

def A_2x2 : Matrix (Fin 2) (Fin 2) ℝ := ![![5, 1], ![0, 0]]
def B_2x2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-16, 0]]

private lemma A_2x2_eq : A_2x2_int.map (Int.cast : ℤ → ℝ) = A_2x2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_2x2, A_2x2_int, Matrix.map]

private lemma B_2x2_eq : B_2x2_int.map (Int.cast : ℤ → ℝ) = B_2x2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_2x2, B_2x2_int, Matrix.map]

/-- The `2 × 2` witness has a unique Nash equilibrium at `(![1, 0], ![1, 0])`
    by iterated strict dominance. -/
theorem witness_2x2_dom_solvable_unique_nash (p q : Fin 2 → ℝ) :
    IsNash A_2x2 B_2x2 p q ↔ p = ![1, 0] ∧ q = ![1, 0] := by
  constructor
  · intro hN
    have hdom : StrictlyDominatesRow A_2x2 0 1 := by
      intro j; fin_cases j <;> simp [A_2x2]
    have hp1 : p 1 = 0 := nash_strictlyDominatedRow_eq_zero hN hdom
    have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hp0 : p 0 = 1 := by linarith
    have hp_eq : p = ![1, 0] := by ext i; fin_cases i <;> simp [hp0, hp1]
    have hq_nn := hN.2.1.1
    have hq_sum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hN.2.1.2
    have hq_br0 := hN.2.2.2 0
    simp only [hp_eq, B_2x2, Matrix.mulVec, dotProduct, Matrix.transpose, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hq_br0
    norm_num at hq_br0
    have hq0_ge : 1 ≤ q 0 := by linarith
    have hq1_le : q 1 ≤ 0 := by linarith
    have hq1 : q 1 = 0 := le_antisymm hq1_le (hq_nn 1)
    have hq0 : q 0 = 1 := by linarith
    have hq_eq : q = ![1, 0] := by ext j; fin_cases j <;> simp [hq0, hq1]
    exact ⟨hp_eq, hq_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
    · intro j; fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]
    · intro i; fin_cases i <;>
        simp [A_2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro j; fin_cases j <;>
        simp [B_2x2, Matrix.mulVec, dotProduct, Matrix.transpose, Fin.sum_univ_two]

private def boxes_2x2 : List (CertBox 1) :=
  [mkBox1 22214940154793033728 44436384217451986944
  , mkBox1 34123458896390520832 (-54894433002558849024)
  , mkBox1 64271666881968996352 34299419619661709312]

set_option maxRecDepth 4096 in
private lemma check_boxes_2x2 :
    checkBimatrixList A_2x2_int B_2x2_int 1 1 9 68719476736 boxes_2x2 = true := by
  rfl

private lemma disj_boxes_2x2 :
    boxesDisjoint 68719476736 boxes_2x2 = true := by
  rfl

/-- Pure-kernel certification of 3 pairwise distinct strictly regular Logit QREs
    for the dominance-solvable `2 × 2` witness at `λ = 1`. -/
theorem witness_2x2_dom_solvable_3qre :
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      S.card = 3 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_2x2 B_2x2 1 pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_2x2_int B_2x2_int 1 1 (by norm_num) 9 68719476736 (by norm_num)
    boxes_2x2 check_boxes_2x2 disj_boxes_2x2
  rw [A_2x2_eq, B_2x2_eq] at h
  simpa [boxes_2x2] using h

/-- Sharp equality: the dominance-solvable `2 × 2` witness at `λ = 1` has **exact**
    Logit QRE cardinality `= 3`, and every Logit QRE is strictly regular. -/
theorem witness_2x2_dom_solvable_exact_3qre :
    {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2}.encard = 3 ∧
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      S.card = 3 ∧
      (∀ pq, pq ∈ S ↔ IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2) ∧
      (∀ pq ∈ S, IsRegularLogitQRE A_2x2 B_2x2 1 pq.1 pq.2) := by
  obtain ⟨S, hScard, hSreg⟩ := witness_2x2_dom_solvable_3qre
  have hSsub : (S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) ⊆
      {pq | IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2} := fun pq hpq => (hSreg pq hpq).1
  have hle : {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2}.encard ≤ 3 :=
    qre_2x2_encard_le_three A_2x2 B_2x2 1 1
  have hge : (3 : ENat) ≤
      {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2}.encard := by
    calc (3 : ENat) = (S : Set _).encard := by rw [Set.encard_coe_eq_coe_finsetCard, hScard]; rfl
      _ ≤ _ := Set.encard_le_encard hSsub
  have henc : {pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) | IsLogitQRE A_2x2 B_2x2 1 pq.1 pq.2}.encard = 3 :=
    le_antisymm hle hge
  refine ⟨henc, S, hScard, ?_, hSreg⟩
  intro pq
  constructor
  · exact fun hpq => (hSreg pq hpq).1
  · intro hpq
    by_contra hnot
    have h4 := qre_2x2_at_most_three A_2x2 B_2x2 1 1 (insert pq S) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hpq
      · exact (hSreg x hxS).1)
    rw [Finset.card_insert_of_notMem hnot, hScard] at h4
    omega

/-! ### 2. `2 × 3` Dominance-Solvable Witness (`#Nash = 1`, `≥ 5` Regular QREs) -/

def A_2x3_int : Matrix (Fin 2) (Fin 3) ℤ := ![![3, 5, 1], ![0, 0, 0]]
def B_2x3_int : Matrix (Fin 2) (Fin 3) ℤ := ![![2, 4, 0], ![-15, -70, 0]]

def A_2x3 : Matrix (Fin 2) (Fin 3) ℝ := ![![3, 5, 1], ![0, 0, 0]]
def B_2x3 : Matrix (Fin 2) (Fin 3) ℝ := ![![2, 4, 0], ![-15, -70, 0]]

private lemma A_2x3_eq : A_2x3_int.map (Int.cast : ℤ → ℝ) = A_2x3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_2x3, A_2x3_int, Matrix.map]

private lemma B_2x3_eq : B_2x3_int.map (Int.cast : ℤ → ℝ) = B_2x3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_2x3, B_2x3_int, Matrix.map]

/-- The `2 × 3` witness has a unique Nash equilibrium at `(![1, 0], ![0, 1, 0])`
    by iterated strict dominance. -/
theorem witness_2x3_dom_solvable_unique_nash (p : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    IsNash A_2x3 B_2x3 p q ↔ p = ![1, 0] ∧ q = ![0, 1, 0] := by
  constructor
  · intro hN
    have hdom : StrictlyDominatesRow A_2x3 0 1 := by
      intro j; fin_cases j <;> simp [A_2x3]
    have hp1 : p 1 = 0 := nash_strictlyDominatedRow_eq_zero hN hdom
    have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hp0 : p 0 = 1 := by linarith
    have hp_eq : p = ![1, 0] := by ext i; fin_cases i <;> simp [hp0, hp1]
    have hq_nn := hN.2.1.1
    have hq_sum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hN.2.1.2
    have hq_br1 := hN.2.2.2 1
    simp only [hp_eq, B_2x3, Matrix.mulVec, dotProduct, Matrix.transpose, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hq_br1
    norm_num at hq_br1
    have hq0_nn := hq_nn 0
    have hq1_nn := hq_nn 1
    have hq2_nn := hq_nn 2
    have hq0 : q 0 = 0 := by linarith
    have hq2 : q 2 = 0 := by linarith
    have hq1 : q 1 = 1 := by linarith
    have hq_eq : q = ![0, 1, 0] := by ext j; fin_cases j <;> simp [hq0, hq1, hq2]
    exact ⟨hp_eq, hq_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
    · intro j; fin_cases j <;> norm_num
    · simp [Fin.sum_univ_three]
    · intro i; fin_cases i <;>
        simp [A_2x3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    · intro j; fin_cases j <;>
        simp [B_2x3, Matrix.mulVec, dotProduct, Matrix.transpose,
          Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

private def boxes_2x3 : List (CertBox 1) :=
  [mkBox1 27397379591434665984 318378830757349031936
  , mkBox1 33176464802344599552 (-1218361695137140047872)
  , mkBox1 36101295155431079936 1035909847109987205120
  , mkBox1 82534158812923822080 25563347378140872704
  , mkBox1 45539195086398554112 (-136134762652292349952)]

set_option maxRecDepth 4096 in
private lemma check_boxes_2x3 :
    checkBimatrixList A_2x3_int B_2x3_int 1 1 9 68719476736 boxes_2x3 = true := by
  rfl

private lemma disj_boxes_2x3 :
    boxesDisjoint 68719476736 boxes_2x3 = true := by
  rfl

/-- Pure-kernel certification of 5 pairwise distinct strictly regular Logit QREs
    for the dominance-solvable `2 × 3` witness at `λ = 1`. -/
theorem witness_2x3_dom_solvable_5qre :
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin 3 → ℝ)),
      S.card = 5 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_2x3 B_2x3 1 pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_2x3_int B_2x3_int 1 1 (by norm_num) 9 68719476736 (by norm_num)
    boxes_2x3 check_boxes_2x3 disj_boxes_2x3
  rw [A_2x3_eq, B_2x3_eq] at h
  simpa [boxes_2x3] using h

/-! ### 3. `3 × 3` Unique-Nash Witness (`#Nash = 1`, `≥ 13` Regular QREs) -/

def A_3x3_unash_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-56, 1, -1], ![-1, -56, 1], ![1, -1, -56]]
def B_3x3_unash_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-56, -1, 1], ![1, -56, -1], ![-1, 1, -56]]

def A_3x3_unash : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-56, 1, -1], ![-1, -56, 1], ![1, -1, -56]]
def B_3x3_unash : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-56, -1, 1], ![1, -56, -1], ![-1, 1, -56]]

private lemma A_3x3_unash_eq : A_3x3_unash_int.map (Int.cast : ℤ → ℝ) = A_3x3_unash := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_3x3_unash, A_3x3_unash_int, Matrix.map]

private lemma B_3x3_unash_eq : B_3x3_unash_int.map (Int.cast : ℤ → ℝ) = B_3x3_unash := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_3x3_unash, B_3x3_unash_int, Matrix.map]

/-- Helper: in any Nash equilibrium, an action with strictly suboptimal payoff receives weight `0`. -/
private lemma nash_subopt_row_zero {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hN : IsNash A B p q)
    {i₀ i₁ : Fin m} (hlt : A.mulVec q i₁ < A.mulVec q i₀) : p i₁ = 0 := by
  rcases hN with ⟨⟨hp_nn, hp_sum⟩, _, hp_br, _⟩
  by_contra hne
  have hpos : 0 < p i₁ := lt_of_le_of_ne (hp_nn i₁) (Ne.symm hne)
  have hgap_nn : ∀ i : Fin m, 0 ≤ p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
    fun i => mul_nonneg (hp_nn i) (sub_nonneg.mpr (hp_br i))
  have hgap_pos : 0 < p i₁ * (p ⬝ᵥ A.mulVec q - A.mulVec q i₁) :=
    mul_pos hpos (sub_pos.mpr (lt_of_lt_of_le hlt (hp_br i₀)))
  have hsum_pos : 0 < ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
    Finset.sum_pos' (fun i _ => hgap_nn i) ⟨i₁, Finset.mem_univ i₁, hgap_pos⟩
  have hsum_zero : ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    change p ⬝ᵥ A.mulVec q - p ⬝ᵥ A.mulVec q = 0; ring
  linarith

private lemma nash_subopt_col_zero {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hN : IsNash A B p q)
    {j₀ j₁ : Fin n} (hlt : Bᵀ.mulVec p j₁ < Bᵀ.mulVec p j₀) : q j₁ = 0 := by
  rcases hN with ⟨_, ⟨hq_nn, hq_sum⟩, _, hq_br⟩
  by_contra hne
  have hpos : 0 < q j₁ := lt_of_le_of_ne (hq_nn j₁) (Ne.symm hne)
  have hgap_nn : ∀ j : Fin n, 0 ≤ q j * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p j) :=
    fun j => mul_nonneg (hq_nn j) (sub_nonneg.mpr (hq_br j))
  have hgap_pos : 0 < q j₁ * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p j₁) :=
    mul_pos hpos (sub_pos.mpr (lt_of_lt_of_le hlt (hq_br j₀)))
  have hsum_pos : 0 < ∑ j : Fin n, q j * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p j) :=
    Finset.sum_pos' (fun j _ => hgap_nn j) ⟨j₁, Finset.mem_univ j₁, hgap_pos⟩
  have hsum_zero : ∑ j : Fin n, q j * (q ⬝ᵥ Bᵀ.mulVec p - Bᵀ.mulVec p j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    change q ⬝ᵥ Bᵀ.mulVec p - q ⬝ᵥ Bᵀ.mulVec p = 0; ring
  linarith

/-- The `3 × 3` witness `(-56 I + RPS, -56 I - RPS)` has a unique Nash equilibrium
    at the uniform profile `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))`. -/
theorem witness_3x3_unique_nash (p q : Fin 3 → ℝ) :
    IsNash A_3x3_unash B_3x3_unash p q ↔
      p = ![(1 : ℝ) / 3, 1 / 3, 1 / 3] ∧ q = ![(1 : ℝ) / 3, 1 / 3, 1 / 3] := by
  have hBtr : B_3x3_unashᵀ = A_3x3_unash := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_3x3_unash, B_3x3_unash, Matrix.transpose]
  have hAq : ∀ x : Fin 3 → ℝ,
      A_3x3_unash.mulVec x 0 = -56 * x 0 + x 1 - x 2 ∧
      A_3x3_unash.mulVec x 1 = -x 0 - 56 * x 1 + x 2 ∧
      A_3x3_unash.mulVec x 2 = x 0 - x 1 - 56 * x 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [A_3x3_unash, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
  constructor
  · intro hN
    have hp_nn := hN.1.1
    have hq_nn := hN.2.1.1
    have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hN.1.2
    have hq_sum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hN.2.1.2
    have hq0_p2 : q 0 = 0 → p 2 = 0 := fun h =>
      nash_subopt_row_zero hN (i₀ := 0) (i₁ := 2) (by
        have := hAq q; linarith [hq_nn 1, hq_nn 2])
    have hq1_p0 : q 1 = 0 → p 0 = 0 := fun h =>
      nash_subopt_row_zero hN (i₀ := 1) (i₁ := 0) (by
        have := hAq q; linarith [hq_nn 0, hq_nn 2])
    have hq2_p1 : q 2 = 0 → p 1 = 0 := fun h =>
      nash_subopt_row_zero hN (i₀ := 2) (i₁ := 1) (by
        have := hAq q; linarith [hq_nn 0, hq_nn 1])
    have hp0_q2 : p 0 = 0 → q 2 = 0 := fun h =>
      nash_subopt_col_zero hN (j₀ := 0) (j₁ := 2) (by
        rw [hBtr]; have := hAq p; linarith [hp_nn 1, hp_nn 2])
    have hp1_q0 : p 1 = 0 → q 0 = 0 := fun h =>
      nash_subopt_col_zero hN (j₀ := 1) (j₁ := 0) (by
        rw [hBtr]; have := hAq p; linarith [hp_nn 0, hp_nn 2])
    have hp2_q1 : p 2 = 0 → q 1 = 0 := fun h =>
      nash_subopt_col_zero hN (j₀ := 2) (j₁ := 1) (by
        rw [hBtr]; have := hAq p; linarith [hp_nn 0, hp_nn 1])
    have hq0_ne : q 0 ≠ 0 := fun h => by
      have h1 := hp2_q1 (hq0_p2 h); have h2 := hp0_q2 (hq1_p0 h1); linarith
    have hq1_ne : q 1 ≠ 0 := fun h => by
      have h2 := hp0_q2 (hq1_p0 h); have h0 := hp1_q0 (hq2_p1 h2); linarith
    have hq2_ne : q 2 ≠ 0 := fun h => by
      have h0 := hp1_q0 (hq2_p1 h); have h1 := hp2_q1 (hq0_p2 h0); linarith
    have hp0_ne : p 0 ≠ 0 := fun h => hq2_ne (hp0_q2 h)
    have hp1_ne : p 1 ≠ 0 := fun h => hq0_ne (hp1_q0 h)
    have hp2_ne : p 2 ≠ 0 := fun h => hq1_ne (hp2_q1 h)
    have hq_eq_pay : A_3x3_unash.mulVec q 0 = A_3x3_unash.mulVec q 1 ∧
        A_3x3_unash.mulVec q 1 = A_3x3_unash.mulVec q 2 := by
      have h01 : ¬ A_3x3_unash.mulVec q 0 < A_3x3_unash.mulVec q 1 := fun h => hp0_ne (nash_subopt_row_zero hN h)
      have h10 : ¬ A_3x3_unash.mulVec q 1 < A_3x3_unash.mulVec q 0 := fun h => hp1_ne (nash_subopt_row_zero hN h)
      have h12 : ¬ A_3x3_unash.mulVec q 1 < A_3x3_unash.mulVec q 2 := fun h => hp1_ne (nash_subopt_row_zero hN h)
      have h21 : ¬ A_3x3_unash.mulVec q 2 < A_3x3_unash.mulVec q 1 := fun h => hp2_ne (nash_subopt_row_zero hN h)
      exact ⟨by linarith, by linarith⟩
    have hp_eq_pay : A_3x3_unash.mulVec p 0 = A_3x3_unash.mulVec p 1 ∧
        A_3x3_unash.mulVec p 1 = A_3x3_unash.mulVec p 2 := by
      have h01 : ¬ A_3x3_unash.mulVec p 0 < A_3x3_unash.mulVec p 1 := fun h =>
        hq0_ne (nash_subopt_col_zero hN (by rwa [hBtr]))
      have h10 : ¬ A_3x3_unash.mulVec p 1 < A_3x3_unash.mulVec p 0 := fun h =>
        hq1_ne (nash_subopt_col_zero hN (by rwa [hBtr]))
      have h12 : ¬ A_3x3_unash.mulVec p 1 < A_3x3_unash.mulVec p 2 := fun h =>
        hq1_ne (nash_subopt_col_zero hN (by rwa [hBtr]))
      have h21 : ¬ A_3x3_unash.mulVec p 2 < A_3x3_unash.mulVec p 1 := fun h =>
        hq2_ne (nash_subopt_col_zero hN (by rwa [hBtr]))
      exact ⟨by linarith, by linarith⟩
    have hAqq := hAq q
    have hApp := hAq p
    have hq_unif : q 0 = 1 / 3 ∧ q 1 = 1 / 3 ∧ q 2 = 1 / 3 := by
      refine ⟨by linarith, by linarith, by linarith⟩
    have hp_unif : p 0 = 1 / 3 ∧ p 1 = 1 / 3 ∧ p 2 = 1 / 3 := by
      refine ⟨by linarith, by linarith, by linarith⟩
    constructor
    · ext i; fin_cases i <;> simp [hp_unif]
    · ext j; fin_cases j <;> simp [hq_unif]
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; ring
    · intro j; fin_cases j <;> norm_num
    · simp [Fin.sum_univ_three]; ring
    · intro i; fin_cases i <;>
        (simp [A_3x3_unash, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    · intro j; rw [hBtr]; fin_cases j <;>
        (simp [A_3x3_unash, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)

private def boxes_3x3_unash : List (CertBox 2) :=
  [mkBox2 0 0 (-851813987573039104) (-66321282962030592) 66321282962030592 (-918135270535069696)
  , mkBox2 (-260217291870411161600) (-11523781316394876928) 18446783840811745280 (-14644363840993624064) (-35291746271232) 32018987621246042112
  , mkBox2 11523781316394876928 (-248693510554016284672) 32018952329499770880 35291746271232 28216532325386682368 18446819132558016512
  , mkBox2 (-85657336269974274048) (-168410549905340235776) 31865144667252195328 (-171303104153649152) (-12053704855844290560) 18600626794805592064
  , mkBox2 (-52546414504900034560) (-198153790892290342912) (-23758596670048174080) 19461123883401216 37912294320341254144 18429263247577186304
  , mkBox2 22601082594392014848 (-225356107813327208448) (-23775436648405270528) (-303795921747968) (-89170995729689214976) 18446103225934282752
  , mkBox2 (-247957190407702446080) (-22601082594392014848) 18446407021856030720 46949152063722881024 303795921747968 (-23775740440032051200)
  , mkBox2 (-82753213635365961728) 85657336269974274048 18771929898959241216 25146919624137244672 171303104153649152 31693841563098546176
  , mkBox2 248693510554016284672 260217291870411161600 46663351457944698880 (-28216532325386682368) 14644363840993624064 3802420004113088512
  , mkBox2 225356107813327208448 247957190407702446080 (-70724892503754932224) 89170995729689214976 (-46949152063722881024) 65395559081283944448
  , mkBox2 198153790892290342912 145607376387390308352 56341557567918440448 (-37912294320341254144) 80080693114083213312 (-61670890986094460928)
  , mkBox2 168410549905340235776 82753213635365961728 6546921938961301504 12053704855844290560 (-25146919624137244672) 43918849523096485888
  , mkBox2 (-145607376387390308352) 52546414504900034560 18409802123693785088 (-80080693114083213312) (-19461123883401216) (-23739135546164772864)]

set_option maxRecDepth 4096 in
private lemma check_boxes_3x3_unash :
    checkBimatrixList A_3x3_unash_int B_3x3_unash_int 1 4 10 68719476736 boxes_3x3_unash = true := by
  rfl

private lemma disj_boxes_3x3_unash :
    boxesDisjoint 68719476736 boxes_3x3_unash = true := by
  rfl

/-- Pure-kernel certification of 13 pairwise distinct strictly regular Logit QREs
    for the unique-Nash `3 × 3` witness at `λ = 1/4`. -/
theorem witness_3x3_unique_nash_13qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 13 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x3_unash B_3x3_unash (1 / 4) pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_3x3_unash_int B_3x3_unash_int 1 4 (by norm_num)
    10 68719476736 (by norm_num) boxes_3x3_unash check_boxes_3x3_unash disj_boxes_3x3_unash
  rw [A_3x3_unash_eq, B_3x3_unash_eq] at h
  simpa [boxes_3x3_unash] using h

/-! ### 4. `3 × 3` Generic Witness (`≥ 13` Regular QREs) -/

def A_3x3_gen_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-32, -1, 1], ![1, -32, 0], ![0, 0, -33]]
def B_3x3_gen_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-31, 0, -1], ![0, -33, 1], ![0, 1, -33]]

def A_3x3_gen : Matrix (Fin 3) (Fin 3) ℝ := A_3x3_gen_int.map Int.cast
def B_3x3_gen : Matrix (Fin 3) (Fin 3) ℝ := B_3x3_gen_int.map Int.cast

private def boxes_3x3_gen : List (CertBox 2) :=
  [mkBox2 1115745761284325376 380361585132044288 (-694252330635231232) 46105103827992576 (-38300650034954240) (-609965298258280448)
  , mkBox2 312718553505545060352 302797710285720256512 14546685405530423296 3900059312424222720 (-7458895731017908224) 25905640968663597056
  , mkBox2 (-9900712936463138816) (-294409709994014408704) 21209658907017871360 (-1292785156096) (-2865230716759703552) 18446745478163857408
  , mkBox2 109418330523474853888 (-74813212558429782016) 22359803964375957504 73623942840975360 7267104241292935168 18583474348987777024
  , mkBox2 51177808466018304000 (-182973980189323689984) (-12916294735974367232) (-1836102814007296) (-58245430709544026112) 18443334226158813184
  , mkBox2 291316258890013736960 263000233051355611136 54706944408639504384 (-36260232048968466432) 67345252076484558848 (-48898566921136373760)
  , mkBox2 (-293130287173236424704) 10186597619782909952 18446746474596270080 9932035765179514880 1151051235328 23337390593129054208
  , mkBox2 90358045528637308928 196135335839360090112 26531609018714030080 (-8013741613727612928) 3919933414593003520 14561294702428028928
  , mkBox2 (-259827964744103362560) 26347429216093470720 18446677841018880000 (-66892531874599534592) (-32122060406784) (-13987620520611282944)
  , mkBox2 (-115294919789461372928) (-182233006366890393600) 20603266858341105664 (-65118674939281408) (-2295652086907404288) 18516063986873532416
  , mkBox2 (-254256232086464626688) (-34305928433470799872) 18446564088810045440 23089217792104202240 191624260878336 (-6132511148844515328)
  , mkBox2 202455285949431545856 250485475249192173568 (-43688873231489433600) 62134198948084056064 (-30126312335534456832) 48572368724850376704
  , mkBox2 (-38131394216787443712) (-264374625295948316672) (-16663065166660763648) 232327665942528 37374594694401490944 18446496765197680640]

set_option maxRecDepth 4096 in
private lemma check_boxes_3x3_gen :
    checkBimatrixList A_3x3_gen_int B_3x3_gen_int 1 2 10 68719476736 boxes_3x3_gen = true := by
  rfl

private lemma disj_boxes_3x3_gen :
    boxesDisjoint 68719476736 boxes_3x3_gen = true := by
  rfl

/-- Pure-kernel certification of 13 pairwise distinct strictly regular Logit QREs
    for the generic `3 × 3` witness at `λ = 1/2`. -/
theorem witness_3x3_generic_13qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 13 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x3_gen B_3x3_gen (1 / 2) pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_3x3_gen_int B_3x3_gen_int 1 2 (by norm_num)
    10 68719476736 (by norm_num) boxes_3x3_gen check_boxes_3x3_gen disj_boxes_3x3_gen
  simpa [A_3x3_gen, B_3x3_gen, boxes_3x3_gen] using h

/-! ### 5. `2 × 2 × 2` Symmetric Three-Player Witness (`≥ 13` Regular QREs) -/

private def boxes_2x2x2 : List (CertBox 3) :=
  [mkBox3 3288059527433289728 3288059527433289728 14933152109472776192 (-144490035121890525184) 161944320903282163712 (-12049244394868441088) 161944320903282163712 (-144490035121890525184) (-12049244394868441088) (-12684152080043081728) (-12684152080043081728) 35959285150826627072
  , mkBox3 12648260433476583424 860076583614939136 8960441150913642496 565503109065565274112 272792035379250200576 (-592020896608937836544) 56260958512289415168 64391649478441959424 (-70064253570725707776) (-686148599737141428224) (-393733351818943004672) 755575767786510614528
  , mkBox3 860076583614939136 12648260433476583424 8960441150913642496 64391649478441959424 56260958512289415168 (-70064253570725707776) 272792035379250200576 565503109065565274112 (-592020896608937836544) (-393733351818943004672) (-686148599737141428224) 755575767786510614528
  , mkBox3 860076583614939136 8960441150913642496 12648260433476583424 64391649478441959424 (-70064253570725707776) 56260958512289415168 (-393733351818943004672) 755575767786510614528 (-686148599737141428224) 272792035379250200576 (-592020896608937836544) 565503109065565274112
  , mkBox3 776130387360350208 10902335555152904192 10902335555152904192 30394288311638163456 (-3883368463921577984) (-3883368463921577984) (-23289867690531880960) (-1215087668148951842816) 1230227706292901773312 (-23289867690531880960) 1230227706292901773312 (-1215087668148951842816)
  , mkBox3 8960441150913642496 860076583614939136 12648260433476583424 755575767786510614528 (-393733351818943004672) (-686148599737141428224) (-70064253570725707776) 64391649478441959424 56260958512289415168 (-592020896608937836544) 272792035379250200576 565503109065565274112
  , mkBox3 6855067247237398528 6855067247237398528 6855067247237398528 (-42010298870027780096) 23594266733062389760 23594266733062389760 23594266733062389760 (-42010298870027780096) 23594266733062389760 23594266733062389760 23594266733062389760 (-42010298870027780096)
  , mkBox3 10902335555152904192 10902335555152904192 776130387360350208 (-1215087668148951842816) 1230227706292901773312 (-23289867690531880960) 1230227706292901773312 (-1215087668148951842816) (-23289867690531880960) (-3883368463921577984) (-3883368463921577984) 30394288311638163456
  , mkBox3 14933152109472776192 3288059527433289728 3288059527433289728 35959285150826627072 (-12684152080043081728) (-12684152080043081728) (-12049244394868441088) (-144490035121890525184) 161944320903282163712 (-12049244394868441088) 161944320903282163712 (-144490035121890525184)
  , mkBox3 8960441150913642496 12648260433476583424 860076583614939136 755575767786510614528 (-686148599737141428224) (-393733351818943004672) (-592020896608937836544) 565503109065565274112 272792035379250200576 (-70064253570725707776) 56260958512289415168 64391649478441959424
  , mkBox3 10902335555152904192 776130387360350208 10902335555152904192 (-1215087668148951842816) (-23289867690531880960) 1230227706292901773312 (-3883368463921577984) 30394288311638163456 (-3883368463921577984) 1230227706292901773312 (-23289867690531880960) (-1215087668148951842816)
  , mkBox3 3288059527433289728 14933152109472776192 3288059527433289728 (-144490035121890525184) (-12049244394868441088) 161944320903282163712 (-12684152080043081728) 35959285150826627072 (-12684152080043081728) 161944320903282163712 (-12049244394868441088) (-144490035121890525184)
  , mkBox3 12648260433476583424 8960441150913642496 860076583614939136 565503109065565274112 (-592020896608937836544) 272792035379250200576 (-686148599737141428224) 755575767786510614528 (-393733351818943004672) 56260958512289415168 (-70064253570725707776) 64391649478441959424]

set_option maxRecDepth 4096 in
private lemma check_boxes_2x2x2 :
    checkSym2x2x2List 9 68719476736 boxes_2x2x2 = true := by
  rfl

private lemma disj_boxes_2x2x2 :
    boxesDisjoint 68719476736 boxes_2x2x2 = true := by
  rfl

/-- Pure-kernel certification of 13 pairwise distinct strictly regular Logit QREs
    for the symmetric `2 × 2 × 2` three-player game `f(a,b) = 3 - 4(a+b) - 4ab` at `λ = 1`. -/
theorem witness_2x2x2_symmetric_13qre :
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      S.card = 13 ∧
      ∀ p ∈ S, IsRegularLogitQRE3 sym2x2x2U1 sym2x2x2U2 sym2x2x2U3 1 p.1 p.2.1 p.2.2 := by
  have h := certify_sym2x2x2_witness 9 68719476736 (by norm_num)
    boxes_2x2x2 check_boxes_2x2x2 disj_boxes_2x2x2
  simpa [boxes_2x2x2] using h

end LogitQRE
