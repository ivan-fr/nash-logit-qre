import LogitQRE

-- Part 1: Structural Theorems & Infinite Families
#print axioms LogitQRE.qre_2x2_at_most_three
#print axioms LogitQRE.qre_2x2_encard_le_three
#print axioms LogitQRE.staircase_2xm_unique_nash
#print axioms LogitQRE.staircase_2xm_dominance_solvable_ge_2m_minus_1
#print axioms LogitQRE.staircase_beats_nash_ceiling
#print axioms LogitQRE.nash_2xm_upper_bound
#print axioms LogitQRE.antiIdentity_unif_isRegularLogitQRE
#print axioms LogitQRE.anti_identity_at_least_3pow_n
#print axioms LogitQRE.anti_identity_beats_mcmullen_base

-- Part 2: Pure-Kernel Interval & Krawczyk Infrastructure
#print axioms LogitQRE.QIv.mem_expNeg
#print axioms LogitQRE.mem_softmaxQIv
#print axioms LogitQRE.krawczyk_exists_regular_zero
#print axioms LogitQRE.bimatrix_zero_to_regular_qre
#print axioms LogitQRE.certify_bimatrix_witness
#print axioms LogitQRE.certify_sym2x2x2_witness

-- Part 2: Certified Flagship Witnesses (98 Strictly Regular Witness Boxes)
#print axioms LogitQRE.witness_2x2_dom_solvable_unique_nash
#print axioms LogitQRE.witness_2x2_dom_solvable_3qre
#print axioms LogitQRE.witness_2x2_dom_solvable_exact_3qre
#print axioms LogitQRE.witness_2x3_dom_solvable_unique_nash
#print axioms LogitQRE.witness_2x3_dom_solvable_5qre
#print axioms LogitQRE.witness_3x3_unique_nash
#print axioms LogitQRE.witness_3x3_unique_nash_13qre
#print axioms LogitQRE.witness_3x3_generic_13qre
#print axioms LogitQRE.witness_2x2x2_symmetric_13qre
#print axioms LogitQRE.witness_4x4_generic_51qre
