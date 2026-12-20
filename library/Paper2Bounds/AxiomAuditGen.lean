/- Axiom audit for all new arbitrary-final-workspace theorems in Paper2Bounds.
   Run via: lake env lean Paper2Bounds/AxiomAuditGen.lean
   (Paper2Bounds/AxiomAudit.lean is preserved unchanged as the 43-line baseline regression check.) -/

import Paper2Bounds

#print axioms Paper2Bounds.DZ8.inAScaled_mk_iff
#print axioms Paper2Bounds.DZ8.inAScaled_add
#print axioms Paper2Bounds.DZ8.inAScaled_ofInt_mul_invSqrt2_small
#print axioms Paper2Bounds.c0Le_pauliExp_sq_one
#print axioms Paper2Bounds.odd_mul_not_inA
#print axioms Paper2Bounds.unitVec_pauliExp_odd_mul_not_inA
#print axioms Paper2Bounds.pauli_purity_sum
#print axioms Paper2Bounds.unitVec_nonzero_pauli_list
#print axioms Paper2Bounds.arbitrary_workspace_witness_lift
#print axioms Paper2Bounds.zeroDataSlice_tensorState_ketZero
#print axioms Paper2Bounds.applyMCT_ketZero
#print axioms Paper2Bounds.applyCMP_ketZero
#print axioms Paper2Bounds.pauliExp_stateJn_odd_div_pow2
#print axioms Paper2Bounds.mem_toffoliWitness_odd_div_pow2
#print axioms Paper2Bounds.cmpPhaseState_odd_div_pow2_witness
#print axioms Paper2Bounds.evalPauli_small_scale_inA
#print axioms Paper2Bounds.circuit_cover_list_gen
#print axioms Paper2Bounds.circuit_tree_of_witnessA
#print axioms Paper2Bounds.preparesState_to_gen
#print axioms Paper2Bounds.implementsMCT_to_gen
#print axioms Paper2Bounds.implementsCMP_to_gen
#print axioms Paper2Bounds.zeroDataSlice_mctGen
#print axioms Paper2Bounds.zeroDataSlice_cmpGen
#print axioms Paper2Bounds.mctGen_implies_preparesGen_stateJn
#print axioms Paper2Bounds.cmpGen_implies_preparesGen_cmpPhaseState
#print axioms Paper2Bounds.stateJn_gen_covers
#print axioms Paper2Bounds.toffoli_gen_covers
#print axioms Paper2Bounds.cmpPhaseState_gen_covers
#print axioms Paper2Bounds.comparator_gen_covers
#print axioms Paper2Bounds.stateJn_gen_linear_lower_bound
#print axioms Paper2Bounds.toffoli_gen_linear_lower_bound
#print axioms Paper2Bounds.toffoli_gen_ge_two_n_minus_two
#print axioms Paper2Bounds.toffoli_gen_8_lower_bound
#print axioms Paper2Bounds.toffoli_gen_16_lower_bound
#print axioms Paper2Bounds.toffoli_gen_32_lower_bound
#print axioms Paper2Bounds.toffoli_gen_64_lower_bound
#print axioms Paper2Bounds.comparator_gen_linear_lower_bound
#print axioms Paper2Bounds.comparator_gen_beats_nullity
#print axioms Paper2Bounds.cmp_gen_8_certified
#print axioms Paper2Bounds.cmp_gen_16_certified
#print axioms Paper2Bounds.cmp_gen_32_certified
#print axioms Paper2Bounds.cmp_gen_64_certified
