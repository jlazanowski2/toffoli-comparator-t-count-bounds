/- Axiom audit for all headline theorems in Paper2Bounds.
   Run via: lake env lean Paper2Bounds/AxiomAudit.lean -/

import Paper2Bounds

#print axioms Counting.capacity
#print axioms Counting.finiteCapacity
#print axioms Counting.toffoliLinear
#print axioms Counting.eight
#print axioms Counting.sixteen
#print axioms Counting.thirtyTwo
#print axioms Counting.sixtyFour
#print axioms Paper2Bounds.isotropic_linIndep_le_q
#print axioms Paper2Bounds.clifford_induces_symplectic
#print axioms Paper2Bounds.pauliExp_applyT
#print axioms Paper2Bounds.pauliExp_applyTdg
#print axioms Paper2Bounds.circuit_cover_list
#print axioms Paper2Bounds.circuit_tree_of_witness
#print axioms Paper2Bounds.clean_ancilla_witness_lift
#print axioms Paper2Bounds.pauliExp_stateJn_denom
#print axioms Paper2Bounds.length_toffoliWitness
#print axioms Paper2Bounds.hadamard_mct_init_eq_stateJn
#print axioms Paper2Bounds.mct_implies_prepares_stateJn
#print axioms Paper2Bounds.stateJn_covers
#print axioms Paper2Bounds.toffoli_covers
#print axioms Paper2Bounds.stateJn_linear_lower_bound
#print axioms Paper2Bounds.toffoli_linear_lower_bound
#print axioms Paper2Bounds.toffoli_8_lower_bound
#print axioms Paper2Bounds.toffoli_16_lower_bound
#print axioms Paper2Bounds.toffoli_32_lower_bound
#print axioms Paper2Bounds.toffoli_64_lower_bound
#print axioms Paper2Bounds.isClifford_applyPauli
#print axioms Paper2Bounds.dp_one_h0
#print axioms Paper2Bounds.covers_ge_two_mul_add_two
#print axioms Paper2Bounds.cmpGt_eq_carryBit_complement
#print axioms Paper2Bounds.carryWalsh_max_denom_witness
#print axioms Paper2Bounds.derivSumInt_cmpPhaseFn
#print axioms Paper2Bounds.carry_and_cmp_witnesses
#print axioms Paper2Bounds.clifford_cmp_init_eq_cmpPhaseState
#print axioms Paper2Bounds.cmp_implies_prepares_cmpPhaseState
#print axioms Paper2Bounds.comparator_covers
#print axioms Paper2Bounds.comparator_linear_lower_bound
#print axioms Paper2Bounds.comparator_beats_nullity
#print axioms Paper2Bounds.toffoli_ge_two_n_minus_two
#print axioms Paper2Bounds.cmp_8_certified
#print axioms Paper2Bounds.cmp_16_certified
#print axioms Paper2Bounds.cmp_32_certified
#print axioms Paper2Bounds.cmp_64_certified
