/- End-to-end unconditional machine-checked T-count lower bounds for exact
   unitary measurement-free Clifford+T circuits with arbitrary clean stabilizer
   ancillas, closing Astra's Counting.Covers hypothesis directly from the
   physical quantum circuit model.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.ToffoliSpectrum

namespace Paper2Bounds

/-! ## 1. Closing Counting.Covers Directly from Physical Circuits -/

/-- End-to-end unconditional theorem: every exact unitary measurement-free Clifford+T
    circuit with a clean stabilizer ancillas preparing the n-qubit resource state |J_n⟩
    (n ≥ 3) satisfies Astra's Counting.Covers (n - 2) (tCount circ). -/
theorem stateJn_covers {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (hprep : PreparesState (stateJn n) a circ) :
    Counting.Covers (n - 2) (tCount circ) := by
  obtain ⟨ψ_in, φ_out, ζ, hψ_in, hφ_out, hζ, heval⟩ := hprep
  have hd : 1 ≤ n - 2 := by omega
  have hstab := stabilizerState_hasPauliSupport hψ_in
  -- Lift the (2^n - 1) * 2^(n-1) maximal-denominator Pauli witness across the a clean ancillas
  obtain ⟨W, hWnd, hWlen, hWdenom⟩ :=
    clean_ancilla_witness_lift hφ_out (toffoliWitness n) (nodup_toffoliWitness n)
      (fun p hp => mem_toffoliWitness_denom hn hp)
  have hWlen_eq : W.length = (2 ^ n - 1) * 2 ^ (n - 1) * 2 ^ a := by
    rw [hWlen, length_toffoliWitness (by omega)]
  have hWpos : 0 < W.length := by
    rw [hWlen_eq]
    have h1 : 1 ≤ 2 ^ n - 1 := by
      have : 8 ≤ 2 ^ n := calc
        8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    exact Nat.mul_pos (Nat.mul_pos h1 (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hWcirc : ∀ p ∈ W, DZ8.DenomGePow2 (n - 2) (pauliExp (evalCircuit circ ψ_in) p) := by
    intro p hp
    rw [heval, pauliExp_scale_unit ζ hζ]
    exact hWdenom p hp
  -- Apply the Circuit-to-Tree theorem
  obtain ⟨t, L, hs_eq, hTree, hWleL⟩ :=
    circuit_tree_of_witness hd circ ψ_in hstab W hWnd hWpos hWcirc
  -- Populate Counting.Covers (n - 2) (tCount circ)
  refine ⟨2 ^ (n + a), L, t, Nat.pow_pos (by decide), hs_eq, hTree, ?_⟩
  have hn_eq : (n - 2) + 2 = n := by omega
  rw [hn_eq]
  have h2pow : 2 ^ (n + a) = 2 * (2 ^ (n - 1) * 2 ^ a) := by
    rw [Nat.pow_add]
    have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hsplit, Nat.mul_assoc]
  have hLHS : 2 ^ (n + a) * (2 ^ n - 1) = 2 * W.length := by
    rw [h2pow, hWlen_eq]
    ac_rfl
  rw [hLHS]
  exact Nat.mul_le_mul_left 2 hWleL

/-- End-to-end unconditional theorem: every exact unitary measurement-free Clifford+T
    circuit with a clean stabilizer ancillas implementing the n-qubit multi-controlled
    Toffoli gate C^{n-1} X (n ≥ 3 data qubits including target) satisfies
    Counting.Covers (n - 2) (tCount circ). -/
theorem toffoli_covers {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCT n a (by omega) circ) :
    Counting.Covers (n - 2) (tCount circ) := by
  obtain ⟨circ', ht_eq, hprep⟩ := mct_implies_prepares_stateJn (by omega) himp
  rw [← ht_eq]
  exact stateJn_covers hn hprep

/-! ## 2. Unconditional Headline Lower Bounds (All-n Linear & Finite Checkpoints) -/

/-- Unconditional all-size lower bound for preparing |J_n⟩ (n ≥ 3):
    50 * tCount > 111 * (n - 2), i.e., tCount > 2.22 * (n - 2). -/
theorem stateJn_linear_lower_bound {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (hprep : PreparesState (stateJn n) a circ) :
    111 * (n - 2) < 50 * tCount circ :=
  Counting.toffoliLinear (stateJn_covers hn hprep)

/-- Unconditional all-size lower bound for the n-qubit multi-controlled Toffoli C^{n-1} X
    with arbitrarily many clean stabilizer ancillas and no measurements (n ≥ 3):
    50 * tCount > 111 * (n - 2), i.e., tCount > 2.22 * (n - 2). -/
theorem toffoli_linear_lower_bound {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCT n a (by omega) circ) :
    111 * (n - 2) < 50 * tCount circ :=
  Counting.toffoliLinear (toffoli_covers hn himp)

/-- Unconditional 8-qubit multi-controlled Toffoli lower bound: tCount ≥ 15. -/
theorem toffoli_8_lower_bound {a : Nat} {circ : Circuit (8 + a)}
    (himp : ImplementsMCT 8 a (by decide) circ) :
    15 ≤ tCount circ :=
  Counting.eight (toffoli_covers (by decide) himp)

/-- Unconditional 16-qubit multi-controlled Toffoli lower bound: tCount ≥ 33. -/
theorem toffoli_16_lower_bound {a : Nat} {circ : Circuit (16 + a)}
    (himp : ImplementsMCT 16 a (by decide) circ) :
    33 ≤ tCount circ :=
  Counting.sixteen (toffoli_covers (by decide) himp)

/-- Unconditional 32-qubit multi-controlled Toffoli lower bound: tCount ≥ 68. -/
theorem toffoli_32_lower_bound {a : Nat} {circ : Circuit (32 + a)}
    (himp : ImplementsMCT 32 a (by decide) circ) :
    68 ≤ tCount circ :=
  Counting.thirtyTwo (toffoli_covers (by decide) himp)

/-- Unconditional 64-qubit multi-controlled Toffoli lower bound: tCount ≥ 139. -/
theorem toffoli_64_lower_bound {a : Nat} {circ : Circuit (64 + a)}
    (himp : ImplementsMCT 64 a (by decide) circ) :
    139 ≤ tCount circ :=
  Counting.sixtyFour (toffoli_covers (by decide) himp)

end Paper2Bounds
