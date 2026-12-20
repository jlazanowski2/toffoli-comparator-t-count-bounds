/- Exact physical quantum statevectors over DZ8 = Z[zeta_8, 1/2],
   Hermitian Pauli operators P_v = i^{|x ∧ z|} X^x Z^z,
   exact Clifford unitaries (defined by Pauli-group normalization + unitarity),
   exact single-qubit T and T^dagger propagation on Pauli expectations,
   and concrete Clifford gates (H, X, Z, CNOT, CZ, tensor products).
   Zero imports outside the Lean 4.36.0 prelude. -/

import Paper2Bounds.Symplectic

namespace Paper2Bounds

instance : Std.Associative (α := DZ8) (· * ·) := ⟨DZ8.mul_assoc⟩
instance : Std.Commutative (α := DZ8) (· * ·) := ⟨DZ8.mul_comm⟩
instance : Std.Associative (α := DZ8) (· + ·) := ⟨DZ8.add_assoc⟩
instance : Std.Commutative (α := DZ8) (· + ·) := ⟨DZ8.add_comm⟩

/-! ## 1. Exact Statevectors and Inner Product -/

/-- An exact q-qubit quantum statevector with amplitudes in Z[zeta_8, 1/2]. -/
abbrev StateVec (q : Nat) := Fin (2 ^ q) → DZ8

/-- Total indexing wrapper returning 0 out of bounds, avoiding Fin proof clutter inside sums. -/
def svAt {q : Nat} (ψ : StateVec q) (x : Nat) : DZ8 :=
  if h : x < 2 ^ q then ψ ⟨x, h⟩ else 0

theorem svAt_lt {q : Nat} (ψ : StateVec q) {x : Nat} (hx : x < 2 ^ q) :
    svAt ψ x = ψ ⟨x, hx⟩ := by simp [svAt, hx]

theorem svAt_ge {q : Nat} (ψ : StateVec q) {x : Nat} (hx : ¬ x < 2 ^ q) :
    svAt ψ x = 0 := by simp [svAt, hx]

/-- Scalar multiplication of a statevector. -/
def scaleVec {q : Nat} (c : DZ8) (ψ : StateVec q) : StateVec q :=
  fun x => c * ψ x

theorem svAt_scaleVec {q : Nat} (c : DZ8) (ψ : StateVec q) (x : Nat) :
    svAt (scaleVec c ψ) x = c * svAt ψ x := by
  by_cases hx : x < 2 ^ q
  · simp [svAt, scaleVec, hx]
  · simp [svAt, hx, DZ8.mul_zero]

/-- Computational basis state |k⟩ on q qubits (0 for k ≥ 2^q). -/
def ketBasis (q k : Nat) : StateVec q :=
  fun x => if x.val = k then 1 else 0

/-- Standard all-zero state |0⟩^{⊗ q}. -/
def ketZero (q : Nat) : StateVec q := ketBasis q 0

/-- Exact Hermitian inner product ⟨φ|ψ⟩ = ∑_{x < 2^q} conj(φ(x)) * ψ(x). -/
def inner {q : Nat} (φ ψ : StateVec q) : DZ8 :=
  sumRange (2 ^ q) (fun x => DZ8.conj (svAt φ x) * svAt ψ x)

theorem inner_scale_right {q : Nat} (c : DZ8) (φ ψ : StateVec q) :
    inner φ (scaleVec c ψ) = c * inner φ ψ := by
  unfold inner
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro x _
  rw [svAt_scaleVec, ← DZ8.mul_assoc, DZ8.mul_comm (DZ8.conj (svAt φ x)) c, DZ8.mul_assoc]

theorem inner_scale_left {q : Nat} (c : DZ8) (φ ψ : StateVec q) :
    inner (scaleVec c φ) ψ = DZ8.conj c * inner φ ψ := by
  unfold inner
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro x _
  rw [svAt_scaleVec, DZ8.conj_mul, DZ8.mul_assoc]

theorem inner_conj_symm {q : Nat} (φ ψ : StateVec q) :
    DZ8.conj (inner φ ψ) = inner ψ φ := by
  unfold inner
  rw [sumRange_conj]
  apply sumRange_congr
  intro x _
  rw [DZ8.conj_mul, DZ8.conj_conj, DZ8.mul_comm]

theorem inner_ketZero_self (q : Nat) : inner (ketZero q) (ketZero q) = 1 := by
  unfold inner
  have h0 : 0 < 2 ^ q := Nat.pow_pos (by decide)
  rw [sumRange_single h0]
  · simp [svAt_lt _ h0, ketZero, ketBasis, DZ8.conj_one, DZ8.one_mul]
  · intro x hx hne
    simp [svAt_lt _ hx, ketZero, ketBasis, hne, DZ8.conj_zero, DZ8.zero_mul]

/-! ## 2. Exact Hermitian Pauli Operators P_v = i^{|x ∧ z|} X^x Z^z -/

/-- Phase factor i^{|p.x ∧ p.z|} * (-1)^{p.z · (y ⊕ p.x)} in (P_p ψ)(y) = phase * ψ(y ⊕ p.x). -/
def pauliPhase {q : Nat} (p : Pauli q) (y : Nat) : DZ8 :=
  DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)))

/-- Exact action of Hermitian Pauli P_p on a q-qubit statevector. -/
def applyPauli {q : Nat} (p : Pauli q) (ψ : StateVec q) : StateVec q :=
  fun y => pauliPhase p y.val * ψ ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩

/-- Exact Pauli expectation ⟨ψ | P_p | ψ⟩. -/
def pauliExp {q : Nat} (ψ : StateVec q) (p : Pauli q) : DZ8 :=
  inner ψ (applyPauli p ψ)

theorem svAt_applyPauli {q : Nat} (p : Pauli q) (ψ : StateVec q) {y : Nat} (hy : y < 2 ^ q) :
    svAt (applyPauli p ψ) y = pauliPhase p y * svAt ψ (y ^^^ p.x) := by
  have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
  rw [svAt_lt _ hy, svAt_lt _ hyx]
  rfl

theorem pauliExp_eq_sum {q : Nat} (ψ : StateVec q) (p : Pauli q) :
    pauliExp ψ p = sumRange (2 ^ q) (fun y =>
      DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) := by
  unfold pauliExp inner
  apply sumRange_congr
  intro y hy
  rw [svAt_applyPauli p ψ hy]

theorem pauliPhase_ne_zero {q : Nat} (p : Pauli q) (y : Nat) : pauliPhase p y ≠ 0 := by
  intro h
  have h1 : DZ8.conj (pauliPhase p y) * pauliPhase p y = 1 := by
    unfold pauliPhase
    rw [DZ8.conj_mul, DZ8.conj_sign]
    calc
      DZ8.conj (DZ8.iPow (popcount q (p.x &&& p.z))) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))) *
          (DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))))
          = (DZ8.conj (DZ8.iPow (popcount q (p.x &&& p.z))) * DZ8.iPow (popcount q (p.x &&& p.z))) *
            (DZ8.sign (parity q (p.z &&& (y ^^^ p.x))) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)))) := by
            rw [DZ8.mul_assoc, ← DZ8.mul_assoc (DZ8.sign _),
                DZ8.mul_comm (DZ8.sign _) (DZ8.iPow _), DZ8.mul_assoc, ← DZ8.mul_assoc]
      _   = 1 * 1 := by rw [DZ8.iPow_mul_conj_iPow, DZ8.sign_mul_self]
      _   = 1 := DZ8.one_mul 1
  rw [h, DZ8.mul_zero] at h1
  exact DZ8.one_ne_zero h1.symm

theorem conj_pauliPhase_xor {q : Nat} (p : Pauli q) (y : Nat) :
    DZ8.conj (pauliPhase p (y ^^^ p.x)) = pauliPhase p y := by
  unfold pauliPhase
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [DZ8.conj_mul, DZ8.conj_iPow, DZ8.conj_sign, DZ8.mul_assoc]
  congr 1
  rw [← parity_eq_popcount_mod2, ← DZ8.sign_xor, Nat.and_comm p.x p.z,
      ← parity_and_xor_right, Nat.xor_comm p.x y]

theorem applyPauli_hermitian {q : Nat} (p : Pauli q) (φ ψ : StateVec q) :
    inner φ (applyPauli p ψ) = inner (applyPauli p φ) ψ := by
  unfold inner
  have hL : sumRange (2 ^ q) (fun y => DZ8.conj (svAt φ y) * svAt (applyPauli p ψ) y) =
      sumRange (2 ^ q) (fun y => DZ8.conj (svAt φ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) :=
    sumRange_congr (fun y hy => by rw [svAt_applyPauli p ψ hy])
  have hR : sumRange (2 ^ q) (fun y => DZ8.conj (svAt (applyPauli p φ) y) * svAt ψ y) =
      sumRange (2 ^ q) (fun y => DZ8.conj (svAt (applyPauli p φ) (y ^^^ p.x)) * svAt ψ (y ^^^ p.x)) :=
    (sumRange_xor_perm p.hx _).symm
  rw [hL, hR]
  apply sumRange_congr
  intro y hy
  have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
  rw [svAt_applyPauli p φ hyx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      DZ8.conj_mul, conj_pauliPhase_xor]
  rw [DZ8.mul_comm (pauliPhase p y) (DZ8.conj (svAt φ y)), DZ8.mul_assoc]

theorem applyPauli_scale {q : Nat} (p : Pauli q) (c : DZ8) (ψ : StateVec q) :
    applyPauli p (scaleVec c ψ) = scaleVec c (applyPauli p ψ) := by
  funext y
  dsimp [applyPauli, scaleVec]
  rw [← DZ8.mul_assoc, DZ8.mul_comm (pauliPhase p y.val) c, DZ8.mul_assoc]

theorem pauliExp_scale_unit {q : Nat} (ζ : DZ8) (hζ : DZ8.conj ζ * ζ = 1)
    (ψ : StateVec q) (p : Pauli q) :
    pauliExp (scaleVec ζ ψ) p = pauliExp ψ p := by
  unfold pauliExp
  rw [applyPauli_scale, inner_scale_left, inner_scale_right,
      ← DZ8.mul_assoc, hζ, DZ8.one_mul]

/-- Exact phase constant c with P_p P_r = c · P_{p ⊕ r} (y-independent unit in {±1, ±i}). -/
def pauliMulPhase {q : Nat} (p r : Pauli q) : DZ8 :=
  DZ8.iPow (popcount q (p.x &&& p.z)) *
  DZ8.iPow (popcount q (r.x &&& r.z)) *
  DZ8.conj (DZ8.iPow (popcount q ((p.x ^^^ r.x) &&& (p.z ^^^ r.z)))) *
  DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
            parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))

theorem pauliMulPhase_unit {q : Nat} (p r : Pauli q) :
    DZ8.conj (pauliMulPhase p r) * pauliMulPhase p r = 1 := by
  unfold pauliMulPhase
  let a := DZ8.iPow (popcount q (p.x &&& p.z))
  let b := DZ8.iPow (popcount q (r.x &&& r.z))
  let c := DZ8.conj (DZ8.iPow (popcount q ((p.x ^^^ r.x) &&& (p.z ^^^ r.z))))
  let s := DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
                     parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))
  have ha : DZ8.conj a * a = 1 := DZ8.iPow_mul_conj_iPow _
  have hb : DZ8.conj b * b = 1 := DZ8.iPow_mul_conj_iPow _
  have hc : DZ8.conj c * c = 1 := by
    dsimp [c]; rw [DZ8.conj_conj, DZ8.mul_comm, DZ8.iPow_mul_conj_iPow]
  have hs : DZ8.conj s * s = 1 := by
    dsimp [s]; rw [DZ8.conj_sign, DZ8.sign_mul_self]
  have hmul : ∀ u v : DZ8, DZ8.conj u * u = 1 → DZ8.conj v * v = 1 →
      DZ8.conj (u * v) * (u * v) = 1 := by
    intro u v hu hv
    rw [DZ8.conj_mul]
    calc
      DZ8.conj u * DZ8.conj v * (u * v)
          = (DZ8.conj u * u) * (DZ8.conj v * v) := by
            rw [DZ8.mul_assoc, ← DZ8.mul_assoc (DZ8.conj v),
                DZ8.mul_comm (DZ8.conj v) u, DZ8.mul_assoc, ← DZ8.mul_assoc]
      _   = 1 * 1 := by rw [hu, hv]
      _   = 1 := DZ8.one_mul 1
  exact hmul _ _ (hmul _ _ (hmul _ _ ha hb) hc) hs

theorem pauliMulPhase_ne_zero {q : Nat} (p r : Pauli q) : pauliMulPhase p r ≠ 0 := by
  intro h
  have hu := pauliMulPhase_unit p r
  rw [h, DZ8.mul_zero] at hu
  exact DZ8.one_ne_zero hu.symm

theorem applyPauli_mul {q : Nat} (p r : Pauli q) (ψ : StateVec q) :
    applyPauli p (applyPauli r ψ) = scaleVec (pauliMulPhase p r) (applyPauli (Pauli.xor p r) ψ) := by
  funext y
  dsimp [applyPauli, scaleVec, Pauli.xor]
  have hidx : (⟨(y.val ^^^ p.x) ^^^ r.x, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) r.hx⟩ : Fin (2 ^ q)) =
      ⟨y.val ^^^ (p.x ^^^ r.x), Nat.xor_lt_two_pow y.isLt (Nat.xor_lt_two_pow p.hx r.hx)⟩ := by
    apply Fin.ext; exact Nat.xor_assoc y.val p.x r.x
  rw [hidx, ← DZ8.mul_assoc, ← DZ8.mul_assoc]
  congr 1
  unfold pauliPhase pauliMulPhase
  let ip := DZ8.iPow (popcount q (p.x &&& p.z))
  let ir := DZ8.iPow (popcount q (r.x &&& r.z))
  let ipr := DZ8.iPow (popcount q ((p.x ^^^ r.x) &&& (p.z ^^^ r.z)))
  have hcancel : DZ8.conj ipr * ipr = 1 := DZ8.iPow_mul_conj_iPow _
  -- Simplify signs
  have hs1 : parity q (p.z &&& (y.val ^^^ p.x)) =
      (parity q (p.z &&& y.val) ^^ parity q (p.z &&& p.x)) :=
    parity_and_xor_right q p.z y.val p.x
  have hs2 : parity q (r.z &&& ((y.val ^^^ p.x) ^^^ r.x)) =
      (parity q (r.z &&& y.val) ^^ parity q (r.z &&& p.x) ^^ parity q (r.z &&& r.x)) := by
    rw [parity_and_xor_right, parity_and_xor_right]
  have hs3 : parity q ((p.z ^^^ r.z) &&& (y.val ^^^ (p.x ^^^ r.x))) =
      ((parity q (p.z &&& y.val) ^^ parity q (r.z &&& y.val)) ^^
       parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x))) := by
    rw [parity_and_xor_right, parity_and_xor_left]
  rw [hs1, hs2, hs3]
  have hsign :
      DZ8.sign (parity q (p.z &&& y.val) ^^ parity q (p.z &&& p.x)) *
      DZ8.sign (parity q (r.z &&& y.val) ^^ parity q (r.z &&& p.x) ^^ parity q (r.z &&& r.x)) =
      DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
                parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x))) *
      DZ8.sign ((parity q (p.z &&& y.val) ^^ parity q (r.z &&& y.val)) ^^
                parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x))) := by
    rw [← DZ8.sign_xor, ← DZ8.sign_xor]
    congr 1
    cases parity q (p.z &&& y.val) <;> cases parity q (p.z &&& p.x) <;>
      cases parity q (r.z &&& y.val) <;> cases parity q (r.z &&& p.x) <;>
      cases parity q (r.z &&& r.x) <;> cases parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)) <;> rfl
  -- Group iPow factors and sign factors
  calc
    ip * DZ8.sign (parity q (p.z &&& y.val) ^^ parity q (p.z &&& p.x)) *
      (ir * DZ8.sign (parity q (r.z &&& y.val) ^^ parity q (r.z &&& p.x) ^^ parity q (r.z &&& r.x)))
        = (ip * ir) *
          (DZ8.sign (parity q (p.z &&& y.val) ^^ parity q (p.z &&& p.x)) *
           DZ8.sign (parity q (r.z &&& y.val) ^^ parity q (r.z &&& p.x) ^^ parity q (r.z &&& r.x))) := by
          rw [DZ8.mul_assoc, ← DZ8.mul_assoc (DZ8.sign _), DZ8.mul_comm (DZ8.sign _) ir,
              DZ8.mul_assoc, ← DZ8.mul_assoc]
    _   = (ip * ir * (DZ8.conj ipr * ipr)) *
          (DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
                     parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x))) *
           DZ8.sign ((parity q (p.z &&& y.val) ^^ parity q (r.z &&& y.val)) ^^
                     parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))) := by
          rw [hcancel, DZ8.mul_one, hsign]
    _   = ip * ir * DZ8.conj ipr *
          DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
                    parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x))) *
          (ipr * DZ8.sign ((parity q (p.z &&& y.val) ^^ parity q (r.z &&& y.val)) ^^
                           parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))) := by
          let sA := DZ8.sign (parity q (p.z &&& p.x) ^^ parity q (r.z &&& p.x) ^^
                              parity q (r.z &&& r.x) ^^ parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))
          let sB := DZ8.sign ((parity q (p.z &&& y.val) ^^ parity q (r.z &&& y.val)) ^^
                              parity q ((p.z ^^^ r.z) &&& (p.x ^^^ r.x)))
          show ip * ir * (DZ8.conj ipr * ipr) * (sA * sB) = ip * ir * DZ8.conj ipr * sA * (ipr * sB)
          rw [← DZ8.mul_assoc (ip * ir) (DZ8.conj ipr) ipr]
          rw [DZ8.mul_assoc (ip * ir * DZ8.conj ipr) ipr (sA * sB)]
          rw [← DZ8.mul_assoc ipr sA sB, DZ8.mul_comm ipr sA, DZ8.mul_assoc sA ipr sB]
          rw [← DZ8.mul_assoc]

theorem applyPauli_comm {q : Nat} (p r : Pauli q) (ψ : StateVec q) :
    applyPauli p (applyPauli r ψ) =
    scaleVec (DZ8.sign (Pauli.symp p r)) (applyPauli r (applyPauli p ψ)) := by
  funext y
  dsimp [applyPauli, scaleVec]
  have hidx : (⟨(y.val ^^^ p.x) ^^^ r.x, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) r.hx⟩ : Fin (2 ^ q)) =
      ⟨(y.val ^^^ r.x) ^^^ p.x, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt r.hx) p.hx⟩ := by
    apply Fin.ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_comm p.x r.x, ← Nat.xor_assoc]
  rw [hidx, ← DZ8.mul_assoc, ← DZ8.mul_assoc, ← DZ8.mul_assoc]
  congr 1
  unfold pauliPhase Pauli.symp
  let ip := DZ8.iPow (popcount q (p.x &&& p.z))
  let ir := DZ8.iPow (popcount q (r.x &&& r.z))
  have hs :
      DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) *
      DZ8.sign (parity q (r.z &&& ((y.val ^^^ p.x) ^^^ r.x))) =
      DZ8.sign (parity q (p.x &&& r.z) ^^ parity q (p.z &&& r.x)) *
      (DZ8.sign (parity q (r.z &&& (y.val ^^^ r.x))) *
       DZ8.sign (parity q (p.z &&& ((y.val ^^^ r.x) ^^^ p.x)))) := by
    rw [← DZ8.sign_xor, ← DZ8.sign_xor, ← DZ8.sign_xor]
    congr 1
    rw [parity_and_xor_right, parity_and_xor_right, parity_and_xor_right,
        parity_and_xor_right, parity_and_xor_right, parity_and_xor_right]
    rw [Nat.and_comm p.x r.z]
    cases parity q (p.z &&& y.val) <;> cases parity q (p.z &&& p.x) <;>
      cases parity q (r.z &&& y.val) <;> cases parity q (r.z &&& p.x) <;>
      cases parity q (r.z &&& r.x) <;> cases parity q (p.z &&& r.x) <;> rfl
  calc
    ip * DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) *
      (ir * DZ8.sign (parity q (r.z &&& ((y.val ^^^ p.x) ^^^ r.x))))
        = (ip * ir) *
          (DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) *
           DZ8.sign (parity q (r.z &&& ((y.val ^^^ p.x) ^^^ r.x)))) := by
          rw [DZ8.mul_assoc, ← DZ8.mul_assoc (DZ8.sign _), DZ8.mul_comm (DZ8.sign _) ir,
              DZ8.mul_assoc, ← DZ8.mul_assoc]
    _   = DZ8.sign (parity q (p.x &&& r.z) ^^ parity q (p.z &&& r.x)) *
          (ir * DZ8.sign (parity q (r.z &&& (y.val ^^^ r.x)))) *
          (ip * DZ8.sign (parity q (p.z &&& ((y.val ^^^ r.x) ^^^ p.x)))) := by
          rw [hs, DZ8.mul_comm ip ir]
          let s0 := DZ8.sign (parity q (p.x &&& r.z) ^^ parity q (p.z &&& r.x))
          let s1 := DZ8.sign (parity q (r.z &&& (y.val ^^^ r.x)))
          let s2 := DZ8.sign (parity q (p.z &&& ((y.val ^^^ r.x) ^^^ p.x)))
          show ir * ip * (s0 * (s1 * s2)) = s0 * (ir * s1) * (ip * s2)
          rw [← DZ8.mul_assoc (ir * ip) s0 (s1 * s2), DZ8.mul_comm (ir * ip) s0]
          rw [DZ8.mul_assoc s0 (ir * ip) (s1 * s2), DZ8.mul_assoc s0]
          congr 1
          rw [DZ8.mul_assoc ir ip (s1 * s2), ← DZ8.mul_assoc ip s1 s2, DZ8.mul_comm ip s1,
              DZ8.mul_assoc s1 ip s2, ← DZ8.mul_assoc]

/-- Two Pauli operators that agree up to a nonzero scalar must have identical labels. -/
theorem pauli_eq_of_applyPauli_eq_scale {q : Nat} {p r : Pauli q} {c : DZ8}
    (h : ∀ ψ : StateVec q, applyPauli p ψ = scaleVec c (applyPauli r ψ)) :
    p = r := by
  have hzero : 0 < 2 ^ q := Nat.pow_pos (by decide)
  -- Step 1: evaluate on |0⟩ at index p.x to prove p.x = r.x
  have hx : p.x = r.x := by
    have h0 := congrFun (h (ketZero q)) ⟨p.x, p.hx⟩
    dsimp [applyPauli, scaleVec, ketZero, ketBasis] at h0
    simp only [Nat.xor_self, ↓reduceIte, DZ8.mul_one] at h0
    by_cases hxr : p.x ^^^ r.x = 0
    · have := congrArg (· ^^^ r.x) hxr
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    · simp only [hxr, ↓reduceIte, DZ8.mul_zero] at h0
      exact False.elim (pauliPhase_ne_zero p p.x h0)
  -- Step 2: if p.z ≠ r.z, find a bit j where they differ and compare on |0⟩ vs |2^j⟩
  have hz : p.z = r.z := by
    apply Classical.byContradiction
    intro hne
    have hxor_ne : p.z ^^^ r.z ≠ 0 := by
      intro h0
      apply hne
      have := congrArg (· ^^^ r.z) h0
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero (Nat.xor_lt_two_pow p.hz r.hz) hxor_ne
    have hbit_diff : p.z.testBit j.val ≠ r.z.testBit j.val := by
      rw [Nat.testBit_xor] at hj
      intro heq; rw [heq, Bool.xor_self] at hj; exact Bool.noConfusion hj
    have h0 := congrFun (h (ketZero q)) ⟨p.x, p.hx⟩
    dsimp [applyPauli, scaleVec, ketZero, ketBasis] at h0
    simp only [← hx, Nat.xor_self, ↓reduceIte, DZ8.mul_one] at h0
    -- h0 : pauliPhase p p.x = c * pauliPhase r p.x
    let e := 2 ^ j.val
    have he : e < 2 ^ q := Nat.pow_lt_pow_right (by decide) j.isLt
    have h1 := congrFun (h (ketBasis q e)) ⟨p.x ^^^ e, Nat.xor_lt_two_pow p.hx he⟩
    dsimp [applyPauli, scaleVec, ketBasis] at h1
    have hcancel : (p.x ^^^ e) ^^^ p.x = e := by
      rw [Nat.xor_comm p.x e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp only [← hx, hcancel, ↓reduceIte, DZ8.mul_one] at h1
    -- Relate pauliPhase at p.x ^^^ e to pauliPhase at p.x
    have hph : ∀ u : Pauli q, u.x = p.x →
        pauliPhase u (p.x ^^^ e) = DZ8.sign (u.z.testBit j.val) * pauliPhase u p.x := by
      intro u hux
      unfold pauliPhase
      rw [hux, hcancel, Nat.xor_self, Nat.and_zero, parity_zero_val, DZ8.sign_false, DZ8.mul_one]
      rw [parity_and_two_pow j.isLt, DZ8.mul_comm]
    rw [hph p rfl, hph r hx.symm, h0] at h1
    have h1' : DZ8.sign (p.z.testBit j.val) * (c * pauliPhase r p.x) =
               DZ8.sign (r.z.testBit j.val) * (c * pauliPhase r p.x) := by
      calc
        DZ8.sign (p.z.testBit j.val) * (c * pauliPhase r p.x)
            = c * (DZ8.sign (r.z.testBit j.val) * pauliPhase r p.x) := h1
        _   = DZ8.sign (r.z.testBit j.val) * (c * pauliPhase r p.x) := by ac_rfl
    have hval_ne : c * pauliPhase r p.x ≠ 0 := by
      intro hzero_val
      rw [hzero_val] at h0
      exact pauliPhase_ne_zero p p.x h0
    have hneg_eq : DZ8.sign (r.z.testBit j.val) = -DZ8.sign (p.z.testBit j.val) := by
      cases hp : p.z.testBit j.val <;> cases hr : r.z.testBit j.val
      · exact False.elim (hbit_diff (hp.trans hr.symm))
      · rfl
      · simp [DZ8.sign, DZ8.neg_neg]
      · exact False.elim (hbit_diff (hp.trans hr.symm))
    rw [hneg_eq, DZ8.neg_mul] at h1'
    have hsum : DZ8.ofInt 2 * (DZ8.sign (p.z.testBit j.val) * (c * pauliPhase r p.x)) = 0 := by
      have h2eq : DZ8.ofInt 2 = 1 + 1 := by
        rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
      rw [h2eq, DZ8.right_distrib, DZ8.one_mul]
      conv => lhs; arg 2; rw [h1']
      exact DZ8.add_neg_cancel _
    have hzero' := DZ8.eq_zero_of_mul_two_eq_zero hsum
    have hmul_s := congrArg (DZ8.sign (p.z.testBit j.val) * ·) hzero'
    rw [← DZ8.mul_assoc, DZ8.sign_mul_self, DZ8.one_mul, DZ8.mul_zero] at hmul_s
    exact hval_ne hmul_s
  exact Pauli.ext hx hz

/-! ## 3. Exact Clifford Unitaries and Induced Symplectic Map -/

/-- An exact q-qubit Clifford unitary: a unitary operator on StateVec q (with two-sided
    adjoint Uinv) that conjugates every Hermitian Pauli operator to a signed Pauli operator. -/
def IsCliffordOp {q : Nat} (U : StateVec q → StateVec q) : Prop :=
  ∃ Uinv : StateVec q → StateVec q,
    (∀ φ ψ, inner (U φ) ψ = inner φ (Uinv ψ)) ∧
    (∀ ψ, U (Uinv ψ) = ψ) ∧
    (∀ ψ, Uinv (U ψ) = ψ) ∧
    (∀ p : Pauli q, ∃ (p' : Pauli q) (σ : Bool),
      ∀ ψ, Uinv (applyPauli p (U ψ)) = scaleVec (DZ8.sign σ) (applyPauli p' ψ))

theorem isClifford_id (q : Nat) : IsCliffordOp (fun ψ : StateVec q => ψ) := by
  refine ⟨fun ψ => ψ, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro p
  exact ⟨p, false, fun ψ => by funext y; simp [scaleVec, DZ8.sign_false, DZ8.one_mul]⟩

theorem isClifford_comp {q : Nat} {U V : StateVec q → StateVec q}
    (hU : IsCliffordOp U) (hV : IsCliffordOp V) :
    IsCliffordOp (fun ψ => U (V ψ)) := by
  obtain ⟨Uinv, hUadj, hUlr, hUrl, hUpauli⟩ := hU
  obtain ⟨Vinv, hVadj, hVlr, hVrl, hVpauli⟩ := hV
  refine ⟨fun ψ => Vinv (Uinv ψ), ?_, ?_, ?_, ?_⟩
  · intro φ ψ; rw [hUadj, hVadj]
  · intro ψ; dsimp only; rw [hVlr, hUlr]
  · intro ψ; dsimp only; rw [hUrl, hVrl]
  · intro p
    obtain ⟨p1, σ1, hp1⟩ := hUpauli p
    obtain ⟨p2, σ2, hp2⟩ := hVpauli p1
    refine ⟨p2, σ1 ^^ σ2, fun ψ => ?_⟩
    dsimp only
    rw [hp1 (V ψ)]
    -- Vinv is linear on scalars because V is unitary
    have hVinv_scale : ∀ (c : DZ8) (φ : StateVec q), Vinv (scaleVec c φ) = scaleVec c (Vinv φ) := by
      intro c φ
      have hV_scale : ∀ φ', V (scaleVec c φ') = scaleVec c (V φ') := by
        intro φ'
        -- Show inner(V(c•φ') - c•V(φ'), e_x) = 0? Better: prove V preserves scale directly?
        -- Actually check from inner!
        funext x
        have h1 : inner (ketBasis q x.val) (V (scaleVec c φ')) =
                  inner (ketBasis q x.val) (scaleVec c (V φ')) := by
          have := hVadj (scaleVec c φ') (ketBasis q x.val)
          have h2 : inner (V (scaleVec c φ')) (ketBasis q x.val) =
              DZ8.conj c * inner (V φ') (ketBasis q x.val) := by
            rw [hVadj, inner_scale_left, ← hVadj]
          have h3 := congrArg DZ8.conj h2
          rw [inner_conj_symm, DZ8.conj_mul, DZ8.conj_conj, inner_conj_symm] at h3
          rw [h3, inner_scale_right]
        have hket : ∀ ξ : StateVec q, inner (ketBasis q x.val) ξ = ξ x := by
          intro ξ
          unfold inner
          rw [sumRange_single x.isLt]
          · simp [svAt_lt _ x.isLt, ketBasis, DZ8.conj_one, DZ8.one_mul]
          · intro y hy hne
            simp [svAt_lt _ hy, ketBasis, hne, DZ8.conj_zero, DZ8.zero_mul]
        rwa [hket, hket] at h1
      have hinv := congrArg Vinv (hV_scale (Vinv φ))
      rw [hVlr, hVrl] at hinv
      exact hinv.symm
    rw [hVinv_scale, hp2 ψ]
    funext x
    dsimp [scaleVec]
    rw [← DZ8.mul_assoc, DZ8.sign_xor]

/-- Helper: every injective function on a finite duplicate-free list covering a type is surjective. -/
private theorem surjective_of_inj_finite {α : Type} [DecidableEq α] (univ : List α)
    (hnd : univ.Nodup) (hmem : ∀ x : α, x ∈ univ) {f : α → α} (hinj : Function.Injective f) :
    ∀ y : α, ∃ x : α, f x = y := by
  intro y
  apply Classical.byContradiction
  intro hnot
  have hnot_in : y ∉ univ.map f := by
    intro h
    rw [List.mem_map] at h
    obtain ⟨x, _, hfx⟩ := h
    exact hnot ⟨x, hfx⟩
  have hnd_map : (univ.map f).Nodup := nodup_map_of_inj hinj hnd
  have hsub : ∀ z ∈ y :: univ.map f, z ∈ univ := fun z _ => hmem z
  have hnd_cons : (y :: univ.map f).Nodup := List.nodup_cons.mpr ⟨hnot_in, hnd_map⟩
  have hle := length_le_of_nodup_subset hnd_cons hsub
  simp only [List.length_cons, List.length_map] at hle
  omega

/-- Every exact Clifford unitary induces a symplectic bijection φ and sign function σ
    such that ⟨Uψ | P_p | Uψ⟩ = (-1)^{σ(p)} ⟨ψ | P_{φ(p)} | ψ⟩ for every state ψ and Pauli p. -/
theorem clifford_induces_symplectic {q : Nat} {U : StateVec q → StateVec q}
    (hU : IsCliffordOp U) :
    ∃ (φ : SymplecticMap q) (σ : Pauli q → Bool),
      ∀ (ψ : StateVec q) (p : Pauli q),
        pauliExp (U ψ) p = DZ8.sign (σ p) * pauliExp ψ (φ.toFun p) := by
  obtain ⟨Uinv, hAdj, hUlr, hUrl, hPauli⟩ := hU
  let φfn : Pauli q → Pauli q := fun p => Classical.choose (hPauli p)
  let σ : Pauli q → Bool := fun p => Classical.choose (Classical.choose_spec (hPauli p))
  have hConj : ∀ p ψ, Uinv (applyPauli p (U ψ)) = scaleVec (DZ8.sign (σ p)) (applyPauli (φfn p) ψ) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hPauli p))
  -- Linearity of Uinv on scalars
  have hUinv_scale : ∀ (c : DZ8) (φ : StateVec q), Uinv (scaleVec c φ) = scaleVec c (Uinv φ) := by
    intro c φ
    have hU_scale : ∀ φ', U (scaleVec c φ') = scaleVec c (U φ') := by
      intro φ'
      funext x
      have hket : ∀ ξ : StateVec q, inner (ketBasis q x.val) ξ = ξ x := by
        intro ξ
        unfold inner
        rw [sumRange_single x.isLt]
        · simp [svAt_lt _ x.isLt, ketBasis, DZ8.conj_one, DZ8.one_mul]
        · intro y hy hne
          simp [svAt_lt _ hy, ketBasis, hne, DZ8.conj_zero, DZ8.zero_mul]
      have h2 : inner (U (scaleVec c φ')) (ketBasis q x.val) =
          DZ8.conj c * inner (U φ') (ketBasis q x.val) := by
        rw [hAdj, inner_scale_left, ← hAdj]
      have h3 := congrArg DZ8.conj h2
      rw [inner_conj_symm, DZ8.conj_mul, DZ8.conj_conj, inner_conj_symm] at h3
      have h4 : inner (ketBasis q x.val) (U (scaleVec c φ')) =
                inner (ketBasis q x.val) (scaleVec c (U φ')) := by
        rw [h3, inner_scale_right]
      rwa [hket, hket] at h4
    have hinv := congrArg Uinv (hU_scale (Uinv φ))
    rw [hUlr, hUrl] at hinv
    exact hinv.symm
  -- Step 1: φfn preserves xor
  have hXor : ∀ p r, φfn (Pauli.xor p r) = Pauli.xor (φfn p) (φfn r) := by
    intro p r
    have heq : ∀ ψ, applyPauli (φfn (Pauli.xor p r)) ψ =
        scaleVec (DZ8.sign (σ (Pauli.xor p r)) * DZ8.conj (pauliMulPhase p r) *
                  DZ8.sign (σ p) * DZ8.sign (σ r) * pauliMulPhase (φfn p) (φfn r))
                 (applyPauli (Pauli.xor (φfn p) (φfn r)) ψ) := by
      intro ψ
      have h1 : Uinv (applyPauli p (applyPauli r (U ψ))) =
          scaleVec (pauliMulPhase p r * DZ8.sign (σ (Pauli.xor p r)))
                   (applyPauli (φfn (Pauli.xor p r)) ψ) := by
        rw [applyPauli_mul, hUinv_scale, hConj]
        funext x; dsimp [scaleVec]; rw [DZ8.mul_assoc]
      have h2 : Uinv (applyPauli p (applyPauli r (U ψ))) =
          scaleVec (DZ8.sign (σ p) * DZ8.sign (σ r) * pauliMulPhase (φfn p) (φfn r))
                   (applyPauli (Pauli.xor (φfn p) (φfn r)) ψ) := by
        conv => lhs; arg 1; arg 2; rw [← hUlr (applyPauli r (U ψ))]
        rw [hConj p, hConj r, applyPauli_scale, applyPauli_mul]
        funext x; dsimp [scaleVec]; rw [DZ8.mul_assoc, DZ8.mul_assoc]
      have h3 := h1.symm.trans h2
      funext x
      have hx := congrFun h3 x
      dsimp [scaleVec] at hx ⊢
      have hmul := congrArg (DZ8.sign (σ (Pauli.xor p r)) * DZ8.conj (pauliMulPhase p r) * ·) hx
      have hleft : DZ8.sign (σ (Pauli.xor p r)) * DZ8.conj (pauliMulPhase p r) *
          (pauliMulPhase p r * DZ8.sign (σ (Pauli.xor p r))) = 1 := by
        calc
          DZ8.sign (σ (Pauli.xor p r)) * DZ8.conj (pauliMulPhase p r) *
              (pauliMulPhase p r * DZ8.sign (σ (Pauli.xor p r)))
              = DZ8.sign (σ (Pauli.xor p r)) *
                ((DZ8.conj (pauliMulPhase p r) * pauliMulPhase p r) * DZ8.sign (σ (Pauli.xor p r))) := by
                rw [DZ8.mul_assoc, DZ8.mul_assoc]
          _   = DZ8.sign (σ (Pauli.xor p r)) * DZ8.sign (σ (Pauli.xor p r)) := by
                rw [pauliMulPhase_unit, DZ8.one_mul]
          _   = 1 := DZ8.sign_mul_self _
      rw [← DZ8.mul_assoc, hleft, DZ8.one_mul] at hmul
      rw [hmul]; ac_rfl
    exact pauli_eq_of_applyPauli_eq_scale heq
  -- Step 2: φfn preserves symp
  have hSymp : ∀ p r, Pauli.symp (φfn p) (φfn r) = Pauli.symp p r := by
    intro p r
    have h1 : Uinv (applyPauli p (applyPauli r (U (ketZero q)))) =
        scaleVec (DZ8.sign (σ p) * DZ8.sign (σ r))
                 (applyPauli (φfn p) (applyPauli (φfn r) (ketZero q))) := by
      conv => lhs; arg 1; arg 2; rw [← hUlr (applyPauli r (U (ketZero q)))]
      rw [hConj p, hConj r, applyPauli_scale]
      funext x; dsimp [scaleVec]; rw [DZ8.mul_assoc]
    have h2 : Uinv (applyPauli p (applyPauli r (U (ketZero q)))) =
        scaleVec (DZ8.sign (Pauli.symp p r) * DZ8.sign (σ r) * DZ8.sign (σ p))
                 (applyPauli (φfn r) (applyPauli (φfn p) (ketZero q))) := by
      rw [applyPauli_comm p r, hUinv_scale]
      conv => lhs; arg 2; arg 1; arg 2; rw [← hUlr (applyPauli p (U (ketZero q)))]
      rw [hConj r, hConj p, applyPauli_scale]
      funext x; dsimp [scaleVec]; rw [DZ8.mul_assoc, DZ8.mul_assoc]
    have h3 : applyPauli (φfn p) (applyPauli (φfn r) (ketZero q)) =
        scaleVec (DZ8.sign (Pauli.symp (φfn p) (φfn r)))
                 (applyPauli (φfn r) (applyPauli (φfn p) (ketZero q))) :=
      applyPauli_comm (φfn p) (φfn r) (ketZero q)
    rw [h3] at h1
    have hcomb := h1.symm.trans h2
    -- Evaluate at the unique nonzero entry of P_{φ r} P_{φ p} |0⟩
    let idx := (φfn r).x ^^^ (φfn p).x
    have hidx : idx < 2 ^ q := Nat.xor_lt_two_pow (φfn r).hx (φfn p).hx
    have hval := congrFun hcomb ⟨idx, hidx⟩
    dsimp [scaleVec] at hval
    have hnz : applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ ≠ 0 := by
      rw [applyPauli_mul]
      dsimp [scaleVec, applyPauli, Pauli.xor, ketZero, ketBasis]
      have h0 : idx ^^^ ((φfn r).x ^^^ (φfn p).x) = 0 := Nat.xor_self _
      simp only [h0, ↓reduceIte, DZ8.mul_one]
      intro hz
      have hmul := congrArg (DZ8.conj (pauliMulPhase (φfn r) (φfn p)) * ·) hz
      rw [← DZ8.mul_assoc, pauliMulPhase_unit, DZ8.one_mul, DZ8.mul_zero] at hmul
      exact pauliPhase_ne_zero _ _ hmul
    -- Cancel signs σ p and σ r on both sides
    have hsimp : DZ8.sign (Pauli.symp (φfn p) (φfn r)) *
                 applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ =
                 DZ8.sign (Pauli.symp p r) *
                 applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ := by
      have hm := congrArg (DZ8.sign (σ r) * DZ8.sign (σ p) * ·) hval
      have hL : DZ8.sign (σ r) * DZ8.sign (σ p) *
          (DZ8.sign (σ p) * DZ8.sign (σ r) *
            (DZ8.sign (Pauli.symp (φfn p) (φfn r)) *
              applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩)) =
          DZ8.sign (Pauli.symp (φfn p) (φfn r)) *
            applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ := by
        rw [← DZ8.mul_assoc, ← DZ8.mul_assoc]
        have hc : DZ8.sign (σ r) * DZ8.sign (σ p) * (DZ8.sign (σ p) * DZ8.sign (σ r)) = 1 := by
          rw [DZ8.mul_assoc (DZ8.sign (σ r)), ← DZ8.mul_assoc (DZ8.sign (σ p)),
              DZ8.sign_mul_self, DZ8.one_mul, DZ8.sign_mul_self]
        rw [hc, DZ8.one_mul]
      have hR : DZ8.sign (σ r) * DZ8.sign (σ p) *
          (DZ8.sign (Pauli.symp p r) * DZ8.sign (σ r) * DZ8.sign (σ p) *
            applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩) =
          DZ8.sign (Pauli.symp p r) *
            applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ := by
        rw [← DZ8.mul_assoc]
        congr 1
        have hc : DZ8.sign (σ r) * DZ8.sign (σ p) *
            (DZ8.sign (Pauli.symp p r) * DZ8.sign (σ r) * DZ8.sign (σ p)) =
            DZ8.sign (Pauli.symp p r) := by
          rw [DZ8.mul_comm (DZ8.sign (Pauli.symp p r)) (DZ8.sign (σ r)),
              DZ8.mul_assoc (DZ8.sign (σ r)) (DZ8.sign (Pauli.symp p r)),
              DZ8.mul_comm (DZ8.sign (Pauli.symp p r)) (DZ8.sign (σ p)),
              ← DZ8.mul_assoc (DZ8.sign (σ r)) (DZ8.sign (σ p)),
              ← DZ8.mul_assoc,
              DZ8.mul_assoc (DZ8.sign (σ r)) (DZ8.sign (σ p)) (DZ8.sign (σ r) * DZ8.sign (σ p)),
              DZ8.mul_comm (DZ8.sign (σ r)) (DZ8.sign (σ p)),
              ← DZ8.mul_assoc (DZ8.sign (σ p)) (DZ8.sign (σ p)),
              DZ8.sign_mul_self, DZ8.one_mul, DZ8.sign_mul_self, DZ8.one_mul]
        exact hc
      rw [hL, hR] at hm
      exact hm
    cases hb1 : Pauli.symp (φfn p) (φfn r) <;> cases hb2 : Pauli.symp p r
    · rfl
    · rw [hb1, hb2, DZ8.sign_false, DZ8.sign_true, DZ8.one_mul, DZ8.neg_mul, DZ8.one_mul] at hsimp
      have h2 : DZ8.ofInt 2 * applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ = 0 := by
        have h2eq : DZ8.ofInt 2 = 1 + 1 := by
          rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
        rw [h2eq, DZ8.right_distrib, DZ8.one_mul]
        conv => lhs; arg 2; rw [hsimp]
        exact DZ8.add_neg_cancel _
      exact False.elim (hnz (DZ8.eq_zero_of_mul_two_eq_zero h2))
    · rw [hb1, hb2, DZ8.sign_true, DZ8.sign_false, DZ8.one_mul, DZ8.neg_mul, DZ8.one_mul] at hsimp
      have h2 : DZ8.ofInt 2 * applyPauli (φfn r) (applyPauli (φfn p) (ketZero q)) ⟨idx, hidx⟩ = 0 := by
        have h2eq : DZ8.ofInt 2 = 1 + 1 := by
          rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
        rw [h2eq, DZ8.right_distrib, DZ8.one_mul]
        conv => lhs; arg 1; rw [← hsimp]
        exact DZ8.neg_add_cancel _
      exact False.elim (hnz (DZ8.eq_zero_of_mul_two_eq_zero h2))
    · rfl
  -- Step 3: φfn is injective and surjective on finite Pauli q
  have hInj : Function.Injective φfn := by
    intro u v heq
    apply Classical.byContradiction
    intro hne
    have hxor_ne : Pauli.xor u v ≠ Pauli.zero q := by
      intro h0
      apply hne
      exact Pauli.xor_cancel_left u u v (by rw [Pauli.xor_self, h0])
    obtain ⟨w, hw⟩ := Pauli.exists_symp_true_of_ne_zero hxor_ne
    have h0 := hSymp (Pauli.xor u v) w
    rw [hXor, heq, Pauli.xor_self, Pauli.symp_zero_left, hw] at h0
    exact Bool.noConfusion h0
  have hSurj := surjective_of_inj_finite (allPaulis q) (nodup_allPaulis q) mem_allPaulis hInj
  let φinv : Pauli q → Pauli q := fun y => Classical.choose (hSurj y)
  have hRight : ∀ y, φfn (φinv y) = y := fun y => Classical.choose_spec (hSurj y)
  have hLeft : ∀ x, φinv (φfn x) = x := fun x => hInj (hRight (φfn x))
  refine ⟨⟨φfn, φinv, hLeft, hRight, hXor, hSymp⟩, σ, ?_⟩
  intro ψ p
  unfold pauliExp
  rw [hAdj, hConj, inner_scale_right]

/-! ## 4. Exact Single-Qubit T and T^dagger Propagation -/

/-- Exact single-qubit T gate on qubit j: |0⟩ ↦ |0⟩, |1⟩ ↦ zeta_8 |1⟩. -/
def applyT {q : Nat} (j : Fin q) (ψ : StateVec q) : StateVec q :=
  fun y => if y.val.testBit j.val then DZ8.zeta8 * ψ y else ψ y

/-- Exact single-qubit T^dagger gate on qubit j: |0⟩ ↦ |0⟩, |1⟩ ↦ zeta_8^{-1} |1⟩. -/
def applyTdg {q : Nat} (j : Fin q) (ψ : StateVec q) : StateVec q :=
  fun y => if y.val.testBit j.val then DZ8.zeta8Inv * ψ y else ψ y

theorem svAt_applyT {q : Nat} (j : Fin q) (ψ : StateVec q) {y : Nat} (hy : y < 2 ^ q) :
    svAt (applyT j ψ) y = if y.testBit j.val then DZ8.zeta8 * svAt ψ y else svAt ψ y := by
  rw [svAt_lt _ hy, svAt_lt _ hy]; rfl

theorem svAt_applyTdg {q : Nat} (j : Fin q) (ψ : StateVec q) {y : Nat} (hy : y < 2 ^ q) :
    svAt (applyTdg j ψ) y = if y.testBit j.val then DZ8.zeta8Inv * svAt ψ y else svAt ψ y := by
  rw [svAt_lt _ hy, svAt_lt _ hy]; rfl

/-- Exact Pauli phase relation when toggling bit j in p.z while p.x_j = true. -/
private theorem i_mul_sign_mul_pauliPhase {q : Nat} (j : Fin q) (p : Pauli q) (y : Nat)
    (hpx : p.x.testBit j.val = true) :
    DZ8.sign (y.testBit j.val) * DZ8.i * pauliPhase p y =
    DZ8.sign (!p.z.testBit j.val) * pauliPhase (Pauli.xor p (Pauli.zLabel j)) y := by
  unfold pauliPhase Pauli.xor Pauli.zLabel
  dsimp
  rw [Nat.xor_zero]
  -- Compare parity of z-component:
  have hpar : parity q ((p.z ^^^ 2 ^ j.val) &&& (y ^^^ p.x)) =
      (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val)) := by
    rw [parity_and_xor_left, Nat.and_comm (2 ^ j.val), parity_and_two_pow j.isLt,
        Nat.testBit_xor, hpx]
    cases y.testBit j.val <;> rfl
  rw [hpar]
  -- Compare popcount of x &&& z:
  cases hpz : p.z.testBit j.val
  · have hpop := popcount_and_xor_two_pow_false j.isLt p.x p.z hpx hpz
    rw [hpop, DZ8.iPow_succ]
    simp only [Bool.not_false, DZ8.sign_true]
    have hs : DZ8.sign (y.testBit j.val) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))) =
              -DZ8.sign (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val)) := by
      cases y.testBit j.val <;> cases parity q (p.z &&& (y ^^^ p.x)) <;>
        simp [DZ8.sign, DZ8.one_mul, DZ8.neg_mul, DZ8.mul_neg, DZ8.neg_neg]
    calc
      DZ8.sign (y.testBit j.val) * DZ8.i *
          (DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))))
          = DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.i *
            (DZ8.sign (y.testBit j.val) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)))) := by ac_rfl
      _   = -1 * (DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.i *
                  DZ8.sign (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val))) := by
            rw [hs, DZ8.mul_neg, DZ8.neg_mul, DZ8.one_mul]
  · have hpop := popcount_and_xor_two_pow_true j.isLt p.x p.z hpx hpz
    rw [← hpop, DZ8.iPow_succ]
    simp only [Bool.not_true, DZ8.sign_false, DZ8.one_mul]
    have hs : DZ8.sign (y.testBit j.val) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))) =
              -DZ8.sign (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val)) := by
      cases y.testBit j.val <;> cases parity q (p.z &&& (y ^^^ p.x)) <;>
        simp [DZ8.sign, DZ8.one_mul, DZ8.neg_mul, DZ8.mul_neg, DZ8.neg_neg]
    let k := popcount q (p.x &&& (p.z ^^^ 2 ^ j.val))
    show DZ8.sign (y.testBit j.val) * DZ8.i *
        (DZ8.iPow k * DZ8.i * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)))) =
      DZ8.iPow k * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val))
    calc
      DZ8.sign (y.testBit j.val) * DZ8.i *
          (DZ8.iPow k * DZ8.i * DZ8.sign (parity q (p.z &&& (y ^^^ p.x))))
          = (DZ8.iPow k * (DZ8.i * DZ8.i)) *
            (DZ8.sign (y.testBit j.val) * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)))) := by ac_rfl
      _   = DZ8.iPow k * DZ8.sign (parity q (p.z &&& (y ^^^ p.x)) ^^ !(y.testBit j.val)) := by
            rw [DZ8.i_mul_i, DZ8.mul_neg, DZ8.mul_one, hs, DZ8.neg_mul, DZ8.mul_neg, DZ8.neg_neg]

/-- Exact T-gate propagation on Pauli expectations:
    - If [p, Z_j] = false: unchanged.
    - If [p, Z_j] = true: (1/√2) * (⟨P_p⟩ ± ⟨P_{p ⊕ Z_j}⟩). -/
theorem pauliExp_applyT {q : Nat} (j : Fin q) (ψ : StateVec q) (p : Pauli q) :
    pauliExp (applyT j ψ) p =
      if Pauli.symp p (Pauli.zLabel j) = false then
        pauliExp ψ p
      else
        DZ8.invSqrt2 * (pauliExp ψ p +
          DZ8.sign (!p.z.testBit j.val) * pauliExp ψ (Pauli.xor p (Pauli.zLabel j))) := by
  rw [Pauli.symp_zLabel, pauliExp_eq_sum]
  cases hpx : p.x.testBit j.val
  · simp only [↓reduceIte]
    rw [pauliExp_eq_sum]
    apply sumRange_congr
    intro y hy
    have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
    rw [svAt_applyT j ψ hy, svAt_applyT j ψ hyx, Nat.testBit_xor, hpx, Bool.xor_false]
    cases y.testBit j.val
    · rfl
    · simp only [↓reduceIte, DZ8.conj_mul, DZ8.conj_zeta8]
      calc
        DZ8.zeta8Inv * DZ8.conj (svAt ψ y) * (pauliPhase p y * (DZ8.zeta8 * svAt ψ (y ^^^ p.x)))
            = (DZ8.zeta8 * DZ8.zeta8Inv) *
              (DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) := by
              rw [← DZ8.mul_assoc (pauliPhase p y) DZ8.zeta8, DZ8.mul_comm (pauliPhase p y) DZ8.zeta8,
                  DZ8.mul_assoc DZ8.zeta8 (pauliPhase p y),
                  DZ8.mul_assoc DZ8.zeta8Inv (DZ8.conj (svAt ψ y)),
                  ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)) DZ8.zeta8,
                  DZ8.mul_comm (DZ8.conj (svAt ψ y)) DZ8.zeta8,
                  DZ8.mul_assoc DZ8.zeta8 (DZ8.conj (svAt ψ y)),
                  ← DZ8.mul_assoc DZ8.zeta8Inv DZ8.zeta8,
                  DZ8.mul_comm DZ8.zeta8Inv DZ8.zeta8]
        _   = DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x)) := by
              rw [DZ8.zeta8_mul_zeta8Inv, DZ8.one_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [pauliExp_eq_sum, pauliExp_eq_sum, ← sumRange_mul_left, ← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro y hy
    have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
    rw [svAt_applyT j ψ hy, svAt_applyT j ψ hyx, Nat.testBit_xor, hpx]
    have hfac : ∀ b : Bool,
        (if b then DZ8.zeta8Inv else 1) * (if !b then DZ8.zeta8 else 1) =
        DZ8.invSqrt2 * (1 + DZ8.sign b * DZ8.i) := by
      intro b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, DZ8.one_mul, DZ8.sign_false]
        exact DZ8.zeta8_eq
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, DZ8.mul_one, DZ8.sign_true,
                   DZ8.neg_mul, DZ8.one_mul]
        rw [DZ8.zeta8Inv_eq, DZ8.sub_eq_add_neg]
    have hlhs : DZ8.conj (if y.testBit j.val then DZ8.zeta8 * svAt ψ y else svAt ψ y) *
        (pauliPhase p y * (if (y.testBit j.val ^^ true) then DZ8.zeta8 * svAt ψ (y ^^^ p.x) else svAt ψ (y ^^^ p.x))) =
        DZ8.invSqrt2 * (1 + DZ8.sign (y.testBit j.val) * DZ8.i) *
        (DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) := by
      have hxb : (y.testBit j.val ^^ true) = !(y.testBit j.val) := by
        cases y.testBit j.val <;> rfl
      rw [hxb, ← hfac (y.testBit j.val)]
      cases y.testBit j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, DZ8.one_mul]
        rw [← DZ8.mul_assoc (pauliPhase p y) DZ8.zeta8, DZ8.mul_comm (pauliPhase p y) DZ8.zeta8,
            DZ8.mul_assoc DZ8.zeta8 (pauliPhase p y),
            ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)) DZ8.zeta8,
            DZ8.mul_comm (DZ8.conj (svAt ψ y)) DZ8.zeta8, DZ8.mul_assoc]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, DZ8.mul_one,
                   DZ8.conj_mul, DZ8.conj_zeta8, DZ8.mul_assoc]
    rw [hlhs, DZ8.mul_assoc, DZ8.right_distrib, DZ8.one_mul]
    congr 1
    rw [show (Pauli.xor p (Pauli.zLabel j)).x = p.x from by
          dsimp [Pauli.xor, Pauli.zLabel]; exact Nat.xor_zero _]
    congr 1
    rw [← DZ8.mul_assoc, DZ8.mul_comm (DZ8.sign (y.testBit j.val) * DZ8.i) (DZ8.conj (svAt ψ y)),
        DZ8.mul_assoc (DZ8.conj (svAt ψ y)),
        ← DZ8.mul_assoc (DZ8.sign (y.testBit j.val) * DZ8.i) (pauliPhase p y),
        i_mul_sign_mul_pauliPhase j p y hpx,
        DZ8.mul_assoc (DZ8.sign (!p.z.testBit j.val)),
        ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)),
        DZ8.mul_comm (DZ8.conj (svAt ψ y)) (DZ8.sign (!p.z.testBit j.val)),
        DZ8.mul_assoc]

/-- Exact T^dagger-gate propagation on Pauli expectations. -/
theorem pauliExp_applyTdg {q : Nat} (j : Fin q) (ψ : StateVec q) (p : Pauli q) :
    pauliExp (applyTdg j ψ) p =
      if Pauli.symp p (Pauli.zLabel j) = false then
        pauliExp ψ p
      else
        DZ8.invSqrt2 * (pauliExp ψ p +
          DZ8.sign (p.z.testBit j.val) * pauliExp ψ (Pauli.xor p (Pauli.zLabel j))) := by
  rw [Pauli.symp_zLabel, pauliExp_eq_sum]
  cases hpx : p.x.testBit j.val
  · simp only [↓reduceIte]
    rw [pauliExp_eq_sum]
    apply sumRange_congr
    intro y hy
    have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
    rw [svAt_applyTdg j ψ hy, svAt_applyTdg j ψ hyx, Nat.testBit_xor, hpx, Bool.xor_false]
    cases y.testBit j.val
    · rfl
    · simp only [↓reduceIte, DZ8.conj_mul, DZ8.conj_zeta8Inv]
      calc
        DZ8.zeta8 * DZ8.conj (svAt ψ y) * (pauliPhase p y * (DZ8.zeta8Inv * svAt ψ (y ^^^ p.x)))
            = (DZ8.zeta8 * DZ8.zeta8Inv) *
              (DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) := by
              rw [← DZ8.mul_assoc (pauliPhase p y) DZ8.zeta8Inv,
                  DZ8.mul_comm (pauliPhase p y) DZ8.zeta8Inv,
                  DZ8.mul_assoc DZ8.zeta8Inv (pauliPhase p y),
                  DZ8.mul_assoc DZ8.zeta8 (DZ8.conj (svAt ψ y)),
                  ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)) DZ8.zeta8Inv,
                  DZ8.mul_comm (DZ8.conj (svAt ψ y)) DZ8.zeta8Inv,
                  DZ8.mul_assoc DZ8.zeta8Inv (DZ8.conj (svAt ψ y)),
                  ← DZ8.mul_assoc DZ8.zeta8 DZ8.zeta8Inv]
        _   = DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x)) := by
              rw [DZ8.zeta8_mul_zeta8Inv, DZ8.one_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [pauliExp_eq_sum, pauliExp_eq_sum, ← sumRange_mul_left, ← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro y hy
    have hyx : y ^^^ p.x < 2 ^ q := Nat.xor_lt_two_pow hy p.hx
    rw [svAt_applyTdg j ψ hy, svAt_applyTdg j ψ hyx, Nat.testBit_xor, hpx]
    have hfac : ∀ b : Bool,
        (if b then DZ8.zeta8 else 1) * (if !b then DZ8.zeta8Inv else 1) =
        DZ8.invSqrt2 * (1 + DZ8.sign (!b) * DZ8.i) := by
      intro b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, DZ8.one_mul, DZ8.sign_true,
                   DZ8.neg_mul]
        rw [DZ8.zeta8Inv_eq, DZ8.sub_eq_add_neg]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, DZ8.mul_one, DZ8.sign_false,
                   DZ8.one_mul]
        exact DZ8.zeta8_eq
    have hlhs : DZ8.conj (if y.testBit j.val then DZ8.zeta8Inv * svAt ψ y else svAt ψ y) *
        (pauliPhase p y * (if (y.testBit j.val ^^ true) then DZ8.zeta8Inv * svAt ψ (y ^^^ p.x) else svAt ψ (y ^^^ p.x))) =
        DZ8.invSqrt2 * (1 + DZ8.sign (!(y.testBit j.val)) * DZ8.i) *
        (DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) := by
      have hxb : (y.testBit j.val ^^ true) = !(y.testBit j.val) := by
        cases y.testBit j.val <;> rfl
      rw [hxb, ← hfac (y.testBit j.val)]
      cases y.testBit j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, DZ8.one_mul]
        rw [← DZ8.mul_assoc (pauliPhase p y) DZ8.zeta8Inv,
            DZ8.mul_comm (pauliPhase p y) DZ8.zeta8Inv,
            DZ8.mul_assoc DZ8.zeta8Inv (pauliPhase p y),
            ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)) DZ8.zeta8Inv,
            DZ8.mul_comm (DZ8.conj (svAt ψ y)) DZ8.zeta8Inv, DZ8.mul_assoc]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, DZ8.mul_one,
                   DZ8.conj_mul, DZ8.conj_zeta8Inv, DZ8.mul_assoc]
    rw [hlhs, DZ8.mul_assoc, DZ8.right_distrib, DZ8.one_mul]
    congr 1
    rw [show (Pauli.xor p (Pauli.zLabel j)).x = p.x from by
          dsimp [Pauli.xor, Pauli.zLabel]; exact Nat.xor_zero _]
    congr 1
    have hneg_sign : DZ8.sign (!(y.testBit j.val)) = -DZ8.sign (y.testBit j.val) := by
      cases y.testBit j.val <;> simp [DZ8.sign, DZ8.neg_neg]
    have hneg_z : -DZ8.sign (!p.z.testBit j.val) = DZ8.sign (p.z.testBit j.val) := by
      cases p.z.testBit j.val <;> simp [DZ8.sign, DZ8.neg_neg]
    rw [hneg_sign, DZ8.neg_mul, DZ8.neg_mul,
        ← DZ8.mul_assoc, DZ8.mul_comm (DZ8.sign (y.testBit j.val) * DZ8.i) (DZ8.conj (svAt ψ y)),
        DZ8.mul_assoc (DZ8.conj (svAt ψ y)),
        ← DZ8.mul_assoc (DZ8.sign (y.testBit j.val) * DZ8.i) (pauliPhase p y),
        i_mul_sign_mul_pauliPhase j p y hpx,
        DZ8.mul_assoc (DZ8.sign (!p.z.testBit j.val)),
        ← DZ8.mul_assoc (DZ8.conj (svAt ψ y)),
        DZ8.mul_comm (DZ8.conj (svAt ψ y)) (DZ8.sign (!p.z.testBit j.val)),
        DZ8.mul_assoc, ← DZ8.neg_mul, hneg_z]

/-! ## 5. Exact Clifford+T Quantum Circuit Model -/

/-- A single gate in an exact measurement-free Clifford+T circuit on q qubits.
    Arbitrary Clifford unitaries (any operator normalizing the Pauli group) are permitted. -/
inductive Gate (q : Nat)
  | clifford (U : StateVec q → StateVec q) (hU : IsCliffordOp U)
  | tGate (j : Fin q)
  | tdgGate (j : Fin q)

/-- Exact unitary Clifford+T circuit: a finite sequence of Clifford, T, and T^dagger gates. -/
abbrev Circuit (q : Nat) := List (Gate q)

def applyGate {q : Nat} : Gate q → StateVec q → StateVec q
  | Gate.clifford U _, ψ => U ψ
  | Gate.tGate j, ψ => applyT j ψ
  | Gate.tdgGate j, ψ => applyTdg j ψ

/-- Evaluate a circuit sequentially on a statevector (head gate applied first). -/
def evalCircuit {q : Nat} : Circuit q → StateVec q → StateVec q
  | [], ψ => ψ
  | g :: rest, ψ => evalCircuit rest (applyGate g ψ)

/-- Exact T-count: each T or T^dagger gate counts as 1; every Clifford gate counts as 0. -/
def tCount {q : Nat} : Circuit q → Nat
  | [] => 0
  | Gate.clifford _ _ :: rest => tCount rest
  | Gate.tGate _ :: rest => tCount rest + 1
  | Gate.tdgGate _ :: rest => tCount rest + 1

theorem evalCircuit_append {q : Nat} (c₁ c₂ : Circuit q) (ψ : StateVec q) :
    evalCircuit (c₁ ++ c₂) ψ = evalCircuit c₂ (evalCircuit c₁ ψ) := by
  induction c₁ generalizing ψ with
  | nil => rfl
  | cons g rest ih => exact ih (applyGate g ψ)

theorem tCount_append {q : Nat} (c₁ c₂ : Circuit q) :
    tCount (c₁ ++ c₂) = tCount c₁ + tCount c₂ := by
  induction c₁ with
  | nil => simp [tCount]
  | cons g rest ih =>
    cases g <;> simp [tCount, ih] <;> omega

/-! ## 6. Concrete Single-Qubit Hadamard Gate (Proved Clifford) -/

/-- Exact single-qubit Hadamard gate H on qubit j:
    H_j |y⟩ = (1/√2) ((-1)^{y_j} |y⟩ + |y ⊕ 2^j⟩). -/
def hadamard {q : Nat} (j : Fin q) (ψ : StateVec q) : StateVec q :=
  fun y =>
    DZ8.invSqrt2 * (DZ8.sign (y.val.testBit j.val) * ψ y +
      ψ ⟨y.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow y.isLt (Nat.pow_lt_pow_right (by decide) j.isLt)⟩)

theorem svAt_hadamard {q : Nat} (j : Fin q) (ψ : StateVec q) {y : Nat} (hy : y < 2 ^ q) :
    svAt (hadamard j ψ) y =
      DZ8.invSqrt2 * (DZ8.sign (y.testBit j.val) * svAt ψ y + svAt ψ (y ^^^ 2 ^ j.val)) := by
  have hyx : y ^^^ 2 ^ j.val < 2 ^ q :=
    Nat.xor_lt_two_pow hy (Nat.pow_lt_pow_right (by decide) j.isLt)
  rw [svAt_lt _ hy, svAt_lt _ hy, svAt_lt _ hyx]
  rfl

/-- Swap bit j between x and z of a Pauli label (Hadamard's symplectic action). -/
def swapBitXZ {q : Nat} (j : Fin q) (p : Pauli q) : Pauli q :=
  let e := 2 ^ j.val
  let flip := (p.x.testBit j.val != p.z.testBit j.val)
  if flip then
    ⟨p.x ^^^ e, p.z ^^^ e,
     Nat.xor_lt_two_pow p.hx (Nat.pow_lt_pow_right (by decide) j.isLt),
     Nat.xor_lt_two_pow p.hz (Nat.pow_lt_pow_right (by decide) j.isLt)⟩
  else p

theorem hadamard_self_adjoint {q : Nat} (j : Fin q) (φ ψ : StateVec q) :
    inner (hadamard j φ) ψ = inner φ (hadamard j ψ) := by
  unfold inner
  have he : 2 ^ j.val < 2 ^ q := Nat.pow_lt_pow_right (by decide) j.isLt
  have hL : sumRange (2 ^ q) (fun y => DZ8.conj (svAt (hadamard j φ) y) * svAt ψ y) =
      DZ8.invSqrt2 * (sumRange (2 ^ q) (fun y => DZ8.sign (y.testBit j.val) * DZ8.conj (svAt φ y) * svAt ψ y) +
                      sumRange (2 ^ q) (fun y => DZ8.conj (svAt φ (y ^^^ 2 ^ j.val)) * svAt ψ y)) := by
    rw [← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro y hy
    rw [svAt_hadamard j φ hy, DZ8.conj_mul, DZ8.conj_invSqrt2, DZ8.conj_add,
        DZ8.conj_mul, DZ8.conj_sign, DZ8.mul_assoc, DZ8.right_distrib]
  have hR : sumRange (2 ^ q) (fun y => DZ8.conj (svAt φ y) * svAt (hadamard j ψ) y) =
      DZ8.invSqrt2 * (sumRange (2 ^ q) (fun y => DZ8.sign (y.testBit j.val) * DZ8.conj (svAt φ y) * svAt ψ y) +
                      sumRange (2 ^ q) (fun y => DZ8.conj (svAt φ y) * svAt ψ (y ^^^ 2 ^ j.val))) := by
    rw [← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro y hy
    rw [svAt_hadamard j ψ hy, ← DZ8.mul_assoc, DZ8.mul_comm (DZ8.conj (svAt φ y)) DZ8.invSqrt2,
        DZ8.mul_assoc, DZ8.left_distrib]
    congr 1
    congr 1
    rw [← DZ8.mul_assoc, DZ8.mul_comm (DZ8.conj (svAt φ y)) (DZ8.sign _)]
  rw [hL, hR]
  congr 1; congr 1
  rw [← sumRange_xor_perm he (fun y => DZ8.conj (svAt φ (y ^^^ 2 ^ j.val)) * svAt ψ y)]
  apply sumRange_congr
  intro y _
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem hadamard_involutive {q : Nat} (j : Fin q) (ψ : StateVec q) :
    hadamard j (hadamard j ψ) = ψ := by
  funext y
  have he : 2 ^ j.val < 2 ^ q := Nat.pow_lt_pow_right (by decide) j.isLt
  have hyx : y.val ^^^ 2 ^ j.val < 2 ^ q := Nat.xor_lt_two_pow y.isLt he
  dsimp [hadamard]
  have hcancel : (⟨(y.val ^^^ 2 ^ j.val) ^^^ 2 ^ j.val,
      Nat.xor_lt_two_pow hyx he⟩ : Fin (2 ^ q)) = y := by
    apply Fin.ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel, Nat.testBit_xor, Nat.testBit_two_pow]
  have hdec : (decide (j.val = j.val)) = true := by simp
  rw [hdec]
  have htwo : DZ8.invSqrt2 * (DZ8.invSqrt2 * (ψ y + ψ y)) = ψ y := by
    rw [← DZ8.mul_assoc, DZ8.invSqrt2_mul_invSqrt2]
    have h2 : ψ y + ψ y = DZ8.ofInt 2 * ψ y := by
      have : DZ8.ofInt 2 = 1 + 1 := by
        rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
      rw [this, DZ8.right_distrib, DZ8.one_mul]
    rw [h2, ← DZ8.mul_assoc]
    have hh2 : DZ8.half * DZ8.ofInt 2 = 1 := by
      apply DZ8.mk_eq; decide
    rw [hh2, DZ8.one_mul]
  cases y.val.testBit j.val
  · simp only [Bool.false_xor, DZ8.sign_false, DZ8.sign_true, DZ8.one_mul, DZ8.neg_mul]
    rw [← DZ8.left_distrib]
    have hsum : (ψ y + ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩) +
        (-ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩ + ψ y) = ψ y + ψ y := by
      rw [DZ8.add_assoc, ← DZ8.add_assoc (ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩),
          DZ8.add_neg_cancel, DZ8.zero_add]
    rw [hsum, htwo]
  · simp only [Bool.true_xor, Bool.not_true, DZ8.sign_true, DZ8.sign_false, DZ8.neg_mul, DZ8.one_mul]
    rw [← DZ8.mul_neg, ← DZ8.left_distrib, DZ8.neg_add, DZ8.neg_neg]
    have hsum : (ψ y + -ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩) +
        (ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩ + ψ y) = ψ y + ψ y := by
      rw [DZ8.add_assoc, ← DZ8.add_assoc (-ψ ⟨y.val ^^^ 2 ^ j.val, hyx⟩),
          DZ8.neg_add_cancel, DZ8.zero_add]
    rw [hsum, htwo]

theorem isClifford_hadamard {q : Nat} (j : Fin q) : IsCliffordOp (hadamard j) := by
  refine ⟨hadamard j, hadamard_self_adjoint j, hadamard_involutive j, hadamard_involutive j, ?_⟩
  intro p
  refine ⟨swapBitXZ j p, p.x.testBit j.val && p.z.testBit j.val, ?_⟩
  intro ψ
  funext y
  have he : 2 ^ j.val < 2 ^ q := Nat.pow_lt_pow_right (by decide) j.isLt
  have hyx : y.val ^^^ 2 ^ j.val < 2 ^ q := Nat.xor_lt_two_pow y.isLt he
  -- Direct pointwise check of H_j P_p H_j ψ at index y by cases on (p.x_j, p.z_j)
  dsimp [hadamard, applyPauli, scaleVec, swapBitXZ]
  have h2eq : DZ8.invSqrt2 * (DZ8.invSqrt2 * DZ8.ofInt 2) = 1 := by
    rw [← DZ8.mul_assoc, DZ8.invSqrt2_mul_invSqrt2]
    apply DZ8.mk_eq; decide
  have hhalf_sum : ∀ a : DZ8, DZ8.invSqrt2 * (DZ8.invSqrt2 * (a + a)) = a := by
    intro a
    have h2 : a + a = DZ8.ofInt 2 * a := by
      have : DZ8.ofInt 2 = 1 + 1 := by
        rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
      rw [this, DZ8.right_distrib, DZ8.one_mul]
    rw [h2, ← DZ8.mul_assoc, ← DZ8.mul_assoc, DZ8.mul_assoc DZ8.invSqrt2 DZ8.invSqrt2,
        h2eq, DZ8.one_mul]
  -- Simplify the four cases of (p.x_j, p.z_j):
  -- (false, false): P_p commutes with H_j
  -- (true, true): H_j Y_j H_j = -Y_j
  -- (true, false): H_j X_j H_j = Z_j
  -- (false, true): H_j Z_j H_j = X_j
  have hfin_eq : ∀ {a b : Nat} (ha : a < 2 ^ q) (hb : b < 2 ^ q), a = b →
      (⟨a, ha⟩ : Fin (2 ^ q)) = ⟨b, hb⟩ := fun _ _ h => Fin.ext h
  cases hpx : p.x.testBit j.val <;> cases hpz : p.z.testBit j.val
  · -- Case (false, false): p.x_j = 0, p.z_j = 0
    simp only [Bool.false_and, DZ8.sign_false, DZ8.one_mul, bne_self_eq_false, Bool.false_eq_true,
               ↓reduceIte]
    have hph_same : pauliPhase p (y.val ^^^ 2 ^ j.val) = pauliPhase p y.val := by
      unfold pauliPhase
      congr 1; congr 1
      rw [Nat.xor_comm y.val (2 ^ j.val), Nat.xor_assoc, parity_and_xor_right,
          parity_and_two_pow j.isLt, hpz, Bool.false_xor]
    have hbit_same : (y.val ^^^ p.x).testBit j.val = y.val.testBit j.val := by
      rw [Nat.testBit_xor, hpx, Bool.xor_false]
    have hbit_flip : ((y.val ^^^ 2 ^ j.val) ^^^ p.x).testBit j.val = !(y.val.testBit j.val) := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx]; simp
    have hidx1 : (⟨(y.val ^^^ 2 ^ j.val) ^^^ p.x, Nat.xor_lt_two_pow hyx p.hx⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm (2 ^ j.val) p.x, ← Nat.xor_assoc])
    have hidx2 : (⟨((y.val ^^^ 2 ^ j.val) ^^^ p.x) ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hyx p.hx) he⟩ : Fin (2 ^ q)) =
        ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm p.x (2 ^ j.val), ← Nat.xor_assoc,
                          Nat.xor_assoc y.val, Nat.xor_self, Nat.xor_zero])
    rw [hph_same, hbit_same, hbit_flip, hidx2, hidx1]
    let s := DZ8.sign (y.val.testBit j.val)
    let ph := pauliPhase p y.val
    let a := ψ ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩
    let b := ψ ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩
    have hns : DZ8.sign (!(y.val.testBit j.val)) = -s := by
      cases hb : y.val.testBit j.val <;> simp [s, hb, DZ8.sign, DZ8.neg_neg]
    rw [hns]
    have hss : s * s = 1 := DZ8.sign_mul_self _
    have hpull : s * (ph * (DZ8.invSqrt2 * (s * a + b))) + ph * (DZ8.invSqrt2 * (-s * b + a)) =
        DZ8.invSqrt2 * (ph * a + ph * a) := by
      have h1 : s * (ph * (DZ8.invSqrt2 * (s * a + b))) = DZ8.invSqrt2 * (ph * a + s * (ph * b)) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2,
            ← DZ8.mul_assoc s DZ8.invSqrt2, DZ8.mul_comm s DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.left_distrib s]
        congr 1
        rw [← DZ8.mul_assoc ph s a, DZ8.mul_comm ph s, DZ8.mul_assoc s ph a,
            ← DZ8.mul_assoc s s, hss, DZ8.one_mul]
      have h2 : ph * (DZ8.invSqrt2 * (-s * b + a)) = DZ8.invSqrt2 * (-(s * (ph * b)) + ph * a) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.neg_mul, DZ8.mul_neg, ← DZ8.mul_assoc ph s b,
            DZ8.mul_comm ph s, DZ8.mul_assoc]
      rw [h1, h2, ← DZ8.left_distrib]
      congr 1
      rw [DZ8.add_assoc, ← DZ8.add_assoc (s * (ph * b)), DZ8.add_neg_cancel, DZ8.zero_add]
    rw [hpull, hhalf_sum]
  · -- Case (false, true): p.x_j = 0, p.z_j = 1 -> H_j Z_j H_j = X_j
    simp only [Bool.false_and, DZ8.sign_false, DZ8.one_mul, bne_iff_ne, ne_eq,
               Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    have hph_neg : pauliPhase p (y.val ^^^ 2 ^ j.val) = -pauliPhase p y.val := by
      unfold pauliPhase
      rw [Nat.xor_comm y.val (2 ^ j.val), Nat.xor_assoc, parity_and_xor_right,
          parity_and_two_pow j.isLt, hpz, DZ8.sign_xor, DZ8.sign_true,
          DZ8.neg_mul, DZ8.one_mul, DZ8.mul_neg]
    have hbit_same : (y.val ^^^ p.x).testBit j.val = y.val.testBit j.val := by
      rw [Nat.testBit_xor, hpx, Bool.xor_false]
    have hbit_flip : ((y.val ^^^ 2 ^ j.val) ^^^ p.x).testBit j.val = !(y.val.testBit j.val) := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx]; simp
    have hidx1 : (⟨(y.val ^^^ 2 ^ j.val) ^^^ p.x, Nat.xor_lt_two_pow hyx p.hx⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm (2 ^ j.val) p.x, ← Nat.xor_assoc])
    have hidx2 : (⟨((y.val ^^^ 2 ^ j.val) ^^^ p.x) ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hyx p.hx) he⟩ : Fin (2 ^ q)) =
        ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm p.x (2 ^ j.val), ← Nat.xor_assoc,
                          Nat.xor_assoc y.val, Nat.xor_self, Nat.xor_zero])
    have hidx_tgt : (⟨y.val ^^^ (p.x ^^^ 2 ^ j.val),
        Nat.xor_lt_two_pow y.isLt (Nat.xor_lt_two_pow p.hx he)⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (Nat.xor_assoc y.val p.x (2 ^ j.val)).symm
    have hph_tgt : pauliPhase ⟨p.x ^^^ 2 ^ j.val, p.z ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow p.hx he, Nat.xor_lt_two_pow p.hz he⟩ y.val =
        DZ8.sign (y.val.testBit j.val) * pauliPhase p y.val := by
      unfold pauliPhase
      dsimp
      have hpop : popcount q ((p.x ^^^ 2 ^ j.val) &&& (p.z ^^^ 2 ^ j.val)) =
          popcount q (p.x &&& p.z) := by
        apply popcount_congr
        intro k _
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_and]
        by_cases hjk : j.val = k
        · subst hjk; simp [hpx, hpz]
        · simp [hjk]
      rw [hpop]
      have hpar : parity q ((p.z ^^^ 2 ^ j.val) &&& (y.val ^^^ (p.x ^^^ 2 ^ j.val))) =
          (parity q (p.z &&& (y.val ^^^ p.x)) ^^ y.val.testBit j.val) := by
        rw [parity_and_xor_left, parity_and_xor_right, parity_and_xor_right,
            parity_and_two_pow j.isLt, Nat.and_comm (2 ^ j.val), parity_and_two_pow j.isLt,
            Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx, hpz]
        rw [parity_and_xor_right]
        cases parity q (p.z &&& y.val) <;> cases parity q (p.z &&& p.x) <;>
          cases y.val.testBit j.val <;> simp
      rw [hpar, DZ8.sign_xor]; ac_rfl
    rw [hph_neg, hbit_same, hbit_flip, hidx2, hidx1, hidx_tgt, hph_tgt]
    let s := DZ8.sign (y.val.testBit j.val)
    let ph := pauliPhase p y.val
    let a := ψ ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩
    let b := ψ ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩
    have hns : DZ8.sign (!(y.val.testBit j.val)) = -s := by
      cases hb : y.val.testBit j.val <;> simp [s, hb, DZ8.sign, DZ8.neg_neg]
    rw [hns]
    have hss : s * s = 1 := DZ8.sign_mul_self _
    have hpull : s * (ph * (DZ8.invSqrt2 * (s * a + b))) + (-ph) * (DZ8.invSqrt2 * (-s * b + a)) =
        DZ8.invSqrt2 * (s * ph * b + s * ph * b) := by
      have h1 : s * (ph * (DZ8.invSqrt2 * (s * a + b))) = DZ8.invSqrt2 * (ph * a + s * ph * b) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2,
            ← DZ8.mul_assoc s DZ8.invSqrt2, DZ8.mul_comm s DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.left_distrib s, ← DZ8.mul_assoc s ph b]
        congr 1
        rw [← DZ8.mul_assoc ph s a, DZ8.mul_comm ph s, DZ8.mul_assoc s ph a,
            ← DZ8.mul_assoc s s, hss, DZ8.one_mul]
      have h2 : (-ph) * (DZ8.invSqrt2 * (-s * b + a)) = DZ8.invSqrt2 * (s * ph * b + -(ph * a)) := by
        rw [DZ8.neg_mul, ← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2,
            DZ8.mul_assoc DZ8.invSqrt2, ← DZ8.mul_neg]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.neg_add, DZ8.neg_mul, DZ8.mul_neg, DZ8.neg_neg,
            ← DZ8.mul_assoc ph s b, DZ8.mul_comm ph s]
      rw [h1, h2, ← DZ8.left_distrib]
      congr 1
      rw [DZ8.add_comm (ph * a) (s * ph * b), DZ8.add_assoc (s * ph * b),
          DZ8.add_comm (ph * a) (s * ph * b + -(ph * a)), DZ8.add_assoc,
          DZ8.neg_add_cancel, DZ8.add_zero]
    rw [hpull, hhalf_sum]
  · -- Case (true, false): p.x_j = 1, p.z_j = 0 -> H_j X_j H_j = Z_j
    simp only [Bool.and_false, DZ8.sign_false, DZ8.one_mul, bne_iff_ne, ne_eq,
               Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
    have hph_same : pauliPhase p (y.val ^^^ 2 ^ j.val) = pauliPhase p y.val := by
      unfold pauliPhase
      congr 1; congr 1
      rw [Nat.xor_comm y.val (2 ^ j.val), Nat.xor_assoc, parity_and_xor_right,
          parity_and_two_pow j.isLt, hpz, Bool.false_xor]
    have hbit_flip1 : (y.val ^^^ p.x).testBit j.val = !(y.val.testBit j.val) := by
      rw [Nat.testBit_xor, hpx]; cases y.val.testBit j.val <;> rfl
    have hbit_same2 : ((y.val ^^^ 2 ^ j.val) ^^^ p.x).testBit j.val = y.val.testBit j.val := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx]
      cases y.val.testBit j.val <;> simp
    have hidx1 : (⟨(y.val ^^^ 2 ^ j.val) ^^^ p.x, Nat.xor_lt_two_pow hyx p.hx⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm (2 ^ j.val) p.x, ← Nat.xor_assoc])
    have hidx2 : (⟨((y.val ^^^ 2 ^ j.val) ^^^ p.x) ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hyx p.hx) he⟩ : Fin (2 ^ q)) =
        ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm p.x (2 ^ j.val), ← Nat.xor_assoc,
                          Nat.xor_assoc y.val, Nat.xor_self, Nat.xor_zero])
    have hidx_tgt : (⟨y.val ^^^ (p.x ^^^ 2 ^ j.val),
        Nat.xor_lt_two_pow y.isLt (Nat.xor_lt_two_pow p.hx he)⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (Nat.xor_assoc y.val p.x (2 ^ j.val)).symm
    have hph_tgt : pauliPhase ⟨p.x ^^^ 2 ^ j.val, p.z ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow p.hx he, Nat.xor_lt_two_pow p.hz he⟩ y.val =
        DZ8.sign (y.val.testBit j.val) * pauliPhase p y.val := by
      unfold pauliPhase
      dsimp
      have hpop : popcount q ((p.x ^^^ 2 ^ j.val) &&& (p.z ^^^ 2 ^ j.val)) =
          popcount q (p.x &&& p.z) := by
        apply popcount_congr
        intro k _
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_and]
        by_cases hjk : j.val = k
        · subst hjk; simp [hpx, hpz]
        · simp [hjk]
      rw [hpop]
      have hpar : parity q ((p.z ^^^ 2 ^ j.val) &&& (y.val ^^^ (p.x ^^^ 2 ^ j.val))) =
          (parity q (p.z &&& (y.val ^^^ p.x)) ^^ y.val.testBit j.val) := by
        rw [parity_and_xor_left, parity_and_xor_right, parity_and_xor_right,
            parity_and_two_pow j.isLt, Nat.and_comm (2 ^ j.val), parity_and_two_pow j.isLt,
            Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx, hpz]
        rw [parity_and_xor_right]
        cases parity q (p.z &&& y.val) <;> cases parity q (p.z &&& p.x) <;>
          cases y.val.testBit j.val <;> simp
      rw [hpar, DZ8.sign_xor]; ac_rfl
    rw [hph_same, hbit_flip1, hbit_same2, hidx2, hidx1, hidx_tgt, hph_tgt]
    let s := DZ8.sign (y.val.testBit j.val)
    let ph := pauliPhase p y.val
    let a := ψ ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩
    let b := ψ ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩
    have hns : DZ8.sign (!(y.val.testBit j.val)) = -s := by
      cases hb : y.val.testBit j.val <;> simp [s, hb, DZ8.sign, DZ8.neg_neg]
    rw [hns]
    have hss : s * s = 1 := DZ8.sign_mul_self _
    have hpull : s * (ph * (DZ8.invSqrt2 * (-s * a + b))) + ph * (DZ8.invSqrt2 * (s * b + a)) =
        DZ8.invSqrt2 * (s * ph * b + s * ph * b) := by
      have h1 : s * (ph * (DZ8.invSqrt2 * (-s * a + b))) = DZ8.invSqrt2 * (-(ph * a) + s * ph * b) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2,
            ← DZ8.mul_assoc s DZ8.invSqrt2, DZ8.mul_comm s DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.left_distrib s, ← DZ8.mul_assoc s ph b]
        congr 1
        rw [DZ8.neg_mul, DZ8.mul_neg, DZ8.mul_neg, ← DZ8.mul_assoc ph s a, DZ8.mul_comm ph s,
            DZ8.mul_assoc s ph a, ← DZ8.mul_assoc s s, hss, DZ8.one_mul]
      have h2 : ph * (DZ8.invSqrt2 * (s * b + a)) = DZ8.invSqrt2 * (s * ph * b + ph * a) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, ← DZ8.mul_assoc ph s b, DZ8.mul_comm ph s]
      rw [h1, h2, ← DZ8.left_distrib]
      congr 1
      rw [DZ8.add_comm (-(ph * a)) (s * ph * b), DZ8.add_assoc (s * ph * b),
          DZ8.add_comm (-(ph * a)) (s * ph * b + ph * a), DZ8.add_assoc,
          DZ8.add_neg_cancel, DZ8.add_zero]
    rw [hpull, hhalf_sum]
  · -- Case (true, true): p.x_j = 1, p.z_j = 1 -> H_j Y_j H_j = -Y_j
    simp only [Bool.and_self, DZ8.sign_true, DZ8.neg_mul, DZ8.one_mul, bne_self_eq_false,
               Bool.false_eq_true, ↓reduceIte]
    have hph_neg : pauliPhase p (y.val ^^^ 2 ^ j.val) = -pauliPhase p y.val := by
      unfold pauliPhase
      rw [Nat.xor_comm y.val (2 ^ j.val), Nat.xor_assoc, parity_and_xor_right,
          parity_and_two_pow j.isLt, hpz, DZ8.sign_xor, DZ8.sign_true,
          DZ8.neg_mul, DZ8.one_mul, DZ8.mul_neg]
    have hbit_flip1 : (y.val ^^^ p.x).testBit j.val = !(y.val.testBit j.val) := by
      rw [Nat.testBit_xor, hpx]; cases y.val.testBit j.val <;> rfl
    have hbit_same2 : ((y.val ^^^ 2 ^ j.val) ^^^ p.x).testBit j.val = y.val.testBit j.val := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, hpx]
      cases y.val.testBit j.val <;> simp
    have hidx1 : (⟨(y.val ^^^ 2 ^ j.val) ^^^ p.x, Nat.xor_lt_two_pow hyx p.hx⟩ : Fin (2 ^ q)) =
        ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm (2 ^ j.val) p.x, ← Nat.xor_assoc])
    have hidx2 : (⟨((y.val ^^^ 2 ^ j.val) ^^^ p.x) ^^^ 2 ^ j.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hyx p.hx) he⟩ : Fin (2 ^ q)) =
        ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩ :=
      hfin_eq _ _ (by rw [Nat.xor_assoc, Nat.xor_comm p.x (2 ^ j.val), ← Nat.xor_assoc,
                          Nat.xor_assoc y.val, Nat.xor_self, Nat.xor_zero])
    rw [hph_neg, hbit_flip1, hbit_same2, hidx2, hidx1]
    let s := DZ8.sign (y.val.testBit j.val)
    let ph := pauliPhase p y.val
    let a := ψ ⟨y.val ^^^ p.x, Nat.xor_lt_two_pow y.isLt p.hx⟩
    let b := ψ ⟨(y.val ^^^ p.x) ^^^ 2 ^ j.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) he⟩
    have hns : DZ8.sign (!(y.val.testBit j.val)) = -s := by
      cases hb : y.val.testBit j.val <;> simp [s, hb, DZ8.sign, DZ8.neg_neg]
    rw [hns]
    have hss : s * s = 1 := DZ8.sign_mul_self _
    have hpull : s * (ph * (DZ8.invSqrt2 * (-s * a + b))) + (-ph) * (DZ8.invSqrt2 * (s * b + a)) =
        DZ8.invSqrt2 * (-(ph * a) + -(ph * a)) := by
      have h1 : s * (ph * (DZ8.invSqrt2 * (-s * a + b))) = DZ8.invSqrt2 * (-(ph * a) + s * ph * b) := by
        rw [← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2,
            ← DZ8.mul_assoc s DZ8.invSqrt2, DZ8.mul_comm s DZ8.invSqrt2, DZ8.mul_assoc DZ8.invSqrt2]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.left_distrib s, ← DZ8.mul_assoc s ph b]
        congr 1
        rw [DZ8.neg_mul, DZ8.mul_neg, DZ8.mul_neg, ← DZ8.mul_assoc ph s a, DZ8.mul_comm ph s,
            DZ8.mul_assoc s ph a, ← DZ8.mul_assoc s s, hss, DZ8.one_mul]
      have h2 : (-ph) * (DZ8.invSqrt2 * (s * b + a)) = DZ8.invSqrt2 * (-(s * ph * b) + -(ph * a)) := by
        rw [DZ8.neg_mul, ← DZ8.mul_assoc ph DZ8.invSqrt2, DZ8.mul_comm ph DZ8.invSqrt2,
            DZ8.mul_assoc DZ8.invSqrt2, ← DZ8.mul_neg]
        congr 1
        rw [DZ8.left_distrib ph, DZ8.neg_add, ← DZ8.mul_assoc ph s b, DZ8.mul_comm ph s]
      rw [h1, h2, ← DZ8.left_distrib]
      congr 1
      rw [DZ8.add_assoc, ← DZ8.add_assoc (s * ph * b), DZ8.add_neg_cancel, DZ8.zero_add]
    rw [hpull, hhalf_sum]

end Paper2Bounds
