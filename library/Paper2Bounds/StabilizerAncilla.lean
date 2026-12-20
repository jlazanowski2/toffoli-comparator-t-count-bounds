/- Pure stabilizer states, tensor products of states/operators/Pauli labels,
   exact scaling of Pauli expectations with arbitrary clean stabilizer ancillas,
   and clean-ancilla invariance of maximal-denominator witness counts.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.ScheduleTree

namespace Paper2Bounds

/-! ## 1. Pure Stabilizer States -/

/-- Standard textbook definition: a pure q-qubit stabilizer state is the image of |0⟩^{⊗ q}
    under an exact q-qubit Clifford unitary. -/
def IsStabilizerState {q : Nat} (ψ : StateVec q) : Prop :=
  ∃ C : StateVec q → StateVec q, IsCliffordOp C ∧ ψ = C (ketZero q)

theorem isStabilizer_ketZero (q : Nat) : IsStabilizerState (ketZero q) :=
  ⟨fun ψ => ψ, isClifford_id q, rfl⟩

theorem isStabilizer_clifford {q : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U)
    {ψ : StateVec q} (hψ : IsStabilizerState ψ) : IsStabilizerState (U ψ) := by
  obtain ⟨C, hC, rfl⟩ := hψ
  exact ⟨fun φ => U (C φ), isClifford_comp hU hC, rfl⟩

/-- Exact Pauli expectations of |0⟩^{⊗ q}: 1 if p.x = 0, else 0. -/
theorem pauliExp_ketZero (q : Nat) (p : Pauli q) :
    pauliExp (ketZero q) p = if p.x = 0 then 1 else 0 := by
  rw [pauliExp_eq_sum]
  have h0 : 0 < 2 ^ q := Nat.pow_pos (by decide)
  rw [sumRange_single h0]
  · rw [svAt_lt _ h0, Nat.zero_xor, svAt_lt _ p.hx]
    dsimp [ketZero, ketBasis]
    simp only [DZ8.conj_one, DZ8.one_mul]
    by_cases hx : p.x = 0
    · simp only [hx, ↓reduceIte, DZ8.mul_one]
      unfold pauliPhase
      simp [hx, popcount_zero_val, parity_zero_val, DZ8.iPow_zero, DZ8.sign_false, DZ8.one_mul]
    · simp only [hx, ↓reduceIte, DZ8.mul_zero]
  · intro y hy hne
    rw [svAt_lt _ hy]
    dsimp [ketZero, ketBasis]
    simp [hne, DZ8.conj_zero, DZ8.zero_mul]

/-- The standard Z-stabilizer basis [Z_0, Z_1, ..., Z_{q-1}] of |0⟩^{⊗ q}. -/
def zBasis (q : Nat) : List (Pauli q) :=
  (finList q).map Pauli.zLabel

theorem length_zBasis (q : Nat) : (zBasis q).length = q := by
  rw [zBasis, List.length_map, finList_length]

theorem isIsotropic_zBasis (q : Nat) : IsIsotropic (zBasis q) := by
  intro u hu v hv
  rw [zBasis, List.mem_map] at hu hv
  obtain ⟨i, _, rfl⟩ := hu
  obtain ⟨j, _, rfl⟩ := hv
  dsimp [Pauli.symp, Pauli.zLabel]
  simp [parity_zero_val]

/-- Every element of span (zBasis q) has x = 0, and every p with p.x = 0 lies in span (zBasis q). -/
private theorem mem_span_zBasis_prefix (q : Nat) :
    ∀ (k : Nat) (hk : k ≤ q) (p : Pauli q),
      p ∈ span ((finList k).map (fun i => Pauli.zLabel ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) ↔
      p.x = 0 ∧ p.z < 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ p
    simp only [finList, List.map_nil, span, List.mem_singleton, Nat.pow_zero]
    constructor
    · rintro rfl; dsimp [Pauli.zero]; exact ⟨rfl, by decide⟩
    · rintro ⟨hx, hz⟩; exact Pauli.ext hx (by dsimp [Pauli.zero]; omega)
  | succ k ih =>
    intro hk p
    have hkl : k ≤ q := by omega
    have hsplit : (finList (k + 1)).map (fun i => Pauli.zLabel ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
        ((finList k).map (fun i => Pauli.zLabel ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkl⟩)) ++
        [Pauli.zLabel ⟨k, hk⟩] := by
      simp [finList, List.map_append, List.map_map]
    -- Use span_append equivalence: v ∈ span (L ++ [b]) ↔ v ∈ span L ∨ b ^^^ v ∈ span L
    have hspan_snoc : ∀ (L : List (Pauli q)) (b v : Pauli q),
        v ∈ span (L ++ [b]) ↔ v ∈ span L ∨ Pauli.xor b v ∈ span L := by
      intro L b
      induction L with
      | nil =>
        intro v
        rw [List.nil_append, mem_span_cons]
      | cons a t iht =>
        intro v
        simp only [List.cons_append, mem_span_cons, iht v, iht (Pauli.xor a v)]
        have hcomm : Pauli.xor b (Pauli.xor a v) = Pauli.xor a (Pauli.xor b v) := by
          rw [← Pauli.xor_assoc, Pauli.xor_comm b a, Pauli.xor_assoc]
        rw [hcomm]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
    rw [hsplit, hspan_snoc, ih hkl p, ih hkl (Pauli.xor (Pauli.zLabel ⟨k, hk⟩) p)]
    dsimp [Pauli.xor, Pauli.zLabel]
    rw [Nat.zero_xor]
    constructor
    · rintro (⟨hx, hz⟩ | ⟨hx, hz⟩)
      · exact ⟨hx, by rw [Nat.pow_succ]; omega⟩
      · refine ⟨hx, ?_⟩
        have hlt2k : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
        have hlt : 2 ^ k ^^^ p.z < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have := Nat.xor_lt_two_pow hlt2k hlt
        rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    · rintro ⟨hx, hz⟩
      by_cases hlow : p.z < 2 ^ k
      · exact Or.inl ⟨hx, hlow⟩
      · right
        refine ⟨hx, ?_⟩
        have hsub : p.z - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hz; omega
        have heq : p.z = (p.z - 2 ^ k) + 2 ^ k := by omega
        have hxor_eq : 2 ^ k ^^^ p.z = p.z - 2 ^ k := by
          conv => lhs; rw [heq, Nat.xor_comm (2 ^ k)]
          have h0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
          have h := xor_add_pow2_both hsub h0
          rw [Nat.zero_add, Nat.xor_zero] at h
          exact h
        rw [hxor_eq]; exact hsub

theorem mem_span_zBasis_iff (q : Nat) (p : Pauli q) :
    p ∈ span (zBasis q) ↔ p.x = 0 := by
  have h := mem_span_zBasis_prefix q q (Nat.le_refl q) p
  have heq : (finList q).map (fun i : Fin q => Pauli.zLabel ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl q)⟩) =
      zBasis q := by
    unfold zBasis
    apply List.map_congr_left
    intro i _; rfl
  rw [heq] at h
  rw [h]
  exact ⟨fun h1 => h1.1, fun hx => ⟨hx, p.hz⟩⟩

theorem linIndep_zBasis (q : Nat) : LinIndep (zBasis q) := by
  unfold LinIndep
  -- Show every p with p.x = 0 (there are 2^q distinct such p) lies in span (zBasis q) of length 2^q
  let zAll : List (Pauli q) := (finList (2 ^ q)).map fun z =>
    ⟨0, z.val, Nat.pow_pos (by decide), z.isLt⟩
  have hnd : zAll.Nodup :=
    nodup_map_of_inj (fun z₁ z₂ h => Fin.ext (by simpa using congrArg Pauli.z h)) (nodup_finList (2 ^ q))
  have hlen : (span (zBasis q)).length ≤ zAll.length := by
    rw [length_span, length_zBasis, List.length_map, finList_length]
    exact Nat.le_refl _
  have hsub : ∀ p ∈ zAll, p ∈ span (zBasis q) := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨z, _, rfl⟩ := hp
    exact (mem_span_zBasis_iff q _).mpr rfl
  -- Same finite pigeonhole: list of length ≤ |l1| containing Nodup l1 must be Nodup
  have hnodup_of_card : ∀ {l₁ l₂ : List (Pauli q)}, l₁.Nodup →
      (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → l₂.Nodup := by
    intro l₁ l₂ hnd1 hsub1 hle1
    induction l₂ generalizing l₁ with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons]
      by_cases hx_xs : x ∈ xs
      · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
          intro y hy
          have hy' := hsub1 y hy
          simp only [List.mem_cons] at hy'
          rcases hy' with rfl | hy'
          · exact hx_xs
          · exact hy'
        have := length_le_of_nodup_subset hnd1 hsub'
        simp only [List.length_cons] at hle1; omega
      · refine ⟨hx_xs, ?_⟩
        by_cases hx_l1 : x ∈ l₁
        · apply ih (hnd1.erase x)
          · intro y hy
            have hne : y ≠ x := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hy)
            have hy' := hsub1 y (List.mem_of_mem_erase hy)
            simp only [List.mem_cons] at hy'
            exact hy'.resolve_left hne
          · have her : (l₁.erase x).length + 1 = l₁.length := by
              rw [List.length_erase_of_mem hx_l1]
              have hpos := List.length_pos_of_mem hx_l1; omega
            simp only [List.length_cons] at hle1; omega
        · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
            intro y hy
            have hne : y ≠ x := fun h => hx_l1 (h ▸ hy)
            have hy' := hsub1 y hy
            simp only [List.mem_cons] at hy'
            exact hy'.resolve_left hne
          have := length_le_of_nodup_subset hnd1 hsub'
          simp only [List.length_cons] at hle1; omega
  exact hnodup_of_card hnd hsub hlen

/-- Every pure stabilizer state has stabilizer Pauli support AND a duplicate-free list
    of 2^q Pauli labels on which its expectations are ±1. -/
theorem stabilizerState_properties {q : Nat} {ψ : StateVec q} (hψ : IsStabilizerState ψ) :
    HasStabilizerPauliSupport ψ ∧
    ∃ S : List (Pauli q),
      S.Nodup ∧ S.length = 2 ^ q ∧
      ∀ p ∈ S, ∃ b : Bool, pauliExp ψ p = DZ8.sign b := by
  obtain ⟨C, hC, rfl⟩ := hψ
  let φ := cliffordSymp hC
  let φinv := φ.symm
  let B := (zBasis q).map φinv.toFun
  have hBlen : B.length = q := by rw [List.length_map, length_zBasis]
  have hBiso : IsIsotropic B := φinv.isIsotropic_map (isIsotropic_zBasis q)
  have hBind : LinIndep B := φinv.linIndep_map (linIndep_zBasis q)
  constructor
  · refine ⟨B, hBlen, hBiso, hBind, ?_, ?_⟩
    · intro p hp
      rw [pauliExp_clifford hC, pauliExp_ketZero] at hp
      by_cases hx : ((cliffordSymp hC).toFun p).x = 0
      · have hm : φ.toFun p ∈ span (zBasis q) := (mem_span_zBasis_iff q _).mpr hx
        have hsp := φinv.span_map (zBasis q)
        dsimp [B]
        rw [hsp, List.mem_map]
        exact ⟨φ.toFun p, hm, φ.left_inv p⟩
      · simp [hx, DZ8.mul_zero] at hp
    · intro p
      rw [pauliExp_clifford hC, pauliExp_ketZero]
      by_cases hx : ((cliffordSymp hC).toFun p).x = 0
      · simp only [hx, ↓reduceIte, DZ8.mul_one]
        cases cliffordSign hC p
        · exact ⟨1, rfl⟩
        · exact ⟨-1, rfl⟩
      · simp only [hx, ↓reduceIte, DZ8.mul_zero]
        exact ⟨0, rfl⟩
  · refine ⟨span B, hBind, by rw [length_span, hBlen], ?_⟩
    intro p hp
    dsimp [B] at hp
    rw [φinv.span_map, List.mem_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have hux : u.x = 0 := (mem_span_zBasis_iff q u).mp hu
    refine ⟨cliffordSign hC (φinv.toFun u), ?_⟩
    rw [pauliExp_clifford hC]
    have hcancel : φ.toFun (φinv.toFun u) = u := φ.right_inv u
    rw [hcancel, pauliExp_ketZero]
    simp [hux, DZ8.mul_one]

theorem stabilizerState_hasPauliSupport {q : Nat} {ψ : StateVec q} (hψ : IsStabilizerState ψ) :
    HasStabilizerPauliSupport ψ :=
  (stabilizerState_properties hψ).1

/-! ## 2. Tensor Products of States, Operators, and Pauli Labels -/

/-- Bitwise lemmas for index packing idx = x + y * 2^n (x < 2^n, y < 2^a). -/
theorem testBit_pack_low {n x y j : Nat} (_hx : x < 2 ^ n) (hj : j < n) :
    (x + y * 2 ^ n).testBit j = x.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
  have heven : 2 ^ (n - j) % 2 = 0 := by
    rw [show n - j = (n - j - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hdiv : (x + y * 2 ^ n) / 2 ^ j = x / 2 ^ j + y * 2 ^ (n - j) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right x _ hpos]
  rw [hdiv]
  have hmod : (x / 2 ^ j + y * 2 ^ (n - j)) % 2 = (x / 2 ^ j) % 2 := by
    have : (y * 2 ^ (n - j)) % 2 = 0 := by rw [Nat.mul_mod, heven, Nat.mul_zero]
    omega
  simp [hmod]

theorem testBit_pack_high {n x y k : Nat} (hx : x < 2 ^ n) :
    (x + y * 2 ^ n).testBit (n + k) = y.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hdiv : (x + y * 2 ^ n) / 2 ^ (n + k) = y / 2 ^ k := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right x y hpos,
        Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [hdiv]

theorem pack_lt {n a x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ a) :
    x + y * 2 ^ n < 2 ^ (n + a) := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ n)]
  have h1 : y + 1 ≤ 2 ^ a := by omega
  have h2 : (y + 1) * 2 ^ n ≤ 2 ^ a * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h1
  rw [Nat.succ_mul] at h2
  omega

theorem pack_xor {n x₁ x₂ y₁ y₂ : Nat} (hx₁ : x₁ < 2 ^ n) (hx₂ : x₂ < 2 ^ n) :
    (x₁ + y₁ * 2 ^ n) ^^^ (x₂ + y₂ * 2 ^ n) = (x₁ ^^^ x₂) + (y₁ ^^^ y₂) * 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < n
  · rw [testBit_pack_low hx₁ hi, testBit_pack_low hx₂ hi,
        testBit_pack_low (Nat.xor_lt_two_pow hx₁ hx₂) hi, Nat.testBit_xor]
  · have hi_eq : i = n + (i - n) := by omega
    rw [hi_eq, testBit_pack_high hx₁, testBit_pack_high hx₂,
        testBit_pack_high (Nat.xor_lt_two_pow hx₁ hx₂), Nat.testBit_xor]

theorem pack_and {n x₁ x₂ y₁ y₂ : Nat} (hx₁ : x₁ < 2 ^ n) (hx₂ : x₂ < 2 ^ n) :
    (x₁ + y₁ * 2 ^ n) &&& (x₂ + y₂ * 2 ^ n) = (x₁ &&& x₂) + (y₁ &&& y₂) * 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hand_lt : x₁ &&& x₂ < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left hx₁
  by_cases hi : i < n
  · rw [testBit_pack_low hx₁ hi, testBit_pack_low hx₂ hi,
        testBit_pack_low hand_lt hi, Nat.testBit_and]
  · have hi_eq : i = n + (i - n) := by omega
    rw [hi_eq, testBit_pack_high hx₁, testBit_pack_high hx₂,
        testBit_pack_high hand_lt, Nat.testBit_and]

theorem popcount_pack {n a x y : Nat} (hx : x < 2 ^ n) :
    popcount (n + a) (x + y * 2 ^ n) = popcount n x + popcount a y := by
  induction a with
  | zero =>
    simp only [Nat.add_zero, popcount]
    apply popcount_congr
    intro j hj
    exact testBit_pack_low hx hj
  | succ a ih =>
    rw [Nat.add_succ, popcount, popcount, ih, testBit_pack_high hx]
    omega

theorem parity_pack {n a x y : Nat} (hx : x < 2 ^ n) :
    parity (n + a) (x + y * 2 ^ n) = (parity n x ^^ parity a y) := by
  rw [parity_eq_popcount_mod2, parity_eq_popcount_mod2, parity_eq_popcount_mod2,
      popcount_pack hx]
  have h1 : popcount n x % 2 = 0 ∨ popcount n x % 2 = 1 := by omega
  have h2 : popcount a y % 2 = 0 ∨ popcount a y % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

theorem div_pow2_lt {n a x : Nat} (hx : x < 2 ^ (n + a)) : x / 2 ^ n < 2 ^ a := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm, ← Nat.pow_add]
  exact hx

/-- Tensor product of an n-qubit state ψ1 and an a-qubit state ψ2 on n + a qubits
    (low n bits = data register, high a bits = ancilla register). -/
def tensorState {n a : Nat} (ψ₁ : StateVec n) (ψ₂ : StateVec a) : StateVec (n + a) :=
  fun idx =>
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    ψ₁ ⟨idx.val % 2 ^ n, Nat.mod_lt _ hpos⟩ * ψ₂ ⟨idx.val / 2 ^ n, div_pow2_lt idx.isLt⟩

theorem svAt_tensorState_pack {n a : Nat} (ψ₁ : StateVec n) (ψ₂ : StateVec a)
    {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ a) :
    svAt (tensorState ψ₁ ψ₂) (x + y * 2 ^ n) = svAt ψ₁ x * svAt ψ₂ y := by
  have hlt := pack_lt hx hy
  rw [svAt_lt _ hlt, svAt_lt _ hx, svAt_lt _ hy]
  dsimp [tensorState]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hmod : (x + y * 2 ^ n) % 2 ^ n = x := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have hdiv : (x + y * 2 ^ n) / 2 ^ n = y := by
    rw [Nat.add_mul_div_right x y hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
  congr 1
  · congr 1; exact Fin.ext hmod
  · congr 1; exact Fin.ext hdiv

/-- Tensor product of Pauli labels P_{p1} ⊗ P_{p2} on n + a qubits. -/
def tensorPauli {n a : Nat} (p₁ : Pauli n) (p₂ : Pauli a) : Pauli (n + a) :=
  ⟨p₁.x + p₂.x * 2 ^ n, p₁.z + p₂.z * 2 ^ n,
   pack_lt p₁.hx p₂.hx, pack_lt p₁.hz p₂.hz⟩

theorem tensorPauli_inj {n a : Nat} {p₁ q₁ : Pauli n} {p₂ q₂ : Pauli a}
    (h : tensorPauli p₁ p₂ = tensorPauli q₁ q₂) : p₁ = q₁ ∧ p₂ = q₂ := by
  have hx := congrArg Pauli.x h
  have hz := congrArg Pauli.z h
  dsimp [tensorPauli] at hx hz
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hx1 : p₁.x = q₁.x := by
    have := congrArg (· % 2 ^ n) hx
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
         Nat.mod_eq_of_lt p₁.hx, Nat.mod_eq_of_lt q₁.hx] at this
  have hx2 : p₂.x = q₂.x := by
    have := congrArg (· / 2 ^ n) hx
    rwa [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
         Nat.div_eq_of_lt p₁.hx, Nat.div_eq_of_lt q₁.hx, Nat.zero_add, Nat.zero_add] at this
  have hz1 : p₁.z = q₁.z := by
    have := congrArg (· % 2 ^ n) hz
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
         Nat.mod_eq_of_lt p₁.hz, Nat.mod_eq_of_lt q₁.hz] at this
  have hz2 : p₂.z = q₂.z := by
    have := congrArg (· / 2 ^ n) hz
    rwa [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
         Nat.div_eq_of_lt p₁.hz, Nat.div_eq_of_lt q₁.hz, Nat.zero_add, Nat.zero_add] at this
  exact ⟨Pauli.ext hx1 hz1, Pauli.ext hx2 hz2⟩

/-- Exact multiplicativity of Pauli expectations under tensor products:
    ⟨ψ1 ⊗ ψ2 | P_{p1} ⊗ P_{p2} | ψ1 ⊗ ψ2⟩ = ⟨ψ1 | P_{p1} | ψ1⟩ * ⟨ψ2 | P_{p2} | ψ2⟩. -/
theorem pauliExp_tensorState {n a : Nat} (ψ₁ : StateVec n) (ψ₂ : StateVec a)
    (p₁ : Pauli n) (p₂ : Pauli a) :
    pauliExp (tensorState ψ₁ ψ₂) (tensorPauli p₁ p₂) =
    pauliExp ψ₁ p₁ * pauliExp ψ₂ p₂ := by
  rw [pauliExp_eq_sum, pauliExp_eq_sum, pauliExp_eq_sum]
  rw [Nat.pow_add, Nat.mul_comm (2 ^ n), sumRange_mul]
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro y hy
  rw [← sumRange_mul_right]
  apply sumRange_congr
  intro x hx
  have hcomm : y * 2 ^ n + x = x + y * 2 ^ n := Nat.add_comm _ _
  rw [hcomm, svAt_tensorState_pack ψ₁ ψ₂ hx hy]
  dsimp [tensorPauli]
  rw [pack_xor hx p₁.hx,
      svAt_tensorState_pack ψ₁ ψ₂ (Nat.xor_lt_two_pow hx p₁.hx) (Nat.xor_lt_two_pow hy p₂.hx)]
  -- Factor pauliPhase
  have hph : pauliPhase (tensorPauli p₁ p₂) (x + y * 2 ^ n) =
      pauliPhase p₁ x * pauliPhase p₂ y := by
    unfold pauliPhase
    dsimp [tensorPauli]
    rw [pack_and p₁.hx p₁.hz, popcount_pack (Nat.lt_of_le_of_lt Nat.and_le_left p₁.hx),
        DZ8.iPow_add]
    rw [pack_xor hx p₁.hx, pack_and p₁.hz (Nat.xor_lt_two_pow hx p₁.hx),
        parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left p₁.hz), DZ8.sign_xor]
    ac_rfl
  dsimp [tensorPauli] at hph
  rw [hph, DZ8.conj_mul]
  ac_rfl

/-- Applying Hadamard on a data qubit j < n of an (n + a)-qubit tensor product acts only
    on the data register. -/
theorem hadamard_tensorState_low {n a : Nat} (j : Fin n) (ψ₁ : StateVec n) (ψ₂ : StateVec a) :
    hadamard ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n a)⟩ (tensorState ψ₁ ψ₂) =
    tensorState (hadamard j ψ₁) ψ₂ := by
  funext idx
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let x := idx.val % 2 ^ n
  let y := idx.val / 2 ^ n
  have hx : x < 2 ^ n := Nat.mod_lt _ hpos
  have hy : y < 2 ^ a := div_pow2_lt idx.isLt
  have hidx_eq : idx.val = x + y * 2 ^ n := by
    have := Nat.div_add_mod idx.val (2 ^ n)
    rw [Nat.mul_comm] at this
    dsimp [x, y]
    omega
  have he : 2 ^ j.val < 2 ^ n := Nat.pow_lt_pow_right (by decide) j.isLt
  have hbit : idx.val.testBit j.val = x.testBit j.val := by
    rw [hidx_eq]; exact testBit_pack_low hx j.isLt
  have hxor_eq : idx.val ^^^ 2 ^ j.val = (x ^^^ 2 ^ j.val) + y * 2 ^ n := by
    rw [hidx_eq]
    have h0 : 2 ^ j.val = 2 ^ j.val + 0 * 2 ^ n := by omega
    conv => lhs; arg 2; rw [h0]
    rw [pack_xor hx he, Nat.xor_zero]
  dsimp [hadamard]
  rw [hbit]
  -- Evaluate tensorState at idx and at idx ^^^ 2^j via svAt_tensorState_pack
  have h1 : tensorState ψ₁ ψ₂ idx = ψ₁ ⟨x, hx⟩ * ψ₂ ⟨y, hy⟩ := by
    have := svAt_tensorState_pack ψ₁ ψ₂ hx hy
    rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hx, svAt_lt _ hy] at this
    exact this
  have h2 : tensorState ψ₁ ψ₂ ⟨idx.val ^^^ 2 ^ j.val,
      Nat.xor_lt_two_pow idx.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n a)))⟩ =
      ψ₁ ⟨x ^^^ 2 ^ j.val, Nat.xor_lt_two_pow hx he⟩ * ψ₂ ⟨y, hy⟩ := by
    have hx' : x ^^^ 2 ^ j.val < 2 ^ n := Nat.xor_lt_two_pow hx he
    have he_all : 2 ^ j.val < 2 ^ (n + a) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n a))
    have := svAt_tensorState_pack ψ₁ ψ₂ hx' hy
    rw [← hxor_eq, svAt_lt _ (Nat.xor_lt_two_pow idx.isLt he_all), svAt_lt _ hx', svAt_lt _ hy] at this
    exact this
  have h3 : tensorState (hadamard j ψ₁) ψ₂ idx =
      (DZ8.invSqrt2 * (DZ8.sign (x.testBit j.val) * ψ₁ ⟨x, hx⟩ +
        ψ₁ ⟨x ^^^ 2 ^ j.val, Nat.xor_lt_two_pow hx he⟩)) * ψ₂ ⟨y, hy⟩ := by
    have := svAt_tensorState_pack (hadamard j ψ₁) ψ₂ hx hy
    rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hx, svAt_lt _ hy] at this
    exact this
  rw [h1, h2, h3]
  rw [DZ8.mul_assoc, DZ8.right_distrib, DZ8.left_distrib, DZ8.left_distrib]
  ac_rfl

/-! ## 3. Tensor Product of Stabilizer States Is a Stabilizer State -/

/-- Exact Pauli support of ketZero (n + a) = tensorState (ketZero n) (ketZero a). -/
theorem tensorState_ketZero (n a : Nat) :
    tensorState (ketZero n) (ketZero a) = ketZero (n + a) := by
  funext idx
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  dsimp [tensorState, ketZero, ketBasis]
  by_cases h0 : idx.val = 0
  · simp [h0, DZ8.one_mul]
  · have hnot : ¬ (idx.val % 2 ^ n = 0 ∧ idx.val / 2 ^ n = 0) := by
      rintro ⟨hm, hd⟩
      have hdiv := Nat.div_add_mod idx.val (2 ^ n)
      rw [hm, hd, Nat.mul_zero, Nat.add_zero] at hdiv
      exact h0 hdiv.symm
    by_cases hm : idx.val % 2 ^ n = 0
    · have hd : idx.val / 2 ^ n ≠ 0 := fun h => hnot ⟨hm, h⟩
      simp [h0, hm, hd, DZ8.mul_zero]
    · simp [h0, hm, DZ8.zero_mul]

/-- Every tensor product of two states with stabilizer Pauli support has stabilizer Pauli support. -/
theorem hasStabilizerPauliSupport_tensor {n a : Nat} {ψ₁ : StateVec n} {ψ₂ : StateVec a}
    (h₁ : HasStabilizerPauliSupport ψ₁) (h₂ : HasStabilizerPauliSupport ψ₂) :
    HasStabilizerPauliSupport (tensorState ψ₁ ψ₂) := by
  obtain ⟨B₁, hlen₁, hiso₁, hind₁, hsupp₁, hint₁⟩ := h₁
  obtain ⟨B₂, hlen₂, hiso₂, hind₂, hsupp₂, hint₂⟩ := h₂
  let embL : Pauli n → Pauli (n + a) := fun p => tensorPauli p (Pauli.zero a)
  let embR : Pauli a → Pauli (n + a) := fun q => tensorPauli (Pauli.zero n) q
  let B := B₁.map embL ++ B₂.map embR
  -- Split any p : Pauli (n + a) into (pL, pR) with tensorPauli pL pR = p
  have hsplitP : ∀ p : Pauli (n + a), ∃ (p₁ : Pauli n) (p₂ : Pauli a), p = tensorPauli p₁ p₂ := by
    intro p
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    refine ⟨⟨p.x % 2 ^ n, p.z % 2 ^ n, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩,
            ⟨p.x / 2 ^ n, p.z / 2 ^ n, div_pow2_lt p.hx, div_pow2_lt p.hz⟩, ?_⟩
    apply Pauli.ext
    · dsimp [tensorPauli]; have := Nat.div_add_mod p.x (2 ^ n); rw [Nat.mul_comm] at this; omega
    · dsimp [tensorPauli]; have := Nat.div_add_mod p.z (2 ^ n); rw [Nat.mul_comm] at this; omega
  have hsymp_tensor : ∀ (p₁ q₁ : Pauli n) (p₂ q₂ : Pauli a),
      Pauli.symp (tensorPauli p₁ p₂) (tensorPauli q₁ q₂) =
      (Pauli.symp p₁ q₁ ^^ Pauli.symp p₂ q₂) := by
    intro p₁ q₁ p₂ q₂
    unfold Pauli.symp tensorPauli
    dsimp
    rw [pack_and p₁.hx q₁.hz, pack_and p₁.hz q₁.hx,
        parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left p₁.hx),
        parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left p₁.hz)]
    cases parity n (p₁.x &&& q₁.z) <;> cases parity a (p₂.x &&& q₂.z) <;>
      cases parity n (p₁.z &&& q₁.x) <;> cases parity a (p₂.z &&& q₂.x) <;> rfl
  have hxor_tensor : ∀ (p₁ q₁ : Pauli n) (p₂ q₂ : Pauli a),
      Pauli.xor (tensorPauli p₁ p₂) (tensorPauli q₁ q₂) =
      tensorPauli (Pauli.xor p₁ q₁) (Pauli.xor p₂ q₂) := by
    intro p₁ q₁ p₂ q₂
    apply Pauli.ext <;> dsimp [Pauli.xor, tensorPauli]
    · exact pack_xor p₁.hx q₁.hx
    · exact pack_xor p₁.hz q₁.hz
  have hspan_embL : ∀ (L : List (Pauli n)), span (L.map embL) = (span L).map embL := by
    intro L
    induction L with
    | nil => simp [span, embL, tensorPauli, Pauli.zero]
    | cons b bs ih =>
      simp only [List.map_cons, span, ih, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u _
      dsimp [embL]
      rw [hxor_tensor, Pauli.xor_zero]
  have hspan_embR : ∀ (L : List (Pauli a)), span (L.map embR) = (span L).map embR := by
    intro L
    induction L with
    | nil => simp [span, embR, tensorPauli, Pauli.zero]
    | cons b bs ih =>
      simp only [List.map_cons, span, ih, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u _
      dsimp [embR]
      rw [hxor_tensor, Pauli.xor_zero]
  have hspan_append : ∀ (L₁ L₂ : List (Pauli (n + a))) (v : Pauli (n + a)),
      v ∈ span (L₁ ++ L₂) ↔ ∃ u ∈ span L₁, ∃ w ∈ span L₂, v = Pauli.xor u w := by
    intro L₁ L₂
    induction L₁ with
    | nil =>
      intro v
      simp only [List.nil_append, span, List.mem_singleton]
      constructor
      · intro hv; exact ⟨Pauli.zero _, rfl, v, hv, (Pauli.zero_xor v).symm⟩
      · rintro ⟨_, rfl, w, hw, rfl⟩; rwa [Pauli.zero_xor]
    | cons x xs ih =>
      intro v
      simp only [List.cons_append, mem_span_cons, ih v, ih (Pauli.xor x v)]
      constructor
      · rintro (⟨u, hu, w, hw, rfl⟩ | ⟨u, hu, w, hw, heq⟩)
        · exact ⟨u, Or.inl hu, w, hw, rfl⟩
        · refine ⟨Pauli.xor x u, Or.inr (by rwa [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]),
                  w, hw, ?_⟩
          have := congrArg (Pauli.xor x) heq
          rwa [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor, ← Pauli.xor_assoc] at this
      · rintro ⟨u, hu | hu, w, hw, rfl⟩
        · exact Or.inl ⟨u, hu, w, hw, rfl⟩
        · right
          refine ⟨Pauli.xor x u, hu, w, hw, ?_⟩
          rw [← Pauli.xor_assoc]
  have hmem_span_B : ∀ (p₁ : Pauli n) (p₂ : Pauli a),
      tensorPauli p₁ p₂ ∈ span B ↔ p₁ ∈ span B₁ ∧ p₂ ∈ span B₂ := by
    intro p₁ p₂
    dsimp [B]
    rw [hspan_append, hspan_embL, hspan_embR]
    constructor
    · rintro ⟨u, hu, w, hw, heq⟩
      rw [List.mem_map] at hu hw
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨w', hw', rfl⟩ := hw
      dsimp [embL, embR] at heq
      rw [hxor_tensor, Pauli.xor_zero, Pauli.zero_xor] at heq
      obtain ⟨rfl, rfl⟩ := tensorPauli_inj heq
      exact ⟨hu', hw'⟩
    · rintro ⟨h1, h2⟩
      refine ⟨embL p₁, List.mem_map.mpr ⟨p₁, h1, rfl⟩,
              embR p₂, List.mem_map.mpr ⟨p₂, h2, rfl⟩, ?_⟩
      dsimp [embL, embR]
      rw [hxor_tensor, Pauli.xor_zero, Pauli.zero_xor]
  refine ⟨B, by simp [B, hlen₁, hlen₂], ?_, ?_, ?_, ?_⟩
  · -- IsIsotropic B
    intro u hu v hv
    dsimp [B] at hu hv
    rw [List.mem_append, List.mem_map, List.mem_map] at hu hv
    rcases hu with ⟨u₁, hu₁, rfl⟩ | ⟨u₂, hu₂, rfl⟩ <;>
      rcases hv with ⟨v₁, hv₁, rfl⟩ | ⟨v₂, hv₂, rfl⟩
    · dsimp [embL]; rw [hsymp_tensor, hiso₁ u₁ hu₁ v₁ hv₁, Pauli.symp_zero_left]; rfl
    · dsimp [embL, embR]; rw [hsymp_tensor, Pauli.symp_zero_right, Pauli.symp_zero_left]; rfl
    · dsimp [embL, embR]; rw [hsymp_tensor, Pauli.symp_zero_left, Pauli.symp_zero_right]; rfl
    · dsimp [embR]; rw [hsymp_tensor, Pauli.symp_zero_left, hiso₂ u₂ hu₂ v₂ hv₂]; rfl
  · -- LinIndep B via counting distinct elements in (span B1) × (span B2)
    unfold LinIndep
    let prodList : List (Pauli (n + a)) :=
      (span B₁).flatMap fun p₁ => (span B₂).map fun p₂ => tensorPauli p₁ p₂
    have hnd_prod : prodList.Nodup := by
      have hgen : ∀ (L : List (Pauli n)), L.Nodup →
          (L.flatMap fun p₁ => (span B₂).map fun p₂ => tensorPauli p₁ p₂).Nodup := by
        intro L hL
        induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.nodup_cons] at hL
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_of_inj (fun _ _ h => (tensorPauli_inj h).2) hind₂, ih hL.2, ?_⟩
          intro u hu v hv heq
          subst heq
          rw [List.mem_map] at hu
          rw [List.mem_flatMap] at hv
          obtain ⟨p₂, _, rfl⟩ := hu
          obtain ⟨x', hx', hv'⟩ := hv
          rw [List.mem_map] at hv'
          obtain ⟨q₂, _, hEq⟩ := hv'
          exact hL.1 ((tensorPauli_inj hEq).1 ▸ hx')
      exact hgen (span B₁) hind₁
    have hlen_prod : prodList.length = 2 ^ (n + a) := by
      have hflat : ∀ (L : List (Pauli n)),
          (L.flatMap fun p₁ => (span B₂).map fun p₂ => tensorPauli p₁ p₂).length =
          L.length * (span B₂).length := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                     ih, Nat.succ_mul]
          omega
      dsimp [prodList]
      rw [hflat, length_span, length_span, hlen₁, hlen₂, Nat.pow_add]
    have hsub : ∀ p ∈ prodList, p ∈ span B := by
      intro p hp
      dsimp [prodList] at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨p₁, hp₁, hp'⟩ := hp
      rw [List.mem_map] at hp'
      obtain ⟨p₂, hp₂, rfl⟩ := hp'
      exact (hmem_span_B p₁ p₂).mpr ⟨hp₁, hp₂⟩
    have hle : (span B).length ≤ prodList.length := by
      rw [length_span, hlen_prod]
      simp [B, hlen₁, hlen₂]
    -- Finite pigeonhole: list of length ≤ |l1| containing Nodup l1 is Nodup
    have hnodup_of_card : ∀ {l₁ l₂ : List (Pauli (n + a))}, l₁.Nodup →
        (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → l₂.Nodup := by
      intro l₁ l₂ hnd1 hsub1 hle1
      induction l₂ generalizing l₁ with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons]
        by_cases hx_xs : x ∈ xs
        · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
            intro y hy
            have hy' := hsub1 y hy
            simp only [List.mem_cons] at hy'
            rcases hy' with rfl | hy'
            · exact hx_xs
            · exact hy'
          have := length_le_of_nodup_subset hnd1 hsub'
          simp only [List.length_cons] at hle1; omega
        · refine ⟨hx_xs, ?_⟩
          by_cases hx_l1 : x ∈ l₁
          · apply ih (hnd1.erase x)
            · intro y hy
              have hne : y ≠ x := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hy)
              have hy' := hsub1 y (List.mem_of_mem_erase hy)
              simp only [List.mem_cons] at hy'
              exact hy'.resolve_left hne
            · have her : (l₁.erase x).length + 1 = l₁.length := by
                rw [List.length_erase_of_mem hx_l1]
                have hpos := List.length_pos_of_mem hx_l1; omega
              simp only [List.length_cons] at hle1; omega
          · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
              intro y hy
              have hne : y ≠ x := fun h => hx_l1 (h ▸ hy)
              have hy' := hsub1 y hy
              simp only [List.mem_cons] at hy'
              exact hy'.resolve_left hne
            have := length_le_of_nodup_subset hnd1 hsub'
            simp only [List.length_cons] at hle1; omega
    exact hnodup_of_card hnd_prod hsub hle
  · -- Support containment
    intro p hp
    obtain ⟨p₁, p₂, rfl⟩ := hsplitP p
    rw [pauliExp_tensorState] at hp
    have h1 : pauliExp ψ₁ p₁ ≠ 0 := fun h => hp (by rw [h, DZ8.zero_mul])
    have h2 : pauliExp ψ₂ p₂ ≠ 0 := fun h => hp (by rw [h, DZ8.mul_zero])
    exact (hmem_span_B p₁ p₂).mpr ⟨hsupp₁ p₁ h1, hsupp₂ p₂ h2⟩
  · -- Integer-valued Pauli expectations
    intro p
    obtain ⟨p₁, p₂, rfl⟩ := hsplitP p
    rw [pauliExp_tensorState]
    obtain ⟨z₁, hz₁⟩ := hint₁ p₁
    obtain ⟨z₂, hz₂⟩ := hint₂ p₂
    exact ⟨z₁ * z₂, by rw [hz₁, hz₂, DZ8.ofInt_mul]⟩

/-! ## 4. Clean Stabilizer Ancilla Invariance of Maximal-Denominator Witnesses -/

/-- Tensoring a data state ψ with ANY pure a-qubit stabilizer ancilla φ_anc multiplies
    any duplicate-free witness list W of labels satisfying DenomGePow2 d by exactly 2^a. -/
theorem clean_ancilla_witness_lift {n a d : Nat}
    {ψ : StateVec n} {φ_anc : StateVec a} (hanc : IsStabilizerState φ_anc)
    (W₁ : List (Pauli n)) (hnd₁ : W₁.Nodup)
    (hw₁ : ∀ p ∈ W₁, DZ8.DenomGePow2 d (pauliExp ψ p)) :
    ∃ W : List (Pauli (n + a)),
      W.Nodup ∧
      W.length = W₁.length * 2 ^ a ∧
      ∀ p ∈ W, DZ8.DenomGePow2 d (pauliExp (tensorState ψ φ_anc) p) := by
  obtain ⟨_, S, hSnd, hSlen, hSsign⟩ := stabilizerState_properties hanc
  let W : List (Pauli (n + a)) := W₁.flatMap fun p₁ => S.map fun p₂ => tensorPauli p₁ p₂
  have hWnd : W.Nodup := by
    have hgen : ∀ (L : List (Pauli n)), L.Nodup →
        (L.flatMap fun p₁ => S.map fun p₂ => tensorPauli p₁ p₂).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun _ _ h => (tensorPauli_inj h).2) hSnd, ih hL.2, ?_⟩
        intro u hu v hv heq
        subst heq
        rw [List.mem_map] at hu
        rw [List.mem_flatMap] at hv
        obtain ⟨p₂, _, rfl⟩ := hu
        obtain ⟨x', hx', hv'⟩ := hv
        rw [List.mem_map] at hv'
        obtain ⟨q₂, _, hEq⟩ := hv'
        exact hL.1 ((tensorPauli_inj hEq).1 ▸ hx')
    exact hgen W₁ hnd₁
  have hWlen : W.length = W₁.length * 2 ^ a := by
    have hflat : ∀ (L : List (Pauli n)),
        (L.flatMap fun p₁ => S.map fun p₂ => tensorPauli p₁ p₂).length = L.length * S.length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                   ih, Nat.succ_mul]
        omega
    dsimp [W]
    rw [hflat, hSlen]
  refine ⟨W, hWnd, hWlen, ?_⟩
  intro p hp
  dsimp [W] at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨p₁, hp₁, hp'⟩ := hp
  rw [List.mem_map] at hp'
  obtain ⟨p₂, hp₂, rfl⟩ := hp'
  rw [pauliExp_tensorState]
  obtain ⟨b, hb⟩ := hSsign p₂ hp₂
  rw [hb, DZ8.mul_comm]
  exact (DZ8.denomGe_sign_iff d b (pauliExp ψ p₁)).mpr (hw₁ p₁ hp₁)

end Paper2Bounds
