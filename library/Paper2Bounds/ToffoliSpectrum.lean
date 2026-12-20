/- Exact Pauli spectrum of the n-qubit multi-controlled Z resource state |J_n⟩
   for all n ≥ 3, exact multiplicity count L_{≥ n-2}(|J_n⟩) = (2^n - 1) * 2^(n-1),
   exact physical definition of the n-qubit multi-controlled Toffoli unitary C^{n-1} X,
   and exact 1-call Clifford reduction from gate synthesis to preparing |J_n⟩.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.StabilizerAncilla

namespace Paper2Bounds

/-! ## 1. The Multi-Controlled Z Resource State |J_n⟩ -/

/-- Exact n-qubit resource state |J_n⟩ = C^{n-1} Z |+⟩^{⊗ n}
    = 2^{-n/2} ∑_{x < 2^n} (-1)^{δ_{x, 2^n - 1}} |x⟩. -/
def stateJn (n : Nat) : StateVec n :=
  fun x => DZ8.sign (x.val == 2 ^ n - 1) * DZ8.invSqrt2 ^ n

theorem svAt_stateJn {n x : Nat} (hx : x < 2 ^ n) :
    svAt (stateJn n) x = DZ8.sign (x == 2 ^ n - 1) * DZ8.invSqrt2 ^ n := by
  rw [svAt_lt _ hx]; rfl

/-- Standard Walsh character sum: ∑_{y < 2^n} (-1)^{z · y} = 2^n if z = 0 else 0. -/
theorem sumRange_walsh {n z : Nat} (hz : z < 2 ^ n) :
    sumRange (2 ^ n) (fun y => DZ8.sign (parity n (z &&& y))) =
      if z = 0 then DZ8.ofInt ((2 ^ n : Nat) : Int) else 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte]
    have h1 : sumRange (2 ^ n) (fun y => DZ8.sign (parity n (0 &&& y))) =
        sumRange (2 ^ n) (fun _ => (1 : DZ8)) :=
      sumRange_congr (fun y _ => by rw [Nat.zero_and, parity_zero_val, DZ8.sign_false])
    rw [h1, sumRange_const, DZ8.mul_one]
  · simp only [hz0, ↓reduceIte]
    obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero hz hz0
    have he : 2 ^ j.val < 2 ^ n := Nat.pow_lt_pow_right (by decide) j.isLt
    apply sumRange_xor_neg he
    intro y _
    rw [parity_and_xor_right, parity_and_two_pow j.isLt, hj, DZ8.sign_xor, DZ8.sign_true,
        DZ8.mul_neg, DZ8.mul_one]

/-- Helper: i^(2*m) = (-1)^(m % 2). -/
theorem iPow_two_mul (m : Nat) : DZ8.iPow (2 * m) = DZ8.sign (m % 2 == 1) := by
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h
  · have h4 : (2 * m) % 4 = 0 := by omega
    simp [DZ8.iPow, h4, h, DZ8.sign]
  · have h4 : (2 * m) % 4 = 2 := by omega
    simp [DZ8.iPow, h4, h, DZ8.sign]

/-- Exact Pauli expectation of |J_n⟩ on every label p with p.x ≠ 0 and even overlap p.x · p.z = 0:
    - If p.z = 0: (2^(n-2) - 1) / 2^(n-2) = 1 - 2^(2-n).
    - If p.z ≠ 0: ± 1 / 2^(n-2) = ± 2^(2-n).
    In particular, for every n ≥ 3, all such labels satisfy DenomGePow2 (n - 2). -/
theorem pauliExp_stateJn_denom {n : Nat} (hn : 3 ≤ n) (p : Pauli n)
    (hxne : p.x ≠ 0) (heven : parity n (p.x &&& p.z) = false) :
    DZ8.DenomGePow2 (n - 2) (pauliExp (stateJn n) p) := by
  have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let allOnes := 2 ^ n - 1
  have hall_lt : allOnes < 2 ^ n := by omega
  have hshift_lt : allOnes ^^^ p.x < 2 ^ n := Nat.xor_lt_two_pow hall_lt p.hx
  have hdistinct : allOnes ≠ allOnes ^^^ p.x := by
    intro heq
    have := congrArg (allOnes ^^^ ·) heq
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact hxne this.symm
  -- Step 1: Simplify pauliExp (stateJn n) p using exact perturbation at allOnes and allOnes ^^^ p.x
  have hhalf_n : DZ8.invSqrt2 ^ n * DZ8.invSqrt2 ^ n = DZ8.half ^ n := by
    rw [← DZ8.pow_add, ← Nat.two_mul, DZ8.invSqrt2_pow_even, DZ8.half_pow]
  let ip := DZ8.iPow (popcount n (p.x &&& p.z))
  have hexp : pauliExp (stateJn n) p =
      ip * DZ8.half ^ n *
      ((if p.z = 0 then DZ8.ofInt ((2 ^ n : Nat) : Int) else 0) +
       (-(DZ8.ofInt 4 * DZ8.sign (parity n (p.z &&& allOnes))))) := by
    rw [pauliExp_eq_sum]
    have hterm : ∀ y, y < 2 ^ n →
        DZ8.conj (svAt (stateJn n) y) * (pauliPhase p y * svAt (stateJn n) (y ^^^ p.x)) =
        ip * DZ8.half ^ n *
        (DZ8.sign (parity n (p.z &&& (y ^^^ p.x))) +
         ((if y = allOnes then -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) else 0) +
          (if y = allOnes ^^^ p.x then -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) else 0))) := by
      intro y hy
      have hyx : y ^^^ p.x < 2 ^ n := Nat.xor_lt_two_pow hy p.hx
      rw [svAt_stateJn hy, svAt_stateJn hyx]
      rw [DZ8.conj_mul, DZ8.conj_sign, DZ8.conj_pow, DZ8.conj_invSqrt2]
      unfold pauliPhase
      have hfactor :
          DZ8.sign (y == allOnes) * DZ8.invSqrt2 ^ n *
            (ip * DZ8.sign (parity n (p.z &&& (y ^^^ p.x))) *
              (DZ8.sign (y ^^^ p.x == allOnes) * DZ8.invSqrt2 ^ n)) =
          ip * DZ8.half ^ n *
            (DZ8.sign (y == allOnes) * DZ8.sign (y ^^^ p.x == allOnes) *
              DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) := by
        rw [← hhalf_n]; ac_rfl
      rw [hfactor]
      congr 1
      have h2_eq : ∀ u : DZ8, u + -(DZ8.ofInt 2 * u) = -u := by
        intro u
        have h2 : DZ8.ofInt 2 = 1 + 1 := by
          rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
        rw [h2, DZ8.right_distrib, DZ8.one_mul, DZ8.neg_add, ← DZ8.add_assoc,
            DZ8.add_neg_cancel, DZ8.zero_add]
      have hyx_iff : y ^^^ p.x = allOnes ↔ y = allOnes ^^^ p.x := by
        constructor
        · intro h
          have := congrArg (· ^^^ p.x) h
          rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
        · intro h
          rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      by_cases hy1 : y = allOnes
      · have hy2 : y ≠ allOnes ^^^ p.x := hy1 ▸ hdistinct
        have hyx2 : y ^^^ p.x ≠ allOnes := fun h => hy2 (hyx_iff.mp h)
        have hb1 : (y == allOnes) = true := beq_iff_eq.mpr hy1
        have hb2 : (y ^^^ p.x == allOnes) = false := beq_eq_false_iff_ne.mpr hyx2
        rw [hb1, hb2]
        simp only [hy1, hdistinct, ↓reduceIte, DZ8.sign_true, DZ8.sign_false, DZ8.mul_one,
                   DZ8.neg_mul, DZ8.one_mul, DZ8.add_zero]
        exact (h2_eq _).symm
      · by_cases hy2 : y = allOnes ^^^ p.x
        · have hyx2 : y ^^^ p.x = allOnes := hyx_iff.mpr hy2
          have hb1 : (y == allOnes) = false := beq_eq_false_iff_ne.mpr hy1
          have hb2 : (y ^^^ p.x == allOnes) = true := beq_iff_eq.mpr hyx2
          rw [hb1, hb2]
          simp only [hy2, hdistinct.symm, ↓reduceIte, DZ8.sign_true, DZ8.sign_false, DZ8.one_mul,
                     DZ8.neg_mul, DZ8.zero_add]
          exact (h2_eq _).symm
        · have hyx2 : y ^^^ p.x ≠ allOnes := fun h => hy2 (hyx_iff.mp h)
          have hb1 : (y == allOnes) = false := beq_eq_false_iff_ne.mpr hy1
          have hb2 : (y ^^^ p.x == allOnes) = false := beq_eq_false_iff_ne.mpr hyx2
          rw [hb1, hb2]
          simp only [hy1, hy2, ↓reduceIte, DZ8.sign_false, DZ8.one_mul, DZ8.add_zero]
    rw [sumRange_congr hterm, sumRange_mul_left]
    congr 1
    rw [sumRange_add, sumRange_add]
    have hsum1 : sumRange (2 ^ n) (fun y => DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) =
        if p.z = 0 then DZ8.ofInt ((2 ^ n : Nat) : Int) else 0 := by
      rw [sumRange_xor_perm p.hx (fun y => DZ8.sign (parity n (p.z &&& y))),
          sumRange_walsh p.hz]
    have hsum2 : sumRange (2 ^ n) (fun y =>
        if y = allOnes then -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) else 0) =
        -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& allOnes))) := by
      rw [sumRange_single hall_lt _ (fun y _ hne => by simp [hne])]
      simp only [↓reduceIte]
      have hpar_eq : parity n (p.z &&& (allOnes ^^^ p.x)) = parity n (p.z &&& allOnes) := by
        rw [parity_and_xor_right, Nat.and_comm p.z p.x, heven, Bool.xor_false]
      rw [hpar_eq]
    have hsum3 : sumRange (2 ^ n) (fun y =>
        if y = allOnes ^^^ p.x then -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& (y ^^^ p.x)))) else 0) =
        -(DZ8.ofInt 2 * DZ8.sign (parity n (p.z &&& allOnes))) := by
      rw [sumRange_single hshift_lt _ (fun y _ hne => by simp [hne])]
      simp only [↓reduceIte, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hsum1, hsum2, hsum3]
    congr 1
    rw [← DZ8.neg_add, ← DZ8.right_distrib, ← DZ8.ofInt_add]
    rfl
  -- Step 2: Simplify ip to a sign ±1 since popcount n (p.x &&& p.z) is even
  have hpop_even : popcount n (p.x &&& p.z) % 2 = 0 := by
    rw [parity_eq_popcount_mod2] at heven
    have hne : popcount n (p.x &&& p.z) % 2 ≠ 1 := by
      intro h; rw [h] at heven; exact Bool.noConfusion heven
    omega
  have hip_sign : ip = DZ8.sign ((popcount n (p.x &&& p.z) / 2) % 2 == 1) := by
    dsimp [ip]
    have h2 : popcount n (p.x &&& p.z) = 2 * (popcount n (p.x &&& p.z) / 2) := by omega
    conv => lhs; rw [h2, iPow_two_mul]
  rw [hexp, hip_sign, DZ8.mul_assoc]
  rw [DZ8.denomGe_sign_iff]
  -- Step 3: Evaluate half^n * (...) into mk (Z8.ofInt odd) (n - 2)
  have hd_ge : 1 ≤ n - 2 := by omega
  have hpow_split : n = (n - 2) + 2 := by omega
  have hhalf_4 : DZ8.half ^ n * DZ8.ofInt 4 = DZ8.mk (Z8.ofInt 1) (n - 2) := by
    rw [DZ8.half_pow, DZ8.ofInt, DZ8.ofZ8, DZ8.mk_mul_mk, Nat.add_zero]
    apply DZ8.mk_eq
    conv => rhs; rw [hpow_split]
    rw [Z8.scalePow2_add]
    congr 1
  by_cases hz0 : p.z = 0
  · simp only [hz0, ↓reduceIte, Nat.zero_and, parity_zero_val, DZ8.sign_false, DZ8.mul_one]
    have hval : DZ8.half ^ n * (DZ8.ofInt ((2 ^ n : Nat) : Int) + -DZ8.ofInt 4) =
        DZ8.mk (Z8.ofInt ((2 : Int) ^ (n - 2) - 1)) (n - 2) := by
      rw [DZ8.half_pow, ← DZ8.ofInt_neg, ← DZ8.ofInt_add, DZ8.ofInt, DZ8.ofZ8,
          DZ8.mk_mul_mk, Nat.add_zero]
      have h1m : Z8.one * Z8.ofInt (((2 ^ n : Nat) : Int) + -4) =
                 Z8.ofInt (((2 ^ n : Nat) : Int) + -4) := Z8.one_mul _
      rw [h1m]
      apply DZ8.mk_eq
      conv => rhs; rw [hpow_split]
      rw [Z8.scalePow2_add]
      congr 1
      change Z8.ofInt (((2 ^ n : Nat) : Int) + -4) = Z8.scalePow2 2 (Z8.ofInt ((2 : Int) ^ (n - 2) - 1))
      rw [Z8.scalePow2, Z8.scaleInt_eq_mul, ← Z8.ofInt_mul]
      congr 1
      have h2n : ((2 ^ n : Nat) : Int) = 4 * (2 : Int) ^ (n - 2) := by
        have hnat : 2 ^ n = 4 * 2 ^ (n - 2) := by
          conv => lhs; rw [hpow_split, Nat.pow_add, Nat.mul_comm]
        rw [hnat, Int.natCast_mul, Int.natCast_pow]
        rfl
      have h4 : (2 : Int) ^ (2 : Nat) = 4 := by decide
      rw [h2n, h4]; omega
    rw [hval]
    apply DZ8.denomGe_odd_div_pow2 hd_ge
    have heven_pow : ((2 : Int) ^ (n - 2)) % 2 = 0 := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    omega
  · simp only [hz0, ↓reduceIte, DZ8.zero_add, DZ8.mul_neg]
    rw [DZ8.denomGe_neg_iff]
    have hval : DZ8.half ^ n * (DZ8.ofInt 4 * DZ8.sign (parity n (p.z &&& allOnes))) =
        DZ8.sign (parity n (p.z &&& allOnes)) * DZ8.mk (Z8.ofInt 1) (n - 2) := by
      rw [← DZ8.mul_assoc, hhalf_4, DZ8.mul_comm]
    rw [hval, DZ8.denomGe_sign_iff]
    exact DZ8.denomGe_odd_div_pow2 hd_ge (by decide)

/-! ## 2. Exact Multiplicity Count L_{≥ n-2}(|J_n⟩) = (2^n - 1) * 2^(n-1) -/

/-- Explicit duplicate-free witness list of all (2^n - 1) * 2^(n-1) Pauli labels
    with p.x ≠ 0 and even overlap p.x · p.z = 0. -/
def toffoliWitness (n : Nat) : List (Pauli n) :=
  (allPaulis n).filter (fun p => (p.x != 0) && !parity n (p.x &&& p.z))

theorem nodup_toffoliWitness (n : Nat) : (toffoliWitness n).Nodup :=
  (nodup_allPaulis n).filter _

theorem mem_toffoliWitness_denom {n : Nat} (hn : 3 ≤ n) {p : Pauli n}
    (hp : p ∈ toffoliWitness n) :
    DZ8.DenomGePow2 (n - 2) (pauliExp (stateJn n) p) := by
  unfold toffoliWitness at hp
  rw [List.mem_filter] at hp
  have hcond := hp.2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcond
  exact pauliExp_stateJn_denom hn p hcond.1 hcond.2

/-- For any nonzero x < 2^n, exactly 2^(n-1) values of z < 2^n satisfy parity n (x &&& z) = false. -/
theorem count_even_dot_nonzero {n : Nat} (hn : 1 ≤ n) {x : Nat} (hx : x < 2 ^ n) (hne : x ≠ 0) :
    ((finList (2 ^ n)).filter (fun z => !parity n (x &&& z.val))).length = 2 ^ (n - 1) := by
  obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero hx hne
  have he : 2 ^ j.val < 2 ^ n := Nat.pow_lt_pow_right (by decide) j.isLt
  let flip : Fin (2 ^ n) → Fin (2 ^ n) := fun z => ⟨z.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow z.isLt he⟩
  have hflip_inj : Function.Injective flip := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp [flip] at hv
    have := congrArg (· ^^^ 2 ^ j.val) hv
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  have hflip_par : ∀ z : Fin (2 ^ n), parity n (x &&& (flip z).val) = !parity n (x &&& z.val) := by
    intro z
    dsimp [flip]
    rw [parity_and_xor_right, parity_and_two_pow j.isLt, hj]
    cases parity n (x &&& z.val) <;> rfl
  let evens := (finList (2 ^ n)).filter (fun z => !parity n (x &&& z.val))
  let odds := (finList (2 ^ n)).filter (fun z => parity n (x &&& z.val))
  have hnd_e : evens.Nodup := (nodup_finList (2 ^ n)).filter _
  have hnd_o : odds.Nodup := (nodup_finList (2 ^ n)).filter _
  have hle1 : evens.length ≤ odds.length := by
    have hnd_m : (evens.map flip).Nodup := nodup_map_of_inj hflip_inj hnd_e
    have hsub : ∀ w ∈ evens.map flip, w ∈ odds := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [List.mem_filter] at hz ⊢
      refine ⟨mem_finList _, ?_⟩
      rw [hflip_par]
      simpa using hz.2
    have h := length_le_of_nodup_subset hnd_m hsub
    rwa [List.length_map] at h
  have hle2 : odds.length ≤ evens.length := by
    have hnd_m : (odds.map flip).Nodup := nodup_map_of_inj hflip_inj hnd_o
    have hsub : ∀ w ∈ odds.map flip, w ∈ evens := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [List.mem_filter] at hz ⊢
      refine ⟨mem_finList _, ?_⟩
      rw [hflip_par]
      simp [hz.2]
    have h := length_le_of_nodup_subset hnd_m hsub
    rwa [List.length_map] at h
  have hsum : ∀ (l : List (Fin (2 ^ n))) (pred : Fin (2 ^ n) → Bool),
      (l.filter (fun z => !pred z)).length + (l.filter pred).length = l.length := by
    intro l pred
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases pred a <;> simp [List.length_cons] <;> omega
  have htot := hsum (finList (2 ^ n)) (fun z => parity n (x &&& z.val))
  rw [finList_length] at htot
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  change evens.length = 2 ^ (n - 1)
  change evens.length + odds.length = 2 ^ n at htot
  omega

/-- Exact cardinality: (toffoliWitness n).length = (2^n - 1) * 2^(n-1) for all n ≥ 1. -/
theorem length_toffoliWitness {n : Nat} (hn : 1 ≤ n) :
    (toffoliWitness n).length = (2 ^ n - 1) * 2 ^ (n - 1) := by
  unfold toffoliWitness allPaulis
  let pred : Pauli n → Bool := fun p => (p.x != 0) && !parity n (p.x &&& p.z)
  have hflat : ∀ (xs : List (Fin (2 ^ n))),
      ((xs.flatMap fun x => (finList (2 ^ n)).map fun z =>
          (⟨x.val, z.val, x.isLt, z.isLt⟩ : Pauli n)).filter pred).length =
      (xs.filter (fun x => x.val != 0)).length * 2 ^ (n - 1) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
      have hmap_len : (((finList (2 ^ n)).map fun z =>
          (⟨x.val, z.val, x.isLt, z.isLt⟩ : Pauli n)).filter pred).length =
          ((finList (2 ^ n)).filter (fun z => (x.val != 0) && !parity n (x.val &&& z.val))).length := by
        rw [List.filter_map, List.length_map]
        rfl
      rw [hmap_len]
      by_cases hx0 : x.val = 0
      · have hbn : (x.val != 0) = false := by simp [hx0]
        simp only [hbn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hzero : ((finList (2 ^ n)).filter (fun _ => false)).length = 0 := by
          have : ∀ {α : Type} (l : List α), (l.filter (fun _ => false)).length = 0 := by
            intro α l; induction l with | nil => rfl | cons _ _ ihl => simp [ihl]
          exact this _
        rw [hzero, Nat.zero_add]
      · have hbn : (x.val != 0) = true := by simp [hx0]
        simp only [hbn, Bool.true_and, ↓reduceIte, List.length_cons, Nat.succ_mul]
        rw [count_even_dot_nonzero hn x.isLt hx0, Nat.add_comm]
  rw [hflat]
  -- Count nonzero elements of finList (2^n): exactly 2^n - 1
  have hnz : ((finList (2 ^ n)).filter (fun x => x.val != 0)).length = 2 ^ n - 1 := by
    have h0 : (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ n)) ∈ finList (2 ^ n) := mem_finList _
    have hpart : ∀ (l : List (Fin (2 ^ n))),
        (l.filter (fun x => x.val != 0)).length + (l.filter (fun x => x.val == 0)).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons]
        by_cases ha : a.val = 0
        · simp [ha, List.length_cons]; omega
        · simp [ha, List.length_cons]; omega
    have hzeros : ((finList (2 ^ n)).filter (fun x => x.val == 0)).length = 1 := by
      have hnd := (nodup_finList (2 ^ n)).filter (fun x => x.val == 0)
      have hmem : ∀ z : Fin (2 ^ n),
          z ∈ (finList (2 ^ n)).filter (fun x => x.val == 0) ↔ z = ⟨0, Nat.pow_pos (by decide)⟩ := by
        intro z
        rw [List.mem_filter]
        constructor
        · intro ⟨_, hz⟩; apply Fin.ext; simpa using hz
        · rintro rfl; exact ⟨mem_finList _, by simp⟩
      have h1 : ((finList (2 ^ n)).filter (fun x => x.val == 0)).length ≤ 1 := by
        have := length_le_of_nodup_subset hnd
          (l₂ := [⟨0, Nat.pow_pos (by decide)⟩])
          (fun z hz => List.mem_singleton.mpr ((hmem z).mp hz))
        simpa using this
      have h2 : 1 ≤ ((finList (2 ^ n)).filter (fun x => x.val == 0)).length := by
        have := length_le_of_nodup_subset (nodup_singleton (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ n)))
          (fun z hz => (hmem z).mpr (List.mem_singleton.mp hz))
        simpa using this
      omega
    have ht := hpart (finList (2 ^ n))
    rw [finList_length, hzeros] at ht
    omega
  rw [hnz]

/-! ## 3. Physical Multi-Controlled Toffoli Unitary & 1-Call Reduction to |J_n⟩ -/

/-- Index permutation of the n-qubit multi-controlled Toffoli gate C^{n-1} X
    (controls on qubits 0 .. n-2, target on qubit n-1):
    flips bit n-1 iff all low n-1 control bits are 1. -/
def mctFlip (n : Nat) (hn : 1 ≤ n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if x.val % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 then
    ⟨x.val ^^^ 2 ^ (n - 1),
     Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩
  else x

/-- Exact unitary action of the n-qubit multi-controlled Toffoli gate C^{n-1} X on StateVec n. -/
def applyMCT (n : Nat) (hn : 1 ≤ n) (ψ : StateVec n) : StateVec n :=
  fun x => ψ (mctFlip n hn x)

/-- Exact unitary measurement-free Clifford+T implementation of the n-qubit multi-controlled
    Toffoli C^{n-1} X using a clean stabilizer ancillas (arbitrary pure stabilizer input/output
    ancillas and arbitrary unit global phase ζ). -/
def ImplementsMCT (n a : Nat) (hn : 1 ≤ n) (circ : Circuit (n + a)) : Prop :=
  ∃ (φ_in φ_out : StateVec a) (ζ : DZ8),
    IsStabilizerState φ_in ∧
    IsStabilizerState φ_out ∧
    DZ8.conj ζ * ζ = 1 ∧
    ∀ α : StateVec n,
      evalCircuit circ (tensorState α φ_in) = scaleVec ζ (tensorState (applyMCT n hn α) φ_out)

/-- Exact unitary measurement-free Clifford+T preparation of an n-qubit state ψ using a
    clean stabilizer ancillas (starting from an arbitrary pure (n+a)-qubit stabilizer state
    and returning the ancillas to an arbitrary pure a-qubit stabilizer state, up to global phase). -/
def PreparesState {n : Nat} (ψ : StateVec n) (a : Nat) (circ : Circuit (n + a)) : Prop :=
  ∃ (ψ_in : StateVec (n + a)) (φ_out : StateVec a) (ζ : DZ8),
    IsStabilizerState ψ_in ∧
    IsStabilizerState φ_out ∧
    DZ8.conj ζ * ζ = 1 ∧
    evalCircuit circ ψ_in = scaleVec ζ (tensorState ψ φ_out)

/-- Apply Hadamard to the low k qubits 0 .. k-1 of an n-qubit state. -/
def applyLowH (n : Nat) : (k : Nat) → k ≤ n → StateVec n → StateVec n
  | 0, _, ψ => ψ
  | k + 1, hk, ψ => hadamard ⟨k, hk⟩ (applyLowH n k (by omega) ψ)

theorem isStabilizer_applyLowH (n k : Nat) (hk : k ≤ n) {ψ : StateVec n}
    (hψ : IsStabilizerState ψ) : IsStabilizerState (applyLowH n k hk ψ) := by
  induction k with
  | zero => exact hψ
  | succ k ih => exact isStabilizer_clifford (isClifford_hadamard ⟨k, hk⟩) (ih (by omega))

theorem applyLowH_ketZero (n k : Nat) (hk : k ≤ n) (x : Fin (2 ^ n)) :
    applyLowH n k hk (ketZero n) x = if x.val < 2 ^ k then DZ8.invSqrt2 ^ k else 0 := by
  induction k generalizing x with
  | zero =>
    simp only [applyLowH, Nat.pow_zero, DZ8.pow_zero, ketZero, ketBasis]
    by_cases h0 : x.val = 0
    · simp [h0]
    · have hge : ¬ x.val < 1 := by omega
      simp [h0, hge]
  | succ k ih =>
    dsimp [applyLowH, hadamard]
    have hkl : k ≤ n := by omega
    have he : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) hk
    rw [ih hkl x, ih hkl ⟨x.val ^^^ 2 ^ k, Nat.xor_lt_two_pow x.isLt he⟩]
    dsimp only
    by_cases hlt1 : x.val < 2 ^ k
    · have hbit : x.val.testBit k = false := Nat.testBit_lt_two_pow hlt1
      have hxor_ge : ¬ (x.val ^^^ 2 ^ k < 2 ^ k) := by
        intro hlt
        have hb := Nat.testBit_lt_two_pow hlt
        rw [Nat.testBit_xor, Nat.testBit_two_pow, hbit] at hb
        simp at hb
      have hlt2 : x.val < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp only [hlt1, hxor_ge, hlt2, hbit, ↓reduceIte, DZ8.sign_false, DZ8.one_mul,
                 DZ8.add_zero, DZ8.pow_succ]
      exact DZ8.mul_comm _ _
    · by_cases hlt2 : x.val < 2 ^ (k + 1)
      · have hsub : x.val - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hlt2; omega
        have hx_eq : x.val = (x.val - 2 ^ k) + 2 ^ k := by omega
        have hxor_eq : x.val ^^^ 2 ^ k = x.val - 2 ^ k := by
          conv => lhs; rw [hx_eq]
          have h0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
          have h := xor_add_pow2_both hsub h0
          rw [Nat.zero_add, Nat.xor_zero] at h
          exact h
        have hxor_lt : x.val ^^^ 2 ^ k < 2 ^ k := by rw [hxor_eq]; exact hsub
        simp only [hlt1, hlt2, hxor_lt, ↓reduceIte, DZ8.mul_zero, DZ8.zero_add, DZ8.pow_succ]
        exact DZ8.mul_comm _ _
      · -- x ≥ 2^(k+1): then x ^^^ 2^k ≥ 2^(k+1) ≥ 2^k as well!
        have hxor_ge : ¬ (x.val ^^^ 2 ^ k < 2 ^ k) := by
          intro hlt
          have hlt2k : x.val ^^^ 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          have he2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
          have hback := Nat.xor_lt_two_pow hlt2k he2
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hback
          exact hlt2 hback
        simp only [hlt1, hlt2, hxor_ge, ↓reduceIte, DZ8.mul_zero, DZ8.add_zero]

/-- Exact 1-call reduction: H_{n-1} · C^{n-1} X · (|+⟩^{⊗ (n-1)} ⊗ |0⟩) = |J_n⟩. -/
theorem hadamard_mct_init_eq_stateJn {n : Nat} (hn : 1 ≤ n) :
    hadamard ⟨n - 1, by omega⟩ (applyMCT n hn (applyLowH n (n - 1) (by omega) (ketZero n))) =
    stateJn n := by
  funext x
  dsimp [hadamard, applyMCT, stateJn]
  have he : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    omega
  rw [applyLowH_ketZero n (n - 1) (by omega), applyLowH_ketZero n (n - 1) (by omega)]
  -- Helper: compute mctFlip on any y < 2^n
  have hmct_lt : ∀ (y : Fin (2 ^ n)),
      (mctFlip n hn y).val < 2 ^ (n - 1) ↔
        (y.val < 2 ^ (n - 1) ∧ y.val ≠ 2 ^ (n - 1) - 1) ∨ y.val = 2 ^ n - 1 := by
    intro y
    by_cases hlow : y.val < 2 ^ (n - 1)
    · have hmod : y.val % 2 ^ (n - 1) = y.val := Nat.mod_eq_of_lt hlow
      by_cases hlast : y.val = 2 ^ (n - 1) - 1
      · have hflip_val : (mctFlip n hn y).val = 2 ^ n - 1 := by
          have hcond : y.val % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := hmod.trans hlast
          have hmf : (mctFlip n hn y).val = y.val ^^^ 2 ^ (n - 1) := by
            unfold mctFlip; simp only [hcond, ↓reduceIte]
          rw [hmf, hlast]
          have h0 : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
          have h := xor_add_pow2_lt (q := n - 1) (x := 0) (a := 2 ^ (n - 1) - 1) h0 (by omega)
          rw [Nat.zero_add, Nat.zero_xor, Nat.xor_comm] at h
          omega
        rw [hflip_val]
        constructor
        · intro h; omega
        · rintro (⟨_, hne⟩ | h)
          · exact False.elim (hne hlast)
          · omega
      · have hcond : y.val % 2 ^ (n - 1) ≠ 2 ^ (n - 1) - 1 := hmod.symm ▸ hlast
        have hmf : (mctFlip n hn y).val = y.val := by unfold mctFlip; simp only [hcond, ↓reduceIte]
        rw [hmf]
        constructor
        · intro _; exact Or.inl ⟨hlow, hlast⟩
        · intro _; exact hlow
    · have hsub : y.val - 2 ^ (n - 1) < 2 ^ (n - 1) := by omega
      have hy_eq : y.val = (y.val - 2 ^ (n - 1)) + 2 ^ (n - 1) := by omega
      have hmod : y.val % 2 ^ (n - 1) = y.val - 2 ^ (n - 1) := by
        conv => lhs; rw [hy_eq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      by_cases hlast : y.val = 2 ^ n - 1
      · have hcond : y.val % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by rw [hmod]; omega
        have hflip_val : (mctFlip n hn y).val = 2 ^ (n - 1) - 1 := by
          have hmf : (mctFlip n hn y).val = y.val ^^^ 2 ^ (n - 1) := by
            unfold mctFlip; simp only [hcond, ↓reduceIte]
          rw [hmf]
          conv => lhs; rw [hy_eq]
          have h0 : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
          have h := xor_add_pow2_both hsub h0
          rw [Nat.zero_add, Nat.xor_zero] at h
          omega
        rw [hflip_val]
        constructor
        · intro _; exact Or.inr hlast
        · intro _; have : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide); omega
      · have hcond : y.val % 2 ^ (n - 1) ≠ 2 ^ (n - 1) - 1 := by rw [hmod]; omega
        have hmf : (mctFlip n hn y).val = y.val := by unfold mctFlip; simp only [hcond, ↓reduceIte]
        rw [hmf]
        constructor
        · intro h; exact False.elim (hlow h)
        · rintro (⟨h, _⟩ | h)
          · exact False.elim (hlow h)
          · exact False.elim (hlast h)
  -- Now split x into the four regions:
  have hpow_n : DZ8.invSqrt2 * DZ8.invSqrt2 ^ (n - 1) = DZ8.invSqrt2 ^ n := by
    conv => rhs; rw [show n = (n - 1) + 1 by omega, DZ8.pow_succ]
    exact DZ8.mul_comm _ _
  by_cases hx_low : x.val < 2 ^ (n - 1)
  · have hbit : x.val.testBit (n - 1) = false := Nat.testBit_lt_two_pow hx_low
    have hxor_val : x.val ^^^ 2 ^ (n - 1) = x.val + 2 ^ (n - 1) := by
      have h0 : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
      have h := xor_add_pow2_lt (q := n - 1) (x := 0) (a := x.val) h0 hx_low
      rw [Nat.zero_add, Nat.zero_xor, Nat.xor_comm] at h
      exact h
    have hbeq_all : (x.val == 2 ^ n - 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    by_cases hx_last : x.val = 2 ^ (n - 1) - 1
    · have h1 : ¬ (mctFlip n hn x).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; intro h; rcases h with ⟨_, hne⟩ | h <;> omega
      have h2 : (mctFlip n hn ⟨x.val ^^^ 2 ^ (n - 1), Nat.xor_lt_two_pow x.isLt he⟩).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; right; dsimp only; rw [hxor_val]; omega
      simp only [h1, h2, hbeq_all, ↓reduceIte, DZ8.mul_zero, DZ8.zero_add,
                 DZ8.sign_false, DZ8.one_mul, hpow_n]
    · have h1 : (mctFlip n hn x).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; exact Or.inl ⟨hx_low, hx_last⟩
      have h2 : ¬ (mctFlip n hn ⟨x.val ^^^ 2 ^ (n - 1), Nat.xor_lt_two_pow x.isLt he⟩).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; dsimp only; rw [hxor_val]; intro h; rcases h with ⟨h, _⟩ | h <;> omega
      simp only [h1, h2, hbit, hbeq_all, ↓reduceIte, DZ8.sign_false, DZ8.one_mul,
                 DZ8.add_zero, hpow_n]
  · have hsub : x.val - 2 ^ (n - 1) < 2 ^ (n - 1) := by omega
    have hx_eq : x.val = (x.val - 2 ^ (n - 1)) + 2 ^ (n - 1) := by omega
    have hbit : x.val.testBit (n - 1) = true := by
      rw [hx_eq, testBit_add_two_pow_of_lt hsub]; simp
    have hxor_val : x.val ^^^ 2 ^ (n - 1) = x.val - 2 ^ (n - 1) := by
      conv => lhs; rw [hx_eq]
      have h0 : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
      have h := xor_add_pow2_both hsub h0
      rw [Nat.zero_add, Nat.xor_zero] at h
      exact h
    by_cases hx_all : x.val = 2 ^ n - 1
    · have h1 : (mctFlip n hn x).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; exact Or.inr hx_all
      have h2 : ¬ (mctFlip n hn ⟨x.val ^^^ 2 ^ (n - 1), Nat.xor_lt_two_pow x.isLt he⟩).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; dsimp only; rw [hxor_val]; intro h; rcases h with ⟨_, hne⟩ | h <;> omega
      have hbeq_all : (x.val == 2 ^ n - 1) = true := beq_iff_eq.mpr hx_all
      simp only [h1, h2, hbit, hbeq_all, ↓reduceIte, DZ8.sign_true,
                 DZ8.add_zero, DZ8.neg_mul, DZ8.one_mul, DZ8.mul_neg, hpow_n]
    · have h1 : ¬ (mctFlip n hn x).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; intro h; rcases h with ⟨h, _⟩ | h <;> omega
      have h2 : (mctFlip n hn ⟨x.val ^^^ 2 ^ (n - 1), Nat.xor_lt_two_pow x.isLt he⟩).val < 2 ^ (n - 1) := by
        rw [hmct_lt]; left; dsimp only; rw [hxor_val]; omega
      have hbeq_all : (x.val == 2 ^ n - 1) = false := beq_eq_false_iff_ne.mpr hx_all
      simp only [h1, h2, hbeq_all, ↓reduceIte, DZ8.mul_zero, DZ8.zero_add,
                 DZ8.sign_false, DZ8.one_mul, hpow_n]

/-- Helper: lifting an a-qubit operator V to act on the high a qubits of an (n + a)-qubit state. -/
def liftRight {n a : Nat} (V : StateVec a → StateVec a) (ψ : StateVec (n + a)) : StateVec (n + a) :=
  fun idx =>
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hx : idx.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpos
    have hy : idx.val / 2 ^ n < 2 ^ a := div_pow2_lt idx.isLt
    V (fun y => ψ ⟨idx.val % 2 ^ n + y.val * 2 ^ n, pack_lt hx y.isLt⟩) ⟨idx.val / 2 ^ n, hy⟩

theorem svAt_liftRight_pack {n a : Nat} (V : StateVec a → StateVec a) (ψ : StateVec (n + a))
    {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ a) :
    svAt (liftRight V ψ) (x + y * 2 ^ n) =
      svAt (V (fun z => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩)) y := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hlt := pack_lt hx hy
  have hmod : (x + y * 2 ^ n) % 2 ^ n = x := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have hdiv : (x + y * 2 ^ n) / 2 ^ n = y := by
    rw [Nat.add_mul_div_right x y hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [svAt_lt _ hlt, svAt_lt _ hy]
  dsimp [liftRight]
  have hfn : (fun z : Fin (2 ^ a) =>
      ψ ⟨(x + y * 2 ^ n) % 2 ^ n + z.val * 2 ^ n, pack_lt (Nat.mod_lt _ hpos) z.isLt⟩) =
      (fun z : Fin (2 ^ a) => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) := by
    funext z; congr 1; exact Fin.ext (by simp [hmod])
  rw [hfn]
  congr 1
  exact Fin.ext hdiv

/-- Linearity of any unitary operator with an adjoint on scalar multiples. -/
private theorem clifford_scale {q : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U)
    (c : DZ8) (ψ : StateVec q) : U (scaleVec c ψ) = scaleVec c (U ψ) := by
  obtain ⟨Uinv, hAdj, _, _, _⟩ := hU
  funext x
  have hket : ∀ ξ : StateVec q, inner (ketBasis q x.val) ξ = ξ x := by
    intro ξ
    unfold inner
    rw [sumRange_single x.isLt]
    · simp [svAt_lt _ x.isLt, ketBasis, DZ8.conj_one, DZ8.one_mul]
    · intro y hy hne
      simp [svAt_lt _ hy, ketBasis, hne, DZ8.conj_zero, DZ8.zero_mul]
  have h2 : inner (U (scaleVec c ψ)) (ketBasis q x.val) =
      DZ8.conj c * inner (U ψ) (ketBasis q x.val) := by
    rw [hAdj, inner_scale_left, ← hAdj]
  have h3 := congrArg DZ8.conj h2
  rw [inner_conj_symm, DZ8.conj_mul, DZ8.conj_conj, inner_conj_symm] at h3
  have h4 : inner (ketBasis q x.val) (U (scaleVec c ψ)) =
            inner (ketBasis q x.val) (scaleVec c (U ψ)) := by
    rw [h3, inner_scale_right]
  rwa [hket, hket] at h4

theorem liftRight_tensorState {n a : Nat} {V : StateVec a → StateVec a} (hV : IsCliffordOp V)
    (ψ₁ : StateVec n) (ψ₂ : StateVec a) :
    liftRight V (tensorState ψ₁ ψ₂) = tensorState ψ₁ (V ψ₂) := by
  funext idx
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let x := idx.val % 2 ^ n
  let y := idx.val / 2 ^ n
  have hx : x < 2 ^ n := Nat.mod_lt _ hpos
  have hy : y < 2 ^ a := div_pow2_lt idx.isLt
  have hidx_eq : idx.val = x + y * 2 ^ n := by
    have := Nat.div_add_mod idx.val (2 ^ n)
    rw [Nat.mul_comm] at this
    dsimp [x, y]; omega
  have hslice : (fun z : Fin (2 ^ a) => tensorState ψ₁ ψ₂ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) =
      scaleVec (ψ₁ ⟨x, hx⟩) ψ₂ := by
    funext z
    have := svAt_tensorState_pack ψ₁ ψ₂ hx z.isLt
    rw [svAt_lt _ (pack_lt hx z.isLt), svAt_lt _ hx, svAt_lt _ z.isLt] at this
    exact this
  have hL := svAt_liftRight_pack V (tensorState ψ₁ ψ₂) hx hy
  rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hy, hslice, clifford_scale hV] at hL
  have hR := svAt_tensorState_pack ψ₁ (V ψ₂) hx hy
  rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hx, svAt_lt _ hy] at hR
  rw [hL, hR]; rfl

theorem isClifford_liftRight (n : Nat) {a : Nat} {V : StateVec a → StateVec a}
    (hV : IsCliffordOp V) : IsCliffordOp (liftRight (n := n) V) := by
  obtain ⟨Vinv, hVadj, hVlr, hVrl, hVpauli⟩ := hV
  have hVinv_scale : ∀ (c : DZ8) (ψ : StateVec a), Vinv (scaleVec c ψ) = scaleVec c (Vinv ψ) := by
    intro c ψ
    have hV_sc := clifford_scale ⟨Vinv, hVadj, hVlr, hVrl, hVpauli⟩ c (Vinv ψ)
    have h := congrArg Vinv hV_sc
    rw [hVlr, hVrl] at h
    exact h.symm
  refine ⟨liftRight (n := n) Vinv, ?_, ?_, ?_, ?_⟩
  · -- Adjointness
    intro φ ψ
    unfold inner
    rw [Nat.pow_add, Nat.mul_comm (2 ^ n), sumRange_mul, sumRange_mul,
        sumRange_swap (2 ^ a) (2 ^ n), sumRange_swap (2 ^ a) (2 ^ n)]
    apply sumRange_congr
    intro x hx
    have hL : sumRange (2 ^ a) (fun y =>
        DZ8.conj (svAt (liftRight V φ) (y * 2 ^ n + x)) * svAt ψ (y * 2 ^ n + x)) =
        inner (V (fun z => φ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩))
              (fun z => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) := by
      unfold inner
      apply sumRange_congr
      intro y hy
      rw [Nat.add_comm (y * 2 ^ n) x, svAt_liftRight_pack V φ hx hy,
          svAt_lt _ (pack_lt hx hy), svAt_lt _ hy,
          svAt_lt (fun z => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) hy]
    have hR : sumRange (2 ^ a) (fun y =>
        DZ8.conj (svAt φ (y * 2 ^ n + x)) * svAt (liftRight Vinv ψ) (y * 2 ^ n + x)) =
        inner (fun z => φ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩)
              (Vinv (fun z => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩)) := by
      unfold inner
      apply sumRange_congr
      intro y hy
      rw [Nat.add_comm (y * 2 ^ n) x, svAt_liftRight_pack Vinv ψ hx hy,
          svAt_lt _ (pack_lt hx hy), svAt_lt _ hy,
          svAt_lt (fun z => φ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) hy]
    rw [hL, hR, hVadj]
  · -- V ∘ Vinv = id
    intro ψ
    funext idx
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    let x := idx.val % 2 ^ n
    let y := idx.val / 2 ^ n
    have hx : x < 2 ^ n := Nat.mod_lt _ hpos
    have hy : y < 2 ^ a := div_pow2_lt idx.isLt
    have hidx_eq : idx.val = x + y * 2 ^ n := by
      have := Nat.div_add_mod idx.val (2 ^ n); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
    have h1 := svAt_liftRight_pack V (liftRight Vinv ψ) hx hy
    rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hy] at h1
    rw [h1]
    have hslice : (fun z : Fin (2 ^ a) => liftRight Vinv ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) =
        Vinv (fun z : Fin (2 ^ a) => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) := by
      funext z
      have hz := svAt_liftRight_pack Vinv ψ hx z.isLt
      rwa [svAt_lt _ (pack_lt hx z.isLt), svAt_lt _ z.isLt] at hz
    rw [hslice, hVlr]
    congr 1; exact Fin.ext hidx_eq.symm
  · -- Vinv ∘ V = id
    intro ψ
    funext idx
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    let x := idx.val % 2 ^ n
    let y := idx.val / 2 ^ n
    have hx : x < 2 ^ n := Nat.mod_lt _ hpos
    have hy : y < 2 ^ a := div_pow2_lt idx.isLt
    have hidx_eq : idx.val = x + y * 2 ^ n := by
      have := Nat.div_add_mod idx.val (2 ^ n); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
    have h1 := svAt_liftRight_pack Vinv (liftRight V ψ) hx hy
    rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hy] at h1
    rw [h1]
    have hslice : (fun z : Fin (2 ^ a) => liftRight V ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) =
        V (fun z : Fin (2 ^ a) => ψ ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) := by
      funext z
      have hz := svAt_liftRight_pack V ψ hx z.isLt
      rwa [svAt_lt _ (pack_lt hx z.isLt), svAt_lt _ z.isLt] at hz
    rw [hslice, hVrl]
    congr 1; exact Fin.ext hidx_eq.symm
  · -- Pauli conjugation
    intro p
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    let p₁ : Pauli n := ⟨p.x % 2 ^ n, p.z % 2 ^ n, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩
    let p₂ : Pauli a := ⟨p.x / 2 ^ n, p.z / 2 ^ n, div_pow2_lt p.hx, div_pow2_lt p.hz⟩
    have hp_eq : p = tensorPauli p₁ p₂ := by
      apply Pauli.ext
      · dsimp [tensorPauli, p₁, p₂]; have := Nat.div_add_mod p.x (2 ^ n); rw [Nat.mul_comm] at this; omega
      · dsimp [tensorPauli, p₁, p₂]; have := Nat.div_add_mod p.z (2 ^ n); rw [Nat.mul_comm] at this; omega
    obtain ⟨p₂', σ, hp₂⟩ := hVpauli p₂
    refine ⟨tensorPauli p₁ p₂', σ, fun ψ => ?_⟩
    rw [hp_eq]
    funext idx
    let x := idx.val % 2 ^ n
    let y := idx.val / 2 ^ n
    have hx : x < 2 ^ n := Nat.mod_lt _ hpos
    have hy : y < 2 ^ a := div_pow2_lt idx.isLt
    have hidx_eq : idx.val = x + y * 2 ^ n := by
      have := Nat.div_add_mod idx.val (2 ^ n); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
    have hph : ∀ (q₁ : Pauli n) (q₂ : Pauli a) (z : Nat), z < 2 ^ a →
        pauliPhase (tensorPauli q₁ q₂) (x + z * 2 ^ n) = pauliPhase q₁ x * pauliPhase q₂ z := by
      intro q₁ q₂ z _
      unfold pauliPhase
      dsimp [tensorPauli]
      rw [pack_and q₁.hx q₁.hz, popcount_pack (Nat.lt_of_le_of_lt Nat.and_le_left q₁.hx),
          DZ8.iPow_add]
      rw [pack_xor hx q₁.hx, pack_and q₁.hz (Nat.xor_lt_two_pow hx q₁.hx),
          parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left q₁.hz), DZ8.sign_xor]
      ac_rfl
    have hL := svAt_liftRight_pack Vinv (applyPauli (tensorPauli p₁ p₂) (liftRight V ψ)) hx hy
    rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hy] at hL
    rw [hL]
    have hslice : (fun z : Fin (2 ^ a) =>
        applyPauli (tensorPauli p₁ p₂) (liftRight V ψ) ⟨x + z.val * 2 ^ n, pack_lt hx z.isLt⟩) =
        scaleVec (pauliPhase p₁ x) (applyPauli p₂ (V (fun z => ψ ⟨(x ^^^ p₁.x) + z.val * 2 ^ n,
          pack_lt (Nat.xor_lt_two_pow hx p₁.hx) z.isLt⟩))) := by
      funext z
      dsimp [applyPauli, scaleVec, tensorPauli]
      have hxp : (x + z.val * 2 ^ n) ^^^ (p₁.x + p₂.x * 2 ^ n) =
          (x ^^^ p₁.x) + (z.val ^^^ p₂.x) * 2 ^ n := pack_xor hx p₁.hx
      have hlift := svAt_liftRight_pack V ψ (Nat.xor_lt_two_pow hx p₁.hx) (Nat.xor_lt_two_pow z.isLt p₂.hx)
      have hlt_all : (x + z.val * 2 ^ n) ^^^ (p₁.x + p₂.x * 2 ^ n) < 2 ^ (n + a) :=
        Nat.xor_lt_two_pow (pack_lt hx z.isLt) (pack_lt p₁.hx p₂.hx)
      rw [← hxp, svAt_lt _ hlt_all, svAt_lt _ (Nat.xor_lt_two_pow z.isLt p₂.hx)] at hlift
      rw [hlift]
      have hph1 := hph p₁ p₂ z.val z.isLt
      dsimp [tensorPauli] at hph1
      rw [hph1, DZ8.mul_assoc]
    rw [hslice, hVinv_scale, hp₂]
    dsimp [scaleVec, applyPauli, tensorPauli]
    have hph2 := hph p₁ p₂' y hy
    dsimp [tensorPauli] at hph2
    have hidx_fin : (⟨idx.val ^^^ (p₁.x + p₂'.x * 2 ^ n),
        Nat.xor_lt_two_pow idx.isLt (pack_lt p₁.hx p₂'.hx)⟩ : Fin (2 ^ (n + a))) =
        ⟨(x ^^^ p₁.x) + (y ^^^ p₂'.x) * 2 ^ n,
         pack_lt (Nat.xor_lt_two_pow hx p₁.hx) (Nat.xor_lt_two_pow hy p₂'.hx)⟩ := by
      apply Fin.ext; dsimp only; rw [hidx_eq]; exact pack_xor hx p₁.hx
    rw [hidx_fin, hidx_eq, hph2]
    ac_rfl

/-- Applying applyLowH on data qubits 0..k-1 of a tensor product acts only on the data register. -/
theorem applyLowH_tensorState {n a : Nat} (k : Nat) (hk : k ≤ n)
    (ψ₁ : StateVec n) (ψ₂ : StateVec a) :
    applyLowH (n + a) k (Nat.le_trans hk (Nat.le_add_right n a)) (tensorState ψ₁ ψ₂) =
    tensorState (applyLowH n k hk ψ₁) ψ₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [applyLowH]
    rw [ih (by omega), hadamard_tensorState_low ⟨k, hk⟩]

/-- One-call state-to-gate transfer: any exact clean-ancilla Clifford+T circuit implementing
    C^{n-1} X can be appended with a single Hadamard gate (0 extra T gates) to prepare |J_n⟩. -/
theorem mct_implies_prepares_stateJn {n a : Nat} (hn : 1 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCT n a hn circ) :
    ∃ circ' : Circuit (n + a),
      tCount circ' = tCount circ ∧
      PreparesState (stateJn n) a circ' := by
  obtain ⟨φ_in, φ_out, ζ, hφ_in, hφ_out, hζ, heval⟩ := himp
  let targetIdx : Fin (n + a) := ⟨n - 1, by omega⟩
  let hGate : Gate (n + a) := Gate.clifford (hadamard targetIdx) (isClifford_hadamard targetIdx)
  let circ' : Circuit (n + a) := circ ++ [hGate]
  refine ⟨circ', ?_, ?_⟩
  · rw [tCount_append]; simp [hGate, tCount]
  · let α := applyLowH n (n - 1) (by omega) (ketZero n)
    -- Prove tensorState α φ_in is a pure (n+a)-qubit stabilizer state!
    have hψ_in_stab : IsStabilizerState (tensorState α φ_in) := by
      obtain ⟨C_in, hC_in, rfl⟩ := hφ_in
      have h0 : IsStabilizerState (tensorState (ketZero n) (C_in (ketZero a))) := by
        rw [← liftRight_tensorState hC_in, tensorState_ketZero]
        exact isStabilizer_clifford (isClifford_liftRight n hC_in) (isStabilizer_ketZero (n + a))
      have h1 := isStabilizer_applyLowH (n + a) (n - 1) (by omega) h0
      rwa [applyLowH_tensorState (n - 1) (by omega)] at h1
    refine ⟨tensorState α φ_in, φ_out, ζ, hψ_in_stab, hφ_out, hζ, ?_⟩
    rw [evalCircuit_append, heval α]
    dsimp [evalCircuit, applyGate, hGate]
    rw [clifford_scale (isClifford_hadamard targetIdx),
        hadamard_tensorState_low ⟨n - 1, by omega⟩,
        hadamard_mct_init_eq_stateJn hn]

end Paper2Bounds
