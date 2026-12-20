/- Arbitrary normalized pure final workspace extension of Paper2Bounds:
   1. Exact odd-numerator dyadic form m / 2^d on every selected witness label of BOTH
      stateJn n (toffoliWitness n, d = n - 2, n >= 3) and cmpPhaseState k (d = k, k >= 2).
   2. Generalized Circuit-to-Tree induction for WitnessA d (excluding all schedules of
      both parities with < 2*d anticommuting choices, and keeping BOTH even and odd
      leaves >= 2*d without any even-parity-only refinement).
   3. General predicates PreparesStateGen, ImplementsMCTGen, ImplementsCMPGen with
      pure stabilizer initial workspace and arbitrary fixed normalized pure final
      workspace chi_out (absorbing common phase), proving old predicates imply new ones
      and proving zero-data-slice extraction for both targets.
   4. Recovery of ALL measurement-free unitary lower bounds for Toffoli and comparator
      (linear > 2.22*d, universal >= 2*d+2, and Toffoli checkpoints 15, 33, 68, 139).
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.WorkspaceWitness

namespace Paper2Bounds

/-! ## 1. Exact Odd-Numerator Form m / 2^d on Target Witness Lists -/

/-- Absorbing a ±1 sign factor into an exact odd-numerator dyadic fraction m / 2^d. -/
theorem dz8_sign_mul_mk_ofInt (b : Bool) (m : Int) (d : Nat) :
    DZ8.sign b * DZ8.mk (Z8.ofInt m) d = DZ8.mk (Z8.ofInt (if b then -m else m)) d := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, DZ8.sign_false, DZ8.one_mul]
  · simp only [↓reduceIte, DZ8.sign_true, DZ8.neg_mul, DZ8.one_mul, DZ8.neg_mk, Z8.ofInt_neg]

/-- Exact odd-numerator form for every witness label of |J_n⟩ (n >= 3, d = n - 2):
    pauliExp (stateJn n) p = m / 2^(n - 2) with m odd. -/
theorem pauliExp_stateJn_odd_div_pow2 {n : Nat} (hn : 3 ≤ n) (p : Pauli n)
    (hxne : p.x ≠ 0) (heven : parity n (p.x &&& p.z) = false) :
    ∃ m : Int, m % 2 ≠ 0 ∧ pauliExp (stateJn n) p = DZ8.mk (Z8.ofInt m) (n - 2) := by
  have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let allOnes := 2 ^ n - 1
  have hall_lt : allOnes < 2 ^ n := by omega
  have hshift_lt : allOnes ^^^ p.x < 2 ^ n := Nat.xor_lt_two_pow hall_lt p.hx
  have hdistinct : allOnes ≠ allOnes ^^^ p.x := by
    intro heq
    have := congrArg (allOnes ^^^ ·) heq
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact hxne this.symm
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
  have hpop_even : popcount n (p.x &&& p.z) % 2 = 0 := by
    rw [parity_eq_popcount_mod2] at heven
    have hne : popcount n (p.x &&& p.z) % 2 ≠ 1 := by
      intro h; rw [h] at heven; exact Bool.noConfusion heven
    omega
  let s_ip : Bool := (popcount n (p.x &&& p.z) / 2) % 2 == 1
  have hip_sign : ip = DZ8.sign s_ip := by
    dsimp [ip, s_ip]
    have h2 : popcount n (p.x &&& p.z) = 2 * (popcount n (p.x &&& p.z) / 2) := by omega
    conv => lhs; rw [h2, iPow_two_mul]
  have hpow_split : n = (n - 2) + 2 := by omega
  have hhalf_4 : DZ8.half ^ n * DZ8.ofInt 4 = DZ8.mk (Z8.ofInt 1) (n - 2) := by
    rw [DZ8.half_pow, DZ8.ofInt, DZ8.ofZ8, DZ8.mk_mul_mk, Nat.add_zero]
    apply DZ8.mk_eq
    conv => rhs; rw [hpow_split]
    rw [Z8.scalePow2_add]
    congr 1
  rw [hexp, hip_sign, DZ8.mul_assoc]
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
    rw [hval, dz8_sign_mul_mk_ofInt]
    have heven_pow : ((2 : Int) ^ (n - 2)) % 2 = 0 := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    refine ⟨if s_ip then -((2 : Int) ^ (n - 2) - 1) else ((2 : Int) ^ (n - 2) - 1), ?_, rfl⟩
    cases s_ip <;> simp <;> omega
  · simp only [hz0, ↓reduceIte, DZ8.zero_add, DZ8.mul_neg]
    have hval : -(DZ8.sign s_ip * (DZ8.half ^ n * (DZ8.ofInt 4 * DZ8.sign (parity n (p.z &&& allOnes))))) =
        DZ8.sign (!s_ip ^^ parity n (p.z &&& allOnes)) * DZ8.mk (Z8.ofInt 1) (n - 2) := by
      have hneg_sign : ∀ b : Bool, -DZ8.sign b = DZ8.sign (!b) := by
        intro b; cases b <;> simp [DZ8.sign, DZ8.neg_neg]
      rw [← DZ8.mul_assoc (DZ8.half ^ n), hhalf_4, DZ8.mul_comm (DZ8.mk _ _),
          ← DZ8.mul_assoc, ← DZ8.neg_mul, ← DZ8.neg_mul, hneg_sign, ← DZ8.sign_xor]
    rw [hval, dz8_sign_mul_mk_ofInt]
    refine ⟨if !s_ip ^^ parity n (p.z &&& allOnes) then -1 else 1, ?_, rfl⟩
    cases (!s_ip ^^ parity n (p.z &&& allOnes)) <;> decide

theorem mem_toffoliWitness_odd_div_pow2 {n : Nat} (hn : 3 ≤ n) {p : Pauli n}
    (hp : p ∈ toffoliWitness n) :
    ∃ m : Int, m % 2 ≠ 0 ∧ pauliExp (stateJn n) p = DZ8.mk (Z8.ofInt m) (n - 2) := by
  unfold toffoliWitness at hp
  rw [List.mem_filter] at hp
  have hcond := hp.2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcond
  exact pauliExp_stateJn_odd_div_pow2 hn p hcond.1 hcond.2

/-- Exact odd-numerator form for any Boolean phase state whose integer derivative sum
    is an odd multiple of 2^(m - d). -/
theorem odd_div_pow2_of_derivSumInt {m d : Nat} (hdm : d ≤ m)
    (g : Nat → Bool) (ψ : StateVec m)
    (hψ : ∀ x : Fin (2 ^ m), ψ x = DZ8.sign (g x.val) * DZ8.invSqrt2 ^ m)
    (p : Pauli m) (q : Int) (hodd : q % 2 ≠ 0)
    (heq : derivSumInt m g p.x p.z = q * (2 : Int) ^ (m - d)) :
    ∃ r : Int, r % 2 ≠ 0 ∧ pauliExp ψ p = DZ8.mk (Z8.ofInt r) d := by
  have heven : parity m (p.x &&& p.z) = false := by
    apply Classical.byContradiction
    intro hne
    have htrue : parity m (p.x &&& p.z) = true := by cases h : parity m (p.x &&& p.z) <;> simp_all
    let flip : Fin (2 ^ m) → Fin (2 ^ m) := fun x => ⟨x.val ^^^ p.x, Nat.xor_lt_two_pow x.isLt p.hx⟩
    have hflip_inj : Function.Injective flip := by
      intro u v h
      apply Fin.ext
      have hv := congrArg Fin.val h; dsimp [flip] at hv
      have := congrArg (· ^^^ p.x) hv
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    have hperm : derivSumInt m g p.x p.z =
        listSumInt ((finList (2 ^ m)).map flip)
          (fun x => signInt (g x.val ^^ g (x.val ^^^ p.x) ^^ parity m (p.z &&& x.val))) := by
      unfold derivSumInt
      apply listSumInt_perm_eq (nodup_finList _) (nodup_map_of_inj hflip_inj (nodup_finList _))
      intro x
      constructor
      · intro _; rw [List.mem_map]
        exact ⟨flip x, mem_finList _, Fin.ext (by dsimp [flip]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])⟩
      · intro _; exact mem_finList x
    have hneg : listSumInt ((finList (2 ^ m)).map flip)
          (fun x => signInt (g x.val ^^ g (x.val ^^^ p.x) ^^ parity m (p.z &&& x.val))) =
        -derivSumInt m g p.x p.z := by
      rw [listSumInt_map]
      have hcongr : listSumInt (finList (2 ^ m))
            (fun x => signInt (g (flip x).val ^^ g ((flip x).val ^^^ p.x) ^^ parity m (p.z &&& (flip x).val))) =
          listSumInt (finList (2 ^ m))
            (fun x => (-1 : Int) * signInt (g x.val ^^ g (x.val ^^^ p.x) ^^ parity m (p.z &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        dsimp [flip]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, parity_and_xor_right,
            Nat.and_comm p.z p.x, htrue]
        cases g x.val <;> cases g (x.val ^^^ p.x) <;> cases parity m (p.z &&& x.val) <;> decide
      rw [hcongr, listSumInt_mul_left]; unfold derivSumInt; omega
    have h0 : derivSumInt m g p.x p.z = 0 := by omega
    rw [h0] at heq
    have hpos : (0 : Int) < (2 : Int) ^ (m - d) := Z8.int_pow2_pos (m - d)
    have hq0 : q = 0 := by
      have : q * (2 : Int) ^ (m - d) = 0 * (2 : Int) ^ (m - d) := by rw [← heq, Int.zero_mul]
      exact Int.eq_of_mul_eq_mul_right (by omega) this
    omega
  rw [pauliExp_phaseState_eq g ψ hψ p]
  have hpop_even : popcount m (p.x &&& p.z) % 2 = 0 := by
    rw [parity_eq_popcount_mod2] at heven
    have hne : popcount m (p.x &&& p.z) % 2 ≠ 1 := by
      intro h; rw [h] at heven; exact Bool.noConfusion heven
    omega
  let s1 : Bool := (popcount m (p.x &&& p.z) / 2) % 2 == 1
  have hip : DZ8.iPow (popcount m (p.x &&& p.z)) = DZ8.sign s1 := by
    dsimp [s1]
    have h2 : popcount m (p.x &&& p.z) = 2 * (popcount m (p.x &&& p.z) / 2) := by omega
    conv => lhs; rw [h2, iPow_two_mul]
  have hmk : DZ8.mk (Z8.ofInt (q * (2 : Int) ^ (m - d))) m = DZ8.mk (Z8.ofInt q) d := by
    apply DZ8.mk_eq
    have hmsplit : m = d + (m - d) := by omega
    conv => rhs; rw [hmsplit]
    rw [Z8.scalePow2_add]
    congr 1
    rw [Z8.scalePow2, Z8.scaleInt_eq_mul, ← Z8.ofInt_mul, Int.mul_comm]
  rw [hip, heq, hmk, ← DZ8.sign_xor, dz8_sign_mul_mk_ofInt]
  refine ⟨if s1 ^^ parity m (p.z &&& p.x) then -q else q, ?_, rfl⟩
  cases (s1 ^^ parity m (p.z &&& p.x)) <;> simp <;> omega

/-- Exact odd-numerator witness list for the (2k+1)-qubit controlled-carry phase state |Φ_k⟩
    (for every k >= 2): (2^(k+2) - 1) * 2^(2k) distinct labels with expectation m / 2^k, m odd. -/
theorem cmpPhaseState_odd_div_pow2_witness (k : Nat) (hk : 2 ≤ k) :
    ∃ Wf : List (Pauli (2 * k + 1)),
      Wf.Nodup ∧ Wf.length = (2 ^ (k + 2) - 1) * 2 ^ (2 * k) ∧
      ∀ p ∈ Wf, ∃ m : Int, m % 2 ≠ 0 ∧ pauliExp (cmpPhaseState k) p = DZ8.mk (Z8.ofInt m) k := by
  obtain ⟨_, Wf, hWf_nd, hWf_len, hWf_odd⟩ := carry_and_cmp_witnesses k hk
  refine ⟨Wf, hWf_nd, hWf_len, ?_⟩
  intro p hp
  obtain ⟨q, hq_odd, hq_eq⟩ := hWf_odd p hp
  exact odd_div_pow2_of_derivSumInt (by omega) (cmpPhaseFn k) (cmpPhaseState k)
    (fun _ => rfl) p q hq_odd (by simpa [show 2 * k + 1 - k = k + 1 by omega] using hq_eq)

/-! ## 2. Generalized Circuit-to-Tree Reduction for WitnessA d (Both Parities Included!) -/

/-- Any branch with a + tCount circ < 2*d stays inside 2^(-d) * A = 2^(-d) * (2Z + sqrt(2)Z)
    (covering BOTH even and odd schedules!). -/
theorem evalPauli_small_scale_inA {q d : Nat}
    (circ : Circuit q) {a : Nat} {f : Pauli q → DZ8}
    (hscale : HasScale a f) (hlt : a + tCount circ < 2 * d) (p : Pauli q) :
    DZ8.InAScaled d (evalPauli circ f p) := by
  induction circ generalizing a f with
  | nil =>
    obtain ⟨z, hz⟩ := hscale p
    dsimp [evalPauli]
    rw [hz]
    exact DZ8.inAScaled_ofInt_mul_invSqrt2_small (by simpa [tCount] using hlt) z
  | cons g rest ih =>
    cases g with
    | clifford U hU =>
      exact ih (hasScale_clifford hU hscale) (by simpa [tCount] using hlt)
    | tGate j =>
      dsimp [evalPauli, stepPauli]
      rw [evalPauli_add]
      have hC := ih (hasScale_stepC j hscale) (by simp only [tCount] at hlt; omega)
      have hA := ih (hasScale_stepA j false hscale) (by simp only [tCount] at hlt; omega)
      exact DZ8.inAScaled_add hC hA
    | tdgGate j =>
      dsimp [evalPauli, stepPauli]
      rw [evalPauli_add]
      have hC := ih (hasScale_stepC j hscale) (by simp only [tCount] at hlt; omega)
      have hA := ih (hasScale_stepA j true hscale) (by simp only [tCount] at hlt; omega)
      exact DZ8.inAScaled_add hC hA

private theorem tStep_cover_list_gen {q : Nat}
    (j : Fin q) (dag : Bool) (rest : Circuit q)
    (f : Pauli q → DZ8) (a : Pauli q) (B : List (Pauli q)) (h a_so_far d t : Nat)
    (hiso : IsIsotropic B) (hind : LinIndep B) (hlen : B.length + h = q)
    (hsupp : ∀ v, f v ≠ 0 → v ∈ affineSpan a B)
    (hscale : HasScale a_so_far f)
    (hbal : a_so_far + (tCount rest + 1) = 2 * d + t)
    (ih : ∀ (f' : Pauli q → DZ8) (a' : Pauli q) (B' : List (Pauli q))
            (h' a'_so_far t' : Nat),
            IsIsotropic B' → LinIndep B' → B'.length + h' = q →
            (∀ v, f' v ≠ 0 → v ∈ affineSpan a' B') →
            HasScale a'_so_far f' →
            a'_so_far + tCount rest = 2 * d + t' →
            ∃ S : List (Pauli q),
              Counting.Tree (2 ^ q) (tCount rest) t' h' S.length ∧
              ∀ v, DZ8.WitnessA d (evalPauli rest f' v) → v ∈ S) :
    ∃ S : List (Pauli q),
      Counting.Tree (2 ^ q) (tCount rest + 1) t h S.length ∧
      ∀ v, DZ8.WitnessA d (evalPauli rest (fun p => stepC j f p + stepA j dag f p) v) → v ∈ S := by
  let p := Pauli.zLabel j
  have hA_nonzero_cases : ∀ v, stepA j dag f v ≠ 0 →
      Pauli.symp v p = true ∧ (f v ≠ 0 ∨ f (Pauli.xor v p) ≠ 0) := by
    intro v hne
    dsimp [stepA] at hne
    cases hvp : Pauli.symp v p
    · simp [p, hvp] at hne
    · refine ⟨rfl, ?_⟩
      apply Classical.byContradiction
      intro hboth
      have hf1 : f v = 0 := Classical.byContradiction (fun h => hboth (Or.inl h))
      have hf2 : f (Pauli.xor v p) = 0 := Classical.byContradiction (fun h => hboth (Or.inr h))
      simp [p, hvp, hf1, hf2, DZ8.mul_zero, DZ8.add_zero] at hne
  have hC_nonzero : ∀ v, stepC j f v ≠ 0 → Pauli.symp v p = false ∧ f v ≠ 0 := by
    intro v hne
    dsimp [stepC] at hne
    cases hvp : Pauli.symp v p
    · exact ⟨rfl, by simpa [p, hvp] using hne⟩
    · simp [p, hvp] at hne
  by_cases hex : ∃ b ∈ B, Pauli.symp b p = true
  · obtain ⟨aC, aA, Bp, hBplen, hisoC, hindC, hisoA, hindA, hsliceC, hsliceA⟩ :=
      symplectic_split a hiso hind hex
    have hsuppC : ∀ v, stepC j f v ≠ 0 → v ∈ affineSpan aC Bp := by
      intro v hv
      obtain ⟨hvp, hfv⟩ := hC_nonzero v hv
      exact hsliceC v (hsupp v hfv) hvp
    have hsuppA : ∀ v, stepA j dag f v ≠ 0 → v ∈ affineSpan aA (p :: Bp) := by
      intro v hv
      obtain ⟨hvp, hfv⟩ := hA_nonzero_cases v hv
      rcases hfv with hfv | hfv
      · exact (hsliceA v (hsupp v hfv) hvp).1
      · have hvp' : Pauli.symp (Pauli.xor v p) p = true := by
          rw [Pauli.symp_xor_left, hvp, Pauli.symp_self]; rfl
        have hmem := (hsliceA (Pauli.xor v p) (hsupp _ hfv) hvp').2
        rwa [Pauli.xor_assoc, Pauli.xor_self, Pauli.xor_zero] at hmem
    cases t with
    | zero =>
      obtain ⟨SA, hTrA, hCovA⟩ := ih (stepA j dag f) aA (p :: Bp) h (a_so_far + 1) 0
        hisoA hindA (by simp only [List.length_cons]; omega) hsuppA
        (hasScale_stepA j dag hscale) (by omega)
      refine ⟨SA, Counting.Tree.stay hTrA, ?_⟩
      intro v hv
      rw [evalPauli_add] at hv
      rcases DZ8.witnessA_add hv with hC | hA
      · exact False.elim (hC (evalPauli_small_scale_inA rest (hasScale_stepC j hscale) (by omega) v))
      · exact hCovA v hA
    | succ t' =>
      obtain ⟨SA, hTrA, hCovA⟩ := ih (stepA j dag f) aA (p :: Bp) h (a_so_far + 1) (t' + 1)
        hisoA hindA (by simp only [List.length_cons]; omega) hsuppA
        (hasScale_stepA j dag hscale) (by omega)
      obtain ⟨SC, hTrC, hCovC⟩ := ih (stepC j f) aC Bp (h + 1) a_so_far t'
        hisoC hindC (by omega) hsuppC
        (hasScale_stepC j hscale) (by omega)
      refine ⟨SA ++ SC, ?_, ?_⟩
      · rw [List.length_append]
        exact Counting.Tree.split hTrA hTrC
      · intro v hv
        rw [evalPauli_add] at hv
        rw [List.mem_append]
        rcases DZ8.witnessA_add hv with hC | hA
        · exact Or.inr (hCovC v hC)
        · exact Or.inl (hCovA v hA)
  · have hall_comm : ∀ b ∈ B, Pauli.symp b p = false := by
      intro b hb
      cases hbp : Pauli.symp b p
      · rfl
      · exact False.elim (hex ⟨b, hb, hbp⟩)
    have hconst : ∀ v ∈ affineSpan a B, Pauli.symp v p = Pauli.symp a p := by
      intro v hv
      rw [mem_affineSpan_iff] at hv
      have h0 := symp_span_right_false hall_comm (Pauli.xor a v) hv
      rw [Pauli.symp_xor_left] at h0
      cases ha : Pauli.symp a p <;> cases hv' : Pauli.symp v p <;> simp_all
    cases hap : Pauli.symp a p
    · have hA_zero : stepA j dag f = fun _ => (0 : DZ8) := by
        funext v
        apply Classical.byContradiction
        intro hne
        obtain ⟨hvp, hfv⟩ := hA_nonzero_cases v hne
        rcases hfv with hfv | hfv
        · have := hconst v (hsupp v hfv)
          rw [hap, hvp] at this; exact Bool.noConfusion this
        · have := hconst (Pauli.xor v p) (hsupp _ hfv)
          rw [Pauli.symp_xor_left, hvp, Pauli.symp_self, hap] at this
          exact Bool.noConfusion this
      have heval_eq : ∀ v,
          evalPauli rest (fun x => stepC j f x + stepA j dag f x) v =
          evalPauli rest (stepC j f) v := by
        intro v
        rw [evalPauli_add, hA_zero, evalPauli_zero, DZ8.add_zero]
      cases t with
      | zero =>
        refine ⟨[], Counting.Tree.empty, ?_⟩
        intro v hv
        rw [heval_eq] at hv
        exact False.elim (hv (evalPauli_small_scale_inA rest (hasScale_stepC j hscale) (by omega) v))
      | succ t' =>
        have hsuppC : ∀ v, stepC j f v ≠ 0 → v ∈ affineSpan a B :=
          fun v hv => hsupp v (hC_nonzero v hv).2
        obtain ⟨SC, hTrC, hCovC⟩ := ih (stepC j f) a B h a_so_far t'
          hiso hind hlen hsuppC (hasScale_stepC j hscale) (by omega)
        refine ⟨SC, Counting.Tree.onlyC hTrC, ?_⟩
        intro v hv
        rw [heval_eq] at hv
        exact hCovC v hv
    · have hC_zero : stepC j f = fun _ => (0 : DZ8) := by
        funext v
        apply Classical.byContradiction
        intro hne
        obtain ⟨hvp, hfv⟩ := hC_nonzero v hne
        have := hconst v (hsupp v hfv)
        rw [hap, hvp] at this; exact Bool.noConfusion this
      have heval_eq : ∀ v,
          evalPauli rest (fun x => stepC j f x + stepA j dag f x) v =
          evalPauli rest (stepA j dag f) v := by
        intro v
        rw [evalPauli_add, hC_zero, evalPauli_zero, DZ8.zero_add]
      by_cases hp_in : p ∈ span B
      · have hsuppA : ∀ v, stepA j dag f v ≠ 0 → v ∈ affineSpan a B := by
          intro v hv
          obtain ⟨_, hfv⟩ := hA_nonzero_cases v hv
          rcases hfv with hfv | hfv
          · exact hsupp v hfv
          · have hm := mem_affineSpan_iff.mp (hsupp _ hfv)
            rw [mem_affineSpan_iff]
            have hcl := span_xor_closed hm hp_in
            rwa [Pauli.xor_assoc, Pauli.xor_assoc v p p, Pauli.xor_self, Pauli.xor_zero] at hcl
        obtain ⟨SA, hTrA, hCovA⟩ := ih (stepA j dag f) a B h (a_so_far + 1) t
          hiso hind hlen hsuppA (hasScale_stepA j dag hscale) (by omega)
        refine ⟨SA, Counting.Tree.stay hTrA, ?_⟩
        intro v hv
        rw [heval_eq] at hv
        exact hCovA v hv
      · have hiso' : IsIsotropic (p :: B) := isIsotropic_cons hiso hall_comm
        have hind' : LinIndep (p :: B) := linIndep_cons_iff.mpr ⟨hind, hp_in⟩
        have hle_q : (p :: B).length ≤ q := isotropic_linIndep_le_q hiso' hind'
        simp only [List.length_cons] at hle_q
        have hh_pos : 1 ≤ h := by omega
        have hh_eq : h = (h - 1) + 1 := by omega
        have hsuppA : ∀ v, stepA j dag f v ≠ 0 → v ∈ affineSpan a (p :: B) := by
          intro v hv
          obtain ⟨_, hfv⟩ := hA_nonzero_cases v hv
          rcases hfv with hfv | hfv
          · rw [mem_affineSpan_iff, mem_span_cons]
            exact Or.inl (mem_affineSpan_iff.mp (hsupp v hfv))
          · rw [mem_affineSpan_iff, mem_span_cons]
            right
            have hm := mem_affineSpan_iff.mp (hsupp _ hfv)
            have heq : Pauli.xor p (Pauli.xor a v) = Pauli.xor a (Pauli.xor v p) := by
              rw [Pauli.xor_comm v p, ← Pauli.xor_assoc, Pauli.xor_comm p a, Pauli.xor_assoc]
            rwa [heq]
        obtain ⟨SA, hTrA, hCovA⟩ := ih (stepA j dag f) a (p :: B) (h - 1) (a_so_far + 1) t
          hiso' hind' (by simp only [List.length_cons]; omega) hsuppA
          (hasScale_stepA j dag hscale) (by omega)
        refine ⟨SA, ?_, ?_⟩
        · rw [hh_eq]; exact Counting.Tree.grow hTrA
        · intro v hv
          rw [heval_eq] at hv
          exact hCovA v hv

/-- Generalized Circuit-to-Tree induction for WitnessA d.
    NOTE: Unlike the rational-part version, NO odd-leaf parity drop is used: every leaf
    with a_so_far = 2*d + t >= 2*d (both even AND odd) is covered by Counting.Tree.leaf. -/
theorem circuit_cover_list_gen {q : Nat}
    (circ : Circuit q) (f : Pauli q → DZ8)
    (a : Pauli q) (B : List (Pauli q)) (h a_so_far d t : Nat)
    (hiso : IsIsotropic B) (hind : LinIndep B) (hlen : B.length + h = q)
    (hsupp : ∀ v, f v ≠ 0 → v ∈ affineSpan a B)
    (hscale : HasScale a_so_far f)
    (hbal : a_so_far + tCount circ = 2 * d + t) :
    ∃ S : List (Pauli q),
      Counting.Tree (2 ^ q) (tCount circ) t h S.length ∧
      ∀ v, DZ8.WitnessA d (evalPauli circ f v) → v ∈ S := by
  induction circ generalizing f a B h a_so_far t with
  | nil =>
    dsimp [tCount, evalPauli] at hbal ⊢
    refine ⟨affineSpan a B, ?_, ?_⟩
    · apply Counting.Tree.leaf
      rw [length_affineSpan, ← Nat.pow_add, hlen]
      exact Nat.le_refl _
    · intro v hv
      exact hsupp v (DZ8.witnessA_ne_zero hv)
  | cons g rest ih =>
    cases g with
    | clifford U hU =>
      let φ := cliffordSymp hU
      let φinv := φ.symm
      let f' := stepPauli (Gate.clifford U hU) f
      have hsupp' : ∀ v, f' v ≠ 0 → v ∈ affineSpan (φinv.toFun a) (B.map φinv.toFun) := by
        intro v hv
        dsimp [f', stepPauli] at hv
        have hfv : f (φ.toFun v) ≠ 0 := by
          intro h0; rw [h0, DZ8.mul_zero] at hv; exact hv rfl
        have hmem := hsupp (φ.toFun v) hfv
        have := (φinv.mem_affineSpan_map (a := a) (v := φ.toFun v) (B := B)).mpr hmem
        simpa [φinv, SymplecticMap.symm, φ.left_inv] using this
      exact ih f' (φinv.toFun a) (B.map φinv.toFun) h a_so_far t
        (φinv.isIsotropic_map hiso) (φinv.linIndep_map hind)
        (by rw [List.length_map]; exact hlen)
        hsupp' (hasScale_clifford hU hscale) (by simpa [tCount] using hbal)
    | tGate j =>
      exact tStep_cover_list_gen j false rest f a B h a_so_far d t
        hiso hind hlen hsupp hscale hbal
        (fun f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb' =>
          ih f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb')
    | tdgGate j =>
      exact tStep_cover_list_gen j true rest f a B h a_so_far d t
        hiso hind hlen hsupp hscale hbal
        (fun f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb' =>
          ih f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb')

/-- Root Circuit-to-Tree theorem for WitnessA d (including single-witness proof 2*d <= tCount). -/
theorem circuit_tree_of_witnessA {q d : Nat}
    (circ : Circuit q) (ψ_in : StateVec q)
    (hstab : HasStabilizerPauliSupport ψ_in)
    (W : List (Pauli q)) (hnd : W.Nodup) (hne : 0 < W.length)
    (hw : ∀ p ∈ W, DZ8.WitnessA d (pauliExp (evalCircuit circ ψ_in) p)) :
    ∃ (t L : Nat),
      tCount circ = 2 * d + t ∧
      Counting.Tree (2 ^ q) (tCount circ) t 0 L ∧
      W.length ≤ L := by
  obtain ⟨B0, hB0len, hB0iso, hB0ind, hB0supp, hB0int⟩ := hstab
  have hscale0 : HasScale 0 (pauliExp ψ_in) := by
    intro p
    obtain ⟨z, hz⟩ := hB0int p
    exact ⟨z, by rw [hz, DZ8.pow_zero, DZ8.mul_one]⟩
  have hs_ge : 2 * d ≤ tCount circ := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : 0 + tCount circ < 2 * d := by omega
    cases W with
    | nil => simp at hne
    | cons w0 _ =>
      have hw0 := hw w0 (List.mem_cons_self ..)
      rw [← evalPauli_pauliExp] at hw0
      exact hw0 (evalPauli_small_scale_inA circ hscale0 hlt' w0)
  let t := tCount circ - 2 * d
  have hsupp0 : ∀ v, pauliExp ψ_in v ≠ 0 → v ∈ affineSpan (Pauli.zero q) B0 := by
    intro v hv
    rw [mem_affineSpan_iff, Pauli.zero_xor]
    exact hB0supp v hv
  obtain ⟨S, hTree, hCov⟩ := circuit_cover_list_gen circ (pauliExp ψ_in) (Pauli.zero q) B0 0 0 d t
    hB0iso hB0ind (by omega) hsupp0 hscale0 (by omega)
  refine ⟨t, S.length, by omega, hTree, ?_⟩
  apply length_le_of_nodup_subset hnd
  intro p hp
  have hp' := hw p hp
  rw [← evalPauli_pauliExp] at hp'
  exact hCov p hp'

/-! ## 3. Generalized Arbitrary-Final-Workspace Predicates & Old-to-New Implications -/

/-- Exact unitary measurement-free Clifford+T preparation of ψ from a pure stabilizer
    input state, allowing an ARBITRARY fixed normalized pure final workspace χ_out
    (with any common phase absorbed into χ_out). -/
def PreparesStateGen {n : Nat} (ψ : StateVec n) (a : Nat) (circ : Circuit (n + a)) : Prop :=
  ∃ (ψ_in : StateVec (n + a)) (χ_out : StateVec a),
    IsStabilizerState ψ_in ∧
    inner χ_out χ_out = 1 ∧
    evalCircuit circ ψ_in = tensorState ψ χ_out

/-- Exact unitary measurement-free Clifford+T implementation of C^{n-1} X with pure stabilizer
    initial workspace φ_in and an ARBITRARY fixed normalized pure output workspace χ_out
    independent of the data input α (absorbing any global phase into χ_out). -/
def ImplementsMCTGen (n a : Nat) (hn : 1 ≤ n) (circ : Circuit (n + a)) : Prop :=
  ∃ (φ_in χ_out : StateVec a),
    IsStabilizerState φ_in ∧
    inner χ_out χ_out = 1 ∧
    ∀ α : StateVec n,
      evalCircuit circ (tensorState α φ_in) = tensorState (applyMCT n hn α) χ_out

/-- Exact unitary measurement-free Clifford+T implementation of CMP_k with pure stabilizer
    initial workspace φ_in and an ARBITRARY fixed normalized pure output workspace χ_out
    independent of the data input α (absorbing any global phase into χ_out). -/
def ImplementsCMPGen (k a : Nat) (circ : Circuit (2 * k + 1 + a)) : Prop :=
  ∃ (φ_in χ_out : StateVec a),
    IsStabilizerState φ_in ∧
    inner χ_out χ_out = 1 ∧
    ∀ α : StateVec (2 * k + 1),
      evalCircuit circ (tensorState α φ_in) = tensorState (applyCMP k α) χ_out

theorem preparesState_to_gen {n a : Nat} {ψ : StateVec n} {circ : Circuit (n + a)}
    (h : PreparesState ψ a circ) : PreparesStateGen ψ a circ := by
  obtain ⟨ψ_in, φ_out, ζ, hψ_in, hφ_out, hζ, heval⟩ := h
  refine ⟨ψ_in, scaleVec ζ φ_out, hψ_in,
          inner_scaleVec_unit hζ (isStabilizer_inner_self hφ_out), ?_⟩
  rw [heval, scaleVec_tensorState_right]

theorem implementsMCT_to_gen {n a : Nat} {hn : 1 ≤ n} {circ : Circuit (n + a)}
    (h : ImplementsMCT n a hn circ) : ImplementsMCTGen n a hn circ := by
  obtain ⟨φ_in, φ_out, ζ, hφ_in, hφ_out, hζ, heval⟩ := h
  refine ⟨φ_in, scaleVec ζ φ_out, hφ_in,
          inner_scaleVec_unit hζ (isStabilizer_inner_self hφ_out), ?_⟩
  intro α
  rw [heval α, scaleVec_tensorState_right]

theorem implementsCMP_to_gen {k a : Nat} {circ : Circuit (2 * k + 1 + a)}
    (h : ImplementsCMP k a circ) : ImplementsCMPGen k a circ := by
  obtain ⟨φ_in, φ_out, ζ, hφ_in, hφ_out, hζ, heval⟩ := h
  refine ⟨φ_in, scaleVec ζ φ_out, hφ_in,
          inner_scaleVec_unit hζ (isStabilizer_inner_self hφ_out), ?_⟩
  intro α
  rw [heval α, scaleVec_tensorState_right]

/-- Slice extraction for MCT: on input |0⟩^{⊗ n} ⊗ φ_in (n >= 2), the phase-adjusted output
    workspace χ_out is literally the x = 0 data slice of the DZ8 joint output state. -/
theorem zeroDataSlice_mctGen {n a : Nat} (hn : 2 ≤ n) {circ : Circuit (n + a)}
    {φ_in χ_out : StateVec a}
    (heval : evalCircuit circ (tensorState (ketZero n) φ_in) =
             tensorState (applyMCT n (by omega) (ketZero n)) χ_out) :
    zeroDataSlice (evalCircuit circ (tensorState (ketZero n) φ_in)) = χ_out := by
  rw [heval, applyMCT_ketZero hn, zeroDataSlice_tensorState_ketZero]

/-- Slice extraction for CMP_k: on input |0⟩^{⊗ (2k+1)} ⊗ φ_in, the phase-adjusted output
    workspace χ_out is literally the x = 0 data slice of the DZ8 joint output state. -/
theorem zeroDataSlice_cmpGen {k a : Nat} {circ : Circuit (2 * k + 1 + a)}
    {φ_in χ_out : StateVec a}
    (heval : evalCircuit circ (tensorState (ketZero (2 * k + 1)) φ_in) =
             tensorState (applyCMP k (ketZero (2 * k + 1))) χ_out) :
    zeroDataSlice (evalCircuit circ (tensorState (ketZero (2 * k + 1)) φ_in)) = χ_out := by
  rw [heval, applyCMP_ketZero k, zeroDataSlice_tensorState_ketZero]

/-! ## 4. One-Call Reductions & End-to-End Unconditional Arbitrary-Workspace Bounds -/

theorem mctGen_implies_preparesGen_stateJn {n a : Nat} (hn : 1 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCTGen n a hn circ) :
    ∃ circ' : Circuit (n + a),
      tCount circ' = tCount circ ∧
      PreparesStateGen (stateJn n) a circ' := by
  obtain ⟨φ_in, χ_out, hφ_in, hχ_norm, heval⟩ := himp
  let targetIdx : Fin (n + a) := ⟨n - 1, by omega⟩
  let hGate : Gate (n + a) := Gate.clifford (hadamard targetIdx) (isClifford_hadamard targetIdx)
  let circ' : Circuit (n + a) := circ ++ [hGate]
  refine ⟨circ', ?_, ?_⟩
  · rw [tCount_append]; simp [hGate, tCount]
  · let α := applyLowH n (n - 1) (by omega) (ketZero n)
    have hψ_in_stab : IsStabilizerState (tensorState α φ_in) := by
      obtain ⟨C_in, hC_in, rfl⟩ := hφ_in
      have h0 : IsStabilizerState (tensorState (ketZero n) (C_in (ketZero a))) := by
        rw [← liftRight_tensorState hC_in, tensorState_ketZero]
        exact isStabilizer_clifford (isClifford_liftRight n hC_in) (isStabilizer_ketZero (n + a))
      have h1 := isStabilizer_applyLowH (n + a) (n - 1) (by omega) h0
      rwa [applyLowH_tensorState (n - 1) (by omega)] at h1
    refine ⟨tensorState α φ_in, χ_out, hψ_in_stab, hχ_norm, ?_⟩
    rw [evalCircuit_append, heval α]
    dsimp [evalCircuit, applyGate, hGate]
    rw [hadamard_tensorState_low ⟨n - 1, by omega⟩, hadamard_mct_init_eq_stateJn hn]

theorem cmpGen_implies_preparesGen_cmpPhaseState {k a : Nat} {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMPGen k a circ) :
    ∃ circ' : Circuit (2 * k + 1 + a),
      tCount circ' = tCount circ ∧
      PreparesStateGen (cmpPhaseState k) a circ' := by
  obtain ⟨φ_in, χ_out, hφ_in, hχ_norm, heval⟩ := himp
  let hIdx : Fin (2 * k + 1 + a) := ⟨2 * k, by omega⟩
  let hGate : Gate (2 * k + 1 + a) := Gate.clifford (hadamard hIdx) (isClifford_hadamard hIdx)
  let xPauli : Pauli (2 * k + 1 + a) := tensorPauli (yComplementPauli k) (Pauli.zero a)
  let xGate : Gate (2 * k + 1 + a) := Gate.clifford (applyPauli xPauli) (isClifford_applyPauli xPauli)
  let circ' := circ ++ [hGate, xGate]
  refine ⟨circ', ?_, ?_⟩
  · rw [tCount_append]; simp [hGate, xGate, tCount]
  · let α := applyLowH (2 * k + 1) (2 * k) (by omega) (ketZero (2 * k + 1))
    have hψ_in_stab : IsStabilizerState (tensorState α φ_in) := by
      obtain ⟨C_in, hC_in, rfl⟩ := hφ_in
      have h0 : IsStabilizerState (tensorState (ketZero (2 * k + 1)) (C_in (ketZero a))) := by
        rw [← liftRight_tensorState hC_in, tensorState_ketZero]
        exact isStabilizer_clifford (isClifford_liftRight (2 * k + 1) hC_in)
          (isStabilizer_ketZero (2 * k + 1 + a))
      have h1 := isStabilizer_applyLowH (2 * k + 1 + a) (2 * k) (by omega) h0
      rwa [applyLowH_tensorState (2 * k) (by omega)] at h1
    refine ⟨tensorState α φ_in, χ_out, hψ_in_stab, hχ_norm, ?_⟩
    rw [evalCircuit_append, heval α]
    dsimp [evalCircuit, applyGate, hGate, xGate]
    rw [hadamard_tensorState_low ⟨2 * k, by omega⟩,
        applyPauli_tensorState_low (yComplementPauli k),
        clifford_cmp_init_eq_cmpPhaseState k]

/-- End-to-end arbitrary-final-workspace theorem for preparing |J_n⟩ (n >= 3):
    closes Counting.Covers (n - 2) (tCount circ). -/
theorem stateJn_gen_covers {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (hprep : PreparesStateGen (stateJn n) a circ) :
    Counting.Covers (n - 2) (tCount circ) := by
  obtain ⟨ψ_in, χ_out, hψ_in, hχ_norm, heval⟩ := hprep
  obtain ⟨W, hWnd, hWlen, hWwit⟩ :=
    arbitrary_workspace_witness_lift hχ_norm (toffoliWitness n) (nodup_toffoliWitness n)
      (fun _ hp => mem_toffoliWitness_odd_div_pow2 hn hp)
  have hWlen_ge : (2 ^ n - 1) * 2 ^ (n - 1) * 2 ^ a ≤ W.length := by
    rwa [length_toffoliWitness (by omega)] at hWlen
  have hWpos : 0 < W.length := by
    have h1 : 1 ≤ 2 ^ n - 1 := by
      have : 8 ≤ 2 ^ n := calc
        8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    have hpos_low : 0 < (2 ^ n - 1) * 2 ^ (n - 1) * 2 ^ a :=
      Nat.mul_pos (Nat.mul_pos h1 (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    omega
  have hWcirc : ∀ p ∈ W, DZ8.WitnessA (n - 2) (pauliExp (evalCircuit circ ψ_in) p) := by
    intro p hp; rw [heval]; exact hWwit p hp
  obtain ⟨t, L, hs_eq, hTree, hWleL⟩ :=
    circuit_tree_of_witnessA circ ψ_in (stabilizerState_hasPauliSupport hψ_in)
      W hWnd hWpos hWcirc
  refine ⟨2 ^ (n + a), L, t, Nat.pow_pos (by decide), hs_eq, hTree, ?_⟩
  have hn_eq : (n - 2) + 2 = n := by omega
  rw [hn_eq]
  have h2pow : 2 ^ (n + a) = 2 * (2 ^ (n - 1) * 2 ^ a) := by
    rw [Nat.pow_add]
    have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hsplit, Nat.mul_assoc]
  have hLHS : 2 ^ (n + a) * (2 ^ n - 1) = 2 * ((2 ^ n - 1) * 2 ^ (n - 1) * 2 ^ a) := by
    rw [h2pow]; ac_rfl
  rw [hLHS]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans hWlen_ge hWleL)

/-- End-to-end arbitrary-final-workspace theorem for C^{n-1} X (n >= 3):
    closes Counting.Covers (n - 2) (tCount circ). -/
theorem toffoli_gen_covers {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCTGen n a (by omega) circ) :
    Counting.Covers (n - 2) (tCount circ) := by
  obtain ⟨circ', ht_eq, hprep⟩ := mctGen_implies_preparesGen_stateJn (by omega) himp
  rw [← ht_eq]
  exact stateJn_gen_covers hn hprep

/-- End-to-end arbitrary-final-workspace theorem for preparing |Φ_k⟩ (k >= 2):
    closes Counting.Covers k (tCount circ). -/
theorem cmpPhaseState_gen_covers {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (hprep : PreparesStateGen (cmpPhaseState k) a circ) :
    Counting.Covers k (tCount circ) := by
  obtain ⟨ψ_in, χ_out, hψ_in, hχ_norm, heval⟩ := hprep
  obtain ⟨Wf, hWf_nd, hWf_len, hWf_odd⟩ := cmpPhaseState_odd_div_pow2_witness k hk
  obtain ⟨W, hWnd, hWlen, hWwit⟩ :=
    arbitrary_workspace_witness_lift hχ_norm Wf hWf_nd hWf_odd
  have hWlen_ge : (2 ^ (k + 2) - 1) * 2 ^ (2 * k) * 2 ^ a ≤ W.length := by
    rwa [hWf_len] at hWlen
  have hWpos : 0 < W.length := by
    have h1 : 1 ≤ 2 ^ (k + 2) - 1 := by
      have : 16 ≤ 2 ^ (k + 2) := calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpos_low : 0 < (2 ^ (k + 2) - 1) * 2 ^ (2 * k) * 2 ^ a :=
      Nat.mul_pos (Nat.mul_pos h1 (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    omega
  have hWcirc : ∀ p ∈ W, DZ8.WitnessA k (pauliExp (evalCircuit circ ψ_in) p) := by
    intro p hp; rw [heval]; exact hWwit p hp
  obtain ⟨t, L, hs_eq, hTree, hWleL⟩ :=
    circuit_tree_of_witnessA circ ψ_in (stabilizerState_hasPauliSupport hψ_in)
      W hWnd hWpos hWcirc
  refine ⟨2 ^ (2 * k + 1 + a), L, t, Nat.pow_pos (by decide), hs_eq, hTree, ?_⟩
  have h2pow : 2 ^ (2 * k + 1 + a) = 2 * (2 ^ (2 * k) * 2 ^ a) := by
    rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
  have hLHS : 2 ^ (2 * k + 1 + a) * (2 ^ (k + 2) - 1) = 2 * ((2 ^ (k + 2) - 1) * 2 ^ (2 * k) * 2 ^ a) := by
    rw [h2pow]; ac_rfl
  rw [hLHS]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans hWlen_ge hWleL)

/-- End-to-end arbitrary-final-workspace theorem for CMP_k (k >= 2):
    closes Counting.Covers k (tCount circ). -/
theorem comparator_gen_covers {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMPGen k a circ) :
    Counting.Covers k (tCount circ) := by
  obtain ⟨circ', ht_eq, hprep⟩ := cmpGen_implies_preparesGen_cmpPhaseState himp
  rw [← ht_eq]
  exact cmpPhaseState_gen_covers hk hprep

/-! ## 5. Recovered Unitary Headline Theorems (Linear, Universal 2d+2, and Toffoli Table) -/

theorem stateJn_gen_linear_lower_bound {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (hprep : PreparesStateGen (stateJn n) a circ) :
    111 * (n - 2) < 50 * tCount circ :=
  Counting.toffoliLinear (stateJn_gen_covers hn hprep)

theorem toffoli_gen_linear_lower_bound {n a : Nat} (hn : 3 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCTGen n a (by omega) circ) :
    111 * (n - 2) < 50 * tCount circ :=
  Counting.toffoliLinear (toffoli_gen_covers hn himp)

theorem toffoli_gen_ge_two_n_minus_two {n a : Nat} (hn : 4 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCTGen n a (by omega) circ) :
    2 * n - 2 ≤ tCount circ := by
  have h := covers_ge_two_mul_add_two (by omega : 2 ≤ n - 2) (toffoli_gen_covers (by omega) himp)
  omega

theorem toffoli_gen_8_lower_bound {a : Nat} {circ : Circuit (8 + a)}
    (himp : ImplementsMCTGen 8 a (by decide) circ) :
    15 ≤ tCount circ :=
  Counting.eight (toffoli_gen_covers (by decide) himp)

theorem toffoli_gen_16_lower_bound {a : Nat} {circ : Circuit (16 + a)}
    (himp : ImplementsMCTGen 16 a (by decide) circ) :
    33 ≤ tCount circ :=
  Counting.sixteen (toffoli_gen_covers (by decide) himp)

theorem toffoli_gen_32_lower_bound {a : Nat} {circ : Circuit (32 + a)}
    (himp : ImplementsMCTGen 32 a (by decide) circ) :
    68 ≤ tCount circ :=
  Counting.thirtyTwo (toffoli_gen_covers (by decide) himp)

theorem toffoli_gen_64_lower_bound {a : Nat} {circ : Circuit (64 + a)}
    (himp : ImplementsMCTGen 64 a (by decide) circ) :
    139 ≤ tCount circ :=
  Counting.sixtyFour (toffoli_gen_covers (by decide) himp)

theorem comparator_gen_linear_lower_bound {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMPGen k a circ) :
    111 * k < 50 * tCount circ :=
  Counting.toffoliLinear (comparator_gen_covers hk himp)

theorem comparator_gen_beats_nullity {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMPGen k a circ) :
    2 * k + 2 ≤ tCount circ :=
  covers_ge_two_mul_add_two hk (comparator_gen_covers hk himp)

end Paper2Bounds
