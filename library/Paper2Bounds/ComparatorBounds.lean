/- Machine-checked verification of Astra's Priority 4 reversible k-bit comparator
   improvement (Comparator.md, 19 Dec 2026):
   1. Exact proof that every Pauli operator P_p is an exact Clifford unitary.
   2. Exact Walsh-transform denominator count for the k-bit carry f_k(x, y) = (-1)^{[x+y ≥ 2^k]}:
      exactly 2^(k+1) frequencies attain reduced denominator 2^k (for all k ≥ 1).
   3. Exact maximal-denominator Pauli count for the (2k+1)-qubit controlled-carry phase state
      |Φ_k⟩ = 2^{-(2k+1)/2} ∑_{x,y,z} (-1)^{z · c_k(x,y)} |x, y, z⟩:
      L_{≥ k}(|Φ_k⟩) = (2^(k+2) - 1) * 2^(2k) for all k ≥ 2.
   4. Exact 1-call Clifford reduction from any clean-ancilla unitary implementation of the
      reversible k-bit comparator CMP_k |x, y, z⟩ = |x, y, z ⊕ [x > y]⟩ to preparing |Φ_k⟩,
      plus the algebraic carry recursion c_{k+1}(x + 2^k p, y + 2^k q) = pq ⊕ (p ⊕ q) c_k(x, y).
   5. Unconditional machine-checked theorems for EVERY k ≥ 2:
      - comparator_covers : ImplementsCMP k a circ → Counting.Covers k (tCount circ)
      - comparator_linear_lower_bound : 111 * k < 50 * tCount circ
      - comparator_beats_nullity : 2 * k + 2 ≤ tCount circ  (strictly > 2k + 1 for ALL k ≥ 2!)
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.MainTheorems

namespace Paper2Bounds

/-! ## 1. Every Hermitian Pauli Operator Is an Exact Clifford Unitary -/

theorem applyPauli_self {q : Nat} (p : Pauli q) (ψ : StateVec q) :
    applyPauli p (applyPauli p ψ) = ψ := by
  funext y
  dsimp [applyPauli]
  have hcancel : (⟨(y.val ^^^ p.x) ^^^ p.x,
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow y.isLt p.hx) p.hx⟩ : Fin (2 ^ q)) = y := by
    apply Fin.ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel, ← DZ8.mul_assoc]
  have hph : pauliPhase p y.val * pauliPhase p (y.val ^^^ p.x) = 1 := by
    unfold pauliPhase
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hip : DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.iPow (popcount q (p.x &&& p.z)) =
        DZ8.sign (parity q (p.x &&& p.z)) := by
      rw [← DZ8.iPow_add, ← Nat.two_mul, iPow_two_mul, parity_eq_popcount_mod2]
    have hsg : DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) * DZ8.sign (parity q (p.z &&& y.val)) =
        DZ8.sign (parity q (p.x &&& p.z)) := by
      rw [← DZ8.sign_xor, parity_and_xor_right, Nat.and_comm p.z p.x]
      congr 1
      cases parity q (p.z &&& y.val) <;> cases parity q (p.x &&& p.z) <;> rfl
    calc
      DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) *
        (DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.sign (parity q (p.z &&& y.val)))
          = (DZ8.iPow (popcount q (p.x &&& p.z)) * DZ8.iPow (popcount q (p.x &&& p.z))) *
            (DZ8.sign (parity q (p.z &&& (y.val ^^^ p.x))) * DZ8.sign (parity q (p.z &&& y.val))) := by
            ac_rfl
      _   = DZ8.sign (parity q (p.x &&& p.z)) * DZ8.sign (parity q (p.x &&& p.z)) := by
            rw [hip, hsg]
      _   = 1 := DZ8.sign_mul_self _
  rw [hph, DZ8.one_mul]

theorem isClifford_applyPauli {q : Nat} (p : Pauli q) : IsCliffordOp (applyPauli p) := by
  refine ⟨applyPauli p, fun φ ψ => (applyPauli_hermitian p φ ψ).symm, applyPauli_self p, applyPauli_self p, ?_⟩
  intro r
  refine ⟨r, Pauli.symp p r, fun ψ => ?_⟩
  rw [applyPauli_comm p r (applyPauli p ψ), applyPauli_self]

/-! ## 2. Exact dp(r, 1, 0) Formula: Strictly Beating 2k + 1 for Every k ≥ 2 -/

theorem dp_zero_h0 (r : Nat) : Counting.dp r 0 0 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Counting.dp, Counting.branch, ih]

theorem dp_zero_h1 {r : Nat} (hr : 1 ≤ r) : Counting.dp r 0 1 = 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r' =>
      conv => lhs; unfold Counting.dp
      simp only [Counting.branch, dp_zero_h0, ih (by omega : 1 ≤ r' + 1)]
      decide

theorem dp_one_h0 {r : Nat} (hr : 1 ≤ r) : Counting.dp r 1 0 = 2 * r + 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r' =>
      conv => lhs; unfold Counting.dp
      simp only [Counting.branch, dp_zero_h0, dp_zero_h1 (by omega : 1 ≤ r' + 1),
                 ih (by omega : 1 ≤ r' + 1)]
      omega

/-- Direct consequence of Counting.Covers: for every d ≥ 2, s ≥ 2*d + 2!
    (At d = k this strictly beats the unitary stabilizer nullity 2k + 1 for EVERY k ≥ 2;
     at d = n - 2 for Toffoli this gives s ≥ 2n - 2 for every n ≥ 4.) -/
theorem covers_ge_two_mul_add_two {d s : Nat} (hd : 2 ≤ d) (p : Counting.Covers d s) :
    2 * d + 2 ≤ s := by
  have hsmall : 2 * Counting.dp (2 * d + 1) 1 0 < (2 ^ (d + 2) - 1) * 2 ^ 1 := by
    rw [dp_one_h0 (by omega)]
    have hpow : 8 * d + 8 < 2 ^ (d + 3) := by
      clear p
      induction d with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => decide
          | succ m'' =>
            have hprev : 8 * (m'' + 1 + 1) + 8 < 2 ^ (m'' + 1 + 1 + 3) := ih (by omega)
            have hstep : 2 ^ (m'' + 1 + 1 + 1 + 3) = 2 * 2 ^ (m'' + 1 + 1 + 3) := by
              rw [show m'' + 1 + 1 + 1 + 3 = (m'' + 1 + 1 + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            omega
    have hmul : (2 ^ (d + 2) - 1) * 2 ^ 1 = 2 ^ (d + 3) - 2 := by
      have hpos : 1 ≤ 2 ^ (d + 2) := Nat.pow_pos (by decide)
      have h1 : 2 ^ (d + 3) = 2 ^ (d + 2) * 2 := by
        rw [show d + 3 = (d + 2) + 1 by omega, Nat.pow_succ]
      omega
    omega
  have hlt := Counting.exclude p 1 hsmall
  omega

/-! ## 3. Binary Carry Function, Exact Carry Recursion, and Bit-Complement Identity -/

/-- k-bit addition carry bit c_k(x, y) = [x + y ≥ 2^k] for x, y < 2^k. -/
def carryBit (k x y : Nat) : Bool := decide (2 ^ k ≤ x + y)

/-- k-bit strict comparison [x > y]. -/
def cmpGt (x y : Nat) : Bool := decide (y < x)

/-- Complementing y (< 2^k) converts strict comparison [x > y] to carry [x + ȳ ≥ 2^k]. -/
theorem cmpGt_eq_carryBit_complement {k x y : Nat} (_hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    cmpGt x (y ^^^ (2 ^ k - 1)) = carryBit k x y := by
  have hcomp : y ^^^ (2 ^ k - 1) = 2 ^ k - 1 - y := by
    have hbit : ∀ (m v : Nat), v < 2 ^ m → ∀ i,
        (2 ^ m - 1 - v).testBit i = if i < m then !v.testBit i else false := by
      intro m
      induction m with
      | zero =>
        intro v hv i
        have hv0 : v = 0 := by omega
        subst hv0; simp
      | succ m ih =>
        intro v hv i
        by_cases hlow : v < 2 ^ m
        · have hsub : 2 ^ (m + 1) - 1 - v = (2 ^ m - 1 - v) + 2 ^ m := by
            rw [Nat.pow_succ]; omega
          rw [hsub, testBit_add_two_pow_of_lt (by omega : 2 ^ m - 1 - v < 2 ^ m)]
          by_cases him : i = m
          · subst him
            have hvm : v.testBit i = false := Nat.testBit_lt_two_pow hlow
            simp [hvm]
          · simp only [him, ↓reduceIte, ih v hlow i]
            by_cases hil : i < m
            · have hlt2 : i < m + 1 := by omega
              simp [hil, hlt2]
            · have hge2 : ¬ i < m + 1 := by omega
              simp [hil, hge2]
        · have hv' : v - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hv; omega
          have hsub : 2 ^ (m + 1) - 1 - v = 2 ^ m - 1 - (v - 2 ^ m) := by
            rw [Nat.pow_succ]; omega
          have hv_eq : v = (v - 2 ^ m) + 2 ^ m := by omega
          rw [hsub, ih (v - 2 ^ m) hv' i]
          conv => rhs; rw [hv_eq, testBit_add_two_pow_of_lt hv']
          by_cases him : i = m
          · subst him; simp
          · by_cases hil : i < m
            · have hlt2 : i < m + 1 := by omega
              simp [him, hil, hlt2]
            · have hge2 : ¬ i < m + 1 := by omega
              simp [hil, hge2]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, hbit k y hy i]
    by_cases hi : i < k
    · simp [hi]
    · have hge : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : y.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hge)
      have h2 : (2 ^ k - 1).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega) hge)
      simp [hi, h1, h2]
  rw [hcomp]
  unfold cmpGt carryBit
  by_cases h : 2 ^ k ≤ x + y
  · have hlt : 2 ^ k - 1 - y < x := by omega
    simp [h, hlt]
  · have hge : ¬ 2 ^ k - 1 - y < x := by omega
    simp [h, hge]

/-- Exact top-bit carry recursion (used in both Astra's Clifford equivalence and Walsh induction):
    c_{k+1}(x + 2^k p, y + 2^k q) = (p && q) ^^ ((p ^^ q) && c_k(x, y)). -/
theorem carryBit_succ {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (p q : Bool) :
    carryBit (k + 1) (x + (if p then 2 ^ k else 0)) (y + (if q then 2 ^ k else 0)) =
      ((p && q) ^^ ((p ^^ q) && carryBit k x y)) := by
  unfold carryBit
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  cases p <;> cases q
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.and_false, Bool.xor_false,
               Bool.false_and]
    have : ¬ 2 ^ (k + 1) ≤ x + y := by omega
    simp [this]
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_and, Bool.false_xor,
               Bool.true_and]
    by_cases h : 2 ^ k ≤ x + y <;> simp [h, h2] <;> omega
  · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.and_false, Bool.xor_false,
               Bool.false_xor, Bool.true_and]
    by_cases h : 2 ^ k ≤ x + y <;> simp [h, h2] <;> omega
  · simp only [↓reduceIte, Bool.and_self, Bool.xor_self, Bool.false_and, Bool.xor_false]
    have : 2 ^ (k + 1) ≤ x + 2 ^ k + (y + 2 ^ k) := by omega
    simp [this]

/-! ## 4. Exact Unphased Walsh Sums and Maximal-Denominator Counts -/

/-- Exact integer Walsh transform of f_k(x, y) = (-1)^{c_k(x, y)} on 2k bits:
    W_int(k, bx, by) = ∑_{x < 2^k} ∑_{y < 2^k} (-1)^{c_k(x, y) ⊕ (bx · x) ⊕ (by · y)}.
    Normalized Walsh coefficient is W_int / 2^(2k); maximal denominator 2^k means
    2^k | W_int and (W_int / 2^k) is odd (equivalently v_2(W_int) = k). -/
def carryWalshInt (k bx by_ : Nat) : Int :=
  listSumInt (finList (2 ^ k)) fun x =>
    listSumInt (finList (2 ^ k)) fun y =>
      signInt (carryBit k x.val y.val ^^ parity k (bx &&& x.val) ^^ parity k (by_ &&& y.val))

/-- Helper: integer Walsh character sum ∑_{x < 2^k} (-1)^{b · x} = 2^k if b = 0 else 0. -/
theorem listSumInt_walsh {k b : Nat} (hb : b < 2 ^ k) :
    listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (b &&& x.val))) =
      if b = 0 then (2 : Int) ^ k else 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte]
    have h1 : listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (0 &&& x.val))) =
        listSumInt (finList (2 ^ k)) (fun _ => (1 : Int)) :=
      listSumInt_congr (fun x _ => by rw [Nat.zero_and, parity_zero_val]; rfl)
    rw [h1, listSumInt_const, finList_length]; simp
  · simp only [hb0, ↓reduceIte]
    obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero hb hb0
    have he : 2 ^ j.val < 2 ^ k := Nat.pow_lt_pow_right (by decide) j.isLt
    let flip : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨x.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow x.isLt he⟩
    have hflip_inj : Function.Injective flip := by
      intro u v h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp [flip] at hv
      have := congrArg (· ^^^ 2 ^ j.val) hv
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    have hperm : listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (b &&& x.val))) =
        listSumInt ((finList (2 ^ k)).map flip) (fun x => signInt (parity k (b &&& x.val))) := by
      apply listSumInt_perm_eq (nodup_finList (2 ^ k))
        (nodup_map_of_inj hflip_inj (nodup_finList (2 ^ k)))
      intro x
      constructor
      · intro _
        rw [List.mem_map]
        exact ⟨flip x, mem_finList _, by
          apply Fin.ext; dsimp [flip]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
      · intro _; exact mem_finList x
    have hneg : listSumInt ((finList (2 ^ k)).map flip) (fun x => signInt (parity k (b &&& x.val))) =
        -listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (b &&& x.val))) := by
      rw [listSumInt_map]
      have hcongr : listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (b &&& (flip x).val))) =
          listSumInt (finList (2 ^ k)) (fun x => (-1 : Int) * signInt (parity k (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        dsimp [flip]
        rw [parity_and_xor_right, parity_and_two_pow j.isLt, hj, signInt_xor]
        cases parity k (b &&& x.val) <;> decide
      rw [hcongr, listSumInt_mul_left]
      omega
    omega

/-- Splitting a listSumInt over finList (2^(k+1)) into low half x < 2^k and high half x + 2^k. -/
theorem listSumInt_finList_pow2_succ (k : Nat) (f : Fin (2 ^ (k + 1)) → Int) :
    listSumInt (finList (2 ^ (k + 1))) f =
    listSumInt (finList (2 ^ k)) (fun x =>
      f ⟨x.val, by rw [Nat.pow_succ]; omega⟩ +
      f ⟨x.val + 2 ^ k, by rw [Nat.pow_succ]; omega⟩) := by
  let L0 : List (Fin (2 ^ (k + 1))) := (finList (2 ^ k)).map fun x => ⟨x.val, by rw [Nat.pow_succ]; omega⟩
  let L1 : List (Fin (2 ^ (k + 1))) := (finList (2 ^ k)).map fun x => ⟨x.val + 2 ^ k, by rw [Nat.pow_succ]; omega⟩
  have hnd : (L0 ++ L1).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) (nodup_finList (2 ^ k)),
            nodup_map_of_inj (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) (nodup_finList (2 ^ k)),
            ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_map] at hu hv
    obtain ⟨a, _, rfl⟩ := hu
    obtain ⟨b, _, hEq⟩ := hv
    have := congrArg Fin.val hEq
    dsimp at this
    omega
  have hiff : ∀ z : Fin (2 ^ (k + 1)), z ∈ finList (2 ^ (k + 1)) ↔ z ∈ L0 ++ L1 := by
    intro z
    constructor
    · intro _
      rw [List.mem_append, List.mem_map, List.mem_map]
      by_cases hlt : z.val < 2 ^ k
      · left; exact ⟨⟨z.val, hlt⟩, mem_finList _, Fin.ext rfl⟩
      · right
        have hsub : z.val - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at z; omega
        exact ⟨⟨z.val - 2 ^ k, hsub⟩, mem_finList _, Fin.ext (by dsimp; omega)⟩
    · intro _; exact mem_finList z
  rw [listSumInt_perm_eq (nodup_finList _) hnd hiff f,
      listSumInt_append, listSumInt_map, listSumInt_map, listSumInt_add]

/-- Exact recursion for the integer Walsh transform of carryBit (k + 1):
    Splitting bx = bx' + 2^k tx, by_ = by' + 2^k ty (bx', by' < 2^k):
    - If tx = ty: carryWalshInt (k+1) bx by_ = 2 * (-1)^tx * carryWalshInt k bx' by'
    - If tx ≠ ty: carryWalshInt (k+1) bx by_ = 2 * (if bx' = 0 ∧ by' = 0 then 2^(2k) else 0). -/
theorem carryWalshInt_succ {k bx' by' : Nat} (hbx : bx' < 2 ^ k) (hby : by' < 2 ^ k)
    (tx ty : Bool) :
    carryWalshInt (k + 1) (bx' + if tx then 2 ^ k else 0) (by' + if ty then 2 ^ k else 0) =
      if tx = ty then
        2 * signInt tx * carryWalshInt k bx' by'
      else
        if bx' = 0 ∧ by' = 0 then 2 * ((2 : Int) ^ k * (2 : Int) ^ k) else 0 := by
  unfold carryWalshInt
  rw [listSumInt_finList_pow2_succ]
  have hinner : ∀ x : Fin (2 ^ k),
      (listSumInt (finList (2 ^ (k + 1))) fun y =>
          signInt (carryBit (k + 1) x.val y.val ^^
                   parity (k + 1) ((bx' + if tx then 2 ^ k else 0) &&& x.val) ^^
                   parity (k + 1) ((by' + if ty then 2 ^ k else 0) &&& y.val))) +
      (listSumInt (finList (2 ^ (k + 1))) fun y =>
          signInt (carryBit (k + 1) (x.val + 2 ^ k) y.val ^^
                   parity (k + 1) ((bx' + if tx then 2 ^ k else 0) &&& (x.val + 2 ^ k)) ^^
                   parity (k + 1) ((by' + if ty then 2 ^ k else 0) &&& y.val))) =
      listSumInt (finList (2 ^ k)) fun y =>
        signInt (parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) *
        (if tx = ty then 2 * signInt tx * signInt (carryBit k x.val y.val) else 2) := by
    intro x
    rw [listSumInt_finList_pow2_succ, listSumInt_finList_pow2_succ, ← listSumInt_add]
    apply listSumInt_congr
    intro y _
    -- Evaluate parity (k+1) on the 4 top-bit choices (p, q) ∈ {false, true}^2
    have hpar_bit : ∀ (b' v : Nat) (tb pv : Bool), b' < 2 ^ k → v < 2 ^ k →
        parity (k + 1) ((b' + if tb then 2 ^ k else 0) &&& (v + if pv then 2 ^ k else 0)) =
        (parity k (b' &&& v) ^^ (tb && pv)) := by
      intro b' v tb pv hb' hv
      simp only [parity, Nat.testBit_and]
      have hlow : parity k ((b' + if tb then 2 ^ k else 0) &&& (v + if pv then 2 ^ k else 0)) =
          parity k (b' &&& v) := by
        apply parity_congr
        intro j hj
        rw [Nat.testBit_and, Nat.testBit_and]
        have h1 : (b' + if tb then 2 ^ k else 0).testBit j = b'.testBit j := by
          cases tb
          · simp
          · simp only [↓reduceIte, testBit_add_two_pow_of_lt hb']
            have hne : j ≠ k := by omega
            simp [hne]
        have h2 : (v + if pv then 2 ^ k else 0).testBit j = v.testBit j := by
          cases pv
          · simp
          · simp only [↓reduceIte, testBit_add_two_pow_of_lt hv]
            have hne : j ≠ k := by omega
            simp [hne]
        rw [h1, h2]
      have htop1 : (b' + if tb then 2 ^ k else 0).testBit k = tb := by
        cases tb
        · simp [Nat.testBit_lt_two_pow hb']
        · simp [testBit_add_two_pow_of_lt hb']
      have htop2 : (v + if pv then 2 ^ k else 0).testBit k = pv := by
        cases pv
        · simp [Nat.testBit_lt_two_pow hv]
        · simp [testBit_add_two_pow_of_lt hv]
      rw [hlow, htop1, htop2]
    have h00 := carryBit_succ x.isLt y.isLt false false
    have h01 := carryBit_succ x.isLt y.isLt false true
    have h10 := carryBit_succ x.isLt y.isLt true false
    have h11 := carryBit_succ x.isLt y.isLt true true
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h00 h01 h10 h11
    have hp0 := hpar_bit bx' x.val tx false hbx x.isLt
    have hp1 := hpar_bit bx' x.val tx true hbx x.isLt
    have hq0 := hpar_bit by' y.val ty false hby y.isLt
    have hq1 := hpar_bit by' y.val ty true hby y.isLt
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp0 hp1 hq0 hq1
    rw [h00, h01, h10, h11, hp0, hp1, hq0, hq1]
    cases tx <;> cases ty <;> cases carryBit k x.val y.val <;>
      cases parity k (bx' &&& x.val) <;> cases parity k (by' &&& y.val) <;> decide
  rw [listSumInt_congr (fun x _ => hinner x)]
  by_cases htxy : tx = ty
  · simp only [htxy, ↓reduceIte]
    have h1 : listSumInt (finList (2 ^ k)) (fun x =>
        listSumInt (finList (2 ^ k)) (fun y =>
          signInt (parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) *
          (2 * signInt ty * signInt (carryBit k x.val y.val)))) =
        listSumInt (finList (2 ^ k)) (fun x =>
          (2 * signInt ty) * listSumInt (finList (2 ^ k)) (fun y =>
            signInt (carryBit k x.val y.val ^^ parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)))) := by
      apply listSumInt_congr
      intro x _
      rw [← listSumInt_mul_left]
      apply listSumInt_congr
      intro y _
      have hs : signInt (carryBit k x.val y.val ^^ parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) =
          signInt (parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) * signInt (carryBit k x.val y.val) := by
        cases carryBit k x.val y.val <;> cases parity k (bx' &&& x.val) <;>
          cases parity k (by' &&& y.val) <;> decide
      rw [hs]; grind
    rw [h1, listSumInt_mul_left]
  · simp only [htxy, ↓reduceIte]
    have hsep : listSumInt (finList (2 ^ k)) (fun x =>
        listSumInt (finList (2 ^ k)) (fun y =>
          signInt (parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) * 2)) =
        2 * (listSumInt (finList (2 ^ k)) (fun x => signInt (parity k (bx' &&& x.val))) *
             listSumInt (finList (2 ^ k)) (fun y => signInt (parity k (by' &&& y.val)))) := by
      have h1 : listSumInt (finList (2 ^ k)) (fun x =>
          listSumInt (finList (2 ^ k)) (fun y =>
            signInt (parity k (bx' &&& x.val) ^^ parity k (by' &&& y.val)) * 2)) =
          listSumInt (finList (2 ^ k)) (fun x =>
            (2 * signInt (parity k (bx' &&& x.val))) *
            listSumInt (finList (2 ^ k)) (fun y => signInt (parity k (by' &&& y.val)))) := by
        apply listSumInt_congr
        intro x _
        rw [← listSumInt_mul_left]
        apply listSumInt_congr
        intro y _
        rw [signInt_xor]; grind
      rw [h1, listSumInt_mul_right, listSumInt_mul_left, Int.mul_assoc]
    rw [hsep, listSumInt_walsh hbx, listSumInt_walsh hby]
    by_cases h1 : bx' = 0 <;> by_cases h2 : by' = 0 <;> simp [h1, h2]

/-- Exact characterization of maximal-denominator Walsh frequencies of carryBit k (for all k ≥ 1):
    There exists a duplicate-free list of exactly 2^(k+1) pairs (bx, by) ∈ [0, 2^k)^2
    whose integer Walsh sum carryWalshInt k bx by is an odd multiple of 2^k. -/
theorem carryWalsh_max_denom_witness (k : Nat) (hk : 1 ≤ k) :
    ∃ W : List (Fin (2 ^ k) × Fin (2 ^ k)),
      W.Nodup ∧ W.length = 2 ^ (k + 1) ∧
      ∀ p ∈ W, ∃ m : Int, m % 2 ≠ 0 ∧ carryWalshInt k p.1.val p.2.val = m * (2 : Int) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case k = 1: all 4 pairs (bx, by) ∈ {0, 1}^2 have carryWalshInt 1 = ±2 = (±1) * 2^1!
      let W1 : List (Fin 2 × Fin 2) :=
        [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩)]
      refine ⟨W1, by decide, by decide, ?_⟩
      intro p hp
      simp only [W1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨-1, by decide, by decide⟩
    | succ k' =>
      -- Inductive step k'+1 -> k'+2: lift each (bx', by') ∈ W to two equal-top-bit pairs
      -- (bx', by') [tx=ty=false] and (bx' + 2^m, by' + 2^m) [tx=ty=true]!
      let m := k' + 1
      have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      obtain ⟨W, hWnd, hWlen, hWodd⟩ := ih (by omega)
      let f0 : Fin (2 ^ m) × Fin (2 ^ m) → Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1)) :=
        fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩)
      let f1 : Fin (2 ^ m) × Fin (2 ^ m) → Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1)) :=
        fun p => (⟨p.1.val + 2 ^ m, by have := p.1.isLt; omega⟩, ⟨p.2.val + 2 ^ m, by have := p.2.isLt; omega⟩)
      have hf0_inj : Function.Injective f0 := by
        intro a b h
        have h1 := congrArg (fun p => p.1.val) h
        have h2 := congrArg (fun p => p.2.val) h
        dsimp [f0] at h1 h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hf1_inj : Function.Injective f1 := by
        intro a b h
        have h1 := congrArg (fun p => p.1.val) h
        have h2 := congrArg (fun p => p.2.val) h
        dsimp [f1] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      let W' := W.map f0 ++ W.map f1
      have hnd' : W'.Nodup := by
        dsimp [W']
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj hf0_inj hWnd, nodup_map_of_inj hf1_inj hWnd, ?_⟩
        intro u hu v hv heq
        subst heq
        rw [List.mem_map] at hu hv
        obtain ⟨a, _, rfl⟩ := hu
        obtain ⟨b, _, hEq⟩ := hv
        have h1 := congrArg (fun p => p.1.val) hEq
        dsimp [f0, f1] at h1
        have := a.1.isLt
        omega
      have hlen' : W'.length = 2 ^ (m + 1 + 1) := by
        dsimp [W']
        have h2m1 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        rw [List.length_append, List.length_map, List.length_map, hWlen]
        exact h2m1.symm
      refine ⟨W', hnd', hlen', ?_⟩
      intro p hp
      dsimp [W'] at hp
      rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨c, hc_odd, hc_eq⟩ := hWodd q hq
        have hrec := carryWalshInt_succ q.1.isLt q.2.isLt false false
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrec
        dsimp [f0]
        rw [hrec, hc_eq]
        refine ⟨c, hc_odd, ?_⟩
        dsimp [signInt]
        rw [Int.pow_succ]; grind
      · obtain ⟨c, hc_odd, hc_eq⟩ := hWodd q hq
        have hrec := carryWalshInt_succ q.1.isLt q.2.isLt true true
        simp only [↓reduceIte] at hrec
        dsimp [f1]
        rw [hrec, hc_eq]
        refine ⟨-c, by omega, ?_⟩
        dsimp [signInt]
        rw [Int.pow_succ]; grind

/-! ## 5. Exact Carry & Controlled-Carry Phase States and Multiplicity L_k -/

/-- Exact 2k-qubit carry phase state |c_k⟩ = 2^{-k} ∑_{x, y < 2^k} (-1)^{c_k(x, y)} |x, y⟩
    (low k bits = x, high k bits = y). -/
def carryPhaseState (k : Nat) : StateVec (2 * k) :=
  fun idx =>
    let x := idx.val % 2 ^ k
    let y := idx.val / 2 ^ k
    DZ8.sign (carryBit k x y) * DZ8.half ^ k

/-- Exact (2k + 1)-qubit controlled-carry phase state
    |Φ_k⟩ = 2^{-(2k+1)/2} ∑_{x, y < 2^k, z < 2} (-1)^{z · c_k(x, y)} |x, y, z⟩
    (low 2k bits = (x, y), top bit 2k = z). -/
def cmpPhaseState (k : Nat) : StateVec (2 * k + 1) :=
  fun idx =>
    let xy := idx.val % 2 ^ (2 * k)
    let z := idx.val.testBit (2 * k)
    let x := xy % 2 ^ k
    let y := xy / 2 ^ k
    DZ8.sign (z && carryBit k x y) * DZ8.invSqrt2 ^ (2 * k + 1)

/-- Helper: exact Pauli expectation of a Boolean phase state 2^{-m/2} ∑ (-1)^{g(x)} |x⟩
    equals i^{|a ∧ b|} * (-1)^{a · b} * (1/2^m) * ∑_x (-1)^{g(x) ⊕ g(x ⊕ a) ⊕ (b · x)}.
    In particular, its DenomGePow2 d status depends ONLY on the real integer derivative sum! -/
def derivSumInt (m : Nat) (g : Nat → Bool) (a b : Nat) : Int :=
  listSumInt (finList (2 ^ m)) fun x =>
    signInt (g x.val ^^ g (x.val ^^^ a) ^^ parity m (b &&& x.val))

theorem pauliExp_phaseState_eq {m : Nat} (g : Nat → Bool)
    (ψ : StateVec m) (hψ : ∀ x : Fin (2 ^ m), ψ x = DZ8.sign (g x.val) * DZ8.invSqrt2 ^ m)
    (p : Pauli m) :
    pauliExp ψ p =
      DZ8.iPow (popcount m (p.x &&& p.z)) * DZ8.sign (parity m (p.z &&& p.x)) *
      DZ8.mk (Z8.ofInt (derivSumInt m g p.x p.z)) m := by
  have hsum_cast : ∀ (n : Nat) (f : Fin n → Int),
      sumRange n (fun x => if h : x < n then DZ8.ofInt (f ⟨x, h⟩) else 0) =
      DZ8.ofInt (listSumInt (finList n) f) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro f
      rw [sumRange_succ, finList, listSumInt_append, listSumInt_map,
          listSumInt_cons, listSumInt_nil, Int.add_zero, DZ8.ofInt_add]
      congr 1
      · rw [← ih (fun i => f i.castSucc)]
        apply sumRange_congr
        intro x hx
        have hx' : x < n + 1 := Nat.lt_succ_of_lt hx
        simp [hx, hx', Fin.castSucc]
      · simp
  have hhalf : DZ8.invSqrt2 ^ m * DZ8.invSqrt2 ^ m = DZ8.half ^ m := by
    rw [← DZ8.pow_add, ← Nat.two_mul, DZ8.invSqrt2_pow_even, DZ8.half_pow]
  rw [pauliExp_eq_sum]
  have hrew : sumRange (2 ^ m) (fun y =>
      DZ8.conj (svAt ψ y) * (pauliPhase p y * svAt ψ (y ^^^ p.x))) =
      DZ8.iPow (popcount m (p.x &&& p.z)) * DZ8.sign (parity m (p.z &&& p.x)) * DZ8.half ^ m *
      sumRange (2 ^ m) (fun y => if hy : y < 2 ^ m then
        DZ8.ofInt (signInt (g y ^^ g (y ^^^ p.x) ^^ parity m (p.z &&& y))) else 0) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro y hy
    have hyx : y ^^^ p.x < 2 ^ m := Nat.xor_lt_two_pow hy p.hx
    rw [svAt_lt _ hy, svAt_lt _ hyx, hψ ⟨y, hy⟩, hψ ⟨y ^^^ p.x, hyx⟩]
    rw [DZ8.conj_mul, DZ8.conj_sign, DZ8.conj_pow, DZ8.conj_invSqrt2]
    unfold pauliPhase
    rw [parity_and_xor_right, DZ8.sign_xor]
    simp only [hy, ↓reduceDIte]
    have hof : DZ8.ofInt (signInt (g y ^^ g (y ^^^ p.x) ^^ parity m (p.z &&& y))) =
        DZ8.sign (g y) * DZ8.sign (g (y ^^^ p.x)) * DZ8.sign (parity m (p.z &&& y)) := by
      cases g y <;> cases g (y ^^^ p.x) <;> cases parity m (p.z &&& y) <;>
        simp [signInt, DZ8.sign, DZ8.ofInt_one, DZ8.ofInt_neg, DZ8.mul_one,
              DZ8.mul_neg, DZ8.neg_neg]
    rw [hof, ← hhalf]
    ac_rfl
  rw [hrew, hsum_cast (2 ^ m) (fun x => signInt (g x.val ^^ g (x.val ^^^ p.x) ^^ parity m (p.z &&& x.val)))]
  rw [DZ8.mk_eq_ofInt_mul_half_pow]
  unfold derivSumInt
  ac_rfl

/-- If derivSumInt m g p.x p.z is an odd multiple of 2^(m - d) (with 1 ≤ d ≤ m),
    then pauliExp ψ p satisfies DenomGePow2 d (automatically forcing even overlap!). -/
theorem denomGe_of_derivSumInt {m d : Nat} (hd : 1 ≤ d) (hdm : d ≤ m)
    (g : Nat → Bool) (ψ : StateVec m)
    (hψ : ∀ x : Fin (2 ^ m), ψ x = DZ8.sign (g x.val) * DZ8.invSqrt2 ^ m)
    (p : Pauli m) (q : Int) (hodd : q % 2 ≠ 0)
    (heq : derivSumInt m g p.x p.z = q * (2 : Int) ^ (m - d)) :
    DZ8.DenomGePow2 d (pauliExp ψ p) := by
  -- First note: if p.x · p.z is odd, derivSumInt vanishes (by x ↦ x ^^^ p.x involution), contradicting q odd!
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
    have hne : popcount m (p.x &&& p.z) % 2 ≠ 1 := by intro h; rw [h] at heven; exact Bool.noConfusion heven
    omega
  have hip : DZ8.iPow (popcount m (p.x &&& p.z)) = DZ8.sign ((popcount m (p.x &&& p.z) / 2) % 2 == 1) := by
    have h2 : popcount m (p.x &&& p.z) = 2 * (popcount m (p.x &&& p.z) / 2) := by omega
    conv => lhs; rw [h2, iPow_two_mul]
  rw [hip, DZ8.mul_assoc, DZ8.denomGe_sign_iff, DZ8.denomGe_sign_iff, heq]
  have hmk : DZ8.mk (Z8.ofInt (q * (2 : Int) ^ (m - d))) m = DZ8.mk (Z8.ofInt q) d := by
    apply DZ8.mk_eq
    have hmsplit : m = d + (m - d) := by omega
    conv => rhs; rw [hmsplit]
    rw [Z8.scalePow2_add]
    congr 1
    rw [Z8.scalePow2, Z8.scaleInt_eq_mul, ← Z8.ofInt_mul, Int.mul_comm]
  rw [hmk]
  exact DZ8.denomGe_odd_div_pow2 hd hodd

/-- Helper: Boolean function of the 2k-qubit carry phase state |c_k⟩. -/
def carryFn (k : Nat) (xy : Nat) : Bool := carryBit k (xy % 2 ^ k) (xy / 2 ^ k)

/-- Helper: Boolean function of the (2k+1)-qubit controlled-carry phase state |Φ_k⟩. -/
def cmpPhaseFn (k : Nat) (xyz : Nat) : Bool :=
  xyz.testBit (2 * k) && carryFn k (xyz % 2 ^ (2 * k))

/-- Exact derivative sum of cmpPhaseFn k on 2k + 1 bits, split by top-bit shift s ∈ {false, true}
    and top-bit frequency t ∈ {false, true} (Astra's Comparator.md Eqs. 27–28!):
    - s = false: (if b = 0 then 2^(2k) else 0) + (-1)^t * derivSumInt (2k) (carryFn k) a b
    - s = true:  ((-1)^(a · b) + (-1)^t) * carryWalshInt k (b % 2^k) (b / 2^k). -/
theorem derivSumInt_cmpPhaseFn {k a b : Nat} (ha : a < 2 ^ (2 * k)) (hb : b < 2 ^ (2 * k))
    (s t : Bool) :
    derivSumInt (2 * k + 1) (cmpPhaseFn k)
      (a + if s then 2 ^ (2 * k) else 0) (b + if t then 2 ^ (2 * k) else 0) =
      if s = false then
        (if b = 0 then (2 : Int) ^ (2 * k) else 0) + signInt t * derivSumInt (2 * k) (carryFn k) a b
      else
        (signInt (parity (2 * k) (b &&& a)) + signInt t) *
          carryWalshInt k (b % 2 ^ k) (b / 2 ^ k) := by
  unfold derivSumInt
  rw [listSumInt_finList_pow2_succ]
  -- Simplify cmpPhaseFn and parity (2k+1) on low (z = 0) and high (z = 1) halves!
  have hbit_low : ∀ x : Fin (2 ^ (2 * k)),
      cmpPhaseFn k x.val = false ∧
      parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& x.val) = parity (2 * k) (b &&& x.val) := by
    intro x
    refine ⟨by unfold cmpPhaseFn; simp [Nat.testBit_lt_two_pow x.isLt], ?_⟩
    simp only [parity, Nat.testBit_and, Nat.testBit_lt_two_pow x.isLt, Bool.and_false, Bool.xor_false]
    apply parity_congr
    intro j hj
    rw [Nat.testBit_and, Nat.testBit_and]
    cases t
    · simp
    · simp only [↓reduceIte, testBit_add_two_pow_of_lt hb]
      have hne : j ≠ 2 * k := by omega
      simp [hne]
  have hbit_high : ∀ x : Fin (2 ^ (2 * k)),
      cmpPhaseFn k (x.val + 2 ^ (2 * k)) = carryFn k x.val ∧
      parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& (x.val + 2 ^ (2 * k))) =
        (parity (2 * k) (b &&& x.val) ^^ t) := by
    intro x
    refine ⟨?_, ?_⟩
    · unfold cmpPhaseFn
      rw [testBit_add_two_pow_of_lt x.isLt]
      simp only [↓reduceIte, Bool.true_and, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · simp only [parity, Nat.testBit_and]
      have hlow : parity (2 * k) ((b + if t then 2 ^ (2 * k) else 0) &&& (x.val + 2 ^ (2 * k))) =
          parity (2 * k) (b &&& x.val) := by
        apply parity_congr
        intro j hj
        rw [Nat.testBit_and, Nat.testBit_and, testBit_add_two_pow_of_lt x.isLt]
        have hne : j ≠ 2 * k := by omega
        simp only [hne, ↓reduceIte]
        cases t
        · simp
        · simp [testBit_add_two_pow_of_lt hb, hne]
      have htop_b : (b + if t then 2 ^ (2 * k) else 0).testBit (2 * k) = t := by
        cases t
        · simp [Nat.testBit_lt_two_pow hb]
        · simp [testBit_add_two_pow_of_lt hb]
      have htop_x : (x.val + 2 ^ (2 * k)).testBit (2 * k) = true := by
        rw [testBit_add_two_pow_of_lt x.isLt]; simp
      rw [hlow, htop_b, htop_x, Bool.and_true]
  cases s
  · -- s = false: shift on z is 0
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [listSumInt_add]
    congr 1
    · have hcongr : listSumInt (finList (2 ^ (2 * k))) (fun x =>
          signInt (cmpPhaseFn k x.val ^^ cmpPhaseFn k (x.val ^^^ a) ^^
                   parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& x.val))) =
          listSumInt (finList (2 ^ (2 * k))) (fun x => signInt (parity (2 * k) (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        have h1 := hbit_low x
        have h2 := hbit_low ⟨x.val ^^^ a, Nat.xor_lt_two_pow x.isLt ha⟩
        rw [h1.1, h2.1, h1.2]; simp only [Bool.false_xor]
      rw [hcongr, listSumInt_walsh hb]
    · have hcongr : listSumInt (finList (2 ^ (2 * k))) (fun x =>
          signInt (cmpPhaseFn k (x.val + 2 ^ (2 * k)) ^^ cmpPhaseFn k ((x.val + 2 ^ (2 * k)) ^^^ a) ^^
                   parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& (x.val + 2 ^ (2 * k))))) =
          listSumInt (finList (2 ^ (2 * k))) (fun x =>
            signInt t * signInt (carryFn k x.val ^^ carryFn k (x.val ^^^ a) ^^ parity (2 * k) (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        have h1 := hbit_high x
        have h2 := hbit_high ⟨x.val ^^^ a, Nat.xor_lt_two_pow x.isLt ha⟩
        rw [xor_add_pow2_lt x.isLt ha, h1.1, h2.1, h1.2]
        cases carryFn k x.val <;> cases carryFn k (x.val ^^^ a) <;>
          cases parity (2 * k) (b &&& x.val) <;> cases t <;> decide
      rw [hcongr, listSumInt_mul_left]
  · -- s = true: shift on z is 1
    simp only [Bool.true_eq_false, ↓reduceIte]
    -- Show ∑_{x < 2^(2k)} signInt (carryFn k x ^^ parity (2k) (b &&& x)) = carryWalshInt k (b % 2^k) (b / 2^k)
    have hwalsh_eq : listSumInt (finList (2 ^ (2 * k)))
        (fun x => signInt (carryFn k x.val ^^ parity (2 * k) (b &&& x.val))) =
        carryWalshInt k (b % 2 ^ k) (b / 2 ^ k) := by
      unfold carryWalshInt
      -- Permute finList (2^(2k)) to product finList (2^k) × finList (2^k) via (x, y) ↦ x + y * 2^k
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      let flat : List (Fin (2 ^ (2 * k))) :=
        (finList (2 ^ k)).flatMap fun x =>
          (finList (2 ^ k)).map fun y =>
            ⟨x.val + y.val * 2 ^ k, by
              have := pack_lt (n := k) (a := k) x.isLt y.isLt
              rwa [← Nat.two_mul] at this⟩
      have hnd_flat : flat.Nodup := by
        have hgen : ∀ (L : List (Fin (2 ^ k))), L.Nodup →
            (L.flatMap fun x => (finList (2 ^ k)).map fun y =>
              (⟨x.val + y.val * 2 ^ k, by
                have := pack_lt (n := k) (a := k) x.isLt y.isLt
                rwa [← Nat.two_mul] at this⟩ : Fin (2 ^ (2 * k)))).Nodup := by
          intro L hL
          induction L with
          | nil => exact List.nodup_nil
          | cons x xs ih =>
            rw [List.nodup_cons] at hL
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨nodup_map_of_inj (fun y₁ y₂ h => by
              have hv := congrArg Fin.val h; dsimp at hv
              have hdiv := congrArg (· / 2 ^ k) hv
              rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
                  Nat.div_eq_of_lt x.isLt, Nat.zero_add, Nat.zero_add] at hdiv
              exact Fin.ext hdiv) (nodup_finList (2 ^ k)), ih hL.2, ?_⟩
            intro u hu v hv heq
            subst heq
            rw [List.mem_map] at hu
            rw [List.mem_flatMap] at hv
            obtain ⟨y₁, _, rfl⟩ := hu
            obtain ⟨x', hx', hv'⟩ := hv
            rw [List.mem_map] at hv'
            obtain ⟨y₂, _, hEq⟩ := hv'
            have hmod := congrArg (fun z : Fin (2 ^ (2 * k)) => z.val % 2 ^ k) hEq
            dsimp at hmod
            rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at hmod
            exact hL.1 ((Fin.ext hmod) ▸ hx')
        exact hgen (finList (2 ^ k)) (nodup_finList (2 ^ k))
      have hiff_flat : ∀ z : Fin (2 ^ (2 * k)), z ∈ finList (2 ^ (2 * k)) ↔ z ∈ flat := by
        intro z
        constructor
        · intro _
          dsimp [flat]
          rw [List.mem_flatMap]
          have hz1 : z.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
          have hz2 : z.val / 2 ^ k < 2 ^ k := div_pow2_lt (n := k) (a := k) (by rw [← Nat.two_mul]; exact z.isLt)
          refine ⟨⟨z.val % 2 ^ k, hz1⟩, mem_finList _, ?_⟩
          rw [List.mem_map]
          refine ⟨⟨z.val / 2 ^ k, hz2⟩, mem_finList _, Fin.ext ?_⟩
          dsimp
          have := Nat.div_add_mod z.val (2 ^ k); rw [Nat.mul_comm] at this; omega
        · intro _; exact mem_finList z
      rw [listSumInt_perm_eq (nodup_finList _) hnd_flat hiff_flat]
      have hflat_sum : ∀ (L : List (Fin (2 ^ k))) (g : Fin (2 ^ (2 * k)) → Int),
          listSumInt (L.flatMap fun x => (finList (2 ^ k)).map fun y =>
            (⟨x.val + y.val * 2 ^ k, by
              have := pack_lt (n := k) (a := k) x.isLt y.isLt
              rwa [← Nat.two_mul] at this⟩ : Fin (2 ^ (2 * k)))) g =
          listSumInt L fun x => listSumInt (finList (2 ^ k)) fun y =>
            g ⟨x.val + y.val * 2 ^ k, by
              have := pack_lt (n := k) (a := k) x.isLt y.isLt
              rwa [← Nat.two_mul] at this⟩ := by
        intro L g
        induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, listSumInt_append, listSumInt_map, ih, listSumInt_cons]
      rw [hflat_sum]
      apply listSumInt_congr
      intro x _
      apply listSumInt_congr
      intro y _
      have hmod : (x.val + y.val * 2 ^ k) % 2 ^ k = x.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
      have hdiv : (x.val + y.val * 2 ^ k) / 2 ^ k = y.val := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
      have hb_eq : b = (b % 2 ^ k) + (b / 2 ^ k) * 2 ^ k := by
        have := Nat.div_add_mod b (2 ^ k); rw [Nat.mul_comm] at this; omega
      have hpar_eq : parity (2 * k) (b &&& (x.val + y.val * 2 ^ k)) =
          (parity k ((b % 2 ^ k) &&& x.val) ^^ parity k ((b / 2 ^ k) &&& y.val)) := by
        conv => lhs; rw [hb_eq, pack_and (Nat.mod_lt _ hpos) x.isLt, Nat.two_mul]
        exact parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ hpos))
      dsimp [carryFn]
      rw [hmod, hdiv, hpar_eq]
      congr 1
      cases carryBit k x.val y.val <;> cases parity k ((b % 2 ^ k) &&& x.val) <;>
        cases parity k ((b / 2 ^ k) &&& y.val) <;> rfl
    rw [listSumInt_add, Int.add_mul]
    congr 1
    · -- First half: x < 2^(2k), x ^^^ (a + 2^(2k)) = (x ^^^ a) + 2^(2k)
      have hcongr : listSumInt (finList (2 ^ (2 * k))) (fun x =>
          signInt (cmpPhaseFn k x.val ^^ cmpPhaseFn k (x.val ^^^ (a + 2 ^ (2 * k))) ^^
                   parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& x.val))) =
          listSumInt (finList (2 ^ (2 * k))) (fun x =>
            signInt (carryFn k (x.val ^^^ a) ^^ parity (2 * k) (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        have h1 := hbit_low x
        have hxa : x.val ^^^ a < 2 ^ (2 * k) := Nat.xor_lt_two_pow x.isLt ha
        have hxor : x.val ^^^ (a + 2 ^ (2 * k)) = (x.val ^^^ a) + 2 ^ (2 * k) := by
          rw [Nat.xor_comm, xor_add_pow2_lt ha x.isLt, Nat.xor_comm]
        have h2 := hbit_high ⟨x.val ^^^ a, hxa⟩
        rw [h1.1, hxor, h2.1, h1.2]; simp only [Bool.false_xor]
      rw [hcongr]
      -- Substitute x ↦ x ^^^ a
      let flipA : Fin (2 ^ (2 * k)) → Fin (2 ^ (2 * k)) :=
        fun x => ⟨x.val ^^^ a, Nat.xor_lt_two_pow x.isLt ha⟩
      have hflip_inj : Function.Injective flipA := by
        intro u v h
        apply Fin.ext
        have hv := congrArg Fin.val h; dsimp [flipA] at hv
        have := congrArg (· ^^^ a) hv
        rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
      have hperm := listSumInt_perm_eq (nodup_finList (2 ^ (2 * k)))
        (nodup_map_of_inj hflip_inj (nodup_finList (2 ^ (2 * k))))
        (fun x => ⟨fun _ => List.mem_map.mpr ⟨flipA x, mem_finList _,
          Fin.ext (by dsimp [flipA]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])⟩,
          fun _ => mem_finList x⟩)
        (fun x => signInt (carryFn k (x.val ^^^ a) ^^ parity (2 * k) (b &&& x.val)))
      rw [hperm, listSumInt_map]
      have hcongr2 : listSumInt (finList (2 ^ (2 * k))) (fun x =>
          signInt (carryFn k ((flipA x).val ^^^ a) ^^ parity (2 * k) (b &&& (flipA x).val))) =
          listSumInt (finList (2 ^ (2 * k))) (fun x =>
            signInt (parity (2 * k) (b &&& a)) *
            signInt (carryFn k x.val ^^ parity (2 * k) (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        dsimp [flipA]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, parity_and_xor_right]
        cases carryFn k x.val <;> cases parity (2 * k) (b &&& x.val) <;>
          cases parity (2 * k) (b &&& a) <;> decide
      rw [hcongr2, listSumInt_mul_left, hwalsh_eq]
    · -- Second half: x + 2^(2k), (x + 2^(2k)) ^^^ (a + 2^(2k)) = x ^^^ a
      have hcongr : listSumInt (finList (2 ^ (2 * k))) (fun x =>
          signInt (cmpPhaseFn k (x.val + 2 ^ (2 * k)) ^^
                   cmpPhaseFn k ((x.val + 2 ^ (2 * k)) ^^^ (a + 2 ^ (2 * k))) ^^
                   parity (2 * k + 1) ((b + if t then 2 ^ (2 * k) else 0) &&& (x.val + 2 ^ (2 * k))))) =
          listSumInt (finList (2 ^ (2 * k))) (fun x =>
            signInt t * signInt (carryFn k x.val ^^ parity (2 * k) (b &&& x.val))) := by
        apply listSumInt_congr
        intro x _
        have h1 := hbit_high x
        have h2 := hbit_low ⟨x.val ^^^ a, Nat.xor_lt_two_pow x.isLt ha⟩
        rw [xor_add_pow2_both x.isLt ha, h1.1, h2.1, h1.2]
        cases carryFn k x.val <;> cases parity (2 * k) (b &&& x.val) <;> cases t <;> decide
      rw [hcongr, listSumInt_mul_left, hwalsh_eq]

/-- Lift witness list W_c for carryFn m (m ≥ 2) to W_f for cmpPhaseFn m (Astra's Comparator.md):
    shift 0 gives 2 * |W_c|, shift 1 gives 2^(3m + 1). -/
private theorem cmp_witness_of_carry_witness {m : Nat} (hm : 2 ≤ m)
    (Wc : List (Pauli (2 * m)))
    (hWcnd : Wc.Nodup) (hWclen : Wc.length = (2 ^ (m + 1) - 1) * 2 ^ (2 * m - 1))
    (hWcodd : ∀ p ∈ Wc, ∃ q : Int, q % 2 ≠ 0 ∧
      derivSumInt (2 * m) (carryFn m) p.x p.z = q * (2 : Int) ^ (m + 1)) :
    ∃ Wf : List (Pauli (2 * m + 1)),
      Wf.Nodup ∧ Wf.length = (2 ^ (m + 2) - 1) * 2 ^ (2 * m) ∧
      ∀ p ∈ Wf, ∃ q : Int, q % 2 ≠ 0 ∧
        derivSumInt (2 * m + 1) (cmpPhaseFn m) p.x p.z = q * (2 : Int) ^ (m + 1) := by
  obtain ⟨Ww, hWwnd, hWwlen, hWwodd⟩ := carryWalsh_max_denom_witness m (by omega)
  let mkS0 : Bool → Pauli (2 * m) → Pauli (2 * m + 1) := fun t p =>
    ⟨p.x, p.z + if t then 2 ^ (2 * m) else 0,
     by rw [Nat.pow_succ]; have := p.hx; omega,
     by cases t <;> rw [Nat.pow_succ] <;> have := p.hz <;> simp <;> omega⟩
  let S00 := Wc.map (mkS0 false)
  let S01 := Wc.map (mkS0 true)
  let mkS1 : Fin (2 ^ (2 * m)) → Fin (2 ^ m) × Fin (2 ^ m) → Pauli (2 * m + 1) := fun a bp =>
    let b := bp.1.val + bp.2.val * 2 ^ m
    let hb : b < 2 ^ (2 * m) := by
      have := pack_lt (n := m) (a := m) bp.1.isLt bp.2.isLt; rwa [← Nat.two_mul] at this
    let t := parity (2 * m) (b &&& a.val)
    ⟨a.val + 2 ^ (2 * m), b + if t then 2 ^ (2 * m) else 0,
     by rw [Nat.pow_succ]; have := a.isLt; omega,
     by cases t <;> rw [Nat.pow_succ] <;> simp <;> omega⟩
  let S1 := (finList (2 ^ (2 * m))).flatMap fun a => Ww.map (mkS1 a)
  let Wf := (S00 ++ S01) ++ S1
  have hmkS0_inj : ∀ t, Function.Injective (mkS0 t) := by
    intro t u v h
    have hx := congrArg Pauli.x h; have hz := congrArg Pauli.z h
    dsimp [mkS0] at hx hz
    exact Pauli.ext hx (by cases t <;> simp at hz <;> omega)
  have hS0_nd : (S00 ++ S01).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (hmkS0_inj false) hWcnd, nodup_map_of_inj (hmkS0_inj true) hWcnd, ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_map] at hu hv
    obtain ⟨p₁, _, rfl⟩ := hu
    obtain ⟨p₂, _, hEq⟩ := hv
    have hz := congrArg Pauli.z hEq
    dsimp [mkS0] at hz
    have := p₁.hz
    omega
  have hS1_nd : S1.Nodup := by
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hgen : ∀ (L : List (Fin (2 ^ (2 * m)))), L.Nodup →
        (L.flatMap fun a => Ww.map (mkS1 a)).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun bp1 bp2 h => by
          have hz := congrArg Pauli.z h; dsimp [mkS1] at hz
          have hmod := congrArg (· % 2 ^ (2 * m)) hz
          have hb1 : bp1.1.val + bp1.2.val * 2 ^ m < 2 ^ (2 * m) := by
            have := pack_lt (n := m) (a := m) bp1.1.isLt bp1.2.isLt; rwa [← Nat.two_mul] at this
          have hb2 : bp2.1.val + bp2.2.val * 2 ^ m < 2 ^ (2 * m) := by
            have := pack_lt (n := m) (a := m) bp2.1.isLt bp2.2.isLt; rwa [← Nat.two_mul] at this
          have hrm : ∀ (v : Nat) (t : Bool), v < 2 ^ (2 * m) →
              (v + if t then 2 ^ (2 * m) else 0) % 2 ^ (2 * m) = v := by
            intro v t hv; cases t
            · simp [Nat.mod_eq_of_lt hv]
            · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          rw [hrm _ _ hb1, hrm _ _ hb2] at hmod
          have h1 := congrArg (· % 2 ^ m) hmod
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt bp1.1.isLt, Nat.mod_eq_of_lt bp2.1.isLt] at h1
          have h2 := congrArg (· / 2 ^ m) hmod
          rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
              Nat.div_eq_of_lt bp1.1.isLt, Nat.div_eq_of_lt bp2.1.isLt,
              Nat.zero_add, Nat.zero_add] at h2
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)) hWwnd, ih hL.2, ?_⟩
        intro u hu v hv heq
        subst heq
        rw [List.mem_map] at hu
        rw [List.mem_flatMap] at hv
        obtain ⟨bp1, _, rfl⟩ := hu
        obtain ⟨a', ha', hv'⟩ := hv
        rw [List.mem_map] at hv'
        obtain ⟨bp2, _, hEq⟩ := hv'
        have hx := congrArg Pauli.x hEq; dsimp [mkS1] at hx
        have ha_eq : a = a' := Fin.ext (by omega)
        exact hL.1 (ha_eq ▸ ha')
    exact hgen (finList (2 ^ (2 * m))) (nodup_finList (2 ^ (2 * m)))
  have hWf_nd : Wf.Nodup := by
    dsimp [Wf]
    rw [List.nodup_append]
    refine ⟨hS0_nd, hS1_nd, ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_append, List.mem_map, List.mem_map] at hu
    rw [List.mem_flatMap] at hv
    obtain ⟨a, _, hv'⟩ := hv
    rw [List.mem_map] at hv'
    obtain ⟨bp, _, hEq⟩ := hv'
    have hx := congrArg Pauli.x hEq
    dsimp [mkS1] at hx
    rcases hu with ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
      (dsimp [mkS0] at hx; have := p₁.hx; omega)
  have hWf_len : Wf.length = (2 ^ (m + 2) - 1) * 2 ^ (2 * m) := by
    have hS1_len : S1.length = 2 ^ (2 * m) * 2 ^ (m + 1) := by
      have hflat : ∀ (L : List (Fin (2 ^ (2 * m)))),
          (L.flatMap fun a => Ww.map (mkS1 a)).length = L.length * Ww.length := by
        intro L; induction L with
        | nil => simp
        | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
                                    List.length_cons, ih, Nat.succ_mul]; omega
      dsimp [S1]; rw [hflat, finList_length, hWwlen]
    dsimp [Wf, S00, S01]
    rw [List.length_append, List.length_append, List.length_map, List.length_map,
        hWclen, hS1_len]
    have h2_2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      conv => lhs; rw [show 2 * m = (2 * m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h2_m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpos1 : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by decide)
    calc
      (2 ^ (m + 1) - 1) * 2 ^ (2 * m - 1) + (2 ^ (m + 1) - 1) * 2 ^ (2 * m - 1) +
          2 ^ (2 * m) * 2 ^ (m + 1)
          = (2 ^ (m + 1) - 1) * (2 ^ (2 * m - 1) + 2 ^ (2 * m - 1)) +
            2 ^ (m + 1) * 2 ^ (2 * m) := by
            rw [← Nat.mul_add, Nat.mul_comm (2 ^ (2 * m))]
      _   = (2 ^ (m + 1) - 1) * 2 ^ (2 * m) + 2 ^ (m + 1) * 2 ^ (2 * m) := by
            rw [show 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m) by omega]
      _   = (2 ^ (m + 1) - 1 + 2 ^ (m + 1)) * 2 ^ (2 * m) := (Nat.add_mul _ _ _).symm
      _   = (2 ^ (m + 2) - 1) * 2 ^ (2 * m) := by congr 1; omega
  refine ⟨Wf, hWf_nd, hWf_len, ?_⟩
  intro p hp
  dsimp [Wf, S00, S01, S1] at hp
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_flatMap] at hp
  rcases hp with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨a, _, hp'⟩
  · obtain ⟨q, hq_odd, hq_eq⟩ := hWcodd u hu
    have hrec := derivSumInt_cmpPhaseFn u.hx u.hz false false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrec
    dsimp [mkS0]
    rw [hrec, hq_eq]
    by_cases hbz : u.z = 0
    · simp only [hbz, ↓reduceIte]
      have hpow_even : (2 : Int) ^ (2 * m) = (2 : Int) ^ (m - 1) * (2 : Int) ^ (m + 1) := by
        rw [← Int.pow_add]; congr 1; omega
      have heven_fac : ((2 : Int) ^ (m - 1)) % 2 = 0 := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, Int.pow_succ]; omega
      refine ⟨(2 : Int) ^ (m - 1) + q, by omega, ?_⟩
      rw [hpow_even, Int.add_mul]; dsimp [signInt]; omega
    · simp only [hbz, ↓reduceIte, Int.zero_add]
      exact ⟨q, hq_odd, by dsimp [signInt]; omega⟩
  · obtain ⟨q, hq_odd, hq_eq⟩ := hWcodd u hu
    have hrec := derivSumInt_cmpPhaseFn u.hx u.hz false true
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrec
    dsimp [mkS0]
    rw [hrec, hq_eq]
    by_cases hbz : u.z = 0
    · simp only [hbz, ↓reduceIte]
      have hpow_even : (2 : Int) ^ (2 * m) = (2 : Int) ^ (m - 1) * (2 : Int) ^ (m + 1) := by
        rw [← Int.pow_add]; congr 1; omega
      have heven_fac : ((2 : Int) ^ (m - 1)) % 2 = 0 := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, Int.pow_succ]; omega
      refine ⟨(2 : Int) ^ (m - 1) - q, by omega, ?_⟩
      rw [hpow_even, Int.sub_mul]; dsimp [signInt]; omega
    · simp only [hbz, ↓reduceIte, Int.zero_add]
      exact ⟨-q, by omega, by dsimp [signInt]; grind⟩
  · rw [List.mem_map] at hp'
    obtain ⟨bp, hbp, rfl⟩ := hp'
    obtain ⟨c, hc_odd, hc_eq⟩ := hWwodd bp hbp
    let b := bp.1.val + bp.2.val * 2 ^ m
    have hb : b < 2 ^ (2 * m) := by
      have := pack_lt (n := m) (a := m) bp.1.isLt bp.2.isLt; rwa [← Nat.two_mul] at this
    let t := parity (2 * m) (b &&& a.val)
    have hrec := derivSumInt_cmpPhaseFn a.isLt hb true t
    simp only [Bool.true_eq_false, ↓reduceIte] at hrec
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hb_mod : b % 2 ^ m = bp.1.val := by
      dsimp [b]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bp.1.isLt]
    have hb_div : b / 2 ^ m = bp.2.val := by
      dsimp [b]; rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt bp.1.isLt, Nat.zero_add]
    refine ⟨signInt t * c, by cases t <;> simp [signInt] <;> omega, ?_⟩
    dsimp [mkS1]
    change derivSumInt (2 * m + 1) (cmpPhaseFn m) (a.val + 2 ^ (2 * m))
      (b + if t then 2 ^ (2 * m) else 0) = signInt t * c * (2 : Int) ^ (m + 1)
    rw [hrec, hb_mod, hb_div, hc_eq, Int.pow_succ]
    have hmul_alg : ∀ (tv : Bool) (c p2 : Int),
        (signInt tv + signInt tv) * (c * p2) = signInt tv * c * (p2 * 2) := by
      intro tv cv p2; cases tv <;> dsimp [signInt] <;> grind
    exact hmul_alg t c ((2 : Int) ^ m)

/-- Exact coordinate-packing helper for carryFn (m + 1). -/
private def encCarry (m x y : Nat) (p q : Bool) : Nat :=
  (x + if p then 2 ^ m else 0) + (y + if q then 2 ^ m else 0) * 2 ^ (m + 1)

/-- Lift witness list W_f for cmpPhaseFn m to W_c for carryFn (m + 1) of size 2 * |W_f|. -/
private theorem carry_witness_of_cmp_witness {m : Nat}
    (Wf : List (Pauli (2 * m + 1)))
    (hWfnd : Wf.Nodup) (hWflen : Wf.length = (2 ^ (m + 2) - 1) * 2 ^ (2 * m))
    (hWfodd : ∀ p ∈ Wf, ∃ q : Int, q % 2 ≠ 0 ∧
      derivSumInt (2 * m + 1) (cmpPhaseFn m) p.x p.z = q * (2 : Int) ^ (m + 1)) :
    ∃ Wc' : List (Pauli (2 * (m + 1))),
      Wc'.Nodup ∧ Wc'.length = (2 ^ (m + 2) - 1) * 2 ^ (2 * (m + 1) - 1) ∧
      ∀ p ∈ Wc', ∃ q : Int, q % 2 ≠ 0 ∧
        derivSumInt (2 * (m + 1)) (carryFn (m + 1)) p.x p.z = q * (2 : Int) ^ (m + 2) := by
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hpos1 : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide)
  have htest_add : ∀ {u : Nat} (b : Bool), u < 2 ^ m →
      (u + if b then 2 ^ m else 0).testBit m = b := by
    intro u b hu
    cases b
    · simp [Nat.testBit_lt_two_pow hu]
    · simp only [↓reduceIte]; rw [testBit_add_two_pow_of_lt hu]; simp
  have hrec2m : ∀ (v : Nat), v < 2 ^ (2 * m + 1) →
      v = v % 2 ^ (2 * m) + if v.testBit (2 * m) then 2 ^ (2 * m) else 0 := by
    intro v hv
    by_cases hlow : v < 2 ^ (2 * m)
    · rw [Nat.testBit_lt_two_pow hlow]; simp [Nat.mod_eq_of_lt hlow]
    · have hsub : v - 2 ^ (2 * m) < 2 ^ (2 * m) := by rw [Nat.pow_succ] at hv; omega
      have hveq : v = (v - 2 ^ (2 * m)) + 2 ^ (2 * m) := by omega
      have hb1 : v.testBit (2 * m) = true := by rw [hveq, testBit_add_two_pow_of_lt hsub]; simp
      have hm : v % 2 ^ (2 * m) = v - 2 ^ (2 * m) := by
        conv => lhs; rw [hveq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [hb1, hm]; simp; omega
  have henc_lt : ∀ {x y : Nat} (p q : Bool), x < 2 ^ m → y < 2 ^ m →
      encCarry m x y p q < 2 ^ (2 * (m + 1)) := by
    intro x y p q hx hy
    have h1 : x + (if p then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p <;> rw [Nat.pow_succ] <;> simp <;> omega
    have h2 : y + (if q then 2 ^ m else 0) < 2 ^ (m + 1) := by cases q <;> rw [Nat.pow_succ] <;> simp <;> omega
    have := pack_lt (n := m + 1) (a := m + 1) h1 h2
    rwa [← Nat.two_mul] at this
  have henc_carry : ∀ {x y : Nat} (p q : Bool), x < 2 ^ m → y < 2 ^ m →
      carryFn (m + 1) (encCarry m x y p q) = ((p && q) ^^ ((p ^^ q) && carryBit m x y)) := by
    intro x y p q hx hy
    unfold carryFn encCarry
    have h1 : x + (if p then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p <;> rw [Nat.pow_succ] <;> simp <;> omega
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
        Nat.add_mul_div_right _ _ hpos1, Nat.div_eq_of_lt h1, Nat.zero_add]
    exact carryBit_succ hx hy p q
  have henc_xor : ∀ {x₁ y₁ x₂ y₂ : Nat} (p₁ q₁ p₂ q₂ : Bool),
      x₁ < 2 ^ m → y₁ < 2 ^ m → x₂ < 2 ^ m → y₂ < 2 ^ m →
      encCarry m x₁ y₁ p₁ q₁ ^^^ encCarry m x₂ y₂ p₂ q₂ =
      encCarry m (x₁ ^^^ x₂) (y₁ ^^^ y₂) (p₁ ^^ p₂) (q₁ ^^ q₂) := by
    intro x₁ y₁ x₂ y₂ p₁ q₁ p₂ q₂ hx₁ hy₁ hx₂ hy₂
    have hx_bit : ∀ (u₁ u₂ : Nat) (b₁ b₂ : Bool), u₁ < 2 ^ m → u₂ < 2 ^ m →
        (u₁ + if b₁ then 2 ^ m else 0) ^^^ (u₂ + if b₂ then 2 ^ m else 0) =
        (u₁ ^^^ u₂) + if (b₁ ^^ b₂) then 2 ^ m else 0 := by
      intro u₁ u₂ b₁ b₂ hu₁ hu₂
      cases b₁ <;> cases b₂
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_xor]
        rw [Nat.xor_comm, xor_add_pow2_lt hu₂ hu₁, Nat.xor_comm]
      · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.true_xor]
        exact xor_add_pow2_lt hu₁ hu₂
      · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true, Nat.add_zero]
        exact xor_add_pow2_both hu₁ hu₂
    unfold encCarry
    have h1 : x₁ + (if p₁ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p₁ <;> rw [Nat.pow_succ] <;> simp <;> omega
    have h2 : x₂ + (if p₂ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p₂ <;> rw [Nat.pow_succ] <;> simp <;> omega
    rw [pack_xor h1 h2, hx_bit x₁ x₂ p₁ p₂ hx₁ hx₂, hx_bit y₁ y₂ q₁ q₂ hy₁ hy₂]
  have henc_par : ∀ {x₁ y₁ x₂ y₂ : Nat} (p₁ q₁ p₂ q₂ : Bool),
      x₁ < 2 ^ m → y₁ < 2 ^ m → x₂ < 2 ^ m → y₂ < 2 ^ m →
      parity (2 * (m + 1)) (encCarry m x₁ y₁ p₁ q₁ &&& encCarry m x₂ y₂ p₂ q₂) =
      (parity m (x₁ &&& x₂) ^^ parity m (y₁ &&& y₂) ^^ (p₁ && p₂) ^^ (q₁ && q₂)) := by
    intro x₁ y₁ x₂ y₂ p₁ q₁ p₂ q₂ hx₁ hy₁ hx₂ hy₂
    have hpar1 : ∀ (u₁ u₂ : Nat) (b₁ b₂ : Bool), u₁ < 2 ^ m → u₂ < 2 ^ m →
        parity (m + 1) ((u₁ + if b₁ then 2 ^ m else 0) &&& (u₂ + if b₂ then 2 ^ m else 0)) =
        (parity m (u₁ &&& u₂) ^^ (b₁ && b₂)) := by
      intro u₁ u₂ b₁ b₂ hu₁ hu₂
      simp only [parity, Nat.testBit_and]
      have hlow : parity m ((u₁ + if b₁ then 2 ^ m else 0) &&& (u₂ + if b₂ then 2 ^ m else 0)) =
          parity m (u₁ &&& u₂) := by
        apply parity_congr; intro j hj
        rw [Nat.testBit_and, Nat.testBit_and]
        have h1 : (u₁ + if b₁ then 2 ^ m else 0).testBit j = u₁.testBit j := by
          cases b₁
          · simp
          · simp only [↓reduceIte, testBit_add_two_pow_of_lt hu₁]
            have hne : j ≠ m := by omega
            simp [hne]
        have h2 : (u₂ + if b₂ then 2 ^ m else 0).testBit j = u₂.testBit j := by
          cases b₂
          · simp
          · simp only [↓reduceIte, testBit_add_two_pow_of_lt hu₂]
            have hne : j ≠ m := by omega
            simp [hne]
        rw [h1, h2]
      rw [hlow, htest_add b₁ hu₁, htest_add b₂ hu₂]
    unfold encCarry
    have h1 : x₁ + (if p₁ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p₁ <;> rw [Nat.pow_succ] <;> simp <;> omega
    have h2 : x₂ + (if p₂ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases p₂ <;> rw [Nat.pow_succ] <;> simp <;> omega
    rw [pack_and h1 h2, Nat.two_mul, parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left h1),
        hpar1 x₁ x₂ p₁ p₂ hx₁ hx₂, hpar1 y₁ y₂ q₁ q₂ hy₁ hy₂]
    cases parity m (x₁ &&& x₂) <;> cases parity m (y₁ &&& y₂) <;>
      cases (p₁ && p₂) <;> cases (q₁ && q₂) <;> rfl
  let liftP : Bool → Pauli (2 * m + 1) → Pauli (2 * (m + 1)) := fun sq p =>
    let a := p.x % 2 ^ (2 * m)
    let b := p.z % 2 ^ (2 * m)
    let sz := p.x.testBit (2 * m)
    let tz := p.z.testBit (2 * m)
    let ax := a % 2 ^ m; let ay := a / 2 ^ m
    let bx := b % 2 ^ m; let by_ := b / 2 ^ m
    let sp := sz ^^ sq
    let tp := tz ^^ sq
    let tq := sz ^^ tz ^^ sq
    have ha : a < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hb : b < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hax : ax < 2 ^ m := Nat.mod_lt _ hpos
    have hay : ay < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha)
    have hbx : bx < 2 ^ m := Nat.mod_lt _ hpos
    have hby : by_ < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hb)
    ⟨encCarry m ax ay sp sq, encCarry m bx by_ tp tq, henc_lt sp sq hax hay, henc_lt tp tq hbx hby⟩
  have hderiv_lift : ∀ (sq : Bool) (p : Pauli (2 * m + 1)),
      derivSumInt (2 * (m + 1)) (carryFn (m + 1)) (liftP sq p).x (liftP sq p).z =
      2 * signInt ((p.x.testBit (2 * m) ^^ sq) && sq) *
      derivSumInt (2 * m + 1) (cmpPhaseFn m) p.x p.z := by
    intro sq p
    let a := p.x % 2 ^ (2 * m)
    let b := p.z % 2 ^ (2 * m)
    let sz := p.x.testBit (2 * m)
    let tz := p.z.testBit (2 * m)
    have ha : a < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hb : b < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    let ax := a % 2 ^ m; let ay := a / 2 ^ m
    let bx := b % 2 ^ m; let by_ := b / 2 ^ m
    have hax : ax < 2 ^ m := Nat.mod_lt _ hpos
    have hay : ay < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha)
    have hbx : bx < 2 ^ m := Nat.mod_lt _ hpos
    have hby : by_ < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hb)
    let sp := sz ^^ sq
    let tp := tz ^^ sq
    let tq := sz ^^ tz ^^ sq
    let φ : Fin (2 ^ (2 * m + 1)) → Bool → Fin (2 ^ (2 * (m + 1))) := fun xyz q =>
      let xy := xyz.val % 2 ^ (2 * m)
      let z := xyz.val.testBit (2 * m)
      have hxy : xy < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      let x := xy % 2 ^ m; let y := xy / 2 ^ m
      have hx : x < 2 ^ m := Nat.mod_lt _ hpos
      have hy : y < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hxy)
      ⟨encCarry m x y (z ^^ q) q, henc_lt (z ^^ q) q hx hy⟩
    have hφ_list : let L := (finList (2 ^ (2 * m + 1))).map (fun w => φ w false) ++
                            (finList (2 ^ (2 * m + 1))).map (fun w => φ w true)
        L.Nodup ∧ ∀ u : Fin (2 ^ (2 * (m + 1))), u ∈ finList (2 ^ (2 * (m + 1))) ↔ u ∈ L := by
      let dec : Fin (2 ^ (2 * (m + 1))) → Fin (2 ^ (2 * m + 1)) × Bool := fun u =>
        let xp := u.val % 2 ^ (m + 1)
        let yq := u.val / 2 ^ (m + 1)
        let x := xp % 2 ^ m; let pv := xp.testBit m
        let y := yq % 2 ^ m; let qv := yq.testBit m
        let z := pv ^^ qv
        let xy := x + y * 2 ^ m
        have hxy : xy < 2 ^ (2 * m) := by
          have := pack_lt (n := m) (a := m) (Nat.mod_lt xp hpos) (Nat.mod_lt yq hpos)
          rwa [← Nat.two_mul] at this
        (⟨xy + if z then 2 ^ (2 * m) else 0, by cases z <;> rw [Nat.pow_succ] <;> simp <;> omega⟩, qv)
      have hdec_left : ∀ (w : Fin (2 ^ (2 * m + 1))) (q : Bool), dec (φ w q) = (w, q) := by
        intro w q
        dsimp [dec, φ, encCarry]
        have hxy : w.val % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
        let x := w.val % 2 ^ (2 * m) % 2 ^ m
        let y := w.val % 2 ^ (2 * m) / 2 ^ m
        let z := w.val.testBit (2 * m)
        have hx : x < 2 ^ m := Nat.mod_lt _ hpos
        have hy : y < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hxy)
        have h1 : x + (if z ^^ q then 2 ^ m else 0) < 2 ^ (m + 1) := by cases (z ^^ q) <;> rw [Nat.pow_succ] <;> simp <;> omega
        have hmod1 : ((x + if z ^^ q then 2 ^ m else 0) + (y + if q then 2 ^ m else 0) * 2 ^ (m + 1)) % 2 ^ (m + 1) =
            x + if z ^^ q then 2 ^ m else 0 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
        have hdiv1 : ((x + if z ^^ q then 2 ^ m else 0) + (y + if q then 2 ^ m else 0) * 2 ^ (m + 1)) / 2 ^ (m + 1) =
            y + if q then 2 ^ m else 0 := by
          rw [Nat.add_mul_div_right _ _ hpos1, Nat.div_eq_of_lt h1, Nat.zero_add]
        have hxm : (x + if z ^^ q then 2 ^ m else 0) % 2 ^ m = x := by
          cases (z ^^ q) <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have hym : (y + if q then 2 ^ m else 0) % 2 ^ m = y := by
          cases q <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        have hpb : (x + if z ^^ q then 2 ^ m else 0).testBit m = (z ^^ q) := htest_add (z ^^ q) hx
        have hqb : (y + if q then 2 ^ m else 0).testBit m = q := htest_add q hy
        dsimp only [x, y, z] at hmod1 hdiv1 hxm hym hpb hqb
        apply Prod.ext
        · apply Fin.ext
          simp only [hmod1, hdiv1, hxm, hym, hpb, hqb]
          have hzq : ((w.val.testBit (2 * m) ^^ q) ^^ q) = w.val.testBit (2 * m) := by
            cases w.val.testBit (2 * m) <;> cases q <;> rfl
          rw [hzq]
          have hxy_rec : w.val % 2 ^ (2 * m) % 2 ^ m + w.val % 2 ^ (2 * m) / 2 ^ m * 2 ^ m = w.val % 2 ^ (2 * m) := by
            have := Nat.div_add_mod (w.val % 2 ^ (2 * m)) (2 ^ m)
            rw [Nat.mul_comm] at this; omega
          rw [hxy_rec]
          exact (hrec2m w.val w.isLt).symm
        · simp only [hdiv1, hqb]
      have hdec_right : ∀ u : Fin (2 ^ (2 * (m + 1))), φ (dec u).1 (dec u).2 = u := by
        intro u
        dsimp [dec, φ, encCarry]
        have hxp : u.val % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ hpos1
        have hyq : u.val / 2 ^ (m + 1) < 2 ^ (m + 1) :=
          div_pow2_lt (n := m + 1) (a := m + 1) (by rw [← Nat.two_mul]; exact u.isLt)
        let x := u.val % 2 ^ (m + 1) % 2 ^ m
        let y := u.val / 2 ^ (m + 1) % 2 ^ m
        let pv := (u.val % 2 ^ (m + 1)).testBit m
        let qv := (u.val / 2 ^ (m + 1)).testBit m
        have hx : x < 2 ^ m := Nat.mod_lt _ hpos
        have hy : y < 2 ^ m := Nat.mod_lt _ hpos
        have hxy : x + y * 2 ^ m < 2 ^ (2 * m) := by
          have := pack_lt (n := m) (a := m) hx hy; rwa [← Nat.two_mul] at this
        have hmod_xy : ((x + y * 2 ^ m) + if pv ^^ qv then 2 ^ (2 * m) else 0) % 2 ^ (2 * m) = x + y * 2 ^ m := by
          cases (pv ^^ qv) <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hxy]
        have hbit_z : ((x + y * 2 ^ m) + if pv ^^ qv then 2 ^ (2 * m) else 0).testBit (2 * m) = (pv ^^ qv) := by
          cases (pv ^^ qv)
          · simp [Nat.testBit_lt_two_pow hxy]
          · simp only [↓reduceIte]; rw [testBit_add_two_pow_of_lt hxy]; simp
        have hxm : (x + y * 2 ^ m) % 2 ^ m = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
        have hym : (x + y * 2 ^ m) / 2 ^ m = y := by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
        dsimp only [x, y, pv, qv] at hmod_xy hbit_z hxm hym
        apply Fin.ext
        simp only [hmod_xy, hbit_z, hxm, hym]
        have hpq : (((u.val % 2 ^ (m + 1)).testBit m ^^ (u.val / 2 ^ (m + 1)).testBit m) ^^
                    (u.val / 2 ^ (m + 1)).testBit m) = (u.val % 2 ^ (m + 1)).testBit m := by
          cases (u.val % 2 ^ (m + 1)).testBit m <;> cases (u.val / 2 ^ (m + 1)).testBit m <;> rfl
        rw [hpq]
        have hrec_m : ∀ (v : Nat), v < 2 ^ (m + 1) →
            v % 2 ^ m + (if v.testBit m then 2 ^ m else 0) = v := by
          intro v hv
          by_cases hlow : v < 2 ^ m
          · rw [Nat.testBit_lt_two_pow hlow]; simp [Nat.mod_eq_of_lt hlow]
          · have hsub : v - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hv; omega
            have hveq : v = (v - 2 ^ m) + 2 ^ m := by omega
            have hb1 : v.testBit m = true := by rw [hveq, testBit_add_two_pow_of_lt hsub]; simp
            have hm : v % 2 ^ m = v - 2 ^ m := by conv => lhs; rw [hveq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
            rw [hb1, hm]; simp; omega
        have h1 := hrec_m (u.val % 2 ^ (m + 1)) hxp
        have h2 := hrec_m (u.val / 2 ^ (m + 1)) hyq
        rw [h1, h2]
        have := Nat.div_add_mod u.val (2 ^ (m + 1))
        rw [Nat.mul_comm] at this; omega
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun w₁ w₂ h => by
                  have := congrArg (fun u => (dec u).1) h; rwa [hdec_left, hdec_left] at this)
                  (nodup_finList _),
                nodup_map_of_inj (fun w₁ w₂ h => by
                  have := congrArg (fun u => (dec u).1) h; rwa [hdec_left, hdec_left] at this)
                  (nodup_finList _), ?_⟩
        intro u hu v hv heq
        subst heq
        rw [List.mem_map] at hu hv
        obtain ⟨w₁, _, rfl⟩ := hu
        obtain ⟨w₂, _, hEq⟩ := hv
        have := congrArg (fun u => (dec u).2) hEq
        rw [hdec_left, hdec_left] at this
        exact Bool.noConfusion this
      · intro u
        constructor
        · intro _
          rw [List.mem_append, List.mem_map, List.mem_map]
          cases hq : (dec u).2
          · left; exact ⟨(dec u).1, mem_finList _, by rw [← hq]; exact hdec_right u⟩
          · right; exact ⟨(dec u).1, mem_finList _, by rw [← hq]; exact hdec_right u⟩
        · intro _; exact mem_finList u
    unfold derivSumInt
    rw [listSumInt_perm_eq (nodup_finList _) hφ_list.1 hφ_list.2,
        listSumInt_append, listSumInt_map, listSumInt_map, ← listSumInt_add]
    have hterm_eq : ∀ (w : Fin (2 ^ (2 * m + 1))) (q : Bool),
        signInt (carryFn (m + 1) (φ w q).val ^^
                 carryFn (m + 1) ((φ w q).val ^^^ (liftP sq p).x) ^^
                 parity (2 * (m + 1)) ((liftP sq p).z &&& (φ w q).val)) =
        signInt (sp && sq) *
        signInt (cmpPhaseFn m w.val ^^ cmpPhaseFn m (w.val ^^^ p.x) ^^ parity (2 * m + 1) (p.z &&& w.val)) := by
      intro w q
      let xy := w.val % 2 ^ (2 * m)
      let z := w.val.testBit (2 * m)
      have hxy : xy < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      let x := xy % 2 ^ m; let y := xy / 2 ^ m
      have hx : x < 2 ^ m := Nat.mod_lt _ hpos
      have hy : y < 2 ^ m := div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hxy)
      have hxy_eq : x + y * 2 ^ m = xy := by
        have := Nat.div_add_mod xy (2 ^ m); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
      have ha_eq : ax + ay * 2 ^ m = a := by
        have := Nat.div_add_mod a (2 ^ m); rw [Nat.mul_comm] at this; dsimp [ax, ay]; omega
      have hb_eq : bx + by_ * 2 ^ m = b := by
        have := Nat.div_add_mod b (2 ^ m); rw [Nat.mul_comm] at this; dsimp [bx, by_]; omega
      have hcmp1 : cmpPhaseFn m w.val = (z && carryBit m x y) := by
        unfold cmpPhaseFn carryFn; rfl
      have hcmp2 : cmpPhaseFn m (w.val ^^^ p.x) = ((z ^^ sz) && carryBit m (x ^^^ ax) (y ^^^ ay)) := by
        unfold cmpPhaseFn carryFn
        have htop : (w.val ^^^ p.x).testBit (2 * m) = (z ^^ sz) := Nat.testBit_xor w.val p.x (2 * m)
        have hmod_xor : (w.val ^^^ p.x) % 2 ^ (2 * m) = (x ^^^ ax) + (y ^^^ ay) * 2 ^ m := by
          have hlow_eq : (w.val ^^^ p.x) % 2 ^ (2 * m) = xy ^^^ a := by
            have h1 := hrec2m w.val w.isLt
            have h2 := hrec2m p.x p.hx
            conv => lhs; rw [h1, h2]
            cases hz : w.val.testBit (2 * m) <;> cases hsz : p.x.testBit (2 * m)
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hxy ha)
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rw [Nat.xor_comm xy, xor_add_pow2_lt ha hxy, Nat.xor_comm a xy,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hxy ha)]
            · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
              rw [xor_add_pow2_lt hxy ha, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hxy ha)]
            · simp only [↓reduceIte]
              rw [xor_add_pow2_both hxy ha, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hxy ha)]
          rw [hlow_eq, ← hxy_eq, ← ha_eq, pack_xor hx hax]
        rw [htop, hmod_xor, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hax),
            Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.xor_lt_two_pow hx hax), Nat.zero_add]
      have hpar_cmp : parity (2 * m + 1) (p.z &&& w.val) =
          (parity m (bx &&& x) ^^ parity m (by_ &&& y) ^^ (tz && z)) := by
        simp only [parity, Nat.testBit_and]
        have hlow : parity (2 * m) (p.z &&& w.val) = (parity m (bx &&& x) ^^ parity m (by_ &&& y)) := by
          have hlow_congr : parity (2 * m) (p.z &&& w.val) = parity (2 * m) (b &&& xy) := by
            apply parity_congr; intro j hj
            rw [Nat.testBit_and, Nat.testBit_and]
            have hb1 : b.testBit j = p.z.testBit j := by simp [b, Nat.testBit_mod_two_pow, hj]
            have hb2 : xy.testBit j = w.val.testBit j := by simp [xy, Nat.testBit_mod_two_pow, hj]
            rw [hb1, hb2]
          rw [hlow_congr, ← hb_eq, ← hxy_eq, pack_and hbx hx, Nat.two_mul]
          exact parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left hbx)
        rw [hlow]
      dsimp [φ, liftP]
      change signInt (carryFn (m + 1) (encCarry m x y (z ^^ q) q) ^^
                      carryFn (m + 1) (encCarry m x y (z ^^ q) q ^^^ encCarry m ax ay sp sq) ^^
                      parity (2 * (m + 1)) (encCarry m bx by_ tp tq &&& encCarry m x y (z ^^ q) q)) = _
      rw [henc_xor (z ^^ q) q sp sq hx hy hax hay,
          henc_carry (z ^^ q) q hx hy,
          henc_carry ((z ^^ q) ^^ sp) (q ^^ sq) (Nat.xor_lt_two_pow hx hax) (Nat.xor_lt_two_pow hy hay),
          henc_par tp tq (z ^^ q) q hbx hby hx hy,
          hcmp1, hcmp2, hpar_cmp]
      dsimp [sp, tp, tq]
      cases z <;> cases q <;> cases sz <;> cases sq <;> cases tz <;>
        cases carryBit m x y <;> cases carryBit m (x ^^^ ax) (y ^^^ ay) <;>
        cases parity m (bx &&& x) <;> cases parity m (by_ &&& y) <;> decide
    have hsum_step : listSumInt (finList (2 ^ (2 * m + 1))) (fun w =>
        signInt (carryFn (m + 1) (φ w false).val ^^
                 carryFn (m + 1) ((φ w false).val ^^^ (liftP sq p).x) ^^
                 parity (2 * (m + 1)) ((liftP sq p).z &&& (φ w false).val)) +
        signInt (carryFn (m + 1) (φ w true).val ^^
                 carryFn (m + 1) ((φ w true).val ^^^ (liftP sq p).x) ^^
                 parity (2 * (m + 1)) ((liftP sq p).z &&& (φ w true).val))) =
        listSumInt (finList (2 ^ (2 * m + 1))) (fun w =>
          (2 * signInt (sp && sq)) *
          signInt (cmpPhaseFn m w.val ^^ cmpPhaseFn m (w.val ^^^ p.x) ^^ parity (2 * m + 1) (p.z &&& w.val))) := by
      apply listSumInt_congr
      intro w _
      rw [hterm_eq w false, hterm_eq w true]
      grind
    rw [hsum_step, listSumInt_mul_left]
  have henc_inj : ∀ {x₁ y₁ x₂ y₂ : Nat} {a₁ b₁ a₂ b₂ : Bool},
      x₁ < 2 ^ m → y₁ < 2 ^ m → x₂ < 2 ^ m → y₂ < 2 ^ m →
      encCarry m x₁ y₁ a₁ b₁ = encCarry m x₂ y₂ a₂ b₂ →
      x₁ = x₂ ∧ y₁ = y₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
    intro x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ hx₁ hy₁ hx₂ hy₂ he
    unfold encCarry at he
    have h1 : x₁ + (if a₁ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases a₁ <;> rw [Nat.pow_succ] <;> simp <;> omega
    have h2 : x₂ + (if a₂ then 2 ^ m else 0) < 2 ^ (m + 1) := by cases a₂ <;> rw [Nat.pow_succ] <;> simp <;> omega
    have hmod := congrArg (· % 2 ^ (m + 1)) he
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hdiv := congrArg (· / 2 ^ (m + 1)) he
    rw [Nat.add_mul_div_right _ _ hpos1, Nat.add_mul_div_right _ _ hpos1,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.zero_add, Nat.zero_add] at hdiv
    have hx_eq : x₁ = x₂ := by
      have := congrArg (· % 2 ^ m) hmod
      cases a₁ <;> cases a₂ <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at this <;> exact this
    have hy_eq : y₁ = y₂ := by
      have := congrArg (· % 2 ^ m) hdiv
      cases b₁ <;> cases b₂ <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at this <;> exact this
    have ha_eq : a₁ = a₂ := by
      have h := congrArg (·.testBit m) hmod
      rw [htest_add a₁ hx₁, htest_add a₂ hx₂] at h
      exact h
    have hb_eq : b₁ = b₂ := by
      have h := congrArg (·.testBit m) hdiv
      rw [htest_add b₁ hy₁, htest_add b₂ hy₂] at h
      exact h
    exact ⟨hx_eq, hy_eq, ha_eq, hb_eq⟩
  have hliftP_inj : ∀ sq, Function.Injective (liftP sq) := by
    intro sq p₁ p₂ h
    have hx := congrArg Pauli.x h; have hz := congrArg Pauli.z h
    dsimp [liftP] at hx hz
    have ha1 : p₁.x % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have ha2 : p₂.x % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hb1 : p₁.z % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hb2 : p₂.z % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨hax, hay, hsp, _⟩ := henc_inj (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha1))
      (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha2)) hx
    obtain ⟨hbx, hby, htp, _⟩ := henc_inj (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hb1))
      (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact hb2)) hz
    have hsz : p₁.x.testBit (2 * m) = p₂.x.testBit (2 * m) := by
      cases h1 : p₁.x.testBit (2 * m) <;> cases h2 : p₂.x.testBit (2 * m) <;> cases sq <;>
        simp [h1, h2] at hsp ⊢
    have htz : p₁.z.testBit (2 * m) = p₂.z.testBit (2 * m) := by
      cases h1 : p₁.z.testBit (2 * m) <;> cases h2 : p₂.z.testBit (2 * m) <;> cases sq <;>
        simp [h1, h2] at htp ⊢
    have hdm : ∀ (v : Nat), v < 2 ^ (2 * m + 1) →
        v = (v % 2 ^ (2 * m) % 2 ^ m + (v % 2 ^ (2 * m) / 2 ^ m) * 2 ^ m) +
            if v.testBit (2 * m) then 2 ^ (2 * m) else 0 := by
      intro v hv
      have h1 := hrec2m v hv
      have h2 := Nat.div_add_mod (v % 2 ^ (2 * m)) (2 ^ m)
      rw [Nat.mul_comm] at h2
      omega
    apply Pauli.ext
    · rw [hdm p₁.x p₁.hx, hdm p₂.x p₂.hx, hax, hay, hsz]
    · rw [hdm p₁.z p₁.hz, hdm p₂.z p₂.hz, hbx, hby, htz]
  let Wc' := Wf.map (liftP false) ++ Wf.map (liftP true)
  have hWc'_nd : Wc'.Nodup := by
    dsimp [Wc']
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (hliftP_inj false) hWfnd,
            nodup_map_of_inj (hliftP_inj true) hWfnd, ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_map] at hu hv
    obtain ⟨p₁, _, rfl⟩ := hu
    obtain ⟨p₂, _, hEq⟩ := hv
    have hx := congrArg Pauli.x hEq
    dsimp [liftP] at hx
    have ha1 : p₁.x % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have ha2 : p₂.x % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨_, _, _, hsq⟩ := henc_inj (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha2))
      (Nat.mod_lt _ hpos)
      (div_pow2_lt (n := m) (a := m) (by rw [← Nat.two_mul]; exact ha1)) hx
    exact Bool.noConfusion hsq
  have hWc'_len : Wc'.length = (2 ^ (m + 2) - 1) * 2 ^ (2 * (m + 1) - 1) := by
    dsimp [Wc']
    rw [List.length_append, List.length_map, List.length_map, hWflen]
    have hpow : 2 ^ (2 * (m + 1) - 1) = 2 ^ (2 * m) + 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.pow_succ]; omega
    rw [hpow, Nat.mul_add]
  refine ⟨Wc', hWc'_nd, hWc'_len, ?_⟩
  intro u hu
  dsimp [Wc'] at hu
  rw [List.mem_append, List.mem_map, List.mem_map] at hu
  rcases hu with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨q, hq_odd, hq_eq⟩ := hWfodd p hp
    rw [hderiv_lift false p, hq_eq]
    refine ⟨signInt ((p.x.testBit (2 * m) ^^ false) && false) * q, ?_, ?_⟩
    · simp [signInt]; exact hq_odd
    · rw [Int.pow_succ]; dsimp [signInt]; grind
  · obtain ⟨q, hq_odd, hq_eq⟩ := hWfodd p hp
    rw [hderiv_lift true p, hq_eq]
    refine ⟨signInt ((p.x.testBit (2 * m) ^^ true) && true) * q, ?_, ?_⟩
    · cases p.x.testBit (2 * m) <;> simp [signInt] <;> omega
    · rw [Int.pow_succ]; cases p.x.testBit (2 * m) <;> dsimp [signInt] <;> grind

/-- Base case k = 2 for carryFn 2 on 4 qubits: 56 Pauli labels with derivSumInt = odd * 8. -/
private theorem carry_witness_base2 :
    ∃ Wc : List (Pauli 4),
      Wc.Nodup ∧ Wc.length = (2 ^ 3 - 1) * 2 ^ 3 ∧
      ∀ p ∈ Wc, ∃ m : Int, m % 2 ≠ 0 ∧
        derivSumInt 4 (carryFn 2) p.x p.z = m * (2 : Int) ^ 3 := by
  let Wc2 : List (Pauli 4) :=
    (allPaulis 4).filter (fun p =>
      let s := derivSumInt 4 (carryFn 2) p.x p.z
      decide (s % 8 = 0 ∧ (s / 8) % 2 ≠ 0))
  have hWc2_nd : Wc2.Nodup := (nodup_allPaulis 4).filter _
  have hWc2_len : Wc2.length = (2 ^ 3 - 1) * 2 ^ 3 := by decide
  have hWc2_odd : ∀ p ∈ Wc2, ∃ m : Int, m % 2 ≠ 0 ∧
      derivSumInt 4 (carryFn 2) p.x p.z = m * (2 : Int) ^ 3 := by
    intro p hp
    dsimp [Wc2] at hp
    rw [List.mem_filter] at hp
    have hcond := of_decide_eq_true hp.2
    refine ⟨derivSumInt 4 (carryFn 2) p.x p.z / 8, hcond.2, ?_⟩
    have hdiv := Int.mul_ediv_add_emod (derivSumInt 4 (carryFn 2) p.x p.z) 8
    have h8 : (2 : Int) ^ (3 : Nat) = 8 := by decide
    rw [h8]; omega
  exact ⟨Wc2, hWc2_nd, hWc2_len, hWc2_odd⟩

/-- Simultaneous exact induction (Astra's Comparator.md):
    For every k ≥ 2:
    1. carryFn k on 2k bits has a duplicate-free list W_c of length (2^(k+1) - 1) * 2^(2k - 1)
       of Pauli labels where derivSumInt (2k) (carryFn k) is an odd multiple of 2^(k + 1)
       (reduced denominator 2^(k - 1));
    2. cmpPhaseFn k on 2k + 1 bits has a duplicate-free list W_cmp of length (2^(k+2) - 1) * 2^(2k)
       of Pauli labels where derivSumInt (2k + 1) (cmpPhaseFn k) is an odd multiple of 2^(k + 1)
       (reduced denominator 2^k). -/
theorem carry_and_cmp_witnesses (k : Nat) (hk : 2 ≤ k) :
    (∃ Wc : List (Pauli (2 * k)),
      Wc.Nodup ∧ Wc.length = (2 ^ (k + 1) - 1) * 2 ^ (2 * k - 1) ∧
      ∀ p ∈ Wc, ∃ m : Int, m % 2 ≠ 0 ∧
        derivSumInt (2 * k) (carryFn k) p.x p.z = m * (2 : Int) ^ (k + 1)) ∧
    (∃ Wf : List (Pauli (2 * k + 1)),
      Wf.Nodup ∧ Wf.length = (2 ^ (k + 2) - 1) * 2 ^ (2 * k) ∧
      ∀ p ∈ Wf, ∃ m : Int, m % 2 ≠ 0 ∧
        derivSumInt (2 * k + 1) (cmpPhaseFn k) p.x p.z = m * (2 : Int) ^ (k + 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        obtain ⟨Wc2, hWc2_nd, hWc2_len, hWc2_odd⟩ := carry_witness_base2
        exact ⟨⟨Wc2, hWc2_nd, hWc2_len, hWc2_odd⟩,
               cmp_witness_of_carry_witness (by decide) Wc2 hWc2_nd hWc2_len hWc2_odd⟩
      | succ k'' =>
        obtain ⟨_, Wf_prev, hWf_nd, hWf_len, hWf_odd⟩ := ih (by omega)
        obtain ⟨Wc_cur, hWc_nd, hWc_len, hWc_odd⟩ :=
          carry_witness_of_cmp_witness Wf_prev hWf_nd hWf_len hWf_odd
        exact ⟨⟨Wc_cur, hWc_nd, hWc_len, hWc_odd⟩,
               cmp_witness_of_carry_witness (by omega) Wc_cur hWc_nd hWc_len hWc_odd⟩

/-! ## 6. Physical Reversible k-Bit Comparator Unitary & End-to-End Unconditional Theorems -/

/-- Index permutation of the (2k + 1)-qubit reversible comparator CMP_k:
    |x, y, z⟩ ↦ |x, y, z ⊕ [x > y]⟩ (low k bits = x, middle k bits = y, top bit 2k = z). -/
def cmpFlip (k : Nat) (idx : Fin (2 ^ (2 * k + 1))) : Fin (2 ^ (2 * k + 1)) :=
  let xy := idx.val % 2 ^ (2 * k)
  let x := xy % 2 ^ k
  let y := xy / 2 ^ k
  if cmpGt x y then
    ⟨idx.val ^^^ 2 ^ (2 * k),
     Nat.xor_lt_two_pow idx.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩
  else idx

/-- Exact unitary action of the (2k + 1)-qubit reversible comparator CMP_k on StateVec (2k + 1). -/
def applyCMP (k : Nat) (ψ : StateVec (2 * k + 1)) : StateVec (2 * k + 1) :=
  fun idx => ψ (cmpFlip k idx)

/-- Exact unitary measurement-free Clifford+T implementation of CMP_k with a clean stabilizer ancillas. -/
def ImplementsCMP (k a : Nat) (circ : Circuit (2 * k + 1 + a)) : Prop :=
  ∃ (φ_in φ_out : StateVec a) (ζ : DZ8),
    IsStabilizerState φ_in ∧
    IsStabilizerState φ_out ∧
    DZ8.conj ζ * ζ = 1 ∧
    ∀ α : StateVec (2 * k + 1),
      evalCircuit circ (tensorState α φ_in) = scaleVec ζ (tensorState (applyCMP k α) φ_out)

/-- Pauli X^{\otimes k} on the y-register (bits k .. 2k - 1) of a (2k + 1)-qubit state. -/
def yComplementPauli (k : Nat) : Pauli (2 * k + 1) :=
  ⟨(2 ^ k - 1) * 2 ^ k, 0, by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hlt := pack_lt (n := k) (a := k) hpos (by omega : 2 ^ k - 1 < 2 ^ k)
    rw [Nat.zero_add, ← Nat.two_mul] at hlt
    rw [Nat.pow_succ]; omega,
    Nat.pow_pos (by decide)⟩

/-- Exact 1-call Clifford reduction:
    X_y · H_{2k} · CMP_k (|+⟩^{⊗ 2k} ⊗ |0⟩) = |Φ_k⟩ = cmpPhaseState k. -/
theorem clifford_cmp_init_eq_cmpPhaseState (k : Nat) :
    applyPauli (yComplementPauli k)
      (hadamard ⟨2 * k, by omega⟩
        (applyCMP k (applyLowH (2 * k + 1) (2 * k) (by omega) (ketZero (2 * k + 1))))) =
    cmpPhaseState k := by
  funext idx
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpos2k : 0 < 2 ^ (2 * k) := Nat.pow_pos (by decide)
  have he : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  -- First simplify applyPauli (yComplementPauli k): z = 0 so pauliPhase = 1!
  have hph1 : pauliPhase (yComplementPauli k) idx.val = 1 := by
    unfold pauliPhase yComplementPauli
    simp [popcount_zero_val, parity_zero_val, DZ8.iPow_zero, DZ8.sign_false, DZ8.one_mul]
  dsimp [applyPauli]
  rw [hph1, DZ8.one_mul]
  let idx' : Fin (2 ^ (2 * k + 1)) :=
    ⟨idx.val ^^^ (2 ^ k - 1) * 2 ^ k, Nat.xor_lt_two_pow idx.isLt (yComplementPauli k).hx⟩
  -- Decompose idx into (x, y, z) and show idx' has (x, y ^^^ (2^k - 1), z)
  let xy := idx.val % 2 ^ (2 * k)
  let z := idx.val.testBit (2 * k)
  have hxy : xy < 2 ^ (2 * k) := Nat.mod_lt _ hpos2k
  let x := xy % 2 ^ k
  let y := xy / 2 ^ k
  have hx : x < 2 ^ k := Nat.mod_lt _ hpos
  have hy : y < 2 ^ k := div_pow2_lt (n := k) (a := k) (by rw [← Nat.two_mul]; exact hxy)
  have hxy_eq : xy = x + y * 2 ^ k := by
    have := Nat.div_add_mod xy (2 ^ k); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
  have hidx_eq : idx.val = xy + if z then 2 ^ (2 * k) else 0 := by
    by_cases hlow : idx.val < 2 ^ (2 * k)
    · have hz0 : z = false := Nat.testBit_lt_two_pow hlow
      rw [hz0]; simp [xy, Nat.mod_eq_of_lt hlow]
    · have hsub : idx.val - 2 ^ (2 * k) < 2 ^ (2 * k) := by rw [Nat.pow_succ] at idx; omega
      have heq : idx.val = (idx.val - 2 ^ (2 * k)) + 2 ^ (2 * k) := by omega
      have hz1 : z = true := by dsimp [z]; rw [heq, testBit_add_two_pow_of_lt hsub]; simp
      have hm : xy = idx.val - 2 ^ (2 * k) := by dsimp [xy]; conv => lhs; rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [hz1, hm]; simp; omega
  have hmask_lt : (2 ^ k - 1) * 2 ^ k < 2 ^ (2 * k) := by
    have := pack_lt (n := k) (a := k) hpos (by omega : 2 ^ k - 1 < 2 ^ k)
    rwa [Nat.zero_add, ← Nat.two_mul] at this
  have hidx'_val : idx'.val = (x + (y ^^^ (2 ^ k - 1)) * 2 ^ k) + if z then 2 ^ (2 * k) else 0 := by
    dsimp [idx']
    have hxy_xor : xy ^^^ (2 ^ k - 1) * 2 ^ k = x + (y ^^^ (2 ^ k - 1)) * 2 ^ k := by
      conv => lhs; rw [hxy_eq]; arg 2; rw [show (2 ^ k - 1) * 2 ^ k = 0 + (2 ^ k - 1) * 2 ^ k by omega]
      rw [pack_xor hx hpos, Nat.xor_zero]
    conv => lhs; rw [hidx_eq]
    cases z
    · simp [hxy_xor]
    · simp only [↓reduceIte]; rw [xor_add_pow2_lt hxy hmask_lt, hxy_xor]
  have hxy'_lt : x + (y ^^^ (2 ^ k - 1)) * 2 ^ k < 2 ^ (2 * k) := by
    have := pack_lt (n := k) (a := k) hx (Nat.xor_lt_two_pow hy (by omega : 2 ^ k - 1 < 2 ^ k))
    rwa [← Nat.two_mul] at this
  have hidx'_bit : idx'.val.testBit (2 * k) = z := by
    rw [hidx'_val]
    cases z
    · simp [Nat.testBit_lt_two_pow hxy'_lt]
    · simp [testBit_add_two_pow_of_lt hxy'_lt]
  have hidx'_mod : idx'.val % 2 ^ (2 * k) = x + (y ^^^ (2 ^ k - 1)) * 2 ^ k := by
    rw [hidx'_val]
    cases z <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hxy'_lt]
  have hidx'_xor_mod : (idx'.val ^^^ 2 ^ (2 * k)) % 2 ^ (2 * k) = x + (y ^^^ (2 ^ k - 1)) * 2 ^ k := by
    rw [hidx'_val]
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h0 : (x + (y ^^^ (2 ^ k - 1)) * 2 ^ k) ^^^ 2 ^ (2 * k) =
          (x + (y ^^^ (2 ^ k - 1)) * 2 ^ k) + 2 ^ (2 * k) := by
        have h := xor_add_pow2_lt (q := 2 * k) (x := 0) (a := x + (y ^^^ (2 ^ k - 1)) * 2 ^ k) hpos2k hxy'_lt
        rwa [Nat.zero_add, Nat.zero_xor, Nat.xor_comm] at h
      rw [h0, Nat.add_mod_right, Nat.mod_eq_of_lt hxy'_lt]
    · simp only [↓reduceIte]
      have h := xor_add_pow2_both hxy'_lt hpos2k
      rw [Nat.zero_add, Nat.xor_zero] at h
      rw [h, Nat.mod_eq_of_lt hxy'_lt]
  -- Evaluate hadamard ∘ applyCMP ∘ applyLowH at idx'!
  dsimp [hadamard, applyCMP, cmpPhaseState]
  rw [applyLowH_ketZero (2 * k + 1) (2 * k) (by omega),
      applyLowH_ketZero (2 * k + 1) (2 * k) (by omega)]
  have hcmp_gt : cmpGt ((idx'.val % 2 ^ (2 * k)) % 2 ^ k) ((idx'.val % 2 ^ (2 * k)) / 2 ^ k) =
      carryBit k x y := by
    rw [hidx'_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
    exact cmpGt_eq_carryBit_complement hx hy
  have hcmp_gt2 : cmpGt (((idx'.val ^^^ 2 ^ (2 * k)) % 2 ^ (2 * k)) % 2 ^ k)
      (((idx'.val ^^^ 2 ^ (2 * k)) % 2 ^ (2 * k)) / 2 ^ k) = carryBit k x y := by
    rw [hidx'_xor_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
    exact cmpGt_eq_carryBit_complement hx hy
  -- Helper: (cmpFlip k w).val < 2^(2k) ↔ (w.val.testBit (2k) ^^ cmpGt_w) = false
  have hlt_iff_bit : ∀ w : Fin (2 ^ (2 * k + 1)),
      w.val < 2 ^ (2 * k) ↔ w.val.testBit (2 * k) = false := by
    intro w
    constructor
    · exact Nat.testBit_lt_two_pow
    · intro hb
      apply Classical.byContradiction
      intro hge
      have hsub : w.val - 2 ^ (2 * k) < 2 ^ (2 * k) := by rw [Nat.pow_succ] at w; omega
      have hweq : w.val = (w.val - 2 ^ (2 * k)) + 2 ^ (2 * k) := by omega
      rw [hweq, testBit_add_two_pow_of_lt hsub] at hb
      simp at hb
  have h1_iff : (cmpFlip k idx').val < 2 ^ (2 * k) ↔ (z ^^ carryBit k x y) = false := by
    rw [hlt_iff_bit]
    dsimp [cmpFlip]
    rw [hcmp_gt]
    cases carryBit k x y
    · simp [hidx'_bit]
    · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, hidx'_bit]
      cases z <;> simp
  have h2_iff : (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k) ↔
      (z ^^ carryBit k x y) = true := by
    rw [hlt_iff_bit]
    dsimp [cmpFlip]
    rw [hcmp_gt2]
    have hbit2 : (idx'.val ^^^ 2 ^ (2 * k)).testBit (2 * k) = !z := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow, hidx'_bit]; cases z <;> simp
    cases carryBit k x y
    · simp only [Bool.false_eq_true, ↓reduceIte, hbit2, Bool.xor_false]
      cases z <;> simp
    · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, hbit2]
      cases z <;> simp
  have hpow : DZ8.invSqrt2 * DZ8.invSqrt2 ^ (2 * k) = DZ8.invSqrt2 ^ (2 * k + 1) := by
    rw [DZ8.pow_succ, DZ8.mul_comm]
  change DZ8.invSqrt2 *
      ((DZ8.sign (idx'.val.testBit (2 * k)) *
          if (cmpFlip k idx').val < 2 ^ (2 * k) then DZ8.invSqrt2 ^ (2 * k) else 0) +
        if (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k)
        then DZ8.invSqrt2 ^ (2 * k) else 0) =
    DZ8.sign (z && carryBit k x y) * DZ8.invSqrt2 ^ (2 * k + 1)
  rw [hidx'_bit]
  cases hz : z <;> cases hc : carryBit k x y
  · have h1 : (cmpFlip k idx').val < 2 ^ (2 * k) := h1_iff.mpr (by simp [hz, hc])
    have h2 : ¬ (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k) := by
      rw [h2_iff]; simp [hz, hc]
    simp only [h1, h2, Bool.false_and, ↓reduceIte, DZ8.sign_false, DZ8.one_mul,
               DZ8.add_zero, hpow]
  · have h1 : ¬ (cmpFlip k idx').val < 2 ^ (2 * k) := by rw [h1_iff]; simp [hz, hc]
    have h2 : (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k) :=
      h2_iff.mpr (by simp [hz, hc])
    simp only [h1, h2, Bool.false_and, ↓reduceIte, DZ8.sign_false, DZ8.one_mul,
               DZ8.mul_zero, DZ8.zero_add, hpow]
  · have h1 : ¬ (cmpFlip k idx').val < 2 ^ (2 * k) := by rw [h1_iff]; simp [hz, hc]
    have h2 : (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k) :=
      h2_iff.mpr (by simp [hz, hc])
    simp only [h1, h2, Bool.and_false, ↓reduceIte, DZ8.sign_false, DZ8.one_mul,
               DZ8.mul_zero, DZ8.zero_add, hpow]
  · have h1 : (cmpFlip k idx').val < 2 ^ (2 * k) := h1_iff.mpr (by simp [hz, hc])
    have h2 : ¬ (cmpFlip k ⟨idx'.val ^^^ 2 ^ (2 * k), Nat.xor_lt_two_pow idx'.isLt he⟩).val < 2 ^ (2 * k) := by
      rw [h2_iff]; simp [hz, hc]
    simp only [h1, h2, Bool.and_self, ↓reduceIte, DZ8.sign_true, DZ8.neg_mul,
               DZ8.one_mul, DZ8.add_zero, DZ8.mul_neg, hpow]

/-- Applying a Pauli operator on the low n qubits of an (n + a)-qubit tensor product acts only
    on the data register. -/
theorem applyPauli_tensorState_low {n a : Nat} (p : Pauli n) (ψ₁ : StateVec n) (ψ₂ : StateVec a) :
    applyPauli (tensorPauli p (Pauli.zero a)) (tensorState ψ₁ ψ₂) =
    tensorState (applyPauli p ψ₁) ψ₂ := by
  funext idx
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let x := idx.val % 2 ^ n
  let y := idx.val / 2 ^ n
  have hx : x < 2 ^ n := Nat.mod_lt _ hpos
  have hy : y < 2 ^ a := div_pow2_lt idx.isLt
  have hidx_eq : idx.val = x + y * 2 ^ n := by
    have := Nat.div_add_mod idx.val (2 ^ n); rw [Nat.mul_comm] at this; dsimp [x, y]; omega
  dsimp [applyPauli, tensorPauli, Pauli.zero]
  have hph : pauliPhase (tensorPauli p (Pauli.zero a)) idx.val = pauliPhase p x := by
    unfold pauliPhase
    dsimp [tensorPauli, Pauli.zero]
    rw [hidx_eq, pack_and p.hx p.hz, popcount_pack (Nat.lt_of_le_of_lt Nat.and_le_left p.hx),
        Nat.zero_and, popcount_zero_val, Nat.add_zero]
    rw [pack_xor hx p.hx, pack_and p.hz (Nat.xor_lt_two_pow hx p.hx),
        parity_pack (Nat.lt_of_le_of_lt Nat.and_le_left p.hz), Nat.zero_and,
        parity_zero_val, Bool.xor_false]
  dsimp [tensorPauli, Pauli.zero] at hph
  rw [hph]
  have hxor : idx.val ^^^ (p.x + 0 * 2 ^ n) = (x ^^^ p.x) + y * 2 ^ n := by
    rw [hidx_eq, pack_xor hx p.hx, Nat.xor_zero]
  have h1 := svAt_tensorState_pack ψ₁ ψ₂ (Nat.xor_lt_two_pow hx p.hx) hy
  rw [← hxor, svAt_lt _ (Nat.xor_lt_two_pow idx.isLt (pack_lt p.hx (Nat.pow_pos (by decide)))),
      svAt_lt _ (Nat.xor_lt_two_pow hx p.hx), svAt_lt _ hy] at h1
  have h2 := svAt_tensorState_pack (applyPauli p ψ₁) ψ₂ hx hy
  rw [← hidx_eq, svAt_lt _ idx.isLt, svAt_lt _ hx, svAt_lt _ hy] at h2
  rw [h1, h2]
  dsimp [applyPauli]
  rw [DZ8.mul_assoc]

/-- One-call state-to-gate transfer for the reversible k-bit comparator CMP_k:
    appending H_{2k} and X_y (both exact Cliffords, 0 extra T gates) prepares |Φ_k⟩. -/
theorem cmp_implies_prepares_cmpPhaseState {k a : Nat} {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMP k a circ) :
    ∃ circ' : Circuit (2 * k + 1 + a),
      tCount circ' = tCount circ ∧
      PreparesState (cmpPhaseState k) a circ' := by
  obtain ⟨φ_in, φ_out, ζ, hφ_in, hφ_out, hζ, heval⟩ := himp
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
    refine ⟨tensorState α φ_in, φ_out, ζ, hψ_in_stab, hφ_out, hζ, ?_⟩
    have hH_scale : ∀ (j : Fin (2 * k + 1 + a)) (c : DZ8) (ψ : StateVec (2 * k + 1 + a)),
        hadamard j (scaleVec c ψ) = scaleVec c (hadamard j ψ) := by
      intro j c ψ; funext idx; dsimp [hadamard, scaleVec]
      rw [DZ8.left_distrib, DZ8.left_distrib, DZ8.left_distrib]; ac_rfl
    rw [evalCircuit_append, heval α]
    dsimp [evalCircuit, applyGate, hGate, xGate]
    rw [hH_scale hIdx,
        hadamard_tensorState_low ⟨2 * k, by omega⟩,
        applyPauli_scale,
        applyPauli_tensorState_low (yComplementPauli k),
        clifford_cmp_init_eq_cmpPhaseState k]

/-- End-to-end unconditional theorem (Astra's Comparator.md):
    Every exact unitary measurement-free Clifford+T circuit with a clean stabilizer ancillas
    implementing the reversible k-bit comparator CMP_k (for every k ≥ 2) satisfies
    Counting.Covers k (tCount circ)! -/
theorem comparator_covers {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMP k a circ) :
    Counting.Covers k (tCount circ) := by
  obtain ⟨circ', ht_eq, ψ_in, φ_out, ζ, hψ_in, hφ_out, hζ, heval⟩ :=
    cmp_implies_prepares_cmpPhaseState himp
  rw [← ht_eq]
  obtain ⟨_, Wf, hWf_nd, hWf_len, hWf_odd⟩ := carry_and_cmp_witnesses k hk
  have hWf_denom : ∀ p ∈ Wf, DZ8.DenomGePow2 k (pauliExp (cmpPhaseState k) p) := by
    intro p hp
    obtain ⟨q, hq_odd, hq_eq⟩ := hWf_odd p hp
    exact denomGe_of_derivSumInt (by omega) (by omega) (cmpPhaseFn k) (cmpPhaseState k)
      (fun x => rfl) p q hq_odd (by simpa [show 2 * k + 1 - k = k + 1 by omega] using hq_eq)
  obtain ⟨W, hWnd, hWlen, hWdenom⟩ := clean_ancilla_witness_lift hφ_out Wf hWf_nd hWf_denom
  have hWlen_eq : W.length = (2 ^ (k + 2) - 1) * 2 ^ (2 * k) * 2 ^ a := by
    rw [hWlen, hWf_len]
  have hWpos : 0 < W.length := by
    rw [hWlen_eq]
    have h1 : 1 ≤ 2 ^ (k + 2) - 1 := by
      have : 16 ≤ 2 ^ (k + 2) := calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.mul_pos (Nat.mul_pos h1 (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hWcirc : ∀ p ∈ W, DZ8.DenomGePow2 k (pauliExp (evalCircuit circ' ψ_in) p) := by
    intro p hp
    rw [heval, pauliExp_scale_unit ζ hζ]
    exact hWdenom p hp
  obtain ⟨t, L, hs_eq, hTree, hWleL⟩ :=
    circuit_tree_of_witness (by omega) circ' ψ_in (stabilizerState_hasPauliSupport hψ_in)
      W hWnd hWpos hWcirc
  refine ⟨2 ^ (2 * k + 1 + a), L, t, Nat.pow_pos (by decide), hs_eq, hTree, ?_⟩
  have h2pow : 2 ^ (2 * k + 1 + a) = 2 * (2 ^ (2 * k) * 2 ^ a) := by
    rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
  have hLHS : 2 ^ (2 * k + 1 + a) * (2 ^ (k + 2) - 1) = 2 * W.length := by
    rw [h2pow, hWlen_eq]; ac_rfl
  rw [hLHS]
  exact Nat.mul_le_mul_left 2 hWleL

/-- Unconditional all-size linear lower bound for the reversible k-bit comparator CMP_k (k ≥ 2):
    50 * tCount > 111 * k, i.e., tCount > 2.22 * k. -/
theorem comparator_linear_lower_bound {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMP k a circ) :
    111 * k < 50 * tCount circ :=
  Counting.toffoliLinear (comparator_covers hk himp)

/-- Unconditional theorem: for EVERY k ≥ 2, the reversible k-bit comparator CMP_k requires
    at least 2k + 2 T gates, strictly beating Jiang & Wang's unitary stabilizer nullity 2k + 1
    at EVERY bit width k ≥ 2! -/
theorem comparator_beats_nullity {k a : Nat} (hk : 2 ≤ k) {circ : Circuit (2 * k + 1 + a)}
    (himp : ImplementsCMP k a circ) :
    2 * k + 2 ≤ tCount circ :=
  covers_ge_two_mul_add_two hk (comparator_covers hk himp)

/-- Unconditional theorem: for EVERY n ≥ 4, the n-qubit multi-controlled Toffoli C^{n-1} X
    requires at least 2n - 2 T gates (strictly beating the 2n - 4 single-denominator bound by ≥ 2). -/
theorem toffoli_ge_two_n_minus_two {n a : Nat} (hn : 4 ≤ n) {circ : Circuit (n + a)}
    (himp : ImplementsMCT n a (by omega) circ) :
    2 * n - 2 ≤ tCount circ := by
  have h := covers_ge_two_mul_add_two (by omega : 2 ≤ n - 2) (toffoli_covers (by omega) himp)
  omega

end Paper2Bounds
