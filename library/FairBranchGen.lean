/- Arbitrary normalized pure final workspace extension of FairBranch.lean:
   1. Generalized weighted schedule-cover bound for WitnessA d (2^d f ∉ 2Z + sqrt(2)Z),
      excluding all schedules of BOTH parities with fewer than 2*d anticommuting choices.
   2. General fixed-path predicates ReachesGen and ImplementsGen allowing an arbitrary
      fixed normalized pure output workspace chi (path-dependent, phase absorbed into chi),
      while keeping pure stabilizer initial workspace. Proves old FairBranch.Reaches and
      FairBranch.Implements imply the new predicates, plus zero-data-slice extraction.
   3. Recovery of both fixed-path linear bounds 4419*d < 2000*paid path for C^{n-1} X
      (n >= 3, d = n - 2) and CMP_k (k >= 2, d = k) with arbitrary final workspace.
   4. Separate 64-qubit fair-path floor (s_b >= 139) via exact both-parities schedule
      counting schedCount s r = sum_{j=r}^s C(s, j), kernel-verified Pascal-row evaluation
      schedCount 138 124 = 5925821906260232192 < 2^63 - 1/2, and end-to-end theorem
      toffoli_64_path_gen.
   NOTE: FairBranch.lean is preserved untouched as the 7-declaration baseline regression check.
   The adaptive channel-to-path factorization on page 2 of FairPaths.md remains a separate
   written proof outside this fixed-path Lean certificate.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import FairBranch

open Paper2Bounds

namespace FairBranch

variable {q : Nat}

/-! ## 1. Generalized Weighted Cover Bound for WitnessA d (Both Parities Included!) -/

/-- Weighted cover bound for WitnessA d (2^d f ∉ 2Z + sqrt(2)Z).
    Excludes every schedule (even OR odd) with fewer than 2*d anticommuting choices,
    and retains every schedule (even OR odd) with at least 2*d anticommuting choices. -/
theorem cover_gen (c : List (Op q)) {f : Vec q} {a d : Nat}
    (hf : Box f) (hs : HasScale a f) :
    ∃ S : List (Pauli q),
      S.length * 10 ^ (2 * d) ≤ 2 ^ q * 10 ^ a * 11 ^ (cost c) ∧
      ∀ v, DZ8.WitnessA d (run c f v) → v ∈ S := by
  induction c generalizing a f with
  | nil =>
    obtain ⟨u, B, hi, hl, hm⟩ := hf
    by_cases h : a < 2 * d
    · refine ⟨[], by simp, ?_⟩
      intro v hv
      obtain ⟨z, hz⟩ := hs v
      rw [run, hz] at hv
      exact False.elim (hv (DZ8.inAScaled_ofInt_mul_invSqrt2_small h z))
    · refine ⟨affineSpan u B, ?_, fun v hv => hm v (DZ8.witnessA_ne_zero hv)⟩
      rw [length_affineSpan, cost, Nat.pow_zero, Nat.mul_one]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (isotropic_linIndep_le_q hi hl))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))
  | cons op r ih =>
    cases op with
    | cliff u hu => exact ih (box_cliff hf hu) (hasScale_clifford hu hs)
    | meas p sg => exact ih (box_meas hf p sg) (meas_scale hs p sg)
    | t j b =>
      have hc : Box (stepC j f) := by
        obtain ⟨u, B, hi, hl, hm⟩ := hf
        refine ⟨u, B, hi, hl, ?_⟩
        intro v hv
        apply hm
        intro h
        simp [stepC, h] at hv
      obtain ⟨C, hC, cC⟩ := ih hc (hasScale_stepC j hs)
      obtain ⟨A, hA, cA⟩ := ih (box_A hf j b) (hasScale_stepA j b hs)
      refine ⟨C ++ A, ?_, ?_⟩
      · rw [List.length_append, Nat.add_mul, cost, Nat.pow_succ]
        have he : 2 ^ q * 10 ^ (a + 1) * 11 ^ (cost r) = 2 ^ q * 10 ^ a * 11 ^ (cost r) * 10 := by
          rw [Nat.pow_succ]; ac_rfl
        rw [he] at hA
        rw [← Nat.mul_assoc]
        omega
      · intro v hv
        rw [run, run_add] at hv
        exact List.mem_append.mpr ((DZ8.witnessA_add hv).imp (cC v) (cA v))

theorem witnessA_bound {ψ : StateVec q} (hψ : IsStabilizerState ψ)
    (c : List (Op q)) {d : Nat} {W : List (Pauli q)} (hw : W.Nodup)
    (he : ∀ v ∈ W, DZ8.WitnessA d (run c (pauliExp ψ) v)) :
    W.length * 10 ^ (2 * d) ≤ 2 ^ q * 11 ^ (cost c) := by
  obtain ⟨B, _, hi, hl, hm, hz⟩ := stabilizerState_hasPauliSupport hψ
  have hf : Box (pauliExp ψ) := by
    refine ⟨Pauli.zero q, B, hi, hl, ?_⟩
    intro v hv
    rw [mem_affineSpan_iff, Pauli.zero_xor]
    exact hm v hv
  have hs : HasScale 0 (pauliExp ψ) := by
    intro v
    obtain ⟨z, h⟩ := hz v
    exact ⟨z, by rw [h, DZ8.pow_zero, DZ8.mul_one]⟩
  obtain ⟨S, hsz, hcov⟩ := cover_gen (d := d) c hf hs
  rw [Nat.pow_zero, Nat.mul_one] at hsz
  have hle : W.length ≤ S.length := length_le_of_nodup_subset hw (fun {v} h => hcov v (he v h))
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hsz

/-! ## 2. General Fixed-Path Predicates (Arbitrary Normalized Pure Final Workspace) -/

/-- State preparation requirement at the Pauli-vector level for a fixed path with pure
    stabilizer initial state ψ and ARBITRARY normalized pure final workspace χ. -/
def ReachesGen {n a : Nat} (c : List (Op (n + a))) (target : StateVec n) : Prop :=
  ∃ (ψ : StateVec (n + a)) (χ : StateVec a),
    IsStabilizerState ψ ∧ inner χ χ = 1 ∧
    run c (pauliExp ψ) = pauliExp (tensorState target χ)

/-- Fixed-path implementation of data unitary F with pure stabilizer initial workspace φ
    and an ARBITRARY fixed normalized pure output workspace χ independent of the data
    input α (the path may determine χ, and any common phase is absorbed into χ). -/
def ImplementsGen {n a : Nat} (path : List (Step (n + a))) (F : StateVec n → StateVec n) : Prop :=
  ∃ (φ χ : StateVec a),
    IsStabilizerState φ ∧ inner χ χ = 1 ∧
    ∀ α, replay path (tensorState α φ) = tensorState (F α) χ

/-- Old stabilizer-output Reaches implies general ReachesGen. -/
theorem reaches_to_gen {n a : Nat} {c : List (Op (n + a))} {target : StateVec n}
    (h : Reaches c target) : ReachesGen c target := by
  obtain ⟨ψ, φ, hψ, hφ, hr⟩ := h
  exact ⟨ψ, φ, hψ, isStabilizer_inner_self hφ, hr⟩

/-- Old stabilizer-output FairBranch.Implements implies general FairBranch.ImplementsGen. -/
theorem implements_to_gen {n a : Nat} {path : List (Step (n + a))} {F : StateVec n → StateVec n}
    (h : Implements path F) : ImplementsGen path F := by
  obtain ⟨φ, χ, ζ, hφ, hχ, hζ, hact⟩ := h
  refine ⟨φ, scaleVec ζ χ, hφ, inner_scaleVec_unit hζ (isStabilizer_inner_self hχ), ?_⟩
  intro α
  rw [hact α, scaleVec_tensorState_right]

/-- Slice extraction on a fixed path for C^{n-1} X (n >= 2): evaluating the DZ8 replay on
    |0⟩^{⊗ n} ⊗ φ yields χ as its x = 0 data slice. -/
theorem zeroDataSlice_replay_mctGen {n a : Nat} (hn : 2 ≤ n) {path : List (Step (n + a))}
    {φ χ : StateVec a}
    (hact : replay path (tensorState (ketZero n) φ) =
            tensorState (applyMCT n (by omega) (ketZero n)) χ) :
    zeroDataSlice (replay path (tensorState (ketZero n) φ)) = χ := by
  rw [hact, applyMCT_ketZero hn, zeroDataSlice_tensorState_ketZero]

/-- Slice extraction on a fixed path for CMP_k: evaluating the DZ8 replay on
    |0⟩^{⊗ (2k+1)} ⊗ φ yields χ as its x = 0 data slice. -/
theorem zeroDataSlice_replay_cmpGen {k a : Nat} {path : List (Step (2 * k + 1 + a))}
    {φ χ : StateVec a}
    (hact : replay path (tensorState (ketZero (2 * k + 1)) φ) =
            tensorState (applyCMP k (ketZero (2 * k + 1))) χ) :
    zeroDataSlice (replay path (tensorState (ketZero (2 * k + 1)) φ)) = χ := by
  rw [hact, applyCMP_ketZero k, zeroDataSlice_tensorState_ketZero]

/-! ## 3. Recovered Fixed-Path Linear Bounds 4419*d < 2000*paid path (Arbitrary Final Workspace) -/

theorem reachGen_linear {n a d : Nat} {c : List (Op (n + a))} {target : StateVec n}
    (h : ReachesGen c target) {W : List (Pauli n)} (hw : W.Nodup)
    (he : ∀ v ∈ W, ∃ m : Int, m % 2 ≠ 0 ∧ pauliExp target v = DZ8.mk (Z8.ofInt m) d)
    (hm : 2 ^ n * 2 ^ d < W.length) : 4419 * d < 2000 * cost c := by
  obtain ⟨ψ, χ, hψ, hχ, hr⟩ := h
  obtain ⟨L, hL, hlen, hwit⟩ := arbitrary_workspace_witness_lift hχ W hw he
  have hbound := witnessA_bound (d := d) hψ c hL (fun v hv => by rw [hr]; exact hwit v hv)
  have hbound' : W.length * 2 ^ a * 10 ^ (2 * d) ≤ 2 ^ (n + a) * 11 ^ (cost c) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hlen) hbound
  apply linear
  have hh : 2 ^ (n + a) * 200 ^ d < 2 ^ (n + a) * 11 ^ (cost c) := by
    apply Nat.lt_of_lt_of_le _ hbound'
    have e : 2 ^ (n + a) * 200 ^ d = 2 ^ n * 2 ^ d * 2 ^ a * 10 ^ (2 * d) := by
      rw [Nat.pow_add, show 200 = 2 * 10 ^ 2 by decide, Nat.mul_pow, Nat.pow_mul]
      ac_rfl
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hm
      (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left hh

private theorem many_gen {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2 ^ n * 2 ^ d < (2 ^ (d + 2) - 1) * 2 ^ (n - 1) := by
  have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have h1 : 2 * 2 ^ d < 2 ^ (d + 2) - 1 := by rw [Nat.pow_add]; omega
  have h : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv => lhs; rw [show n = n - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [h, Nat.mul_right_comm 2]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))

theorem fair_J_gen {n a : Nat} (hn : 3 ≤ n) {c : List (Op (n + a))}
    (h : ReachesGen c (stateJn n)) : 4419 * (n - 2) < 2000 * cost c := by
  apply reachGen_linear h (nodup_toffoliWitness n) (fun _ hp => mem_toffoliWitness_odd_div_pow2 hn hp)
  rw [length_toffoliWitness (by omega)]
  have hm := many_gen (n := n) (d := n - 2) (by omega) (by omega)
  rwa [show n - 2 + 2 = n by omega] at hm

theorem fair_comparator_phase_gen {k a : Nat} (hk : 2 ≤ k) {c : List (Op (2 * k + 1 + a))}
    (h : ReachesGen c (cmpPhaseState k)) : 4419 * k < 2000 * cost c := by
  obtain ⟨W, hnd, hlen, hw⟩ := cmpPhaseState_odd_div_pow2_witness k hk
  apply reachGen_linear h hnd hw
  rw [hlen]
  exact many_gen (n := 2 * k + 1) (d := k) (by omega) (by omega)

theorem transfer_gen {n a : Nat} {path : List (Step (n + a))} {F : StateVec n → StateVec n}
    (h : ImplementsGen path F) (i : Nat) (hi : i ≤ n)
    {U : StateVec (n + a) → StateVec (n + a)} (hu : IsCliffordOp U)
    {target : StateVec n}
    (hx : ∀ χ, U (tensorState (F (applyLowH n i hi (ketZero n))) χ) = tensorState target χ) :
    ∃ c : List (Op (n + a)), cost c = paid path ∧ ReachesGen c target := by
  obtain ⟨φ, χ, hφ, hχ, hact⟩ := h
  obtain ⟨c, hc, hr⟩ := interpret path hu
  let α := applyLowH n i hi (ketZero n)
  refine ⟨c, hc, tensorState α φ, χ, ?_, hχ, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hφ
    have h0 : IsStabilizerState (tensorState (ketZero n) (C (ketZero a))) := by
      rw [← liftRight_tensorState hC, tensorState_ketZero]
      exact isStabilizer_clifford (isClifford_liftRight n hC) (isStabilizer_ketZero (n + a))
    have h1 := isStabilizer_applyLowH (n + a) i (by omega) h0
    rwa [applyLowH_tensorState i hi] at h1
  · unfold α
    rw [hr, hact, hx]

/-- Fixed-path arbitrary-final-workspace linear bound for C^{n-1} X (n >= 3):
    4419 * (n - 2) < 2000 * paid path, i.e., paid path > 2.2095 * (n - 2). -/
theorem toffoli_path_gen {n a : Nat} (hn : 3 ≤ n) {path : List (Step (n + a))}
    (h : ImplementsGen path (applyMCT n (by omega))) :
    4419 * (n - 2) < 2000 * paid path := by
  let j : Fin (n + a) := ⟨n - 1, by omega⟩
  have hx : ∀ χ : StateVec a,
      hadamard j (tensorState (applyMCT n (by omega) (applyLowH n (n - 1) (by omega) (ketZero n))) χ) =
      tensorState (stateJn n) χ := by
    intro χ
    rw [hadamard_tensorState_low ⟨n - 1, by omega⟩, hadamard_mct_init_eq_stateJn]
  obtain ⟨c, hc, hr⟩ := transfer_gen h (n - 1) (by omega) (isClifford_hadamard j) hx
  rw [← hc]
  exact fair_J_gen hn hr

/-- Fixed-path arbitrary-final-workspace linear bound for CMP_k (k >= 2):
    4419 * k < 2000 * paid path, i.e., paid path > 2.2095 * k. -/
theorem comparator_path_gen {k a : Nat} (hk : 2 ≤ k) {path : List (Step (2 * k + 1 + a))}
    (h : ImplementsGen path (applyCMP k)) :
    4419 * k < 2000 * paid path := by
  let j : Fin (2 * k + 1 + a) := ⟨2 * k, by omega⟩
  let p := tensorPauli (yComplementPauli k) (Pauli.zero a)
  have hu := isClifford_comp (isClifford_applyPauli p) (isClifford_hadamard j)
  have hx : ∀ χ : StateVec a,
      applyPauli p (hadamard j (tensorState
        (applyCMP k (applyLowH (2 * k + 1) (2 * k) (by omega) (ketZero (2 * k + 1)))) χ)) =
      tensorState (cmpPhaseState k) χ := by
    intro χ
    rw [hadamard_tensorState_low ⟨2 * k, by omega⟩,
        applyPauli_tensorState_low (yComplementPauli k),
        clifford_cmp_init_eq_cmpPhaseState]
  obtain ⟨c, hc, hr⟩ := transfer_gen h (2 * k) (by omega) hu hx
  rw [← hc]
  exact fair_comparator_phase_gen hk hr

/-! ## 4. Exact Both-Parities Schedule Counting & 64-Qubit Fair-Path Floor (s_b >= 139) -/

/-- Exact count of length-s schedules with at least r anticommuting choices (both parities):
    schedCount s r = sum_{j = r}^{s} C(s, j). -/
def schedCount : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | s + 1, 0 => 2 * schedCount s 0
  | s + 1, r + 1 => schedCount s (r + 1) + schedCount s r

/-- Standard binomial coefficient C(n, k) for cross-checking schedCount. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom, ih (by omega : n < k'), ih (by omega : n < k' + 1)]

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNat_shift (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat, ih, sumNat, Nat.add_assoc]

/-- Exact identification: schedCount s r = sum_{j = r}^{s} C(s, j) (allowing both parities). -/
theorem schedCount_eq_binom_tail (s r : Nat) :
    schedCount s r = sumNat (s + 1) (fun j => if r ≤ j then binom s j else 0) := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r' => simp [schedCount, sumNat]
  | succ s ih =>
    cases r with
    | zero =>
      rw [schedCount, ih 0]
      have h0 : ∀ m, sumNat (m + 1) (fun j => if 0 ≤ j then binom m j else 0) =
          sumNat (m + 1) (fun j => binom m j) :=
        fun m => sumNat_congr (fun j _ => by simp)
      rw [h0 s, h0 (s + 1), sumNat_shift (s + 1) (fun j => binom (s + 1) j)]
      have hbody : sumNat (s + 1) (fun i => binom (s + 1) (i + 1)) =
          sumNat (s + 1) (fun i => binom s i) + sumNat (s + 1) (fun i => binom s (i + 1)) := by
        rw [← sumNat_add]; rfl
      have htail : binom (s + 1) 0 + sumNat (s + 1) (fun i => binom s (i + 1)) =
          sumNat (s + 1) (fun i => binom s i) := by
        rw [sumNat_shift s (fun i => binom s i)]
        have hlast : sumNat (s + 1) (fun i => binom s (i + 1)) =
            sumNat s (fun i => binom s (i + 1)) := by
          rw [sumNat, binom_gt_zero (Nat.lt_succ_self s), Nat.add_zero]
        rw [hlast]
        simp [binom]
      rw [hbody]; omega
    | succ r =>
      rw [schedCount, ih (r + 1), ih r, sumNat_shift (s + 1)]
      simp only [Nat.not_le.mpr (Nat.succ_pos r), ↓reduceIte, Nat.zero_add]
      have hstep : sumNat (s + 1) (fun i => if r + 1 ≤ i + 1 then binom (s + 1) (i + 1) else 0) =
          sumNat (s + 1) (fun i => (if r ≤ i then binom s i else 0) +
                                   (if r ≤ i then binom s (i + 1) else 0)) := by
        apply sumNat_congr
        intro i _
        by_cases hri : r ≤ i
        · have hri1 : r + 1 ≤ i + 1 := by omega
          simp [hri, hri1, binom]
        · have hri1 : ¬ r + 1 ≤ i + 1 := by omega
          simp [hri, hri1]
      rw [hstep, sumNat_add]
      have hshift : sumNat (s + 1) (fun i => if r ≤ i then binom s (i + 1) else 0) =
          sumNat (s + 1) (fun j => if r + 1 ≤ j then binom s j else 0) := by
        rw [sumNat, binom_gt_zero (Nat.lt_succ_self s)]
        have hzero_ite : (if r ≤ s then 0 else 0) = 0 := by split <;> rfl
        rw [hzero_ite, Nat.add_zero, sumNat_shift s]
        simp only [Nat.not_le.mpr (Nat.succ_pos r), ↓reduceIte, Nat.zero_add]
        apply sumNat_congr
        intro i _
        by_cases hri : r ≤ i
        · have hri1 : r + 1 ≤ i + 1 := by omega
          simp [hri, hri1]
        · have hri1 : ¬ r + 1 ≤ i + 1 := by omega
          simp [hri, hri1]
      rw [hshift, Nat.add_comm]

theorem schedCount_succ_ge (s r : Nat) : schedCount s r ≤ schedCount (s + 1) r := by
  cases r with
  | zero => rw [schedCount]; omega
  | succ r => rw [schedCount]; omega

theorem schedCount_mono_s {s₁ s₂ : Nat} (h : s₁ ≤ s₂) (r : Nat) :
    schedCount s₁ r ≤ schedCount s₂ r := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (schedCount_succ_ge _ r)

/-- Direct schedule-counting cover bound for WitnessA d (allowing both parities):
    every path of cost s covers at most 2^q * schedCount s (2*d - a) witnesses. -/
theorem cover_schedCount (c : List (Op q)) {f : Vec q} {a d : Nat}
    (hf : Box f) (hs : HasScale a f) :
    ∃ S : List (Pauli q),
      S.length ≤ 2 ^ q * schedCount (cost c) (2 * d - a) ∧
      ∀ v, DZ8.WitnessA d (run c f v) → v ∈ S := by
  induction c generalizing a f with
  | nil =>
    obtain ⟨u, B, hi, hl, hm⟩ := hf
    by_cases h : a < 2 * d
    · refine ⟨[], by simp, ?_⟩
      intro v hv
      obtain ⟨z, hz⟩ := hs v
      rw [run, hz] at hv
      exact False.elim (hv (DZ8.inAScaled_ofInt_mul_invSqrt2_small h z))
    · have hsub : 2 * d - a = 0 := by omega
      refine ⟨affineSpan u B, ?_, fun v hv => hm v (DZ8.witnessA_ne_zero hv)⟩
      rw [length_affineSpan, cost, hsub, schedCount, Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (isotropic_linIndep_le_q hi hl)
  | cons op r ih =>
    cases op with
    | cliff u hu => exact ih (box_cliff hf hu) (hasScale_clifford hu hs)
    | meas p sg => exact ih (box_meas hf p sg) (meas_scale hs p sg)
    | t j b =>
      have hc : Box (stepC j f) := by
        obtain ⟨u, B, hi, hl, hm⟩ := hf
        refine ⟨u, B, hi, hl, ?_⟩
        intro v hv
        apply hm
        intro h
        simp [stepC, h] at hv
      obtain ⟨C, hC, cC⟩ := ih hc (hasScale_stepC j hs)
      obtain ⟨A, hA, cA⟩ := ih (box_A hf j b) (hasScale_stepA j b hs)
      refine ⟨C ++ A, ?_, ?_⟩
      · rw [List.length_append, cost]
        have hrec : schedCount (cost r) (2 * d - a) + schedCount (cost r) (2 * d - (a + 1)) =
            schedCount (cost r + 1) (2 * d - a) := by
          cases hda : 2 * d - a with
          | zero =>
            have hda1 : 2 * d - (a + 1) = 0 := by omega
            rw [hda1, schedCount]; omega
          | succ m =>
            have hda1 : 2 * d - (a + 1) = m := by omega
            rw [hda1, schedCount]
        rw [← hrec, Nat.mul_add]
        exact Nat.add_le_add hC hA
      · intro v hv
        rw [run, run_add] at hv
        exact List.mem_append.mpr ((DZ8.witnessA_add hv).imp (cC v) (cA v))

theorem witnessA_schedCount_bound {ψ : StateVec q} (hψ : IsStabilizerState ψ)
    (c : List (Op q)) {d : Nat} {W : List (Pauli q)} (hw : W.Nodup)
    (he : ∀ v ∈ W, DZ8.WitnessA d (run c (pauliExp ψ) v)) :
    W.length ≤ 2 ^ q * schedCount (cost c) (2 * d) := by
  obtain ⟨B, _, hi, hl, hm, hz⟩ := stabilizerState_hasPauliSupport hψ
  have hf : Box (pauliExp ψ) := by
    refine ⟨Pauli.zero q, B, hi, hl, ?_⟩
    intro v hv
    rw [mem_affineSpan_iff, Pauli.zero_xor]
    exact hm v hv
  have hs : HasScale 0 (pauliExp ψ) := by
    intro v
    obtain ⟨z, h⟩ := hz v
    exact ⟨z, by rw [h, DZ8.pow_zero, DZ8.mul_one]⟩
  obtain ⟨S, hsz, hcov⟩ := cover_schedCount (d := d) c hf hs
  rw [Nat.sub_zero] at hsz
  exact Nat.le_trans (length_le_of_nodup_subset hw (fun {v} h => hcov v (he v h))) hsz

/-- Fast O(s * m) bottom-up Pascal-tail table computing [schedCount s 0, ..., schedCount s m]. -/
def listGet0 : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, i + 1 => listGet0 t i

def stepRowAux : Nat → List Nat → List Nat
  | _, [] => []
  | prev, cur :: rest => (cur + prev) :: stepRowAux cur rest

def stepRow : List Nat → List Nat
  | [] => []
  | h :: t => (2 * h) :: stepRowAux h t

def schedRow : Nat → Nat → List Nat
  | 0, m => 1 :: List.replicate m 0
  | s + 1, m => stepRow (schedRow s m)

private theorem stepRowAux_length (prev : Nat) (L : List Nat) :
    (stepRowAux prev L).length = L.length := by
  induction L generalizing prev with
  | nil => rfl
  | cons c t ih => simp [stepRowAux, ih]

private theorem stepRow_length (L : List Nat) : (stepRow L).length = L.length := by
  cases L with
  | nil => rfl
  | cons h t => simp [stepRow, stepRowAux_length]

private theorem schedRow_length (s m : Nat) : (schedRow s m).length = m + 1 := by
  induction s with
  | zero => simp [schedRow]
  | succ s ih => rw [schedRow, stepRow_length, ih]

private theorem listGet0_replicate_zero (m r : Nat) :
    listGet0 (List.replicate m 0) r = 0 := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

private theorem stepRowAux_get0 (prev : Nat) (L : List Nat) (i : Nat) (hi : i < L.length) :
    listGet0 (stepRowAux prev L) i =
      listGet0 L i + match i with | 0 => prev | j + 1 => listGet0 L j := by
  induction L generalizing prev i with
  | nil => simp at hi
  | cons cur rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.length_cons] at hi
      dsimp only [stepRowAux, listGet0]
      rw [ih cur i' (by omega)]
      cases i' <;> rfl

theorem schedRow_get0 (s m r : Nat) (hr : r ≤ m) :
    listGet0 (schedRow s m) r = schedCount s r := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r' => exact listGet0_replicate_zero m r'
  | succ s ih =>
    have hlen : (schedRow s m).length = m + 1 := schedRow_length s m
    cases hrow : schedRow s m with
    | nil => rw [hrow] at hlen; simp at hlen
    | cons h t =>
      rw [hrow] at hlen
      simp only [List.length_cons] at hlen
      rw [schedRow, hrow, stepRow]
      cases r with
      | zero =>
        dsimp only [listGet0]
        rw [schedCount]
        have h0 := ih 0 (Nat.zero_le m)
        rw [hrow] at h0
        exact congrArg (2 * ·) h0
      | succ r' =>
        dsimp only [listGet0]
        rw [stepRowAux_get0 h t r' (by omega), schedCount]
        have h1 := ih (r' + 1) hr
        have h2 := ih r' (by omega)
        rw [hrow] at h1 h2
        cases r' with
        | zero => dsimp only [listGet0] at h1 h2 ⊢; rw [h1, h2]
        | succ r'' => dsimp only [listGet0] at h1 h2 ⊢; rw [h1, h2]

/-- Kernel-verified exact count of both-parity schedules at s = 138, d = 62 (r = 124). -/
theorem schedCount_138_124_eq : schedCount 138 124 = 5925821906260232192 := by
  rw [← schedRow_get0 138 124 124 (Nat.le_refl 124)]
  decide +kernel

/-- Exact integer contradiction: 2 * sum_{j=124}^{138} C(138, j) < 2^64 - 1. -/
theorem schedCount_138_124_lt : 2 * schedCount 138 124 < 2 ^ 64 - 1 := by
  rw [schedCount_138_124_eq]
  decide

/-- Fixed-path arbitrary-final-workspace 64-qubit |J_64⟩ floor: cost c >= 139. -/
theorem fair_J_64_gen {a : Nat} {c : List (Op (64 + a))}
    (h : ReachesGen c (stateJn 64)) : 139 ≤ cost c := by
  obtain ⟨ψ, χ, hψ, hχ, hr⟩ := h
  obtain ⟨L, hL, hlen, hwit⟩ :=
    arbitrary_workspace_witness_lift hχ (toffoliWitness 64) (nodup_toffoliWitness 64)
      (fun _ hp => mem_toffoliWitness_odd_div_pow2 (by decide) hp)
  rw [length_toffoliWitness (by decide)] at hlen
  have hbound := witnessA_schedCount_bound (d := 62) hψ c hL (fun v hv => by rw [hr]; exact hwit v hv)
  have hcomb : (2 ^ 64 - 1) * 2 ^ 63 * 2 ^ a ≤ 2 ^ (64 + a) * schedCount (cost c) 124 :=
    Nat.le_trans hlen hbound
  apply Classical.byContradiction
  intro hlt
  have hle138 : cost c ≤ 138 := by omega
  have hmono := Nat.mul_le_mul_left (2 ^ (64 + a)) (schedCount_mono_s hle138 124)
  have htot : (2 ^ 64 - 1) * 2 ^ 63 * 2 ^ a ≤ 2 ^ (64 + a) * schedCount 138 124 :=
    Nat.le_trans hcomb hmono
  have h2pow : 2 ^ (64 + a) = 2 * (2 ^ 63 * 2 ^ a) := by
    rw [Nat.pow_add, show 2 ^ 64 = 2 * 2 ^ 63 by decide, Nat.mul_assoc]
  have hfactor : (2 ^ 64 - 1) * (2 ^ 63 * 2 ^ a) ≤ (2 * schedCount 138 124) * (2 ^ 63 * 2 ^ a) := by
    calc
      (2 ^ 64 - 1) * (2 ^ 63 * 2 ^ a)
          = (2 ^ 64 - 1) * 2 ^ 63 * 2 ^ a := (Nat.mul_assoc _ _ _).symm
      _   ≤ 2 ^ (64 + a) * schedCount 138 124 := htot
      _   = (2 * schedCount 138 124) * (2 ^ 63 * 2 ^ a) := by
            rw [h2pow, Nat.mul_assoc, Nat.mul_comm (2 ^ 63 * 2 ^ a), ← Nat.mul_assoc]
  have hpos : 0 < 2 ^ 63 * 2 ^ a := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hbad : 2 ^ 64 - 1 ≤ 2 * schedCount 138 124 := Nat.le_of_mul_le_mul_right hfactor hpos
  have hstrict := schedCount_138_124_lt
  omega

/-- End-to-end 64-qubit multi-controlled Toffoli C^63 X fixed-path floor with arbitrary
    normalized pure final workspace: paid path >= 139. -/
theorem toffoli_64_path_gen {a : Nat} {path : List (Step (64 + a))}
    (h : ImplementsGen path (applyMCT 64 (by decide))) : 139 ≤ paid path := by
  let j : Fin (64 + a) := ⟨63, by omega⟩
  have hx : ∀ χ : StateVec a,
      hadamard j (tensorState (applyMCT 64 (by decide) (applyLowH 64 63 (by decide) (ketZero 64))) χ) =
      tensorState (stateJn 64) χ := by
    intro χ
    rw [hadamard_tensorState_low ⟨63, by decide⟩, hadamard_mct_init_eq_stateJn]
  obtain ⟨c, hc, hr⟩ := transfer_gen h 63 (by decide) (isClifford_hadamard j) hx
  rw [← hc]
  exact fair_J_64_gen hr

/-! ## 5. Axiom Audit for All New Fixed-Path & 64-Qubit Floor Theorems -/

#print axioms FairBranch.cover_gen
#print axioms FairBranch.witnessA_bound
#print axioms FairBranch.reaches_to_gen
#print axioms FairBranch.implements_to_gen
#print axioms FairBranch.zeroDataSlice_replay_mctGen
#print axioms FairBranch.zeroDataSlice_replay_cmpGen
#print axioms FairBranch.fair_J_gen
#print axioms FairBranch.fair_comparator_phase_gen
#print axioms FairBranch.toffoli_path_gen
#print axioms FairBranch.comparator_path_gen
#print axioms FairBranch.schedCount_eq_binom_tail
#print axioms FairBranch.schedCount_138_124_eq
#print axioms FairBranch.schedCount_138_124_lt
#print axioms FairBranch.fair_J_64_gen
#print axioms FairBranch.toffoli_64_path_gen

end FairBranch
