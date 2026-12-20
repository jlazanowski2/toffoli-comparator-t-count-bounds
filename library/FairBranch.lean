/-
  Independent extension of Paper2Bounds. Work in the Pauli representation
  of one fixed outcome trajectory. The extra operation allows any sign
  function on the commuting slice. The second half derives this operation
  for (I ± P)/sqrt(2) and proves state-vector path bounds for both gates.
  Relating a full adaptive protocol to its fixed paths is a paper argument.
-/
import Paper2Bounds
open Paper2Bounds

namespace FairBranch
variable {q : Nat}
abbrev Vec (q : Nat) := Pauli q → DZ8

inductive Op (q : Nat) where
  | cliff (U : StateVec q → StateVec q) (hU : IsCliffordOp U)
  | t (j : Fin q) (dag : Bool)
  | meas (p : Pauli q) (sg : Pauli q → Bool)

def update (p : Pauli q) (sg : Pauli q → Bool) (f : Vec q) : Vec q :=
  fun v => if Pauli.symp v p = false then
    f v + DZ8.sign (sg v) * f (Pauli.xor v p) else 0

noncomputable def run : List (Op q) → Vec q → Vec q
  | [], f => f
  | .cliff U hu :: r, f => run r (stepPauli (.clifford U hu) f)
  | .t j b :: r, f => run r (fun v => stepC j f v + stepA j b f v)
  | .meas p sg :: r, f => run r (update p sg f)

def cost : List (Op q) → Nat
  | [] => 0
  | .cliff _ _ :: r | .meas _ _ :: r => cost r
  | .t _ _ :: r => cost r + 1

theorem run_add (c : List (Op q)) (f g : Vec q) :
    run c (fun v => f v + g v) = fun v => run c f v + run c g v := by
  induction c generalizing f g with
  | nil => rfl
  | cons op r ih =>
    cases op with
    | cliff u hu => rw [run, stepPauli_add, ih]; rfl
    | t j b =>
      rw [run, show (fun v => stepC j (fun x => f x + g x) v +
                    stepA j b (fun x => f x + g x) v) =
           (fun v => (stepC j f v + stepA j b f v) + (stepC j g v + stepA j b g v)) by
           funext v; rw [stepC_add, stepA_add]; ac_rfl, ih]
      rfl
    | meas p sg =>
      rw [run, show update p sg (fun x => f x + g x) =
           (fun v => update p sg f v + update p sg g v) by
           funext v; unfold update; split
           · dsimp only; rw [DZ8.left_distrib]; ac_rfl
           · rw [DZ8.add_zero], ih]
      rfl

def Box (f : Vec q) : Prop :=
  ∃ (a : Pauli q) (B : List (Pauli q)), IsIsotropic B ∧ LinIndep B ∧
    ∀ v, f v ≠ 0 → v ∈ affineSpan a B

private theorem extend {a v p : Pauli q} {B : List (Pauli q)}
    (h : v ∈ affineSpan a B ∨ Pauli.xor v p ∈ affineSpan a B) :
    v ∈ affineSpan a (p :: B) := by
  rw [mem_affineSpan_iff, mem_span_cons]
  rcases h with h | h
  · exact Or.inl (mem_affineSpan_iff.mp h)
  · right
    have e : Pauli.xor p (Pauli.xor a v) = Pauli.xor a (Pauli.xor v p) := by
      rw [Pauli.xor_comm v p, ← Pauli.xor_assoc, Pauli.xor_comm p a, Pauli.xor_assoc]
    rw [e]; exact mem_affineSpan_iff.mp h

-- Both T's A slice and a fair measurement take a slice and add a direction.
theorem box_slice {f g : Vec q} (hf : Box f) (p : Pauli q) (b : Bool)
    (hg : ∀ v, g v ≠ 0 → Pauli.symp v p = b ∧ (f v ≠ 0 ∨ f (Pauli.xor v p) ≠ 0)) :
    Box g := by
  obtain ⟨a,B,hi,hl,hs⟩ := hf
  by_cases hex : ∃ v ∈ B, Pauli.symp v p = true
  · obtain ⟨aC,aA,D,_,_,_,hi',hl',hc,ha⟩ := symplectic_split a hi hl hex
    refine ⟨if b then aA else aC, p :: D, hi', hl', ?_⟩
    intro v hv
    obtain ⟨he,hne⟩ := hg v hv
    have he' : Pauli.symp (Pauli.xor v p) p = b := by
      rw [Pauli.symp_xor_left, he, Pauli.symp_self]; cases b <;> rfl
    cases b
    · apply extend
      exact hne.imp (fun h => hc v (hs v h) he) (fun h => hc _ (hs _ h) he')
    · rcases hne with h | h
      · exact (ha v (hs v h) he).1
      · have h' := (ha _ (hs _ h) he').2
        rw [Pauli.xor_assoc, Pauli.xor_self, Pauli.xor_zero] at h'
        exact h'
  · by_cases hm : p ∈ span B
    · refine ⟨a,B,hi,hl,?_⟩
      intro v hv
      rcases (hg v hv).2 with h | h
      · exact hs v h
      · have h' := span_xor_closed (mem_affineSpan_iff.mp (hs _ h)) hm
        rw [Pauli.xor_assoc, Pauli.xor_assoc v p p, Pauli.xor_self, Pauli.xor_zero] at h'
        exact mem_affineSpan_iff.mpr h'
    · have hcomm : ∀ v ∈ B, Pauli.symp v p = false := by
        intro v hv
        cases he : Pauli.symp v p
        · rfl
        · exact False.elim (hex ⟨v,hv,he⟩)
      refine ⟨a,p :: B,isIsotropic_cons hi hcomm,linIndep_cons_iff.mpr ⟨hl,hm⟩,?_⟩
      intro v hv
      exact extend ((hg v hv).2.imp (hs v) (hs _))

theorem meas_scale {a : Nat} {f : Vec q} (hs : HasScale a f) (p : Pauli q)
    (sg : Pauli q → Bool) : HasScale a (update p sg f) := by
  intro v
  unfold update
  split
  · obtain ⟨x,hx⟩ := hs v
    obtain ⟨y,hy⟩ := hs (Pauli.xor v p)
    rw [hx,hy]
    cases sg v
    · exact ⟨x+y, by rw [DZ8.sign_false, DZ8.one_mul, DZ8.ofInt_add, DZ8.right_distrib]⟩
    · exact ⟨x + -y, by rw [DZ8.sign_true, DZ8.neg_mul, DZ8.one_mul, DZ8.ofInt_add,
        DZ8.ofInt_neg, DZ8.right_distrib, DZ8.neg_mul]⟩
  · exact ⟨0, by rw [DZ8.ofInt_zero, DZ8.zero_mul]⟩

theorem box_meas {f : Vec q} (hf : Box f) (p : Pauli q) (sg : Pauli q → Bool) :
    Box (update p sg f) := by
  apply box_slice hf p false
  intro v hv
  unfold update at hv
  split at hv
  · rename_i he
    refine ⟨he,?_⟩
    by_cases h : f v = 0
    · exact Or.inr (fun h' => hv (by rw [h,h',DZ8.mul_zero,DZ8.add_zero]))
    · exact Or.inl h
  · exact False.elim (hv rfl)

theorem box_A {f : Vec q} (hf : Box f) (j : Fin q) (b : Bool) :
    Box (stepA j b f) := by
  apply box_slice hf (Pauli.zLabel j) true
  intro v hv
  unfold stepA at hv
  cases he : Pauli.symp v (Pauli.zLabel j)
  · simp [he] at hv
  · refine ⟨rfl,?_⟩
    by_cases h : f v = 0
    · right; intro h'
      simp [he,h,h',DZ8.mul_zero,DZ8.add_zero] at hv
    · exact Or.inl h

theorem box_cliff {f : Vec q} (hf : Box f) {u : StateVec q → StateVec q}
    (hu : IsCliffordOp u) : Box (stepPauli (.clifford u hu) f) := by
  obtain ⟨a,B,hi,hl,hs⟩ := hf
  let φ := cliffordSymp hu
  let τ := φ.symm
  refine ⟨τ.toFun a, B.map τ.toFun, τ.isIsotropic_map hi, τ.linIndep_map hl, ?_⟩
  intro v hv
  have h : f (φ.toFun v) ≠ 0 := by
    intro h0
    apply hv
    dsimp [stepPauli,φ] at *
    rw [h0,DZ8.mul_zero]
  have hm := (τ.mem_affineSpan_map (a := a) (v := φ.toFun v) (B := B)).mpr (hs _ h)
  simpa [τ,SymplecticMap.symm,φ.left_inv] using hm

-- Weight each A choice by ten. Each T thus increases total weight by eleven.
theorem cover (c : List (Op q)) {f : Vec q} {a d : Nat}
    (hf : Box f) (hs : HasScale a f) :
    ∃ S : List (Pauli q),
      S.length * 10^(2*d) ≤ 2^q * 10^a * 11^(cost c) ∧
      ∀ v, DZ8.DenomGePow2 d (run c f v) → v ∈ S := by
  induction c generalizing a f with
  | nil =>
    obtain ⟨u,B,hi,hl,hm⟩ := hf
    by_cases h : a < 2*d
    · refine ⟨[], by simp, ?_⟩
      intro v hv
      obtain ⟨z,hz⟩ := hs v
      rw [run,hz] at hv
      exact False.elim (hv.2 (DZ8.ratDenomDivPow2_ofInt_mul_invSqrt2_small hv.1 h z))
    · refine ⟨affineSpan u B, ?_, fun v hv => hm v (DZ8.denomGe_ne_zero hv)⟩
      rw [length_affineSpan, cost, Nat.pow_zero, Nat.mul_one]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (isotropic_linIndep_le_q hi hl))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))
  | cons op r ih =>
    cases op with
    | cliff u hu => exact ih (box_cliff hf hu) (hasScale_clifford hu hs)
    | meas p sg => exact ih (box_meas hf p sg) (meas_scale hs p sg)
    | t j b =>
      have hc : Box (stepC j f) := by
        obtain ⟨u,B,hi,hl,hm⟩ := hf
        refine ⟨u,B,hi,hl,?_⟩
        intro v hv
        apply hm
        intro h
        simp [stepC,h] at hv
      obtain ⟨C,hC,cC⟩ := ih hc (hasScale_stepC j hs)
      obtain ⟨A,hA,cA⟩ := ih (box_A hf j b) (hasScale_stepA j b hs)
      refine ⟨C ++ A,?_,?_⟩
      · rw [List.length_append, Nat.add_mul, cost, Nat.pow_succ]
        have he : 2^q * 10^(a+1) * 11^(cost r) = 2^q * 10^a * 11^(cost r) * 10 := by
          rw [Nat.pow_succ]; ac_rfl
        rw [he] at hA
        rw [← Nat.mul_assoc]
        omega
      · intro v hv
        rw [run,run_add] at hv
        exact List.mem_append.mpr ((DZ8.denomGe_add hv).imp (cC v) (cA v))

theorem witness_bound {ψ : StateVec q} (hψ : IsStabilizerState ψ)
    (c : List (Op q)) {d : Nat} {W : List (Pauli q)} (hw : W.Nodup)
    (he : ∀ v ∈ W, DZ8.DenomGePow2 d (run c (pauliExp ψ) v)) :
    W.length * 10^(2*d) ≤ 2^q * 11^(cost c) := by
  obtain ⟨B,_,hi,hl,hm,hz⟩ := stabilizerState_hasPauliSupport hψ
  have hf : Box (pauliExp ψ) := by
    refine ⟨Pauli.zero q,B,hi,hl,?_⟩
    intro v hv
    rw [mem_affineSpan_iff,Pauli.zero_xor]
    exact hm v hv
  have hs : HasScale 0 (pauliExp ψ) := by
    intro v
    obtain ⟨z,h⟩ := hz v
    exact ⟨z, by rw [h,DZ8.pow_zero,DZ8.mul_one]⟩
  obtain ⟨S,hsz,hcov⟩ := cover (d := d) c hf hs
  rw [Nat.pow_zero,Nat.mul_one] at hsz
  have hle : W.length ≤ S.length := length_le_of_nodup_subset hw (fun {v} h => hcov v (he v h))
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hsz

set_option exponentiation.threshold 5000 in
theorem linear {d s : Nat} (h : 200^d < 11^s) : 4419*d < 2000*s := by
  have coeff : (11:Nat)^4419 < 200^2000 := by decide
  have he := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt coeff) d)
    (show (200^2000)^d < (11^s)^2000 from by
      rw [← Nat.pow_mul, Nat.mul_comm 2000, Nat.pow_mul]
      exact Nat.pow_lt_pow_left h (by decide))
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s] at he
  apply Nat.lt_of_not_ge
  intro hle
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hle) he

-- State preparation requirement at the Pauli-vector level for a fixed path.
def Reaches {n a : Nat} (c : List (Op (n + a))) (target : StateVec n) : Prop :=
  ∃ (ψ : StateVec (n + a)) (φ : StateVec a),
    IsStabilizerState ψ ∧ IsStabilizerState φ ∧
    run c (pauliExp ψ) = pauliExp (tensorState target φ)

theorem reach_linear {n a d : Nat} {c : List (Op (n + a))} {target : StateVec n}
    (h : Reaches c target) {W : List (Pauli n)} (hw : W.Nodup)
    (he : ∀ v ∈ W, DZ8.DenomGePow2 d (pauliExp target v))
    (hm : 2^n * 2^d < W.length) : 4419*d < 2000*cost c := by
  obtain ⟨ψ,φ,hψ,hφ,hr⟩ := h
  obtain ⟨L,hL,hlen,hden⟩ := clean_ancilla_witness_lift hφ W hw he
  have hbound := witness_bound (d := d) hψ c hL (fun v hv => by rw [hr]; exact hden v hv)
  rw [hlen] at hbound
  apply linear
  have hh : 2^(n+a) * 200^d < 2^(n+a) * 11^(cost c) := by
    apply Nat.lt_of_lt_of_le _ hbound
    have e : 2^(n+a) * 200^d = 2^n * 2^d * 2^a * 10^(2*d) := by
      rw [Nat.pow_add, show 200 = 2*10^2 by decide, Nat.mul_pow, Nat.pow_mul]
      ac_rfl
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hm
      (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left hh

private theorem many {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2^n * 2^d < (2^(d+2)-1) * 2^(n-1) := by
  have h2 : 2^1 ≤ 2^d := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have h1 : 2 * 2^d < 2^(d+2)-1 := by rw [Nat.pow_add]; omega
  have h : 2^n = 2 * 2^(n-1) := by
    conv => lhs; rw [show n = n-1+1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [h,Nat.mul_right_comm 2]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))

theorem fair_J {n a : Nat} (hn : 3 ≤ n) {c : List (Op (n + a))}
    (h : Reaches c (stateJn n)) : 4419*(n-2) < 2000*cost c := by
  apply reach_linear h (nodup_toffoliWitness n) (fun _ hp => mem_toffoliWitness_denom hn hp)
  rw [length_toffoliWitness (by omega)]
  have hm := many (n := n) (d := n-2) (by omega) (by omega)
  rwa [show n-2+2 = n by omega] at hm

theorem fair_comparator_phase {k a : Nat} (hk : 2 ≤ k) {c : List (Op (2*k+1 + a))}
    (h : Reaches c (cmpPhaseState k)) : 4419*k < 2000*cost c := by
  obtain ⟨_, W, hnd, hlen, hw⟩ := carry_and_cmp_witnesses k hk
  apply reach_linear h hnd
  · intro p hp
    obtain ⟨z,hz,he⟩ := hw p hp
    exact denomGe_of_derivSumInt (by omega) (by omega) (cmpPhaseFn k) (cmpPhaseState k)
      (fun x => rfl) p z hz (by simpa [show 2 * k + 1 - k = k + 1 by omega] using he)
  · rw [hlen]
    exact many (n := 2*k+1) (d := k) (by omega) (by omega)

#print axioms FairBranch.witness_bound
#print axioms FairBranch.fair_J
#print axioms FairBranch.fair_comparator_phase

end FairBranch

namespace FairBranch
variable {q : Nat}

-- Projector algebra for an arbitrary unsigned Hermitian Pauli and either sign.
private theorem same_parity {u v : Nat} (h : u % 2 = v % 2) :
    ∃ b, DZ8.iPow u * DZ8.conj (DZ8.iPow v) = DZ8.sign b := by
  by_cases h4 : u % 4 = v % 4
  · have he : DZ8.iPow u = DZ8.iPow v := by unfold DZ8.iPow; rw [h4]
    exact ⟨false, by rw [he,DZ8.mul_comm,DZ8.iPow_mul_conj_iPow,DZ8.sign_false]⟩
  · have he : DZ8.iPow u = DZ8.iPow (v+2) := by
      unfold DZ8.iPow
      rw [show u % 4 = (v+2) % 4 by omega]
    refine ⟨true,?_⟩
    rw [he,DZ8.iPow_add,DZ8.iPow_two,DZ8.mul_neg,DZ8.mul_one,DZ8.neg_mul,
        DZ8.mul_comm,DZ8.iPow_mul_conj_iPow,DZ8.sign_true]

theorem phase_sign (v p : Pauli q) (hc : Pauli.symp v p = false) :
    ∃ b, pauliMulPhase v p = DZ8.sign b := by
  have hp : (parity q (v.x &&& v.z) ^^ parity q (p.x &&& p.z)) =
      parity q ((v.x ^^^ p.x) &&& (v.z ^^^ p.z)) := by
    rw [parity_and_xor_left,parity_and_xor_right,parity_and_xor_right,Nat.and_comm p.x v.z]
    unfold Pauli.symp at hc
    cases h1 : parity q (v.x &&& p.z) <;> cases h2 : parity q (v.z &&& p.x) <;>
      cases parity q (v.x &&& v.z) <;> cases parity q (p.x &&& p.z) <;> simp_all
  simp only [parity_eq_popcount_mod2] at hp
  have hmod : (popcount q (v.x &&& v.z) + popcount q (p.x &&& p.z)) % 2 =
      popcount q ((v.x ^^^ p.x) &&& (v.z ^^^ p.z)) % 2 := by
    generalize popcount q (v.x &&& v.z) = x at *
    generalize popcount q (p.x &&& p.z) = y at *
    generalize popcount q ((v.x ^^^ p.x) &&& (v.z ^^^ p.z)) = z at *
    have bits (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases bits x with hx|hx <;> rcases bits y with hy|hy <;>
      rcases bits z with hz|hz <;> rw [hx,hy,hz] at hp <;> first | omega | contradiction
  obtain ⟨b,hb⟩ := same_parity hmod
  unfold pauliMulPhase
  rw [← DZ8.iPow_add,hb,← DZ8.sign_xor]
  exact ⟨_,rfl⟩

private def plus (u v : StateVec q) : StateVec q := fun i => u i + v i

private theorem inner_plus (u v w : StateVec q) :
    inner w (plus u v) = inner w u + inner w v := by
  unfold inner
  rw [← sumRange_add]
  apply sumRange_congr
  intro x hx
  rw [svAt_lt (plus u v) hx,svAt_lt u hx,svAt_lt v hx]
  exact DZ8.left_distrib _ _ _

private theorem plus_inner (u v w : StateVec q) :
    inner (plus u v) w = inner u w + inner v w := by
  rw [← inner_conj_symm, inner_plus,DZ8.conj_add,inner_conj_symm,inner_conj_symm]

private theorem pauli_plus (p : Pauli q) (u v : StateVec q) :
    applyPauli p (plus u v) = plus (applyPauli p u) (applyPauli p v) := by
  funext i
  exact DZ8.left_distrib _ _ _

private def mix (p : Pauli q) (b : Bool) (ψ : StateVec q) : StateVec q :=
  plus ψ (scaleVec (DZ8.sign b) (applyPauli p ψ))

def project (p : Pauli q) (b : Bool) (ψ : StateVec q) : StateVec q :=
  scaleVec DZ8.invSqrt2 (mix p b ψ)

private theorem eigen (p : Pauli q) (b : Bool) (ψ : StateVec q) :
    applyPauli p (mix p b ψ) = scaleVec (DZ8.sign b) (mix p b ψ) := by
  unfold mix
  rw [pauli_plus,applyPauli_scale,applyPauli_self]
  funext i
  dsimp [plus, scaleVec]
  rw [DZ8.left_distrib,← DZ8.mul_assoc,DZ8.sign_mul_self,DZ8.one_mul,DZ8.add_comm]

private theorem twice (x : DZ8) : DZ8.half * (x+x) = x := by
  have h : DZ8.half + DZ8.half = 1 := by apply DZ8.mk_eq; decide
  rw [DZ8.left_distrib,← DZ8.right_distrib,h,DZ8.one_mul]

private theorem exp_project (p v : Pauli q) (b : Bool) (ψ : StateVec q) :
    pauliExp (project p b ψ) v =
    if Pauli.symp v p = false then
      pauliExp ψ v + DZ8.sign b * (pauliMulPhase v p * pauliExp ψ (Pauli.xor v p)) else 0 := by
  let μ := mix p b ψ
  let x := inner ψ (applyPauli v μ)
  have h1 : inner μ (applyPauli v μ) = x + DZ8.sign (Pauli.symp v p) * x := by
    change inner (plus ψ (scaleVec (DZ8.sign b) (applyPauli p ψ))) (applyPauli v μ) = _
    rw [plus_inner,inner_scale_left,DZ8.conj_sign,← applyPauli_hermitian,
        applyPauli_comm p v,Pauli.symp_comm p v,show applyPauli p μ =
          scaleVec (DZ8.sign b) μ from eigen p b ψ,applyPauli_scale,
        inner_scale_right,inner_scale_right]
    have hs : ∀ t : DZ8, DZ8.sign b * (t * (DZ8.sign b * x)) = t * x := by
      intro t
      calc
        _ = DZ8.sign b * DZ8.sign b * (t*x) := by ac_rfl
        _ = _ := by rw [DZ8.sign_mul_self,DZ8.one_mul]
    exact congrArg (fun z => x+z) (hs _)
  change inner (scaleVec DZ8.invSqrt2 μ) (applyPauli v (scaleVec DZ8.invSqrt2 μ)) = _
  rw [applyPauli_scale,inner_scale_left,inner_scale_right,DZ8.conj_invSqrt2,
      ← DZ8.mul_assoc,DZ8.invSqrt2_mul_invSqrt2,h1]
  cases Pauli.symp v p
  · simp only [DZ8.sign_false,DZ8.one_mul,twice,↓reduceIte]
    unfold x μ mix
    rw [pauli_plus,applyPauli_scale,applyPauli_mul,inner_plus,inner_scale_right,inner_scale_right]
    rfl
  · simp [DZ8.sign_true,DZ8.neg_mul,DZ8.one_mul,DZ8.add_neg_cancel,DZ8.mul_zero]

-- Conversion to an admissible signed update for all input vectors.
theorem projector_rule (p : Pauli q) (b : Bool) :
    ∃ sg : Pauli q → Bool, ∀ ψ, pauliExp (project p b ψ) = update p sg (pauliExp ψ) := by
  classical
  have hh : ∀ v : Pauli q, ∃ s : Bool, Pauli.symp v p = false → pauliMulPhase v p = DZ8.sign s := by
    intro v
    by_cases h : Pauli.symp v p = false
    · obtain ⟨s,hs⟩ := phase_sign v p h
      exact ⟨s,fun _ => hs⟩
    · exact ⟨false,fun hv => False.elim (h hv)⟩
  refine ⟨fun v => b ^^ Classical.choose (hh v),?_⟩
  intro ψ
  funext v
  rw [exp_project]
  unfold update
  split
  · rename_i hv
    rw [Classical.choose_spec (hh v) hv,DZ8.sign_xor,DZ8.mul_assoc]
  · rfl

-- A path consists of ordinary gates and normalized fair-outcome maps.
-- Deterministic measurements on a reachable state act as the identity.
inductive Step (q : Nat) where
  | gate (g : Gate q)
  | outcome (p : Pauli q) (b : Bool)

def replay : List (Step q) → StateVec q → StateVec q
  | [], ψ => ψ
  | .gate g :: r, ψ => replay r (applyGate g ψ)
  | .outcome p b :: r, ψ => replay r (project p b ψ)

def paid : List (Step q) → Nat
  | [] => 0
  | .gate g :: r => paid r + tCount [g]
  | .outcome _ _ :: r => paid r

theorem interpret (path : List (Step q)) {U : StateVec q → StateVec q}
    (hu : IsCliffordOp U) :
    ∃ c : List (Op q), cost c = paid path ∧
      ∀ ψ, run c (pauliExp ψ) = pauliExp (U (replay path ψ)) := by
  induction path with
  | nil =>
    exact ⟨[.cliff U hu], rfl, fun ψ => stepPauli_pauliExp (.clifford U hu) ψ⟩
  | cons st r ih =>
    obtain ⟨c,hc,hr⟩ := ih
    cases st with
    | outcome p b =>
      obtain ⟨sg,hsg⟩ := projector_rule p b
      refine ⟨.meas p sg :: c, hc, ?_⟩
      intro ψ
      rw [run,← hsg,hr,replay]
    | gate g =>
      suffices ∃ op : Op q, cost (op :: c) = cost c + tCount [g] ∧
          ∀ ψ, run (op :: c) (pauliExp ψ) = run c (stepPauli g (pauliExp ψ)) by
        obtain ⟨op,hop,he⟩ := this
        refine ⟨op :: c, by rw [hop,hc,paid],?_⟩
        intro ψ
        rw [he,stepPauli_pauliExp,hr,replay]
      cases g with
      | clifford V hv => exact ⟨.cliff V hv,rfl,fun _ => rfl⟩
      | tGate j => exact ⟨.t j false,rfl,fun _ => rfl⟩
      | tdgGate j => exact ⟨.t j true,rfl,fun _ => rfl⟩

def Implements {n a : Nat} (path : List (Step (n+a))) (F : StateVec n → StateVec n) : Prop :=
  ∃ (φ χ : StateVec a) (ζ : DZ8), IsStabilizerState φ ∧ IsStabilizerState χ ∧
    DZ8.conj ζ * ζ = 1 ∧
    ∀ α, replay path (tensorState α φ) = scaleVec ζ (tensorState (F α) χ)

-- The reduction below uses only a single test input.
theorem transfer {n a : Nat} {path : List (Step (n+a))} {F : StateVec n → StateVec n}
    (h : Implements path F) (i : Nat) (hi : i ≤ n)
    {U : StateVec (n+a) → StateVec (n+a)} (hu : IsCliffordOp U)
    {target : StateVec n}
    (hx : ∀ ζ φ, U (scaleVec ζ (tensorState (F (applyLowH n i hi (ketZero n))) φ)) =
      scaleVec ζ (tensorState target φ)) :
    ∃ c : List (Op (n+a)), cost c = paid path ∧ Reaches c target := by
  obtain ⟨φ,χ,ζ,hφ,hχ,hζ,hact⟩ := h
  obtain ⟨c,hc,hr⟩ := interpret path hu
  let α := applyLowH n i hi (ketZero n)
  refine ⟨c,hc,tensorState α φ,χ,?_,hχ,?_⟩
  · obtain ⟨C,hC,rfl⟩ := hφ
    have h0 : IsStabilizerState (tensorState (ketZero n) (C (ketZero a))) := by
      rw [← liftRight_tensorState hC,tensorState_ketZero]
      exact isStabilizer_clifford (isClifford_liftRight n hC) (isStabilizer_ketZero (n+a))
    have h1 := isStabilizer_applyLowH (n+a) i (by omega) h0
    rwa [applyLowH_tensorState i hi] at h1
  · unfold α
    rw [hr,hact,hx]
    funext v
    exact pauliExp_scale_unit ζ hζ _ v

private theorem h_scale (j : Fin q) (z : DZ8) (ψ : StateVec q) :
    hadamard j (scaleVec z ψ) = scaleVec z (hadamard j ψ) := by
  funext idx
  dsimp [hadamard,scaleVec]
  rw [DZ8.left_distrib,DZ8.left_distrib,DZ8.left_distrib]
  ac_rfl

theorem toffoli_path {n a : Nat} (hn : 3 ≤ n) {path : List (Step (n+a))}
    (h : Implements path (applyMCT n (by omega))) :
    4419*(n-2) < 2000*paid path := by
  let j : Fin (n+a) := ⟨n-1,by omega⟩
  have hx : ∀ (z : DZ8) (φ : StateVec a),
      hadamard j (scaleVec z (tensorState
        (applyMCT n (by omega) (applyLowH n (n-1) (by omega) (ketZero n))) φ)) =
      scaleVec z (tensorState (stateJn n) φ) := by
    intro z φ
    rw [h_scale,hadamard_tensorState_low ⟨n-1,by omega⟩,hadamard_mct_init_eq_stateJn]
  obtain ⟨c,hc,hr⟩ := transfer h (n-1) (by omega) (isClifford_hadamard j) hx
  rw [← hc]
  exact fair_J hn hr

theorem comparator_path {k a : Nat} (hk : 2 ≤ k) {path : List (Step (2*k+1+a))}
    (h : Implements path (applyCMP k)) : 4419*k < 2000*paid path := by
  let j : Fin (2*k+1+a) := ⟨2*k,by omega⟩
  let p := tensorPauli (yComplementPauli k) (Pauli.zero a)
  have hu := isClifford_comp (isClifford_applyPauli p) (isClifford_hadamard j)
  have hx : ∀ (z : DZ8) (φ : StateVec a),
      applyPauli p (hadamard j (scaleVec z (tensorState
        (applyCMP k (applyLowH (2*k+1) (2*k) (by omega) (ketZero (2*k+1)))) φ))) =
      scaleVec z (tensorState (cmpPhaseState k) φ) := by
    intro z φ
    rw [h_scale,hadamard_tensorState_low ⟨2*k,by omega⟩,applyPauli_scale,
        applyPauli_tensorState_low (yComplementPauli k),clifford_cmp_init_eq_cmpPhaseState]
  obtain ⟨c,hc,hr⟩ := transfer h (2*k) (by omega) hu hx
  rw [← hc]
  exact fair_comparator_phase hk hr

#print axioms FairBranch.projector_rule
#print axioms FairBranch.interpret
#print axioms FairBranch.toffoli_path
#print axioms FairBranch.comparator_path
end FairBranch

