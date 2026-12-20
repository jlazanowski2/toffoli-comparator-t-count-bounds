/- Circuit-to-Tree reduction:
   - Linear Pauli-expectation propagation matching evalCircuit gate by gate;
   - Exact scale invariant HasScale a_so_far and denominator-parity lemma
     (proving 2*d ≤ tCount circ before defining t = s - 2*d);
   - Affine isotropic container induction mapping every circuit step to
     Counting.Tree constructors (leaf, empty, stay, grow, onlyC, split),
     handling empty slices, zero C-budget, forced growth, and the h = 0 boundary;
   - Union-bound coverage under collisions and destructive cancellation
     without any disjointness assumption.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.Counting
import Paper2Bounds.PauliAlgebra

namespace Paper2Bounds

/-! ## 1. Stabilizer Pauli Support Predicate -/

/-- A q-qubit state has stabilizer Pauli support if its Pauli expectations are
    integer-valued (in particular ±1 / 0) and supported inside a q-dimensional
    linearly independent isotropic subspace span B. -/
def HasStabilizerPauliSupport {q : Nat} (ψ : StateVec q) : Prop :=
  ∃ B : List (Pauli q),
    B.length = q ∧
    IsIsotropic B ∧
    LinIndep B ∧
    (∀ p : Pauli q, pauliExp ψ p ≠ 0 → p ∈ span B) ∧
    (∀ p : Pauli q, ∃ z : Int, pauliExp ψ p = DZ8.ofInt z)

/-! ## 2. Exact Linear Propagation on Pauli Expectation Vectors -/

/-- The commuting (C) branch of a T or T^dagger gate on qubit j. -/
def stepC {q : Nat} (j : Fin q) (f : Pauli q → DZ8) (p : Pauli q) : DZ8 :=
  if Pauli.symp p (Pauli.zLabel j) = false then f p else 0

/-- The anticommuting (A) branch of a T (isDagger = false) or T^dagger (isDagger = true)
    gate on qubit j, keeping both p and p ⊕ Z_j inside the same A-branch. -/
def stepA {q : Nat} (j : Fin q) (isDagger : Bool) (f : Pauli q → DZ8) (p : Pauli q) : DZ8 :=
  if Pauli.symp p (Pauli.zLabel j) = false then
    0
  else
    DZ8.invSqrt2 * (f p +
      DZ8.sign (if isDagger then p.z.testBit j.val else !p.z.testBit j.val) *
      f (Pauli.xor p (Pauli.zLabel j)))

/-- Symplectic bijection extracted from an exact Clifford unitary. -/
noncomputable def cliffordSymp {q : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U) :
    SymplecticMap q :=
  Classical.choose (clifford_induces_symplectic hU)

/-- Pauli sign function extracted from an exact Clifford unitary. -/
noncomputable def cliffordSign {q : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U) :
    Pauli q → Bool :=
  Classical.choose (Classical.choose_spec (clifford_induces_symplectic hU))

theorem pauliExp_clifford {q : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U)
    (ψ : StateVec q) (p : Pauli q) :
    pauliExp (U ψ) p = DZ8.sign (cliffordSign hU p) * pauliExp ψ ((cliffordSymp hU).toFun p) :=
  Classical.choose_spec (Classical.choose_spec (clifford_induces_symplectic hU)) ψ p

/-- Linear one-gate update on Pauli expectation vectors. -/
noncomputable def stepPauli {q : Nat} : Gate q → (Pauli q → DZ8) → (Pauli q → DZ8)
  | Gate.clifford _ hU, f => fun p => DZ8.sign (cliffordSign hU p) * f ((cliffordSymp hU).toFun p)
  | Gate.tGate j, f => fun p => stepC j f p + stepA j false f p
  | Gate.tdgGate j, f => fun p => stepC j f p + stepA j true f p

/-- Linear multi-gate update on Pauli expectation vectors matching evalCircuit. -/
noncomputable def evalPauli {q : Nat} : Circuit q → (Pauli q → DZ8) → (Pauli q → DZ8)
  | [], f => f
  | g :: rest, f => evalPauli rest (stepPauli g f)

theorem stepPauli_pauliExp {q : Nat} (g : Gate q) (ψ : StateVec q) :
    stepPauli g (pauliExp ψ) = pauliExp (applyGate g ψ) := by
  cases g with
  | clifford U hU =>
    funext p
    exact (pauliExp_clifford hU ψ p).symm
  | tGate j =>
    funext p
    dsimp [stepPauli, applyGate, stepC, stepA]
    rw [pauliExp_applyT]
    cases Pauli.symp p (Pauli.zLabel j)
    · simp [DZ8.add_zero]
    · simp [DZ8.zero_add]
  | tdgGate j =>
    funext p
    dsimp [stepPauli, applyGate, stepC, stepA]
    rw [pauliExp_applyTdg]
    cases Pauli.symp p (Pauli.zLabel j)
    · simp [DZ8.add_zero]
    · simp [DZ8.zero_add]

theorem evalPauli_pauliExp {q : Nat} (circ : Circuit q) (ψ : StateVec q) :
    evalPauli circ (pauliExp ψ) = pauliExp (evalCircuit circ ψ) := by
  induction circ generalizing ψ with
  | nil => rfl
  | cons g rest ih =>
    dsimp [evalPauli, evalCircuit]
    rw [stepPauli_pauliExp, ih]

theorem stepC_add {q : Nat} (j : Fin q) (f₁ f₂ : Pauli q → DZ8) (p : Pauli q) :
    stepC j (fun v => f₁ v + f₂ v) p = stepC j f₁ p + stepC j f₂ p := by
  dsimp [stepC]
  cases Pauli.symp p (Pauli.zLabel j)
  · rfl
  · simp [DZ8.add_zero]

theorem stepA_add {q : Nat} (j : Fin q) (dag : Bool) (f₁ f₂ : Pauli q → DZ8) (p : Pauli q) :
    stepA j dag (fun v => f₁ v + f₂ v) p = stepA j dag f₁ p + stepA j dag f₂ p := by
  dsimp [stepA]
  cases Pauli.symp p (Pauli.zLabel j)
  · simp [DZ8.add_zero]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [DZ8.left_distrib (DZ8.sign _), DZ8.left_distrib DZ8.invSqrt2,
        DZ8.left_distrib DZ8.invSqrt2, DZ8.left_distrib DZ8.invSqrt2,
        DZ8.left_distrib DZ8.invSqrt2, DZ8.left_distrib DZ8.invSqrt2]
    ac_rfl

theorem stepPauli_add {q : Nat} (g : Gate q) (f₁ f₂ : Pauli q → DZ8) :
    stepPauli g (fun v => f₁ v + f₂ v) = fun p => stepPauli g f₁ p + stepPauli g f₂ p := by
  cases g with
  | clifford U hU =>
    funext p; dsimp [stepPauli]; exact DZ8.left_distrib _ _ _
  | tGate j =>
    funext p; dsimp [stepPauli]; rw [stepC_add, stepA_add]; ac_rfl
  | tdgGate j =>
    funext p; dsimp [stepPauli]; rw [stepC_add, stepA_add]; ac_rfl

theorem evalPauli_add {q : Nat} (circ : Circuit q) (f₁ f₂ : Pauli q → DZ8) (p : Pauli q) :
    evalPauli circ (fun v => f₁ v + f₂ v) p = evalPauli circ f₁ p + evalPauli circ f₂ p := by
  induction circ generalizing f₁ f₂ with
  | nil => rfl
  | cons g rest ih =>
    dsimp [evalPauli]
    rw [stepPauli_add, ih]

theorem stepPauli_zero {q : Nat} (g : Gate q) :
    stepPauli g (fun _ => (0 : DZ8)) = fun _ => (0 : DZ8) := by
  cases g with
  | clifford U hU =>
    funext p; dsimp [stepPauli]; exact DZ8.mul_zero _
  | tGate j =>
    funext p; dsimp [stepPauli, stepC, stepA]
    cases Pauli.symp p (Pauli.zLabel j) <;>
      simp [DZ8.add_zero, DZ8.mul_zero]
  | tdgGate j =>
    funext p; dsimp [stepPauli, stepC, stepA]
    cases Pauli.symp p (Pauli.zLabel j) <;>
      simp [DZ8.add_zero, DZ8.mul_zero]

theorem evalPauli_zero {q : Nat} (circ : Circuit q) (p : Pauli q) :
    evalPauli circ (fun _ => (0 : DZ8)) p = 0 := by
  induction circ with
  | nil => rfl
  | cons g rest ih =>
    dsimp [evalPauli]
    rw [stepPauli_zero, ih]

/-! ## 3. Schedule Scaling Invariant and Denominator Parity -/

/-- Every coefficient of f is an integer multiple of (1 / sqrt(2))^a. -/
def HasScale {q : Nat} (a : Nat) (f : Pauli q → DZ8) : Prop :=
  ∀ p : Pauli q, ∃ z : Int, f p = DZ8.ofInt z * DZ8.invSqrt2 ^ a

theorem hasScale_clifford {q a : Nat} {U : StateVec q → StateVec q} (hU : IsCliffordOp U)
    {f : Pauli q → DZ8} (hf : HasScale a f) :
    HasScale a (stepPauli (Gate.clifford U hU) f) := by
  intro p
  obtain ⟨z, hz⟩ := hf ((cliffordSymp hU).toFun p)
  dsimp [stepPauli]
  rw [hz]
  cases cliffordSign hU p
  · refine ⟨z, ?_⟩; rw [DZ8.sign_false, DZ8.one_mul]
  · refine ⟨-z, ?_⟩; rw [DZ8.sign_true, DZ8.ofInt_neg, DZ8.neg_mul, DZ8.neg_mul, DZ8.one_mul]

theorem hasScale_stepC {q a : Nat} (j : Fin q) {f : Pauli q → DZ8} (hf : HasScale a f) :
    HasScale a (stepC j f) := by
  intro p
  dsimp [stepC]
  cases Pauli.symp p (Pauli.zLabel j)
  · exact hf p
  · exact ⟨0, by simp [DZ8.ofInt_zero, DZ8.zero_mul]⟩

theorem hasScale_stepA {q a : Nat} (j : Fin q) (dag : Bool) {f : Pauli q → DZ8}
    (hf : HasScale a f) :
    HasScale (a + 1) (stepA j dag f) := by
  intro p
  dsimp [stepA]
  cases Pauli.symp p (Pauli.zLabel j)
  · exact ⟨0, by simp [DZ8.ofInt_zero, DZ8.zero_mul]⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨z1, hz1⟩ := hf p
    obtain ⟨z2, hz2⟩ := hf (Pauli.xor p (Pauli.zLabel j))
    rw [hz1, hz2]
    cases (if dag then p.z.testBit j.val else !p.z.testBit j.val)
    · refine ⟨z1 + z2, ?_⟩
      rw [DZ8.sign_false, DZ8.one_mul, ← DZ8.right_distrib, ← DZ8.ofInt_add,
          DZ8.pow_succ]; ac_rfl
    · refine ⟨z1 + -z2, ?_⟩
      rw [DZ8.sign_true, DZ8.neg_mul, DZ8.one_mul, ← DZ8.neg_mul, ← DZ8.ofInt_neg,
          ← DZ8.right_distrib, ← DZ8.ofInt_add, DZ8.pow_succ]; ac_rfl

/-- Any branch whose total possible A-steps (a + tCount circ) is strictly less than 2*d
    produces only rational parts with denominator dividing 2^(d-1), so it can never
    contribute to DenomGePow2 d. -/
theorem evalPauli_small_scale_ratDenom {q d : Nat} (hd : 1 ≤ d)
    (circ : Circuit q) {a : Nat} {f : Pauli q → DZ8}
    (hscale : HasScale a f) (hlt : a + tCount circ < 2 * d) (p : Pauli q) :
    DZ8.RatDenomDivPow2 (d - 1) (evalPauli circ f p) := by
  induction circ generalizing a f with
  | nil =>
    obtain ⟨z, hz⟩ := hscale p
    dsimp [evalPauli]
    rw [hz]
    exact DZ8.ratDenomDivPow2_ofInt_mul_invSqrt2_small hd (by simpa [tCount] using hlt) z
  | cons g rest ih =>
    cases g with
    | clifford U hU =>
      exact ih (hasScale_clifford hU hscale) (by simpa [tCount] using hlt)
    | tGate j =>
      dsimp [evalPauli, stepPauli]
      rw [evalPauli_add]
      have hC := ih (hasScale_stepC j hscale) (by simp only [tCount] at hlt; omega)
      have hA := ih (hasScale_stepA j false hscale) (by simp only [tCount] at hlt; omega)
      exact DZ8.ratDenomDivPow2_add hC hA
    | tdgGate j =>
      dsimp [evalPauli, stepPauli]
      rw [evalPauli_add]
      have hC := ih (hasScale_stepC j hscale) (by simp only [tCount] at hlt; omega)
      have hA := ih (hasScale_stepA j true hscale) (by simp only [tCount] at hlt; omega)
      exact DZ8.ratDenomDivPow2_add hC hA

/-! ## 4. Master Affine-Container Induction Mapping Any Circuit to Counting.Tree -/

/-- Helper covering a single T or T^dagger gate step (both signs unified via isDagger). -/
private theorem tStep_cover_list {q : Nat}
    (j : Fin q) (dag : Bool) (rest : Circuit q)
    (f : Pauli q → DZ8) (a : Pauli q) (B : List (Pauli q)) (h a_so_far d t : Nat)
    (hd : 1 ≤ d)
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
              ∀ v, DZ8.DenomGePow2 d (evalPauli rest f' v) → v ∈ S) :
    ∃ S : List (Pauli q),
      Counting.Tree (2 ^ q) (tCount rest + 1) t h S.length ∧
      ∀ v, DZ8.DenomGePow2 d (evalPauli rest (fun p => stepC j f p + stepA j dag f p) v) → v ∈ S := by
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
  · -- CASE 1: Nonconstant commutation test on a + span B -> Split (or Stay when t = 0)
    obtain ⟨aC, aA, Bp, hBplen, hisoC, hindC, hisoA, hindA, hsliceC, hsliceA⟩ :=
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
      -- C-branch is over budget (a_so_far + tCount rest = 2*d - 1 < 2*d), only A-branch survives!
      obtain ⟨SA, hTrA, hCovA⟩ := ih (stepA j dag f) aA (p :: Bp) h (a_so_far + 1) 0
        hisoA hindA (by simp only [List.length_cons]; omega) hsuppA
        (hasScale_stepA j dag hscale) (by omega)
      refine ⟨SA, Counting.Tree.stay hTrA, ?_⟩
      intro v hv
      rw [evalPauli_add] at hv
      rcases DZ8.denomGe_add hv with hC | hA
      · have hno := evalPauli_small_scale_ratDenom hd rest (hasScale_stepC j hscale) (by omega) v
        exact False.elim (hC.2 hno)
      · exact hCovA v hA
    | succ t' =>
      -- Both A-branch and C-branch can contribute: emit Tree.split and concatenate lists!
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
        rcases DZ8.denomGe_add hv with hC | hA
        · exact Or.inr (hCovC v hC)
        · exact Or.inl (hCovA v hA)
  · -- CASE 2: Every b ∈ B commutes with p, so [v, p] = [a, p] is constant on a + span B
    have hall_comm : ∀ b ∈ B, Pauli.symp b p = false := by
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
    · -- Subcase 2a: Constantly false -> forced C (stepA = 0 identically)
      have hA_zero : stepA j dag f = fun _ => (0 : DZ8) := by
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
        -- Over C-budget -> empty tree!
        refine ⟨[], Counting.Tree.empty, ?_⟩
        intro v hv
        rw [heval_eq] at hv
        have hno := evalPauli_small_scale_ratDenom hd rest (hasScale_stepC j hscale) (by omega) v
        exact False.elim (hv.2 hno)
      | succ t' =>
        have hsuppC : ∀ v, stepC j f v ≠ 0 → v ∈ affineSpan a B :=
          fun v hv => hsupp v (hC_nonzero v hv).2
        obtain ⟨SC, hTrC, hCovC⟩ := ih (stepC j f) a B h a_so_far t'
          hiso hind hlen hsuppC (hasScale_stepC j hscale) (by omega)
        refine ⟨SC, Counting.Tree.onlyC hTrC, ?_⟩
        intro v hv
        rw [heval_eq] at hv
        exact hCovC v hv
    · -- Subcase 2b: Constantly true -> forced A (stepC = 0 identically)
      have hC_zero : stepC j f = fun _ => (0 : DZ8) := by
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
      · -- p already lies in span B -> container a + span B is unchanged (Tree.stay)
        have hsuppA : ∀ v, stepA j dag f v ≠ 0 → v ∈ affineSpan a B := by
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
      · -- p ∉ span B -> p :: B is isotropic & linearly independent, so B.length + 1 ≤ q,
        -- forcing h ≥ 1 (cannot grow at the h = 0 boundary!) and emitting Tree.grow!
        have hiso' : IsIsotropic (p :: B) := isIsotropic_cons hiso hall_comm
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

/-- Master Circuit-to-Tree induction: every exact Clifford+T circuit acting on an
    affine isotropic container a + span B yields a list S covering all final labels
    of reduced denominator ≥ 2^d, whose length witnesses Counting.Tree. -/
theorem circuit_cover_list {q : Nat}
    (circ : Circuit q) (f : Pauli q → DZ8)
    (a : Pauli q) (B : List (Pauli q)) (h a_so_far d t : Nat)
    (hd : 1 ≤ d)
    (hiso : IsIsotropic B) (hind : LinIndep B) (hlen : B.length + h = q)
    (hsupp : ∀ v, f v ≠ 0 → v ∈ affineSpan a B)
    (hscale : HasScale a_so_far f)
    (hbal : a_so_far + tCount circ = 2 * d + t) :
    ∃ S : List (Pauli q),
      Counting.Tree (2 ^ q) (tCount circ) t h S.length ∧
      ∀ v, DZ8.DenomGePow2 d (evalPauli circ f v) → v ∈ S := by
  induction circ generalizing f a B h a_so_far t with
  | nil =>
    dsimp [tCount, evalPauli] at hbal ⊢
    by_cases hpar : t % 2 = 1
    · -- Odd remaining budget -> odd a_so_far -> rational part is 0 everywhere!
      refine ⟨[], Counting.Tree.empty, ?_⟩
      intro v hv
      obtain ⟨z, hz⟩ := hscale v
      have ha_odd : a_so_far = 2 * (a_so_far / 2) + 1 := by omega
      rw [hz, ha_odd] at hv
      exact False.elim (hv.2 (DZ8.ratDenomDivPow2_ofInt_mul_invSqrt2_odd (d - 1) z (a_so_far / 2)))
    · -- Eligible leaf: cover with affineSpan a B of size 2^(B.length) = 2^(q - h)
      refine ⟨affineSpan a B, ?_, ?_⟩
      · apply Counting.Tree.leaf
        rw [length_affineSpan, ← Nat.pow_add, hlen]
        exact Nat.le_refl _
      · intro v hv
        exact hsupp v (DZ8.denomGe_ne_zero hv)
  | cons g rest ih =>
    cases g with
    | clifford U hU =>
      -- Clifford conjugation applies the inverse symplectic bijection φ⁻¹ to the container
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
      exact tStep_cover_list j false rest f a B h a_so_far d t
        hd hiso hind hlen hsupp hscale hbal
        (fun f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb' =>
          ih f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb')
    | tdgGate j =>
      exact tStep_cover_list j true rest f a B h a_so_far d t
        hd hiso hind hlen hsupp hscale hbal
        (fun f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb' =>
          ih f' a' B' h' a's t' hi' hn' hl' hs' hsc' hb')

/-! ## 5. Root Circuit-to-Tree Theorem (Including Single-Coefficient Proof s ≥ 2d) -/

/-- Any exact unitary Clifford+T circuit preparing a state with a duplicate-free witness
    list W (length > 0) of Pauli labels of reduced denominator ≥ 2^d from a stabilizer state
    satisfies 2*d ≤ tCount circ and produces a Counting.Tree with W.length ≤ L. -/
theorem circuit_tree_of_witness {q d : Nat} (hd : 1 ≤ d)
    (circ : Circuit q) (ψ_in : StateVec q)
    (hstab : HasStabilizerPauliSupport ψ_in)
    (W : List (Pauli q)) (hnd : W.Nodup) (hne : 0 < W.length)
    (hw : ∀ p ∈ W, DZ8.DenomGePow2 d (pauliExp (evalCircuit circ ψ_in) p)) :
    ∃ (t L : Nat),
      tCount circ = 2 * d + t ∧
      Counting.Tree (2 ^ q) (tCount circ) t 0 L ∧
      W.length ≤ L := by
  obtain ⟨B0, hB0len, hB0iso, hB0ind, hB0supp, hB0int⟩ := hstab
  have hscale0 : HasScale 0 (pauliExp ψ_in) := by
    intro p
    obtain ⟨z, hz⟩ := hB0int p
    exact ⟨z, by rw [hz, DZ8.pow_zero, DZ8.mul_one]⟩
  -- Step 1: Prove 2 * d ≤ tCount circ BEFORE defining t = tCount circ - 2 * d!
  have hs_ge : 2 * d ≤ tCount circ := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : 0 + tCount circ < 2 * d := by omega
    cases W with
    | nil => simp at hne
    | cons w0 _ =>
      have hw0 := hw w0 (List.mem_cons_self ..)
      rw [← evalPauli_pauliExp] at hw0
      have hno := evalPauli_small_scale_ratDenom hd circ hscale0 hlt' w0
      exact hw0.2 hno
  -- Step 2: Apply circuit_cover_list at root (a = 0, h = 0, a_so_far = 0, t = s - 2*d)
  let t := tCount circ - 2 * d
  have hsupp0 : ∀ v, pauliExp ψ_in v ≠ 0 → v ∈ affineSpan (Pauli.zero q) B0 := by
    intro v hv
    rw [mem_affineSpan_iff, Pauli.zero_xor]
    exact hB0supp v hv
  obtain ⟨S, hTree, hCov⟩ := circuit_cover_list circ (pauliExp ψ_in) (Pauli.zero q) B0 0 0 d t
    hd hB0iso hB0ind (by omega) hsupp0 hscale0 (by omega)
  refine ⟨t, S.length, by omega, hTree, ?_⟩
  apply length_le_of_nodup_subset hnd
  intro p hp
  have hp' := hw p hp
  rw [← evalPauli_pauliExp] at hp'
  exact hCov p hp'

end Paper2Bounds
