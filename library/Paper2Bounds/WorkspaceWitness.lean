/- Generalized witness predicate for arbitrary normalized pure final workspace:
   1. Additive subgroup A = 2*Z + sqrt(2)*Z inside DZ8 = Z[zeta_8, 1/2],
      exact dyadic power-basis coordinate characterization, additivity,
      and exclusion of ALL schedules (both even and odd) with < 2*d
      anticommuting choices.
   2. Constant-coordinate preorder c0Le on DZ8 (no ordered field required):
      c0(conj(x) * x) = sum_i x_i^2 >= 0, unit-vector squared-norm identity
      ||(P - z*I) psi||^2 = 1 - z^2 implying c0Le (z * z) 1, and exact
      dyadic divisibility proof that m * z ∉ A for every odd m and every
      nonzero Pauli expectation z of a normalized pure state.
   3. Exact Pauli purity identity sum_{P in P_w} <chi|P|chi>^2 = 2^w (for all
      w : Nat, including w = 0), deducing >= 2^w nonzero Pauli labels.
   4. Tensor-product witness lifting for arbitrary normalized pure workspace,
      plus stabilizer norm and zero-data-slice extraction lemmas explaining
      DZ8 representability of the phase-absorbed workspace vector.
   Zero imports outside the Lean 4.36.0 prelude and local modules. -/

import Paper2Bounds.ComparatorBounds

namespace Paper2Bounds

/-! ## 1. Additive Subgroup A = 2*Z + sqrt(2)*Z and Witness Predicate WitnessA -/

namespace DZ8

/-- Exact sqrt(2) = zeta_8 - zeta_8^3 inside DZ8. -/
def sqrt2 : DZ8 := ofZ8 Z8.sqrt2

theorem sqrt2_mul_sqrt2 : sqrt2 * sqrt2 = ofInt 2 := by
  apply mk_eq; decide

theorem conj_sqrt2 : conj sqrt2 = sqrt2 := by
  apply mk_eq; exact Z8.conj_sqrt2

theorem ofInt_pow2_mul_mk (d : Nat) (x : Z8) (e : Nat) :
    ofInt ((2 : Int) ^ d) * mk x e = mk (Z8.scalePow2 d x) e := by
  rw [ofInt, ofZ8, mk_mul_mk, Nat.zero_add, Z8.scalePow2, Z8.scaleInt_eq_mul]

theorem ofInt_pow2_mul_mk_same (d : Nat) (x : Z8) :
    ofInt ((2 : Int) ^ d) * mk x d = ofZ8 x := by
  rw [ofInt_pow2_mul_mk]
  apply mk_eq
  rw [Z8.scalePow2_zero]

/-- Additive subgroup A = 2*Z + sqrt(2)*Z inside DZ8. -/
def InA (z : DZ8) : Prop :=
  ∃ m u : Int, z = ofInt (2 * m) + ofInt u * sqrt2

/-- True iff 2^d * z ∈ A = 2*Z + sqrt(2)*Z. -/
def InAScaled (d : Nat) (z : DZ8) : Prop :=
  InA (ofInt ((2 : Int) ^ d) * z)

/-- Generalized witness predicate: 2^d * z ∉ A = 2*Z + sqrt(2)*Z. -/
def WitnessA (d : Nat) (z : DZ8) : Prop :=
  ¬ InAScaled d z

/-- Exact dyadic power-basis coordinate characterization of membership in A = 2*Z + sqrt(2)*Z. -/
theorem inA_mk_iff (x : Z8) (e : Nat) :
    InA (mk x e) ↔
      (∃ m : Int, x.c0 = m * (2 : Int) ^ (e + 1)) ∧
      (∃ u : Int, x.c1 = u * (2 : Int) ^ e) ∧
      x.c2 = 0 ∧
      x.c3 = -x.c1 := by
  have hform : ∀ m u : Int,
      ofInt (2 * m) + ofInt u * sqrt2 = mk ⟨2 * m, u, 0, -u⟩ 0 := by
    intro m u
    apply mk_eq
    change Z8.scalePow2 0
      (Z8.scalePow2 (0 + 0) (Z8.ofInt (2 * m)) +
       Z8.scalePow2 0 (Z8.ofInt u * Z8.sqrt2)) =
      Z8.scalePow2 (0 + (0 + 0)) ⟨2 * m, u, 0, -u⟩
    simp only [Nat.add_zero, Z8.scalePow2_zero]
    apply Z8.ext <;> simp only [Z8.add_def, Z8.add, Z8.mul_def, Z8.mul, Z8.ofInt, Z8.sqrt2] <;> omega
  constructor
  · rintro ⟨m, u, hmu⟩
    rw [hform m u] at hmu
    have he := eq_of_mk_eq hmu
    have h0 := congrArg Z8.c0 he
    have h1 := congrArg Z8.c1 he
    have h2 := congrArg Z8.c2 he
    have h3 := congrArg Z8.c3 he
    simp only [Z8.scalePow2, Z8.scaleInt, Int.pow_zero, Int.one_mul] at h0 h1 h2 h3
    refine ⟨⟨m, ?_⟩, ⟨u, ?_⟩, ?_, ?_⟩
    · rw [h0, Int.pow_succ]; grind
    · rw [h1, Int.mul_comm]
    · exact h2
    · rw [h3, h1]; grind
  · rintro ⟨⟨m, hm⟩, ⟨u, hu⟩, hc2, hc3⟩
    refine ⟨m, u, ?_⟩
    rw [hform m u]
    apply mk_eq
    apply Z8.ext <;> simp only [Z8.scalePow2, Z8.scaleInt, Int.pow_zero, Int.one_mul]
    · rw [hm, Int.pow_succ]; grind
    · rw [hu, Int.mul_comm]
    · rw [hc2, Int.mul_zero]
    · rw [hc3, hu]; grind

/-- Exact dyadic power-basis coordinate characterization of 2^d * z ∈ A. -/
theorem inAScaled_mk_iff (d : Nat) (x : Z8) (e : Nat) :
    InAScaled d (mk x e) ↔
      (∃ m : Int, x.c0 * (2 : Int) ^ d = m * (2 : Int) ^ (e + 1)) ∧
      (∃ u : Int, x.c1 * (2 : Int) ^ d = u * (2 : Int) ^ e) ∧
      x.c2 = 0 ∧
      x.c3 = -x.c1 := by
  unfold InAScaled
  rw [ofInt_pow2_mul_mk, inA_mk_iff]
  have hd_ne : (2 : Int) ^ d ≠ 0 := Z8.int_pow2_ne_zero d
  have hsc : ∀ (c : Int), (Z8.scalePow2 d x).c0 = (2 : Int) ^ d * x.c0 ∧
      (Z8.scalePow2 d x).c1 = (2 : Int) ^ d * x.c1 ∧
      (Z8.scalePow2 d x).c2 = (2 : Int) ^ d * x.c2 ∧
      (Z8.scalePow2 d x).c3 = (2 : Int) ^ d * x.c3 := by
    intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Z8.scalePow2, Z8.scaleInt]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨u, hu⟩, hc2, hc3⟩
    refine ⟨⟨m, by rw [Int.mul_comm]; exact hm⟩,
            ⟨u, by rw [Int.mul_comm]; exact hu⟩, ?_, ?_⟩
    · have : (2 : Int) ^ d * x.c2 = (2 : Int) ^ d * 0 := by rw [Int.mul_zero]; exact hc2
      exact Int.eq_of_mul_eq_mul_left hd_ne this
    · have : (2 : Int) ^ d * x.c3 = (2 : Int) ^ d * (-x.c1) := by rw [Int.mul_neg]; exact hc3
      exact Int.eq_of_mul_eq_mul_left hd_ne this
  · rintro ⟨⟨m, hm⟩, ⟨u, hu⟩, hc2, hc3⟩
    refine ⟨⟨m, by rw [Int.mul_comm]; exact hm⟩,
            ⟨u, by rw [Int.mul_comm]; exact hu⟩,
            by rw [hc2, Int.mul_zero],
            by rw [hc3, Int.mul_neg]⟩

theorem inA_zero : InA 0 :=
  ⟨0, 0, by simp [ofInt_zero, zero_mul, add_zero]⟩

theorem inA_add {x y : DZ8} (hx : InA x) (hy : InA y) : InA (x + y) := by
  obtain ⟨mx, ux, rfl⟩ := hx
  obtain ⟨my, uy, rfl⟩ := hy
  refine ⟨mx + my, ux + uy, ?_⟩
  rw [Int.mul_add, ofInt_add, ofInt_add, right_distrib]
  ac_rfl

theorem inA_neg {x : DZ8} (hx : InA x) : InA (-x) := by
  obtain ⟨m, u, rfl⟩ := hx
  refine ⟨-m, -u, ?_⟩
  rw [Int.mul_neg, ofInt_neg, ofInt_neg, neg_mul, neg_add]

theorem inAScaled_zero (d : Nat) : InAScaled d 0 := by
  unfold InAScaled
  rw [mul_zero]
  exact inA_zero

theorem inAScaled_add {d : Nat} {x y : DZ8}
    (hx : InAScaled d x) (hy : InAScaled d y) : InAScaled d (x + y) := by
  unfold InAScaled at hx hy ⊢
  rw [left_distrib]
  exact inA_add hx hy

theorem inAScaled_neg {d : Nat} {x : DZ8} (hx : InAScaled d x) : InAScaled d (-x) := by
  unfold InAScaled at hx ⊢
  rw [mul_neg]
  exact inA_neg hx

theorem inAScaled_sign_iff (d : Nat) (b : Bool) (x : DZ8) :
    InAScaled d (sign b * x) ↔ InAScaled d x := by
  cases b
  · rw [sign_false, one_mul]
  · rw [sign_true, neg_mul, one_mul]
    constructor
    · intro h; simpa [neg_neg] using inAScaled_neg h
    · exact inAScaled_neg

theorem not_witnessA_zero (d : Nat) : ¬ WitnessA d 0 :=
  fun h => h (inAScaled_zero d)

theorem witnessA_ne_zero {d : Nat} {x : DZ8} (h : WitnessA d x) : x ≠ 0 := by
  intro hx; rw [hx] at h; exact not_witnessA_zero d h

theorem witnessA_add {d : Nat} {x y : DZ8} (h : WitnessA d (x + y)) :
    WitnessA d x ∨ WitnessA d y := by
  by_cases hx : InAScaled d x
  · by_cases hy : InAScaled d y
    · exact False.elim (h (inAScaled_add hx hy))
    · exact Or.inr hy
  · exact Or.inl hx

theorem witnessA_sign_iff (d : Nat) (b : Bool) (x : DZ8) :
    WitnessA d (sign b * x) ↔ WitnessA d x := by
  simp only [WitnessA, inAScaled_sign_iff]

/-- Every schedule contribution z * (1/sqrt(2))^a with a < 2*d (both even AND odd a!)
    lies in 2^(-d) * A, i.e., satisfies InAScaled d. -/
theorem inAScaled_ofInt_mul_invSqrt2_small {d a : Nat} (hlt : a < 2 * d) (z : Int) :
    InAScaled d (ofInt z * invSqrt2 ^ a) := by
  by_cases hpar : a % 2 = 0
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha, invSqrt2_pow_even, ofInt, ofZ8, mk_mul_mk, Nat.zero_add]
    have h1 : Z8.ofInt z * Z8.one = Z8.ofInt z := Z8.mul_one _
    rw [h1, inAScaled_mk_iff]
    have hle : a / 2 + 1 ≤ d := by omega
    refine ⟨⟨z * (2 : Int) ^ (d - (a / 2 + 1)), ?_⟩, ⟨0, ?_⟩, rfl, rfl⟩
    · change z * (2 : Int) ^ d = z * (2 : Int) ^ (d - (a / 2 + 1)) * (2 : Int) ^ (a / 2 + 1)
      rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel hle]
    · simp [Z8.ofInt]
  · have ha : a = 2 * (a / 2) + 1 := by omega
    rw [ha, invSqrt2_pow_odd, ofInt, ofZ8, mk_mul_mk, Nat.zero_add, inAScaled_mk_iff]
    have hle : a / 2 + 1 ≤ d := by omega
    have hmul : Z8.ofInt z * Z8.sqrt2 = ⟨0, z, 0, -z⟩ := by
      apply Z8.ext <;> simp only [Z8.mul_def, Z8.mul, Z8.ofInt, Z8.sqrt2] <;> omega
    rw [hmul]
    refine ⟨⟨0, by simp⟩, ⟨z * (2 : Int) ^ (d - (a / 2 + 1)), ?_⟩, rfl, rfl⟩
    change z * (2 : Int) ^ d = z * (2 : Int) ^ (d - (a / 2 + 1)) * (2 : Int) ^ (a / 2 + 1)
    rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel hle]

end DZ8

/-! ## 2. Constant-Coordinate Preorder c0Le on DZ8 (No Ordered Field Needed) -/

private theorem int_le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : c * b < c * a := Int.mul_lt_mul_of_pos_left hlt hc
    omega

theorem z8_conj_mul_self_c0 (x : Z8) :
    (Z8.conj x * x).c0 = x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3 := by
  cases x
  simp only [Z8.conj, Z8.mul_def, Z8.mul]
  grind

theorem z8_conj_mul_self_c0_nonneg (x : Z8) : 0 ≤ (Z8.conj x * x).c0 := by
  rw [z8_conj_mul_self_c0]
  have h0 := int_mul_self_nonneg x.c0
  have h1 := int_mul_self_nonneg x.c1
  have h2 := int_mul_self_nonneg x.c2
  have h3 := int_mul_self_nonneg x.c3
  omega

/-- Well-defined preorder comparing the constant power-basis coordinate c0 / 2^e of DZ8 elements. -/
def c0Le : DZ8 → DZ8 → Prop :=
  Quotient.lift₂
    (fun a b => (2 : Int) ^ b.2 * a.1.c0 ≤ (2 : Int) ^ a.2 * b.1.c0)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      have ha' : (2 : Int) ^ a₂.2 * a₁.1.c0 = (2 : Int) ^ a₁.2 * a₂.1.c0 := by
        simpa [Z8.scalePow2, Z8.scaleInt] using congrArg Z8.c0 ha
      have hb' : (2 : Int) ^ b₂.2 * b₁.1.c0 = (2 : Int) ^ b₁.2 * b₂.1.c0 := by
        simpa [Z8.scalePow2, Z8.scaleInt] using congrArg Z8.c0 hb
      have hp1 : (0 : Int) < (2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2 :=
        Int.mul_pos (Z8.int_pow2_pos a₁.2) (Z8.int_pow2_pos b₁.2)
      have hp2 : (0 : Int) < (2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2 :=
        Int.mul_pos (Z8.int_pow2_pos a₂.2) (Z8.int_pow2_pos b₂.2)
      have heqL : ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ b₁.2 * a₁.1.c0) =
                  ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ b₂.2 * a₂.1.c0) := by
        calc
          ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ b₁.2 * a₁.1.c0)
              = ((2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₂.2 * a₁.1.c0) := by grind
          _   = ((2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₁.2 * a₂.1.c0) := by rw [ha']
          _   = ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ b₂.2 * a₂.1.c0) := by grind
      have heqR : ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₁.2 * b₁.1.c0) =
                  ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ a₂.2 * b₂.1.c0) := by
        calc
          ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₁.2 * b₁.1.c0)
              = ((2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2) * ((2 : Int) ^ b₂.2 * b₁.1.c0) := by grind
          _   = ((2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2) * ((2 : Int) ^ b₁.2 * b₂.1.c0) := by rw [hb']
          _   = ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ a₂.2 * b₂.1.c0) := by grind
      apply propext
      constructor
      · intro h
        have hmul := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ (2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2)
        rw [heqL, heqR] at hmul
        exact int_le_of_mul_le_mul_left_pos hp1 hmul
      · intro h
        have hmul := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ (2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2)
        rw [← heqL, ← heqR] at hmul
        exact int_le_of_mul_le_mul_left_pos hp2 hmul)

theorem c0Le_mk (x y : Z8) (j k : Nat) :
    c0Le (DZ8.mk x j) (DZ8.mk y k) ↔ (2 : Int) ^ k * x.c0 ≤ (2 : Int) ^ j * y.c0 :=
  Iff.rfl

theorem c0Le_refl (x : DZ8) : c0Le x x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem c0Le_trans {x y z : DZ8} (hxy : c0Le x y) (hyz : c0Le y z) : c0Le x z := by
  refine Quotient.inductionOn₃ x y z (fun a b c hxy hyz => ?_) hxy hyz
  change (2 : Int) ^ b.2 * a.1.c0 ≤ (2 : Int) ^ a.2 * b.1.c0 at hxy
  change (2 : Int) ^ c.2 * b.1.c0 ≤ (2 : Int) ^ b.2 * c.1.c0 at hyz
  change (2 : Int) ^ c.2 * a.1.c0 ≤ (2 : Int) ^ a.2 * c.1.c0
  have hb : (0 : Int) < (2 : Int) ^ b.2 := Z8.int_pow2_pos b.2
  have ha : (0 : Int) ≤ (2 : Int) ^ a.2 := by have := Z8.int_pow2_pos a.2; omega
  have hc : (0 : Int) ≤ (2 : Int) ^ c.2 := by have := Z8.int_pow2_pos c.2; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hxy hc
  have h2 := Int.mul_le_mul_of_nonneg_left hyz ha
  apply int_le_of_mul_le_mul_left_pos hb
  have hL : (2 : Int) ^ b.2 * ((2 : Int) ^ c.2 * a.1.c0) = (2 : Int) ^ c.2 * ((2 : Int) ^ b.2 * a.1.c0) := by grind
  have hM : (2 : Int) ^ c.2 * ((2 : Int) ^ a.2 * b.1.c0) = (2 : Int) ^ a.2 * ((2 : Int) ^ c.2 * b.1.c0) := by grind
  have hR : (2 : Int) ^ a.2 * ((2 : Int) ^ b.2 * c.1.c0) = (2 : Int) ^ b.2 * ((2 : Int) ^ a.2 * c.1.c0) := by grind
  rw [hL]; rw [hM] at h1; rw [hR] at h2
  exact Int.le_trans h1 h2

theorem c0Le_add {x₁ y₁ x₂ y₂ : DZ8} (h1 : c0Le x₁ y₁) (h2 : c0Le x₂ y₂) :
    c0Le (x₁ + x₂) (y₁ + y₂) := by
  refine Quotient.inductionOn₂ x₁ y₁ (fun a₁ b₁ h1 =>
    Quotient.inductionOn₂ x₂ y₂ (fun a₂ b₂ h2 => ?_) h2) h1
  change (2 : Int) ^ b₁.2 * a₁.1.c0 ≤ (2 : Int) ^ a₁.2 * b₁.1.c0 at h1
  change (2 : Int) ^ b₂.2 * a₂.1.c0 ≤ (2 : Int) ^ a₂.2 * b₂.1.c0 at h2
  change (2 : Int) ^ (b₁.2 + b₂.2) * ((2 : Int) ^ a₂.2 * a₁.1.c0 + (2 : Int) ^ a₁.2 * a₂.1.c0) ≤
         (2 : Int) ^ (a₁.2 + a₂.2) * ((2 : Int) ^ b₂.2 * b₁.1.c0 + (2 : Int) ^ b₁.2 * b₂.1.c0)
  have hp1 : (0 : Int) ≤ (2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2 := by
    have := Int.mul_pos (Z8.int_pow2_pos a₂.2) (Z8.int_pow2_pos b₂.2); omega
  have hp2 : (0 : Int) ≤ (2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2 := by
    have := Int.mul_pos (Z8.int_pow2_pos a₁.2) (Z8.int_pow2_pos b₁.2); omega
  have hm1 := Int.mul_le_mul_of_nonneg_left h1 hp1
  have hm2 := Int.mul_le_mul_of_nonneg_left h2 hp2
  rw [Int.pow_add, Int.pow_add, Int.mul_add, Int.mul_add]
  have e1L : (2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2 * ((2 : Int) ^ a₂.2 * a₁.1.c0) =
             ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ b₁.2 * a₁.1.c0) := by grind
  have e1R : (2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2 * ((2 : Int) ^ b₂.2 * b₁.1.c0) =
             ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₁.2 * b₁.1.c0) := by grind
  have e2L : (2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2 * ((2 : Int) ^ a₁.2 * a₂.1.c0) =
             ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ b₂.2 * a₂.1.c0) := by grind
  have e2R : (2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2 * ((2 : Int) ^ b₁.2 * b₂.1.c0) =
             ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ a₂.2 * b₂.1.c0) := by grind
  rw [e1L, e1R, e2L, e2R]
  exact Int.add_le_add hm1 hm2

theorem c0Le_of_zero_le_sub {x y : DZ8} (h : c0Le 0 (y + -x)) : c0Le x y := by
  have hadd := c0Le_add (c0Le_refl x) h
  rw [DZ8.add_zero] at hadd
  have hy : x + (y + -x) = y := by
    rw [DZ8.add_comm y (-x), ← DZ8.add_assoc, DZ8.add_neg_cancel, DZ8.zero_add]
  rwa [hy] at hadd

theorem c0Le_ofInt_iff (m n : Int) : c0Le (DZ8.ofInt m) (DZ8.ofInt n) ↔ m ≤ n := by
  change (2 : Int) ^ (0 : Nat) * m ≤ (2 : Int) ^ (0 : Nat) * n ↔ m ≤ n
  simp

theorem c0Le_zero_conj_mul (x : DZ8) : c0Le 0 (DZ8.conj x * x) := by
  refine Quotient.inductionOn x fun a => ?_
  change (2 : Int) ^ (a.2 + a.2) * 0 ≤ (2 : Int) ^ (0 : Nat) * (Z8.conj a.1 * a.1).c0
  have hnn := z8_conj_mul_self_c0_nonneg a.1
  simp only [Int.mul_zero, Int.pow_zero, Int.one_mul]
  exact hnn

theorem c0Le_sumRange {n : Nat} {f g : Nat → DZ8}
    (h : ∀ i, i < n → c0Le (f i) (g i)) :
    c0Le (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact c0Le_refl 0
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    exact c0Le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem c0Le_zero_inner_self {q : Nat} (ψ : StateVec q) : c0Le 0 (inner ψ ψ) := by
  unfold inner
  rw [← sumRange_zero_fn (2 ^ q)]
  exact c0Le_sumRange (fun i _ => c0Le_zero_conj_mul (svAt ψ i))

/-! ## 3. Unit-Vector Pauli Bounds & Odd-Multiple Non-Membership in A -/

theorem inner_add_right {q : Nat} (u v w : StateVec q) :
    inner u (fun i => v i + w i) = inner u v + inner u w := by
  unfold inner
  rw [← sumRange_add]
  apply sumRange_congr
  intro x hx
  rw [svAt_lt (fun i => v i + w i) hx, svAt_lt v hx, svAt_lt w hx]
  exact DZ8.left_distrib _ _ _

theorem inner_add_left {q : Nat} (u v w : StateVec q) :
    inner (fun i => u i + v i) w = inner u w + inner v w := by
  rw [← inner_conj_symm, inner_add_right, DZ8.conj_add, inner_conj_symm, inner_conj_symm]

/-- Every Pauli expectation of any statevector is real: conj(<psi|P|psi>) = <psi|P|psi>. -/
theorem pauliExp_conj_self {w : Nat} (χ : StateVec w) (p : Pauli w) :
    DZ8.conj (pauliExp χ p) = pauliExp χ p := by
  unfold pauliExp
  rw [inner_conj_symm, ← applyPauli_hermitian]

/-- Exact variance identity ||(P - z*I) chi||^2 = 1 - z^2 yields c0Le (z * z) 1 for any
    normalized pure state chi (inner chi chi = 1) and any Hermitian Pauli P. -/
theorem c0Le_pauliExp_sq_one {w : Nat} {χ : StateVec w} (hnorm : inner χ χ = 1) (p : Pauli w) :
    c0Le (pauliExp χ p * pauliExp χ p) 1 := by
  let z := pauliExp χ p
  have hreal : DZ8.conj z = z := pauliExp_conj_self χ p
  let φ : StateVec w := fun i => applyPauli p χ i + scaleVec (-z) χ i
  have hinner_eq : inner φ φ = 1 + -(z * z) := by
    have hp1 : inner (applyPauli p χ) (applyPauli p χ) = 1 := by
      rw [← applyPauli_hermitian, applyPauli_self, hnorm]
    have hp2 : inner (applyPauli p χ) (scaleVec (-z) χ) = -(z * z) := by
      rw [inner_scale_right, ← applyPauli_hermitian]
      change (-z) * z = -(z * z)
      exact DZ8.neg_mul z z
    have hp3 : inner (scaleVec (-z) χ) (applyPauli p χ) = -(z * z) := by
      rw [inner_scale_left, DZ8.conj_neg, hreal]
      change (-z) * z = -(z * z)
      exact DZ8.neg_mul z z
    have hp4 : inner (scaleVec (-z) χ) (scaleVec (-z) χ) = z * z := by
      rw [inner_scale_left, inner_scale_right, DZ8.conj_neg, hreal, hnorm, DZ8.mul_one,
          DZ8.neg_mul, DZ8.mul_neg, DZ8.neg_neg]
    dsimp [φ]
    rw [inner_add_left, inner_add_right, inner_add_right, hp1, hp2, hp3, hp4]
    rw [DZ8.neg_add_cancel, DZ8.add_zero]
  have hnn : c0Le 0 (1 + -(z * z)) := by
    rw [← hinner_eq]
    exact c0Le_zero_inner_self φ
  exact c0Le_of_zero_le_sub hnn

/-- Helper: if m is odd and m * a = 2^e * q, then 2^e divides a. -/
private theorem pow2_dvd_of_odd_mul_eq {m : Int} (hodd : m % 2 ≠ 0) :
    ∀ (e : Nat) (a q : Int), m * a = (2 : Int) ^ e * q → ∃ r : Int, a = (2 : Int) ^ e * r := by
  intro e
  induction e with
  | zero =>
    intro a _ _
    exact ⟨a, by simp⟩
  | succ e ih =>
    intro a q hma
    have heven_ma : (m * a) % 2 = 0 := by
      rw [hma, Int.pow_succ]
      have : (2 : Int) ^ e * 2 * q = 2 * ((2 : Int) ^ e * q) := by grind
      rw [this]; omega
    have ha_even : a % 2 = 0 := by
      have hmod := Int.mul_emod m a 2
      have hm1 : m % 2 = 1 := by omega
      have ha01 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases ha01 with ha0 | ha1
      · exact ha0
      · rw [hm1, ha1] at hmod
        omega
    have ha_eq : a = 2 * (a / 2) := by omega
    have hstep : m * (a / 2) = (2 : Int) ^ e * q := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0)
      calc
        2 * (m * (a / 2)) = m * (2 * (a / 2)) := by grind
        _ = m * a := by rw [← ha_eq]
        _ = (2 : Int) ^ (e + 1) * q := hma
        _ = 2 * ((2 : Int) ^ e * q) := by rw [Int.pow_succ]; grind
    obtain ⟨r, hr⟩ := ih (a / 2) q hstep
    refine ⟨r, ?_⟩
    rw [ha_eq, hr, Int.pow_succ]; grind

/-- Core algebraic exclusion lemma: for any real z ∈ DZ8 with c0(z^2) ≤ 1 and z ≠ 0,
    and any odd integer m, m * z ∉ A = 2*Z + sqrt(2)*Z. -/
theorem odd_mul_not_inA {z : DZ8} (hreal : DZ8.conj z = z) (hle : c0Le (z * z) 1)
    (hne : z ≠ 0) {m : Int} (hodd : m % 2 ≠ 0) :
    ¬ DZ8.InA (DZ8.ofInt m * z) := by
  refine Quotient.inductionOn z (fun a hreal hle hne => ?_) hreal hle hne
  intro hin
  cases a with
  | mk x k =>
    -- Step 1: reality gives x.c2 = 0 and x.c3 = -x.c1
    have hconj_eq : Z8.conj x = x := by
      have he := DZ8.eq_of_mk_eq hreal
      exact Z8.scalePow2_inj he
    have hc2 : x.c2 = 0 := by
      have h := congrArg Z8.c2 hconj_eq; simp only [Z8.conj] at h; omega
    have hc3 : x.c3 = -x.c1 := by
      have h := congrArg Z8.c1 hconj_eq; simp only [Z8.conj] at h; omega
    -- Step 2: compute (x * x).c0 = x.c0^2 + 2 * x.c1^2
    have hsq_c0 : (x * x).c0 = x.c0 * x.c0 + 2 * (x.c1 * x.c1) := by
      cases x with
      | mk c0 c1 c2 c3 =>
        simp only at hc2 hc3
        subst hc2; subst hc3
        simp only [Z8.mul_def, Z8.mul]
        grind
    -- Step 3: c0Le (z * z) 1 gives x.c0^2 + 2 * x.c1^2 ≤ (2^k)^2
    have hbound : x.c0 * x.c0 + 2 * (x.c1 * x.c1) ≤ (2 : Int) ^ k * (2 : Int) ^ k := by
      have hle' : (2 : Int) ^ (0 : Nat) * (x * x).c0 ≤ (2 : Int) ^ (k + k) * (1 : Z8).c0 := hle
      rw [hsq_c0, Int.pow_zero, Int.one_mul, Int.pow_add] at hle'
      simpa [Z8.one_def, Z8.one] using hle'
    -- Step 4: InA (ofInt m * mk x k) gives 2^(k+1) | m*x.c0 and 2^k | m*x.c1
    change DZ8.InA (DZ8.ofInt m * DZ8.mk x k) at hin
    rw [DZ8.ofInt, DZ8.ofZ8, DZ8.mk_mul_mk, Nat.zero_add, DZ8.inA_mk_iff] at hin
    obtain ⟨⟨M, hM⟩, ⟨U, hU⟩, _, _⟩ := hin
    have hmc0 : m * x.c0 = (2 : Int) ^ (k + 1) * M := by
      have h0 : (Z8.ofInt m * x).c0 = m * x.c0 := by
        cases x; simp only [Z8.mul_def, Z8.mul, Z8.ofInt]; omega
      rw [h0] at hM; rw [hM, Int.mul_comm]
    have hmc1 : m * x.c1 = (2 : Int) ^ k * U := by
      have h1 : (Z8.ofInt m * x).c1 = m * x.c1 := by
        cases x; simp only [Z8.mul_def, Z8.mul, Z8.ofInt]; omega
      rw [h1] at hU; rw [hU, Int.mul_comm]
    -- Step 5: odd m cancels, forcing 2^(k+1) | x.c0 and 2^k | x.c1
    obtain ⟨A, hA⟩ := pow2_dvd_of_odd_mul_eq hodd (k + 1) x.c0 M hmc0
    obtain ⟨B, hB⟩ := pow2_dvd_of_odd_mul_eq hodd k x.c1 U hmc1
    -- Step 6: substitute into norm bound -> 4*A^2 + 2*B^2 ≤ 1 -> A = B = 0 -> z = 0
    have hpow2_sq_pos : (0 : Int) < (2 : Int) ^ k * (2 : Int) ^ k :=
      Int.mul_pos (Z8.int_pow2_pos k) (Z8.int_pow2_pos k)
    have h42 : ((2 : Int) ^ k * (2 : Int) ^ k) * (4 * (A * A) + 2 * (B * B)) ≤
               ((2 : Int) ^ k * (2 : Int) ^ k) * 1 := by
      have hsub : x.c0 * x.c0 + 2 * (x.c1 * x.c1) =
          ((2 : Int) ^ k * (2 : Int) ^ k) * (4 * (A * A) + 2 * (B * B)) := by
        rw [hA, hB, Int.pow_succ]; grind
      rw [← hsub, Int.mul_one]
      exact hbound
    have hsmall : 4 * (A * A) + 2 * (B * B) ≤ 1 :=
      int_le_of_mul_le_mul_left_pos hpow2_sq_pos h42
    have hA2_nn := int_mul_self_nonneg A
    have hB2_nn := int_mul_self_nonneg B
    have hA2_0 : A * A = 0 := by omega
    have hB2_0 : B * B = 0 := by omega
    have hA0 : A = 0 := by
      by_cases h : A = 0
      · exact h
      · exact False.elim (Int.mul_ne_zero h h hA2_0)
    have hB0 : B = 0 := by
      by_cases h : B = 0
      · exact h
      · exact False.elim (Int.mul_ne_zero h h hB2_0)
    have hx0 : x = 0 := by
      apply Z8.ext
      · rw [hA, hA0, Int.mul_zero]; rfl
      · rw [hB, hB0, Int.mul_zero]; rfl
      · exact hc2
      · rw [hc3, hB, hB0, Int.mul_zero]; rfl
    apply hne
    rw [hx0]
    apply DZ8.mk_eq
    change Z8.scalePow2 0 0 = Z8.scalePow2 k 0
    rw [Z8.scalePow2_zero, Z8.scalePow2, Z8.scaleInt_eq_mul, Z8.mul_zero]

/-- For ANY normalized pure w-qubit state chi (all w >= 0, including w = 0), every nonzero
    Pauli expectation z = <chi|P|chi> satisfies m * z ∉ A = 2*Z + sqrt(2)*Z for every odd m. -/
theorem unitVec_pauliExp_odd_mul_not_inA {w : Nat} {χ : StateVec w} (hnorm : inner χ χ = 1)
    (p : Pauli w) (hne : pauliExp χ p ≠ 0) {m : Int} (hodd : m % 2 ≠ 0) :
    ¬ DZ8.InA (DZ8.ofInt m * pauliExp χ p) :=
  odd_mul_not_inA (pauliExp_conj_self χ p) (c0Le_pauliExp_sq_one hnorm p) hne hodd

/-! ## 4. Finite List Sums in DZ8, Purity Identity (All w >= 0), and Support Count >= 2^w -/

def listSumDZ8 {α : Type} (l : List α) (f : α → DZ8) : DZ8 :=
  match l with
  | [] => 0
  | a :: t => f a + listSumDZ8 t f

theorem listSumDZ8_nil {α : Type} (f : α → DZ8) : listSumDZ8 [] f = 0 := rfl
theorem listSumDZ8_cons {α : Type} (a : α) (t : List α) (f : α → DZ8) :
    listSumDZ8 (a :: t) f = f a + listSumDZ8 t f := rfl

theorem listSumDZ8_append {α : Type} (l₁ l₂ : List α) (f : α → DZ8) :
    listSumDZ8 (l₁ ++ l₂) f = listSumDZ8 l₁ f + listSumDZ8 l₂ f := by
  induction l₁ with
  | nil => simp [listSumDZ8, DZ8.zero_add]
  | cons a t ih => simp only [List.cons_append, listSumDZ8, ih, DZ8.add_assoc]

theorem listSumDZ8_map {α β : Type} (l : List α) (g : α → β) (f : β → DZ8) :
    listSumDZ8 (l.map g) f = listSumDZ8 l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, listSumDZ8, ih]

theorem listSumDZ8_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → DZ8) :
    listSumDZ8 (l.flatMap g) f = listSumDZ8 l (fun x => listSumDZ8 (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, listSumDZ8_append, listSumDZ8_cons, ih]

theorem listSumDZ8_congr {α : Type} {l : List α} {f g : α → DZ8}
    (h : ∀ x ∈ l, f x = g x) : listSumDZ8 l f = listSumDZ8 l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumDZ8]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSumDZ8_const {α : Type} (l : List α) (c : DZ8) :
    listSumDZ8 l (fun _ => c) = DZ8.ofInt (l.length : Int) * c := by
  induction l with
  | nil => simp [listSumDZ8, DZ8.ofInt_zero, DZ8.zero_mul]
  | cons a t ih =>
    simp only [listSumDZ8, List.length_cons, ih]
    rw [show ((t.length + 1 : Nat) : Int) = 1 + (t.length : Int) by omega,
        DZ8.ofInt_add, DZ8.ofInt_one, DZ8.right_distrib, DZ8.one_mul]

theorem listSumDZ8_c0Le {α : Type} (l : List α) {f g : α → DZ8}
    (h : ∀ x ∈ l, c0Le (f x) (g x)) : c0Le (listSumDZ8 l f) (listSumDZ8 l g) := by
  induction l with
  | nil => exact c0Le_refl 0
  | cons a t ih =>
    simp only [listSumDZ8]
    exact c0Le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSumDZ8_filter_of_zero {α : Type} (l : List α) (p : α → Bool) (f : α → DZ8)
    (hz : ∀ x ∈ l, p x = false → f x = 0) :
    listSumDZ8 (l.filter p) f = listSumDZ8 l f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, listSumDZ8]
      rw [hz a (List.mem_cons_self ..) hpa, DZ8.zero_add]
      exact ih (fun x hx => hz x (List.mem_cons_of_mem a hx))
    · simp only [↓reduceIte, listSumDZ8]
      rw [ih (fun x hx => hz x (List.mem_cons_of_mem a hx))]

theorem listSumDZ8_finList_eq_sumRange (n : Nat) (f : Nat → DZ8) :
    listSumDZ8 (finList n) (fun i => f i.val) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finList, listSumDZ8_append, listSumDZ8_map, listSumDZ8_cons, listSumDZ8_nil,
        DZ8.add_zero, sumRange_succ]
    congr 1

/-- Exact Pauli purity identity for ANY normalized pure w-qubit statevector chi (for ALL w >= 0,
    including w = 0!): sum_{P in P_w} <chi|P|chi>^2 = 2^w. -/
theorem pauli_purity_sum {w : Nat} (χ : StateVec w) (hnorm : inner χ χ = 1) :
    listSumDZ8 (allPaulis w) (fun p => pauliExp χ p * pauliExp χ p) =
      DZ8.ofInt ((2 ^ w : Nat) : Int) := by
  -- Step 1: rewrite listSumDZ8 (allPaulis w) as double sumRange over x, z < 2^w
  unfold allPaulis
  rw [listSumDZ8_flatMap]
  have hinner_map : ∀ x : Fin (2 ^ w),
      listSumDZ8 ((finList (2 ^ w)).map fun z => (⟨x.val, z.val, x.isLt, z.isLt⟩ : Pauli w))
        (fun p => pauliExp χ p * pauliExp χ p) =
      sumRange (2 ^ w) (fun z =>
        if hz : z < 2 ^ w then
          pauliExp χ ⟨x.val, z, x.isLt, hz⟩ * pauliExp χ ⟨x.val, z, x.isLt, hz⟩
        else 0) := by
    intro x
    rw [listSumDZ8_map]
    have hcongr : listSumDZ8 (finList (2 ^ w))
        (fun z : Fin (2 ^ w) => pauliExp χ ⟨x.val, z.val, x.isLt, z.isLt⟩ *
                                pauliExp χ ⟨x.val, z.val, x.isLt, z.isLt⟩) =
        listSumDZ8 (finList (2 ^ w))
        (fun z : Fin (2 ^ w) => if hz : z.val < 2 ^ w then
          pauliExp χ ⟨x.val, z.val, x.isLt, hz⟩ * pauliExp χ ⟨x.val, z.val, x.isLt, hz⟩ else 0) := by
      apply listSumDZ8_congr
      intro z _; simp [z.isLt]
    rw [hcongr]
    exact listSumDZ8_finList_eq_sumRange (2 ^ w) (fun z =>
      if hz : z < 2 ^ w then
        pauliExp χ ⟨x.val, z, x.isLt, hz⟩ * pauliExp χ ⟨x.val, z, x.isLt, hz⟩ else 0)
  rw [listSumDZ8_congr (fun x _ => hinner_map x)]
  have houter : listSumDZ8 (finList (2 ^ w)) (fun x : Fin (2 ^ w) =>
      sumRange (2 ^ w) (fun z =>
        if hz : z < 2 ^ w then
          pauliExp χ ⟨x.val, z, x.isLt, hz⟩ * pauliExp χ ⟨x.val, z, x.isLt, hz⟩
        else 0)) =
      sumRange (2 ^ w) (fun x =>
        if hx : x < 2 ^ w then
          sumRange (2 ^ w) (fun z =>
            if hz : z < 2 ^ w then
              pauliExp χ ⟨x, z, hx, hz⟩ * pauliExp χ ⟨x, z, hx, hz⟩
            else 0)
        else 0) := by
    rw [← listSumDZ8_finList_eq_sumRange]
    apply listSumDZ8_congr
    intro x _; simp [x.isLt]
  rw [houter]
  -- Step 2: for each fixed x < 2^w, sum over z < 2^w using Walsh orthogonality
  have hfixed_x : ∀ x, x < 2 ^ w →
      (if hx : x < 2 ^ w then
        sumRange (2 ^ w) (fun z =>
          if hz : z < 2 ^ w then
            pauliExp χ ⟨x, z, hx, hz⟩ * pauliExp χ ⟨x, z, hx, hz⟩
          else 0)
       else 0) =
      DZ8.ofInt ((2 ^ w : Nat) : Int) *
      sumRange (2 ^ w) (fun u =>
        (DZ8.conj (svAt χ u) * svAt χ u) *
        (DZ8.conj (svAt χ (u ^^^ x)) * svAt χ (u ^^^ x))) := by
    intro x hx
    simp only [hx, ↓reduceDIte]
    have hterm_z : ∀ z, z < 2 ^ w →
        (if hz : z < 2 ^ w then
          pauliExp χ ⟨x, z, hx, hz⟩ * pauliExp χ ⟨x, z, hx, hz⟩
         else 0) =
        sumRange (2 ^ w) (fun u => sumRange (2 ^ w) (fun v =>
          (svAt χ v * DZ8.conj (svAt χ (v ^^^ x)) * (DZ8.conj (svAt χ u) * svAt χ (u ^^^ x))) *
          DZ8.sign (parity w ((v ^^^ u) &&& z)))) := by
      intro z hz
      simp only [hz, ↓reduceDIte]
      let p : Pauli w := ⟨x, z, hx, hz⟩
      change pauliExp χ p * pauliExp χ p = _
      rw [← pauliExp_conj_self χ p]
      conv => lhs; arg 2; rw [pauliExp_conj_self χ p]
      rw [pauliExp_eq_sum, sumRange_conj, ← sumRange_mul_left]
      apply sumRange_congr
      intro u _
      rw [← sumRange_mul_right]
      apply sumRange_congr
      intro v _
      rw [DZ8.conj_mul, DZ8.conj_mul, DZ8.conj_conj]
      -- Compute conj(pauliPhase p v) * pauliPhase p u = sign(parity w ((v ^^^ u) &&& z))
      have hph : DZ8.conj (pauliPhase p v) * pauliPhase p u =
          DZ8.sign (parity w ((v ^^^ u) &&& z)) := by
        unfold pauliPhase
        dsimp [p]
        rw [DZ8.conj_mul, DZ8.conj_sign]
        have h1 : DZ8.conj (DZ8.iPow (popcount w (x &&& z))) *
                  DZ8.sign (parity w (z &&& (v ^^^ x))) *
                  (DZ8.iPow (popcount w (x &&& z)) * DZ8.sign (parity w (z &&& (u ^^^ x)))) =
                  (DZ8.conj (DZ8.iPow (popcount w (x &&& z))) * DZ8.iPow (popcount w (x &&& z))) *
                  (DZ8.sign (parity w (z &&& (v ^^^ x))) * DZ8.sign (parity w (z &&& (u ^^^ x)))) := by
          ac_rfl
        rw [h1, DZ8.iPow_mul_conj_iPow, DZ8.one_mul, ← DZ8.sign_xor, ← parity_and_xor_right]
        have hvu : (v ^^^ x) ^^^ (u ^^^ x) = v ^^^ u := by
          rw [Nat.xor_assoc, Nat.xor_comm x (u ^^^ x), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hvu, Nat.and_comm]
      calc
        svAt χ v * (DZ8.conj (pauliPhase p v) * DZ8.conj (svAt χ (v ^^^ x))) *
            (DZ8.conj (svAt χ u) * (pauliPhase p u * svAt χ (u ^^^ x)))
            = (svAt χ v * DZ8.conj (svAt χ (v ^^^ x)) * (DZ8.conj (svAt χ u) * svAt χ (u ^^^ x))) *
              (DZ8.conj (pauliPhase p v) * pauliPhase p u) := by ac_rfl
        _   = _ := by rw [hph]
    rw [sumRange_congr hterm_z, sumRange_swap]
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro u hu
    rw [sumRange_swap]
    have hcollapse : sumRange (2 ^ w) (fun v =>
        sumRange (2 ^ w) (fun z =>
          (svAt χ v * DZ8.conj (svAt χ (v ^^^ x)) * (DZ8.conj (svAt χ u) * svAt χ (u ^^^ x))) *
          DZ8.sign (parity w ((v ^^^ u) &&& z)))) =
        sumRange (2 ^ w) (fun v =>
          if v = u then
            DZ8.ofInt ((2 ^ w : Nat) : Int) *
              ((DZ8.conj (svAt χ u) * svAt χ u) *
               (DZ8.conj (svAt χ (u ^^^ x)) * svAt χ (u ^^^ x)))
          else 0) := by
      apply sumRange_congr
      intro v hv
      rw [sumRange_mul_left, sumRange_walsh (Nat.xor_lt_two_pow hv hu)]
      by_cases hvu : v = u
      · subst hvu
        simp only [Nat.xor_self, ↓reduceIte]
        ac_rfl
      · have hne : v ^^^ u ≠ 0 := by
          intro h0
          apply hvu
          have := congrArg (· ^^^ u) h0
          rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
        simp only [hne, hvu, ↓reduceIte, DZ8.mul_zero]
    rw [hcollapse, sumRange_single hu _ (fun v _ hne => by simp [hne])]
    simp only [↓reduceIte]
  -- Step 3: sum over x and u, evaluating both via inner χ χ = 1
  rw [sumRange_congr hfixed_x, sumRange_mul_left, sumRange_swap]
  have hsum_u : sumRange (2 ^ w) (fun u =>
      sumRange (2 ^ w) (fun x =>
        (DZ8.conj (svAt χ u) * svAt χ u) *
        (DZ8.conj (svAt χ (u ^^^ x)) * svAt χ (u ^^^ x)))) = 1 := by
    have hinner_u : ∀ u, u < 2 ^ w →
        sumRange (2 ^ w) (fun x =>
          (DZ8.conj (svAt χ u) * svAt χ u) *
          (DZ8.conj (svAt χ (u ^^^ x)) * svAt χ (u ^^^ x))) =
        DZ8.conj (svAt χ u) * svAt χ u := by
      intro u hu
      rw [sumRange_mul_left]
      have hperm : sumRange (2 ^ w) (fun x => DZ8.conj (svAt χ (u ^^^ x)) * svAt χ (u ^^^ x)) =
          inner χ χ := by
        unfold inner
        rw [← sumRange_xor_perm hu (fun x => DZ8.conj (svAt χ x) * svAt χ x)]
        exact sumRange_congr (fun x _ => by rw [Nat.xor_comm])
      rw [hperm, hnorm, DZ8.mul_one]
    rw [sumRange_congr hinner_u]
    exact hnorm
  rw [hsum_u, DZ8.mul_one]

/-- Every normalized pure w-qubit statevector chi (for ALL w : Nat, including w = 0!)
    has at least 2^w distinct Pauli labels with nonzero expectation. -/
theorem unitVec_nonzero_pauli_list {w : Nat} {χ : StateVec w} (hnorm : inner χ χ = 1) :
    ∃ S : List (Pauli w),
      S.Nodup ∧ 2 ^ w ≤ S.length ∧ ∀ p ∈ S, pauliExp χ p ≠ 0 := by
  classical
  let nz : List (Pauli w) := (allPaulis w).filter (fun p => decide (pauliExp χ p ≠ 0))
  have hnd : nz.Nodup := (nodup_allPaulis w).filter _
  have hnz : ∀ p ∈ nz, pauliExp χ p ≠ 0 := by
    intro p hp
    dsimp [nz] at hp
    rw [List.mem_filter] at hp
    exact of_decide_eq_true hp.2
  have hsum_eq : DZ8.ofInt ((2 ^ w : Nat) : Int) =
      listSumDZ8 nz (fun p => pauliExp χ p * pauliExp χ p) := by
    rw [← pauli_purity_sum χ hnorm]
    symm
    apply listSumDZ8_filter_of_zero
    intro p _ hdec
    have h0 : pauliExp χ p = 0 := by
      apply Classical.byContradiction
      intro hne
      have : decide (pauliExp χ p ≠ 0) = true := decide_eq_true hne
      rw [hdec] at this
      exact Bool.noConfusion this
    rw [h0, DZ8.zero_mul]
  have hle_c0 : c0Le (DZ8.ofInt ((2 ^ w : Nat) : Int)) (DZ8.ofInt (nz.length : Int)) := by
    rw [hsum_eq]
    have h1 : c0Le (listSumDZ8 nz (fun p => pauliExp χ p * pauliExp χ p))
                   (listSumDZ8 nz (fun _ => (1 : DZ8))) :=
      listSumDZ8_c0Le nz (fun p _ => c0Le_pauliExp_sq_one hnorm p)
    rwa [listSumDZ8_const, DZ8.mul_one] at h1
  have hle_int : ((2 ^ w : Nat) : Int) ≤ (nz.length : Int) := (c0Le_ofInt_iff _ _).mp hle_c0
  exact ⟨nz, hnd, by omega, hnz⟩

/-! ## 5. Arbitrary-Workspace Tensor Witness Lifting & Representability Lemmas -/

/-- Tensoring a target state whose witness labels have exact odd-numerator dyadic expectations
    m / 2^d with ANY normalized pure w-qubit workspace state chi (w >= 0, including w = 0!)
    produces a duplicate-free list of at least W_target.length * 2^w joint Pauli labels
    satisfying WitnessA d. -/
theorem arbitrary_workspace_witness_lift {n w d : Nat}
    {target : StateVec n} {χ : StateVec w} (hnorm : inner χ χ = 1)
    (W₁ : List (Pauli n)) (hnd₁ : W₁.Nodup)
    (hw₁ : ∀ p ∈ W₁, ∃ m : Int, m % 2 ≠ 0 ∧ pauliExp target p = DZ8.mk (Z8.ofInt m) d) :
    ∃ W : List (Pauli (n + w)),
      W.Nodup ∧
      W₁.length * 2 ^ w ≤ W.length ∧
      ∀ p ∈ W, DZ8.WitnessA d (pauliExp (tensorState target χ) p) := by
  obtain ⟨S, hSnd, hSlen, hSnz⟩ := unitVec_nonzero_pauli_list hnorm
  let W : List (Pauli (n + w)) := W₁.flatMap fun p₁ => S.map fun p₂ => tensorPauli p₁ p₂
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
  have hWlen : W₁.length * 2 ^ w ≤ W.length := by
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
    rw [hflat]
    exact Nat.mul_le_mul_left W₁.length hSlen
  refine ⟨W, hWnd, hWlen, ?_⟩
  intro p hp
  dsimp [W] at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨p₁, hp₁, hp'⟩ := hp
  rw [List.mem_map] at hp'
  obtain ⟨p₂, hp₂, rfl⟩ := hp'
  rw [pauliExp_tensorState]
  obtain ⟨m, hm_odd, hm_eq⟩ := hw₁ p₁ hp₁
  rw [hm_eq]
  unfold DZ8.WitnessA DZ8.InAScaled
  rw [← DZ8.mul_assoc, DZ8.ofInt_pow2_mul_mk_same]
  exact unitVec_pauliExp_odd_mul_not_inA hnorm p₂ (hSnz p₂ hp₂) hm_odd

/-- Explicit w = 0 sanity instantiation: purity and nonzero Pauli count (>= 1) hold at w = 0. -/
theorem unitVec_w0_sanity {χ : StateVec 0} (hnorm : inner χ χ = 1) :
    ∃ S : List (Pauli 0), S.Nodup ∧ 1 ≤ S.length ∧ ∀ p ∈ S, pauliExp χ p ≠ 0 := by
  simpa using unitVec_nonzero_pauli_list hnorm

/-- Every pure stabilizer state is normalized: inner phi phi = 1. -/
theorem isStabilizer_inner_self {q : Nat} {φ : StateVec q} (hφ : IsStabilizerState φ) :
    inner φ φ = 1 := by
  obtain ⟨C, ⟨Cinv, hAdj, _, hUrl, _⟩, rfl⟩ := hφ
  rw [hAdj, hUrl, inner_ketZero_self]

/-- Multiplying a normalized statevector by a unit scalar preserves normalization. -/
theorem inner_scaleVec_unit {q : Nat} {ζ : DZ8} (hζ : DZ8.conj ζ * ζ = 1)
    {φ : StateVec q} (hφ : inner φ φ = 1) :
    inner (scaleVec ζ φ) (scaleVec ζ φ) = 1 := by
  rw [inner_scale_left, inner_scale_right, ← DZ8.mul_assoc, hζ, DZ8.one_mul, hφ]

/-- Absorbing a common phase factor into the workspace factor of a tensor product. -/
theorem scaleVec_tensorState_right {n a : Nat} (ζ : DZ8) (ψ₁ : StateVec n) (ψ₂ : StateVec a) :
    scaleVec ζ (tensorState ψ₁ ψ₂) = tensorState ψ₁ (scaleVec ζ ψ₂) := by
  funext idx
  dsimp [scaleVec, tensorState]
  ac_rfl

/-- Reading off the workspace vector as the x = 0 data slice of a joint (n + a)-qubit state. -/
def zeroDataSlice {n a : Nat} (ψ : StateVec (n + a)) : StateVec a :=
  fun y => ψ ⟨y.val * 2 ^ n, by
    have h := pack_lt (Nat.pow_pos (a := 2) (n := n) (by decide)) y.isLt
    rwa [Nat.zero_add] at h⟩

/-- If a joint output on |0⟩^{⊗ n} factors as |0⟩^{⊗ n} ⊗ χ, then χ is literally the x = 0 slice
    of that joint state (so whenever the joint output lives in DZ8, χ automatically does too). -/
theorem zeroDataSlice_tensorState_ketZero {n a : Nat} (χ : StateVec a) :
    zeroDataSlice (tensorState (ketZero n) χ) = χ := by
  funext y
  have h0 : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have h := svAt_tensorState_pack (ketZero n) χ h0 y.isLt
  have hlt : y.val * 2 ^ n < 2 ^ (n + a) := by
    have := pack_lt h0 y.isLt; rwa [Nat.zero_add] at this
  rw [Nat.zero_add, svAt_lt _ hlt, svAt_lt _ h0, svAt_lt _ y.isLt] at h
  dsimp [zeroDataSlice]
  rw [h]
  simp [ketZero, ketBasis, DZ8.one_mul]

/-- The multi-controlled Toffoli C^{n-1} X fixes |0⟩^{⊗ n} for every n ≥ 2. -/
theorem applyMCT_ketZero {n : Nat} (hn : 2 ≤ n) :
    applyMCT n (by omega) (ketZero n) = ketZero n := by
  funext x
  dsimp [applyMCT, ketZero, ketBasis, mctFlip]
  have hpos : 2 ≤ 2 ^ (n - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  by_cases hcond : x.val % 2 ^ (n - 1) = 2 ^ (n - 1) - 1
  · simp only [hcond, ↓reduceIte]
    have hx_ne : x.val ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hcond; omega
    have hxor_ne : x.val ^^^ 2 ^ (n - 1) ≠ 0 := by
      intro h0
      have hbit := congrArg (·.testBit 0) h0
      have h1 : (2 ^ (n - 1)).testBit 0 = false := by
        rw [Nat.testBit_two_pow]; simp [show n - 1 ≠ 0 by omega]
      have hx0 : x.val.testBit 0 = true := by
        have hodd : x.val % 2 = 1 := by
          have hdiv2 : 2 ∣ 2 ^ (n - 1) := by
            refine ⟨2 ^ (n - 2), ?_⟩
            conv => lhs; rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hmod2 : x.val % 2 = (x.val % 2 ^ (n - 1)) % 2 := (Nat.mod_mod_of_dvd x.val hdiv2).symm
          rw [hmod2, hcond]
          have hev : 2 ^ (n - 1) % 2 = 0 := by
            have hmul : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
              conv => lhs; rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ]
            omega
          omega
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hodd]
      rw [Nat.testBit_xor, hx0, h1] at hbit
      simp at hbit
    simp [hx_ne, hxor_ne]
  · simp [hcond]

/-- The reversible k-bit comparator CMP_k fixes |0⟩^{⊗ (2k+1)} for every k. -/
theorem applyCMP_ketZero (k : Nat) :
    applyCMP k (ketZero (2 * k + 1)) = ketZero (2 * k + 1) := by
  funext x
  dsimp [applyCMP, ketZero, ketBasis, cmpFlip]
  by_cases hgt : cmpGt (x.val % 2 ^ (2 * k) % 2 ^ k) (x.val % 2 ^ (2 * k) / 2 ^ k) = true
  · simp only [hgt, ↓reduceIte]
    have hx_ne : x.val ≠ 0 := by
      intro h0; rw [h0] at hgt; simp [cmpGt] at hgt
    have hxor_ne : x.val ^^^ 2 ^ (2 * k) ≠ 0 := by
      intro h0
      have heq : x.val = 2 ^ (2 * k) := by
        have := congrArg (· ^^^ 2 ^ (2 * k)) h0
        rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
      rw [heq] at hgt
      simp [cmpGt] at hgt
    simp [hx_ne, hxor_ne]
  · simp [hgt]

end Paper2Bounds
