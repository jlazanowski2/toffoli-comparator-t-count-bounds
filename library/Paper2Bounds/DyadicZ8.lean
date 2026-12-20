/- Exact cyclotomic dyadic ring Z[zeta_8, 1/2] = Z[zeta_8, 1/sqrt(2)],
   its rational-part reduced denominator predicate DenomGePow2,
   and finite sums over natural-number ranges.
   Zero imports outside the Lean 4.36.0 prelude. -/

namespace Paper2Bounds

/-! ## 1. Exact Cyclotomic Integer Ring Z[zeta_8] (zeta_8^4 = -1) -/

/-- Element c0 + c1*w + c2*w^2 + c3*w^3 of Z[w] where w = exp(i*pi/4), w^4 = -1. -/
structure Z8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z8

@[ext]
theorem ext {x y : Z8} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

def zero : Z8 := ⟨0, 0, 0, 0⟩
def one : Z8 := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩
def zeta8 : Z8 := ⟨0, 1, 0, 0⟩
def zeta8Inv : Z8 := ⟨0, 0, 0, -1⟩
def i : Z8 := ⟨0, 0, 1, 0⟩
/-- sqrt(2) = w - w^3 = exp(i*pi/4) - exp(3*i*pi/4). -/
def sqrt2 : Z8 := ⟨0, 1, 0, -1⟩

def neg (x : Z8) : Z8 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
def add (x y : Z8) : Z8 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def sub (x y : Z8) : Z8 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def mul (x y : Z8) : Z8 :=
  ⟨ x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
    x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
    x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 ⟩

/-- Complex conjugation: conj(w) = -w^3, conj(w^2) = -w^2, conj(w^3) = -w. -/
def conj (x : Z8) : Z8 := ⟨x.c0, -x.c3, -x.c2, -x.c1⟩

def scaleInt (m : Int) (x : Z8) : Z8 := ⟨m * x.c0, m * x.c1, m * x.c2, m * x.c3⟩
def scalePow2 (k : Nat) (x : Z8) : Z8 := scaleInt ((2 : Int) ^ k) x

instance : Zero Z8 := ⟨zero⟩
instance : One Z8 := ⟨one⟩
instance : Neg Z8 := ⟨neg⟩
instance : Add Z8 := ⟨add⟩
instance : Sub Z8 := ⟨sub⟩
instance : Mul Z8 := ⟨mul⟩

theorem zero_def : (0 : Z8) = zero := rfl
theorem one_def : (1 : Z8) = one := rfl
theorem neg_def (x : Z8) : -x = neg x := rfl
theorem add_def (x y : Z8) : x + y = add x y := rfl
theorem sub_def (x y : Z8) : x - y = sub x y := rfl
theorem mul_def (x y : Z8) : x * y = mul x y := rfl

theorem add_comm (x y : Z8) : x + y = y + x := by
  cases x; cases y; apply ext <;> simp only [add_def, add] <;> omega

theorem add_assoc (x y z : Z8) : x + y + z = x + (y + z) := by
  cases x; cases y; cases z; apply ext <;> simp only [add_def, add] <;> omega

theorem zero_add (x : Z8) : 0 + x = x := by
  cases x; apply ext <;> simp only [zero_def, zero, add_def, add] <;> omega

theorem add_zero (x : Z8) : x + 0 = x := by
  cases x; apply ext <;> simp only [zero_def, zero, add_def, add] <;> omega

theorem add_neg_cancel (x : Z8) : x + -x = 0 := by
  cases x; apply ext <;> simp only [zero_def, zero, add_def, add, neg_def, neg] <;> omega

theorem neg_add_cancel (x : Z8) : -x + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : Z8) : x - y = x + -y := by
  cases x; cases y; apply ext <;> simp only [sub_def, sub, add_def, add, neg_def, neg] <;> omega

theorem neg_neg (x : Z8) : -(-x) = x := by
  cases x; apply ext <;> simp only [neg_def, neg, Int.neg_neg]

theorem neg_add (x y : Z8) : -(x + y) = -x + -y := by
  cases x; cases y; apply ext <;> simp only [add_def, add, neg_def, neg] <;> omega

theorem neg_zero : -(0 : Z8) = 0 := by decide

theorem mul_comm (x y : Z8) : x * y = y * x := by
  cases x; cases y; apply ext <;> simp only [mul_def, mul] <;> grind

theorem mul_assoc (x y z : Z8) : x * y * z = x * (y * z) := by
  cases x; cases y; cases z; apply ext <;> simp only [mul_def, mul] <;> grind

theorem one_mul (x : Z8) : 1 * x = x := by
  cases x; apply ext <;> simp only [one_def, one, mul_def, mul] <;> omega

theorem mul_one (x : Z8) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Z8) : 0 * x = 0 := by
  cases x; apply ext <;> simp only [zero_def, zero, mul_def, mul] <;> omega

theorem mul_zero (x : Z8) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Z8) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z; apply ext <;> simp only [add_def, add, mul_def, mul] <;> grind

theorem right_distrib (x y z : Z8) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Z8) : (-x) * y = -(x * y) := by
  cases x; cases y; apply ext <;> simp only [neg_def, neg, mul_def, mul] <;> grind

theorem mul_neg (x y : Z8) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem conj_zero : conj 0 = 0 := by decide
theorem conj_one : conj 1 = 1 := by decide
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  apply ext <;> simp only [conj, ofInt] <;> omega
theorem conj_add (x y : Z8) : conj (x + y) = conj x + conj y := by
  cases x; cases y; apply ext <;> simp only [conj, add_def, add] <;> omega
theorem conj_neg (x : Z8) : conj (-x) = -conj x := by
  cases x; apply ext <;> simp only [conj, neg_def, neg] <;> omega
theorem conj_mul (x y : Z8) : conj (x * y) = conj x * conj y := by
  cases x; cases y; apply ext <;> simp only [conj, mul_def, mul] <;> grind
theorem conj_conj (x : Z8) : conj (conj x) = x := by
  cases x; apply ext <;> simp only [conj, Int.neg_neg]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply ext <;> simp only [ofInt, add_def, add] <;> omega
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply ext <;> simp only [ofInt, mul_def, mul] <;> omega
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply ext <;> simp only [ofInt, neg_def, neg] <;> omega
theorem ofInt_zero : ofInt 0 = 0 := rfl
theorem ofInt_one : ofInt 1 = 1 := rfl

theorem sqrt2_mul_sqrt2 : sqrt2 * sqrt2 = ofInt 2 := by decide
theorem conj_sqrt2 : conj sqrt2 = sqrt2 := by decide
theorem zeta8_mul_zeta8Inv : zeta8 * zeta8Inv = 1 := by decide
theorem conj_zeta8 : conj zeta8 = zeta8Inv := by decide
theorem conj_zeta8Inv : conj zeta8Inv = zeta8 := by decide
theorem i_mul_i : i * i = ofInt (-1) := by decide
theorem conj_i : conj i = -i := by decide
theorem two_mul_zeta8 : ofInt 2 * zeta8 = sqrt2 * (1 + i) := by decide
theorem two_mul_zeta8Inv : ofInt 2 * zeta8Inv = sqrt2 * (1 - i) := by decide

theorem scaleInt_eq_mul (m : Int) (x : Z8) : scaleInt m x = ofInt m * x := by
  cases x; apply ext <;> simp only [scaleInt, ofInt, mul_def, mul] <;> omega

theorem scalePow2_zero (x : Z8) : scalePow2 0 x = x := by
  rw [scalePow2, scaleInt_eq_mul]; simp only [Int.pow_zero]; exact one_mul x

theorem scalePow2_add (j k : Nat) (x : Z8) :
    scalePow2 (j + k) x = scalePow2 j (scalePow2 k x) := by
  rw [scalePow2, scalePow2, scalePow2, scaleInt_eq_mul, scaleInt_eq_mul, scaleInt_eq_mul,
      ← mul_assoc, ← ofInt_mul, Int.pow_add]

theorem scalePow2_comm (j k : Nat) (x : Z8) :
    scalePow2 j (scalePow2 k x) = scalePow2 k (scalePow2 j x) := by
  rw [← scalePow2_add, Nat.add_comm, scalePow2_add]

theorem scalePow2_add_dist (k : Nat) (x y : Z8) :
    scalePow2 k (x + y) = scalePow2 k x + scalePow2 k y := by
  rw [scalePow2, scalePow2, scalePow2, scaleInt_eq_mul, scaleInt_eq_mul, scaleInt_eq_mul,
      left_distrib]

theorem scalePow2_neg (k : Nat) (x : Z8) :
    scalePow2 k (-x) = -(scalePow2 k x) := by
  rw [scalePow2, scalePow2, scaleInt_eq_mul, scaleInt_eq_mul, mul_neg]

theorem scalePow2_mul_left (k : Nat) (x y : Z8) :
    scalePow2 k (x * y) = scalePow2 k x * y := by
  rw [scalePow2, scalePow2, scaleInt_eq_mul, scaleInt_eq_mul, mul_assoc]

theorem scalePow2_mul_right (k : Nat) (x y : Z8) :
    scalePow2 k (x * y) = x * scalePow2 k y := by
  rw [mul_comm, scalePow2_mul_left, mul_comm]

theorem scalePow2_conj (k : Nat) (x : Z8) :
    scalePow2 k (conj x) = conj (scalePow2 k x) := by
  rw [scalePow2, scalePow2, scaleInt_eq_mul, scaleInt_eq_mul, conj_mul, conj_ofInt]

theorem int_pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem int_pow2_ne_zero (k : Nat) : ((2 : Int) ^ k) ≠ 0 := by
  have h := int_pow2_pos k; omega

theorem scalePow2_inj {k : Nat} {x y : Z8} (h : scalePow2 k x = scalePow2 k y) : x = y := by
  have hne : ((2 : Int) ^ k) ≠ 0 := int_pow2_ne_zero k
  cases x; cases y
  simp only [scalePow2, scaleInt, Z8.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ext (Int.eq_of_mul_eq_mul_left hne h0)
            (Int.eq_of_mul_eq_mul_left hne h1)
            (Int.eq_of_mul_eq_mul_left hne h2)
            (Int.eq_of_mul_eq_mul_left hne h3)

end Z8

/-! ## 2. Dyadic Localization DZ8 = Z[zeta_8][1/2] -/

private def dz8Rel (a b : Z8 × Nat) : Prop :=
  Z8.scalePow2 b.2 a.1 = Z8.scalePow2 a.2 b.1

private theorem dz8Rel_refl (a : Z8 × Nat) : dz8Rel a a := rfl

private theorem dz8Rel_symm {a b : Z8 × Nat} (h : dz8Rel a b) : dz8Rel b a := h.symm

private theorem dz8Rel_trans {a b c : Z8 × Nat} (hab : dz8Rel a b) (hbc : dz8Rel b c) :
    dz8Rel a c := by
  apply Z8.scalePow2_inj (k := b.2)
  calc
    Z8.scalePow2 b.2 (Z8.scalePow2 c.2 a.1)
        = Z8.scalePow2 c.2 (Z8.scalePow2 b.2 a.1) := Z8.scalePow2_comm b.2 c.2 a.1
    _   = Z8.scalePow2 c.2 (Z8.scalePow2 a.2 b.1) := by rw [hab]
    _   = Z8.scalePow2 a.2 (Z8.scalePow2 c.2 b.1) := Z8.scalePow2_comm c.2 a.2 b.1
    _   = Z8.scalePow2 a.2 (Z8.scalePow2 b.2 c.1) := by rw [hbc]
    _   = Z8.scalePow2 b.2 (Z8.scalePow2 a.2 c.1) := Z8.scalePow2_comm a.2 b.2 c.1

private def dz8Setoid : Setoid (Z8 × Nat) where
  r := dz8Rel
  iseqv := ⟨dz8Rel_refl, dz8Rel_symm, dz8Rel_trans⟩

/-- Exact numbers in Z[zeta_8, 1/2] = Z[zeta_8, 1/sqrt(2)]. -/
def DZ8 : Type := Quotient dz8Setoid

namespace DZ8

/-- Construct x / 2^k in DZ8. -/
def mk (x : Z8) (k : Nat) : DZ8 := Quotient.mk dz8Setoid (x, k)

theorem mk_eq {x y : Z8} {j k : Nat} (h : Z8.scalePow2 k x = Z8.scalePow2 j y) :
    mk x j = mk y k :=
  Quotient.sound h

theorem eq_of_mk_eq {x y : Z8} {j k : Nat} (h : mk x j = mk y k) :
    Z8.scalePow2 k x = Z8.scalePow2 j y :=
  Quotient.exact h

def ofZ8 (x : Z8) : DZ8 := mk x 0
def ofInt (n : Int) : DZ8 := ofZ8 (Z8.ofInt n)
def zero : DZ8 := ofInt 0
def one : DZ8 := ofInt 1
def i : DZ8 := ofZ8 Z8.i
def zeta8 : DZ8 := ofZ8 Z8.zeta8
def zeta8Inv : DZ8 := ofZ8 Z8.zeta8Inv
/-- 1 / sqrt(2) = sqrt(2) / 2. -/
def invSqrt2 : DZ8 := mk Z8.sqrt2 1
def half : DZ8 := mk Z8.one 1

def neg : DZ8 → DZ8 :=
  Quotient.lift (fun a => mk (-a.1) a.2) (by
    intro a b h
    apply mk_eq
    change Z8.scalePow2 b.2 (-a.1) = Z8.scalePow2 a.2 (-b.1)
    rw [Z8.scalePow2_neg, Z8.scalePow2_neg]
    exact congrArg (-·) h)

def add : DZ8 → DZ8 → DZ8 :=
  Quotient.lift₂
    (fun a b => mk (Z8.scalePow2 b.2 a.1 + Z8.scalePow2 a.2 b.1) (a.2 + b.2))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply mk_eq
      change Z8.scalePow2 (a₂.2 + b₂.2) (Z8.scalePow2 b₁.2 a₁.1 + Z8.scalePow2 a₁.2 b₁.1) =
             Z8.scalePow2 (a₁.2 + b₁.2) (Z8.scalePow2 b₂.2 a₂.1 + Z8.scalePow2 a₂.2 b₂.1)
      have ha' : Z8.scalePow2 a₂.2 a₁.1 = Z8.scalePow2 a₁.2 a₂.1 := ha
      have hb' : Z8.scalePow2 b₂.2 b₁.1 = Z8.scalePow2 b₁.2 b₂.1 := hb
      rw [Z8.scalePow2_add_dist, Z8.scalePow2_add_dist]
      congr 1
      · calc
          Z8.scalePow2 (a₂.2 + b₂.2) (Z8.scalePow2 b₁.2 a₁.1)
              = Z8.scalePow2 b₂.2 (Z8.scalePow2 b₁.2 (Z8.scalePow2 a₂.2 a₁.1)) := by
                rw [Z8.scalePow2_add, Z8.scalePow2_comm a₂.2 b₂.2,
                    Z8.scalePow2_comm a₂.2 b₁.2]
          _   = Z8.scalePow2 b₂.2 (Z8.scalePow2 b₁.2 (Z8.scalePow2 a₁.2 a₂.1)) := by rw [ha']
          _   = Z8.scalePow2 (a₁.2 + b₁.2) (Z8.scalePow2 b₂.2 a₂.1) := by
                rw [Z8.scalePow2_add, Z8.scalePow2_comm a₁.2 b₁.2,
                    Z8.scalePow2_comm b₂.2 b₁.2, Z8.scalePow2_comm a₁.2 b₂.2]
      · calc
          Z8.scalePow2 (a₂.2 + b₂.2) (Z8.scalePow2 a₁.2 b₁.1)
              = Z8.scalePow2 a₂.2 (Z8.scalePow2 a₁.2 (Z8.scalePow2 b₂.2 b₁.1)) := by
                rw [Z8.scalePow2_add, Z8.scalePow2_comm b₂.2 a₁.2]
          _   = Z8.scalePow2 a₂.2 (Z8.scalePow2 a₁.2 (Z8.scalePow2 b₁.2 b₂.1)) := by rw [hb']
          _   = Z8.scalePow2 (a₁.2 + b₁.2) (Z8.scalePow2 a₂.2 b₂.1) := by
                rw [Z8.scalePow2_add, Z8.scalePow2_comm a₂.2 a₁.2,
                    Z8.scalePow2_comm a₂.2 b₁.2])

def mul : DZ8 → DZ8 → DZ8 :=
  Quotient.lift₂
    (fun a b => mk (a.1 * b.1) (a.2 + b.2))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply mk_eq
      change Z8.scalePow2 (a₂.2 + b₂.2) (a₁.1 * b₁.1) = Z8.scalePow2 (a₁.2 + b₁.2) (a₂.1 * b₂.1)
      have ha' : Z8.scalePow2 a₂.2 a₁.1 = Z8.scalePow2 a₁.2 a₂.1 := ha
      have hb' : Z8.scalePow2 b₂.2 b₁.1 = Z8.scalePow2 b₁.2 b₂.1 := hb
      calc
        Z8.scalePow2 (a₂.2 + b₂.2) (a₁.1 * b₁.1)
            = Z8.scalePow2 a₂.2 a₁.1 * Z8.scalePow2 b₂.2 b₁.1 := by
              rw [Z8.scalePow2_add, Z8.scalePow2_mul_right, Z8.scalePow2_mul_left]
        _   = Z8.scalePow2 a₁.2 a₂.1 * Z8.scalePow2 b₁.2 b₂.1 := by rw [ha', hb']
        _   = Z8.scalePow2 (a₁.2 + b₁.2) (a₂.1 * b₂.1) := by
              rw [Z8.scalePow2_add, Z8.scalePow2_mul_right, Z8.scalePow2_mul_left])

def conj : DZ8 → DZ8 :=
  Quotient.lift (fun a => mk (Z8.conj a.1) a.2) (by
    intro a b h
    apply mk_eq
    change Z8.scalePow2 b.2 (Z8.conj a.1) = Z8.scalePow2 a.2 (Z8.conj b.1)
    rw [Z8.scalePow2_conj, Z8.scalePow2_conj]
    exact congrArg Z8.conj h)

def sub (x y : DZ8) : DZ8 := add x (neg y)

def pow (x : DZ8) : Nat → DZ8
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero DZ8 := ⟨zero⟩
instance : One DZ8 := ⟨one⟩
instance : Neg DZ8 := ⟨neg⟩
instance : Add DZ8 := ⟨add⟩
instance : Sub DZ8 := ⟨sub⟩
instance : Mul DZ8 := ⟨mul⟩
instance : Pow DZ8 Nat := ⟨pow⟩

theorem mk_add_mk (x y : Z8) (j k : Nat) :
    mk x j + mk y k = mk (Z8.scalePow2 k x + Z8.scalePow2 j y) (j + k) := rfl

theorem mk_mul_mk (x y : Z8) (j k : Nat) :
    mk x j * mk y k = mk (x * y) (j + k) := rfl

theorem neg_mk (x : Z8) (k : Nat) : -(mk x k) = mk (-x) k := rfl

theorem conj_mk (x : Z8) (k : Nat) : conj (mk x k) = mk (Z8.conj x) k := rfl

theorem add_comm (x y : DZ8) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq
  rw [Nat.add_comm a.2 b.2, Z8.add_comm]

theorem add_assoc (x y z : DZ8) : x + y + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => ?_
  apply mk_eq
  rw [Nat.add_assoc]
  congr 1
  rw [Z8.scalePow2_add_dist, Z8.scalePow2_add_dist, Z8.add_assoc]
  congr 1
  · rw [← Z8.scalePow2_add, Nat.add_comm c.2 b.2]
  · congr 1
    · rw [← Z8.scalePow2_add, ← Z8.scalePow2_add, Nat.add_comm c.2 a.2]
    · rw [← Z8.scalePow2_add]

theorem zero_add (x : DZ8) : 0 + x = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq
  change Z8.scalePow2 a.2 (Z8.scalePow2 a.2 0 + Z8.scalePow2 0 a.1) = Z8.scalePow2 (0 + a.2) a.1
  have h0 : Z8.scalePow2 a.2 0 = 0 := by rw [Z8.scalePow2, Z8.scaleInt_eq_mul, Z8.mul_zero]
  rw [Z8.scalePow2_zero, h0, Z8.zero_add, Nat.zero_add]

theorem add_zero (x : DZ8) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : DZ8) : x + -x = 0 := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq
  change Z8.scalePow2 0 (Z8.scalePow2 a.2 a.1 + Z8.scalePow2 a.2 (-a.1)) =
         Z8.scalePow2 (a.2 + a.2) 0
  rw [Z8.scalePow2_zero, Z8.scalePow2_neg, Z8.add_neg_cancel,
      Z8.scalePow2, Z8.scaleInt_eq_mul, Z8.mul_zero]

theorem neg_add_cancel (x : DZ8) : -x + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : DZ8) : x - y = x + -y := rfl

theorem neg_neg (x : DZ8) : -(-x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq; rw [Z8.neg_neg]

theorem neg_add (x y : DZ8) : -(x + y) = -x + -y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq
  rw [Z8.neg_add, Z8.scalePow2_neg, Z8.scalePow2_neg]

theorem neg_zero : -(0 : DZ8) = 0 := by
  apply mk_eq; change Z8.scalePow2 0 (-0) = Z8.scalePow2 0 0; rw [Z8.neg_zero]

theorem mul_comm (x y : DZ8) : x * y = y * x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq
  rw [Nat.add_comm a.2 b.2, Z8.mul_comm]

theorem mul_assoc (x y z : DZ8) : x * y * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => ?_
  apply mk_eq
  rw [Nat.add_assoc, Z8.mul_assoc]

theorem one_mul (x : DZ8) : 1 * x = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq
  change Z8.scalePow2 a.2 (1 * a.1) = Z8.scalePow2 (0 + a.2) a.1
  rw [Z8.one_mul, Nat.zero_add]

theorem mul_one (x : DZ8) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : DZ8) : 0 * x = 0 := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq
  change Z8.scalePow2 0 (0 * a.1) = Z8.scalePow2 (0 + a.2) 0
  rw [Z8.zero_mul, Z8.scalePow2_zero, Z8.scalePow2, Z8.scaleInt_eq_mul, Z8.mul_zero]

theorem mul_zero (x : DZ8) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : DZ8) : x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn₃ x y z fun a b c => ?_
  apply mk_eq
  change Z8.scalePow2 (a.2 + b.2 + (a.2 + c.2)) (a.1 * (Z8.scalePow2 c.2 b.1 + Z8.scalePow2 b.2 c.1)) =
         Z8.scalePow2 (a.2 + (b.2 + c.2)) (Z8.scalePow2 (a.2 + c.2) (a.1 * b.1) + Z8.scalePow2 (a.2 + b.2) (a.1 * c.1))
  rw [Z8.left_distrib, Z8.scalePow2_add_dist, Z8.scalePow2_add_dist]
  congr 1
  · rw [← Z8.scalePow2_mul_right, ← Z8.scalePow2_add, ← Z8.scalePow2_add]
    congr 1; omega
  · rw [← Z8.scalePow2_mul_right, ← Z8.scalePow2_add, ← Z8.scalePow2_add]
    congr 1; omega

theorem right_distrib (x y z : DZ8) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : DZ8) : (-x) * y = -(x * y) := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq; rw [Z8.neg_mul]

theorem mul_neg (x y : DZ8) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem conj_zero : conj 0 = 0 := by
  apply mk_eq; change Z8.scalePow2 0 (Z8.conj 0) = Z8.scalePow2 0 0; rw [Z8.conj_zero]
theorem conj_one : conj 1 = 1 := by
  apply mk_eq; change Z8.scalePow2 0 (Z8.conj 1) = Z8.scalePow2 0 1; rw [Z8.conj_one]
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  apply mk_eq; rw [Z8.conj_ofInt]
theorem conj_add (x y : DZ8) : conj (x + y) = conj x + conj y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq; rw [Z8.conj_add, Z8.scalePow2_conj, Z8.scalePow2_conj]
theorem conj_neg (x : DZ8) : conj (-x) = -conj x := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq; rw [Z8.conj_neg]
theorem conj_mul (x y : DZ8) : conj (x * y) = conj x * conj y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply mk_eq; rw [Z8.conj_mul]
theorem conj_conj (x : DZ8) : conj (conj x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply mk_eq; rw [Z8.conj_conj]

theorem pow_zero (x : DZ8) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : DZ8) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : DZ8) : x ^ (1 : Nat) = x := one_mul x

theorem pow_add (x : DZ8) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem conj_pow (x : DZ8) (n : Nat) : conj (x ^ n) = (conj x) ^ n := by
  induction n with
  | zero => exact conj_one
  | succ n ih => rw [pow_succ, pow_succ, conj_mul, ih]

theorem ofInt_zero : ofInt 0 = 0 := rfl
theorem ofInt_one : ofInt 1 = 1 := rfl
theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply mk_eq
  change Z8.scalePow2 (0 + 0) (Z8.ofInt (a + b)) =
         Z8.scalePow2 0 (Z8.scalePow2 0 (Z8.ofInt a) + Z8.scalePow2 0 (Z8.ofInt b))
  rw [Nat.add_zero, Z8.scalePow2_zero, Z8.scalePow2_zero, Z8.scalePow2_zero, Z8.scalePow2_zero,
      Z8.ofInt_add]
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply mk_eq
  change Z8.scalePow2 (0 + 0) (Z8.ofInt (a * b)) = Z8.scalePow2 0 (Z8.ofInt a * Z8.ofInt b)
  rw [Nat.add_zero, Z8.scalePow2_zero, Z8.scalePow2_zero, Z8.ofInt_mul]
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply mk_eq; rw [Z8.ofInt_neg]

theorem invSqrt2_mul_invSqrt2 : invSqrt2 * invSqrt2 = half := by
  apply mk_eq; decide

theorem half_pow (k : Nat) : half ^ k = mk Z8.one k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, half, mk_mul_mk]
    have h1 : Z8.one * Z8.one = Z8.one := by decide
    rw [h1]

theorem invSqrt2_pow_even (k : Nat) : invSqrt2 ^ (2 * k) = mk Z8.one k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih]
    rw [show invSqrt2 ^ (2 : Nat) = half from by
          rw [pow_succ, pow_one, invSqrt2_mul_invSqrt2]]
    rw [half, mk_mul_mk]
    have h1 : Z8.one * Z8.one = Z8.one := by decide
    rw [h1]

theorem invSqrt2_pow_odd (k : Nat) : invSqrt2 ^ (2 * k + 1) = mk Z8.sqrt2 (k + 1) := by
  rw [pow_succ, invSqrt2_pow_even, invSqrt2, mk_mul_mk]
  have h1 : Z8.one * Z8.sqrt2 = Z8.sqrt2 := by decide
  rw [h1]

theorem conj_invSqrt2 : conj invSqrt2 = invSqrt2 := by
  apply mk_eq; rw [Z8.conj_sqrt2]

theorem conj_half : conj half = half := by
  apply mk_eq; decide

theorem zeta8_mul_zeta8Inv : zeta8 * zeta8Inv = 1 := by
  apply mk_eq; decide

theorem conj_zeta8 : conj zeta8 = zeta8Inv := by
  apply mk_eq; rw [Z8.conj_zeta8]

theorem conj_zeta8Inv : conj zeta8Inv = zeta8 := by
  apply mk_eq; rw [Z8.conj_zeta8Inv]

theorem zeta8_eq : zeta8 = invSqrt2 * (1 + i) := by
  apply mk_eq; decide

theorem zeta8Inv_eq : zeta8Inv = invSqrt2 * (1 - i) := by
  apply mk_eq; decide

theorem i_mul_i : i * i = -1 := by
  apply mk_eq; decide

theorem conj_i : conj i = -i := by
  apply mk_eq; rw [Z8.conj_i]

/-- Sign factor (-1)^b in DZ8. -/
def sign (b : Bool) : DZ8 := if b then -1 else 1

theorem sign_false : sign false = 1 := rfl
theorem sign_true : sign true = -1 := rfl

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b
  · exact one_mul 1
  · rw [sign_true, neg_mul, mul_neg, neg_neg, one_mul]

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign, mul_one, mul_neg, neg_neg]

theorem conj_sign (b : Bool) : conj (sign b) = sign b := by
  cases b
  · exact conj_one
  · rw [sign_true, conj_neg, conj_one]

/-- Power of i: i^k in DZ8. -/
def iPow (k : Nat) : DZ8 :=
  match k % 4 with
  | 0 => 1
  | 1 => i
  | 2 => -1
  | _ => -i

theorem iPow_zero : iPow 0 = 1 := rfl
theorem iPow_one : iPow 1 = i := rfl
theorem iPow_two : iPow 2 = -1 := rfl
theorem iPow_three : iPow 3 = -i := rfl

theorem iPow_succ (k : Nat) : iPow (k + 1) = iPow k * i := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h' : (k + 1) % 4 = 1 := by omega
    simp [iPow, h, h', one_mul]
  · have h' : (k + 1) % 4 = 2 := by omega
    simp [iPow, h, h', i_mul_i]
  · have h' : (k + 1) % 4 = 3 := by omega
    simp [iPow, h, h', neg_mul, one_mul]
  · have h' : (k + 1) % 4 = 0 := by omega
    simp [iPow, h, h', neg_mul, i_mul_i, neg_neg]

theorem iPow_add (a b : Nat) : iPow (a + b) = iPow a * iPow b := by
  induction b with
  | zero => rw [Nat.add_zero, iPow_zero, mul_one]
  | succ b ih => rw [Nat.add_succ, iPow_succ, iPow_succ, ih, mul_assoc]

theorem conj_iPow (k : Nat) : conj (iPow k) = iPow k * sign (k % 2 == 1) := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hm : k % 2 = 0 := by omega
    simp [iPow, h, hm, conj_one, sign, mul_one]
  · have hm : k % 2 = 1 := by omega
    simp [iPow, h, hm, conj_i, sign, mul_neg, mul_one]
  · have hm : k % 2 = 0 := by omega
    simp [iPow, h, hm, conj_neg, conj_one, sign, mul_one]
  · have hm : k % 2 = 1 := by omega
    simp [iPow, h, hm, conj_neg, conj_i, sign, mul_neg, mul_one, neg_neg]

theorem iPow_mul_conj_iPow (k : Nat) : conj (iPow k) * iPow k = 1 := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simp [iPow, h, conj_one, one_mul]
  · simp [iPow, h, conj_i, neg_mul, i_mul_i, neg_neg]
  · simp [iPow, h, conj_neg, conj_one, neg_mul, mul_neg, neg_neg, one_mul]
  · simp [iPow, h, conj_neg, conj_i, neg_neg, mul_neg, i_mul_i]

theorem mk_eq_ofInt_mul_half_pow (m : Int) (k : Nat) :
    mk (Z8.ofInt m) k = ofInt m * half ^ k := by
  rw [half_pow, ofInt, ofZ8, mk_mul_mk, Nat.zero_add]
  have h1 : Z8.ofInt m * Z8.one = Z8.ofInt m := Z8.mul_one (Z8.ofInt m)
  rw [h1]

theorem ofInt_ne_zero {m : Int} (hm : m ≠ 0) : ofInt m ≠ 0 := by
  intro h
  have he := eq_of_mk_eq h
  simp only [Z8.scalePow2, Z8.scaleInt, Z8.ofInt, Z8.mk.injEq] at he
  omega

theorem one_ne_zero : (1 : DZ8) ≠ 0 := ofInt_ne_zero (by decide)

theorem two_ne_zero : ofInt 2 ≠ 0 := ofInt_ne_zero (by decide)

theorem neg_one_ne_one : (-1 : DZ8) ≠ 1 := by
  intro h
  have he := eq_of_mk_eq h
  change Z8.scalePow2 0 (-Z8.one) = Z8.scalePow2 0 Z8.one at he
  have hne : Z8.scalePow2 0 (-Z8.one) ≠ Z8.scalePow2 0 Z8.one := by decide
  exact hne he

theorem eq_zero_of_mul_two_eq_zero {x : DZ8} (h : ofInt 2 * x = 0) : x = 0 := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  have he := eq_of_mk_eq h
  apply mk_eq
  cases a with
  | mk z k =>
    cases z with
    | mk c0 c1 c2 c3 =>
      change Z8.scalePow2 0 (Z8.ofInt 2 * ⟨c0, c1, c2, c3⟩) = Z8.scalePow2 (0 + k) 0 at he
      change Z8.scalePow2 0 ⟨c0, c1, c2, c3⟩ = Z8.scalePow2 k 0
      rw [Z8.scalePow2_zero, Z8.scalePow2, Z8.scaleInt_eq_mul, Z8.mul_zero] at he ⊢
      simp only [Z8.mul_def, Z8.mul, Z8.ofInt, Z8.zero_def, Z8.zero, Z8.mk.injEq] at he ⊢
      obtain ⟨h0, h1, h2, h3⟩ := he
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem i_ne_zero : i ≠ 0 := by
  intro h
  have he := eq_of_mk_eq h
  change Z8.scalePow2 0 Z8.i = Z8.scalePow2 0 0 at he
  have hne : Z8.scalePow2 0 Z8.i ≠ Z8.scalePow2 0 0 := by decide
  exact hne he

/-! ## 3. Rational-Part Reduced Denominator Predicate -/

/-- True iff the rational component c0 / 2^e of z lies in (1 / 2^k) * Z,
    i.e., its reduced denominator divides 2^k. -/
def RatDenomDivPow2 (k : Nat) (z : DZ8) : Prop :=
  Quotient.liftOn z
    (fun p => ∃ m : Int, p.1.c0 * (2 : Int) ^ k = m * (2 : Int) ^ p.2)
    (by
      intro a b h
      have h' : Z8.scalePow2 b.2 a.1 = Z8.scalePow2 a.2 b.1 := h
      have hc0 : (2 : Int) ^ b.2 * a.1.c0 = (2 : Int) ^ a.2 * b.1.c0 := by
        have := congrArg Z8.c0 h'
        simpa [Z8.scalePow2, Z8.scaleInt] using this
      apply propext
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Int.eq_of_mul_eq_mul_left (Z8.int_pow2_ne_zero a.2)
        calc
          (2 : Int) ^ a.2 * (b.1.c0 * (2 : Int) ^ k)
              = ((2 : Int) ^ a.2 * b.1.c0) * (2 : Int) ^ k := by grind
          _   = ((2 : Int) ^ b.2 * a.1.c0) * (2 : Int) ^ k := by rw [hc0]
          _   = (2 : Int) ^ b.2 * (a.1.c0 * (2 : Int) ^ k) := by grind
          _   = (2 : Int) ^ b.2 * (m * (2 : Int) ^ a.2) := by rw [hm]
          _   = (2 : Int) ^ a.2 * (m * (2 : Int) ^ b.2) := by grind
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Int.eq_of_mul_eq_mul_left (Z8.int_pow2_ne_zero b.2)
        calc
          (2 : Int) ^ b.2 * (a.1.c0 * (2 : Int) ^ k)
              = ((2 : Int) ^ b.2 * a.1.c0) * (2 : Int) ^ k := by grind
          _   = ((2 : Int) ^ a.2 * b.1.c0) * (2 : Int) ^ k := by rw [hc0]
          _   = (2 : Int) ^ a.2 * (b.1.c0 * (2 : Int) ^ k) := by grind
          _   = (2 : Int) ^ a.2 * (m * (2 : Int) ^ b.2) := by rw [hm]
          _   = (2 : Int) ^ b.2 * (m * (2 : Int) ^ a.2) := by grind)

theorem ratDenomDivPow2_mk (k : Nat) (x : Z8) (e : Nat) :
    RatDenomDivPow2 k (mk x e) ↔ ∃ m : Int, x.c0 * (2 : Int) ^ k = m * (2 : Int) ^ e :=
  Iff.rfl

theorem ratDenomDivPow2_zero (k : Nat) : RatDenomDivPow2 k 0 := by
  exact ⟨0, by simp [Z8.ofInt]⟩

theorem ratDenomDivPow2_neg {k : Nat} {x : DZ8} (hx : RatDenomDivPow2 k x) :
    RatDenomDivPow2 k (-x) := by
  refine Quotient.inductionOn x (fun a hx => ?_) hx
  rcases hx with ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  change (-a.1.c0) * (2 : Int) ^ k = (-m) * (2 : Int) ^ a.2
  rw [Int.neg_mul, Int.neg_mul, hm]

theorem ratDenomDivPow2_sign_iff (k : Nat) (b : Bool) (x : DZ8) :
    RatDenomDivPow2 k (sign b * x) ↔ RatDenomDivPow2 k x := by
  cases b
  · rw [sign_false, one_mul]
  · rw [sign_true, neg_mul, one_mul]
    constructor
    · intro h; simpa [neg_neg] using ratDenomDivPow2_neg h
    · exact ratDenomDivPow2_neg

theorem ratDenomDivPow2_add {k : Nat} {x y : DZ8}
    (hx : RatDenomDivPow2 k x) (hy : RatDenomDivPow2 k y) :
    RatDenomDivPow2 k (x + y) := by
  refine Quotient.inductionOn₂ x y (fun a b hx hy => ?_) hx hy
  rcases hx with ⟨mx, hmx⟩
  rcases hy with ⟨my, hmy⟩
  refine ⟨mx + my, ?_⟩
  change ((2 : Int) ^ b.2 * a.1.c0 + (2 : Int) ^ a.2 * b.1.c0) * (2 : Int) ^ k =
         (mx + my) * (2 : Int) ^ (a.2 + b.2)
  rw [Int.add_mul, Int.add_mul, Int.pow_add]
  have h1 : (2 : Int) ^ b.2 * a.1.c0 * (2 : Int) ^ k = mx * ((2 : Int) ^ a.2 * (2 : Int) ^ b.2) := by
    calc
      (2 : Int) ^ b.2 * a.1.c0 * (2 : Int) ^ k
          = (2 : Int) ^ b.2 * (a.1.c0 * (2 : Int) ^ k) := by grind
      _   = (2 : Int) ^ b.2 * (mx * (2 : Int) ^ a.2) := by rw [hmx]
      _   = mx * ((2 : Int) ^ a.2 * (2 : Int) ^ b.2) := by grind
  have h2 : (2 : Int) ^ a.2 * b.1.c0 * (2 : Int) ^ k = my * ((2 : Int) ^ a.2 * (2 : Int) ^ b.2) := by
    calc
      (2 : Int) ^ a.2 * b.1.c0 * (2 : Int) ^ k
          = (2 : Int) ^ a.2 * (b.1.c0 * (2 : Int) ^ k) := by grind
      _   = (2 : Int) ^ a.2 * (my * (2 : Int) ^ b.2) := by rw [hmy]
      _   = my * ((2 : Int) ^ a.2 * (2 : Int) ^ b.2) := by grind
  rw [h1, h2]

theorem ratDenomDivPow2_ofInt_mul_invSqrt2_odd (k : Nat) (z : Int) (j : Nat) :
    RatDenomDivPow2 k (ofInt z * invSqrt2 ^ (2 * j + 1)) := by
  rw [invSqrt2_pow_odd, ofInt, ofZ8, mk_mul_mk, Nat.zero_add, ratDenomDivPow2_mk]
  refine ⟨0, ?_⟩
  have hc0 : (Z8.ofInt z * Z8.sqrt2).c0 = 0 := by
    simp only [Z8.mul_def, Z8.mul, Z8.ofInt, Z8.sqrt2]; omega
  rw [hc0]; simp

theorem ratDenomDivPow2_ofInt_mul_invSqrt2_even {k j : Nat} (hle : j ≤ k) (z : Int) :
    RatDenomDivPow2 k (ofInt z * invSqrt2 ^ (2 * j)) := by
  rw [invSqrt2_pow_even, ofInt, ofZ8, mk_mul_mk, Nat.zero_add]
  have h1 : Z8.ofInt z * Z8.one = Z8.ofInt z := Z8.mul_one (Z8.ofInt z)
  rw [h1, ratDenomDivPow2_mk]
  refine ⟨z * (2 : Int) ^ (k - j), ?_⟩
  change z * (2 : Int) ^ k = z * (2 : Int) ^ (k - j) * (2 : Int) ^ j
  rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel hle]

theorem ratDenomDivPow2_ofInt_mul_invSqrt2_small {d a : Nat} (hd : 1 ≤ d) (hlt : a < 2 * d)
    (z : Int) : RatDenomDivPow2 (d - 1) (ofInt z * invSqrt2 ^ a) := by
  by_cases hpar : a % 2 = 0
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha]
    exact ratDenomDivPow2_ofInt_mul_invSqrt2_even (by omega) z
  · have ha : a = 2 * (a / 2) + 1 := by omega
    rw [ha]
    exact ratDenomDivPow2_ofInt_mul_invSqrt2_odd (d - 1) z (a / 2)

/-- True iff the rational part of z has reduced denominator at least 2^d (for d ≥ 1),
    equivalently its rational part does not lie in (1 / 2^(d-1)) * Z. -/
def DenomGePow2 (d : Nat) (z : DZ8) : Prop :=
  1 ≤ d ∧ ¬ RatDenomDivPow2 (d - 1) z

theorem not_denomGe_zero (d : Nat) : ¬ DenomGePow2 d 0 := by
  intro ⟨_, h⟩
  exact h (ratDenomDivPow2_zero (d - 1))

theorem denomGe_add {d : Nat} {x y : DZ8} (h : DenomGePow2 d (x + y)) :
    DenomGePow2 d x ∨ DenomGePow2 d y := by
  obtain ⟨hd, hnot⟩ := h
  by_cases hx : RatDenomDivPow2 (d - 1) x
  · by_cases hy : RatDenomDivPow2 (d - 1) y
    · exact False.elim (hnot (ratDenomDivPow2_add hx hy))
    · exact Or.inr ⟨hd, hy⟩
  · exact Or.inl ⟨hd, hx⟩

theorem denomGe_sign_iff (d : Nat) (b : Bool) (x : DZ8) :
    DenomGePow2 d (sign b * x) ↔ DenomGePow2 d x := by
  simp only [DenomGePow2, ratDenomDivPow2_sign_iff]

theorem denomGe_neg_iff (d : Nat) (x : DZ8) :
    DenomGePow2 d (-x) ↔ DenomGePow2 d x := by
  have := denomGe_sign_iff d true x
  simpa [sign, neg_mul, one_mul] using this

theorem denomGe_ne_zero {d : Nat} {x : DZ8} (h : DenomGePow2 d x) : x ≠ 0 := by
  intro hx; rw [hx] at h; exact not_denomGe_zero d h

theorem denomGe_odd_div_pow2 {d : Nat} (hd : 1 ≤ d) {m : Int} (hodd : m % 2 ≠ 0) :
    DenomGePow2 d (mk (Z8.ofInt m) d) := by
  refine ⟨hd, ?_⟩
  rw [ratDenomDivPow2_mk]
  rintro ⟨q, hq⟩
  change m * (2 : Int) ^ (d - 1) = q * (2 : Int) ^ d at hq
  have hd_eq : (2 : Int) ^ d = (2 : Int) ^ (d - 1) * 2 := by
    conv => lhs; rw [show d = (d - 1) + 1 by omega, Int.pow_succ]
  rw [hd_eq] at hq
  have hmul : (2 : Int) ^ (d - 1) * m = (2 : Int) ^ (d - 1) * (q * 2) := by
    calc
      (2 : Int) ^ (d - 1) * m = m * (2 : Int) ^ (d - 1) := Int.mul_comm _ _
      _ = q * ((2 : Int) ^ (d - 1) * 2) := hq
      _ = (2 : Int) ^ (d - 1) * (q * 2) := by grind
  have hm : m = q * 2 := Int.eq_of_mul_eq_mul_left (Z8.int_pow2_ne_zero (d - 1)) hmul
  omega

end DZ8

/-! ## 4. Finite Sums Over Natural-Number Ranges -/

/-- Sum f(0) + f(1) + ... + f(N - 1) in DZ8. -/
def sumRange : Nat → (Nat → DZ8) → DZ8
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → DZ8) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat → DZ8) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → DZ8}
    (h : ∀ x, x < n → f x = g x) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ,
        ih (fun x hx => h x (Nat.lt_succ_of_lt hx)),
        h n (Nat.lt_succ_self n)]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => (0 : DZ8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, ih, DZ8.add_zero]

theorem sumRange_add (n : Nat) (f g : Nat → DZ8) :
    sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, sumRange_zero, DZ8.add_zero]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    rw [DZ8.add_assoc, DZ8.add_assoc]
    congr 1
    rw [← DZ8.add_assoc (sumRange n g), DZ8.add_comm (sumRange n g) (f n), DZ8.add_assoc]

theorem sumRange_neg (n : Nat) (f : Nat → DZ8) :
    sumRange n (fun x => -f x) = -sumRange n f := by
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, DZ8.neg_zero]
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, DZ8.neg_add]

theorem sumRange_mul_left (n : Nat) (c : DZ8) (f : Nat → DZ8) :
    sumRange n (fun x => c * f x) = c * sumRange n f := by
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, DZ8.mul_zero]
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, DZ8.left_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → DZ8) (c : DZ8) :
    sumRange n (fun x => f x * c) = sumRange n f * c := by
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, DZ8.zero_mul]
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, DZ8.right_distrib]

theorem sumRange_conj (n : Nat) (f : Nat → DZ8) :
    DZ8.conj (sumRange n f) = sumRange n (fun x => DZ8.conj (f x)) := by
  induction n with
  | zero => exact DZ8.conj_zero
  | succ n ih => rw [sumRange_succ, sumRange_succ, DZ8.conj_add, ih]

theorem sumRange_append (m n : Nat) (f : Nat → DZ8) :
    sumRange (m + n) f = sumRange m f + sumRange n (fun x => f (m + x)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRange_zero, DZ8.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, sumRange_succ, sumRange_succ, ih, DZ8.add_assoc]

theorem sumRange_two_mul (m : Nat) (f : Nat → DZ8) :
    sumRange (2 * m) f = sumRange m (fun x => f x + f (x + m)) := by
  rw [Nat.two_mul, sumRange_append, sumRange_add]
  congr 1
  exact sumRange_congr (fun x _ => by rw [Nat.add_comm])

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → DZ8) :
    sumRange m (fun x => sumRange n (fun y => f x y)) =
    sumRange n (fun y => sumRange m (fun x => f x y)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    symm
    exact sumRange_zero_fn n
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    exact sumRange_congr (fun y _ => (sumRange_succ m (fun x => f x y)).symm)

theorem sumRange_single {n k : Nat} (hk : k < n) (f : Nat → DZ8)
    (hz : ∀ x, x < n → x ≠ k → f x = 0) :
    sumRange n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumRange k f = 0 := by
        rw [sumRange_congr (fun x hx => hz x (Nat.lt_succ_of_lt hx) (by omega))]
        exact sumRange_zero_fn k
      rw [h0, DZ8.zero_add]
    · have hklt : k < n := by omega
      have hfn : f n = 0 := hz n (Nat.lt_succ_self n) (by omega)
      rw [hfn, DZ8.add_zero]
      exact ih hklt (fun x hx hxk => hz x (Nat.lt_succ_of_lt hx) hxk)

theorem sumRange_const (n : Nat) (c : DZ8) :
    sumRange n (fun _ => c) = DZ8.ofInt n * c := by
  induction n with
  | zero => simp [sumRange_zero, DZ8.ofInt_zero, DZ8.zero_mul]
  | succ n ih =>
    rw [sumRange_succ, ih, show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega,
        DZ8.ofInt_add, DZ8.ofInt_one, DZ8.right_distrib, DZ8.one_mul]

/-- Bit test of y + 2^q when y < 2^q. -/
theorem testBit_add_two_pow_of_lt {q y : Nat} (hy : y < 2 ^ q) (i : Nat) :
    (y + 2 ^ q).testBit i = if i = q then true else y.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i = q
  · subst hi
    simp only [↓reduceIte]
    have hdiv : (y + 2 ^ i) / 2 ^ i = 1 := by
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rw [Nat.add_div_right y hpos, Nat.div_eq_of_lt hy]
    simp [hdiv]
  · simp only [hi, ↓reduceIte]
    by_cases hlt : i < q
    · have hpow : 2 ^ q = 2 ^ (q - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      have heven : 2 ^ (q - i) % 2 = 0 := by
        have hpos : 1 ≤ q - i := by omega
        rw [show q - i = (q - i - 1) + 1 by omega, Nat.pow_succ]
        omega
      have hdiv : (y + 2 ^ q) / 2 ^ i = y / 2 ^ i + 2 ^ (q - i) := by
        rw [hpow, Nat.add_mul_div_right y _ (Nat.pow_pos (by decide))]
      rw [hdiv]
      have hmod : (y / 2 ^ i + 2 ^ (q - i)) % 2 = (y / 2 ^ i) % 2 := by omega
      simp [hmod]
    · have hgt : q + 1 ≤ i := by omega
      have hpow : 2 ^ (q + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
      have hsum_lt : y + 2 ^ q < 2 ^ i := by
        have : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by rw [Nat.pow_succ]; omega
        omega
      have hy_lt : y < 2 ^ i := by omega
      rw [Nat.div_eq_of_lt hsum_lt, Nat.div_eq_of_lt hy_lt]

theorem xor_lt_pow2 {q x a : Nat} (hx : x < 2 ^ q) (ha : a < 2 ^ q) : x ^^^ a < 2 ^ q :=
  Nat.xor_lt_two_pow hx ha

theorem xor_add_pow2_lt {q x a : Nat} (hx : x < 2 ^ q) (ha : a < 2 ^ q) :
    (x + 2 ^ q) ^^^ a = (x ^^^ a) + 2 ^ q := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxa : x ^^^ a < 2 ^ q := xor_lt_pow2 hx ha
  rw [Nat.testBit_xor, testBit_add_two_pow_of_lt hx, testBit_add_two_pow_of_lt hxa,
      Nat.testBit_xor]
  by_cases hi : i = q
  · subst hi
    have haq : a.testBit i = false := Nat.testBit_lt_two_pow ha
    simp [haq]
  · simp [hi]

theorem xor_add_pow2_both {q x a : Nat} (hx : x < 2 ^ q) (ha : a < 2 ^ q) :
    (x + 2 ^ q) ^^^ (a + 2 ^ q) = x ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_add_two_pow_of_lt hx, testBit_add_two_pow_of_lt ha,
      Nat.testBit_xor]
  by_cases hi : i = q
  · subst hi
    have hxq : x.testBit i = false := Nat.testBit_lt_two_pow hx
    have haq : a.testBit i = false := Nat.testBit_lt_two_pow ha
    simp [hxq, haq]
  · simp [hi]

theorem sumRange_xor_perm {q a : Nat} (ha : a < 2 ^ q) (f : Nat → DZ8) :
    sumRange (2 ^ q) (fun x => f (x ^^^ a)) = sumRange (2 ^ q) f := by
  induction q generalizing a f with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [sumRange]
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_comm, sumRange_two_mul, sumRange_two_mul]
    by_cases hal : a < 2 ^ q
    · have hstep : sumRange (2 ^ q) (fun x => f (x ^^^ a) + f ((x + 2 ^ q) ^^^ a)) =
          sumRange (2 ^ q) (fun x => f (x ^^^ a)) +
          sumRange (2 ^ q) (fun x => f ((x ^^^ a) + 2 ^ q)) := by
        rw [← sumRange_add]
        exact sumRange_congr (fun x hx => by rw [xor_add_pow2_lt hx hal])
      rw [hstep, ih hal f, ih hal (fun x => f (x + 2 ^ q)), ← sumRange_add]
    · have ha' : a - 2 ^ q < 2 ^ q := by omega
      have ha_eq : a = (a - 2 ^ q) + 2 ^ q := by omega
      have hstep : sumRange (2 ^ q) (fun x => f (x ^^^ a) + f ((x + 2 ^ q) ^^^ a)) =
          sumRange (2 ^ q) (fun x => f ((x ^^^ (a - 2 ^ q)) + 2 ^ q)) +
          sumRange (2 ^ q) (fun x => f (x ^^^ (a - 2 ^ q))) := by
        rw [← sumRange_add]
        refine sumRange_congr (fun x hx => ?_)
        conv => lhs; rw [ha_eq]
        rw [Nat.xor_comm x ((a - 2 ^ q) + 2 ^ q), xor_add_pow2_lt ha' hx,
            Nat.xor_comm (a - 2 ^ q) x, xor_add_pow2_both hx ha']
      rw [hstep, ih ha' (fun x => f (x + 2 ^ q)), ih ha' f, DZ8.add_comm, ← sumRange_add]

theorem sumRange_xor_neg {q a : Nat} (ha : a < 2 ^ q) (f : Nat → DZ8)
    (hneg : ∀ x, x < 2 ^ q → f (x ^^^ a) = -f x) :
    sumRange (2 ^ q) f = 0 := by
  have h1 : sumRange (2 ^ q) f = sumRange (2 ^ q) (fun x => f (x ^^^ a)) :=
    (sumRange_xor_perm ha f).symm
  have h2 : sumRange (2 ^ q) (fun x => f (x ^^^ a)) = -sumRange (2 ^ q) f := by
    rw [sumRange_congr hneg, sumRange_neg]
  have h3 : DZ8.ofInt 2 * sumRange (2 ^ q) f = 0 := by
    have h2eq : DZ8.ofInt 2 = 1 + 1 := by
      rw [show (2 : Int) = 1 + 1 by decide, DZ8.ofInt_add, DZ8.ofInt_one]
    rw [h2eq, DZ8.right_distrib, DZ8.one_mul]
    conv => lhs; arg 2; rw [h1, h2]
    exact DZ8.add_neg_cancel _
  exact DZ8.eq_zero_of_mul_two_eq_zero h3

theorem sumRange_mul (m n : Nat) (f : Nat → DZ8) :
    sumRange (m * n) f = sumRange m (fun i => sumRange n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [sumRange_zero]
  | succ m ih =>
    rw [Nat.succ_mul, sumRange_append, ih, sumRange_succ]

end Paper2Bounds
