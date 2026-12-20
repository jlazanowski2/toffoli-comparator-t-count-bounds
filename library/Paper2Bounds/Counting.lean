/- Paper 2. The abstract counting argument over natural numbers.
   No imports outside the Lean prelude.
   B is the normalizer, r remaining gates, t the maximum number of C choices,
   h the dimension deficit, L the sum of the eligible leaf counts.
   Relaxations: leaf counts can overlap, and the parity restriction is dropped.
   The map from a quantum circuit to this tree is proved in Paper2Bounds.ScheduleTree
   and connected end-to-end in Paper2Bounds.MainTheorems.

   Lines 12-222 below are verbatim from Astra's paper2-check/Counting.lean
   (omitting only the trailing #print axioms, which live in Paper2Bounds/AxiomAudit.lean). -/

namespace Counting

inductive Tree (B : Nat) : Nat → Nat → Nat → Nat → Prop
  | empty {r t h} : Tree B r t h 0
  | leaf {t h L} (fits : L * 2^h ≤ B) : Tree B 0 t h L
  | stay {r t h L} (A : Tree B r t h L) : Tree B (r+1) t h L
  | grow {r t h L} (A : Tree B r t h L) : Tree B (r+1) t (h+1) L
  | onlyC {r t h L} (C : Tree B r t h L) : Tree B (r+1) (t+1) h L
  | split {r t h x y} (A : Tree B r (t+1) h x) (C : Tree B r t (h+1) y) :
      Tree B (r+1) (t+1) h (x+y)

-- Integer form of the potential estimate at lambda = 9/8.
theorem capacity {B r t h L : Nat} (p : Tree B r t h L) :
    L * 8^r * 9^(t+h) ≤ B * 9^r * 8^(2*t+h) := by
  induction p with
  | empty => simp
  | @leaf t h L fits =>
    have ht := Nat.pow_le_pow_left (show 9 ≤ 8^2 by decide) t
    have hh := Nat.pow_le_pow_left (show 9 ≤ 2*8 by decide) h
    rw [Nat.mul_pow] at hh
    rw [Nat.pow_add, Nat.pow_add 8, Nat.pow_mul 8 2]
    simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left L (Nat.mul_le_mul ht hh))
      (by
        calc
          _ = L * 2^h * ((8^2)^t * 8^h) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ fits)
  | @stay r t h L _ ih =>
    rw [Nat.pow_succ, Nat.pow_succ 9 r]
    calc
      _ = (L * 8^r * 9^(t+h)) * 8 := by ac_rfl
      _ ≤ (B * 9^r * 8^(2*t+h)) * 9 := Nat.mul_le_mul ih (by decide)
      _ = _ := by ac_rfl
  | @grow r t h L _ ih =>
    rw [← Nat.add_assoc t h, ← Nat.add_assoc (2*t) h]
    simp only [Nat.pow_succ]
    calc
      _ = (L * 8^r * 9^(t+h)) * (8*9) := by ac_rfl
      _ ≤ (B * 9^r * 8^(2*t+h)) * (8*9) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl
  | @onlyC r t h L _ ih =>
    rw [show t+1+h = t+h+1 by omega, show 2*(t+1)+h = 2*t+h+2 by omega,
        Nat.pow_add 8 (2*t+h) 2]
    simp only [Nat.pow_succ 8 r, Nat.pow_succ 9 (t+h), Nat.pow_succ 9 r]
    calc
      _ = (L * 8^r * 9^(t+h)) * (8*9) := by ac_rfl
      _ ≤ (B * 9^r * 8^(2*t+h)) * (8^2*9) := Nat.mul_le_mul ih (by decide)
      _ = _ := by ac_rfl
  | @split r t h x y _ _ ax cy =>
    rw [show t+(h+1) = t+1+h by omega, ← Nat.add_assoc (2*t) h] at cy
    have ay := Nat.mul_le_mul_right 8 ax
    have by' := Nat.mul_le_mul_right 8 cy
    rw [show 2*(t+1)+h = (2*t+h+1)+1 by omega] at ay ⊢
    rw [Nat.pow_succ 8 (2*t+h+1)] at ay ⊢
    rw [Nat.pow_succ 8 r, Nat.pow_succ 9 r]
    calc
      _ = (x * 8^r * 9^(t+1+h)) * 8 + (y * 8^r * 9^(t+1+h)) * 8 := by
          rw [Nat.add_mul, Nat.add_mul]
          congr 1 <;> ac_rfl
      _ ≤ _ := Nat.add_le_add ay by'
      _ = _ := by grind

theorem root {B d t L : Nat} (p : Tree B (2*d+t) t 0 L) :
    L * 8^(2*d) ≤ B * (9^(2*d) * 8^t) := by
  have h := capacity p
  simp only [Nat.add_zero, Nat.pow_add, Nat.two_mul t] at h
  apply Nat.le_of_mul_le_mul_right (c := 8^t * 9^t)
  · calc
      _ = L * (8^(2*d) * 8^t) * 9^t := by ac_rfl
      _ ≤ _ := h
      _ = _ := by ac_rfl
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

set_option exponentiation.threshold 400 in
theorem coeff : 9^100 < (2:Nat)^317 := by decide

set_option exponentiation.threshold 400 in
theorem leading {B d t L : Nat} (p : Tree B (2*d+t) t 0 L)
    (many : B * 2^d < L) : 111*d < 50*(2*d+t) := by
  have low := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right many
      (show 0 < 8^(2*d) from Nat.pow_pos (by decide))) (root p)
  rw [Nat.mul_assoc] at low
  have core := Nat.lt_of_mul_lt_mul_left low
  have lt : (2^d * 8^(2*d))^50 < (9^(2*d) * 8^t)^50 :=
    Nat.pow_lt_pow_left core (by decide)
  have lhs : (2^d * 8^(2*d))^50 = (2:Nat)^(350*d) := by
    rw [show 8 = 2^3 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    congr 1
    omega
  have rhs : (9^(2*d) * 8^t)^50 ≤ (2:Nat)^(317*d+150*t) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, show 2*d*50 = 100*d by omega, Nat.pow_mul 9 100,
        Nat.pow_add, Nat.pow_mul 2 317, show 8 = 2^3 by decide,
        ← Nat.pow_mul 2 3 t, ← Nat.pow_mul 2 (3*t) 50, show 3*t*50 = 150*t by omega]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt coeff) d)
  rw [lhs] at lt
  have cmp := Nat.lt_of_lt_of_le lt rhs
  by_cases h : 350*d ≤ 317*d+150*t
  · have hn : 350*d ≠ 317*d+150*t := by
      intro e
      rw [e] at cmp
      exact Nat.lt_irrefl _ cmp
    omega
  · have ge := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_ge h)
    exact False.elim (Nat.not_le_of_lt cmp ge)

-- Finite capacity in units of 2^(-t-h). A split preserves that unit
-- in both children. A forced C or a drop in h changes it by two.
def branch (g : Nat → Nat → Nat) (t h : Nat) : Nat :=
  let both := match t with
    | 0 => g t h
    | u+1 => max (g t h + g u (h+1)) (2*g u h)
  match h with
  | 0 => both
  | i+1 => max (2*g t i) both

def dp : Nat → Nat → Nat → Nat
  | 0, t, _ => 2^t
  | r+1, t, h => branch (dp r) t h

private theorem stay_le (r t h : Nat) : dp r t h ≤ dp (r+1) t h := by
  cases h <;> cases t <;> rw [dp] <;> simp only [branch] <;> omega

private theorem grow_le (r t h : Nat) : 2*dp r t h ≤ dp (r+1) t (h+1) := by
  rw [dp]
  exact Nat.le_max_left _ _

private theorem onlyC_le (r t h : Nat) : 2*dp r t h ≤ dp (r+1) (t+1) h := by
  cases h <;> rw [dp] <;> simp only [branch] <;> omega

private theorem split_le (r t h : Nat) :
    dp r (t+1) h + dp r t (h+1) ≤ dp (r+1) (t+1) h := by
  cases h <;> rw [dp] <;> simp only [branch] <;> omega

theorem finiteCapacity {B r t h L : Nat} (p : Tree B r t h L) :
    L * 2^(t+h) ≤ B * dp r t h := by
  induction p with
  | empty => simp
  | @leaf t h L fits =>
    rw [dp, Nat.add_comm t h, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ fits
  | @stay r t h L _ ih =>
    exact Nat.le_trans ih (Nat.mul_le_mul_left B (stay_le r t h))
  | @grow r t h L _ ih =>
    rw [← Nat.add_assoc t h, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right 2 ih)
    rw [Nat.mul_assoc, Nat.mul_comm (dp r t h) 2]
    exact Nat.mul_le_mul_left B (grow_le r t h)
  | @onlyC r t h L _ ih =>
    rw [show t+1+h = t+h+1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right 2 ih)
    rw [Nat.mul_assoc, Nat.mul_comm (dp r t h) 2]
    exact Nat.mul_le_mul_left B (onlyC_le r t h)
  | @split r t h x y _ _ ax cy =>
    rw [show t+(h+1) = t+1+h by omega] at cy
    rw [Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add ax cy)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left B (split_le r t h)

-- Padding a tree with forced C choices is legal in this relaxed model.
theorem pad {B r t h L u : Nat} (p : Tree B (r+t) t h L) (le : t ≤ u) :
    Tree B (r+u) u h L := by
  induction le with
  | refl => exact p
  | step _ ih => exact Tree.onlyC ih

-- n=d+2. The only interface to the physics is the following hypothesis.
-- B = 2^q, s = T count, and L bounds the count covered by eligible leaves.
def Covers (d s : Nat) : Prop :=
  ∃ B L t : Nat, 0 < B ∧ s = 2*d+t ∧ Tree B s t 0 L ∧ B * (2^(d+2)-1) ≤ 2*L

theorem toffoliLinear {d s : Nat} (p : Covers d s) : 111*d < 50*s := by
  obtain ⟨B,L,t,pos,rfl,tr,cover⟩ := p
  have h : 2*2^d < 2^(d+2) - 1 := by
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    rw [Nat.pow_add, show 2^2 = 4 by decide]
    omega
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h pos) cover
  rw [Nat.mul_left_comm B 2 (2^d)] at hh
  exact leading tr (Nat.lt_of_mul_lt_mul_left hh)

theorem exclude {d s : Nat} (p : Covers d s) (u : Nat)
    (small : 2 * dp (2*d+u) u 0 < (2^(d+2)-1) * 2^u) : 2*d+u < s := by
  obtain ⟨B,L,t,pos,rfl,tr,cover⟩ := p
  by_cases h : t ≤ u
  · have fit := finiteCapacity (pad tr h)
    rw [Nat.add_zero] at fit
    have bad : B * ((2^(d+2)-1) * 2^u) ≤ B * (2 * dp (2*d+u) u 0) := by
      calc
        _ = B * (2^(d+2)-1) * 2^u := by ac_rfl
        _ ≤ 2*L * 2^u := Nat.mul_le_mul_right _ cover
        _ = 2 * (L * 2^u) := by ac_rfl
        _ ≤ 2 * (B * dp (2*d+u) u 0) := Nat.mul_le_mul_left _ fit
        _ = _ := by ac_rfl
    exact False.elim (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left small pos) bad)
  · omega

theorem eight {s : Nat} (p : Covers 6 s) : 15 ≤ s :=
  exclude p 2 (by decide +kernel)
theorem sixteen {s : Nat} (p : Covers 14 s) : 33 ≤ s :=
  exclude p 4 (by decide +kernel)
theorem thirtyTwo {s : Nat} (p : Covers 30 s) : 68 ≤ s :=
  exclude p 7 (by decide +kernel)
theorem sixtyFour {s : Nat} (p : Covers 62 s) : 139 ≤ s :=
  exclude p 14 (by decide +kernel)

end Counting
