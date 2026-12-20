/- Binary symplectic vector space F_2^(2q), Pauli labels, isotropic subspaces,
   linear independence via span.Nodup, the character-sum proof that every
   linearly independent isotropic subspace has dimension ≤ q, and exact
   symplectic slicing lemmas for affine containers a + span B.
   Zero imports outside the Lean 4.36.0 prelude. -/

import Paper2Bounds.DyadicZ8

namespace Paper2Bounds

/-! ## 0. Small Core-Prelude Helpers for Nodup and Int -/

theorem nodup_singleton {α : Type} (a : α) : [a].Nodup :=
  List.pairwise_singleton _ _

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : Function.Injective f)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj heq)) h

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this

/-! ## 1. Bitwise Popcount and Mod-2 Dot Product -/

/-- Number of 1-bits of x in positions 0 .. k-1. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => popcount k x + if x.testBit k then 1 else 0

/-- Parity (mod 2) of the low k bits of x. -/
def parity : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => parity k x ^^ x.testBit k

theorem parity_zero_val (k : Nat) : parity k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [parity, ih]

theorem popcount_zero_val (k : Nat) : popcount k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popcount, ih]

theorem parity_eq_popcount_mod2 (k x : Nat) : parity k x = (popcount k x % 2 == 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parity, popcount, ih]
    cases hx : x.testBit k
    · simp
    · simp only [↓reduceIte]
      have h : popcount k x % 2 = 0 ∨ popcount k x % 2 = 1 := by omega
      rcases h with h | h <;> simp [h, Nat.add_mod]

theorem parity_xor (k x y : Nat) : parity k (x ^^^ y) = (parity k x ^^ parity k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parity, Nat.testBit_xor, ih]
    cases parity k x <;> cases parity k y <;> cases x.testBit k <;> cases y.testBit k <;> rfl

theorem parity_and_xor_left (k a b c : Nat) :
    parity k ((a ^^^ b) &&& c) = (parity k (a &&& c) ^^ parity k (b &&& c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parity, Nat.testBit_and, Nat.testBit_xor, ih]
    cases parity k (a &&& c) <;> cases parity k (b &&& c) <;>
      cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> rfl

theorem parity_and_xor_right (k a b c : Nat) :
    parity k (a &&& (b ^^^ c)) = (parity k (a &&& b) ^^ parity k (a &&& c)) := by
  rw [Nat.and_comm, parity_and_xor_left, Nat.and_comm b a, Nat.and_comm c a]

theorem parity_and_two_pow {k j : Nat} (hj : j < k) (a : Nat) :
    parity k (a &&& 2 ^ j) = a.testBit j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [parity, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hjk : j = k
    · subst hjk
      have h0 : parity j (a &&& 2 ^ j) = false := by
        clear ih
        have hlt : ∀ m, m ≤ j → parity m (a &&& 2 ^ j) = false := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [parity, Nat.testBit_and, Nat.testBit_two_pow, ihm (by omega)]
            have hne : j ≠ m := by omega
            simp [hne]
        exact hlt j (Nat.le_refl j)
      simp [h0]
    · have hjlt : j < k := by omega
      have hne : j ≠ k := hjk
      simp [ih hjlt, hne]

theorem popcount_congr {k x y : Nat} (h : ∀ j, j < k → x.testBit j = y.testBit j) :
    popcount k x = popcount k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcount, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem parity_congr {k x y : Nat} (h : ∀ j, j < k → x.testBit j = y.testBit j) :
    parity k x = parity k y := by
  rw [parity_eq_popcount_mod2, parity_eq_popcount_mod2, popcount_congr h]

theorem popcount_and_xor_two_pow_false {k j : Nat} (hj : j < k) (x z : Nat)
    (hx : x.testBit j = true) (hz : z.testBit j = false) :
    popcount k (x &&& (z ^^^ 2 ^ j)) = popcount k (x &&& z) + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [popcount, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hjk : j = k
    · subst hjk
      have heq : popcount j (x &&& (z ^^^ 2 ^ j)) = popcount j (x &&& z) := by
        apply popcount_congr
        intro m hm
        have hne : j ≠ m := by omega
        simp [Nat.testBit_and, Nat.testBit_xor, hne]
      simp [heq, hx, hz]
    · have hjlt : j < k := by omega
      have hne : j ≠ k := hjk
      simp [ih hjlt, hne]
      omega

theorem popcount_and_xor_two_pow_true {k j : Nat} (hj : j < k) (x z : Nat)
    (hx : x.testBit j = true) (hz : z.testBit j = true) :
    popcount k (x &&& (z ^^^ 2 ^ j)) + 1 = popcount k (x &&& z) := by
  have h1 := popcount_and_xor_two_pow_false hj x (z ^^^ 2 ^ j) hx (by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hz])
  have hcancel : (z ^^^ 2 ^ j) ^^^ 2 ^ j = z := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel] at h1
  exact h1.symm

theorem exists_testBit_true_of_ne_zero {q x : Nat} (hx : x < 2 ^ q) (hne : x ≠ 0) :
    ∃ j : Fin q, x.testBit j.val = true := by
  induction q generalizing x with
  | zero => omega
  | succ q ih =>
    by_cases htop : x.testBit q = true
    · exact ⟨⟨q, Nat.lt_succ_self q⟩, htop⟩
    · have htopf : x.testBit q = false := by
        cases h : x.testBit q <;> simp_all
      have hxlt : x < 2 ^ q := by
        have hpos : 0 < 2 ^ q := Nat.pow_pos (by decide)
        have hdiv_lt : x / 2 ^ q < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]
          rw [Nat.pow_succ, Nat.mul_comm] at hx
          exact hx
        have hmod0 : (x / 2 ^ q) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at htopf
          have h1 : (x / 2 ^ q) % 2 ≠ 1 := by
            intro h; rw [h] at htopf; exact Bool.noConfusion htopf
          omega
        have hdiv0 : x / 2 ^ q = 0 := by
          generalize x / 2 ^ q = d at hdiv_lt hmod0
          omega
        have hdecomp := Nat.div_add_mod x (2 ^ q)
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdecomp
        rw [← hdecomp]
        exact Nat.mod_lt x hpos
      obtain ⟨⟨j, hj⟩, hjb⟩ := ih hxlt hne
      exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, hjb⟩

/-! ## 2. Binary Symplectic Pauli Labels F_2^(2q) -/

/-- Unsigned q-qubit Pauli label (x, z) ∈ F_2^q × F_2^q representing i^{|x ∧ z|} X^x Z^z. -/
structure Pauli (q : Nat) where
  x : Nat
  z : Nat
  hx : x < 2 ^ q
  hz : z < 2 ^ q
  deriving DecidableEq

namespace Pauli

@[ext]
theorem ext {q : Nat} {u v : Pauli q} (hx : u.x = v.x) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hz; subst hx; subst hz; rfl

def zero (q : Nat) : Pauli q :=
  ⟨0, 0, Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩

def xor {q : Nat} (u v : Pauli q) : Pauli q :=
  ⟨u.x ^^^ v.x, u.z ^^^ v.z, Nat.xor_lt_two_pow u.hx v.hx, Nat.xor_lt_two_pow u.hz v.hz⟩

/-- Symplectic inner product [u, v] = x_u · z_v ⊕ z_u · x_v (mod 2).
    Returns true iff P_u and P_v anticommute. -/
def symp {q : Nat} (u v : Pauli q) : Bool :=
  parity q (u.x &&& v.z) ^^ parity q (u.z &&& v.x)

def zLabel {q : Nat} (j : Fin q) : Pauli q :=
  ⟨0, 2 ^ j.val, Nat.pow_pos (by decide), Nat.pow_lt_pow_right (by decide) j.isLt⟩

def xLabel {q : Nat} (j : Fin q) : Pauli q :=
  ⟨2 ^ j.val, 0, Nat.pow_lt_pow_right (by decide) j.isLt, Nat.pow_pos (by decide)⟩

theorem xor_comm {q : Nat} (u v : Pauli q) : xor u v = xor v u := by
  apply ext <;> dsimp [xor] <;> exact Nat.xor_comm _ _

theorem xor_assoc {q : Nat} (u v w : Pauli q) : xor (xor u v) w = xor u (xor v w) := by
  apply ext <;> dsimp [xor] <;> exact Nat.xor_assoc _ _ _

theorem xor_self {q : Nat} (u : Pauli q) : xor u u = zero q := by
  apply ext <;> dsimp [xor, zero] <;> exact Nat.xor_self _

theorem xor_zero {q : Nat} (u : Pauli q) : xor u (zero q) = u := by
  apply ext <;> dsimp [xor, zero] <;> exact Nat.xor_zero _

theorem zero_xor {q : Nat} (u : Pauli q) : xor (zero q) u = u := by
  rw [xor_comm, xor_zero]

theorem xor_cancel_left {q : Nat} (a u v : Pauli q) (h : xor a u = xor a v) : u = v := by
  have := congrArg (xor a) h
  rwa [← xor_assoc, ← xor_assoc, xor_self, zero_xor, zero_xor] at this

theorem xor_inj_left {q : Nat} (a : Pauli q) : Function.Injective (xor a) :=
  fun _ _ h => xor_cancel_left a _ _ h

theorem symp_comm {q : Nat} (u v : Pauli q) : symp u v = symp v u := by
  dsimp [symp]
  rw [Nat.and_comm u.x v.z, Nat.and_comm u.z v.x]
  cases parity q (v.z &&& u.x) <;> cases parity q (v.x &&& u.z) <;> rfl

theorem symp_self {q : Nat} (u : Pauli q) : symp u u = false := by
  dsimp [symp]
  rw [Nat.and_comm u.z u.x]
  cases parity q (u.x &&& u.z) <;> rfl

theorem symp_zero_left {q : Nat} (v : Pauli q) : symp (zero q) v = false := by
  dsimp [symp, zero]; simp [parity_zero_val]

theorem symp_zero_right {q : Nat} (u : Pauli q) : symp u (zero q) = false := by
  rw [symp_comm, symp_zero_left]

theorem symp_xor_left {q : Nat} (u v w : Pauli q) :
    symp (xor u v) w = (symp u w ^^ symp v w) := by
  dsimp [symp, xor]
  rw [parity_and_xor_left, parity_and_xor_left]
  cases parity q (u.x &&& w.z) <;> cases parity q (v.x &&& w.z) <;>
    cases parity q (u.z &&& w.x) <;> cases parity q (v.z &&& w.x) <;> rfl

theorem symp_xor_right {q : Nat} (u v w : Pauli q) :
    symp u (xor v w) = (symp u v ^^ symp u w) := by
  rw [symp_comm, symp_xor_left, symp_comm v u, symp_comm w u]

theorem symp_zLabel {q : Nat} (u : Pauli q) (j : Fin q) :
    symp u (zLabel j) = u.x.testBit j.val := by
  dsimp [symp, zLabel]
  rw [parity_and_two_pow j.isLt, Nat.and_zero, parity_zero_val, Bool.xor_false]

theorem symp_xLabel {q : Nat} (u : Pauli q) (j : Fin q) :
    symp u (xLabel j) = u.z.testBit j.val := by
  dsimp [symp, xLabel]
  rw [Nat.and_zero, parity_zero_val, Bool.false_xor, parity_and_two_pow j.isLt]

theorem exists_symp_true_of_ne_zero {q : Nat} {u : Pauli q} (hne : u ≠ zero q) :
    ∃ w : Pauli q, symp u w = true := by
  by_cases hx : u.x ≠ 0
  · obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero u.hx hx
    exact ⟨zLabel j, by rw [symp_zLabel, hj]⟩
  · have hx0 : u.x = 0 := by omega
    have hz : u.z ≠ 0 := by
      intro hz0
      apply hne
      exact ext hx0 hz0
    obtain ⟨j, hj⟩ := exists_testBit_true_of_ne_zero u.hz hz
    exact ⟨xLabel j, by rw [symp_xLabel, hj]⟩

end Pauli

/-! ## 3. Complete Enumeration of Pauli q and List Counting -/

/-- List of natural numbers 0, 1, ..., n-1 with proofs < n. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < n
    · left
      refine ⟨⟨i.val, h⟩, ih ⟨i.val, h⟩, ?_⟩
      apply Fin.ext; rfl
    · right
      apply Fin.ext
      dsimp
      omega

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) ih,
            nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨x, _, rfl⟩ := ha
    subst hb
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

/-- Complete duplicate-free enumeration of all 4^q unsigned Pauli labels. -/
def allPaulis (q : Nat) : List (Pauli q) :=
  (finList (2 ^ q)).flatMap fun x =>
    (finList (2 ^ q)).map fun z => ⟨x.val, z.val, x.isLt, z.isLt⟩

theorem mem_allPaulis {q : Nat} (u : Pauli q) : u ∈ allPaulis q := by
  simp only [allPaulis, List.mem_flatMap, List.mem_map]
  refine ⟨⟨u.x, u.hx⟩, mem_finList _, ⟨u.z, u.hz⟩, mem_finList _, ?_⟩
  exact Pauli.ext rfl rfl

theorem nodup_allPaulis (q : Nat) : (allPaulis q).Nodup := by
  have hgen : ∀ (l : List (Fin (2 ^ q))), l.Nodup →
      (l.flatMap fun x => (finList (2 ^ q)).map fun z =>
        (⟨x.val, z.val, x.isLt, z.isLt⟩ : Pauli q)).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha_not_t, ht_nd⟩ := hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_of_inj (fun z₁ z₂ h => Fin.ext (by simpa using congrArg Pauli.z h))
                (nodup_finList (2 ^ q)),
              ih ht_nd, ?_⟩
      intro u hu v hv heq
      subst heq
      rw [List.mem_map] at hu
      rw [List.mem_flatMap] at hv
      obtain ⟨z₁, _, rfl⟩ := hu
      obtain ⟨x₂, hx₂, hv'⟩ := hv
      rw [List.mem_map] at hv'
      obtain ⟨z₂, _, hEq⟩ := hv'
      have hax : x₂ = a := Fin.ext (by simpa using congrArg Pauli.x hEq)
      exact ha_not_t (hax ▸ hx₂)
  exact hgen (finList (2 ^ q)) (nodup_finList (2 ^ q))

theorem length_allPaulis (q : Nat) : (allPaulis q).length = 4 ^ q := by
  have hlen : ∀ (l : List (Fin (2 ^ q))),
      (l.flatMap fun x => (finList (2 ^ q)).map fun z =>
        (⟨x.val, z.val, x.isLt, z.isLt⟩ : Pauli q)).length = l.length * 2 ^ q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, finList_length,
                 List.length_cons, ih, Nat.succ_mul]
      omega
  unfold allPaulis
  rw [hlen, finList_length, show 4 = 2 * 2 by decide, Nat.mul_pow]

/-- If l1 has no duplicates and every element of l1 belongs to l2, then l1.length ≤ l2.length.
    No disjointness or duplicate-freeness is assumed for l2. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not_t, ht_nd⟩ := hnd
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not_t (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := ih ht_nd hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

/-! ## 4. Integer List Sums and Symplectic Character Orthogonality -/

def listSumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + listSumInt t f

theorem listSumInt_nil {α : Type} (f : α → Int) : listSumInt [] f = 0 := rfl
theorem listSumInt_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    listSumInt (a :: t) f = f a + listSumInt t f := rfl

theorem listSumInt_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    listSumInt (l₁ ++ l₂) f = listSumInt l₁ f + listSumInt l₂ f := by
  induction l₁ with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih]; omega

theorem listSumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listSumInt (l.map g) f = listSumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [listSumInt, ih]

theorem listSumInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : listSumInt l f = listSumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSumInt_const {α : Type} (l : List α) (c : Int) :
    listSumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih =>
    simp only [listSumInt, List.length_cons, ih]
    grind

theorem listSumInt_add {α : Type} (l : List α) (f g : α → Int) :
    listSumInt l (fun x => f x + g x) = listSumInt l f + listSumInt l g := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih]; omega

theorem listSumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt l (fun x => c * f x) = c * listSumInt l f := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih, Int.mul_add]

theorem listSumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    listSumInt l (fun x => f x * c) = listSumInt l f * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih, Int.add_mul]

theorem listSumInt_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    listSumInt l₁ (fun a => listSumInt l₂ (fun b => f a b)) =
    listSumInt l₂ (fun b => listSumInt l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [listSumInt]
    symm
    rw [listSumInt_congr (fun _ _ => rfl), listSumInt_const]
    simp
  | cons a t ih =>
    simp only [listSumInt, ih, ← listSumInt_add]

theorem listSumInt_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ listSumInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [listSumInt]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSumInt_erase {α : Type} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) (f : α → Int) :
    listSumInt l f = f a + listSumInt (l.erase a) f := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    by_cases hab : b = a
    · subst hab; simp [listSumInt, List.erase_cons_head]
    · have ha' : a ∈ t := by
        simp only [List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hab)
      have hbeq : (b == a) = false := by simp [hab]
      have her : (b :: t).erase a = b :: t.erase a := by
        simp [hbeq]
      rw [her, listSumInt_cons, listSumInt_cons, ih ha']
      omega

theorem listSumInt_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (f : α → Int) (hnn : ∀ x ∈ l₂, 0 ≤ f x) :
    listSumInt l₁ f ≤ listSumInt l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    rw [listSumInt_nil]
    exact listSumInt_nonneg l₂ f hnn
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not_t, ht_nd⟩ := hnd
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not_t (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hnn' : ∀ x ∈ l₂.erase a, 0 ≤ f x := fun x hx => hnn x (List.mem_of_mem_erase hx)
    have hrec := ih ht_nd hsub' hnn'
    rw [listSumInt_cons, listSumInt_erase ha_in]
    omega

theorem listSumInt_perm_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → Int) :
    listSumInt l₁ f = listSumInt l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have := (hiff b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t ih =>
    rw [List.nodup_cons] at hnd₁
    obtain ⟨ha_not_t, ht_nd⟩ := hnd₁
    have ha_in : a ∈ l₂ := (hiff a).mp (List.mem_cons_self ..)
    rw [listSumInt_cons, listSumInt_erase ha_in]
    congr 1
    apply ih ht_nd (hnd₂.erase a)
    intro x
    constructor
    · intro hx
      have hxa : x ≠ a := fun h => ha_not_t (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
    · intro hx
      have hxa : x ≠ a := by
        intro hEq; subst hEq
        exact (List.Nodup.not_mem_erase hnd₂) hx
      have hx' := (hiff x).mpr (List.mem_of_mem_erase hx)
      simp only [List.mem_cons] at hx'
      exact hx'.resolve_left hxa

def signInt (b : Bool) : Int := if b then -1 else 1

theorem signInt_xor (a b : Bool) : signInt (a ^^ b) = signInt a * signInt b := by
  cases a <;> cases b <;> decide

theorem sum_allPaulis_symp_char {q : Nat} (u : Pauli q) :
    listSumInt (allPaulis q) (fun x => signInt (Pauli.symp u x)) =
      if u = Pauli.zero q then (4 : Int) ^ q else 0 := by
  by_cases hu : u = Pauli.zero q
  · subst hu
    simp only [↓reduceIte]
    have h1 : listSumInt (allPaulis q) (fun x => signInt (Pauli.symp (Pauli.zero q) x)) =
        listSumInt (allPaulis q) (fun _ => (1 : Int)) := by
      apply listSumInt_congr
      intro x _; simp [Pauli.symp_zero_left, signInt]
    rw [h1, listSumInt_const, length_allPaulis]
    simp
  · simp only [hu, ↓reduceIte]
    obtain ⟨w, hw⟩ := Pauli.exists_symp_true_of_ne_zero hu
    have hperm : listSumInt (allPaulis q) (fun x => signInt (Pauli.symp u x)) =
        listSumInt ((allPaulis q).map (Pauli.xor w)) (fun x => signInt (Pauli.symp u x)) := by
      apply listSumInt_perm_eq (nodup_allPaulis q)
        (nodup_map_of_inj (Pauli.xor_inj_left w) (nodup_allPaulis q))
      intro x
      constructor
      · intro _
        rw [List.mem_map]
        exact ⟨Pauli.xor w x, mem_allPaulis _, by rw [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]⟩
      · intro _; exact mem_allPaulis x
    have hneg : listSumInt ((allPaulis q).map (Pauli.xor w)) (fun x => signInt (Pauli.symp u x)) =
        -listSumInt (allPaulis q) (fun x => signInt (Pauli.symp u x)) := by
      rw [listSumInt_map]
      have : listSumInt (allPaulis q) (fun x => signInt (Pauli.symp u (Pauli.xor w x))) =
          listSumInt (allPaulis q) (fun x => (-1 : Int) * signInt (Pauli.symp u x)) := by
        apply listSumInt_congr
        intro x _
        rw [Pauli.symp_xor_right, hw, signInt_xor]
        rfl
      rw [this, listSumInt_mul_left]
      omega
    omega

/-! ## 5. Linear Span, Affine Subspaces, Isotropy, and Maximal Dimension ≤ q -/

/-- The 2^(B.length) XOR combinations of vectors in B. -/
def span {q : Nat} : List (Pauli q) → List (Pauli q)
  | [] => [Pauli.zero q]
  | b :: bs =>
    let s := span bs
    s ++ s.map (Pauli.xor b)

/-- Affine translate a + span B. -/
def affineSpan {q : Nat} (a : Pauli q) (B : List (Pauli q)) : List (Pauli q) :=
  (span B).map (Pauli.xor a)

theorem length_span {q : Nat} (B : List (Pauli q)) : (span B).length = 2 ^ B.length := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    simp only [span, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem length_affineSpan {q : Nat} (a : Pauli q) (B : List (Pauli q)) :
    (affineSpan a B).length = 2 ^ B.length := by
  rw [affineSpan, List.length_map, length_span]

theorem zero_mem_span {q : Nat} (B : List (Pauli q)) : Pauli.zero q ∈ span B := by
  induction B with
  | nil => exact List.mem_cons_self ..
  | cons b bs ih =>
    simp only [span, List.mem_append]
    exact Or.inl ih

theorem mem_span_cons {q : Nat} {b : Pauli q} {B : List (Pauli q)} {v : Pauli q} :
    v ∈ span (b :: B) ↔ v ∈ span B ∨ Pauli.xor b v ∈ span B := by
  simp only [span, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · right; rwa [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]
  · rintro (h | h)
    · exact Or.inl h
    · right; exact ⟨Pauli.xor b v, h, by rw [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]⟩

theorem span_xor_closed {q : Nat} {B : List (Pauli q)} {u v : Pauli q}
    (hu : u ∈ span B) (hv : v ∈ span B) : Pauli.xor u v ∈ span B := by
  induction B generalizing u v with
  | nil =>
    simp only [span, List.mem_singleton] at hu hv ⊢
    subst hu; subst hv; exact Pauli.xor_self _
  | cons b bs ih =>
    rw [mem_span_cons] at hu hv ⊢
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl (ih hu hv)
    · right
      have h := ih hu hv
      have heq : Pauli.xor u (Pauli.xor b v) = Pauli.xor b (Pauli.xor u v) := by
        rw [← Pauli.xor_assoc, Pauli.xor_comm u b, Pauli.xor_assoc]
      rwa [heq] at h
    · right
      have h := ih hu hv
      rwa [Pauli.xor_assoc] at h
    · left
      have h := ih hu hv
      have heq : Pauli.xor (Pauli.xor b u) (Pauli.xor b v) = Pauli.xor u v := by
        rw [Pauli.xor_assoc, Pauli.xor_comm u (Pauli.xor b v), ← Pauli.xor_assoc b (Pauli.xor b v) u,
            ← Pauli.xor_assoc b b v, Pauli.xor_self, Pauli.zero_xor, Pauli.xor_comm]
      rwa [heq] at h

theorem mem_span_of_mem {q : Nat} {B : List (Pauli q)} {b : Pauli q} (hb : b ∈ B) :
    b ∈ span B := by
  induction B with
  | nil => simp at hb
  | cons a t ih =>
    rw [mem_span_cons]
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · right; rw [Pauli.xor_self]; exact zero_mem_span t
    · exact Or.inl (ih hb)

theorem mem_affineSpan_iff {q : Nat} {a : Pauli q} {B : List (Pauli q)} {v : Pauli q} :
    v ∈ affineSpan a B ↔ Pauli.xor a v ∈ span B := by
  simp only [affineSpan, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]
  · intro h
    exact ⟨Pauli.xor a v, h, by rw [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor]⟩

theorem span_subset_of_generators {q : Nat} {B₁ B₂ : List (Pauli q)}
    (hgen : ∀ b ∈ B₁, b ∈ span B₂) : ∀ v ∈ span B₁, v ∈ span B₂ := by
  induction B₁ with
  | nil =>
    intro v hv
    simp only [span, List.mem_singleton] at hv
    subst hv; exact zero_mem_span B₂
  | cons a t ih =>
    intro v hv
    rw [mem_span_cons] at hv
    have ha : a ∈ span B₂ := hgen a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, b ∈ span B₂ := fun b hb => hgen b (List.mem_cons_of_mem a hb)
    rcases hv with hv | hv
    · exact ih ht v hv
    · have h1 := ih ht (Pauli.xor a v) hv
      have h2 := span_xor_closed ha h1
      rwa [← Pauli.xor_assoc, Pauli.xor_self, Pauli.zero_xor] at h2

/-- A generator list B is isotropic iff all pairs in B commute symplectically. -/
def IsIsotropic {q : Nat} (B : List (Pauli q)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, Pauli.symp u v = false

theorem symp_span_right_false {q : Nat} {B : List (Pauli q)} {p : Pauli q}
    (hp : ∀ b ∈ B, Pauli.symp b p = false) : ∀ u ∈ span B, Pauli.symp u p = false := by
  induction B with
  | nil =>
    intro u hu
    simp only [span, List.mem_singleton] at hu
    subst hu; exact Pauli.symp_zero_left p
  | cons a t ih =>
    intro u hu
    rw [mem_span_cons] at hu
    have ha : Pauli.symp a p = false := hp a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, Pauli.symp b p = false := fun b hb => hp b (List.mem_cons_of_mem a hb)
    rcases hu with hu | hu
    · exact ih ht u hu
    · have h1 := ih ht (Pauli.xor a u) hu
      rw [Pauli.symp_xor_left, ha, Bool.false_xor] at h1
      exact h1

theorem isotropic_span {q : Nat} {B : List (Pauli q)} (hiso : IsIsotropic B) :
    ∀ u ∈ span B, ∀ v ∈ span B, Pauli.symp u v = false := by
  intro u hu v hv
  apply symp_span_right_false (B := B) _ u hu
  intro b hb
  rw [Pauli.symp_comm]
  exact symp_span_right_false (fun c hc => by rw [Pauli.symp_comm]; exact hiso b hb c hc) v hv

theorem isIsotropic_cons {q : Nat} {p : Pauli q} {B : List (Pauli q)}
    (hiso : IsIsotropic B) (hp : ∀ b ∈ B, Pauli.symp b p = false) :
    IsIsotropic (p :: B) := by
  intro u hu v hv
  simp only [List.mem_cons] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact Pauli.symp_self _
  · rw [Pauli.symp_comm]; exact hp v hv
  · exact hp u hu
  · exact hiso u hu v hv

/-- Linear independence over F_2: all 2^(B.length) linear combinations in span B are distinct. -/
def LinIndep {q : Nat} (B : List (Pauli q)) : Prop := (span B).Nodup

theorem linIndep_nil (q : Nat) : LinIndep ([] : List (Pauli q)) := nodup_singleton _

theorem linIndep_cons_iff {q : Nat} {p : Pauli q} {B : List (Pauli q)} :
    LinIndep (p :: B) ↔ LinIndep B ∧ p ∉ span B := by
  unfold LinIndep
  simp only [span, List.nodup_append]
  constructor
  · rintro ⟨hnd, _, hdisj⟩
    refine ⟨hnd, ?_⟩
    intro hp
    have hmem : p ∈ (span B).map (Pauli.xor p) := by
      rw [List.mem_map]
      exact ⟨Pauli.zero q, zero_mem_span B, Pauli.xor_zero p⟩
    exact hdisj p hp p hmem rfl
  · rintro ⟨hnd, hnot⟩
    refine ⟨hnd, nodup_map_of_inj (Pauli.xor_inj_left p) hnd, ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hp : p ∈ span B := by
      have hcl := span_xor_closed hu hw
      rwa [Pauli.xor_assoc, Pauli.xor_self, Pauli.xor_zero] at hcl
    exact hnot hp

/-- Every linearly independent isotropic list in F_2^(2q) has length at most q.
    Proved by the exact symplectic character sum identity:
    2^(3m) ≤ ∑_{x ∈ F_2^(2q)} (∑_{u ∈ span B} (-1)^[u, x])^2 = 2^m · 4^q. -/
theorem isotropic_linIndep_le_q {q : Nat} {B : List (Pauli q)}
    (hiso : IsIsotropic B) (hind : LinIndep B) : B.length ≤ q := by
  let S := span B
  let m := B.length
  have hSlen : S.length = 2 ^ m := length_span B
  let F : Pauli q → Int := fun x => listSumInt S (fun u => signInt (Pauli.symp u x))
  let total : Int := listSumInt (allPaulis q) (fun x => F x * F x)
  have hlower : ((2 : Int) ^ m) * ((2 : Int) ^ m * (2 : Int) ^ m) ≤ total := by
    have hsub : ∀ x ∈ S, x ∈ allPaulis q := fun x _ => mem_allPaulis x
    have hnn : ∀ x ∈ allPaulis q, 0 ≤ F x * F x := fun x _ => int_mul_self_nonneg (F x)
    have hle := listSumInt_le_of_nodup_subset hind hsub (fun x => F x * F x) hnn
    have hSval : listSumInt S (fun x => F x * F x) =
        ((2 : Int) ^ m) * ((2 : Int) ^ m * (2 : Int) ^ m) := by
      have hFx : ∀ x ∈ S, F x = (2 : Int) ^ m := by
        intro x hx
        have h1 : F x = listSumInt S (fun _ => (1 : Int)) := by
          apply listSumInt_congr
          intro u hu
          rw [isotropic_span hiso u hu x hx]
          rfl
        rw [h1, listSumInt_const, hSlen]
        simp
      have h2 : listSumInt S (fun x => F x * F x) =
          listSumInt S (fun _ => (2 : Int) ^ m * (2 : Int) ^ m) :=
        listSumInt_congr (fun x hx => by rw [hFx x hx])
      rw [h2, listSumInt_const, hSlen]
      simp
    exact hSval ▸ hle
  have hupper : total = ((2 : Int) ^ m) * ((4 : Int) ^ q) := by
    have hexp : ∀ x, F x * F x =
        listSumInt S (fun u => listSumInt S (fun w => signInt (Pauli.symp (Pauli.xor u w) x))) := by
      intro x
      dsimp [F]
      rw [← listSumInt_mul_right]
      apply listSumInt_congr
      intro u _
      rw [← listSumInt_mul_left]
      apply listSumInt_congr
      intro w _
      rw [Pauli.symp_xor_left, signInt_xor]
    dsimp [total]
    rw [listSumInt_congr (fun x _ => hexp x)]
    rw [listSumInt_swap (allPaulis q) S]
    have hstep1 : listSumInt S (fun u => listSumInt (allPaulis q) (fun x =>
        listSumInt S (fun w => signInt (Pauli.symp (Pauli.xor u w) x)))) =
        listSumInt S (fun u => listSumInt S (fun w =>
          if Pauli.xor u w = Pauli.zero q then (4 : Int) ^ q else 0)) := by
      apply listSumInt_congr
      intro u _
      rw [listSumInt_swap (allPaulis q) S]
      apply listSumInt_congr
      intro w _
      exact sum_allPaulis_symp_char (Pauli.xor u w)
    rw [hstep1]
    have hdiag : ∀ u ∈ S, listSumInt S (fun w =>
        if Pauli.xor u w = Pauli.zero q then (4 : Int) ^ q else 0) = (4 : Int) ^ q := by
      intro u hu
      have h1 : listSumInt S (fun w => if Pauli.xor u w = Pauli.zero q then (4 : Int) ^ q else 0) =
          listSumInt S (fun w => if w = u then (4 : Int) ^ q else 0) := by
        apply listSumInt_congr
        intro w _
        have hiff : Pauli.xor u w = Pauli.zero q ↔ w = u := by
          constructor
          · intro h
            exact Pauli.xor_cancel_left u w u (by rw [h, Pauli.xor_self])
          · rintro rfl; exact Pauli.xor_self w
        by_cases hw : w = u
        · subst hw; simp [Pauli.xor_self]
        · have hne : Pauli.xor u w ≠ Pauli.zero q := fun h => hw (hiff.mp h)
          simp [hw, hne]
      rw [h1, listSumInt_erase hu]
      simp only [↓reduceIte]
      have hrest : listSumInt (S.erase u) (fun w => if w = u then (4 : Int) ^ q else 0) = 0 := by
        have hcongr : listSumInt (S.erase u) (fun w => if w = u then (4 : Int) ^ q else 0) =
            listSumInt (S.erase u) (fun _ => (0 : Int)) := by
          apply listSumInt_congr
          intro w hw
          have hne : w ≠ u := fun h => (List.Nodup.not_mem_erase hind) (h ▸ hw)
          simp [hne]
        rw [hcongr, listSumInt_const]
        exact Int.mul_zero _
      rw [hrest, Int.add_zero]
    rw [listSumInt_congr hdiag, listSumInt_const, hSlen]
    simp
  have hcomb : ((2 : Int) ^ m) * ((2 : Int) ^ m * (2 : Int) ^ m) ≤ ((2 : Int) ^ m) * ((4 : Int) ^ q) :=
    hupper ▸ hlower
  have hpos : (0 : Int) < (2 : Int) ^ m := Z8.int_pow2_pos m
  have h4 : (2 : Int) ^ m * (2 : Int) ^ m ≤ (4 : Int) ^ q := by
    apply Classical.byContradiction
    intro hlt
    have hgt : (4 : Int) ^ q < (2 : Int) ^ m * (2 : Int) ^ m := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hgt hpos
    omega
  have h4nat : 4 ^ m ≤ 4 ^ q := by
    have h1 : (2 : Int) ^ m * (2 : Int) ^ m = ((4 ^ m : Nat) : Int) := by
      have : (4 ^ m : Nat) = 2 ^ m * 2 ^ m := by
        rw [show 4 = 2 * 2 by decide, Nat.mul_pow]
      rw [this]; simp
    have h2 : ((4 ^ q : Nat) : Int) = (4 : Int) ^ q := by simp
    omega
  apply Classical.byContradiction
  intro hgt
  have hqlt : q < m := by omega
  have hpowlt : 4 ^ q < 4 ^ m := Nat.pow_lt_pow_right (by decide) hqlt
  omega

/-! ## 6. Exact Symplectic Slicing of an Affine Isotropic Container -/

/-- Given a basis B and an axis p with some b ∈ B anticommuting with p,
    extract that pivot b0 and transform the remaining vectors into B_perp ⊆ span B
    such that every u ∈ B_perp commutes with p. -/
private def extractPivot {q : Nat} (p : Pauli q) :
    (B : List (Pauli q)) → (∃ b ∈ B, Pauli.symp b p = true) → Pauli q × List (Pauli q)
  | [], h => False.elim (by obtain ⟨_, hm, _⟩ := h; simp at hm)
  | b :: bs, h =>
    if hb : Pauli.symp b p = true then
      (b, bs.map (fun u => if Pauli.symp u p then Pauli.xor u b else u))
    else
      have h' : ∃ c ∈ bs, Pauli.symp c p = true := by
        obtain ⟨c, hc, hcp⟩ := h
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact False.elim (hb hcp)
        · exact ⟨c, hc, hcp⟩
      let r := extractPivot p bs h'
      (r.1, b :: r.2)

private theorem extractPivot_spec {q : Nat} (p : Pauli q) (B : List (Pauli q))
    (hex : ∃ b ∈ B, Pauli.symp b p = true) :
    let res := extractPivot p B hex
    let b0 := res.1
    let Bperp := res.2
    Bperp.length + 1 = B.length ∧
    Pauli.symp b0 p = true ∧
    b0 ∈ span B ∧
    (∀ u ∈ Bperp, u ∈ span B) ∧
    (∀ u ∈ Bperp, Pauli.symp u p = false) ∧
    (∀ v, v ∈ span B ↔ v ∈ span (b0 :: Bperp)) := by
  induction B with
  | nil => obtain ⟨_, hm, _⟩ := hex; simp at hm
  | cons b bs ih =>
    by_cases hb : Pauli.symp b p = true
    · have heq_res : extractPivot p (b :: bs) hex =
          (b, bs.map (fun u => if Pauli.symp u p then Pauli.xor u b else u)) := by
        simp [extractPivot, hb]
      rw [heq_res]
      dsimp only
      refine ⟨by simp, hb, mem_span_of_mem (List.mem_cons_self ..), ?_, ?_, ?_⟩
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨c, hc, rfl⟩ := hu
        by_cases hcp : Pauli.symp c p = true
        · simp only [hcp, ↓reduceIte]
          exact span_xor_closed (mem_span_of_mem (List.mem_cons_of_mem b hc))
            (mem_span_of_mem (List.mem_cons_self ..))
        · simp only [hcp]
          exact mem_span_of_mem (List.mem_cons_of_mem b hc)
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨c, _, rfl⟩ := hu
        by_cases hcp : Pauli.symp c p = true
        · simp [hcp, Pauli.symp_xor_left, hb]
        · have hcf : Pauli.symp c p = false := by cases h : Pauli.symp c p <;> simp_all
          simp [hcf]
      · intro v
        constructor
        · apply span_subset_of_generators
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact mem_span_of_mem (List.mem_cons_self ..)
          · by_cases hcp : Pauli.symp c p = true
            · have hcb : Pauli.xor c b ∈ bs.map (fun u => if Pauli.symp u p then Pauli.xor u b else u) := by
                rw [List.mem_map]; exact ⟨c, hc, by simp [hcp]⟩
              have h1 := mem_span_of_mem (List.mem_cons_of_mem b hcb)
              have h2 := mem_span_of_mem (B := b :: bs.map (fun u => if Pauli.symp u p then Pauli.xor u b else u)) (List.mem_cons_self ..)
              have h3 := span_xor_closed h1 h2
              rwa [Pauli.xor_assoc, Pauli.xor_self, Pauli.xor_zero] at h3
            · have hcf : Pauli.symp c p = false := by cases h : Pauli.symp c p <;> simp_all
              have hc' : c ∈ bs.map (fun u => if Pauli.symp u p then Pauli.xor u b else u) := by
                rw [List.mem_map]; exact ⟨c, hc, by simp [hcf]⟩
              exact mem_span_of_mem (List.mem_cons_of_mem b hc')
        · apply span_subset_of_generators
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact mem_span_of_mem (List.mem_cons_self ..)
          · rw [List.mem_map] at hu
            obtain ⟨c, hc, rfl⟩ := hu
            by_cases hcp : Pauli.symp c p = true
            · simp only [hcp, ↓reduceIte]
              exact span_xor_closed (mem_span_of_mem (List.mem_cons_of_mem b hc))
                (mem_span_of_mem (List.mem_cons_self ..))
            · simp only [hcp]
              exact mem_span_of_mem (List.mem_cons_of_mem b hc)
    · have hbf : Pauli.symp b p = false := by cases h : Pauli.symp b p <;> simp_all
      have h' : ∃ c ∈ bs, Pauli.symp c p = true := by
        obtain ⟨c, hc, hcp⟩ := hex
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact False.elim (hb hcp)
        · exact ⟨c, hc, hcp⟩
      have heq_res : extractPivot p (b :: bs) hex =
          ((extractPivot p bs h').1, b :: (extractPivot p bs h').2) := by
        simp [extractPivot, hb]
      rw [heq_res]
      dsimp only
      obtain ⟨hlen, hb0p, hb0mem, hBmem, hBperp, hspan⟩ := ih h'
      let b0 := (extractPivot p bs h').1
      let Bp := (extractPivot p bs h').2
      refine ⟨by simp [hlen], hb0p, ?_, ?_, ?_, ?_⟩
      · exact mem_span_cons.mpr (Or.inl hb0mem)
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact mem_span_of_mem (List.mem_cons_self ..)
        · exact mem_span_cons.mpr (Or.inl (hBmem u hu))
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hbf
        · exact hBperp u hu
      · intro v
        rw [mem_span_cons, hspan v, hspan (Pauli.xor b v)]
        rw [mem_span_cons, mem_span_cons, mem_span_cons, mem_span_cons, mem_span_cons]
        have hcomm : Pauli.xor b0 (Pauli.xor b v) = Pauli.xor b (Pauli.xor b0 v) := by
          rw [← Pauli.xor_assoc, Pauli.xor_comm b0 b, Pauli.xor_assoc]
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

/-- Main symplectic split theorem: when some vector in B anticommutes with p,
    we obtain a pivot b0 and an orthogonal basis B_perp of size B.length - 1 such that:
    - B_perp is isotropic and linearly independent;
    - p :: B_perp is isotropic and linearly independent (same length as B);
    - Every v ∈ affineSpan a B with [v, p] = false lies in affineSpan aC B_perp;
    - Every v ∈ affineSpan a B with [v, p] = true lies in affineSpan aA (p :: B_perp),
      and v ^^^ p also lies in affineSpan aA (p :: B_perp). -/
theorem symplectic_split {q : Nat} {B : List (Pauli q)} {p : Pauli q} (a : Pauli q)
    (hiso : IsIsotropic B) (hind : LinIndep B) (hex : ∃ b ∈ B, Pauli.symp b p = true) :
    ∃ (aC aA : Pauli q) (Bperp : List (Pauli q)),
      Bperp.length + 1 = B.length ∧
      IsIsotropic Bperp ∧ LinIndep Bperp ∧
      IsIsotropic (p :: Bperp) ∧ LinIndep (p :: Bperp) ∧
      (∀ v ∈ affineSpan a B, Pauli.symp v p = false → v ∈ affineSpan aC Bperp) ∧
      (∀ v ∈ affineSpan a B, Pauli.symp v p = true →
        v ∈ affineSpan aA (p :: Bperp) ∧ Pauli.xor v p ∈ affineSpan aA (p :: Bperp)) := by
  obtain ⟨hlen, hb0p, hb0mem, hBmem, hBperp, hspan⟩ := extractPivot_spec p B hex
  let b0 := (extractPivot p B hex).1
  let Bp := (extractPivot p B hex).2
  have hnd_all : LinIndep (b0 :: Bp) := by
    unfold LinIndep
    have hlen_eq : (span (b0 :: Bp)).length = (span B).length := by
      rw [length_span, length_span, List.length_cons, hlen]
    have hnodup_of_card : ∀ {l₁ l₂ : List (Pauli q)}, l₁.Nodup →
        (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → l₂.Nodup := by
      intro l₁ l₂ hnd1 hsub hle
      induction l₂ generalizing l₁ with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons]
        by_cases hx_in_xs : x ∈ xs
        · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
            intro y hy
            have hy' := hsub y hy
            simp only [List.mem_cons] at hy'
            rcases hy' with rfl | hy'
            · exact hx_in_xs
            · exact hy'
          have hcard := length_le_of_nodup_subset hnd1 hsub'
          simp only [List.length_cons] at hle
          omega
        · refine ⟨hx_in_xs, ?_⟩
          by_cases hx_in_l1 : x ∈ l₁
          · apply ih (hnd1.erase x)
            · intro y hy
              have hne : y ≠ x := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hy)
              have hy' := hsub y (List.mem_of_mem_erase hy)
              simp only [List.mem_cons] at hy'
              exact hy'.resolve_left hne
            · have her : (l₁.erase x).length + 1 = l₁.length := by
                rw [List.length_erase_of_mem hx_in_l1]
                have hpos := List.length_pos_of_mem hx_in_l1
                omega
              simp only [List.length_cons] at hle
              omega
          · have hsub' : ∀ y ∈ l₁, y ∈ xs := by
              intro y hy
              have hne : y ≠ x := fun h => hx_in_l1 (h ▸ hy)
              have hy' := hsub y hy
              simp only [List.mem_cons] at hy'
              exact hy'.resolve_left hne
            have hcard := length_le_of_nodup_subset hnd1 hsub'
            simp only [List.length_cons] at hle
            omega
    exact hnodup_of_card hind (fun x hx => (hspan x).mp hx) (Nat.le_of_eq hlen_eq)
  have hnd_Bp : LinIndep Bp := (linIndep_cons_iff.mp hnd_all).1
  have hiso_Bp : IsIsotropic Bp := fun u hu v hv =>
    isotropic_span hiso u (hBmem u hu) v (hBmem v hv)
  have hiso_pBp : IsIsotropic (p :: Bp) := isIsotropic_cons hiso_Bp hBperp
  have hp_not_Bp : p ∉ span Bp := by
    intro hp
    have hpB : p ∈ span B := span_subset_of_generators hBmem p hp
    have h0 : Pauli.symp b0 p = false := isotropic_span hiso b0 hb0mem p hpB
    rw [hb0p] at h0
    exact Bool.noConfusion h0
  have hnd_pBp : LinIndep (p :: Bp) := linIndep_cons_iff.mpr ⟨hnd_Bp, hp_not_Bp⟩
  let aC := if Pauli.symp a p then Pauli.xor a b0 else a
  let aA := if Pauli.symp a p then a else Pauli.xor a b0
  refine ⟨aC, aA, Bp, hlen, hiso_Bp, hnd_Bp, hiso_pBp, hnd_pBp, ?_, ?_⟩
  · intro v hv hvp
    rw [mem_affineSpan_iff, hspan, mem_span_cons] at hv
    rw [mem_affineSpan_iff]
    by_cases hap : Pauli.symp a p = true
    · dsimp [aC]; simp only [hap, ↓reduceIte]
      rcases hv with hv | hv
      · have h0 := symp_span_right_false hBperp (Pauli.xor a v) hv
        rw [Pauli.symp_xor_left, hap, hvp] at h0
        exact Bool.noConfusion h0
      · rwa [Pauli.xor_comm a b0, Pauli.xor_assoc]
    · have hapf : Pauli.symp a p = false := by cases h : Pauli.symp a p <;> simp_all
      dsimp [aC]; simp only [hapf, Bool.false_eq_true, ↓reduceIte]
      rcases hv with hv | hv
      · exact hv
      · have h0 := symp_span_right_false hBperp (Pauli.xor b0 (Pauli.xor a v)) hv
        rw [Pauli.symp_xor_left, Pauli.symp_xor_left, hb0p, hapf, hvp] at h0
        exact Bool.noConfusion h0
  · intro v hv hvp
    rw [mem_affineSpan_iff, hspan, mem_span_cons] at hv
    have hv_in : Pauli.xor aA v ∈ span Bp := by
      by_cases hap : Pauli.symp a p = true
      · dsimp [aA]; simp only [hap, ↓reduceIte]
        rcases hv with hv | hv
        · exact hv
        · have h0 := symp_span_right_false hBperp (Pauli.xor b0 (Pauli.xor a v)) hv
          rw [Pauli.symp_xor_left, Pauli.symp_xor_left, hb0p, hap, hvp] at h0
          exact Bool.noConfusion h0
      · have hapf : Pauli.symp a p = false := by cases h : Pauli.symp a p <;> simp_all
        dsimp [aA]; simp only [hapf, Bool.false_eq_true, ↓reduceIte]
        rcases hv with hv | hv
        · have h0 := symp_span_right_false hBperp (Pauli.xor a v) hv
          rw [Pauli.symp_xor_left, hapf, hvp] at h0
          exact Bool.noConfusion h0
        · rwa [Pauli.xor_comm a b0, Pauli.xor_assoc]
    constructor
    · rw [mem_affineSpan_iff, mem_span_cons]; exact Or.inl hv_in
    · rw [mem_affineSpan_iff, mem_span_cons]
      right
      have heq : Pauli.xor p (Pauli.xor aA (Pauli.xor v p)) = Pauli.xor aA v := by
        rw [Pauli.xor_comm v p, ← Pauli.xor_assoc aA p v, Pauli.xor_comm aA p,
            ← Pauli.xor_assoc p (Pauli.xor p aA) v, ← Pauli.xor_assoc p p aA,
            Pauli.xor_self, Pauli.zero_xor]
      rwa [heq]

/-! ## 7. Symplectic Bijections (Action of Clifford Conjugation on Containers) -/

/-- A symplectic linear bijection on Pauli q induced by a Clifford unitary. -/
structure SymplecticMap (q : Nat) where
  toFun : Pauli q → Pauli q
  invFun : Pauli q → Pauli q
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ u, toFun (invFun u) = u
  map_xor : ∀ u v, toFun (Pauli.xor u v) = Pauli.xor (toFun u) (toFun v)
  map_symp : ∀ u v, Pauli.symp (toFun u) (toFun v) = Pauli.symp u v

namespace SymplecticMap

def symm {q : Nat} (φ : SymplecticMap q) : SymplecticMap q where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_xor := fun u v => by
    have h := φ.map_xor (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv, φ.right_inv] at h
    have h2 := congrArg φ.invFun h
    rw [φ.left_inv] at h2
    exact h2.symm
  map_symp := fun u v => by
    have h := φ.map_symp (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv, φ.right_inv] at h
    exact h.symm

theorem map_zero {q : Nat} (φ : SymplecticMap q) : φ.toFun (Pauli.zero q) = Pauli.zero q := by
  have h := φ.map_xor (Pauli.zero q) (Pauli.zero q)
  rw [Pauli.xor_self, Pauli.xor_self] at h
  exact h

theorem injective {q : Nat} (φ : SymplecticMap q) : Function.Injective φ.toFun := by
  intro u v h
  have := congrArg φ.invFun h
  rwa [φ.left_inv, φ.left_inv] at this

theorem span_map {q : Nat} (φ : SymplecticMap q) (B : List (Pauli q)) :
    span (B.map φ.toFun) = (span B).map φ.toFun := by
  induction B with
  | nil => simp [span, map_zero]
  | cons b bs ih =>
    simp only [List.map_cons, span, ih, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact (φ.map_xor b u).symm

theorem isIsotropic_map {q : Nat} (φ : SymplecticMap q) {B : List (Pauli q)}
    (hiso : IsIsotropic B) : IsIsotropic (B.map φ.toFun) := by
  intro u hu v hv
  rw [List.mem_map] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  rw [φ.map_symp, hiso u' hu' v' hv']

theorem linIndep_map {q : Nat} (φ : SymplecticMap q) {B : List (Pauli q)}
    (hind : LinIndep B) : LinIndep (B.map φ.toFun) := by
  unfold LinIndep
  rw [span_map]
  exact nodup_map_of_inj φ.injective hind

theorem mem_affineSpan_map {q : Nat} (φ : SymplecticMap q) {a v : Pauli q} {B : List (Pauli q)} :
    φ.toFun v ∈ affineSpan (φ.toFun a) (B.map φ.toFun) ↔ v ∈ affineSpan a B := by
  rw [mem_affineSpan_iff, mem_affineSpan_iff, span_map, ← φ.map_xor, List.mem_map]
  constructor
  · rintro ⟨w, hw, heq⟩
    have := φ.injective heq
    rwa [← this]
  · intro h
    exact ⟨Pauli.xor a v, h, rfl⟩

end SymplecticMap

end Paper2Bounds
