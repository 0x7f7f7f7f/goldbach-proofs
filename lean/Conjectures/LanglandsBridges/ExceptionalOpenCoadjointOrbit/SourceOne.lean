import Mathlib

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Common.lean
SHA256 a8c039fadcae503280d71ac0861f4158c1a821e68b6b86365f635fb58b236e69
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev Slot (r n : ℕ) := Fin r ⊕ (Bool × Fin n)
variable {p r n : ℕ}

def len (p : ℕ) (i : Fin r) := if p = 2 ∧ i.val = 1 then (3 : ℤ) else 1
def edge (i j : Fin r) :=
  (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
  (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)
def B (p : ℕ) (x y : Vec r) : ℤ :=
  (∑ i, len p i * x i * y i) -
  (∑ i : Fin r, ∑ j : Fin r, if edge i j then len p j * x i * y j else 0)
def ht (x : Vec r) := ∑ i, x i
def e (i : Fin r) : Vec r := fun j => if i = j then 1 else 0
def Good (p : ℕ) (a : Fin n → Vec r) : Prop :=
  Function.Injective a ∧ (∀ v : Vec r, (v ∈ Set.range a ↔
    (∀ i, 0 ≤ v i) ∧ (B p v v = 1 ∨ (p = 2 ∧ B p v v = 3))))

variable (a : Fin n → Vec r)

def root : Slot r n → Vec r := Sum.elim (fun _ => 0)
    (fun t => if t.1 then a t.2 else -(a t.2))
def isRoot (v : Vec r) := v ∈ Set.range a ∨ -v ∈ Set.range a
def wt (i : Fin n) := (ht (a i)).toNat
def ow (j : Slot r n) := (1 - ht (root a j)).toNat

variable {S : Type} [CommRing S]

def step (p : ℕ) (i : Fin n) (t : S) : Matrix (Slot r n) (Slot r n) S :=
  let u := a i
  Matrix.of fun l j : Slot r n =>
    let v := root a j
    (if l = j then (1 : S) else 0) +
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : S) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q =>
              let z := u q * len p q / B p u u
              (-(z : S) * t)
          | Sum.inr _ => if root a l = u then t ^ 2 else 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : S := if B p u v % 2 = 0 then 1 else -1
          ∑ d ∈ Finset.Icc (1 : ℕ) 3,
            if root a l = v + d • u then sign * (Nat.choose (b + d) d : S) * t ^ d
            else 0

def gen (S : Type) [CommRing S] (p : ℕ) (i : Fin n) : Matrix (Slot r n) (Slot r n) S :=
  let u := a i
  Matrix.of fun l j : Slot r n =>
    let v := root a j
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : S) else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q => -(↑(u q * len p q / B p u u) : S)
          | Sum.inr _ => 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : S := if B p u v % 2 = 0 then 1 else -1
          if root a l = v + (1 : ℕ) • u then sign * (Nat.choose (b + 1) 1 : S) else 0

def word (p : ℕ) (x : Fin n → S) := (List.ofFn (fun i => step a p i (x i))).prod

def xi (S : Type) [CommRing S] (j : Slot r n) : S := if ht (root a j) = 1 then 1 else 0

def phi (p : ℕ) (x : Fin n → S) (j : Slot r n) :=
  ∑ l : Slot r n, if ht (root a l) = 1 then word a p x l j - (if l = j then 1 else 0) else 0

def tangent (S : Type) [CommRing S] (p : ℕ) (i : Fin n) (j : Slot r n) :=
  ∑ l : Slot r n, xi a S l * gen a S p i l j

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Basic.lean
SHA256 c43894801f4979ee3bdd2571c2e8bf49fcf2f731b5bfb60c5d3e784eb54f438b
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r}

theorem ht_zero : ht (0 : Vec r) = 0 := by
  simp [ht]

theorem ht_add (x y : Vec r) : ht (x + y) = ht x + ht y := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

theorem ht_neg (x : Vec r) : ht (-x) = -ht x := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

theorem ht_nsmul (d : ℕ) (x : Vec r) : ht (d • x) = (d : ℤ) * ht x := by
  simp only [ht, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]

theorem ht_e (b : Fin r) : ht (e b) = 1 := by
  simp [ht, e]

theorem root_neg (a : Fin n → Vec r) (i : Fin n) :
    root a (.inr (false, i)) = -a i := rfl

theorem root_pos (a : Fin n → Vec r) (i : Fin n) :
    root a (.inr (true, i)) = a i := rfl

theorem root_cart (a : Fin n → Vec r) (b : Fin r) :
    root a (.inl b) = 0 := rfl

theorem pos_nonneg (ha : Good p a) (i : Fin n) (b : Fin r) : 0 ≤ a i b :=
  ((ha.2 (a i)).mp ⟨i, rfl⟩).1 b

theorem pos_ne (ha : Good p a) (i : Fin n) : a i ≠ 0 := by
  have hn := ((ha.2 (a i)).mp ⟨i, rfl⟩).2
  intro he
  rw [he] at hn
  simp [B] at hn

theorem ht_pos (ha : Good p a) (i : Fin n) : 0 < ht (a i) := by
  have hn : 0 ≤ ht (a i) := Finset.sum_nonneg fun j _ => pos_nonneg ha i j
  refine lt_of_le_of_ne hn ?_
  intro he
  apply pos_ne ha i
  funext j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => pos_nonneg ha i b)).mp
    he.symm j (Finset.mem_univ j)

theorem ht_wt (ha : Good p a) (i : Fin n) : ht (a i) = (wt a i : ℤ) :=
  (Int.toNat_of_nonneg (ht_pos ha i).le).symm

theorem wt_pos (ha : Good p a) (i : Fin n) : 0 < wt a i := by
  have hh := ht_pos ha i
  rw [ht_wt ha] at hh
  exact_mod_cast hh

theorem root_unique (ha : Good p a) {l j : Slot r n}
    (heq : root a l = root a j) (hne : root a j ≠ 0) : l = j := by
  rcases l with b | ⟨s, i⟩
  · exact (hne (heq.symm.trans (root_cart a b))).elim
  rcases j with b | ⟨t, k⟩
  · exact (hne (root_cart a b)).elim
  have hi := ht_pos ha i
  have hk := ht_pos ha k
  have he := congrArg ht heq
  cases s <;> cases t
  · exact congrArg (fun m => Sum.inr (false, m)) (ha.1 (neg_inj.mp heq))
  · rw [root_neg, root_pos, ht_neg] at he
    omega
  · rw [root_pos, root_neg, ht_neg] at he
    omega
  · exact congrArg (fun m => Sum.inr (true, m)) (ha.1 heq)

private theorem ht_one_pos (x : Vec r) (hx : ∀ i, 0 ≤ x i) (hh : ht x = 1) :
    ∃ b : Fin r, x = e b := by
  have hn : ∑ i, x i ≠ 0 := hh.trans_ne one_ne_zero
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hm (i : Fin r) : 0 ≤ x i - e b i := by
    have hp := hx i
    by_cases h : b = i
    · subst i
      rw [e, ite_eq_left rfl]
      omega
    · rw [e, ite_eq_right h, sub_zero]
      exact hp
  have hs : ∑ i, (x i - e b i) = 0 := by
    rw [Finset.sum_sub_distrib]
    change ht x - ht (e b) = 0
    rw [hh, ht_e, sub_self]
  refine ⟨b, funext fun i => sub_eq_zero.mp ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm j)).mp hs i (Finset.mem_univ i)

theorem ht_one_iff (ha : Good p a) {j : Slot r n} :
    ht (root a j) = 1 ↔ ∃ b : Fin r, root a j = e b := by
  constructor
  · intro hh
    rcases j with b | ⟨s, i⟩
    · rw [root_cart, ht_zero] at hh
      omega
    cases s
    · have hp := ht_pos ha i
      rw [root_neg, ht_neg] at hh
      omega
    · exact ht_one_pos (a i) (pos_nonneg ha i) hh
  · rintro ⟨b, hb⟩
    rw [hb, ht_e]

private theorem B_simple (p : ℕ) (b : Fin r) : B p (e b) (e b) = len p b := by
  have hn : ¬ edge b b := by
    simp only [edge, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hz (i j : Fin r) : (if edge i j then len p j * e b i * e b j else 0) = 0 := by
    by_cases hi : b = i
    · subst i
      by_cases hj : b = j
      · subst j
        exact ite_eq_right hn
      · simp [e, hj]
    · simp [e, hi]
  simp only [B, hz, Finset.sum_const_zero, sub_zero]
  simp [e, mul_ite]

theorem simple_mem (ha : Good p a) (b : Fin r) : e b ∈ Set.range a := by
  apply (ha.2 _).mpr
  constructor
  · intro i
    unfold e
    split <;> omega
  · rw [B_simple, len]
    split <;> omega

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Data.lean
SHA256 8721f666d4de787b89b8e33abc11cfce5eeccaa5e86506662671d1330cbf3a09
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

def combo {S : Type} [CommRing S] (x : Fin n → S) :=
  ∑ i, x i • gen a S p i

def br (i j l : Fin n) : ℤ :=
  if a l = a i + a j then
    let b := ((Finset.range 3).filter (fun m => isRoot a (a j - (m + 1) • a i))).card
    (if B p (a i) (a j) % 2 = 0 then 1 else -1) * (b + 1 : ℕ)
  else 0

def Regular (S : Type) [CommRing S] : Prop :=
  ∀ i, p + 1 ≤ wt a i →
  (step a p i (X : Polynomial S)).map derivative =
    (gen a S p i).map C * step a p i X

def Raise (S : Type) [CommRing S] : Prop :=
  ∀ i j, p + 1 ≤ wt a j → ∀ t : S,
    step a p i t * gen a S p j =
      (gen a S p j + t • combo a p (fun l => (br a p i j l : S))) * step a p i t

def Supported {S : Type} [Zero S] (d : ℕ) (x : Fin n → S) :=
  ∀ i, wt a i ≠ d → x i = 0

def RankOK (k : Type) [Field k] (q : Fin n) : Prop :=
  ∀ x : Fin n → k, x q = 0 → (∀ j, ∑ i, tangent a k p i j * x i = 0) → x = 0

def TopOK (k : Type) [Field k] : Prop :=
  ∃ x : Fin n → k, (∀ j, ow a j < p * (p + 1) → phi a p x j = 0) ∧
    ∃ j, phi a p x j ≠ 0

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Flow.lean
SHA256 f136f7f82044cb0c2945d1682a10d90bf8ac02bb198762a3f16ceef2e6a32926
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)
variable {S : Type} [CommRing S]

def move (i : Fin n) (t : S) (v : Fin n → S) (l : Fin n) :=
  v l + t * ∑ j, v j * (br a p i j l : S)

def speed (x v : Fin n → S) : List (Fin n) → Fin n → S
  | [] => 0
  | i :: L => Pi.single i (v i) + move a p i (x i) (speed x v L)

def order (n : ℕ) := List.ofFn (id : Fin n → Fin n)

def Tall (v : Fin n → S) := ∀ i, wt a i < p + 1 → v i = 0

def Fill {I S : Type} [AddCommGroup S] (w : I → ℕ) (f : (I → S) → I → S) : Prop :=
  ∀ (x y : I → S) (i : I), (∀ j, w j < w i → x j = y j) → f x i - x i = f y i - y i

def arc (c : Fin n → S) (i : Fin n) : Polynomial S :=
  if p + 1 ∣ wt a i then C (c i) * X ^ (wt a i / (p+1)) else 0

def vel (c : Fin n → S) (i : Fin n) : Polynomial S :=
  derivative (arc a p c i)

def cvs (c : Fin n → S) (i : Fin n) : S :=
  if p + 1 ∣ wt a i then c i else 0
def dvs (c : Fin n → S) (i : Fin n) : S :=
  ((wt a i / (p+1) : ℕ) : S) * cvs a p c i

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Chart.lean
SHA256 48fd81e018d90ade77b88b1077fd84258438487791742720e412d3e022bdd776
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [Algebra k S]

def ev (f : J → MvPolynomial I k) (x : I → k) (j : J) := eval x (f j)
def evA (f : J → MvPolynomial I k) (x : I → S) (j : J) :=
  eval₂Hom (algebraMap k S) x (f j)

def sc (w : I → ℕ) (s : k) (x : I → k) (i : I) := s ^ w i * x i
def dif (x v : I → k) (f : MvPolynomial I k) :=
  Polynomial.eval 0 (Polynomial.derivative
    (aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) f))

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

def pol (k : Type) [Field k] : Slot r n → MvPolynomial (Fin n) k :=
  phi a p (fun i => X i)
def mat (k : Type) [Field k] := word a p (fun i => (X i : MvPolynomial (Fin n) k))

def Project (q : Fin n) (P : Fin n → Slot r n → k) : Prop :=
  (∀ i j, wt a i ≠ ow a j → P i j = 0) ∧
  (∀ x : Fin n → k, x q = 0 → ∀ i, i ≠ q →
    ∑ j, P i j * (∑ l, tangent a k p l j * x l) = x i)

def chart (q : Fin n) (P : Fin n → Slot r n → k) (i : Fin n) : MvPolynomial (Fin n) k :=
  if i = q then X q else ∑ j, C (P i j) * pol a p k j

def rwgt (q : Fin n) (i : Fin n) := 2 * wt a i + (if i = q then 0 else 1)

def Joint (q : Fin n) (b : Fin n → k) : Prop :=
  wt a q = p+1 ∧ Supported a (p+1) b ∧ b q = 1 ∧
    Matrix.vecMul (xi a k) (combo a p b) = 0

def compP (f : J → MvPolynomial I k) (D : I → MvPolynomial I k)
    (j : J) : MvPolynomial I k := aeval D (f j)
def Inv (C D : I → MvPolynomial I k) : Prop :=
  ∀ x, ev C (ev D x) = x ∧ ev D (ev C x) = x

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Descent.lean
SHA256 0b115d0a82d8c78fdb8ce6c0b33c88348f70d3e9e44a4ca6d31dc6c422acc120
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [DecidableEq I]
def zap (q : I) (x : I → S) (i : I) := if i = q then 0 else x i
def line (q : I) (t : S) (i : I) := if i = q then t else 0
def power (p : ℕ) (q : I) (x : I → S) (i : I) := if i = q then x i ^ p else x i

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)

def newwt (i : Fin n) := if i = q then p * (p+1) else wt a i

def Exc (F : Slot r n → MvPolynomial (Fin n) k) (j : Slot r n) : k :=
  if ow a j = p * (p+1) then ev F (line q 1) j else 0

def Descent (F : Slot r n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (x : Fin n → k) (j : Slot r n),
    ev F x j = ev F (zap q x) j + Exc a p q F j * x q ^ p

def emb (F : Slot r n → MvPolynomial (Fin n) k) (j : Slot r n) : MvPolynomial (Fin n) k :=
  aeval (zap q (fun i => (X i : MvPolynomial (Fin n) k))) (F j) + C (Exc a p q F j) * X q

def Kernel (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra k T], ∀ x : Fin n → T,
    ((∀ j, evA (pol a p k) x j = 0) ↔
      ∃! z : T, z ^ p = 0 ∧ evA D (line q z) = x)

def Additive (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra k T], ∀ z t : T, z ^ p = 0 → t ^ p = 0 →
    word a p (evA D (line q (z+t))) = word a p (evA D (line q z)) * word a p (evA D (line q t))

def ODE (k : Type) [Field k] (D : Fin n → MvPolynomial (Fin n) k)
    (N : Matrix (Slot r n) (Slot r n) k) : Prop :=
  ∀ (x : Fin n → k) (l j : Slot r n),
    eval x (pderiv q (aeval D (mat a p k l j))) = (N * word a p (ev D x)) l j

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Criteria.lean
SHA256 aef72adffa106c78a246b38454ad0e7d6d5643f06699fd0c052d29249cc109d4
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k]

def Criterion : Prop :=
  (∀ i, wt a i < p * (p+1)) ∧
  Regular a p k ∧ Raise a p (Polynomial k) ∧ TopOK a p k ∧
  ∃ q : Fin n, ∃ b : Fin n → k, RankOK a p k q ∧ Joint a p q b

def Result : Prop :=
  ∃ (q : Fin n) (C D : Fin n → MvPolynomial (Fin n) k)
    (E : Slot r n → MvPolynomial (Fin n) k) (R : Fin n → MvPolynomial (Slot r n) k),
    wt a q = p+1 ∧
    (∀ x : Fin n → k,
      ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
      ev (pol a p k) x = ev E (power p q (ev C x))) ∧
    (∀ (s : k) (x : Fin n → k),
      ev C (sc (wt a) s x) = sc (wt a) s (ev C x) ∧
      ev E (sc (newwt a p q) s x) = sc (ow a) s (ev E x)) ∧
    Kernel a p q k D ∧ Additive a p q k D

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Move.lean
SHA256 625953f718274ce4b713afbee29838ad07ffdabe14b365cb91c4be45eb5f6b9b
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r}
variable {S T : Type} [CommRing S] [CommRing T]

theorem br_wt (ha : Good p a) {i j l : Fin n} (hb : br a p i j l ≠ 0) :
    wt a l = wt a i + wt a j := by
  have he : a l = a i + a j := by
    by_contra h
    exact hb (ite_eq_right h)
  unfold wt
  rw [he, ht_add, Int.toNat_add (ht_pos ha i).le (ht_pos ha j).le]

theorem speed_zero (a : Fin n → Vec r) (p : ℕ) (x : Fin n → S) (L : List (Fin n)) :
    speed a p x 0 L = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext l
    simp [speed, ih, move]

theorem speed_map (a : Fin n → Vec r) (p : ℕ) (f : S →+* T)
    (x v : Fin n → S) (L : List (Fin n)) (l : Fin n) :
    f (speed a p x v L l) = speed a p (fun i ↦ f (x i)) (fun i ↦ f (v i)) L l := by
  induction L generalizing l with
  | nil => exact map_zero f
  | cons i L ih =>
    simp only [speed, Pi.add_apply, Pi.single_apply, move, map_add, map_mul, map_sum,
      map_intCast, ih, apply_ite f, map_zero]

private theorem speed_sub_count (ha : Good p a) (x v y u : Fin n → S)
    (L : List (Fin n)) (i : Fin n)
    (hx : ∀ j, wt a j < wt a i → x j = y j)
    (hv : ∀ j, wt a j < wt a i → v j = u j) :
    speed a p x v L i - speed a p y u L i = L.count i • (v i - u i) := by
  induction L generalizing i with
  | nil => simp [speed]
  | cons m L ih =>
    have ht (j : Fin n) (hj : wt a j < wt a i) :
        speed a p x v L j = speed a p y u L j := by
      apply sub_eq_zero.mp
      rw [ih j (fun k hk ↦ hx k (hk.trans hj)) (fun k hk ↦ hv k (hk.trans hj)),
        hv j hj, sub_self, smul_zero]
    have hc : x m * (∑ j, speed a p x v L j * (br a p m j i : S)) =
        y m * (∑ j, speed a p y u L j * (br a p m j i : S)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hb : br a p m j i = 0
      · simp [hb]
      · have hw := br_wt ha hb
        have hm := wt_pos ha m
        have hj := wt_pos ha j
        rw [hx m (by omega), ht j (by omega)]
    rw [speed, speed, Pi.add_apply, Pi.add_apply, move, move, hc]
    by_cases h : m = i
    · subst m
      rw [Pi.single_eq_same, Pi.single_eq_same, List.count_cons_self, succ_nsmul, ← ih i hx hv]
      abel
    · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h), zero_add,
        zero_add, add_sub_add_right_eq_sub, List.count_cons_of_ne h]
      exact ih i hx hv

theorem speed_tall (ha : Good p a) (x : Fin n → S) {v : Fin n → S} (hv : Tall a p v)
    (L : List (Fin n)) : Tall a p (speed a p x v L) := by
  intro i hi
  have h := speed_sub_count ha x v x 0 L i (fun _ _ ↦ rfl) (fun j hj ↦ hv j (hj.trans hi))
  simpa only [speed_zero, Pi.zero_apply, hv i hi, sub_zero, smul_zero] using h

theorem speed_diff (ha : Good p a) (x v y u : Fin n → S) (i : Fin n)
    (hx : ∀ j, wt a j < wt a i → x j = y j)
    (hv : ∀ j, wt a j < wt a i → v j = u j) :
    speed a p x v (order n) i - v i = speed a p y u (order n) i - u i := by
  have hc : (order n).count i = 1 :=
    List.count_eq_one_of_mem (List.nodup_ofFn.mpr Function.injective_id)
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have h := speed_sub_count ha x v y u (order n) i hx hv
  rw [hc, one_smul, sub_eq_sub_iff_add_eq_add] at h
  rw [sub_eq_sub_iff_add_eq_add, h, add_comm (v i)]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Tri.lean
SHA256 9af0b2a8b07ed48e4a162ba58f9fd65d5338d0a99bb2371b0a95334f8dc0be71
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

section Triangular

variable {I S : Type} [AddCommGroup S] {w : I → ℕ} {f : (I → S) → I → S}

private def correction (f : (I → S) → I → S) (y x : I → S) := y - (f x - x)

private theorem correction_agree (hf : Fill w f) (y x z : I → S) (n : ℕ) :
    ∀ i, w i < n → (correction f y)^[n] x i = (correction f y)^[n] z i := by
  induction n with
  | zero => exact fun i h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [correction, Pi.sub_apply]
    exact congrArg (fun a => y i - a) (hf _ _ i fun j hj =>
      ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))

variable [Fintype I]

private def solveFill (w : I → ℕ) (f : (I → S) → I → S) (y : I → S) :=
  (correction f y)^[Finset.univ.sup w + 1] 0

private theorem solveFill_right (hf : Fill w f) (y : I → S) : f (solveFill w f y) = y := by
  have hfix : correction f y (solveFill w f y) = solveFill w f y := by
    unfold solveFill
    rw [← Function.iterate_succ_apply' (correction f y), Function.iterate_succ_apply]
    funext i
    exact correction_agree hf _ _ _ _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  unfold correction at hfix
  exact ((sub_eq_iff_eq_add'.1 hfix).trans (sub_add_cancel _ _)).symm

private theorem solveFill_left (hf : Fill w f) (x : I → S) : solveFill w f (f x) = x := by
  have hfix : correction f (f x) x = x := sub_sub_cancel _ _
  let n := Finset.univ.sup w + 1
  refine Eq.trans ?_ (Function.iterate_fixed hfix n)
  funext i
  exact correction_agree hf _ _ _ _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))

end Triangular

theorem fill_bijective {I S : Type} [Fintype I] [AddCommGroup S] {w : I → ℕ}
    {f : (I → S) → I → S} (hf : Fill w f) : Function.Bijective f :=
  ⟨Function.LeftInverse.injective (solveFill_left hf),
   Function.RightInverse.surjective (solveFill_right hf)⟩

theorem fill_inverse {I k : Type} [Fintype I] [Field k] {w : I → ℕ}
    (C : I → MvPolynomial I k)
    (hf : Fill w (fun x : I → k => fun i => MvPolynomial.eval x (C i))) :
    ∃ D : I → MvPolynomial I k, ∀ x : I → k,
      (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval x (D j)) (C i)) = x ∧
      (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval x (C j)) (D i)) = x := by
  let f := fun x : I → k => fun i => MvPolynomial.eval x (C i)
  let step := fun P : I → MvPolynomial I k => fun i =>
    MvPolynomial.X i - (MvPolynomial.bind₁ P (C i) - P i)
  let D := step^[Finset.univ.sup w + 1] 0
  have he (x : I → k) : (fun i => MvPolynomial.eval x (D i)) = solveFill w f x := by
    let ev := fun P : I → MvPolynomial I k => fun i => MvPolynomial.eval x (P i)
    have h : Function.Semiconj ev step (correction f x) := by
      intro P
      funext i
      simp only [ev, step, correction, f, Pi.sub_apply, map_sub, MvPolynomial.eval_X]
      rw [show MvPolynomial.eval x (MvPolynomial.bind₁ P (C i)) =
          MvPolynomial.eval (fun j => MvPolynomial.eval x (P j)) (C i) from
        MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) x P (C i)]
    have hz : ev 0 = 0 := by funext i; simp [ev]
    exact (h.iterate_right (Finset.univ.sup w + 1) 0).trans (congrArg _ hz)
  refine ⟨D, fun x => ⟨?_, ?_⟩⟩
  · exact (congrArg f (he x)).trans (solveFill_right hf x)
  · exact (he (f x)).trans (solveFill_left hf x)

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Scaling.lean
SHA256 f4ca3a8a0048e60cdf888e0fdfd94edb742cb81336e0f4a254b7a85967284cc1
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

private theorem gen_off_shift (a : Fin n → Vec r) (S : Type) [CommRing S] (p : ℕ)
    (i : Fin n) (l j : Slot r n) (h : root a l ≠ root a j + a i) :
    gen a S p i l j = 0 := by
  cases j with
  | inl b =>
    rw [root_cart, zero_add] at h
    simp [gen, h]
  | inr t =>
    by_cases he : root a (.inr t) = -a i
    · rw [he, neg_add_cancel] at h
      cases l with
      | inl b => exact (h (root_cart a b)).elim
      | inr z => simp [gen, he]
    · simp [gen, he, h]

theorem tangent_support (ha : Good p a) (S : Type) [CommRing S] (i : Fin n)
    (j : Slot r n) (h : wt a i ≠ ow a j) : tangent a S p i j = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : ht (root a l) = 1
  · rw [xi, ite_eq_left hl, one_mul]
    apply gen_off_shift
    intro he
    rw [he, ht_add, ht_wt ha] at hl
    apply h
    unfold ow
    omega
  · rw [xi, ite_eq_right hl, zero_mul]

private def ScaleEntry (s : S) (d : ℤ) (x y : S) : Prop :=
  (d < 0 → x = 0) ∧ y = s ^ d.toNat * x

private theorem ScaleEntry.zero (s : S) (d : ℤ) : ScaleEntry s d 0 0 :=
  ⟨fun _ => rfl, (mul_zero _).symm⟩

private theorem ScaleEntry.add {s x y u v : S} {d : ℤ}
    (hx : ScaleEntry s d x y) (hu : ScaleEntry s d u v) :
    ScaleEntry s d (x + u) (y + v) := by
  exact ⟨fun h => by rw [hx.1 h, hu.1 h, add_zero], by rw [hx.2, hu.2, mul_add]⟩

private theorem ScaleEntry.sum {ι : Type} {s : S} {d : ℤ} {f g : ι → S} {L : Finset ι}
    (h : ∀ i ∈ L, ScaleEntry s d (f i) (g i)) :
    ScaleEntry s d (∑ i ∈ L, f i) (∑ i ∈ L, g i) := by
  refine ⟨fun hd => Finset.sum_eq_zero fun i hi => (h i hi).1 hd, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

private theorem ScaleEntry.mul {s x y u v : S} {d e : ℤ}
    (hx : ScaleEntry s d x y) (hu : ScaleEntry s e u v) :
    ScaleEntry s (d + e) (x * u) (y * v) := by
  rw [hx.2, hu.2]
  by_cases hd : d < 0
  · rw [hx.1 hd, mul_zero, zero_mul, zero_mul]
    exact ScaleEntry.zero _ _
  by_cases he : e < 0
  · rw [hu.1 he, mul_zero, mul_zero, mul_zero]
    exact ScaleEntry.zero _ _
  refine ⟨by omega, ?_⟩
  rw [show (d + e).toNat = d.toNat + e.toNat from by omega, pow_add]
  ring

private theorem scale_monomial (s t c : S) (w k : ℕ) (d : ℤ)
    (h : d = ↑(w * k)) :
    ScaleEntry s d (c * t ^ k) (c * (s ^ w * t) ^ k) := by
  subst d
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_natCast, mul_pow, pow_mul]
  ring

private theorem scale_linear (s t c : S) (w : ℕ) (d : ℤ) (h : d = ↑w) :
    ScaleEntry s d (c * t) (c * (s ^ w * t)) := by
  simpa only [pow_one] using scale_monomial s t c w 1 d (by simpa using h)

private theorem scale_diagonal (a : Fin n → Vec r) (s : S) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (if l = j then 1 else 0) (if l = j then 1 else 0) := by
  by_cases h : l = j
  · subst l
    simp [ScaleEntry]
  · rw [ite_eq_right h]
    exact ScaleEntry.zero _ _

private theorem scale_step (ha : Good p a) (s t : S) (i : Fin n) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (step a p i t l j) (step a p i (s ^ wt a i * t) l j) := by
  simp only [step, Matrix.of_apply]
  refine ScaleEntry.add (scale_diagonal a s l j) ?_
  cases j with
  | inl b =>
    simp only
    by_cases h : root a l = a i
    · rw [ite_eq_left h, ite_eq_left h]
      apply scale_linear
      rw [h, root_cart, ht_zero, sub_zero, ht_wt ha]
    · rw [ite_eq_right h, ite_eq_right h]
      exact ScaleEntry.zero _ _
  | inr z =>
    simp only
    by_cases h : root a (.inr z) = -a i
    · rw [ite_eq_left h, ite_eq_left h]
      cases l with
      | inl b =>
        simp only
        apply scale_linear
        rw [h, root_cart, ht_neg, ht_zero, ht_wt ha]
        omega
      | inr w =>
        simp only
        by_cases hl : root a (.inr w) = a i
        · rw [ite_eq_left hl, ite_eq_left hl]
          have he : ht (root a (.inr w)) - ht (root a (.inr z)) = ↑(wt a i * 2) := by
            rw [hl, h, ht_neg, ht_wt ha]
            omega
          simpa only [one_mul] using scale_monomial s t 1 (wt a i) 2 _ he
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact ScaleEntry.zero _ _
    · rw [ite_eq_right h, ite_eq_right h]
      apply ScaleEntry.sum
      intro d _
      by_cases hd : root a l = root a (.inr z) + d • a i
      · rw [ite_eq_left hd, ite_eq_left hd]
        apply scale_monomial
        rw [hd, ht_add, ht_nsmul, ht_wt ha, Nat.cast_mul]
        ring
      · rw [ite_eq_right hd, ite_eq_right hd]
        exact ScaleEntry.zero _ _

private theorem scale_word (ha : Good p a) (x : Fin n → S) (s : S) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (word a p x l j) (word a p (fun i => s ^ wt a i * x i) l j) := by
  suffices hs : ∀ L : List (Fin n), ∀ l j : Slot r n,
      ScaleEntry s (ht (root a l) - ht (root a j))
        ((L.map (fun i => step a p i (x i))).prod l j)
        ((L.map (fun i => step a p i (s ^ wt a i * x i))).prod l j) by
    simpa only [List.map_ofFn, Function.comp_def, word] using
      hs (List.ofFn fun i : Fin n => i) l j
  intro L
  induction L with
  | nil =>
    intro u v
    simpa only [List.map_nil, List.prod_nil, Matrix.one_apply] using scale_diagonal a s u v
  | cons i L ih =>
    intro u v
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply ScaleEntry.sum
    intro b _
    have h := (scale_step ha s (x i) i u b).mul (ih b v)
    rwa [sub_add_sub_cancel] at h

theorem phi_scale (ha : Good p a) (x : Fin n → S) (s : S) (j : Slot r n) :
    phi a p (fun i => s ^ wt a i * x i) j = s ^ ow a j * phi a p x j := by
  rw [phi, phi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1
  · have hw := (scale_word ha x s l j).2
    have hd := (scale_diagonal a s l j).2
    rw [h] at hw hd
    rw [ite_eq_left h, ite_eq_left h, mul_sub, ow, hw]
    exact congrArg (fun t => s ^ (1 - ht (root a j)).toNat * word a p x l j - t) hd
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Filtered.lean
SHA256 8d430ef02c1e389e9c846be7fc44700a2fc42acc6e8dc8f2343759d0c839b8b6
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

namespace Filtered

/-- A matrix with no entries below the specified increase in root height. -/
def Up (a : Fin n → Vec r) (d : ℤ) (A : Matrix (Slot r n) (Slot r n) S) : Prop :=
  ∀ l j, ht (root a l) - ht (root a j) < d → A l j = 0

variable {d b : ℤ} {A B C U V W : Matrix (Slot r n) (Slot r n) S}

theorem Up.zero : Up a d (0 : Matrix (Slot r n) (Slot r n) S) :=
  fun _ _ _ => rfl

theorem Up.lower (h : Up a d A) (hb : b ≤ d) : Up a b A :=
  fun l j he => h l j (he.trans_le hb)

theorem Up.add (h : Up a d A) (g : Up a d B) : Up a d (A + B) := by
  intro l j he
  rw [Matrix.add_apply, h l j he, g l j he, add_zero]

theorem Up.sub (h : Up a d A) (g : Up a d B) : Up a d (A - B) := by
  intro l j he
  rw [Matrix.sub_apply, h l j he, g l j he, sub_zero]

theorem Up.smul (h : Up a d A) (c : S) : Up a d (c • A) := by
  intro l j he
  rw [Matrix.smul_apply, h l j he, smul_zero]

theorem Up.mul (h : Up a d A) (g : Up a b B) : Up a (d + b) (A * B) := by
  intro l j he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hlt : ht (root a l) - ht (root a m) < d
  · rw [h l m hlt, zero_mul]
  · rw [g m j (by omega), mul_zero]

theorem Up.prod (h : Up a 1 (A - 1)) (g : Up a 1 (B - 1)) :
    Up a 1 (A * B - 1) := by
  rw [show A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) by noncomm_ring]
  exact (h.add g).add ((h.mul g).lower (by norm_num))

/-- A and B have identity constant part. Their difference is C through height d,
and C itself has no entries of smaller height. -/
def Approx (a : Fin n → Vec r) (d : ℤ) (A B C : Matrix (Slot r n) (Slot r n) S) :=
  Up a 1 (A - 1) ∧ Up a 1 (B - 1) ∧ Up a d C ∧ Up a (d + 1) (A - B - C)

theorem Approx.diff (h : Approx a d A B C) : Up a d (A - B) := by
  have h' := (h.2.2.2.lower (show d ≤ d + 1 by omega)).add h.2.2.1
  rwa [sub_add_cancel] at h'

theorem Approx.prod (h : Approx a d A B C) (g : Approx a d U V W) :
    Approx a d (A * U) (B * V) (C + W) := by
  refine ⟨h.1.prod g.1, h.2.1.prod g.2.1, h.2.2.1.add g.2.2.1, ?_⟩
  rw [show A * U - B * V - (C + W) =
      (A - B - C) + (U - V - W) + (A - B) * (U - 1) + (B - 1) * (U - V) by
    noncomm_ring]
  have hx := h.2.1.mul g.diff
  rw [add_comm 1 d] at hx
  exact ((h.2.2.2.add g.2.2.2).add (h.diff.mul g.1)).add hx

theorem gen_up (a : Fin n → Vec r) (p : ℕ) (i : Fin n) :
    Up a (ht (a i)) (gen a S p i) := by
  intro l j hlt
  have hoff : root a l ≠ root a j + a i := by
    intro he
    rw [he, ht_add] at hlt
    omega
  cases j with
  | inl q =>
    rw [root_cart, zero_add] at hoff
    simp [gen, hoff]
  | inr z =>
    by_cases h : root a (.inr z) = -a i
    · rw [h, neg_add_cancel] at hoff
      cases l with
      | inl q => exact (hoff (root_cart a q)).elim
      | inr w => simp [gen, h]
    · simp [gen, h, hoff]

theorem step_remainder (ha : Good p a) (i : Fin n) (x : S) :
    Up a (ht (a i) + 1) (step a p i x - 1 - x • gen a S p i) := by
  intro l j hlt
  have hi := ht_pos ha i
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    step, gen, Matrix.of_apply, add_sub_cancel_left, sub_eq_zero]
  cases j with
  | inl q => simp [mul_ite, mul_comm]
  | inr z =>
    simp only
    by_cases h : root a (.inr z) = -a i
    · rw [ite_eq_left h, ite_eq_left h]
      cases l with
      | inl q => simp [mul_comm]
      | inr w =>
        have hne : root a (.inr w) ≠ a i := by
          intro he
          rw [he, h, ht_neg] at hlt
          omega
        simp [hne]
    · rw [ite_eq_right h, ite_eq_right h]
      rw [Finset.sum_eq_single_of_mem 1 (by simp)]
      · simp [mul_ite, mul_comm]
      · intro m hm hm1
        have hm2 : (1 : ℤ) < m := by
          have hm0 := (Finset.mem_Icc.mp hm).1
          omega
        have hne : root a l ≠ root a (.inr z) + m • a i := by
          intro he
          rw [he, ht_add, ht_nsmul] at hlt
          have := Int.mul_lt_mul_of_pos_right hm2 hi
          omega
        exact ite_eq_right hne

theorem step_up (ha : Good p a) (i : Fin n) (x : S) :
    Up a 1 (step a p i x - 1) := by
  have hi := ht_pos ha i
  have h := ((step_remainder ha i x).lower (show (1 : ℤ) ≤ ht (a i) + 1 by omega)).add
    (((gen_up a p i).smul x).lower (by omega))
  rwa [sub_add_cancel] at h

theorem step_approx (ha : Good p a) (i : Fin n) (x y : S) {m : ℕ}
    (he : wt a i < m → x = y) :
    Approx a m (step a p i x) (step a p i y) ((x - y) • gen a S p i) := by
  refine ⟨step_up ha i x, step_up ha i y, ?_⟩
  by_cases h : wt a i < m
  · rw [he h, sub_self, zero_smul, sub_self, sub_zero]
    exact ⟨Up.zero, Up.zero⟩
  have hi : (m : ℤ) ≤ ht (a i) := by rw [ht_wt ha]; omega
  refine ⟨((gen_up a p i).smul (x - y)).lower hi, ?_⟩
  have h' := (step_remainder ha i x).sub (step_remainder ha i y)
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← sub_smul] at h'
  exact h'.lower (by omega)

theorem word_approx (ha : Good p a) (x y : Fin n → S) {m : ℕ}
    (he : ∀ i, wt a i < m → x i = y i) :
    Approx a m (word a p x) (word a p y) (∑ i, (x i - y i) • gen a S p i) := by
  suffices h : ∀ L : List (Fin n), Approx a m
      (L.map (fun i => step a p i (x i))).prod
      (L.map (fun i => step a p i (y i))).prod
      (L.map (fun i => (x i - y i) • gen a S p i)).sum by
    simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, word] using
      h (List.ofFn fun i : Fin n => i)
  intro L
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Approx, sub_self]
    exact ⟨Up.zero, Up.zero, Up.zero, Up.zero⟩
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (step_approx ha i (x i) (y i) (he i)).prod ih

end Filtered

theorem word_diff (ha : Good p a) (x y : Fin n → S) (l j : Slot r n) {m : ℕ}
    (he : ∀ i, wt a i < m → x i = y i)
    (hl : ht (root a l) - ht (root a j) ≤ (m : ℤ)) :
    word a p x l j - word a p y l j = ∑ i, (x i - y i) * gen a S p i l j := by
  have h := (Filtered.word_approx ha x y he).2.2.2 l j (by omega)
  simpa only [Matrix.sub_apply, sub_eq_zero, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using h

theorem phi_diff (ha : Good p a) (x y : Fin n → S) (j : Slot r n)
    (he : ∀ i, wt a i < ow a j → x i = y i) :
    phi a p x j - phi a p y j = ∑ i, tangent a S p i j * (x i - y i) := by
  calc
    _ = ∑ l, xi a S l * ∑ i, (x i - y i) * gen a S p i l j := by
      rw [phi, phi, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : ht (root a l) = 1
      · have hb : ht (root a l) - ht (root a j) ≤ (ow a j : ℤ) := by
          rw [hl, ow]
          omega
        rw [ite_eq_left hl, ite_eq_left hl, sub_sub_sub_cancel_right, xi, ite_eq_left hl,
          one_mul, word_diff ha x y l j he hb]
      · rw [ite_eq_right hl, ite_eq_right hl, sub_zero, xi, ite_eq_right hl, zero_mul]
    _ = _ := by
      simp only [tangent, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ring

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicCommon.lean
SHA256 2af666cbd3cbfc3079992998e29030bd3f9dedb49796d58b4498bd99152b4888
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

abbrev I := Fin 8
abbrev L := I → ℤ

def D (a b : L) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

def e (i : I) : L := fun j => if i = j then 1 else 0
abbrev Rt (a : L) : Prop := D a a = 1
abbrev Root := {a : L // Rt a}

def ip (a b : L) := D a b + D b a
def refl (a b : L) := b - ip a b • a
def ht (a : L) := ∑ i, a i
def wt (κ : I → ℕ) (a : L) := ∑ i, a i * (κ i : ℤ)
def beta : L := ![3,2,2,1,2,1,0,0]
def sign (K : Type) [CommRing K] (a b : L) : K := if D a b % 2 = 0 then 1 else -1

abbrev Space (K : Type) := (I → K) × (Root → K)
abbrev Op (K : Type) [CommRing K] := Module.End K (Space K)

def coord {K : Type} [CommRing K] (v : Space K) (a : L) : K :=
  if h : Rt a then v.2 ⟨a,h⟩ else 0

def cart {K : Type} [CommRing K] (h : I → K) : Space K := (h, 0)

def cor (K : Type) [CommRing K] (a : L) : Space K := cart (fun i => (a i : K))

def rv (K : Type) [CommRing K] (a : L) : Space K :=
  (0, fun b => if b.val = a then 1 else 0)

def xi (K : Type) [CommRing K] : Space K := ∑ i, rv K (-e i)

def charge {K : Type} [CommRing K] (a : L) (h : I → K) : K :=
  ∑ i, (ip a (e i) : K) * h i

def cut {K : Type} [CommRing K] (κ : I → ℕ) (d : ℤ) (v : Space K) : Prop :=
  ∀ a : L, Rt a → d < wt κ a → coord v a = 0

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicOperators.lean
SHA256 769c84c3fc1e5bd2fc6c25fb813a25a1eceadf07c50429da50fb43d224decacc
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

theorem coord_rt (v : Space K) {a : L} (ha : Rt a) : coord v a = v.2 ⟨a,ha⟩ := by
  rw [coord, dite_eq_left ha]

theorem coord_not (v : Space K) {a : L} (ha : ¬ Rt a) : coord v a = 0 := by
  rw [coord, dite_eq_right ha]

@[simp] theorem coord_zero (a : L) : coord (0 : Space K) a = 0 := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_add (x y : Space K) (a : L) :
    coord (x + y) a = coord x a + coord y a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_neg (x : Space K) (a : L) : coord (-x) a = -coord x a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_sub (x y : Space K) (a : L) :
    coord (x - y) a = coord x a - coord y a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_smul (t : K) (x : Space K) (a : L) :
    coord (t • x) a = t * coord x a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_cart (h : I → K) (a : L) : coord (cart h) a = 0 := by
  by_cases ha : Rt a <;> simp [coord, ha, cart]

theorem coord_rv (K : Type) [CommRing K] (a : L) {b : L} (hb : Rt b) :
    coord (rv K a) b = if b = a then 1 else 0 := by
  rw [coord_rt _ hb]
  rfl

theorem coord_sum {α : Type} (s : Finset α) (f : α → Space K) (a : L) :
    coord (∑ i ∈ s, f i) a = ∑ i ∈ s, coord (f i) a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coord_add, ih]

theorem space_ext {x y : Space K} (h : ∀ i, x.1 i = y.1 i)
    (g : ∀ a, Rt a → coord x a = coord y a) : x = y := by
  refine Prod.ext (funext h) (funext ?_)
  rintro ⟨a, ha⟩
  have t := g a ha
  rwa [coord_rt _ ha, coord_rt _ ha] at t

@[simp] theorem charge_zero (a : L) : charge a (0 : I → K) = 0 := by
  simp [charge]

@[simp] theorem charge_add (a : L) (h h' : I → K) :
    charge a (h+h') = charge a h + charge a h' := by
  simp [charge, mul_add, Finset.sum_add_distrib]

@[simp] theorem charge_smul (a : L) (t : K) (h : I → K) :
    charge a (t • h) = t * charge a h := by
  simp [charge, Finset.mul_sum, mul_left_comm]

def rootOp (K : Type) [CommRing K] (a : L) : Op K where
  toFun v := ((fun i => -(coord v (-a) * (a i : K))),
    fun b => (if b.val = a then -charge a v.1 else 0) +
      sign K a (b.val - a) * coord v (b.val - a))
  map_add' x y := by
    apply Prod.ext
    · funext i
      simp [add_mul, add_comm]
    · funext b
      by_cases h : b.val = a <;> simp [h, mul_add]
      ring
  map_smul' t x := by
    apply Prod.ext
    · funext i
      simp [mul_assoc]
    · funext b
      by_cases h : b.val = a <;> simp [h] <;> ring

def torOp (h : I → K) : Op K where
  toFun v := (0, fun b => charge b.val h * v.2 b)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [mul_add]
  map_smul' t x := by
    apply Prod.ext <;> funext i <;> simp [mul_left_comm]

def quad (K : Type) [CommRing K] (a : L) : Op K where
  toFun v := coord v (-a) • rv K a
  map_add' x y := by simp [add_smul]
  map_smul' t x := by simp [smul_smul]

def x (a : L) (z : K) : Op K := 1 + z • rootOp K a + z ^ 2 • quad K a

theorem x_apply (a : L) (z : K) (v : Space K) :
    x a z v = v + z • rootOp K a v + z ^ 2 • (coord v (-a) • rv K a) := rfl

theorem coord_rootOp (a : L) (v : Space K) {b : L} (hb : Rt b) :
    coord (rootOp K a v) b = (if b = a then -charge a v.1 else 0) +
      sign K a (b - a) * coord v (b - a) := by
  rw [coord_rt _ hb]
  rfl

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicLattice.lean
SHA256 826ca1c9ea3c8727e7ab1a2f71cb07b027820d1e273af7384c4a4aa94925bcf1
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

theorem D_add_left (a b c : L) : D (a + b) c = D a c + D b c := by
  simp only [D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

theorem D_add_right (a b c : L) : D a (b + c) = D a b + D a c := by
  simp only [D, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem D_smul_left (z : ℤ) (a b : L) : D (z • a) b = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_assoc]

theorem D_smul_right (z : ℤ) (a b : L) : D a (z • b) = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_left_comm _ z]

theorem D_neg_left (a b : L) : D (-a) b = -D a b := by
  simpa using D_smul_left (-1) a b

theorem D_neg_right (a b : L) : D a (-b) = -D a b := by
  simpa using D_smul_right (-1) a b

theorem D_sub_left (a b c : L) : D (a - b) c = D a c - D b c := by
  rw [sub_eq_add_neg, D_add_left, D_neg_left, sub_eq_add_neg]

theorem D_sub_right (a b c : L) : D a (b - c) = D a b - D a c := by
  rw [sub_eq_add_neg, D_add_right, D_neg_right, sub_eq_add_neg]

theorem D_zero_left (a : L) : D 0 a = 0 := by simp [D]

theorem D_zero_right (a : L) : D a 0 = 0 := by simp [D]

theorem ip_comm (a b : L) : ip a b = ip b a := by
  exact add_comm _ _

theorem ip_add_left (a b c : L) : ip (a + b) c = ip a c + ip b c := by
  simp only [ip, D_add_left, D_add_right]
  abel

theorem ip_add_right (a b c : L) : ip a (b + c) = ip a b + ip a c := by
  rw [ip_comm, ip_add_left, ip_comm b, ip_comm c]

theorem ip_smul_left (z : ℤ) (a b : L) : ip (z • a) b = z * ip a b := by
  rw [ip, D_smul_left, D_smul_right, ip, mul_add]

theorem ip_smul_right (z : ℤ) (a b : L) : ip a (z • b) = z * ip a b := by
  rw [ip_comm, ip_smul_left, ip_comm b]

theorem ip_neg_left (a b : L) : ip (-a) b = -ip a b := by
  simpa using ip_smul_left (-1) a b

theorem ip_neg_right (a b : L) : ip a (-b) = -ip a b := by
  simpa using ip_smul_right (-1) a b

theorem ip_sub_left (a b c : L) : ip (a - b) c = ip a c - ip b c := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, sub_eq_add_neg]

theorem ip_sub_right (a b c : L) : ip a (b - c) = ip a b - ip a c := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, sub_eq_add_neg]

theorem ip_zero_left (a : L) : ip 0 a = 0 := by
  rw [ip, D_zero_left, D_zero_right, zero_add]

theorem ip_zero_right (a : L) : ip a 0 = 0 := by rw [ip_comm, ip_zero_left]

theorem ht_add (a b : L) : ht (a + b) = ht a + ht b := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

theorem ht_neg (a : L) : ht (-a) = -ht a := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

theorem ht_smul (z : ℤ) (a : L) : ht (z • a) = z * ht a := by
  simp only [ht, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]

theorem wt_add (κ : I → ℕ) (a b : L) : wt κ (a + b) = wt κ a + wt κ b := by
  simp only [wt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem wt_neg (κ : I → ℕ) (a : L) : wt κ (-a) = -wt κ a := by
  simp only [wt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem wt_smul (κ : I → ℕ) (z : ℤ) (a : L) : wt κ (z • a) = z * wt κ a := by
  simp only [wt, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Finset.mul_sum, mul_assoc]

-- Completing squares along the three arms leaves a positive multiple of the central square.
private theorem norm_squares (a : L) : 120 * D a a =
    2 * (a 0) ^ 2 + 30 * (2 * a 1 - a 0) ^ 2 +
    10 * (3 * a 2 - 2 * a 0) ^ 2 + 30 * (2 * a 3 - a 2) ^ 2 +
    3 * (5 * a 4 - 4 * a 0) ^ 2 + 5 * (4 * a 5 - 3 * a 4) ^ 2 +
    10 * (3 * a 6 - 2 * a 5) ^ 2 + 30 * (2 * a 7 - a 6) ^ 2 := by
  simp [D, Fin.sum_univ_succ]
  ring

theorem norm_pos (a : L) (ha : a ≠ 0) : 0 < D a a := by
  by_contra hn
  have hz :
      (a 0) ^ 2 = 0 ∧ (2 * a 1 - a 0) ^ 2 = 0 ∧
      (3 * a 2 - 2 * a 0) ^ 2 = 0 ∧ (2 * a 3 - a 2) ^ 2 = 0 ∧
      (5 * a 4 - 4 * a 0) ^ 2 = 0 ∧ (4 * a 5 - 3 * a 4) ^ 2 = 0 ∧
      (3 * a 6 - 2 * a 5) ^ 2 = 0 ∧ (2 * a 7 - a 6) ^ 2 = 0 := by
    have h := norm_squares a
    have h₀ := sq_nonneg (a 0)
    have h₁ := sq_nonneg (2 * a 1 - a 0)
    have h₂ := sq_nonneg (3 * a 2 - 2 * a 0)
    have h₃ := sq_nonneg (2 * a 3 - a 2)
    have h₄ := sq_nonneg (5 * a 4 - 4 * a 0)
    have h₅ := sq_nonneg (4 * a 5 - 3 * a 4)
    have h₆ := sq_nonneg (3 * a 6 - 2 * a 5)
    have h₇ := sq_nonneg (2 * a 7 - a 6)
    omega
  simp only [sq_eq_zero_iff] at hz
  have hall : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 := by omega
  apply ha
  rcases hall with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

theorem rt_e (i : I) : Rt (e i) := by
  revert i
  decide +kernel

theorem rt_neg {a : L} (h : Rt a) : Rt (-a) := by
  rw [Rt, D_neg_left, D_neg_right, neg_neg]
  exact h

theorem rt_ne_zero {a : L} (h : Rt a) : a ≠ 0 := by
  rintro rfl
  rw [Rt, D_zero_left] at h
  exact zero_ne_one h

theorem ip_self {a : L} (h : Rt a) : ip a a = 2 := by
  unfold Rt at h
  norm_num [ip, h]

private theorem D_root_add {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a + b) (a + b) = 2 + ip a b := by
  unfold Rt at ha hb
  rw [D_add_left, D_add_right, D_add_right, ha, hb, ip]
  omega

private theorem D_root_sub {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a - b) (a - b) = 2 - ip a b := by
  rw [sub_eq_add_neg, D_root_add ha (rt_neg hb), ip_neg_right, sub_eq_add_neg]

theorem ip_bound {a b : L} (ha : Rt a) (hb : Rt b) (hn : b ≠ a) (hm : b ≠ -a) :
    -1 ≤ ip a b ∧ ip a b ≤ 1 := by
  have hp := norm_pos (a + b) (fun h => hm (eq_neg_of_add_eq_zero_right h))
  have hq := norm_pos (a - b) (sub_ne_zero.mpr (Ne.symm hn))
  rw [D_root_add ha hb] at hp
  rw [D_root_sub ha hb] at hq
  omega

theorem rt_add_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a + b) ↔ ip a b = -1 := by
  rw [Rt, D_root_add ha hb]
  omega

theorem rt_sub_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a - b) ↔ ip a b = 1 := by
  rw [Rt, D_root_sub ha hb]
  omega

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicFiniteRoots.lean
SHA256 27980e9c59bad4c7a95d45a51e987185521c82a2ee1813e0a45c3815153a3788
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

theorem root_eq_of_mod_three {K : Type} [CommRing K] [CharP K 3]
    {a b : L} (ha : Rt a) (hb : Rt b) (h : ∀ i : I, (a i : K) = b i) : a = b := by
  have hd (i : I) : ∃ x : ℤ, a i - b i = 3 * x :=
    (CharP.intCast_eq_zero_iff K 3 (a i - b i)).mp (by rw [Int.cast_sub, h i, sub_self])
  choose d hd using hd
  have he : a - b = (3 : ℤ) • d := funext hd
  have hp : 0 ≤ D (a + b) (a + b) := by
    by_cases hz : a + b = 0
    · rw [hz, D_zero_left]
    · exact (norm_pos _ hz).le
  have heq : D (a + b) (a + b) + D (a - b) (a - b) = 4 := by
    simp only [D_add_left, D_add_right, D_sub_left, D_sub_right]
    unfold Rt at ha hb
    omega
  rw [he, D_smul_left, D_smul_right] at heq
  have hz : d = 0 := by
    by_contra hn
    have := norm_pos d hn
    omega
  exact sub_eq_zero.mp (he.trans (by rw [hz, smul_zero]))

theorem finite_roots : Finite Root := by
  apply Finite.of_injective (fun a : Root => fun i : I => (a.val i : ZMod 3))
  intro a b h
  exact Subtype.ext (root_eq_of_mod_three (K := ZMod 3) a.property b.property (congrFun h))

instance rootFinite : Finite Root := finite_roots

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicAd.lean
SHA256 b49d38db8501ed30e27fa35802d1a7ccafbe82628d557e97993f4d4923de6cf9
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

noncomputable instance rootFintype : Fintype Root := Fintype.ofFinite Root

variable {K : Type} [CommRing K]

def ad (v : Space K) : Op K :=
  torOp v.1 + ∑ b : Root, v.2 b • rootOp K b.val

@[simp] theorem torOp_zero (K : Type) [CommRing K] : torOp (0 : I → K) = 0 := by
  ext v <;> simp [torOp]

theorem torOp_add (h h' : I → K) : torOp (h+h') = torOp h + torOp h' := by
  ext v <;> simp [torOp, add_mul]

theorem torOp_smul (t : K) (h : I → K) : torOp (t • h) = t • torOp h := by
  ext v <;> simp [torOp, mul_assoc]

@[simp] theorem ad_zero (K : Type) [CommRing K] : ad (0 : Space K) = 0 := by
  simp [ad]

@[simp] theorem ad_add (u v : Space K) : ad (u+v) = ad u + ad v := by
  simp only [ad, Prod.fst_add, Prod.snd_add, Pi.add_apply, torOp_add, add_smul,
    Finset.sum_add_distrib]
  abel

@[simp] theorem ad_smul (t : K) (v : Space K) : ad (t • v) = t • ad v := by
  simp only [ad, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, torOp_smul, smul_add,
    Finset.smul_sum, smul_eq_mul, mul_smul]

theorem ad_neg (v : Space K) : ad (-v) = -ad v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ad_add, neg_add_cancel, ad_zero]

theorem ad_sub (u v : Space K) : ad (u-v) = ad u - ad v := by
  rw [sub_eq_add_neg, ad_add, ad_neg, sub_eq_add_neg]

theorem ad_sum {α : Type} (s : Finset α) (f : α → Space K) :
    ad (∑ i ∈ s, f i) = ∑ i ∈ s, ad (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ad_add, ih]

theorem ad_cart (h : I → K) : ad (cart h) = torOp h := by simp [ad, cart]

theorem ad_rv (K : Type) [CommRing K] {a : L} (ha : Rt a) : ad (rv K a) = rootOp K a := by
  classical
  rw [ad, Finset.sum_eq_single (⟨a,ha⟩ : Root)]
  · simp [rv]
  · intro b _ h
    have hb : b.val ≠ a := fun h' => h (Subtype.ext h')
    simp [rv,hb]
  · simp

theorem space_decomp (v : Space K) :
    v = cart v.1 + ∑ b : Root, v.2 b • rv K b.val := by
  classical
  apply space_ext
  · intro i
    simp [cart, Prod.fst_sum, rv]
  · intro a ha
    rw [coord_add, coord_cart, coord_sum, zero_add, Finset.sum_eq_single (⟨a,ha⟩ : Root)]
    · rw [coord_smul, coord_rv _ _ ha, ite_eq_left rfl, mul_one, coord_rt _ ha]
    · intro b _ hb
      rw [coord_smul, coord_rv _ _ ha, ite_eq_right (fun h => hb (Subtype.ext h.symm)), mul_zero]
    · simp

theorem op_ext {A B : Op K} (h : ∀ u, A (cart u) = B (cart u))
    (g : ∀ a : L, Rt a → A (rv K a) = B (rv K a)) : A = B := by
  apply LinearMap.ext
  intro v
  rw [space_decomp v, map_add, map_add, h, map_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, map_smul, g b.val b.property]

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicRootAction.lean
SHA256 f5973829c9e999732dcc82b5846afa4ca7a40168a7ba1784c488f5eb54ac9198
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

theorem cor_add (K : Type) [CommRing K] (a b : L) :
    cor K (a + b) = cor K a + cor K b := by
  apply Prod.ext
  · funext i
    simp [cor, cart]
  · simp [cor, cart]

theorem cor_neg (K : Type) [CommRing K] (a : L) :
    cor K (-a) = -cor K a := by
  apply Prod.ext
  · funext i
    simp [cor, cart]
  · simp [cor, cart]

theorem charge_add_left (a b : L) (h : I → K) :
    charge (a + b) h = charge a h + charge b h := by
  simp [charge, ip_add_left, add_mul, Finset.sum_add_distrib]

theorem charge_neg_left (a : L) (h : I → K) :
    charge (-a) h = -charge a h := by
  simp [charge, ip_neg_left, Finset.sum_neg_distrib]

theorem charge_cor (K : Type) [CommRing K] (a b : L) :
    charge a (cor K b).1 = (ip a b : K) := by
  let f : L →+ ℤ := ⟨⟨ip a, ip_zero_right a⟩, ip_add_right a⟩
  have hb : ∑ i, b i • e i = b := by
    funext j
    simp [Finset.sum_apply, e]
  have hip := congrArg f hb
  rw [map_sum] at hip
  change ∑ i, ip a (b i • e i) = ip a b at hip
  simp_rw [ip_smul_right] at hip
  rw [← hip]
  simp [charge, cor, cart, Int.cast_sum, mul_comm]

theorem torOp_cart (h g : I → K) : torOp h (cart g) = 0 := by
  apply Prod.ext
  · rfl
  · funext b
    simp [torOp, cart]

theorem torOp_rv (h : I → K) (a : L) :
    torOp h (rv K a) = charge a h • rv K a := by
  apply Prod.ext
  · simp [torOp, rv]
  · funext b
    by_cases he : b.val = a <;> simp [torOp, rv, he]

theorem rootOp_cart (a : L) (h : I → K) :
    rootOp K a (cart h) = (-charge a h) • rv K a := by
  apply space_ext
  · intro i
    change -(coord (cart h) (-a) * (a i : K)) = _
    simp [rv]
  · intro b hb
    rw [coord_rootOp _ _ hb, coord_smul, coord_rv _ _ hb, coord_cart]
    by_cases he : b = a <;> simp [he, cart]

theorem rootOp_cor (K : Type) [CommRing K] (a b : L) :
    rootOp K a (cor K b) = -(ip a b : K) • rv K a := by
  rw [← charge_cor K a b]
  exact rootOp_cart a (cor K b).1

private theorem coord_rv_src (K : Type) [CommRing K] {b : L} (hb : Rt b) (c : L) :
    coord (rv K b) c = if c = b then 1 else 0 := by
  by_cases hc : Rt c
  · exact coord_rv K b hc
  · have hne : c ≠ b := fun h => hc (h.symm ▸ hb)
    rw [coord_not _ hc, ite_eq_right hne]

theorem rootOp_rv (K : Type) [CommRing K] {a b : L} (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = (if b = -a then -cor K a
      else if Rt (a + b) then sign K a b • rv K (a + b) else 0) := by
  apply space_ext
  · intro i
    change -(coord (rv K b) (-a) * (a i : K)) = _
    rw [coord_rv K b (rt_neg ha)]
    by_cases he : b = -a
    · simp [he, cor, cart]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
      split <;> simp [rv]
  · intro c hc
    rw [coord_rootOp _ _ hc, coord_rv_src K hb]
    have hsub : c - a = b ↔ c = a + b := by rw [sub_eq_iff_eq_add, add_comm b]
    have hz : charge a (rv K b).1 = 0 := charge_zero a
    simp only [hz, neg_zero, ite_self, zero_add, hsub]
    by_cases he : c = a + b
    · have hs : Rt (a + b) := he ▸ hc
      have hn : b ≠ -a := by
        intro h
        apply rt_ne_zero hs
        rw [h, add_neg_cancel]
      rw [ite_eq_left he, ite_eq_right hn, ite_eq_left hs, coord_smul, coord_rv K _ hc,
        ite_eq_left he, hsub.mpr he]
    · rw [ite_eq_right he, mul_zero]
      split_ifs <;> simp [cor, coord_rv K _ hc, he]

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicElementary.lean
SHA256 684935a729058333a9e09c492c17b8dc7fcd9ee32992dec8669d02cdbfe80d56
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

private theorem opp_ne_self {a : L} (ha : Rt a) : -a ≠ a := by
  intro h
  have hi := ip_neg_left a a
  rw [h, ip_self ha] at hi
  omega

private theorem coord_nonpos {K : Type} [CommRing K] {a b : L}
    (ha : Rt a) (hb : Rt b) (h : ip b a ≤ 0) (v : Space K) :
    coord (rootOp K a v) b = 0 := by
  have hn : b ≠ a := by
    intro e
    rw [e, ip_self ha] at h
    omega
  have hm : ¬ Rt (b - a) := by
    rw [rt_sub_iff hb ha]
    omega
  rw [coord_rootOp a v hb, ite_eq_right hn, coord_not _ hm, mul_zero, zero_add]

private theorem coord_opp {K : Type} [CommRing K] {a : L} (ha : Rt a) (v : Space K) :
    coord (rootOp K a v) (-a) = 0 := by
  apply coord_nonpos ha (rt_neg ha) _ v
  rw [ip_neg_left, ip_self ha]
  omega

theorem rootOp_sq (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    rootOp K a * rootOp K a = (2 : K) • quad K a := by
  apply LinearMap.ext
  intro v
  change rootOp K a (rootOp K a v) = (2 : K) • (coord v (-a) • rv K a)
  apply space_ext
  · intro i
    change -(coord (rootOp K a v) (-a) * (a i : K)) = 2 * (coord v (-a) * 0)
    rw [coord_opp ha]
    ring
  · intro b hb
    have hstep : coord (rootOp K a v) (b - a) = 0 := by
      by_cases h : Rt (b - a)
      · apply coord_nonpos ha h _ v
        rw [ip_sub_left, (rt_sub_iff hb ha).mp h, ip_self ha]
        omega
      · exact coord_not _ h
    have hc : (rootOp K a v).1 = (-coord v (-a)) • (cor K a).1 := by
      funext i
      exact (neg_mul _ _).symm
    rw [coord_rootOp a _ hb, hstep, hc, charge_smul, charge_cor, ip_self ha,
      Int.cast_ofNat, coord_smul, coord_smul, coord_rv K a hb]
    split <;> ring

theorem rootOp_quad (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    rootOp K a * quad K a = 0 := by
  have hn : ¬ Rt (a + a) := by
    rw [rt_add_iff ha ha, ip_self ha]
    omega
  apply LinearMap.ext
  intro v
  change rootOp K a (coord v (-a) • rv K a) = 0
  rw [map_smul, rootOp_rv K ha ha, ite_eq_right (opp_ne_self ha).symm, ite_eq_right hn, smul_zero]

theorem quad_rootOp (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    quad K a * rootOp K a = 0 := by
  apply LinearMap.ext
  intro v
  change coord (rootOp K a v) (-a) • rv K a = 0
  rw [coord_opp ha, zero_smul]

theorem quad_quad (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    quad K a * quad K a = 0 := by
  apply LinearMap.ext
  intro v
  change coord (coord v (-a) • rv K a) (-a) • rv K a = 0
  rw [coord_smul, coord_rv K a (rt_neg ha), ite_eq_right (opp_ne_self ha), mul_zero, zero_smul]

theorem x_zero (K : Type) [CommRing K] (a : L) : x a (0 : K) = 1 := by
  simp [x]

theorem x_add {K : Type} [CommRing K] (a : L) (ha : Rt a) (t u : K) :
    x a t * x a u = x a (t + u) := by
  simp only [x, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, rootOp_sq K ha,
    rootOp_quad K ha, quad_rootOp K ha, quad_quad K ha, smul_zero, add_zero, smul_smul]
  rw [show (t + u) ^ 2 = t ^ 2 + u ^ 2 + t * u * 2 by ring]
  simp only [add_smul]
  abel

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicSigns.lean
SHA256 743058e49e3a7945846fc9ba1f2217f6c93d3408283fb2e37049c4b68e3f9feb
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable (K : Type) [CommRing K]

private theorem parity_mul (x y : ℤ) :
    (if (x + y) % 2 = 0 then (1 : K) else -1) =
    (if x % 2 = 0 then (1 : K) else -1) * (if y % 2 = 0 then (1 : K) else -1) := by
  split_ifs <;> first | omega | ring

private theorem parity_neg (x : ℤ) :
    (if -x % 2 = 0 then (1 : K) else -1) = (if x % 2 = 0 then (1 : K) else -1) := by
  rw [show -x % 2 = x % 2 by omega]

theorem sign_add_left (a b c : L) : sign K (a + b) c = sign K a c * sign K b c := by
  simp only [sign, D_add_left, parity_mul]

theorem sign_add_right (a b c : L) : sign K a (b + c) = sign K a b * sign K a c := by
  simp only [sign, D_add_right, parity_mul]

theorem sign_neg_left (a b : L) : sign K (-a) b = sign K a b := by
  simp only [sign, D_neg_left, parity_neg]

theorem sign_neg_right (a b : L) : sign K a (-b) = sign K a b := by
  simp only [sign, D_neg_right, parity_neg]

theorem sign_sub_left (a b c : L) : sign K (a - b) c = sign K a c * sign K b c := by
  rw [sub_eq_add_neg, sign_add_left, sign_neg_left]

theorem sign_sub_right (a b c : L) : sign K a (b - c) = sign K a b * sign K a c := by
  rw [sub_eq_add_neg, sign_add_right, sign_neg_right]

theorem sign_self {a : L} (ha : Rt a) : sign K a a = -1 := by
  unfold Rt at ha
  norm_num [sign, ha]

theorem sign_sq (a b : L) : sign K a b * sign K a b = 1 := by
  unfold sign
  split <;> ring

theorem sign_odd {a b : L} (h : ip a b % 2 = 1) : sign K a b = -sign K b a := by
  unfold ip at h
  unfold sign
  split_ifs <;> first | omega | ring

theorem sign_even {a b : L} (h : ip a b % 2 = 0) : sign K a b = sign K b a := by
  unfold ip at h
  unfold sign
  split_ifs <;> first | omega | rfl

theorem sign_swap {a b : L} (ha : Rt a) (hb : Rt b) (hc : Rt (a + b)) : sign K a b = -sign K b a := by
  apply sign_odd
  rw [(rt_add_iff ha hb).mp hc]
  decide

theorem sign_mul_neg_add {a : L} (ha : Rt a) (b : L) : sign K a b * sign K (-a) (a + b) = -1 := by
  rw [sign_neg_left, sign_add_right, sign_self K ha, mul_left_comm, sign_sq, mul_one]

theorem sign_ne_zero [Nontrivial K] (a b : L) : sign K a b ≠ 0 := by
  unfold sign
  split <;> simp

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicSkew.lean
SHA256 428c128c1587a1ac7f8d498f935abb8ecb37475a95445b57c044ef0687ecfaec
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

theorem rootOp_rv_skew (K : Type) [CommRing K] {a b : L} (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = -rootOp K b (rv K a) := by
  rw [rootOp_rv K ha hb, rootOp_rv K hb ha]
  by_cases he : b = -a
  · subst b
    simp only [neg_neg, ite_true, cor_neg]
  have he' : a ≠ -b := by
    intro h
    apply he
    rw [h, neg_neg]
  rw [ite_eq_right he, ite_eq_right he', add_comm b a]
  by_cases hc : Rt (a + b)
  · rw [ite_eq_left hc, ite_eq_left hc, sign_swap K ha hb hc, neg_smul]
  · rw [ite_eq_right hc, ite_eq_right hc, neg_zero]

private theorem ad_skew_ext (v : Space K)
    (hc : ∀ h, ad (cart h) v = -ad v (cart h))
    (hr : ∀ a, Rt a → ad (rv K a) v = -ad v (rv K a))
    (u : Space K) : ad u v = -ad v u := by
  let A : Op K :=
    { toFun := fun w => ad w v
      map_add' := by
        intro x y
        rw [ad_add]
        rfl
      map_smul' := by
        intro t x
        rw [ad_smul]
        rfl }
  have he : A = -ad v := op_ext hc hr
  exact LinearMap.congr_fun he u

theorem ad_cart_right (u : Space K) (h : I → K) :
    ad u (cart h) = -torOp h u := by
  rw [← ad_cart]
  apply ad_skew_ext
  · intro g
    rw [ad_cart, ad_cart, torOp_cart, torOp_cart, neg_zero]
  · intro a ha
    rw [ad_rv K ha, ad_cart, rootOp_cart, torOp_rv, neg_smul]

theorem ad_rv_right (u : Space K) {a : L} (ha : Rt a) :
    ad u (rv K a) = -rootOp K a u := by
  rw [← ad_rv K ha]
  apply ad_skew_ext
  · intro h
    rw [ad_cart, ad_cart_right, neg_neg]
  · intro b hb
    rw [ad_rv K hb, ad_rv K ha, rootOp_rv_skew K hb ha]

theorem ad_skew (u v : Space K) : ad u v = -ad v u := by
  apply ad_skew_ext
  · intro h
    rw [ad_cart, ad_cart_right, neg_neg]
  · intro a ha
    rw [ad_rv K ha, ad_rv_right v ha, neg_neg]

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicRootBracket.lean
SHA256 cbaca1918f53a2779424a83521e173ccbb4edc1bc13263a9ab5e7a1611204a4e
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable (K : Type) [CommRing K] {a b c : L}

private lemma skew_rv (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = -rootOp K b (rv K a) := by
  rw [rootOp_rv K ha hb, rootOp_rv K hb ha]
  by_cases h : b = -a
  · subst b
    simp only [ite_true, neg_neg, cor_neg]
  have h' : a ≠ -b := by
    intro he
    apply h
    rw [he, neg_neg]
  rw [ite_eq_right h, ite_eq_right h', add_comm b a]
  by_cases hab : Rt (a + b)
  · rw [ite_eq_left hab, ite_eq_left hab, sign_swap K ha hb hab, neg_smul]
  · rw [ite_eq_right hab, ite_eq_right hab, neg_zero]

private def rootJac (a b c : L) : Space K :=
  rootOp K a (rootOp K b (rv K c)) + rootOp K b (rootOp K c (rv K a)) +
    rootOp K c (rootOp K a (rv K b))

private lemma rootJac_cycle (a b c : L) :
    rootJac K a b c = rootJac K b c a := by
  unfold rootJac
  abel

private lemma lower_after_raise (ha : Rt a) (hc : Rt c) :
    rootOp K (-a) (rootOp K a (rv K c)) =
      if c = -a then (-2 : K) • rv K c else if ip a c = -1 then -rv K c else 0 := by
  rw [rootOp_rv K ha hc]
  by_cases he : c = -a
  · rw [ite_eq_left he, ite_eq_left he, map_neg, rootOp_cor, ip_neg_left, ip_self ha, he]
    norm_num
  rw [ite_eq_right he, ite_eq_right he]
  by_cases h : ip a c = -1
  · have hac := (rt_add_iff ha hc).mpr h
    have hn : a + c ≠ - -a := by
      rw [neg_neg]
      intro ht
      apply rt_ne_zero hc
      exact add_left_cancel (ht.trans (add_zero a).symm)
    rw [ite_eq_left hac, ite_eq_left h, map_smul, rootOp_rv K (rt_neg ha) hac, ite_eq_right hn,
      neg_add_cancel_left, ite_eq_left hc, smul_smul, sign_mul_neg_add K ha c, neg_one_smul]
  · rw [ite_eq_right (mt (rt_add_iff ha hc).mp h), ite_eq_right h, map_zero]

private lemma rootJac_opposite (ha : Rt a) (hc : Rt c) :
    rootJac K a (-a) c = 0 := by
  have hp := lower_after_raise K (rt_neg ha) hc
  rw [neg_neg, ip_neg_left] at hp
  unfold rootJac
  rw [skew_rv K hc ha, map_neg, rootOp_rv K ha (rt_neg ha), ite_eq_left rfl,
    map_neg, rootOp_cor, ip_comm c a, hp, lower_after_raise K ha hc]
  by_cases h : c = a
  · subst c
    have hn : a ≠ -a := by
      intro he
      have hi := congrArg (ip a) he
      rw [ip_self ha, ip_neg_right, ip_self ha] at hi
      omega
    norm_num [hn, ip_self ha, neg_smul]
  by_cases h' : c = -a
  · subst c
    norm_num [h, ip_neg_right, ip_self ha, neg_smul]
  have hb := ip_bound ha hc h h'
  have hv : ip a c = -1 ∨ ip a c = 0 ∨ ip a c = 1 := by omega
  rcases hv with hi | hi | hi <;> norm_num [h, h', hi, neg_smul]

private lemma nested_zero (ha : Rt a) (hb : Rt b) (hc : Rt c) (hz : a + b + c = 0) :
    rootOp K a (rootOp K b (rv K c)) = -(sign K b c • cor K a) ∧
      sign K b c = sign K a b := by
  have hab : Rt (a + b) := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact rt_neg hc
  have he : b + c = -a := eq_neg_of_add_eq_zero_right ((add_assoc a b c).symm.trans hz)
  have hbc : Rt (b + c) := he.symm ▸ rt_neg ha
  have hn : c ≠ -b := by
    intro h
    apply rt_ne_zero hbc
    rw [h, add_neg_cancel]
  constructor
  · rw [rootOp_rv K hb hc, ite_eq_right hn, ite_eq_left hbc, map_smul,
      rootOp_rv K ha hbc, ite_eq_left he, smul_neg]
  · rw [eq_neg_of_add_eq_zero_right hz, sign_neg_right, sign_add_right, sign_self K hb,
      sign_swap K ha hb hab]
    ring

private lemma rootJac_zero_total (ha : Rt a) (hb : Rt b) (hc : Rt c) (hz : a + b + c = 0) :
    rootJac K a b c = 0 := by
  obtain ⟨h₁, s₁⟩ := nested_zero K ha hb hc hz
  obtain ⟨h₂, s₂⟩ := nested_zero K hb hc ha (by rw [add_comm _ a, ← add_assoc, hz])
  obtain ⟨h₃, _⟩ := nested_zero K hc ha hb (by rw [add_assoc, add_comm c, hz])
  rw [rootJac, h₁, h₂, h₃, s₂, s₁, eq_neg_of_add_eq_zero_right hz, cor_neg, cor_add,
    smul_neg, smul_add]
  abel

private lemma nested_regular (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hn : c ≠ -b) (hz : a + b + c ≠ 0) :
    rootOp K a (rootOp K b (rv K c)) =
      if Rt (a + b + c) ∧ ip b c = -1 then
        (sign K b c * (sign K a b * sign K a c)) • rv K (a + b + c) else 0 := by
  rw [rootOp_rv K hb hc, ite_eq_right hn]
  by_cases h : Rt (b + c)
  · have ht : b + c ≠ -a := by
      intro he
      apply hz
      rw [add_assoc, he, add_neg_cancel]
    rw [ite_eq_left h, map_smul, rootOp_rv K ha h, ite_eq_right ht,
      ← add_assoc, sign_add_right]
    by_cases hr : Rt (a + b + c)
    · rw [ite_eq_left hr, smul_smul, ite_eq_left ⟨hr, (rt_add_iff hb hc).mp h⟩]
    · rw [ite_eq_right hr, smul_zero, ite_eq_right (fun hh => hr hh.1)]
  · rw [ite_eq_right h, map_zero, ite_eq_right (fun hh => h ((rt_add_iff hb hc).mpr hh.2))]

private lemma ip_lower_bound (ha : Rt a) (hb : Rt b) (hn : b ≠ -a) : -1 ≤ ip a b := by
  by_cases he : b = a
  · rw [he, ip_self ha]
    decide
  exact (ip_bound ha hb he hn).1

private lemma ip_triple (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c) (hr : Rt (a + b + c)) :
    (ip a b = 0 ∧ ip b c = -1 ∧ ip c a = -1) ∨
    (ip b c = 0 ∧ ip c a = -1 ∧ ip a b = -1) ∨
    (ip c a = 0 ∧ ip a b = -1 ∧ ip b c = -1) := by
  have h₁ := ip_lower_bound ha hb hab
  have h₂ := ip_lower_bound hb hc hbc
  have h₃ := ip_lower_bound hc ha hca
  have h := ip_self hr
  simp only [ip_add_left, ip_add_right, ip_self ha, ip_self hb, ip_self hc,
    ip_comm b a, ip_comm c b, ip_comm a c] at h
  omega

private lemma sign_cancel (ha : Rt a) (hc : Rt c) (hab : ip a b = 0) (hca : ip c a = -1) :
    sign K b c * (sign K a b * sign K a c) =
      -(sign K c a * (sign K b c * sign K b a)) := by
  have he : sign K a b = sign K b a := sign_even K (by rw [hab]; decide)
  rw [he, sign_swap K hc ha ((rt_add_iff hc ha).mpr hca)]
  ring

private lemma rootJac_regular (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c) (hz : a + b + c ≠ 0) :
    rootJac K a b c = 0 := by
  have hc₁ : b + c + a = a + b + c := by abel
  have hc₂ : c + a + b = a + b + c := by abel
  rw [rootJac, nested_regular K ha hb hc hbc hz,
    nested_regular K hb hc ha hca (by rw [hc₁]; exact hz),
    nested_regular K hc ha hb hab (by rw [hc₂]; exact hz), hc₁, hc₂]
  by_cases hr : Rt (a + b + c)
  · rcases ip_triple ha hb hc hab hbc hca hr with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K ha hc h₁ h₃]
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K hb ha h₁ h₃]
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K hc hb h₁ h₃]
  · simp [hr]

private lemma rootJac_eq_zero (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    rootJac K a b c = 0 := by
  by_cases hab : b = -a
  · rw [hab, rootJac_opposite K ha hc]
  by_cases hbc : c = -b
  · rw [rootJac_cycle, hbc, rootJac_opposite K hb ha]
  by_cases hca : a = -c
  · rw [rootJac_cycle, rootJac_cycle K b, hca, rootJac_opposite K hc hb]
  by_cases hz : a + b + c = 0
  · exact rootJac_zero_total K ha hb hc hz
  exact rootJac_regular K ha hb hc hab hbc hca hz

private lemma opposite_action (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
       sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) =
      -rootOp K c (rootOp K a (rv K b)) := by
  rw [rootOp_rv K ha hb]
  split_ifs with he hs
  · rw [LinearMap.neg_apply, torOp_rv, charge_cor, map_neg, neg_neg, rootOp_cor, neg_smul]
  · rw [LinearMap.smul_apply, map_smul, skew_rv K hc hs, smul_neg, neg_neg]
  · simp

theorem root_bracket_rv_ring (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (rootOp K a * rootOp K b - rootOp K b * rootOp K a) (rv K c) =
      (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) := by
  rw [opposite_action K ha hb hc, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, skew_rv K ha hc, map_neg, sub_neg_eq_add]
  exact eq_neg_of_add_eq_zero_left (rootJac_eq_zero K ha hb hc)

theorem root_bracket_rv (K : Type) [Field K] [CharP K 3] {a b c : L}
    (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (rootOp K a * rootOp K b - rootOp K b * rootOp K a) (rv K c) =
      (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) :=
  root_bracket_rv_ring K ha hb hc

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicJacobi.lean
SHA256 240dfc7cb80830afc318e8b25a42ddfd582f27f7214ee8e505f816078ac93405
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

section
variable {K : Type} [CommRing K]

-- The same weight formula covers opposite roots because the Cartan subspace has weight zero.
private theorem tor_weight (h : I → K) {a b : L} (ha : Rt a) (hb : Rt b) :
    torOp h (rootOp K a (rv K b)) =
      (charge a h + charge b h) • rootOp K a (rv K b) := by
  rw [rootOp_rv K ha hb]
  by_cases he : b = -a
  · rw [ite_eq_left he, he, charge_neg_left, add_neg_cancel, zero_smul, map_neg, cor,
      torOp_cart, neg_zero]
  rw [ite_eq_right he]
  split
  · rw [map_smul, torOp_rv, charge_add_left, smul_comm]
  · rw [map_zero, smul_zero]

private theorem bracket_cart_cart (h g : I → K) :
    ad (ad (cart h) (cart g)) = ad (cart h) * ad (cart g) - ad (cart g) * ad (cart h) := by
  rw [ad_cart, ad_cart, torOp_cart, ad_zero]
  refine (sub_eq_zero.mpr (op_ext ?_ ?_)).symm
  · intro u
    simp only [mul_apply_eq_comp, torOp_cart, map_zero]
  · intro a _
    simp only [mul_apply_eq_comp, torOp_rv, map_smul]
    exact smul_comm _ _ _

private theorem bracket_cart_rv (h : I → K) {a : L} (ha : Rt a) :
    ad (ad (cart h) (rv K a)) = ad (cart h) * ad (rv K a) - ad (rv K a) * ad (cart h) := by
  rw [ad_cart, torOp_rv, ad_smul, ad_rv K ha]
  apply op_ext
  · intro g
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, rootOp_cart,
      torOp_cart, map_smul, torOp_rv, map_zero, sub_zero]
    exact smul_comm _ _ _
  · intro b hb
    rw [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      tor_weight h ha hb, torOp_rv, map_smul, add_smul, add_sub_cancel_right]

private theorem bracket_reverse {u v : Space K}
    (h : ad (ad u v) = ad u * ad v - ad v * ad u) :
    ad (ad v u) = ad v * ad u - ad u * ad v := by
  rw [ad_skew v u, ad_neg, h, neg_sub]

-- Extend in one argument. Skew symmetry will let us use this for the other argument as well.
private theorem bracket_extend (u : Space K)
    (hc : ∀ h, ad (ad u (cart h)) = ad u * ad (cart h) - ad (cart h) * ad u)
    (hr : ∀ a, Rt a → ad (ad u (rv K a)) = ad u * ad (rv K a) - ad (rv K a) * ad u)
    (v : Space K) : ad (ad u v) = ad u * ad v - ad v * ad u := by
  rw [space_decomp v, map_add, ad_add, ad_add, mul_add, add_mul, hc,
    map_sum, ad_sum, ad_sum, Finset.mul_sum, Finset.sum_mul, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, ad_smul, ad_smul, hr b.val b.property, smul_sub, mul_smul_comm, smul_mul_assoc]

private theorem root_act_ad {a b : L} (ha : Rt a) (hb : Rt b) :
    ad (rootOp K a (rv K b)) =
      if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K) := by
  rw [rootOp_rv K ha hb]
  split_ifs with he hs
  · rw [ad_neg, cor, ad_cart]
    rfl
  · rw [ad_smul, ad_rv K hs]
  · rw [ad_zero]

private theorem bracket_rv_rv {a b : L} (ha : Rt a) (hb : Rt b) :
    ad (ad (rv K a) (rv K b)) =
      ad (rv K a) * ad (rv K b) - ad (rv K b) * ad (rv K a) := by
  rw [ad_rv K ha, ad_rv K hb]
  apply op_ext
  · intro h
    rw [ad_cart_right, tor_weight h ha hb, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, rootOp_cart, rootOp_cart, map_smul, map_smul,
      rootOp_rv_skew K hb ha, add_smul, neg_smul, neg_smul, smul_neg]
    abel
  · intro c hc
    rw [root_act_ad ha hb, root_bracket_rv_ring K ha hb hc]

theorem ad_bracket_ring (u v : Space K) : ad (ad u v) = ad u * ad v - ad v * ad u := by
  apply bracket_extend
  · intro h
    exact bracket_reverse (bracket_extend _ (bracket_cart_cart h)
      (fun _ ha => bracket_cart_rv h ha) u)
  · intro a ha
    exact bracket_reverse (bracket_extend _ (fun h => bracket_reverse (bracket_cart_rv h ha))
      (fun _ hb => bracket_rv_rv ha hb) u)

end

theorem ad_bracket {K : Type} [Field K] [CharP K 3] (u v : Space K) :
    ad (ad u v) = ad u * ad v - ad v * ad u :=
  ad_bracket_ring u v

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EicConjugate.lean
SHA256 a119f8ea7afa3aa7f8b43d8a688f504a3832ebbe15b250407dc60ab34e230c99
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K] {a : L}

private theorem expand_intertwine (z : K) (d q b c f : Op K)
    (h₁ : d * b = b * d + c)
    (h₂ : q * b = b * q + c * d + f)
    (h₃ : c * q + f * d = 0)
    (h₄ : f * q = 0) :
    (1 + z • d + z ^ 2 • q) * b = (b + z • c + z ^ 2 • f) * (1 + z • d + z ^ 2 • q) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]
  simp only [smul_mul_assoc, mul_smul_comm, h₁, h₂, h₄, smul_zero, add_zero,
    eq_neg_of_add_eq_zero_left h₃, smul_neg, smul_add]
  rw [mul_comm (z ^ 2) z, ← sq z]
  abel

private theorem quadratic_coeff (ht : IsUnit (2 : K)) (d q b c f : Op K) (hs : d * d = (2 : K) • q)
    (hc : c = d * b - b * d) (hf : (2 : K) • f = d * c - c * d) :
    q * b = b * q + c * d + f := by
  apply sub_eq_zero.mp
  apply ht.smul_eq_zero.mp
  rw [smul_sub]
  rw [smul_add, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hs, hf,
    two_smul K (c * d), hc]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem cubic_coeff (ha : Rt a) (v : Space K) :
    ad (rootOp K a v) * quad K a + ad (quad K a v) * rootOp K a = 0 := by
  have hs (w : Space K) :
      rootOp K a (rootOp K a w) = (2 : K) • (coord w (-a) • rv K a) := by
    rw [← mul_apply_eq_comp, rootOp_sq K ha]
    rfl
  apply LinearMap.ext
  intro w
  change ad (rootOp K a v) (coord w (-a) • rv K a) +
    ad (coord v (-a) • rv K a) (rootOp K a w) = 0
  rw [map_smul, ad_rv_right _ ha, ad_smul, ad_rv K ha, LinearMap.smul_apply, hs, hs]
  rw [smul_neg, smul_comm (coord w (-a)) (2 : K), smul_comm (coord v (-a)) (2 : K),
    smul_comm (coord w (-a)) (coord v (-a)), neg_add_cancel]

theorem x_ad_of_unit (ht : IsUnit (2 : K)) (ha : Rt a) (z : K) (v : Space K) :
    x a z * ad v = ad (x a z v) * x a z := by
  have hd (w : Space K) : ad (rootOp K a w) = rootOp K a * ad w - ad w * rootOp K a := by
    simpa only [ad_rv K ha] using ad_bracket_ring (rv K a) w
  have hq := hd (rootOp K a v)
  rw [← mul_apply_eq_comp, rootOp_sq K ha, LinearMap.smul_apply, ad_smul] at hq
  have h₁ : rootOp K a * ad v = ad v * rootOp K a + ad (rootOp K a v) := by
    rw [hd v]
    abel
  have h₄ : ad (quad K a v) * quad K a = 0 := by
    change ad (coord v (-a) • rv K a) * quad K a = 0
    rw [ad_smul, ad_rv K ha, smul_mul_assoc, rootOp_quad K ha, smul_zero]
  have hx : x a z v = v + z • rootOp K a v + z ^ 2 • quad K a v := rfl
  rw [hx, ad_add, ad_add, ad_smul, ad_smul]
  exact expand_intertwine z _ _ _ _ _ h₁
    (quadratic_coeff ht _ _ _ _ _ (rootOp_sq K ha) (hd v) hq)
    (cubic_coeff ha v) h₄

end EIC
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EightRoot.lean
SHA256 117ff6e377a093f1b20170758b54d92eeb700355b090a221d4ffa7793917a229
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {n : ℕ} {a : Fin n → Vec 8} {u v : Vec 8}

theorem len_eight (i : Fin 8) : len 5 i = 1 := by simp [len]

theorem e_eight (i : Fin 8) : e i = EIC.e i := rfl

set_option maxHeartbeats 2000000 in
theorem B_eight (x y : Vec 8) : B 5 x y = EIC.D x y := by
  norm_num [B, EIC.D, len_eight, edge, Fin.sum_univ_succ]
  ring

theorem mem_eight (ha : Good 5 a) (v : Vec 8) :
    v ∈ Set.range a ↔ (∀ i, 0 ≤ v i) ∧ EIC.Rt v := by
  rw [ha.2 v, B_eight]
  simp [EIC.Rt]

theorem rt_eight (ha : Good 5 a) (i : Fin n) : EIC.Rt (a i) :=
  ((mem_eight ha _).mp ⟨i, rfl⟩).2

theorem root_eight (ha : Good 5 a) (t : Bool × Fin n) : EIC.Rt (root a (.inr t)) := by
  rcases t with ⟨_ | _, i⟩
  · exact EIC.rt_neg (rt_eight ha i)
  · exact rt_eight ha i

private theorem cross_eight (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hz : ∀ i, u i * v i = 0) : EIC.D u v ≤ 0 := by
  unfold EIC.D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (hu _) (hv _))
    | apply add_nonpos

private theorem coord_sign_eight (hv : EIC.Rt v) :
    (∀ i, 0 ≤ v i) ∨ (∀ i, 0 ≤ (-v) i) := by
  let x : Vec 8 := fun i => max (v i) 0
  let y : Vec 8 := fun i => max (-v i) 0
  have hx (i : Fin 8) : 0 ≤ x i := le_max_right _ _
  have hy (i : Fin 8) : 0 ≤ y i := le_max_right _ _
  have he : v = x - y := by
    funext i
    change v i = max (v i) 0 - max (-v i) 0
    omega
  by_cases h : x = 0
  · right
    rw [he, h, zero_sub, neg_neg]
    exact hy
  by_cases h' : y = 0
  · left
    rw [he, h', sub_zero]
    exact hx
  have hz (i : Fin 8) : x i * y i = 0 := by
    rcases le_total (v i) 0 with hi | hi
    · simp [x, max_eq_right hi]
    · simp [y, max_eq_right (neg_nonpos.mpr hi)]
  have hxy := cross_eight hx hy hz
  have hyx := cross_eight hy hx (fun i => (mul_comm _ _).trans (hz i))
  have hxx := EIC.norm_pos x h
  have hyy := EIC.norm_pos y h'
  rw [EIC.Rt, he, EIC.D_sub_left, EIC.D_sub_right, EIC.D_sub_right] at hv
  omega

theorem isRoot_eight (ha : Good 5 a) (v : Vec 8) : isRoot a v ↔ EIC.Rt v := by
  rw [isRoot, mem_eight ha, mem_eight ha]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · simpa only [neg_neg] using EIC.rt_neg h
  · intro h
    rcases coord_sign_eight h with hp | hn
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hn, EIC.rt_neg h⟩

private theorem norm_along_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (d : ℤ) :
    EIC.D (v + d • u) (v + d • u) = 1 + d * (d + EIC.ip v u) := by
  simp only [EIC.D_add_left, EIC.D_add_right, EIC.D_smul_left, EIC.D_smul_right, hu, hv, EIC.ip]
  ring

theorem string_eight (ha : Good 5 a) (hu : EIC.Rt u) (hv : EIC.Rt v)
    (h : EIC.Rt (v + u)) :
    ((Finset.range 3).filter (fun m => isRoot a (v - (m + 1) • u))).card = 0 := by
  have hi := (EIC.rt_add_iff hv hu).mp h
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  have hr := (isRoot_eight ha _).mp (Finset.mem_filter.mp hm).2
  rw [EIC.Rt, sub_eq_add_neg, ← natCast_zsmul, ← neg_smul, norm_along_eight hu hv] at hr
  have he : -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + EIC.ip v u) > 0 :=
    mul_pos_of_neg_of_neg (by omega) (by omega)
  omega

private theorem ip_lower_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u) :
    -1 ≤ EIC.ip v u := by
  by_cases h : v = u
  · rw [h, EIC.ip_self hu]
    omega
  rw [EIC.ip_comm]
  exact (EIC.ip_bound hu hv h hne).1

theorem no_higher_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    {d : ℕ} (hd : 2 ≤ d) : ¬ EIC.Rt (v + d • u) := by
  have hi := ip_lower_eight hu hv hne
  have hp : (0 : ℤ) < d * ((d : ℤ) + EIC.ip v u) := mul_pos (by omega) (by omega)
  rw [EIC.Rt, ← natCast_zsmul, norm_along_eight hu hv]
  omega

theorem no_zero_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    {d : ℕ} (hd : 1 ≤ d) : v + d • u ≠ 0 := by
  have hi := ip_lower_eight hu hv hne
  have hp : (0 : ℤ) ≤ d * ((d : ℤ) + EIC.ip v u) := mul_nonneg (by omega) (by omega)
  intro he
  have h := norm_along_eight hu hv d
  rw [natCast_zsmul, he, EIC.D_zero_left] at h
  omega

theorem gen_inr_eight (S : Type) [CommRing S] (ha : Good 5 a) (i : Fin n)
    (l : Slot 8 n) (t : Bool × Fin n) (hne : root a (.inr t) ≠ -a i) :
    gen a S 5 i l (.inr t) = if root a l = root a (.inr t) + a i then
      EIC.sign S (a i) (root a (.inr t)) else 0 := by
  simp only [gen, Matrix.of_apply, ite_eq_right hne, one_smul]
  by_cases he : root a l = root a (.inr t) + a i
  · have hrt : EIC.Rt (root a (.inr t) + a i) := by
      rcases l with b | t'
      · have hz := no_zero_eight (rt_eight ha i) (root_eight ha t) hne (d := 1) le_rfl
        rw [one_smul] at hz
        exact (hz (he.symm.trans (root_cart a b))).elim
      · rw [← he]
        exact root_eight ha t'
    rw [ite_eq_left he, ite_eq_left he, string_eight ha (rt_eight ha i) (root_eight ha t) hrt]
    simp [B_eight, EIC.sign]
  · rw [ite_eq_right he, ite_eq_right he]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EightStep.lean
SHA256 be4b8b4e44e86dedc1758ac64ba201a0a2705cc086283c523d8d090e064ffb1c
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

/-- The quadratic coefficient transfers the opposite root to its positive root. -/
def quad_eight (S : Type) [CommRing S] (i : Fin 120) :
    Matrix (Slot 8 120) (Slot 8 120) S :=
  Matrix.single (.inr (true, i)) (.inr (false, i)) 1

theorem quad_eight_map {T : Type} [CommRing T] (f : S →+* T) (i : Fin 120) :
    (quad_eight S i).map f = quad_eight T i := by
  rw [quad_eight, quad_eight, Matrix.map_single, map_one]

private theorem row_pos_iff (ha : Good 5 a) (i : Fin 120) (l : Slot 8 120) :
    ((.inr (true, i) : Slot 8 120) = l) ↔ root a l = a i := by
  constructor
  · rintro rfl
    rfl
  · intro he
    exact (root_unique ha (j := .inr (true, i)) he (pos_ne ha i)).symm

private theorem column_neg_iff (ha : Good 5 a) (i : Fin 120) (j : Bool × Fin 120) :
    ((.inr (false, i) : Slot 8 120) = .inr j) ↔ root a (.inr j) = -a i := by
  constructor
  · intro he
    rw [← he, root_neg]
  · intro he
    exact (root_unique ha (j := .inr (false, i)) he (neg_ne_zero.mpr (pos_ne ha i))).symm

private theorem high_row_impossible (ha : Good 5 a) (i : Fin 120) (j : Bool × Fin 120)
    (hne : root a (.inr j) ≠ -a i) (l : Slot 8 120) {d : ℕ} (hd : 2 ≤ d) :
    root a l ≠ root a (.inr j) + d • a i := by
  cases l with
  | inl q =>
    exact (no_zero_eight (rt_eight ha i) (root_eight ha j) hne (d := d) (by omega)).symm
  | inr t =>
    intro he
    exact no_higher_eight (rt_eight ha i) (root_eight ha j) hne hd
      (he ▸ root_eight ha t)

theorem step_eq_eight (ha : Good 5 a) (i : Fin 120) (t : S) :
    step a 5 i t = 1 + t • gen a S 5 i + t ^ 2 • quad_eight S i := by
  ext l j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, add_assoc, quad_eight, Matrix.single_apply]
  cases j with
  | inl q =>
    by_cases h : root a l = a i <;> simp [step, gen, h, mul_comm]
  | inr j =>
    simp only [row_pos_iff ha, column_neg_iff ha]
    by_cases h : root a (.inr j) = -a i
    · cases l with
      | inl q =>
        have hq : root a (.inl q) ≠ a i := (pos_ne ha i).symm
        simp [step, gen, h, hq, mul_comm]
      | inr t' =>
        simp [step, gen, h]
    · simp only [step, gen, Matrix.of_apply, h, and_false, ite_false,
        mul_zero, add_zero, add_right_inj]
      rw [Finset.sum_eq_single_of_mem 1 (by simp)]
      · by_cases h₁ : root a l = root a (.inr j) + (1 : ℕ) • a i
        · rw [ite_eq_left h₁, ite_eq_left h₁, pow_one, mul_comm _ t]
        · rw [ite_eq_right h₁, ite_eq_right h₁, mul_zero]
      · intro d hd hne
        have h₁ := (Finset.mem_Icc.mp hd).1
        exact ite_eq_right (high_row_impossible ha i j h l (by omega))

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EightBridge.lean
SHA256 769728dab3ea5cee49a7f7b7efcadeb0d7c2471f130cab0eb1695328b20bb011
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem root_slot_exists (ha : Good 5 a) {b : Vec 8} (hb : EIC.Rt b) :
    ∃ t : Bool × Fin 120, root a (.inr t) = b := by
  rcases (isRoot_eight ha b).mpr hb with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨(true, i), hi⟩
  · exact ⟨(false, i), by rw [root_neg, hi, neg_neg]⟩

private theorem root_slot_eq (ha : Good 5 a) (t u : Bool × Fin 120) :
    root a (.inr t) = root a (.inr u) ↔ t = u := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact Sum.inr.inj (root_unique ha h (EIC.rt_ne_zero (root_eight ha u)))

private def eightIndex (ha : Good 5 a) (b : EIC.Root) : Bool × Fin 120 :=
  (root_slot_exists ha b.property).choose

private theorem eightIndex_root (ha : Good 5 a) (t : Bool × Fin 120) :
    eightIndex ha ⟨root a (.inr t), root_eight ha t⟩ = t :=
  (root_slot_eq ha _ _).mp (root_slot_exists ha (root_eight ha t)).choose_spec

/-- Reindex a Cartan block and its signed root slots as Cartan and root coordinates. -/
def eightBridge (ha : Good 5 a) (S : Type) [CommRing S] :
    (Slot 8 120 → S) →ₗ[S] EIC.Space S where
  toFun v := (fun q => v (.inl q), fun b => v (.inr (eightIndex ha b)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eightBridge_coord (ha : Good 5 a) (v : Slot 8 120 → S) (t : Bool × Fin 120) :
    EIC.coord (eightBridge ha S v) (root a (.inr t)) = v (.inr t) := by
  rw [EIC.coord_rt _ (root_eight ha t)]
  change v (.inr (eightIndex ha _)) = _
  rw [eightIndex_root]

theorem eightBridge_injective (ha : Good 5 a) (S : Type) [CommRing S] :
    Function.Injective (eightBridge ha S) := by
  intro v w h
  funext j
  cases j with
  | inl q => exact congrArg (fun y : EIC.Space S => y.1 q) h
  | inr t => rw [← eightBridge_coord ha v, ← eightBridge_coord ha w, h]

private theorem bridge_ext (ha : Good 5 a) {v : Slot 8 120 → S} {w : EIC.Space S}
    (hc : ∀ q, v (.inl q) = w.1 q)
    (hr : ∀ t, v (.inr t) = EIC.coord w (root a (.inr t))) :
    eightBridge ha S v = w := by
  refine EIC.space_ext hc ?_
  intro b hb
  obtain ⟨t, rfl⟩ := root_slot_exists ha hb
  rw [eightBridge_coord, hr]

theorem eightBridge_cart (ha : Good 5 a) (S : Type) [CommRing S] (q : Fin 8) :
    eightBridge ha S (Pi.single (.inl q) 1) = EIC.cor S (EIC.e q) := by
  apply bridge_ext
  · intro b
    simp [Pi.single_apply, EIC.cor, EIC.cart, EIC.e, eq_comm]
  · intro t
    simp [EIC.cor]

theorem eightBridge_root (ha : Good 5 a) (S : Type) [CommRing S] (t : Bool × Fin 120) :
    eightBridge ha S (Pi.single (.inr t) 1) = EIC.rv S (root a (.inr t)) := by
  apply bridge_ext
  · intro b
    simp [EIC.rv]
  · intro u
    rw [Pi.single_apply, EIC.coord_rv S _ (root_eight ha u)]
    simp only [root_slot_eq ha, Sum.inr.injEq]

theorem eightBridge_quad (ha : Good 5 a) (i : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((quad_eight S i).mulVec v) = EIC.quad S (a i) (eightBridge ha S v) := by
  rw [quad_eight, Matrix.single_mulVec, one_mul]
  change eightBridge ha S (Pi.single (.inr (true, i)) (v (.inr (false, i)))) =
    EIC.coord (eightBridge ha S v) (root a (.inr (false, i))) • EIC.rv S (a i)
  have he (z : S) : Pi.single (.inr (true, i) : Slot 8 120) z =
      z • Pi.single (.inr (true, i)) (1 : S) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [he, map_smul, eightBridge_root, root_pos, eightBridge_coord]

private theorem bridge_cart_column (ha : Good 5 a) (S : Type) [CommRing S]
    (i : Fin 120) (q : Fin 8) :
    eightBridge ha S ((gen a S 5 i).col (.inl q)) =
      EIC.rootOp S (a i) (eightBridge ha S (Pi.single (.inl q) 1)) := by
  rw [eightBridge_cart, EIC.rootOp_cor]
  apply bridge_ext
  · intro b
    change gen a S 5 i (.inl b) (.inl q) = _
    simp [gen, root_cart, (pos_ne ha i).symm, EIC.rv]
  · intro t
    change gen a S 5 i (.inr t) (.inl q) = _
    rw [EIC.coord_smul, EIC.coord_rv S _ (root_eight ha t)]
    simp only [gen, Matrix.of_apply, B_eight, len_eight, e_eight, Int.ediv_one, EIC.ip]
    split <;> simp

private theorem bridge_root_column (ha : Good 5 a) (S : Type) [CommRing S]
    (i : Fin 120) (t : Bool × Fin 120) :
    eightBridge ha S ((gen a S 5 i).col (.inr t)) =
      EIC.rootOp S (a i) (eightBridge ha S (Pi.single (.inr t) 1)) := by
  rw [eightBridge_root, EIC.rootOp_rv S (rt_eight ha i) (root_eight ha t)]
  by_cases ht : root a (.inr t) = -a i
  · rw [ite_eq_left ht]
    apply bridge_ext
    · intro q
      change gen a S 5 i (.inl q) (.inr t) = _
      have hD : EIC.D (a i) (a i) = 1 := rt_eight ha i
      simp [gen, ht, len_eight, B_eight, hD, EIC.cor, EIC.cart]
    · intro u
      change gen a S 5 i (.inr u) (.inr t) = _
      simp [gen, ht, EIC.cor]
  · rw [ite_eq_right ht]
    apply bridge_ext
    · intro q
      change gen a S 5 i (.inl q) (.inr t) = _
      have hn : (0 : Vec 8) ≠ root a (.inr t) + a i := fun h =>
        ht (eq_neg_of_add_eq_zero_left h.symm)
      rw [gen_inr_eight S ha i _ t ht, root_cart, ite_eq_right hn]
      split <;> simp [EIC.rv]
    · intro u
      change gen a S 5 i (.inr u) (.inr t) = _
      rw [gen_inr_eight S ha i _ t ht, add_comm (root a (.inr t))]
      by_cases hs : EIC.Rt (a i + root a (.inr t))
      · rw [ite_eq_left hs, EIC.coord_smul, EIC.coord_rv S _ (root_eight ha u)]
        split <;> simp
      · have hn : root a (.inr u) ≠ a i + root a (.inr t) :=
          fun he => hs (he ▸ root_eight ha u)
        rw [ite_eq_right hs, ite_eq_right hn, EIC.coord_zero]

theorem eightBridge_gen (ha : Good 5 a) (i : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((gen a S 5 i).mulVec v) =
      EIC.rootOp S (a i) (eightBridge ha S v) := by
  have he : (eightBridge ha S).comp (gen a S 5 i).mulVecLin =
      (EIC.rootOp S (a i)).comp (eightBridge ha S) := by
    apply (Pi.basisFun S (Slot 8 120)).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, LinearMap.comp_apply]
    cases j with
    | inl q => exact bridge_cart_column ha S i q
    | inr t => exact bridge_root_column ha S i t
  exact LinearMap.congr_fun he v

theorem eightBridge_step (ha : Good 5 a) (i : Fin 120) (t : S) (v : Slot 8 120 → S) :
    eightBridge ha S ((step a 5 i t).mulVec v) =
      EIC.x (a i) t (eightBridge ha S v) := by
  rw [step_eq_eight ha, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, map_add, map_add, map_smul, map_smul,
    eightBridge_gen, eightBridge_quad]
  rfl

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EBlocks.lean
SHA256 762a37c1809d92a0f8d85e86e0b337b4e39d7e28715913bae103235d9b7e0249
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

def idx {r n : ℕ} [NeZero n] (a : Fin n → Vec r) (v : Vec r) : Fin n :=
  Function.invFun a v

theorem idx_a {p r n : ℕ} [NeZero n] {a : Fin n → Vec r} (ha : Good p a)
    (i : Fin n) : idx a (a i) = i :=
  Function.leftInverse_invFun ha.1 i

theorem idx_eq {a : Fin 120 → Vec 8} (ha : Good 5 a) {v : Vec 8}
    (hv : (∀ i, 0 ≤ v i) ∧ B 5 v v = 1) : a (idx a v) = v := by
  obtain ⟨i, rfl⟩ := (ha.2 v).mpr ⟨hv.1, Or.inl hv.2⟩
  rw [idx_a ha]

/- The entries at each height are ordered lexicographically. -/
def eBlock : ℕ → List (Vec 8)
  | 1 => [![0,0,0,0,0,0,0,1], ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,1,0,0],
           ![0,0,0,0,1,0,0,0], ![0,0,0,1,0,0,0,0], ![0,0,1,0,0,0,0,0],
           ![0,1,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0]]
  | 2 => [![0,0,0,0,0,0,1,1], ![0,0,0,0,0,1,1,0], ![0,0,0,0,1,1,0,0],
           ![0,0,1,1,0,0,0,0], ![1,0,0,0,1,0,0,0], ![1,0,1,0,0,0,0,0],
           ![1,1,0,0,0,0,0,0]]
  | 3 => [![0,0,0,0,0,1,1,1], ![0,0,0,0,1,1,1,0], ![1,0,0,0,1,1,0,0],
           ![1,0,1,0,1,0,0,0], ![1,0,1,1,0,0,0,0], ![1,1,0,0,1,0,0,0],
           ![1,1,1,0,0,0,0,0]]
  | 4 => [![0,0,0,0,1,1,1,1], ![1,0,0,0,1,1,1,0], ![1,0,1,0,1,1,0,0],
           ![1,0,1,1,1,0,0,0], ![1,1,0,0,1,1,0,0], ![1,1,1,0,1,0,0,0],
           ![1,1,1,1,0,0,0,0]]
  | 5 => [![1,0,0,0,1,1,1,1], ![1,0,1,0,1,1,1,0], ![1,0,1,1,1,1,0,0],
           ![1,1,0,0,1,1,1,0], ![1,1,1,0,1,1,0,0], ![1,1,1,1,1,0,0,0],
           ![2,1,1,0,1,0,0,0]]
  | 6 => [![1,0,1,0,1,1,1,1], ![1,0,1,1,1,1,1,0], ![1,1,0,0,1,1,1,1],
           ![1,1,1,0,1,1,1,0], ![1,1,1,1,1,1,0,0], ![2,1,1,0,1,1,0,0],
           ![2,1,1,1,1,0,0,0]]
  | 7 => [![1,0,1,1,1,1,1,1], ![1,1,1,0,1,1,1,1], ![1,1,1,1,1,1,1,0],
           ![2,1,1,0,1,1,1,0], ![2,1,1,0,2,1,0,0], ![2,1,1,1,1,1,0,0],
           ![2,1,2,1,1,0,0,0]]
  | 8 => [![1,1,1,1,1,1,1,1], ![2,1,1,0,1,1,1,1], ![2,1,1,0,2,1,1,0],
           ![2,1,1,1,1,1,1,0], ![2,1,1,1,2,1,0,0], ![2,1,2,1,1,1,0,0]]
  | 9 => [![2,1,1,0,2,1,1,1], ![2,1,1,0,2,2,1,0], ![2,1,1,1,1,1,1,1],
           ![2,1,1,1,2,1,1,0], ![2,1,2,1,1,1,1,0], ![2,1,2,1,2,1,0,0]]
  | 10 => [![2,1,1,0,2,2,1,1], ![2,1,1,1,2,1,1,1], ![2,1,1,1,2,2,1,0],
           ![2,1,2,1,1,1,1,1], ![2,1,2,1,2,1,1,0], ![3,1,2,1,2,1,0,0]]
  | 11 => [![2,1,1,0,2,2,2,1], ![2,1,1,1,2,2,1,1], ![2,1,2,1,2,1,1,1],
           ![2,1,2,1,2,2,1,0], ![3,1,2,1,2,1,1,0], ![3,2,2,1,2,1,0,0]]
  | 12 => [![2,1,1,1,2,2,2,1], ![2,1,2,1,2,2,1,1], ![3,1,2,1,2,1,1,1],
           ![3,1,2,1,2,2,1,0], ![3,2,2,1,2,1,1,0]]
  | 13 => [![2,1,2,1,2,2,2,1], ![3,1,2,1,2,2,1,1], ![3,1,2,1,3,2,1,0],
           ![3,2,2,1,2,1,1,1], ![3,2,2,1,2,2,1,0]]
  | 14 => [![3,1,2,1,2,2,2,1], ![3,1,2,1,3,2,1,1], ![3,2,2,1,2,2,1,1],
           ![3,2,2,1,3,2,1,0]]
  | 15 => [![3,1,2,1,3,2,2,1], ![3,2,2,1,2,2,2,1], ![3,2,2,1,3,2,1,1],
           ![4,2,2,1,3,2,1,0]]
  | 16 => [![3,1,2,1,3,3,2,1], ![3,2,2,1,3,2,2,1], ![4,2,2,1,3,2,1,1],
           ![4,2,3,1,3,2,1,0]]
  | 17 => [![3,2,2,1,3,3,2,1], ![4,2,2,1,3,2,2,1], ![4,2,3,1,3,2,1,1],
           ![4,2,3,2,3,2,1,0]]
  | 18 => [![4,2,2,1,3,3,2,1], ![4,2,3,1,3,2,2,1], ![4,2,3,2,3,2,1,1]]
  | 19 => [![4,2,2,1,4,3,2,1], ![4,2,3,1,3,3,2,1], ![4,2,3,2,3,2,2,1]]
  | 20 => [![4,2,3,1,4,3,2,1], ![4,2,3,2,3,3,2,1]]
  | 21 => [![4,2,3,2,4,3,2,1], ![5,2,3,1,4,3,2,1]]
  | 22 => [![5,2,3,2,4,3,2,1], ![5,3,3,1,4,3,2,1]]
  | 23 => [![5,2,4,2,4,3,2,1], ![5,3,3,2,4,3,2,1]]
  | 24 => [![5,3,4,2,4,3,2,1]]
  | 25 => [![6,3,4,2,4,3,2,1]]
  | 26 => [![6,3,4,2,5,3,2,1]]
  | 27 => [![6,3,4,2,5,4,2,1]]
  | 28 => [![6,3,4,2,5,4,3,1]]
  | 29 => [![6,3,4,2,5,4,3,2]]
  | _ => []

theorem eBlock_ge {d : ℕ} (hd : 30 ≤ d) : eBlock d = [] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm]
  rfl

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ECheck.lean
SHA256 aa5565ac26aebbef81a79e262359db52ff75654776c8e0407f47e25d369167e6
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO.Rank8

def special : Vec 8 := ![1,0,1,0,1,1,1,1]

inductive Row where
  | cart (q : Fin 8)
  | neg (v : Vec 8)
  | extra

def rows (d : ℕ) : List Row :=
  if d = 1 then (List.finRange 8).map Row.cart
  else (eBlock (d - 1)).map Row.neg ++ (if d = 6 then [Row.extra] else [])

def entry : Row → Vec 8 → ℤ
  | .cart q, u => -EIC.ip u (e q)
  | .neg v, u => if ∃ q : Fin 8, u - v = e q then EIC.sign ℤ u v else 0
  | .extra, u => if u = special then 1 else 0

-- The coefficient of each column in an integer linear combination of rows.
def combine : List ℤ → List Row → Vec 8 → ℤ
  | m :: ms, r :: rs, u => m * entry r u + combine ms rs u
  | _, _, _ => 0

-- One row of the left inverse for each column, checked modulo five.
def verify (cols : List (Vec 8)) (rs : List Row) :
    List (Vec 8) → List (List ℤ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | v :: vs, l :: ls =>
    decide (∀ u ∈ cols, combine l rs u % 5 = if u = v then 1 else 0) && verify cols rs vs ls

private theorem verified {cols vs : List (Vec 8)} {rs : List Row} {ls : List (List ℤ)}
    (h : verify cols rs vs ls = true) {v : Vec 8} (hv : v ∈ vs) :
    ∃ l : List ℤ, ∀ u ∈ cols, combine l rs u % 5 = if u = v then 1 else 0 := by
  induction vs generalizing ls with
  | nil => simp at hv
  | cons w ws ih =>
    cases ls with
    | nil => simp [verify] at h
    | cons l ls =>
      rw [verify, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hv with rfl | hm
      · exact ⟨l, h.1⟩
      · exact ih h.2 hm

variable {k : Type} [Field k]

private theorem combine_zero (S : Finset (Vec 8)) (x : Vec 8 → k) {rs : List Row}
    (h : ∀ r ∈ rs, ∑ u ∈ S, (entry r u : k) * x u = 0) (l : List ℤ) :
    ∑ u ∈ S, (combine l rs u : k) * x u = 0 := by
  induction l generalizing rs with
  | nil => simp [combine]
  | cons m ms ih =>
    cases rs with
    | nil => simp [combine]
    | cons r rs =>
      have hr := h r (List.mem_cons_self ..)
      have hs := ih (rs := rs) (fun s hs => h s (List.mem_cons_of_mem r hs))
      simp only [combine, Int.cast_add, Int.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, hr, hs, mul_zero, add_zero]

theorem block_zero [CharP k 5] {d : ℕ} {ls : List (List ℤ)}
    (h : verify (eBlock d) (rows d) (eBlock d) ls = true) (x : Vec 8 → k)
    (hx : ∀ r ∈ rows d, ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x u = 0)
    {v : Vec 8} (hv : v ∈ eBlock d) : x v = 0 := by
  obtain ⟨l, hl⟩ := verified h hv
  have hc := combine_zero _ x hx l
  have hm (z : ℤ) : (z : k) = ((z % 5 : ℤ) : k) := CharP.intCast_eq_intCast_mod k 5
  rw [Finset.sum_eq_single_of_mem v (List.mem_toFinset.mpr hv)] at hc
  · rw [hm, hl v hv, ite_eq_left rfl,
      Int.cast_one, one_mul] at hc
    exact hc
  · intro u hu huv
    rw [hm, hl u (List.mem_toFinset.mp hu),
      ite_eq_right huv, Int.cast_zero, zero_mul]

end ECO.Rank8
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EInverse.lean
SHA256 76983ab57bb8ba7ef689f542514a90781e929edd3df668fe827b736a495665e3
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO.Rank8

-- The columns are indexed by the roots in eBlock order. The rows used in
-- each combination are the Cartan rows in degree one and the previous
-- root block otherwise. In degree six the last row is the extra coordinate.
def leftInverse : ℕ → List (List ℤ)
  | 1 => [[4,2,1,3,0,1,2,3],
           [3,4,2,1,0,2,4,2],
           [2,1,3,4,0,3,2,1],
           [1,3,4,2,0,0,0,0],
           [0,0,3,1,2,4,1,3],
           [0,0,1,3,4,3,2,1],
           [0,2,0,0,3,1,4,2],
           [0,0,0,0,1,2,3,4]]
  | 2 => [[1,0,0,0,0,0,0,0],
           [1,1,0,0,0,0,0,0],
           [1,1,1,0,0,0,0,0],
           [0,0,0,0,1,0,0,0],
           [1,1,1,1,0,0,0,0],
           [0,0,0,0,1,1,0,0],
           [0,0,0,0,0,0,1,0]]
  | 3 => [[1,0,0,0,0,0,0],
           [1,1,0,0,0,0,0],
           [1,1,1,0,0,0,0],
           [2,2,2,2,2,2,3],
           [0,0,0,1,0,0,0],
           [2,2,2,3,2,3,2],
           [3,3,3,2,3,2,2]]
  | 4 => [[1,0,0,0,0,0,0],
           [1,1,0,0,0,0,0],
           [1,1,1,3,2,4,3],
           [2,2,2,3,1,3,4],
           [3,3,3,2,3,1,2],
           [2,2,2,3,2,3,3],
           [3,3,3,2,3,2,1]]
  | 5 => [[1,0,0,0,0,0,0],
           [2,2,2,3,3,0,2],
           [0,0,0,4,0,0,1],
           [2,2,3,2,2,0,3],
           [3,3,2,3,2,0,2],
           [0,0,0,0,0,0,4],
           [2,2,3,2,3,4,4]]
  | 6 => [[0,0,0,0,0,0,0,1],
           [4,4,0,1,0,0,0,3],
           [4,0,0,0,0,0,0,4],
           [1,0,0,4,0,0,0,1],
           [1,1,4,4,0,0,0,2],
           [3,4,1,2,4,0,0,2],
           [4,4,1,1,0,4,0,3]]
  | 7 => [[4,0,1,0,0,0,0],
           [0,0,4,0,0,0,0],
           [1,4,4,0,0,0,0],
           [4,1,2,4,0,0,0],
           [2,3,2,1,1,4,0],
           [4,1,1,0,4,0,0],
           [1,4,4,0,1,0,4]]
  | 8 => [[4,0,0,0,0,0,0],
           [1,4,0,0,0,0,0],
           [3,1,1,4,0,0,0],
           [1,0,4,0,0,0,0],
           [2,4,4,1,4,0,0],
           [2,1,2,4,1,4,0]]
  | 9 => [[1,4,0,0,0,0],
           [1,1,4,3,3,2],
           [4,0,0,0,0,0],
           [3,0,0,2,2,3],
           [3,0,0,2,3,2],
           [2,0,0,3,2,2]]
  | 10 => [[1,3,2,2,3,0],
           [3,2,3,3,2,0],
           [4,1,3,3,2,0],
           [2,3,1,2,3,0],
           [3,2,4,3,1,0],
           [3,2,4,3,1,1]]
  | 11 => [[4,1,0,4,0,0],
           [0,4,0,1,0,0],
           [0,0,0,4,0,0],
           [0,1,4,4,0,0],
           [0,1,4,3,1,0],
           [0,1,4,3,1,1]]
  | 12 => [[4,0,0,0,0,0],
           [1,4,0,0,0,0],
           [1,4,1,0,0,0],
           [1,4,0,1,0,0],
           [2,3,1,1,1,0]]
  | 13 => [[4,0,0,0,0],
           [4,1,0,0,0],
           [2,3,4,4,4],
           [4,1,1,0,0],
           [1,4,4,0,4]]
  | 14 => [[1,0,0,0,0],
           [4,4,0,4,0],
           [0,0,0,4,0],
           [4,4,1,4,0]]
  | 15 => [[2,2,2,0],
           [3,2,2,0],
           [2,3,2,0],
           [3,2,3,4]]
  | 16 => [[4,4,0,0],
           [0,4,0,0],
           [0,1,4,0],
           [0,1,4,1]]
  | 17 => [[1,0,0,0],
           [4,4,0,0],
           [4,4,1,0],
           [4,4,1,1]]
  | 18 => [[4,0,0,0],
           [4,1,0,0],
           [4,1,1,0]]
  | 19 => [[4,4,4],
           [0,4,4],
           [0,0,4]]
  | 20 => [[1,0,0],
           [1,1,0]]
  | 21 => [[0,4],
           [1,1]]
  | 22 => [[1,0],
           [1,4]]
  | 23 => [[1,1],
           [0,1]]
  | 24 => [[4,0]]
  | 25 => [[4]]
  | 26 => [[1]]
  | 27 => [[1]]
  | 28 => [[1]]
  | 29 => [[1]]
  | _ => []

set_option maxHeartbeats 10000000 in
theorem leftInverse_checked (d : Fin 30) :
    verify (eBlock d.val) (rows d.val) (eBlock d.val) (leftInverse d.val) = true := by
  revert d
  decide +kernel

end ECO.Rank8
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ETangent.lean
SHA256 28cc95b20826fde22ae9341358a3f2a573f5b9bda4a3330803757c178575dc1b
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {n : ℕ} {a : Fin n → Vec 8} (S : Type) [CommRing S]

private theorem e8_select (ha : Good 5 a) (u : Vec 8) (z : S) :
    (∑ l : Slot 8 n, xi a S l * (if root a l = u then z else 0)) =
      if ∃ q : Fin 8, u = e q then z else 0 := by
  by_cases h : ∃ q : Fin 8, u = e q
  · rw [ite_eq_left h]
    obtain ⟨q, hq⟩ := h
    obtain ⟨k, hk⟩ := simple_mem ha q
    let l₀ : Slot 8 n := .inr (true, k)
    have hl : root a l₀ = u := hk.trans hq.symm
    have hn : root a l₀ ≠ 0 := pos_ne ha k
    rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _)]
    · simp [xi, hl, hq, ht_e]
    · intro l _ hne
      have hg : root a l ≠ u := fun he => hne (root_unique ha (he.trans hl.symm) hn)
      simp [hg]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases he : root a l = u
    · have hn : ht (root a l) ≠ 1 := by
        intro hh
        obtain ⟨q, hq⟩ := (ht_one_iff ha).mp hh
        exact h ⟨q, he.symm.trans hq⟩
      simp [xi, hn]
    · simp [he]

theorem e8_tangent_cart (ha : Good 5 a) (i : Fin n) (q : Fin 8) :
    tangent a S 5 i (.inl q) = if ht (a i) = 1 then -(EIC.ip (a i) (e q) : S) else 0 := by
  have he : ht (a i) = 1 ↔ ∃ b : Fin 8, a i = e b :=
    ht_one_iff ha (j := .inr (true, i))
  simp only [tangent, gen, Matrix.of_apply, len_eight, Int.ediv_one, B_eight]
  simp only [e8_select S ha, he, EIC.ip]

private theorem e8_tangent_inr (ha : Good 5 a) (i : Fin n) (t : Bool × Fin n) :
    tangent a S 5 i (.inr t) =
      if ∃ q : Fin 8, root a (.inr t) + a i = e q then
        EIC.sign S (a i) (root a (.inr t)) else 0 := by
  by_cases he : root a (.inr t) = -a i
  · have hn : ¬ ∃ q : Fin 8, root a (.inr t) + a i = e q := by
      rintro ⟨q, hq⟩
      have hh := congrArg ht hq
      rw [he, neg_add_cancel, ht_zero, ht_e] at hh
      exact zero_ne_one hh
    rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro l _
    cases l <;> simp [gen, he, xi, root_cart, ht_zero]
  · simp only [tangent, gen_inr_eight S ha i _ t he]
    exact e8_select S ha _ _

theorem e8_tangent_neg (ha : Good 5 a) (i b : Fin n) :
    tangent a S 5 i (.inr (false, b)) =
      if ∃ q : Fin 8, a i - a b = e q then EIC.sign S (a i) (a b) else 0 := by
  rw [e8_tangent_inr S ha, root_neg, EIC.sign_neg_right, add_comm, ← sub_eq_add_neg]

theorem e8_tangent_pos (ha : Good 5 a) (i b : Fin n) :
    tangent a S 5 i (.inr (true, b)) = 0 := by
  rw [e8_tangent_inr S ha, root_pos]
  apply ite_eq_right
  rintro ⟨q, hq⟩
  have hi := ht_pos ha i
  have hb := ht_pos ha b
  have hh := congrArg ht hq
  rw [ht_add, ht_e] at hh
  omega

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ETable.lean
SHA256 724e4694606f41d515ea98672cf8a8f8aff9f811c7ca332b21c17336f2115bba
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {a : Fin 120 → Vec 8} {v : Vec 8} {d : ℕ}

set_option maxHeartbeats 10000000 in
private theorem block_data : ∀ d : Fin 30,
    (eBlock d.val).Nodup ∧ ∀ v ∈ eBlock d.val,
      ((∀ i, 0 ≤ v i) ∧ B 5 v v = 1) ∧ ht v = (d.val : ℤ) := by
  simp_rw [B_eight]
  decide +kernel

private theorem block_count : ∑ d : Fin 30, (eBlock d.val).length = 120 := by
  decide +kernel

theorem eBlock_nodup (d : ℕ) : (eBlock d).Nodup := by
  by_cases hd : d < 30
  · exact (block_data ⟨d, hd⟩).1
  · rw [eBlock_ge (le_of_not_gt hd)]
    exact List.nodup_nil

theorem eBlock_lt (hv : v ∈ eBlock d) : d < 30 := by
  by_contra! hd
  rw [eBlock_ge hd] at hv
  exact List.not_mem_nil hv

theorem eBlock_good (hv : v ∈ eBlock d) : (∀ i, 0 ≤ v i) ∧ B 5 v v = 1 :=
  ((block_data ⟨d, eBlock_lt hv⟩).2 v hv).1

theorem eBlock_ht (hv : v ∈ eBlock d) : ht v = (d : ℤ) :=
  ((block_data ⟨d, eBlock_lt hv⟩).2 v hv).2

theorem eBlock_idx (ha : Good 5 a) (hv : v ∈ eBlock d) : a (idx a v) = v :=
  idx_eq ha (eBlock_good hv)

theorem eBlock_wt (ha : Good 5 a) (hv : v ∈ eBlock d) : wt a (idx a v) = d := by
  rw [wt, eBlock_idx ha hv, eBlock_ht hv, Int.toNat_natCast]

/- Within each height the list has no repetitions. Distinct heights are
   disjoint, so we only need the sum of the thirty small list lengths. -/
private def allBlocks : Finset (Vec 8) :=
  Finset.univ.biUnion fun d : Fin 30 => (eBlock d.val).toFinset

private theorem allBlocks_card : allBlocks.card = 120 := by
  have hdis : (↑(Finset.univ : Finset (Fin 30)) : Set (Fin 30)).PairwiseDisjoint
      (fun d => (eBlock d.val).toFinset) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro v hv hw
    apply hde
    apply Fin.ext
    exact_mod_cast (eBlock_ht (List.mem_toFinset.mp hv)).symm.trans
      (eBlock_ht (List.mem_toFinset.mp hw))
  rw [allBlocks, Finset.card_biUnion hdis]
  exact (Finset.sum_congr rfl (fun d _ => List.toFinset_card_of_nodup
    (eBlock_nodup d.val))).trans block_count

private theorem allBlocks_eq (ha : Good 5 a) : allBlocks = Finset.univ.image a := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_image.mpr ⟨idx a v, Finset.mem_univ _,
      eBlock_idx ha (List.mem_toFinset.mp hd)⟩
  · rw [Finset.card_image_of_injective _ ha.1, Finset.card_univ, Fintype.card_fin,
      allBlocks_card]

theorem mem_eBlock_wt (ha : Good 5 a) (i : Fin 120) : a i ∈ eBlock (wt a i) := by
  have hv : a i ∈ allBlocks := by
    rw [allBlocks_eq ha]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp hv
  have hd : a i ∈ eBlock d.val := List.mem_toFinset.mp h
  rw [wt, eBlock_ht hd, Int.toNat_natCast]
  exact hd

theorem e_wt_lt (ha : Good 5 a) (i : Fin 120) : wt a i < 30 :=
  eBlock_lt (mem_eBlock_wt ha i)

theorem mem_eBlock_iff (ha : Good 5 a) : v ∈ eBlock d ↔ v ∈ Set.range a ∧ ht v = (d : ℤ) := by
  constructor
  · intro hv
    exact ⟨⟨idx a v, eBlock_idx ha hv⟩, eBlock_ht hv⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    simpa only [wt, h, Int.toNat_natCast] using mem_eBlock_wt ha i

theorem eBlock_filter (ha : Good 5 a) (d : ℕ) :
    Finset.univ.filter (fun i => wt a i = d) = (eBlock d).toFinset.image (idx a) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨a i, List.mem_toFinset.mpr (mem_eBlock_wt ha i), idx_a ha i⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Finset.mem_univ _, eBlock_wt ha (List.mem_toFinset.mp hv)⟩

variable {M : Type} [AddCommMonoid M]

theorem eBlock_sum_finset (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M) :
    (∑ i with wt a i = d, f i) = ∑ v ∈ (eBlock d).toFinset, f (idx a v) := by
  rw [eBlock_filter ha d]
  apply Finset.sum_image
  intro v hv w hw he
  rw [← eBlock_idx ha (List.mem_toFinset.mp hv), ← eBlock_idx ha (List.mem_toFinset.mp hw), he]

theorem eBlock_sum (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M) :
    (∑ i with wt a i = d, f i) = ((eBlock d).map fun v => f (idx a v)).sum := by
  rw [eBlock_sum_finset ha d f]
  exact List.sum_toFinset _ (eBlock_nodup d)

theorem eBlock_sum_supported (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M)
    (hf : ∀ i, wt a i ≠ d → f i = 0) :
    ∑ i, f i = ((eBlock d).map fun v => f (idx a v)).sum := by
  rw [← eBlock_sum ha d f]
  exact (Finset.sum_filter_of_ne (fun i _ hi => by_contra (fun h => hi (hf i h)))).symm

theorem eBlock_sum_vec (ha : Good 5 a) (d : ℕ) (f : Vec 8 → M)
    (hf : ∀ v ∈ Set.range a, ht v ≠ (d : ℤ) → f v = 0) :
    ∑ i, f (a i) = ((eBlock d).map f).sum := by
  have hs (i : Fin 120) (hi : wt a i ≠ d) : f (a i) = 0 := by
    apply hf _ ⟨i, rfl⟩
    intro h
    exact hi (by rw [wt, h, Int.toNat_natCast])
  rw [eBlock_sum_supported ha d (fun i => f (a i)) hs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [eBlock_idx ha hv]

end ECO
end
