import Mathlib

section
namespace Seven67

noncomputable def hom {A I : Type} [CommRing A] [Fintype I] (wt : I → ℕ)
    (p : MvPolynomial I A) (a b : ℕ) :=
  ∀ m ∈ MvPolynomial.support p, (∑ j : I, m j * wt j) + a = b

end Seven67
end

section
namespace Seven67

abbrev I := Fin 6 ⊕ Fin 30
abbrev H := Fin 32
abbrev J := Fin 4
abbrev Pol (A : Type) [CommRing A] := MvPolynomial I A

def root (n : ℕ) (j : Fin 7) : ℤ := (n / 10 ^ (6 - j.val) % 10 : ℕ)
def top := root 4232321
def u : H → ℕ := ![
  1000,1011100,1011111,2111211,11000,1011000,1111000,1011110,
  1111100,1111110,2111100,1111111,2111110,2121100,2111111,2111210,
  2121110,2121111,2121210,2111221,2121211,3121210,2121221,3121211,
  3221210,3121221,3221211,3121321,3221221,3221321,4221321,4231321]
def l : Fin 30 → ℕ := ![
  1,10,100,10000,100000,1000000,11,110,1000100,1010000,
  1100000,111,1000110,1010100,1100100,1110000,1000111,1010110,
  1100110,1110100,1010111,1100111,1110110,2110100,1110111,2110110,
  2110111,2110210,2110211,2110221]
def ht (n : ℕ) := (∑ j : Fin 7, root n j).toNat
def wt : I → ℕ := Sum.elim (fun _ => 1) (fun j => 1 + ht (l j))
def htU (i : H) := ht (u i)
def low (j : J) : H := ⟨j.val, by omega⟩
def high (j : Fin 28) : H := j.succ.succ.succ.succ

variable {R : Type} [CommRing R]
noncomputable section

def q (m : Matrix H H R) (v : H → R) :=
  ∑ j : H, ∑ k : H, if j < k then m j k * v j * v k else 0

def tail (v : H → R) (j : H) : R := if j.val < 4 then 0 else v j

def lin (C : J → H → R) (y : J → R) (j : H) : R :=
  ∑ k : J, C k j * y k

def form (F : I → R) (v : J → R) : R :=
  let x := v 0
  let y := v 1
  let z := v 2
  let w := v 3
  let e := F (Sum.inr 6)
  let f := F (Sum.inr 16)
  let g := F (Sum.inr 26)
  let h := F (Sum.inr 20)
  let i := F (Sum.inr 29)
  w ^ 2 + e * z * w + f * y * w + g * y * z + h * z ^ 2 + i * y ^ 2 +
    x * (i * e * y + h * f * z + (e * f - g) * w) + x ^ 2 * (i * h)

structure Split (m : Matrix H H R) (C : J → H → R) (F : I → R) : Prop where
  diag : ∀ j, C j (low j) = 1
  tri : ∀ i j : J, i < j → C j (low i) = 0
  ortho : ∀ (j : J) (i : H), 4 ≤ i.val → ∑ k, m i k * C j k = 0
  red : ∀ y : J → R, q m (lin C y) = -form F y

def Good {A : Type} [CommRing A] (C : J → H → Pol A) : Prop :=
  ∀ j i, hom wt (C j i) (htU (low j)) (htU i)

end
end Seven67
end

section
namespace Seven67
open MvPolynomial

variable {A : Type} [CommRing A] {p q : Pol A} {a b c d : ℕ}

theorem hom.zero (a b : ℕ) : hom wt (0 : Pol A) a b := by simp [hom]

theorem hom.one (a : ℕ) : hom wt (1 : Pol A) a a := by
  intro m hm
  have h : m = 0 := Finset.mem_singleton.mp (support_monomial_subset (a := (1:A)) hm)
  simp [h]

theorem hom.var (i : I) : hom wt (X i : Pol A) 0 (wt i) := by
  intro m hm
  have h : m = Finsupp.single i 1 := Finset.mem_singleton.mp (support_monomial_subset (a := (1:A)) hm)
  subst m
  simp [Finsupp.single_apply]

theorem hom.C (z : A) (a : ℕ) : hom wt (MvPolynomial.C z : Pol A) a a := by
  intro m hm
  have h : m = 0 := Finset.mem_singleton.mp (support_monomial_subset (a := z) hm)
  simp [h]

theorem hom.int (z : ℤ) (a : ℕ) : hom wt (z : Pol A) a a := by
  simpa only [map_intCast] using (hom.C (z : A) a)

theorem hom.add (hp : hom wt p a b) (hq : hom wt q a b) : hom wt (p+q) a b := by
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)

theorem hom.neg (hp : hom wt p a b) : hom wt (-p) a b := by
  simpa only [hom, support_neg] using hp

theorem hom.mul (hp : hom wt p a b) (hq : hom wt q c d) :
    hom wt (p*q) (a+c) (b+d) := by
  intro m hm
  obtain ⟨r,hr,s,hs,rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  simp only [Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  have h := hp r hr
  have h' := hq s hs
  omega

theorem hom.mul_shift (hp : hom wt p b c) (hq : hom wt q a b) :
    hom wt (p*q) a c := by
  intro m hm
  have h := (hp.mul hq) m hm
  omega

theorem hom.sum {β : Type} [Fintype β] {f : β → Pol A}
    (h : ∀ i, hom wt (f i) a b) : hom wt (∑ i, f i) a b := by
  classical
  induction (Finset.univ : Finset β) using Finset.induction_on with
  | empty => simpa using (hom.zero (A := A) a b)
  | @insert i s hi ih => simpa [hi] using hom.add (h i) ih

theorem wt_pos : ∀ i, 0 < wt i := by
  rintro (i|i)
  · exact Nat.zero_lt_one
  · exact Nat.add_pos_left Nat.zero_lt_one _

end Seven67
end

section
namespace Seven67

/-- Keys multiply as natural numbers. A variable is assigned a distinct prime. -/
inductive Sp where
  | nil
  | term (m : ℕ) (c : ℤ) (tail : Sp)
  deriving DecidableEq

namespace Sp

def cat : Sp → Sp → Sp
  | .nil, q => q
  | .term m c p, q => .term m c (cat p q)

def join : ℕ → Sp → Sp → Sp
  | 0, p, q => cat p q
  | _ + 1, .nil, q => q
  | _ + 1, p, .nil => p
  | n + 1, .term m c p, .term k d q =>
    if m < k then .term m c (join n p (.term k d q)) else
    if k < m then .term k d (join n (.term m c p) q) else
    if c + d = 0 then join n p q else .term m (c + d) (join n p q)

def scale (m : ℕ) (c : ℤ) : Sp → Sp
  | .nil => .nil
  | .term k d q => .term (m * k) (c * d) (scale m c q)

def add := join 4096

def mul : Sp → Sp → Sp
  | .nil, _ => .nil
  | .term m c p, q => add (scale m c q) (mul p q)

variable {R : Type} [CommRing R] (v : ℕ →* R)

def eval : Sp → R
  | .nil => 0
  | .term m c p => (c : R) * v m + eval p

theorem eval_cat (p q : Sp) : eval v (cat p q) = eval v p + eval v q := by
  induction p with
  | nil => simp [eval,cat]
  | term m c p ih => simp [eval,cat,ih,add_assoc]

theorem eval_join (n : ℕ) (p q : Sp) : eval v (join n p q) = eval v p + eval v q := by
  induction n generalizing p q with
  | zero => exact eval_cat v p q
  | succ n ih =>
    cases p with
    | nil => simp [join,eval]
    | term m c p =>
      cases q with
      | nil => simp [join,eval]
      | term k d q =>
        rw [join]
        split
        · simp only [eval,ih,add_assoc]
        split
        · simp only [eval,ih]
          ring
        have h : m = k := by omega
        subst k
        split
        next he =>
          have : c = -d := eq_neg_of_add_eq_zero_left he
          rw [this,ih,eval,eval,Int.cast_neg]
          ring
        · rw [eval,ih,eval,eval,Int.cast_add]
          ring

theorem eval_add (p q : Sp) : eval v (add p q) = eval v p + eval v q := eval_join v _ _ _

theorem eval_scale (m : ℕ) (c : ℤ) (q : Sp) :
    eval v (scale m c q) = (c : R) * v m * eval v q := by
  induction q with
  | nil => simp [eval,scale]
  | term k d p ih =>
    rw [scale,eval,ih,eval,Int.cast_mul,map_mul]
    ring

theorem eval_mul (p q : Sp) : eval v (mul p q) = eval v p * eval v q := by
  induction p with
  | nil => simp [eval,mul]
  | term m c p ih =>
    rw [mul,eval_add,ih,eval_scale,eval,add_mul]

end Sp
end Seven67
end

section
namespace Seven67

def key : I → ℕ := Sum.elim ![2,3,5,7,11,13] ![
  17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
  79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]

set_option maxHeartbeats 2000000 in
private theorem key_prime : ∀ i, Nat.Prime (key i) := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem key_inj : ∀ i j, key i = key j → i = j := by decide +kernel

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
noncomputable def chars (z : I → R) : ℕ →* R where
  toFun n := if n = 0 then 0 else ∏ i, z i ^ (n.factorization (key i))
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha,hb,Nat.factorization_mul ha hb,pow_add,Finset.prod_mul_distrib]

theorem chars_key (z : I → R) (i : I) : chars z (key i) = z i := by
  change (if key i = 0 then 0 else ∏ j, z j ^ (key i).factorization (key j)) = z i
  rw [ite_eq_right (key_prime i).ne_zero, Finset.prod_eq_single i]
  · rw [(key_prime i).factorization_self,pow_one]
  · intro j _ hji
    rw [(key_prime i).factorization,Finsupp.single_apply,ite_eq_right (fun hij => hji (key_inj _ _ hij.symm)),pow_zero]
  · simp

abbrev Txt := List (ℤ × List I)

namespace Txt
def code : Txt → Sp
  | [] => .nil
  | (c,m) :: p => .term (m.map key).prod c (code p)

def read (z : I → R) : Txt → R
  | [] => 0
  | (c,m) :: p => c * (m.map z).prod + read z p

theorem eval (z : I → R) (p : Txt) : Sp.eval (chars z) (code p) = read z p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c,m⟩ := t
    rw [code,Sp.eval,read,ih,map_list_prod,List.map_map]
    simp [Function.comp_def,chars_key]

theorem read_map (z : I → R) (f : R →+* S) (p : Txt) :
    f (read z p) = read (f ∘ z) p := by
  induction p with
  | nil => exact map_zero _
  | cons t p ih =>
    obtain ⟨c,m⟩ := t
    rw [read,read,map_add,map_mul,map_intCast,ih,map_list_prod,List.map_map]

def okay (a b : ℕ) (p : Txt) : Bool :=
  p.all (fun t => (t.2.map wt).sum + a == b)

theorem read_hom {a b : ℕ} (z : I → Pol A) (hz : ∀ i, hom wt (z i) 0 (wt i))
    (p : Txt) (h : okay a b p = true) : hom wt (read z p) a b := by
  have hprod (m : List I) : hom wt (m.map z).prod 0 (m.map wt).sum := by
    induction m with
    | nil => simpa using (hom.one (A := A) 0)
    | cons i m ih => simpa using hom.mul (hz i) ih
  induction p with
  | nil => exact hom.zero _ _
  | cons t p ih =>
    obtain ⟨c,m⟩ := t
    simp only [okay,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [read]
    apply hom.add _ (ih h.2)
    intro d hd
    have hd' := ((hom.int c 0).mul (hprod m)) d hd
    have hm := h.1
    omega

end Txt
end Seven67
end

section
namespace Seven67

def table : H → H → Txt := ![
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[(1,[.inr 29])],[],[],[(-1,[.inr 28])],[(1,[.inr 27])],[(1,[.inr 26])],[],[(-1,[.inr 25])],[(1,[.inr 24])],[(1,[.inr 23])],[(-1,[.inr 22])],[(1,[.inr 20])],[(1,[.inr 19])],[(-1,[.inr 17])],[(-1,[.inr 15])],[(1,[.inr 13])],[(-1,[.inr 9])],[(-1,[.inr 3])],[(1,[.inl 3])]],
  ![[],[],[],[],[],[],[(-1,[.inr 29])],[],[],[(1,[.inr 26])],[],[(-1,[.inr 25])],[(-1,[.inr 24])],[],[(1,[.inr 22])],[],[(1,[.inr 21])],[(-1,[.inr 18])],[],[(-1,[.inr 15])],[],[],[(1,[.inr 10])],[],[(-1,[.inr 6])],[(-1,[.inr 4])],[(1,[.inr 1])],[],[(1,[.inl 0]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[(-1,[])],[],[]],
  ![[],[],[],[],[],[],[(-1,[.inr 27])],[],[(1,[.inr 25])],[(-1,[.inr 23])],[(-1,[.inr 22])],[],[(1,[.inr 19])],[(1,[.inr 18])],[],[(-1,[.inr 15])],[(-1,[.inr 14])],[],[(1,[.inr 10])],[],[],[(-1,[.inr 4])],[],[],[(-3,[.inl 0]),(-2,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[],[],[],[],[]],
  ![[],[],[],[],[(-1,[.inr 25])],[(-1,[.inr 22])],[(1,[.inr 17])],[(1,[.inr 15])],[],[(-1,[.inr 9])],[],[],[(-1,[.inr 3])],[(-1,[.inr 1])],[],[],[(2,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(1,[.inl 3]),(1,[.inl 4]),(1,[.inl 5])],[(1,[])],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[],[],[],[(-1,[.inr 25])],[],[],[],[],[],[],[(1,[.inr 29])],[],[(-1,[.inr 28])],[],[(1,[.inr 27])],[(1,[.inr 26])],[],[],[],[(1,[.inr 23])],[],[(1,[.inr 21])],[],[(-1,[.inr 18])],[(1,[.inr 16])],[(1,[.inr 14])],[(-1,[.inr 12])],[(-1,[.inr 10])],[(1,[.inr 8])],[(-1,[.inr 5])],[(-1,[.inl 2]),(-1,[.inl 3])],[(-1,[])]],
  ![[],[],[],[(-1,[.inr 22])],[],[],[],[],[(1,[.inr 29])],[(-1,[.inr 28])],[],[(1,[.inr 27])],[],[],[],[(1,[.inr 24])],[],[],[(-1,[.inr 21])],[(1,[.inr 19])],[(1,[.inr 18])],[],[(-1,[.inr 14])],[],[(-1,[.inr 11])],[],[(1,[.inr 7])],[(1,[.inr 4])],[(-1,[.inr 2])],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 3])],[(1,[])],[]],
  ![[],[(-1,[.inr 29])],[(-1,[.inr 27])],[(1,[.inr 17])],[],[],[],[(1,[.inr 28])],[],[],[],[],[],[],[],[(-1,[.inr 20])],[],[],[(1,[.inr 16])],[(-1,[.inr 13])],[(-1,[.inr 12])],[(-1,[.inr 11])],[(1,[.inr 8])],[(1,[.inr 7])],[],[(-1,[.inr 2])],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3])],[],[(-1,[])],[],[]],
  ![[],[],[],[(1,[.inr 15])],[],[],[(1,[.inr 28])],[],[(-1,[.inr 26])],[],[(1,[.inr 24])],[(1,[.inr 23])],[],[(-1,[.inr 21])],[(-1,[.inr 19])],[],[],[(1,[.inr 14])],[],[],[(-1,[.inr 10])],[],[],[(1,[.inr 4])],[(-1,[.inr 0])],[],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(1,[])],[],[],[]],
  ![[],[],[(1,[.inr 25])],[],[],[(1,[.inr 29])],[],[(-1,[.inr 26])],[],[],[],[],[(1,[.inr 20])],[],[(-1,[.inr 17])],[],[(-1,[.inr 16])],[(1,[.inr 12])],[],[(1,[.inr 9])],[],[(-1,[.inr 6])],[(-1,[.inr 5])],[(1,[.inr 1])],[],[(1,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[],[(-1,[])],[(1,[])],[],[],[]],
  ![[],[(1,[.inr 26])],[(-1,[.inr 23])],[(-1,[.inr 9])],[],[(-1,[.inr 28])],[],[],[],[],[(-1,[.inr 20])],[],[],[(1,[.inr 16])],[(1,[.inr 13])],[],[],[(-1,[.inr 8])],[],[],[(1,[.inr 5])],[(-1,[.inr 0])],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(1,[])],[(-1,[])],[],[],[],[],[]],
  ![[],[],[(-1,[.inr 22])],[],[(1,[.inr 29])],[],[],[(1,[.inr 24])],[],[(-1,[.inr 20])],[],[(1,[.inr 17])],[],[],[],[],[(-1,[.inr 11])],[(1,[.inr 7])],[(-1,[.inr 6])],[(1,[.inr 3])],[(1,[.inr 1])],[],[(2,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[],[],[(1,[])],[],[],[],[],[],[]],
  ![[],[(-1,[.inr 25])],[],[],[],[(1,[.inr 27])],[],[(1,[.inr 23])],[],[],[(1,[.inr 17])],[],[(-1,[.inr 13])],[(-1,[.inr 12])],[],[(1,[.inr 9])],[(1,[.inr 8])],[],[(-1,[.inr 5])],[],[],[(-3,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[(1,[])],[],[],[],[],[],[],[]],
  ![[],[(-1,[.inr 24])],[(1,[.inr 19])],[(-1,[.inr 3])],[(-1,[.inr 28])],[],[],[],[(1,[.inr 20])],[],[],[(-1,[.inr 13])],[],[(1,[.inr 11])],[],[],[],[(-1,[.inr 2])],[(-1,[.inr 0])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(1,[])],[(-1,[])],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 29])],[],[(1,[.inr 18])],[(-1,[.inr 1])],[],[],[],[(-1,[.inr 21])],[],[(1,[.inr 16])],[],[(-1,[.inr 12])],[(1,[.inr 11])],[],[(-1,[.inr 7])],[(1,[.inr 6])],[],[],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4])],[],[],[(1,[])],[],[],[],[],[],[],[],[],[]],
  ![[],[(1,[.inr 22])],[],[],[(1,[.inr 27])],[],[],[(-1,[.inr 19])],[(-1,[.inr 17])],[(1,[.inr 13])],[],[],[],[(-1,[.inr 7])],[],[(1,[.inr 3])],[(1,[.inr 2])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[(1,[])],[],[],[],[],[],[],[],[],[],[]],
  ![[],[],[(-1,[.inr 15])],[],[(1,[.inr 26])],[(1,[.inr 24])],[(-1,[.inr 20])],[],[],[],[],[(1,[.inr 9])],[],[(1,[.inr 6])],[(1,[.inr 3])],[],[(1,[.inr 0])],[(2,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 28])],[(1,[.inr 21])],[(-1,[.inr 14])],[(2,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(1,[.inl 3]),(1,[.inl 4]),(1,[.inl 5])],[],[],[],[],[(-1,[.inr 16])],[],[(-1,[.inr 11])],[(1,[.inr 8])],[],[],[(1,[.inr 2])],[(1,[.inr 0])],[],[],[],[(-1,[])],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 27])],[(-1,[.inr 18])],[],[(1,[])],[],[],[],[(1,[.inr 14])],[(1,[.inr 12])],[(-1,[.inr 8])],[(1,[.inr 7])],[],[(-1,[.inr 2])],[],[],[(2,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 26])],[],[(1,[.inr 10])],[(1,[])],[],[(-1,[.inr 21])],[(1,[.inr 16])],[],[],[],[(-1,[.inr 6])],[(-1,[.inr 5])],[(-1,[.inr 0])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[],[(-1,[.inr 15])],[],[],[(1,[.inr 23])],[(1,[.inr 19])],[(-1,[.inr 13])],[],[(1,[.inr 9])],[],[(1,[.inr 3])],[],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4])],[],[],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 25])],[],[],[],[],[(1,[.inr 18])],[(-1,[.inr 12])],[(-1,[.inr 10])],[],[(1,[.inr 5])],[(1,[.inr 1])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[(-1,[])],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 24])],[],[(-1,[.inr 4])],[],[(1,[.inr 21])],[],[(-1,[.inr 11])],[],[(-1,[.inr 6])],[(-1,[.inr 0])],[],[(-3,[.inl 0]),(-1,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 23])],[(1,[.inr 10])],[],[],[],[(-1,[.inr 14])],[(1,[.inr 8])],[],[(-1,[.inr 5])],[],[(2,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[],[(1,[])],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 22])],[],[],[],[(-1,[.inr 18])],[],[(1,[.inr 7])],[(1,[.inr 4])],[(1,[.inr 1])],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 20])],[(-1,[.inr 6])],[(-3,[.inl 0]),(-2,[.inl 1]),(-2,[.inl 2]),(-1,[.inl 3]),(-2,[.inl 4]),(-1,[.inl 5])],[],[(1,[.inr 16])],[(-1,[.inr 11])],[],[(-1,[.inr 0])],[],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 19])],[(-1,[.inr 4])],[],[],[(1,[.inr 14])],[],[(-1,[.inr 2])],[],[(1,[.inl 0]),(1,[.inl 1]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[(1,[])],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 17])],[(1,[.inr 1])],[(-1,[])],[],[(-1,[.inr 12])],[(1,[.inr 7])],[],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 3]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 15])],[],[],[],[(-1,[.inr 10])],[(1,[.inr 4])],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 3])],[],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 13])],[(1,[.inl 0]),(1,[.inl 2]),(1,[.inl 3]),(1,[.inl 4])],[],[],[(1,[.inr 8])],[(-1,[.inr 2])],[],[(1,[])],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 9])],[(-1,[])],[],[],[(-1,[.inr 5])],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 3])],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 3])],[],[],[],[(-1,[.inl 2]),(-1,[.inl 3])],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inl 3])],[],[],[],[(-1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]


def mat {R : Type} [CommRing R] (z : I → R) : Matrix H H R :=
  Matrix.of fun i j => Txt.read z (table i j)

def sliceT : I → Txt := Sum.elim ![[],[(1,[.inl 1])],[],[],[],[(-1,[.inl 1]),(1,[.inl 5])]]
  ![[],[(1,[.inr 1]),(-1,[.inl 1,.inl 5])],[],[],[(1,[.inr 4]),(-1,[.inl 1,.inl 5]),(-1,[.inl 5,.inl 5])],[],[(1,[.inr 6])],[],[],[],[(1,[.inr 10]),(1,[.inl 5,.inr 4])],[(1,[.inr 11])],[],[],[(1,[.inr 14])],[],[(1,[.inr 16]),(1,[.inr 1,.inr 6]),(1,[.inl 5,.inr 11]),(-1,[.inr 4,.inr 6])],[],[],[],[(1,[.inr 20])],[(1,[.inr 21]),(1,[.inl 1,.inr 16]),(-1,[.inr 1,.inr 11]),(1,[.inr 4,.inr 11]),(-1,[.inr 6,.inr 10])],[],[],[],[],[(1,[.inr 26])],[],[],[(1,[.inr 29])]]
def coordT : I → Txt := Sum.elim ![[(1,[.inl 0])],[(1,[.inl 1])],[(1,[.inl 2])],[(1,[.inl 3])],[(1,[.inl 4])],[(1,[.inl 5])]]
  ![[(1,[.inr 0])],[(1,[.inr 1])],[(1,[.inr 2])],[(1,[.inr 3])],[(1,[.inr 4])],[(1,[.inr 5])],[(-1,[.inr 6]),(1,[.inr 10]),(1,[.inl 5,.inr 1]),(-1,[.inl 5,.inr 4])],[(1,[.inr 7])],[(1,[.inr 8])],[(1,[.inr 9])],[(1,[.inr 10])],[(1,[.inr 11])],[(1,[.inr 12])],[(1,[.inr 13])],[(1,[.inr 14])],[(1,[.inr 15])],[(-1,[.inr 16]),(-1,[.inl 1,.inr 14]),(1,[.inr 1,.inr 6]),(1,[.inl 5,.inr 11]),(-1,[.inr 1,.inr 10])],[(1,[.inr 17])],[(1,[.inr 18])],[(1,[.inr 19])],[(-1,[.inr 20]),(-1,[.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inr 1,.inr 10]),(1,[.inl 5,.inr 4,.inr 6]),(-1,[.inl 5,.inr 4,.inr 10])],[(1,[.inr 21])],[(1,[.inr 22])],[(1,[.inr 23])],[(1,[.inr 24])],[(1,[.inr 25])],[(1,[.inr 26]),(1,[.inr 1,.inr 20]),(1,[.inr 6,.inr 16]),(1,[.inl 1,.inl 5,.inr 20]),(-1,[.inr 10,.inr 16]),(1,[.inl 5,.inl 5,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 14]),(1,[.inl 1,.inl 5,.inr 4,.inr 14]),(1,[.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inr 1,.inr 11]),(-1,[.inl 5,.inr 1,.inr 1,.inr 10]),(-1,[.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inr 4,.inr 11]),(1,[.inl 5,.inr 1,.inr 4,.inr 10])],[(1,[.inr 27])],[(1,[.inr 28])],[(-1,[.inr 29]),(-1,[.inr 1,.inr 26]),(-1,[.inr 11,.inr 20]),(1,[.inl 1,.inr 6,.inr 20]),(1,[.inl 1,.inr 14,.inr 16]),(-1,[.inr 1,.inr 6,.inr 16]),(-1,[.inl 5,.inr 11,.inr 16]),(1,[.inr 1,.inr 10,.inr 16]),(-1,[.inl 5,.inl 5,.inr 1,.inr 20])]]

end Seven67
end

section
namespace Seven67
variable {R : Type} [CommRing R]

def Sp.sum {n : ℕ} (f : Fin n → Sp) : Sp :=
  (List.ofFn f).foldr Sp.add .nil

theorem Sp.eval_sum {n : ℕ} (v : ℕ →* R) (f : Fin n → Sp) :
    Sp.eval v (Sp.sum f) = ∑ i, Sp.eval v (f i) := by
  induction n with
  | zero => simp [Sp.sum,Sp.eval]
  | succ n ih =>
    unfold Sp.sum
    rw [List.ofFn_succ,List.foldr_cons,Sp.eval_add,Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih _)

def Sp.c (a : ℤ) : Sp := if a = 0 then .nil else .term 1 a .nil

theorem Sp.eval_c (v : ℕ →* R) (a : ℤ) : Sp.eval v (Sp.c a) = a := by
  by_cases ha : a = 0 <;> simp [Sp.c,ha,Sp.eval]

def Sp.neg := Sp.scale 1 (-1)

theorem Sp.eval_neg (v : ℕ →* R) (p : Sp) : Sp.eval v (Sp.neg p) = - Sp.eval v p := by
  simp [Sp.neg,Sp.eval_scale]

def Txt.act (z : I → Sp) : Txt → Sp
  | [] => .nil
  | (a,m)::p => Sp.add (m.foldr (fun i b => Sp.mul (z i) b) (Sp.c a)) (Txt.act z p)

theorem Txt.eval_act (v : ℕ →* R) (z : I → Sp) (p : Txt) :
    Sp.eval v (Txt.act z p) = Txt.read (fun i => Sp.eval v (z i)) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c,m⟩ := t
    rw [Txt.act,Sp.eval_add,ih,Txt.read]
    congr 1
    induction m with
    | nil => simp [Sp.eval_c]
    | cons i m hm =>
      simp only [List.foldr_cons, Sp.eval_mul, hm, List.map_cons,List.prod_cons]
      ring

def readF (t : I → Txt) (z : I → R) := fun i => Txt.read z (t i)

theorem Txt.eval_act_code (z : I → R) (s : I → Txt) (p : Txt) :
    Sp.eval (chars z) (Txt.act (Txt.code ∘ s) p) = Txt.read (readF s z) p := by
  simp only [Txt.eval_act,Function.comp_apply,Txt.eval]
  rfl

theorem readF_hom {A : Type} [CommRing A] (t : I → Txt) (z : I → Pol A)
    (hz : ∀ i, hom wt (z i) 0 (wt i)) (ht : ∀ i, Txt.okay 0 (wt i) (t i) = true) :
    ∀ i, hom wt (readF t z i) 0 (wt i) := fun i => Txt.read_hom z hz _ (ht i)

theorem readF_map {S : Type} [CommRing S] (f : R →+* S) (t : I → Txt) (z : I → R) :
    f ∘ readF t z = readF t (f ∘ z) := funext fun _ => Txt.read_map _ _ _

end Seven67
end

section
namespace Seven67

theorem q_add {R : Type} [CommRing R] (m : Matrix H H R)
    (hs : ∀ i j, m i j = m j i) (hd : ∀ i, m i i = 0) (v w : H → R) :
    q m (v+w) = q m v + q m w + ∑ i, v i * (∑ j, m i j * w j) := by
  let B (i j : H) := if i < j then v i * (m i j * w j) else 0
  let D (i j : H) := if i < j then w i * (m i j * v j) else 0
  have hcross : (∑ i, v i * (∑ j, m i j * w j)) =
      (∑ i, ∑ j, B i j) + (∑ j, ∑ i, D j i) := by
    rw [Finset.sum_comm (f := D),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [B,D,h,not_lt.mpr h.le]
    · subst j; simp [B,D,hd]
    · simp [B,D,h,not_lt.mpr h.le,hs j i]; ring
  rw [hcross]
  unfold q
  simp only [← Finset.sum_add_distrib,Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [B,D,ite_eq_left h]; ring
  · simp [B,D,h]

private theorem tail_ortho {R : Type} [CommRing R] {m : Matrix H H R}
    {C : J → H → R} {F : I → R} (h : Split m C F) (v : H → R) (y : J → R) :
    ∑ i, tail v i * (∑ j, m i j * lin C y j) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < 4
  · simp [tail,hi]
  · apply mul_eq_zero_of_right
    simp only [lin, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul,h.ortho k i (not_lt.mp hi),zero_mul]


theorem assemble {A : Type} [CommRing A] (m : Matrix H H (Pol A)) (C : J → H → Pol A)
    (F : I → Pol A) (hs : ∀ i j, m i j = m j i) (hd : ∀ i, m i i = 0)
    (h : Split m C F) (hc : Good C) :
    ∃ P : Matrix H H (Pol A), IsUnit P.det ∧
      (∀ j k : H, hom wt (P j k) (htU k) (htU j)) ∧
      ∀ v : H → Pol A, q m (P.mulVec v) = q m (tail v) - form F (v ∘ low) := by
  let P : Matrix H H (Pol A) := Matrix.of fun i j =>
    (if i = j then (if i.val < 4 then 0 else 1) else 0) +
      ∑ k : J, if low k = j then C k i else 0
  have lo (i : H) (j : J) : P i (low j) = C j i := by
    have inj (k : J) : low k = low j ↔ k = j := by simp [low,Fin.ext_iff]
    have he : (if i = low j then (if i.val < 4 then (0 : Pol A) else 1) else 0) = 0 := by
      by_cases hij : i = low j
      · subst i; simp [low]
      · simp [hij]
    simp [P,he,inj]
  have hi (i j : H) (hj : ¬ j.val < 4) : P i j = if i = j then 1 else 0 := by
    have hn (k : J) : low k ≠ j := fun e => hj (e ▸ k.isLt : j.val < 4)
    by_cases hij : i = j
    · subst i; simp [P,hn,hj]
    · simp [P,hn,hij]
  have hdiag (i : H) : P i i = 1 := by
    by_cases hlt : i.val < 4
    · let k : J := ⟨i.val,hlt⟩
      exact (lo i k).trans (h.diag k)
    · simp [hi i i hlt]
  have htri : P.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    by_cases hlt : j.val < 4
    · let k : J := ⟨j.val,hlt⟩
      let a : J := ⟨i.val,lt_trans hij hlt⟩
      exact (lo i k).trans (h.tri a k hij)
    · simp [hi i j hlt,hij.ne]
  refine ⟨P,?_,?_,?_⟩
  · rw [Matrix.det_of_isLowerTriangular P htri]
    simp [hdiag]
  · intro i j
    by_cases hlt : j.val < 4
    · let k : J := ⟨j.val,hlt⟩
      change hom wt (P i (low k)) (htU (low k)) (htU i)
      rw [lo]
      exact hc _ _
    rw [hi i j hlt]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      intro d hd
      have hzero := MvPolynomial.isWeightedHomogeneous_one A wt (MvPolynomial.mem_support_iff.mp hd)
      simp only [Finsupp.weight_eq_sum,smul_eq_mul] at hzero
      rw [hzero,zero_add]
    · simp [hij,hom]
  · intro v
    have hm : P.mulVec v = tail v + lin C (v ∘ low) := by
      funext i
      simp only [P,Matrix.mulVec,dotProduct,Matrix.of_apply,add_mul,Finset.sum_add_distrib,
        Finset.sum_mul,ite_mul,zero_mul,Pi.add_apply]
      rw [Finset.sum_comm (s := Finset.univ (α := H)) (t := Finset.univ (α := J))]
      simp [tail,lin]
    rw [hm,q_add m hs hd,h.red,tail_ortho h,add_zero,sub_eq_add_neg]

end Seven67
end

section
namespace Seven67
variable {R : Type} [CommRing R]

def dot (m : Matrix H H R) (i : H) (w : H → R) : R :=
  ∑ k, m i k * w k

def bil (m : Matrix H H R) (v w : H → R) : R :=
  ∑ i, v i * dot m i w

theorem double_q (m : Matrix H H R) (hs : ∀ i j, m i j = m j i)
    (hd : ∀ i, m i i = 0) (v : H → R) : 2 * q m v = bil m v v := by
  have h : q m (v + v) = 4 * q m v := by
    simp only [q,Pi.add_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  have e := q_add m hs hd v v
  change q m (v+v) = q m v + q m v + bil m v v at e
  linear_combination e - h

theorem dot_lin (m : Matrix H H R) (i : H) (C : J → H → R) (y : J → R) :
    dot m i (lin C y) = ∑ k, y k * dot m i (C k) := by
  simp only [dot,lin,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem bil_lin (m : Matrix H H R) (C : J → H → R) (y : J → R) :
    bil m (lin C y) (lin C y) = ∑ j, ∑ k, y j * y k * bil m (C j) (C k) := by
  rw [Finset.sum_comm (f := fun j k => y j * y k * bil m (C j) (C k))]
  unfold bil
  simp only [dot_lin,lin,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_low (f : H → R) (hf : ∀ i : H, 4 ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ j, f (low j) := by
  have hl (i : H) : f i = ∑ j : J, if i = low j then f i else 0 := by
    by_cases hi : i.val < 4
    · let j : J := ⟨i.val,hi⟩
      have e (k : J) : i = low k ↔ j = k := by simp [j,low,Fin.ext_iff]
      simp [e]
    · simp [hf i (by omega)]
  calc
    _ = ∑ i : H, ∑ j : J, if i = low j then f i else 0 := Finset.sum_congr rfl (fun i _ => hl i)
    _ = _ := by rw [Finset.sum_comm]; simp

end Seven67
end

section
namespace Seven67

set_option maxHeartbeats 3000000 in
private theorem table_symm : ∀ i j, table i j = table j i := by decide +kernel

private theorem table_diag : ∀ i, table i i = [] := by decide +kernel

theorem mat_symm {R : Type} [CommRing R] (z : I → R) (i j : H) :
    mat z i j = mat z j i := congrArg (Txt.read z) (table_symm i j)

theorem mat_diag {R : Type} [CommRing R] (z : I → R) (i : H) :
    mat z i i = 0 := congrArg (Txt.read z) (table_diag i)

-- A pivot order obtained by choosing a row with only one remaining nonzero entry.
private def blockRows : Fin 28 → Fin 28 :=
  ![27,26,25,23,24,20,22,17,19,21,14,18,15,11,16,12,9,13,6,8,10,5,7,3,4,2,1,0]
private def blockCols : Fin 28 → Fin 28 :=
  ![0,1,2,4,3,7,5,10,8,6,13,9,12,16,11,15,18,14,21,19,17,22,20,24,23,25,26,27]

set_option maxHeartbeats 3000000 in
private theorem block_tri : ∀ i j : Fin 28, i < j →
    table (high (blockRows i)) (high (blockCols j)) = [] := by decide +kernel

private theorem block_pivots : ∀ i : Fin 28,
    table (high (blockRows i)) (high (blockCols i)) = [(1,[])] ∨
    table (high (blockRows i)) (high (blockCols i)) = [(-1,[])] := by decide +kernel

private theorem block_submatrix_unit {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (r c : n → n) (h : IsUnit (M.submatrix r c).det) :
    IsUnit M.det := by
  have he : (1 : Matrix n n R).submatrix r (Equiv.refl n) * M *
      (1 : Matrix n n R).submatrix (Equiv.refl n) c = M.submatrix r c := by
    rw [Matrix.one_submatrix_mul,Matrix.mul_submatrix_one,Matrix.submatrix_submatrix]
    rfl
  rw [← he,Matrix.det_mul,Matrix.det_mul,IsUnit.mul_iff,IsUnit.mul_iff] at h
  exact h.1.2

theorem block_unit {R : Type} [CommRing R] (z : I → R) :
    IsUnit (Matrix.det (Matrix.of fun j k : Fin 28 => mat z (high j) (high k))) := by
  let M := Matrix.of fun j k : Fin 28 => mat z (high j) (high k)
  apply block_submatrix_unit M blockRows blockCols
  have ht : (M.submatrix blockRows blockCols).IsLowerTriangular := by
    intro i j hij
    exact congrArg (Txt.read z) (block_tri i j hij)
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply IsUnit.prod_iff.mpr
  intro i _
  change IsUnit (Txt.read z (table (high (blockRows i)) (high (blockCols i))))
  rcases block_pivots i with h|h <;> simp [h,Txt.read]

end Seven67
end

section
namespace Seven67

def rawSign (a b : Fin 7 → ℤ) : ℤ :=
  if ((∑ j, a j * b j) - a 0 * (b 1 + b 2 + b 4) -
      a 2 * b 3 - a 4 * b 5 - a 5 * b 6) % 2 = 0 then 1 else -1

def sameRoot (a b : Fin 7 → ℤ) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3 &&
  a 4 == b 4 && a 5 == b 5 && a 6 == b 6

theorem sameRoot_eq (a b : Fin 7 → ℤ) : sameRoot a b = true ↔ a = b := by
  constructor
  · simp only [sameRoot,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩
    funext i
    fin_cases i <;> assumption
  rintro rfl
  simp [sameRoot]

def rawTxt (j k : H) : Txt :=
  let a := root (u j)
  let b := root (u k)
  let t := b - top
  let r := a + t
  let s := rawSign b (-top)
  if sameRoot r 0 then
    (List.ofFn fun i : Fin 6 =>
      let d := a i.castSucc - a 6 * top i.castSucc
      if d = 0 then [] else [(-s*d,[Sum.inl i])]).flatten
  else
    let c := s * rawSign a t
    (if ∃ v : Fin 7, sameRoot r (Pi.single v 1) then [(c,[])] else []) ++
      (List.ofFn fun i : Fin 30 =>
        if sameRoot r (-root (l i)) then [(c,[Sum.inr i])] else []).flatten

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow0 : ∀ k, rawTxt 0 k = table 0 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow1 : ∀ k, rawTxt 1 k = table 1 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow2 : ∀ k, rawTxt 2 k = table 2 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow3 : ∀ k, rawTxt 3 k = table 3 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow4 : ∀ k, rawTxt 4 k = table 4 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow5 : ∀ k, rawTxt 5 k = table 5 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow6 : ∀ k, rawTxt 6 k = table 6 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow7 : ∀ k, rawTxt 7 k = table 7 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow8 : ∀ k, rawTxt 8 k = table 8 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow9 : ∀ k, rawTxt 9 k = table 9 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow10 : ∀ k, rawTxt 10 k = table 10 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow11 : ∀ k, rawTxt 11 k = table 11 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow12 : ∀ k, rawTxt 12 k = table 12 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow13 : ∀ k, rawTxt 13 k = table 13 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow14 : ∀ k, rawTxt 14 k = table 14 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow15 : ∀ k, rawTxt 15 k = table 15 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow16 : ∀ k, rawTxt 16 k = table 16 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow17 : ∀ k, rawTxt 17 k = table 17 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow18 : ∀ k, rawTxt 18 k = table 18 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow19 : ∀ k, rawTxt 19 k = table 19 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow20 : ∀ k, rawTxt 20 k = table 20 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow21 : ∀ k, rawTxt 21 k = table 21 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow22 : ∀ k, rawTxt 22 k = table 22 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow23 : ∀ k, rawTxt 23 k = table 23 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow24 : ∀ k, rawTxt 24 k = table 24 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow25 : ∀ k, rawTxt 25 k = table 25 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow26 : ∀ k, rawTxt 26 k = table 26 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow27 : ∀ k, rawTxt 27 k = table 27 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow28 : ∀ k, rawTxt 28 k = table 28 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow29 : ∀ k, rawTxt 29 k = table 29 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow30 : ∀ k, rawTxt 30 k = table 30 k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rootRow31 : ∀ k, rawTxt 31 k = table 31 k := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem rawTxt_eq : ∀ j k, rawTxt j k = table j k := by
  intro j
  fin_cases j
  · exact rootRow0
  · exact rootRow1
  · exact rootRow2
  · exact rootRow3
  · exact rootRow4
  · exact rootRow5
  · exact rootRow6
  · exact rootRow7
  · exact rootRow8
  · exact rootRow9
  · exact rootRow10
  · exact rootRow11
  · exact rootRow12
  · exact rootRow13
  · exact rootRow14
  · exact rootRow15
  · exact rootRow16
  · exact rootRow17
  · exact rootRow18
  · exact rootRow19
  · exact rootRow20
  · exact rootRow21
  · exact rootRow22
  · exact rootRow23
  · exact rootRow24
  · exact rootRow25
  · exact rootRow26
  · exact rootRow27
  · exact rootRow28
  · exact rootRow29
  · exact rootRow30
  · exact rootRow31

end Seven67
end

section
namespace Seven67
variable {R : Type} [CommRing R]

private theorem read_append (X : I → R) (p q : Txt) :
    Txt.read X (p ++ q) = Txt.read X p + Txt.read X q := by
  induction p with
  | nil => simp [Txt.read]
  | cons a p ih =>
    obtain ⟨c,m⟩ := a
    rw [List.cons_append,Txt.read,Txt.read,ih,add_assoc]

private theorem read_flatten (X : I → R) (p : List Txt) :
    Txt.read X p.flatten = (p.map (Txt.read X)).sum := by
  induction p with
  | nil => simp [Txt.read]
  | cons a p ih =>
    rw [List.flatten_cons,read_append,ih,List.map_cons,List.sum_cons]

private theorem read_ofFn (X : I → R) {n : ℕ} (p : Fin n → Txt) :
    Txt.read X (List.ofFn p).flatten = ∑ i, Txt.read X (p i) := by
  rw [read_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem read_zero (X : I → R) (a : Fin 7 → ℤ) (s : ℤ) :
    Txt.read X (List.ofFn fun i : Fin 6 =>
      let d := a i.castSucc - a 6 * top i.castSucc
      if d = 0 then [] else [(-s*d,[Sum.inl i])]).flatten =
    (s : R) * (-(∑ i : Fin 6, ((a i.castSucc - a 6 * top i.castSucc : ℤ) : R) * X (Sum.inl i))) := by
  rw [read_ofFn,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  split
  · next h => rw [h]; simp [Txt.read]
  simp [Txt.read,mul_assoc]

private theorem read_nonzero (X : I → R) (r : Fin 7 → ℤ) (c : ℤ) :
    Txt.read X ((if ∃ v : Fin 7, sameRoot r (Pi.single v 1) then [(c,[])] else []) ++
      (List.ofFn fun i : Fin 30 =>
        if sameRoot r (-root (l i)) then [(c,[Sum.inr i])] else []).flatten) =
    (c : R) * ((if ∃ s : Fin 7, r = Pi.single s (1 : ℤ) then 1 else 0) +
            ∑ s : Fin 30, if r = -root (l s) then X (Sum.inr s) else 0) := by
  rw [read_append,read_ofFn,mul_add,Finset.mul_sum]
  congr 1
  · simp only [sameRoot_eq]
    split <;> simp [Txt.read]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sameRoot_eq]
  split <;> simp [Txt.read]

noncomputable def raw (X : I → R) (j k : H) : R :=
  let sg := fun a b : Fin 7 → ℤ =>
    if ((∑ j, a j * b j) - a 0 * (b 1 + b 2 + b 4) -
        a 2 * b 3 - a 4 * b 5 - a 5 * b 6) % 2 = 0 then (1 : R) else -1
  let a := root (u j)
  let b := root (u k)
  let t := b - top
  let r := a + t
  sg b (-top) *
    (if r = 0 then
      -(∑ s : Fin 6, ((a s.castSucc - a 6 * top s.castSucc : ℤ) : R) *
        X (Sum.inl s))
    else sg a t *
      ((if ∃ s : Fin 7, r = Pi.single s (1 : ℤ) then 1 else 0) +
        ∑ s : Fin 30, if r = -root (l s) then X (Sum.inr s) else 0))

private theorem sign_cast (a b : Fin 7 → ℤ) : (rawSign a b : R) =
    if ((∑ j, a j * b j) - a 0 * (b 1 + b 2 + b 4) -
        a 2 * b 3 - a 4 * b 5 - a 5 * b 6) % 2 = 0 then (1 : R) else -1 := by
  unfold rawSign
  split <;> simp

theorem raw_read (X : I → R) (j k : H) : raw X j k = Txt.read X (rawTxt j k) := by
  unfold raw rawTxt
  dsimp only
  let r := root (u j) + (root (u k) - top)
  have h := sameRoot_eq r 0
  by_cases hr : r = 0
  · rw [ite_eq_left hr, ite_eq_left (h.mpr hr), read_zero X (root (u j)),sign_cast]
  rw [ite_eq_right hr, ite_eq_right (mt h.mp hr), read_nonzero X r,Int.cast_mul,sign_cast,sign_cast,mul_assoc]

theorem raw_eq (X : I → R) (j k : H) : raw X j k = mat X j k := by
  rw [raw_read,rawTxt_eq]
  rfl

end Seven67
end

section
namespace Seven67

open MvPolynomial
variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem tri_weight (wt : I → ℕ) (p : MvPolynomial I A) (n : ℕ) :
    hom wt p 0 n ↔ IsWeightedHomogeneous wt p n := by
  simp only [hom, IsWeightedHomogeneous, mem_support_iff, Finsupp.weight_eq_sum,
    smul_eq_mul, add_zero]

omit [Fintype I] [DecidableEq I] in
private theorem tri_subst (wt : I → ℕ) (F : I → MvPolynomial I A)
    (hh : ∀ i, IsWeightedHomogeneous wt (F i) (wt i))
    (p : MvPolynomial I A) (n : ℕ) (hp : IsWeightedHomogeneous wt p n) :
    IsWeightedHomogeneous wt (bind₁ F p) n := by
  rw [p.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [bind₁_monomial, ← hp (mem_support_iff.mp hd), Finsupp.weight_apply,Finsupp.sum]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.prod
  exact fun j _ => (hh j).pow _

omit [DecidableEq I] in
theorem hom_bind (wt : I → ℕ) (_hw : ∀ i, 0 < wt i) (F : I → MvPolynomial I A)
    (hh : ∀ i, hom wt (F i) 0 (wt i)) (p : MvPolynomial I A) (a b : ℕ)
    (hp : hom wt p a b) : hom wt (bind₁ F p) a b := by
  classical
  by_cases hab : a ≤ b
  · have h : hom wt p 0 (b-a) := by
      intro d hd
      have := hp d hd
      omega
    have h' := (tri_weight wt _ _).mpr (tri_subst wt F (fun i => (tri_weight wt _ _).mp (hh i))
      p _ ((tri_weight wt _ _).mp h))
    intro d hd
    have := h' d hd
    omega
  · have he : p = 0 := support_eq_empty.mp (Finset.eq_empty_of_forall_notMem
      fun d hd => hab (by have := hp d hd; omega))
    simp [he,hom]

omit [Fintype I] [DecidableEq I] in
private theorem tri_lower (wt : I → ℕ) (hw : ∀ i, 0 < wt i)
    (p : MvPolynomial I A) (n : ℕ) (hp : IsWeightedHomogeneous wt p n)
    (hl : ∀ i, p.coeff (Finsupp.single i 1) = 0) (F : I → MvPolynomial I A)
    (hF : ∀ j, wt j < n → F j = X j) : bind₁ F p = p := by
  rw [p.as_sum,map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [bind₁_monomial,monomial_eq,Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finsupp.mem_support_iff.mp hj
  have he := Finsupp.weight_sub_single_add (w := wt) hj'
  rw [hp (mem_support_iff.mp hd)] at he
  have hlt : wt j < n := by
    by_contra hn
    have hz : Finsupp.weight wt (d - Finsupp.single j 1) = 0 := by omega
    have hz' : d - Finsupp.single j 1 = 0 := by
      ext i
      have := Finsupp.le_weight wt (hw i).ne' (d - Finsupp.single j 1)
      exact Nat.eq_zero_of_le_zero (this.trans hz.le)
    have hd' := Finsupp.sub_add_single_one_cancel hj'
    rw [hz', zero_add] at hd'
    exact mem_support_iff.mp hd (hd' ▸ hl j)
  rw [hF _ hlt]



private theorem tri_normalize (wt : I → ℕ) (F : I → MvPolynomial I A)
    (hh : ∀ i, IsWeightedHomogeneous wt (F i) (wt i))
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j => (F i).coeff (Finsupp.single j 1)))) :
    ∃ L : I → MvPolynomial I A, ∀ i, IsWeightedHomogeneous wt (L i) (wt i) ∧
      ∀ j, (bind₁ F (L i) - X i).coeff (Finsupp.single j 1) = 0 := by
  let J : Matrix I I A := Matrix.of fun i j => (F i).coeff (Finsupp.single j 1)
  let K (i j : I) : A := if wt j = wt i then J⁻¹ i j else 0
  have hJ (i j : I) (hne : wt j ≠ wt i) : J i j = 0 :=
    (hh i).coeff_eq_zero _ (by simpa only [Finsupp.weight_single,one_smul] using hne)
  have hK (i l : I) : ∑ j, K i j * J j l = if i = l then 1 else 0 := by
    by_cases hli : wt l = wt i
    · rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul J hjac,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : wt j = wt i
      · simp [K,hji]
      · rw [hJ j l (fun h => hji (h.symm.trans hli)),mul_zero,mul_zero]
    · rw [ite_eq_right (show i ≠ l from fun h => hli (congrArg wt h.symm))]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : wt j = wt i
      · rw [hJ _ _ (by rwa [hji]),mul_zero]
      · simp [K,hji]
  refine ⟨fun i => ∑ j, C (K i j) * X j, fun i => ⟨?_,?_⟩⟩
  · apply IsWeightedHomogeneous.sum
    intro j _
    by_cases hji : wt j = wt i
    · rw [← hji]
      exact (isWeightedHomogeneous_X A wt j).C_mul _
    · simp only [K,ite_eq_right hji,map_zero,zero_mul]
      exact isWeightedHomogeneous_zero A _ _
  · intro l
    simp only [map_sum,map_mul,bind₁_X_right,bind₁_C_right,coeff_sub,coeff_sum,coeff_C_mul,
      coeff_X,sub_eq_zero]
    simpa [J,Finsupp.single_eq_single_iff] using hK i l


theorem inverse (wt : I → ℕ) (hw : ∀ i, 0 < wt i) (F : I → MvPolynomial I A)
    (hh : ∀ i, hom wt (F i) 0 (wt i))
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j => (F i).coeff (Finsupp.single j 1)))) :
    ∃ G : I → MvPolynomial I A, ∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i ∧
      hom wt (G i) 0 (wt i) := by
  have hF (i) := (tri_weight wt _ _).mp (hh i)
  obtain ⟨L,hL⟩ := tri_normalize wt F hF hjac
  let R (i : I) := bind₁ F (L i) - X i
  have hR (i) : IsWeightedHomogeneous wt (R i) (wt i) :=
    (tri_subst wt F hF _ _ (hL i).1).sub (isWeightedHomogeneous_X A wt i)
  have hlow (i) := tri_lower wt hw (R i) _ (hR i) (hL i).2
  -- The nonlinear terms in R only involve variables of strictly smaller weight.
  have hpre (n : ℕ) : ∀ i, wt i = n →
      ∃ p : MvPolynomial I A, bind₁ F p = X i ∧ IsWeightedHomogeneous wt p (wt i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hn
      have hprev (j : I) : ∃ p : MvPolynomial I A, IsWeightedHomogeneous wt p (wt j) ∧
          (wt j < wt i → bind₁ F p = X j) := by
        by_cases hj : wt j < wt i
        · obtain ⟨p,hp,hq⟩ := ih (wt j) (hj.trans_eq hn) j rfl
          exact ⟨p,hq,fun _ => hp⟩
        · exact ⟨0,isWeightedHomogeneous_zero A _ _,fun h => (hj h).elim⟩
      choose g hg hg' using hprev
      refine ⟨L i - bind₁ g (R i),?_,(hL i).1.sub (tri_subst wt g hg _ _ (hR i))⟩
      rw [map_sub,bind₁_bind₁,hlow i _ hg']
      exact sub_sub_cancel _ _
  choose G hg hG using fun i => hpre (wt i) i rfl
  have he (p : MvPolynomial I A) : bind₁ F (bind₁ G p) = p := by
    rw [bind₁_bind₁,funext hg,bind₁_X_left]
    rfl
  refine ⟨G,fun i => ⟨hg i,?_,(tri_weight _ _ _).mpr (hG i)⟩⟩
  -- Surjectivity implies injectivity on each finitely generated weight space.
  let W := weightedHomogeneousSubmodule A wt (wt i)
  let _ : Module.Finite A W := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg A wt (fun j => (hw j).ne') _)
  let f : W →ₗ[A] W := (bind₁ F).toLinearMap.restrict
    (fun p hp => tri_subst wt F hF p _ hp)
  have hf : Function.Surjective f := by
    intro p
    exact ⟨⟨bind₁ G p.1,tri_subst wt G hG p.1 _ p.2⟩,Subtype.ext (he p.1)⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism f hf
  refine congrArg Subtype.val (hi
    (a₁ := ⟨bind₁ G (F i),tri_subst wt G hG _ _ (hF i)⟩)
    (a₂ := ⟨X i,isWeightedHomogeneous_X A wt i⟩) ?_)
  exact Subtype.ext ((he (F i)).trans (bind₁_X_right F i).symm)

end Seven67
end

section
namespace Seven67

abbrev Step := Fin 23

def sel : Step → I := ![.inl 4,.inl 3,.inl 0,.inl 2,.inr 0,.inr 2,.inr 3,.inr 5,.inr 7,.inr 9,.inr 8,.inr 13,.inr 12,.inr 15,.inr 17,.inr 18,.inr 19,.inr 22,.inr 23,.inr 24,.inr 25,.inr 27,.inr 28]

def part1 : Step → I → Txt := ![
  (Sum.elim ![[],[],[],[],[(1,[])],[(-2,[])]]
  ![[],[(-1,[.inl 5])],[],[],[],[],[(1,[.inr 0])],[(-1,[.inr 2])],[],[],[],[],[(-1,[.inr 8])],[],[],[],[],[(-1,[.inr 13])],[(-1,[.inr 14])],[],[],[],[(-1,[.inr 19])],[],[],[(-1,[.inr 23])],[],[],[],[(-1,[.inr 28])]]),
  (Sum.elim ![[(1,[])],[],[(-2,[])],[(1,[])],[],[]]
  ![[],[],[],[(-1,[.inl 2])],[],[],[],[],[],[(-1,[.inr 5])],[],[],[],[(-1,[.inr 8])],[],[(-1,[.inr 10])],[],[(-1,[.inr 12])],[],[(-1,[.inr 14])],[(-1,[.inr 16])],[],[(-1,[.inr 18])],[],[(-1,[.inr 21])],[],[],[],[],[]]),
  (Sum.elim ![[(1,[])],[(-2,[])],[],[],[],[]]
  ![[],[],[],[],[(-1,[.inl 1])],[],[],[],[],[],[(-1,[.inr 5])],[],[],[],[(-1,[.inr 8])],[(-1,[.inr 9])],[],[],[(-1,[.inr 12])],[(-1,[.inr 13])],[],[(-1,[.inr 16])],[(-1,[.inr 17])],[],[(-1,[.inr 20])],[],[],[],[],[]]),
  (Sum.elim ![[(-2,[])],[(1,[])],[(1,[])],[],[(1,[])],[]]
  ![[],[],[],[],[],[(-1,[.inl 0])],[],[],[(1,[.inr 2])],[(1,[.inr 3])],[(1,[.inr 4])],[],[(1,[.inr 7])],[],[],[],[(1,[.inr 11])],[],[],[],[],[],[],[(-1,[.inr 19])],[],[(-1,[.inr 22])],[(-1,[.inr 24])],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[(1,[])],[(-1,[])],[],[],[],[],[(4,[.inl 0]),(2,[.inl 1]),(3,[.inl 2]),(2,[.inl 3]),(3,[.inl 4]),(1,[.inl 5])],[],[],[],[],[(-1,[.inr 2])],[],[],[],[],[(-1,[.inr 8])],[],[],[],[(-1,[.inr 13])],[(-1,[.inr 14])],[],[],[(-1,[.inr 19])],[],[(-1,[.inr 23])],[],[],[(1,[.inr 27])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[(1,[])],[(-1,[])],[],[],[],[],[(-1,[.inl 4]),(-1,[.inl 5])],[],[],[],[(1,[.inr 0])],[(-1,[.inr 5])],[],[],[],[],[(-1,[.inr 9])],[(-1,[.inr 10])],[],[],[],[(-1,[.inr 15])],[],[],[],[],[(1,[.inr 23])],[],[(-1,[.inr 26])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[(1,[])],[],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 2])],[],[],[],[(1,[.inr 2])],[],[(1,[.inr 4])],[],[(1,[.inr 7])],[],[],[(1,[.inr 11])],[],[],[(1,[.inr 14])],[],[(1,[.inr 18])],[(1,[.inr 21])],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[(1,[])],[(-1,[])],[],[],[],[],[(-1,[.inl 0]),(-1,[.inl 1])],[],[],[],[(1,[.inr 2])],[(1,[.inr 3])],[],[],[(1,[.inr 7])],[],[],[(1,[.inr 11])],[],[(1,[.inr 13])],[],[(1,[.inr 17])],[(1,[.inr 20])],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[(1,[])],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 4]),(-1,[.inl 5])],[],[],[],[(1,[.inr 0])],[(1,[.inr 3])],[(1,[.inr 4])],[],[],[],[],[],[],[(1,[.inr 15])],[],[(1,[.inr 19])],[],[(-1,[.inr 24])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 4])],[],[],[],[(1,[.inr 1])],[],[(1,[.inr 4])],[(1,[.inr 6])],[],[],[(-1,[.inr 10])],[],[],[],[(1,[.inr 18])],[(1,[.inr 21])],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[(-1,[])],[],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 4])],[],[],[],[(1,[.inr 1])],[(1,[.inr 3])],[],[(1,[.inr 6])],[],[(-1,[.inr 9])],[],[],[],[(1,[.inr 17])],[(1,[.inr 20])],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 2]),(-1,[.inl 4]),(-1,[.inl 5])],[],[],[(1,[.inr 0])],[],[(1,[.inr 4])],[],[],[(-1,[.inr 10])],[],[(-1,[.inr 14])],[],[(1,[.inr 21])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 4]),(-1,[.inl 5])],[],[],[(1,[.inr 0])],[(1,[.inr 3])],[],[],[(-1,[.inr 9])],[],[(-1,[.inr 13])],[],[(1,[.inr 20])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(-1,[])],[],[],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 4])],[],[],[(1,[.inr 1])],[(1,[.inr 5])],[(1,[.inr 6])],[],[],[(-1,[.inr 12])],[(-1,[.inr 16])],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[],[],[(3,[.inl 0]),(2,[.inl 1]),(2,[.inl 2]),(2,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[],[],[(1,[.inr 4])],[],[(-1,[.inr 10])],[],[(-1,[.inr 14])],[(-1,[.inr 18])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[],[(-1,[])],[],[],[(3,[.inl 0]),(1,[.inl 1]),(3,[.inl 2]),(2,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[],[(1,[.inr 3])],[],[(-1,[.inr 9])],[],[(-1,[.inr 13])],[(-1,[.inr 17])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(-1,[])],[],[],[(-1,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 4]),(-1,[.inl 5])],[],[(1,[.inr 0])],[(1,[.inr 5])],[],[(1,[.inr 8])],[],[(-1,[.inr 16])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(-1,[])],[],[(3,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(2,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[(1,[.inr 5])],[],[(1,[.inr 8])],[(1,[.inr 12])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-1,[.inl 4]),(-1,[.inl 5])],[(1,[.inr 0])],[(1,[.inr 2])],[],[(-1,[.inr 11])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(2,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(2,[.inl 3]),(2,[.inl 4]),(1,[.inl 5])],[],[(1,[.inr 2])],[(1,[.inr 7])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[],[(-2,[.inl 0]),(-1,[.inl 1]),(-1,[.inl 2]),(-2,[.inl 4]),(-1,[.inl 5])],[(1,[.inr 0])],[(-1,[.inr 6])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(2,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(2,[.inl 3]),(1,[.inl 4]),(1,[.inl 5])],[(1,[.inr 1])]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(2,[.inl 0]),(1,[.inl 1]),(2,[.inl 2]),(2,[.inl 3]),(1,[.inl 4])]])]

def part2 : Step → I → Txt := ![
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]),
  (Sum.elim ![[],[],[],[],[],[]]
  ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]])]


variable {R : Type} [CommRing R]
def act (r : Step) (z : I → R) (p : R) (i : I) :=
  z i + p * Txt.read z (part1 r i) + p^2 * Txt.read z (part2 r i)
def walk (x : I → R) (rs : List Step) :=
  rs.foldl (fun z r => act r z (x (sel r))) (readF sliceT x)
def order67 : List Step := List.finRange 23
def param (x : I → R) := walk x order67

end Seven67
end

section
namespace Seven67
namespace Jac

def linear (j : I) : Txt → ℤ
  | [] => 0
  | (c,m) :: s => (if m = [j] then c else 0) + linear j s

def ct : Txt → ℤ
  | [] => 0
  | (c,m) :: s => (if m = [] then c else 0) + ct s

def delta (i j : I) (r : Step) : ℤ :=
  if sel r = j then ct (part1 r i) else 0

def jp (i j : I) : ℤ := linear j (sliceT i) + (order67.map (delta i j)).sum
def jc (i j : I) : ℤ := linear j (coordT i)

abbrev Row := List (ℤ × I)
def dot (M : I → I → ℤ) (j : I) : Row → ℤ
  | [] => 0
  | (c,i) :: s => c * M i j + dot M j s

def ip : I → Row :=
  Sum.elim ![[(1,.inl 0),(2,.inl 2),(3,.inl 3)],[(2,.inl 0),(1,.inl 1),(3,.inl 2),(4,.inl 3)],[(1,.inl 2),(2,.inl 3)],[(1,.inl 3)],[(-1,.inl 2),(-2,.inl 3),(1,.inl 4)],[(2,.inl 0),(1,.inl 1),(1,.inl 2),(2,.inl 4),(1,.inl 5)]]
  ![[(1,.inr 0)],[(1,.inr 0),(1,.inr 1),(1,.inr 2)],[(-1,.inr 2)],[(1,.inr 3)],[(1,.inr 3),(1,.inr 4),(1,.inr 5)],[(-1,.inr 3),(-1,.inr 5)],[(1,.inr 6)],[(1,.inr 7)],[(-1,.inr 7),(-1,.inr 8),(1,.inr 9)],[(-1,.inr 9)],[(-1,.inr 7),(-1,.inr 8),(1,.inr 9),(1,.inr 10)],[(1,.inr 11)],[(-1,.inr 12),(1,.inr 13),(-1,.inr 15)],[(-1,.inr 13),(1,.inr 15)],[(-1,.inr 12),(1,.inr 13),(1,.inr 14),(-2,.inr 15)],[(-1,.inr 15)],[(1,.inr 16),(-1,.inr 17),(-1,.inr 18),(2,.inr 19)],[(-1,.inr 17),(1,.inr 19)],[(-1,.inr 18),(1,.inr 19)],[(-1,.inr 19)],[(1,.inr 20),(-1,.inr 22),(1,.inr 23)],[(1,.inr 21),(-1,.inr 22),(1,.inr 23)],[(-1,.inr 22),(1,.inr 23)],[(-1,.inr 23)],[(-1,.inr 24)],[(1,.inr 24),(-1,.inr 25)],[(1,.inr 26),(-1,.inr 27)],[(-1,.inr 27)],[(-1,.inr 28)],[(1,.inr 29)]]

def ic : I → Row :=
  Sum.elim ![[(1,.inl 0)],[(1,.inl 1)],[(1,.inl 2)],[(1,.inl 3)],[(1,.inl 4)],[(1,.inl 5)]]
  ![[(1,.inr 0)],[(1,.inr 1)],[(1,.inr 2)],[(1,.inr 3)],[(1,.inr 4)],[(1,.inr 5)],[(-1,.inr 6),(1,.inr 10)],[(1,.inr 7)],[(1,.inr 8)],[(1,.inr 9)],[(1,.inr 10)],[(1,.inr 11)],[(1,.inr 12)],[(1,.inr 13)],[(1,.inr 14)],[(1,.inr 15)],[(-1,.inr 16)],[(1,.inr 17)],[(1,.inr 18)],[(1,.inr 19)],[(-1,.inr 20)],[(1,.inr 21)],[(1,.inr 22)],[(1,.inr 23)],[(1,.inr 24)],[(1,.inr 25)],[(1,.inr 26)],[(1,.inr 27)],[(1,.inr 28)],[(-1,.inr 29)]]

set_option maxHeartbeats 3000000 in
theorem ct_slice : ∀ i, ct (sliceT i) = 0 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem jc_ok : ∀ i j, dot jc j (ic i) = if i = j then 1 else 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem jp_ok : ∀ i j, dot jp j (ip i) = if i = j then 1 else 0 := by decide +kernel

end Jac
end Seven67
end

section
namespace Seven67
namespace Jac
open MvPolynomial
variable {A : Type} [CommRing A]

theorem linear_X_mul (i j : I) (p : Pol A) :
    (X i * p).coeff (Finsupp.single j 1) =
      if i = j then constantCoeff p else 0 := by
  rw [coeff_X_mul']
  by_cases h : i = j
  · subst i
    simp [constantCoeff_eq]
  simp [h]

theorem ct_read (z : I → Pol A) (hz : ∀ i, constantCoeff (z i) = 0) (t : Txt) :
    constantCoeff (Txt.read z t) = (ct t : A) := by
  induction t with
  | nil => simp [ct,Txt.read]
  | cons a t ih =>
    obtain ⟨c,m⟩ := a
    rw [ct,Txt.read,map_add,ih,map_mul,map_intCast,Int.cast_add]
    cases m <;> simp [hz]

theorem linear_read (j : I) (t : Txt) :
    (Txt.read (X : I → Pol A) t).coeff (Finsupp.single j 1) = (linear j t : A) := by
  induction t with
  | nil => simp [linear,Txt.read]
  | cons a t ih =>
    obtain ⟨c,m⟩ := a
    rw [linear,Txt.read,Int.cast_add,← map_intCast (C : A →+* Pol A) c]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,coeff_C_mul]
    cases m with
    | nil =>
      have hz : (0 : I →₀ ℕ) ≠ Finsupp.single j 1 := by simp [eq_comm]
      simp [coeff_one,hz]
    | cons i m =>
      simp only [List.map_cons,List.prod_cons,linear_X_mul]
      cases m <;> by_cases h : i = j <;> simp [h]

theorem linear_act (z : I → Pol A) (hz : ∀ i, constantCoeff (z i) = 0) (r : Step) (i j : I) :
    (act r z (X (sel r)) i).coeff (Finsupp.single j 1) =
      (z i).coeff (Finsupp.single j 1) + (delta i j r : A) := by
  simp only [act,pow_two,mul_assoc,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,linear_X_mul,
    ct_read z hz,delta,map_mul,constantCoeff_X,zero_mul,ite_self,add_zero,apply_ite Int.cast, Int.cast_zero]

theorem linear_walk (z : I → Pol A) (hz : ∀ i, constantCoeff (z i) = 0)
    (rs : List Step) (i j : I) :
    (rs.foldl (fun w r => act r w (X (sel r))) z i).coeff (Finsupp.single j 1) =
      (z i).coeff (Finsupp.single j 1) + ((rs.map (delta i j)).sum : ℤ) := by
  induction rs generalizing z with
  | nil => simp
  | cons r rs ih =>
    have he : ∀ i, constantCoeff (act r z (X (sel r)) i) = 0 := by
      intro i
      simp [act,hz]
    rw [List.foldl_cons,ih _ he,linear_act z hz,List.map_cons,List.sum_cons, Int.cast_add,add_assoc]

theorem linear_param (i j : I) :
    (param (X : I → Pol A) i).coeff (Finsupp.single j 1) = (jp i j : A) := by
  have h : ∀ i, constantCoeff (readF sliceT (X : I → Pol A) i) = 0 := by
    intro i
    rw [readF,ct_read X (constantCoeff_X A),ct_slice,Int.cast_zero]
  unfold param walk
  rw [linear_walk _ h, jp, Int.cast_add]
  exact congrArg (· + _) (linear_read j _)

end Jac
end Seven67
end

section
namespace Seven67
open MvPolynomial
namespace Jac
variable {A : Type} [CommRing A]

def entry (k : I) : Row → ℤ
  | [] => 0
  | (c,i) :: s => (if i = k then c else 0) + entry k s

theorem mat_entry (M : I → I → ℤ) (j : I) (r : Row) :
    ∑ k, (entry k r : A) * (M k j : A) = (dot M j r : A) := by
  induction r with
  | nil => simp [entry,dot]
  | cons a r ih =>
    obtain ⟨c,i⟩ := a
    simp only [entry,dot, Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,ih]
    simp [apply_ite Int.cast,ite_mul]

theorem jac_unit (M : I → I → ℤ) (L : I → Row)
    (hL : ∀ i j, dot M j (L i) = if i = j then 1 else 0)
    (B : Matrix I I A) (hB : ∀ i j, B i j = (M i j : A)) : IsUnit B.det := by
  let C : Matrix I I A := Matrix.of fun i j => (entry j (L i) : A)
  have he : C * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply,C,Matrix.of_apply,hB,mat_entry,hL,Matrix.one_apply]
    split <;> simp
  apply isUnit_of_mul_isUnit_right (x := C.det)
  rw [← Matrix.det_mul,he,Matrix.det_one]
  exact isUnit_one

end Jac

theorem jac_param {A : Type} [CommRing A] :
    IsUnit (Matrix.det (Matrix.of fun i j : I => (param (X : I → Pol A) i).coeff (Finsupp.single j 1))) :=
  Jac.jac_unit Jac.jp Jac.ip Jac.jp_ok _ Jac.linear_param

theorem jac_coord {A : Type} [CommRing A] :
    IsUnit (Matrix.det (Matrix.of fun i j : I => (readF coordT (X : I → Pol A) i).coeff (Finsupp.single j 1))) :=
  Jac.jac_unit Jac.jc Jac.ic Jac.jc_ok _ (fun i j => Jac.linear_read j (coordT i))


end Seven67
end

section
namespace Seven67

def dest : Step → H → H := ![
  ![0,7,2,19,4,5,6,7,9,9,12,11,12,16,14,15,16,17,18,19,22,21,22,25,24,25,28,27,28,29,30,31],
  ![4,1,2,20,4,5,6,7,8,9,13,11,16,13,17,18,16,17,18,22,20,21,22,23,24,25,26,27,28,29,31,31],
  ![0,8,11,3,4,6,6,9,8,9,10,11,12,13,14,15,16,17,18,19,20,24,22,26,24,28,26,29,28,29,30,31],
  ![0,1,2,3,5,5,6,7,10,12,10,14,12,13,14,15,16,17,21,19,23,21,25,23,24,25,26,27,28,30,30,31],
  ![0,2,2,3,4,5,6,7,11,9,14,11,12,17,14,19,16,17,22,19,20,25,22,23,28,25,26,27,28,29,30,31],
  ![0,1,2,3,4,7,9,7,8,9,15,11,12,18,19,15,16,22,18,19,20,21,22,27,24,25,29,27,28,29,30,31],
  ![5,1,2,23,4,5,6,7,13,16,10,17,12,13,14,21,16,17,18,25,20,21,22,23,24,25,26,27,28,31,30,31],
  ![0,10,14,3,6,5,6,12,8,9,10,11,12,13,14,15,16,17,24,19,26,21,28,23,24,25,26,30,28,29,30,31],
  ![0,1,2,3,7,5,12,7,15,9,10,19,12,21,14,15,16,25,18,19,27,21,22,23,24,25,30,27,28,29,30,31],
  ![1,1,2,3,4,5,13,7,8,18,10,20,21,13,23,15,16,17,18,27,20,21,22,23,24,25,26,27,31,29,30,31],
  ![0,1,3,3,8,10,6,15,8,9,10,11,12,13,14,15,24,26,18,19,20,21,29,23,24,30,26,27,28,29,30,31],
  ![7,1,2,27,4,5,16,7,18,9,21,22,12,13,25,15,16,17,18,19,20,21,22,23,24,25,31,27,28,29,30,31],
  ![0,15,19,3,9,12,6,7,8,9,10,11,12,24,14,15,16,28,18,19,29,21,22,30,24,25,26,27,28,29,30,31],
  ![8,1,20,3,4,13,6,18,8,9,10,11,24,13,26,15,16,17,18,29,20,21,22,23,24,31,26,27,28,29,30,31],
  ![2,1,2,3,4,5,17,7,20,22,23,11,25,13,14,27,16,17,18,19,20,21,22,23,31,25,26,27,28,29,30,31],
  ![0,3,2,3,11,14,6,19,8,9,10,11,12,26,14,15,28,17,29,19,20,30,22,23,24,25,26,27,28,29,30,31],
  ![9,18,22,29,4,16,6,7,8,9,24,11,12,13,28,15,16,17,18,19,20,21,22,31,24,25,26,27,28,29,30,31],
  ![11,20,2,3,4,17,6,22,8,9,26,11,28,13,14,29,16,17,18,19,20,31,22,23,24,25,26,27,28,29,30,31],
  ![12,21,25,30,16,5,6,7,24,9,10,28,12,13,14,15,16,17,18,19,31,21,22,23,24,25,26,27,28,29,30,31],
  ![14,23,2,3,17,5,6,25,26,28,10,11,12,13,14,30,16,17,31,19,20,21,22,23,24,25,26,27,28,29,30,31],
  ![15,1,27,3,18,21,24,7,8,9,10,29,12,13,30,15,16,31,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  ![3,1,2,3,20,23,26,27,8,29,10,11,30,13,14,15,31,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  ![19,27,2,3,22,25,28,7,29,9,30,11,12,31,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]]

def sgn : Step → H → ℤ := ![
  ![0,1,0,1,0,0,0,0,1,0,1,0,0,1,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0],
  ![-1,0,0,1,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0],
  ![0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,-1,0,-1,0,0,0,0],
  ![0,0,0,0,-1,0,0,0,1,1,0,1,0,0,0,0,0,0,-1,0,-1,0,-1,0,0,0,0,0,0,1,0,0],
  ![0,1,0,0,0,0,0,0,1,0,1,0,0,1,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,0,0,0,0,0],
  ![0,0,0,0,0,1,1,0,0,0,-1,0,0,-1,1,0,0,1,0,0,0,0,0,-1,0,0,-1,0,0,0,0,0],
  ![-1,0,0,1,0,0,0,0,1,1,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0],
  ![0,-1,-1,0,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,0,0,0,1,0,0,0,0],
  ![0,0,0,0,-1,0,-1,0,-1,0,0,1,0,-1,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0],
  ![-1,0,0,0,0,0,-1,0,0,1,0,1,-1,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0],
  ![0,0,-1,0,-1,1,0,-1,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,1,0,0,-1,0,0,0,0,0,0],
  ![-1,0,0,-1,0,0,-1,0,-1,0,1,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  ![0,1,-1,0,-1,1,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,-1,0,0,1,0,0,0,0,0,0,0,0],
  ![-1,0,-1,0,0,1,0,-1,0,0,0,0,1,0,1,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0],
  ![-1,0,0,0,0,0,-1,0,-1,-1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  ![0,1,0,0,-1,1,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0],
  ![-1,1,-1,1,0,1,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
  ![-1,1,0,0,0,1,0,1,0,0,-1,0,-1,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  ![-1,-1,1,1,1,0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,-1,0,0,1,0,0,-1,1,1,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,1,0,1,1,-1,0,0,0,0,-1,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,1,1,-1,-1,0,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,1,0,0,1,1,-1,0,-1,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]


end Seven67
end

section
namespace Seven67

def evar : Sp := .term 157 1 .nil

def spAct (r : Step) (i : I) : Sp :=
  Sp.add (Sp.add (.term (key i) 1 .nil)
    (Sp.mul evar (Txt.code (part1 r i))))
    (Sp.mul (Sp.mul evar evar) (Txt.code (part2 r i)))

def spEdge (r : Step) (i : H) := Sp.mul evar (Sp.c (sgn r i))

def spRhs (r : Step) (i j : H) : Sp :=
  let M := fun a b => Txt.code (table a b)
  Sp.add (Sp.add (Sp.add (M i j)
    (Sp.mul (spEdge r i) (M (dest r i) j)))
    (Sp.mul (spEdge r j) (M i (dest r j))))
    (Sp.mul (Sp.mul (spEdge r i) (spEdge r j)) (M (dest r i) (dest r j)))

def Cell (r : Step) (i j : H) := Txt.act (spAct r) (table i j) = spRhs r i j

instance (r : Step) (i j : H) : Decidable (Cell r i j) := by unfold Cell; infer_instance

variable {R : Type} [CommRing R]

private noncomputable def larger (z : I → R) (p : R) : ℕ →* R where
  toFun n := chars z n * p ^ (n.factorization 157)
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha,chars]
    by_cases hb : b = 0
    · simp [hb,chars]
    rw [map_mul,Nat.factorization_mul ha hb,Finsupp.add_apply,pow_add]
    ring

private theorem safe_key : ∀ i, (key i).Prime ∧ key i ≠ 157 := by decide +kernel

private theorem larger_key (z : I → R) (p : R) (i : I) : larger z p (key i) = z i := by
  simp [larger,chars_key,(safe_key i).1.factorization,(safe_key i).2]

private theorem larger_extra (z : I → R) (p : R) : Sp.eval (larger z p) evar = p := by
  have h : Nat.Prime 157 := by decide
  have hs (i : I) : (157:ℕ).factorization (key i) = 0 := by
    rw [h.factorization,Finsupp.single_apply,ite_eq_right (Ne.symm (safe_key i).2)]
  have hz : chars z 157 = 1 := by simp [chars,hs]
  simp [evar,Sp.eval,larger,h.factorization_self,hz]

private theorem larger_code (z : I → R) (p : R) (t : Txt) :
    Sp.eval (larger z p) (Txt.code t) = Txt.read z t := by
  induction t with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨c,m⟩ := t
    rw [Txt.code,Sp.eval,Txt.read,ih,map_list_prod,List.map_map]
    simp [Function.comp_def,larger_key]

private theorem eval_spAct (z : I → R) (p : R) (r : Step) :
    (fun i => Sp.eval (larger z p) (spAct r i)) = act r z p := by
  funext i
  simp only [spAct, Sp.eval_add,Sp.eval_mul,larger_extra,larger_code,act,pow_two]
  simp [Sp.eval,larger_key]

theorem cell_correct (z : I → R) (p : R) (r : Step) (i j : H) (hc : Cell r i j) :
    mat (act r z p) i j = mat z i j +
      (p * sgn r i) * mat z (dest r i) j + (p * sgn r j) * mat z i (dest r j) +
      (p * sgn r i) * (p * sgn r j) * mat z (dest r i) (dest r j) := by
  have he := congrArg (Sp.eval (larger z p)) hc
  simpa only [Txt.eval_act,eval_spAct,spRhs,spEdge,Sp.eval_add,Sp.eval_mul,Sp.eval_c,
    larger_code,larger_extra,mat,Matrix.of_apply] using he

end Seven67
end

section
namespace Seven67
variable {R A : Type} [CommRing R] [CommRing A]

set_option maxHeartbeats 3000000 in
theorem edge_data : ∀ (r : Step) (j : H),
    sgn r (dest r j) = 0 ∧ (4 ≤ j.val → 4 ≤ (dest r j).val) ∧
    (sgn r j ≠ 0 → (dest r j).val < 4 → j.val < (dest r j).val) ∧
    (sgn r j ≠ 0 → htU j + wt (sel r) = htU (dest r j)) := by decide +kernel

/-- A root operator has pairwise disjoint source and target sets. -/
def stepVec (r : Step) (p : R) (v : H → R) (i : H) : R :=
  v i + ∑ j, if dest r j = i then p * sgn r j * v j else 0

theorem step_twice (r : Step) (p : R) (v : H → R) :
    stepVec r p (stepVec r (-p) v) = v := by
  have ht (j : H) : p * sgn r j * stepVec r (-p) v j = p * sgn r j * v j := by
    by_cases hj : sgn r j = 0
    · simp [hj]
    have hz (i : H) : dest r i ≠ j := fun e => hj (e ▸ (edge_data r i).1)
    simp [stepVec,hz]
  funext i
  rw [stepVec]
  simp only [ht]
  rw [stepVec,add_assoc,← Finset.sum_add_distrib]
  have he (j : H) : (if dest r j = i then -p * sgn r j * v j else 0) +
      (if dest r j = i then p * sgn r j * v j else 0) = 0 := by split <;> simp
  simp only [he,Finset.sum_const_zero,add_zero]

theorem step_test (r : Step) (p : R) (v f : H → R) :
    ∑ i, stepVec r p v i * f i =
      ∑ i, v i * (f i + p * sgn r i * f (dest r i)) := by
  simp only [stepVec,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_add]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]
  ring

def move (r : Step) (p : R) (C : J → H → R) : J → H → R :=
  fun j => stepVec r (-p) (C j)

theorem step_lin (r : Step) (p : R) (C : J → H → R) (y : J → R) :
    stepVec r p (lin (move r p C) y) = lin C y := by
  have he : lin (move r p C) y = stepVec r (-p) (lin C y) := by
    funext i
    simp only [lin,move,stepVec,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp only [ite_mul,zero_mul,mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [he,step_twice]

theorem move_low {z : I → R} {C : J → H → R} {F : I → R} (hs : Split (mat z) C F)
    (r : Step) (p : R) (i j : J) (hij : i ≤ j) :
    move r p C j (low i) = C j (low i) := by
  rw [move,stepVec]
  suffices hz : ∀ k : H, (if dest r k = low i then (-p) * sgn r k * C j k else 0) = 0 by
    simp only [hz,Finset.sum_const_zero,add_zero]
  intro k
  split
  next e =>
    by_cases hk : sgn r k = 0
    · simp [hk]
    have h := (edge_data r k).2.2.1 hk
    rw [e] at h
    have hki : k.val < i.val := h i.isLt
    let k' : J := ⟨k.val,hki.trans i.isLt⟩
    have hz : C j k = 0 := hs.tri k' j (lt_of_lt_of_le hki hij)
    rw [hz,mul_zero]
  · rfl

theorem move_good (r : Step) (p : Pol A) (hp : hom wt p 0 (wt (sel r)))
    (C : J → H → Pol A) (hc : Good C) : Good (move r p C) := by
  intro j i
  apply hom.add (hc j i)
  apply hom.sum
  intro k
  split
  next e =>
    subst i
    by_cases hk : sgn r k = 0
    · simp only [hk,Int.cast_zero,mul_zero,zero_mul]
      exact hom.zero _ _
    rw [← (edge_data r k).2.2.2 hk, add_comm (htU k)]
    simpa only [zero_add,add_zero] using (((hp.neg).mul (hom.int (sgn r k) 0)).mul (hc j k))
  · exact hom.zero _ _

end Seven67
end
