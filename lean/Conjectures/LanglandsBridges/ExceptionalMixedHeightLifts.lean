import Mathlib

namespace ExceptionalLiftsSub

noncomputable section

abbrev V := Fin 8 → ℤ
abbrev I := Fin 240
abbrev J := Fin 8 ⊕ I

structure R where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  deriving DecidableEq

def R.norm (x : R) : ℤ :=
  x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d+x.e*x.e+x.f*x.f+x.g*x.g+x.h*x.h -
  (x.a*(x.b+x.c+x.e)+x.c*x.d+x.e*x.f+x.f*x.g+x.g*x.h)

def R.ht (x : R) : ℤ := x.a+x.b+x.c+x.d+x.e+x.f+x.g+x.h
def R.key (x : R) : ℤ := x.a*10000000+x.b*1000000+x.c*100000+x.d*10000+
  x.e*1000+x.f*100+x.g*10+x.h

def book : List R := [
  ⟨1,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0⟩,
  ⟨0,0,0,0,0,0,1,0⟩,
  ⟨0,0,0,0,0,0,0,1⟩,
  ⟨1,1,0,0,0,0,0,0⟩,
  ⟨1,0,1,0,0,0,0,0⟩,
  ⟨1,0,0,0,1,0,0,0⟩,
  ⟨0,0,1,1,0,0,0,0⟩,
  ⟨0,0,0,0,1,1,0,0⟩,
  ⟨0,0,0,0,0,1,1,0⟩,
  ⟨0,0,0,0,0,0,1,1⟩,
  ⟨1,1,1,0,0,0,0,0⟩,
  ⟨1,1,0,0,1,0,0,0⟩,
  ⟨1,0,1,1,0,0,0,0⟩,
  ⟨1,0,1,0,1,0,0,0⟩,
  ⟨1,0,0,0,1,1,0,0⟩,
  ⟨0,0,0,0,1,1,1,0⟩,
  ⟨0,0,0,0,0,1,1,1⟩,
  ⟨1,1,1,1,0,0,0,0⟩,
  ⟨1,1,1,0,1,0,0,0⟩,
  ⟨1,1,0,0,1,1,0,0⟩,
  ⟨1,0,1,1,1,0,0,0⟩,
  ⟨1,0,1,0,1,1,0,0⟩,
  ⟨1,0,0,0,1,1,1,0⟩,
  ⟨0,0,0,0,1,1,1,1⟩,
  ⟨1,1,1,1,1,0,0,0⟩,
  ⟨2,1,1,0,1,0,0,0⟩,
  ⟨1,1,1,0,1,1,0,0⟩,
  ⟨1,1,0,0,1,1,1,0⟩,
  ⟨1,0,1,1,1,1,0,0⟩,
  ⟨1,0,1,0,1,1,1,0⟩,
  ⟨1,0,0,0,1,1,1,1⟩,
  ⟨2,1,1,1,1,0,0,0⟩,
  ⟨1,1,1,1,1,1,0,0⟩,
  ⟨2,1,1,0,1,1,0,0⟩,
  ⟨1,1,1,0,1,1,1,0⟩,
  ⟨1,1,0,0,1,1,1,1⟩,
  ⟨1,0,1,1,1,1,1,0⟩,
  ⟨1,0,1,0,1,1,1,1⟩,
  ⟨2,1,2,1,1,0,0,0⟩,
  ⟨2,1,1,1,1,1,0,0⟩,
  ⟨1,1,1,1,1,1,1,0⟩,
  ⟨2,1,1,0,2,1,0,0⟩,
  ⟨2,1,1,0,1,1,1,0⟩,
  ⟨1,1,1,0,1,1,1,1⟩,
  ⟨1,0,1,1,1,1,1,1⟩,
  ⟨2,1,2,1,1,1,0,0⟩,
  ⟨2,1,1,1,2,1,0,0⟩,
  ⟨2,1,1,1,1,1,1,0⟩,
  ⟨1,1,1,1,1,1,1,1⟩,
  ⟨2,1,1,0,2,1,1,0⟩,
  ⟨2,1,1,0,1,1,1,1⟩,
  ⟨2,1,2,1,2,1,0,0⟩,
  ⟨2,1,2,1,1,1,1,0⟩,
  ⟨2,1,1,1,2,1,1,0⟩,
  ⟨2,1,1,1,1,1,1,1⟩,
  ⟨2,1,1,0,2,2,1,0⟩,
  ⟨2,1,1,0,2,1,1,1⟩,
  ⟨3,1,2,1,2,1,0,0⟩,
  ⟨2,1,2,1,2,1,1,0⟩,
  ⟨2,1,2,1,1,1,1,1⟩,
  ⟨2,1,1,1,2,2,1,0⟩,
  ⟨2,1,1,1,2,1,1,1⟩,
  ⟨2,1,1,0,2,2,1,1⟩,
  ⟨3,2,2,1,2,1,0,0⟩,
  ⟨3,1,2,1,2,1,1,0⟩,
  ⟨2,1,2,1,2,2,1,0⟩,
  ⟨2,1,2,1,2,1,1,1⟩,
  ⟨2,1,1,1,2,2,1,1⟩,
  ⟨2,1,1,0,2,2,2,1⟩,
  ⟨3,2,2,1,2,1,1,0⟩,
  ⟨3,1,2,1,2,2,1,0⟩,
  ⟨3,1,2,1,2,1,1,1⟩,
  ⟨2,1,2,1,2,2,1,1⟩,
  ⟨2,1,1,1,2,2,2,1⟩,
  ⟨3,2,2,1,2,2,1,0⟩,
  ⟨3,2,2,1,2,1,1,1⟩,
  ⟨3,1,2,1,3,2,1,0⟩,
  ⟨3,1,2,1,2,2,1,1⟩,
  ⟨2,1,2,1,2,2,2,1⟩,
  ⟨3,2,2,1,3,2,1,0⟩,
  ⟨3,2,2,1,2,2,1,1⟩,
  ⟨3,1,2,1,3,2,1,1⟩,
  ⟨3,1,2,1,2,2,2,1⟩,
  ⟨4,2,2,1,3,2,1,0⟩,
  ⟨3,2,2,1,3,2,1,1⟩,
  ⟨3,2,2,1,2,2,2,1⟩,
  ⟨3,1,2,1,3,2,2,1⟩,
  ⟨4,2,3,1,3,2,1,0⟩,
  ⟨4,2,2,1,3,2,1,1⟩,
  ⟨3,2,2,1,3,2,2,1⟩,
  ⟨3,1,2,1,3,3,2,1⟩,
  ⟨4,2,3,2,3,2,1,0⟩,
  ⟨4,2,3,1,3,2,1,1⟩,
  ⟨4,2,2,1,3,2,2,1⟩,
  ⟨3,2,2,1,3,3,2,1⟩,
  ⟨4,2,3,2,3,2,1,1⟩,
  ⟨4,2,3,1,3,2,2,1⟩,
  ⟨4,2,2,1,3,3,2,1⟩,
  ⟨4,2,3,2,3,2,2,1⟩,
  ⟨4,2,3,1,3,3,2,1⟩,
  ⟨4,2,2,1,4,3,2,1⟩,
  ⟨4,2,3,2,3,3,2,1⟩,
  ⟨4,2,3,1,4,3,2,1⟩,
  ⟨4,2,3,2,4,3,2,1⟩,
  ⟨5,2,3,1,4,3,2,1⟩,
  ⟨5,2,3,2,4,3,2,1⟩,
  ⟨5,3,3,1,4,3,2,1⟩,
  ⟨5,3,3,2,4,3,2,1⟩,
  ⟨5,2,4,2,4,3,2,1⟩,
  ⟨5,3,4,2,4,3,2,1⟩,
  ⟨6,3,4,2,4,3,2,1⟩,
  ⟨6,3,4,2,5,3,2,1⟩,
  ⟨6,3,4,2,5,4,2,1⟩,
  ⟨6,3,4,2,5,4,3,1⟩,
  ⟨6,3,4,2,5,4,3,2⟩]

set_option maxHeartbeats 2000000 in
lemma book_ok : book.all (fun x => decide (x.norm = 1 ∧ 0 < x.ht)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma book_nd : (book.map R.key).Nodup := by
  decide +kernel

variable {k : Type} [Field k]


def R.vec (x : R) : V := ![x.a,x.b,x.c,x.d,x.e,x.f,x.g,x.h]
def pack (x : V) : R := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩

instance : Neg R := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d,-x.e,-x.f,-x.g,-x.h⟩⟩
instance : Add R := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,
  x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h⟩⟩
instance : Sub R := ⟨fun x y => x + -y⟩

lemma packed (x : R) : pack x.vec = x := by cases x; rfl
lemma unpack (x : V) : (pack x).vec = x := by funext i; fin_cases i <;> rfl
lemma vinj : Function.Injective R.vec := Function.LeftInverse.injective packed
lemma vneg (x : R) : (-x).vec = -x.vec := by funext i; fin_cases i <;> rfl
lemma vplus (x y : R) : (x+y).vec = x.vec + y.vec := by funext i; fin_cases i <;> rfl
lemma vsub (x y : R) : (x-y).vec = x.vec - y.vec := by change (x + -y).vec = _; rw [vplus, vneg, sub_eq_add_neg]
lemma nneg (x : R) : (-x).norm = x.norm := by
  change (pack (-x.vec)).norm = _
  simp [pack, R.vec, R.norm]
  ring
lemma hneg (x : R) : (-x).ht = -x.ht := by
  change (pack (-x.vec)).ht = _
  simp [pack, R.vec, R.ht]
  ring
lemma hsub (x y : R) : (x-y).ht = x.ht - y.ht := by
  change (pack (x.vec - y.vec)).ht = _
  simp [pack, R.vec, R.ht]
  ring

def dot (x y : V) : ℤ := ∑ i, x i * y i
def B (x y : V) : ℤ := dot x y -
  (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
def height (x : V) : ℤ := ∑ i, x i
def e (i j : Fin 8) : ℤ := if i = j then 1 else 0

lemma Bnorm (x : V) : B x x = (pack x).norm := by
  simp [B, dot, Fin.sum_univ_succ, pack, R.norm]
  ring
lemma hpack (x : V) : height x = (pack x).ht := by
  simp [height, Fin.sum_univ_succ, pack, R.ht]
  ring
lemma Hneg (x : R) : height (-x.vec) = -x.ht := by
  rw [← vneg, hpack, packed, hneg]

structure Roots (a : I → V) : Prop where
  inj : Function.Injective a
  ran : ∀ x, x ∈ Set.range a ↔ B x x = 1

variable {a : I → V}

lemma bok {x : R} (hx : x ∈ book) : x.norm = 1 ∧ 0 < x.ht :=
  of_decide_eq_true (List.all_eq_true.mp book_ok x hx)

-- The distinct positive roots and their negatives exhaust the 240 slots.
lemma Roots.cover (ha : Roots a) (x : R) (hx : x.norm = 1) :
    x ∈ book ∨ ∃ y ∈ book, -y = x := by
  classical
  have hd := List.Nodup.of_map R.key book_nd
  have hni : Function.Injective (Neg.neg : R → R) := by
    intro u v h
    apply vinj
    have hh := congrArg R.vec h
    rw [vneg, vneg] at hh
    exact neg_injective hh
  let L := book ++ book.map Neg.neg
  have hd' : L.Nodup := by
    refine List.nodup_append'.mpr ⟨hd, hd.map hni, ?_⟩
    intro u hu hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have h := (bok hu).2
    change 0 < (-v).ht at h
    rw [hneg] at h
    have := (bok hv).2
    omega
  have hset (z : R) : z ∈ Finset.univ.image (fun i => pack (a i)) ↔ z.norm = 1 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      rw [← Bnorm]
      exact (ha.ran _).mp ⟨i, rfl⟩
    · intro h
      obtain ⟨i, hi⟩ := (ha.ran z.vec).mpr (by rwa [Bnorm, packed])
      exact ⟨i, Finset.mem_univ _, by rw [hi, packed]⟩
  have he : L.toFinset = Finset.univ.image (fun i => pack (a i)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      apply (hset z).mpr
      rcases List.mem_append.mp (List.mem_toFinset.mp hz) with hz | hz
      · exact (bok hz).1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
        exact (nneg _).trans (bok hv).1
    · rw [List.toFinset_card_of_nodup hd']
      have blen : book.length = 120 := by decide +kernel
      exact Finset.card_image_le.trans (by
        rw [Finset.card_univ, Fintype.card_fin]
        simp only [L, List.length_append, List.length_map, blen]
        exact le_rfl)
  have hm := List.mem_toFinset.mp (he.symm ▸ (hset x).mpr hx : x ∈ L.toFinset)
  exact (List.mem_append.mp hm).imp_right List.mem_map.mp

abbrev H (k : Type) := PowerSeries k
abbrev Row (k : Type) := J → H k

def mat (a : I → V) (p : I × H k) : Matrix J J (H k) :=
  let u := a p.1
  let s := p.2
  1 + Matrix.of (fun i j : J =>
    match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl q, Sum.inr v => if a v = -u then s * (u q : H k) else 0
    | Sum.inr w, Sum.inl q =>
        if a w = u then s * ((B u (e q) + B (e q) u : ℤ) : H k) else 0
    | Sum.inr w, Sum.inr v =>
        if a v = -u ∧ a w = u then s ^ 2 else
        if a w = u + a v then s else 0)

def start (a : I → V) (θ : V) : Row k
  | .inl _ => 0
  | .inr v => if height (a v) = 1 then 1 else if a v = -θ then PowerSeries.X else 0

def run (a : I → V) (θ : V) (l : List (I × H k)) : Row k :=
  Matrix.vecMul (start a θ) (l.map (mat a)).prod

def pass (a : I → V) (θ d : V) (l : List (I × H k)) : Prop :=
  ∀ v : I, ∀ j : ℕ, (j : ℤ) < -dot (a v) d →
    PowerSeries.coeff j (run a θ l (.inr v)) = 0

lemma snoc (θ : V) (l : List (I × H k)) (p : I × H k) :
    run a θ (l ++ [p]) = Matrix.vecMul (run a θ l) (mat a p) := by
  simp [run, Matrix.vecMul_vecMul]

-- Index x denotes the column for the root -x.
def readR (a : I → V) (f : Row k) (x : R) : H k :=
  if x.norm = 1 then f (.inr (Function.invFun a (-x.vec))) else 0

lemma Roots.index (ha : Roots a) (x : R) (hx : x.norm = 1) :
    a (Function.invFun a (-x.vec)) = -x.vec := by
  apply Function.invFun_eq
  apply (ha.ran _).mpr
  rwa [Bnorm, ← vneg, packed, nneg]

lemma Roots.read (ha : Roots a) (f : Row k) (x : R) (i : I) (hi : a i = -x.vec) :
    readR a f x = f (.inr i) := by
  have hn := (ha.ran _).mp ⟨i, hi⟩
  rw [Bnorm, ← vneg, packed, nneg] at hn
  rw [readR, ite_eq_left hn, ← hi, Function.leftInverse_invFun ha.inj i]

lemma Roots.pick (ha : Roots a) (f : Row k) (x : R) (s : H k) :
    (∑ w, f (.inr w) * (if a w = -x.vec then s else 0)) = s * readR a f x := by
  by_cases hx : x.norm = 1
  · let i := Function.invFun a (-x.vec)
    have hi := ha.index x hx
    rw [Finset.sum_eq_single i, ite_eq_left hi, ha.read f x i hi, mul_comm]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (ha.inj (h.trans hi.symm))), mul_zero]
    · simp
  · have hn (i) : a i ≠ -x.vec := by
      intro hi
      have h := (ha.ran _).mp ⟨i,hi⟩
      rw [Bnorm, ← vneg, packed, nneg] at h
      exact hx h
    simp [hn, readR, hx]

lemma Roots.update (ha : Roots a) (f : Row k) (u x : R) (i : I) (s : H k)
    (hi : a i = u.vec) (hx : x.norm = 1)
    (hc : x = u → (∀ q, f (.inl q) = 0) ∧ f (.inr i) = 0) :
    readR a (Matrix.vecMul f (mat a (i,s))) x =
    readR a f x + s * readR a f (x-u) := by
  let v := Function.invFun a (-x.vec)
  have hv : a v = -x.vec := ha.index x hx
  rw [ha.read _ x v hv, ha.read f x v hv, mat, Matrix.vecMul_add, Matrix.vecMul_one,
    Pi.add_apply, Matrix.vecMul_apply_eq_sum, Fintype.sum_sum_type]
  congr 1
  have he : a v = -a i → x = u := by
    rw [hv,hi]
    exact fun h => vinj (neg_injective h)
  have hz : a i + a v = -(x-u).vec := by rw [hi, hv, vsub]; abel
  rw [← ha.pick f (x-u) s]
  have h0 : (∑ q : Fin 8, f (.inl q) * (if a v = -a i then s * (a i q : H k) else 0)) = 0 := by
    by_cases h : a v = -a i
    · simp [(hc (he h)).1]
    · simp [h]
  simp only [Matrix.of_apply, h0, zero_add]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : a v = -a i ∧ a w = a i
  · have hw := ha.inj h.2
    subst w
    simp [(hc (he h.1)).2]
  · rw [ite_eq_right h, hz]


open PowerSeries

lemma Roots.init (ha : Roots a) (θ x : R) (hx : x.norm = 1) :
    readR a (start a θ.vec : Row k) x =
      if x.ht = -1 then 1 else if x = θ then X else 0 := by
  rw [readR, ite_eq_left hx, start, ha.index x hx, Hneg]
  simp only [neg_eq_iff_eq_neg, neg_neg, vinj.eq_iff]

lemma Roots.flat (ha : Roots a) (f : Row k) (i : I) (s : H k)
    (hl : ∀ q, f (.inl q) = 0) (hr : f (.inr i) = 0) :
    ∀ q, Matrix.vecMul f (mat a (i,s)) (.inl q) = 0 := by
  intro q
  rw [mat, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply, hl,
    Matrix.vecMul_apply_eq_sum, Fintype.sum_sum_type]
  simp only [Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : a j = a i
  · rw [ha.inj h, hr, zero_mul]
  · rw [ite_eq_right h, mul_zero]

-- A term (x,j) contributes X^j in column -x. Equal terms cancel in pairs.
abbrev Term := R × ℕ

def point (p : Term) (x : R) : H k := if x = p.1 then X ^ p.2 else 0

def value (x : R) : List Term → H k
  | [] => 0
  | p :: L => point p x + value x L

def toggle (p : Term) : List Term → List Term
  | [] => [p]
  | q :: L => if p = q then L else q :: toggle p L

lemma toggled [CharP k 2] (x : R) (p : Term) (L : List Term) :
    value (k := k) x (toggle p L) = point p x + value x L := by
  have : CharP (H k) 2 := by
    apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    have he := congrArg (C (R := k)) (CharTwo.two_eq_zero (R := k))
    rwa [map_ofNat, map_zero] at he
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [toggle, value]
    split
    · subst q
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [value, ih, add_left_comm]

def pushTerms (p : Term) : List Term → List Term → List Term
  | [], M => M
  | q :: L, M =>
    let r := q.1 + p.1
    if r.norm = 1 then toggle (r,p.2+q.2) (pushTerms p L M) else pushTerms p L M

lemma pushed [CharP k 2] (x : R) (hx : x.norm = 1) (p : Term) (L M : List Term) :
    value (k := k) x (pushTerms p L M) =
      value x M + X ^ p.2 * value (x-p.1) L := by
  induction L with
  | nil => simp [pushTerms, value]
  | cons q L ih =>
    have he : x = q.1+p.1 ↔ x-p.1 = q.1 := by
      rw [← vinj.eq_iff, ← vinj.eq_iff (a := x-p.1), vplus, vsub, sub_eq_iff_eq_add]
    rw [pushTerms, value.eq_2 (x-p.1), mul_add, add_left_comm]
    by_cases h : x = q.1+p.1
    · rw [ite_eq_left (show (q.1+p.1).norm = 1 by rwa [← h]), toggled, ih, point, point, ite_eq_left h, ite_eq_left (he.mp h), pow_add]
    · have hh := mt he.mpr h
      simp only [point, ite_eq_right hh, mul_zero, zero_add]
      split
      · rw [toggled, point, ite_eq_right h, zero_add, ih]
      · exact ih

def seed (θ : R) : List Term :=
  (θ,1) :: ((book.filter (fun x => decide (x.ht = 1))).map (fun x => (-x,0)))

def clean (p : Term) (L : List Term) : Bool :=
  decide (p.1.norm = 1) && L.all (fun q => decide (-p.1 ≠ q.1))

def safe (L : List Term) : List Term → Bool
  | [] => true
  | p :: ps => clean p L && safe (pushTerms p L L) ps

def calcTerms (L : List Term) : List Term → List Term
  | [] => L
  | p :: ps => calcTerms (pushTerms p L L) ps

def R.wt (x d : R) : ℤ :=
  x.a*d.a+x.b*d.b+x.c*d.c+x.d*d.d+x.e*d.e+x.f*d.f+x.g*d.g+x.h*d.h

lemma wt_neg (x d : R) : -dot (-x.vec) d.vec = x.wt d := by
  simp [dot, Fin.sum_univ_succ, R.vec, R.wt]
  ring

lemma none_value (x : R) (L : List Term) (h : ∀ p ∈ L, x ≠ p.1) :
    value (k := k) x L = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.forall_mem_cons] at h
    rw [value, point, ite_eq_right h.1, zero_add, ih h.2]

lemma simple_value (x : R) (L : List R) (hd : L.Nodup) :
    value (k := k) x (L.map (fun y => (-y,0))) = if -x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp [value]
  | cons y L ih =>
    rw [List.nodup_cons] at hd
    have he : x = -y ↔ -x = y := by
      rw [← vinj.eq_iff, ← vinj.eq_iff (a := -x), vneg, vneg, neg_eq_iff_eq_neg]
    simp only [List.map_cons, value, point, he, pow_zero, ih hd.2, List.mem_cons]
    by_cases h : -x = y
    · simp [h, hd.1]
    · simp [h]

lemma Roots.seed_eq (ha : Roots a) (θ : R) (ht : 0 < θ.ht) (hn : θ.norm = 1)
    (x : R) : readR a (start a θ.vec : Row k) x = value x (seed θ) := by
  rw [seed, value, point, simple_value x _ ((List.Nodup.of_map R.key book_nd).filter _)]
  simp only [List.mem_filter, decide_eq_true_eq, hneg, neg_eq_iff_eq_neg, pow_one]
  by_cases hx : x.norm = 1
  · rw [ha.init θ x hx]
    by_cases h : x.ht = -1
    · have hm : -x ∈ book := by
        rcases ha.cover (-x) ((nneg x).trans hx) with h' | ⟨y,hy,he⟩
        · exact h'
        have he' := congrArg R.ht he
        rw [hneg, hneg] at he'
        have := (bok hy).2
        omega
      have ne : x ≠ θ := fun e => by subst x; omega
      simp [h,hm,ne]
    · simp [h]
  · have hm : -x ∉ book := fun h => hx ((nneg x).symm.trans (bok h).1)
    have ne : x ≠ θ := fun he => hx (he.symm ▸ hn)
    simp [readR,hx,hm,ne]

def witness (a : I → V) (k : Type) [Field k] (p : Term) : I × H k :=
  (Function.invFun a p.1.vec, X ^ p.2)

lemma Roots.follow [CharP k 2] (ha : Roots a) (θ : V) (l : List (I × H k))
    (L ps : List Term) (hs : safe L ps = true)
    (hf : ∀ q, run a θ l (.inl q) = 0)
    (hv : ∀ x, readR a (run a θ l) x = value x L) :
    ∀ x, readR a (run a θ (l ++ ps.map (witness a k))) x = value x (calcTerms L ps) := by
  induction ps generalizing L l with
  | nil => simpa [calcTerms] using hv
  | cons p ps ih =>
    simp only [safe, Bool.and_eq_true, clean, decide_eq_true_eq] at hs
    let i := Function.invFun a p.1.vec
    have hi : a i = p.1.vec := Function.invFun_eq ((ha.ran _).mpr (by rw [Bnorm,packed,hs.1.1]))
    have hr : run a θ l (.inr i) = 0 := by
      rw [← ha.read (run a θ l) (-p.1) i (by rw [vneg, neg_neg,hi]), hv]
      exact none_value _ _ fun q hq => of_decide_eq_true (List.all_eq_true.mp hs.1.2 q hq)
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc, calcTerms]
    apply ih _ _ hs.2
    · rw [snoc]
      exact ha.flat _ i _ hf hr
    · intro x
      rw [snoc]
      by_cases hx : x.norm = 1
      · rw [pushed x hx, witness, ha.update _ _ _ _ _ hi hx (fun _ => ⟨hf, hr⟩), hv,hv]
      · have old := hv x
        rw [readR, ite_eq_right hx] at old
        rw [readR, ite_eq_right hx, old]
        clear ih
        generalize L = M at *
        suffices ∀ N, value (k := k) x (pushTerms p N M) = value x M from (this M).symm
        intro N
        induction N with
        | nil => rfl
        | cons q N h =>
          rw [pushTerms]
          split
          next hr =>
            have hn : x ≠ q.1 + p.1 := fun e => hx (e.symm ▸ hr)
            rw [toggled, point, ite_eq_right hn, zero_add, h]
          · exact h

lemma value_vanish (x d : R) (L : List Term)
    (hl : L.all (fun q => decide (q.1.wt d ≤ (q.2 : ℤ))) = true) (j : ℕ)
    (hj : (j : ℤ) < x.wt d) : coeff j (value (k := k) x L) = 0 := by
  induction L with
  | nil => simp [value]
  | cons p L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [value, map_add, ih hl.2, point]
    split
    next h =>
      rw [h] at hj
      simp [coeff_X_pow, show j ≠ p.2 by omega]
    · simp

lemma Roots.exists_path [CharP k 2] (ha : Roots a) (θ d : R)
    (ht : 0 < θ.ht) (hn : θ.norm = 1) (ps : List Term) (hs : safe (seed θ) ps = true)
    (hl : (calcTerms (seed θ) ps).all (fun q => decide (q.1.wt d ≤ (q.2 : ℤ))) = true) :
    ∃ l : List (I × H k), pass a θ.vec d.vec l := by
  refine ⟨ps.map (witness a k), ?_⟩
  intro v j hj
  have he := ha.follow θ.vec ([] : List (I × H k)) _ _ hs
    (by intro q; simp [run,start]) (by simpa [run] using ha.seed_eq (k := k) θ ht hn)
  let x := -pack (a v)
  have hx : a v = -x.vec := by unfold x; rw [vneg, unpack, neg_neg]
  rw [hx, wt_neg] at hj
  rw [← ha.read (run a θ.vec (ps.map (witness a k))) x v hx, ← List.nil_append (ps.map (witness a k)), he]
  exact value_vanish x d _ hl j hj


def th1 : R := ⟨2,1,1,0,1,0,0,0⟩
def d1 : R := ⟨0,2,0,0,0,0,0,1⟩
def path1 : List Term := [
  (⟨2,1,1,0,1,1,0,0⟩,1),
  (⟨1,1,1,0,1,1,1,0⟩,1),
  (⟨1,1,0,0,1,1,1,1⟩,1),
  (⟨2,1,2,1,1,0,0,0⟩,1),
  (⟨2,1,1,1,1,1,0,0⟩,1),
  (⟨1,1,1,1,1,1,1,0⟩,1),
  (⟨2,1,1,0,1,1,1,0⟩,1),
  (⟨0,0,0,0,0,1,1,1⟩,1),
  (⟨2,1,2,1,2,1,1,0⟩,2),
  (⟨3,1,2,1,2,1,1,1⟩,2),
  (⟨2,1,2,1,2,2,1,1⟩,2),
  (⟨2,1,1,1,2,2,2,1⟩,2),
  (⟨3,1,2,1,2,2,1,1⟩,2),
  (⟨2,1,2,1,2,2,2,1⟩,2),
  (⟨3,2,2,1,3,2,1,0⟩,2),
  (⟨4,2,3,2,3,2,1,0⟩,3),
  (⟨4,2,3,1,3,2,1,1⟩,3),
  (⟨4,2,2,1,3,2,2,1⟩,3),
  (⟨4,2,3,1,3,3,2,1⟩,3),
  (⟨4,2,3,2,3,3,2,1⟩,3),
  (⟨4,2,3,1,4,3,2,1⟩,3),
  (⟨4,2,3,2,3,3,2,1⟩,4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma ok1 : safe (seed th1) path1 = true ∧
    (calcTerms (seed th1) path1).all (fun q => decide (q.1.wt d1 ≤ (q.2 : ℤ))) = true := by
  decide +kernel

def th2 : R := ⟨2,1,1,0,2,2,2,1⟩
def d2 : R := ⟨0,0,0,0,0,1,0,0⟩
def path2 : List Term := [
  (⟨3,1,2,1,2,2,1,0⟩,1),
  (⟨2,1,2,1,2,2,1,1⟩,1),
  (⟨2,1,1,1,2,2,2,1⟩,1),
  (⟨2,1,2,1,2,2,1,0⟩,1),
  (⟨2,1,1,1,2,2,1,1⟩,1),
  (⟨2,1,1,0,2,2,2,1⟩,1),
  (⟨3,2,2,1,2,2,1,0⟩,1),
  (⟨3,1,2,1,3,2,1,0⟩,1),
  (⟨5,2,3,2,4,3,2,1⟩,2),
  (⟨5,3,3,1,4,3,2,1⟩,2),
  (⟨5,2,4,2,4,3,2,1⟩,2),
  (⟨5,3,4,2,4,3,2,1⟩,2),
  (⟨6,3,4,2,4,3,2,1⟩,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma ok2 : safe (seed th2) path2 = true ∧
    (calcTerms (seed th2) path2).all (fun q => decide (q.1.wt d2 ≤ (q.2 : ℤ))) = true := by
  decide +kernel

-- Only the coefficient with x.ht + 1 = h * j is needed in column -x.
def degree (h : ℕ) (x : R) := (x.ht+1).toNat / h
def active (h : ℕ) (x : R) : Prop :=
  x.norm = 1 ∧ 1 ≤ degree h x ∧ x.ht + 1 = ↑(h * degree h x)
instance (h : ℕ) (x : R) : Decidable (active h x) := by unfold active; infer_instance

def frame (a : I → V) (h : ℕ) (f : Row k) (x : R) : k :=
  coeff (degree h x) (readR a f x)

def shift (u : R) (s : k) (F : R → k) (x : R) : k :=
  let y := x-u
  if y.norm = 1 then
    if y.ht = -1 then F x + s
    else if 0 < y.ht then F x + s * F y else F x
  else F x

def baseOK (a : I → V) (f : Row k) : Prop :=
  ∀ x : R, x.norm = 1 → x.ht = -1 → coeff 0 (readR a f x) = 1

lemma ht_index (h r : ℕ) (hh : 2 ≤ h) {x : R} (hx : x.ht + 1 = ↑(h * r)) :
    degree h x = r := by
  unfold degree
  rw [hx, Int.toNat_natCast, Nat.mul_div_cancel_left _ (by omega)]

lemma Roots.frame_step (ha : Roots a) (f : Row k) (hf : baseOK a f)
    (h j : ℕ) (hh : 2 ≤ h) (hj : 1 ≤ j) (i : I) (u : R) (hi : a i = u.vec)
    (hu : u.ht = ↑(h * j)) (s : k) :
    let g := Matrix.vecMul f (mat a (i, C s * X ^ j))
    baseOK a g ∧ ∀ x, active h x → frame a h g x = shift u s (frame a h f) x := by
  have hp : 2 ≤ h*j := le_trans hh (Nat.le_mul_of_pos_right _ hj)
  constructor
  · intro x hx hn
    rw [ha.update f u x i _ hi hx (by intro e; subst x; omega), map_add, hf x hx hn,
      mul_right_comm, coeff_mul_X_pow', ite_eq_right (by omega : ¬j ≤ 0)]
    simp
  · intro x hx
    obtain ⟨hr, hd, he⟩ := hx
    have hne : x ≠ u := by
      intro e
      have he' := congrArg R.ht e
      rcases lt_or_ge j (degree h x) with hlt | hge
      · have ha' := Nat.mul_le_mul_left h hlt
        rw [Nat.mul_succ] at ha'
        omega
      · have := Nat.mul_le_mul_left h hge
        omega
    dsimp only [frame, shift]
    rw [ha.update f u x i _ hi hr (fun e => (hne e).elim), map_add, mul_right_comm,
      coeff_mul_X_pow']
    have eq := hsub x u
    by_cases hy : (x-u).norm = 1
    · rw [ite_eq_left hy]
      rcases lt_trichotomy j (degree h x) with hlt | heq | hgt
      · have hm := Nat.mul_le_mul_left h hlt
        rw [Nat.mul_succ] at hm
        have ht : 0 < (x-u).ht := by omega
        have hidx : degree h (x-u) = degree h x - j := by
          apply ht_index _ _ hh
          rw [Nat.mul_sub]
          omega
        rw [ite_eq_left hlt.le, ite_eq_right (by omega : ¬(x-u).ht = -1), ite_eq_left ht,
          coeff_C_mul, hidx]
      · subst j
        have ht : (x-u).ht = -1 := by omega
        rw [ite_eq_left le_rfl, ite_eq_left ht, Nat.sub_self, coeff_C_mul, hf _ hy ht, mul_one]
      · have hm := Nat.mul_le_mul_left h hgt
        rw [Nat.mul_succ] at hm
        rw [ite_eq_right hgt.not_ge, ite_eq_right (by omega : ¬(x-u).ht = -1),
          ite_eq_right (by omega : ¬0 < (x-u).ht)]
        simp
    · simp [readR,hy]

def allowed (a : I → V) (h : ℕ) (p : I × H k) : Prop :=
  (∀ i, 0 ≤ a p.1 i) ∧ ∃ j : ℕ, 1 ≤ j ∧ height (a p.1) = (h * j : ℕ) ∧
    ∃ z : k, p.2 = C z * X ^ j

def moves (h : ℕ) : List R := book.filter (fun x => decide (x.ht % (h : ℤ) = 0))

def testInv (h : ℕ) (θ d : R) (P : (R → k) → k) : Prop :=
  (∀ F G, (∀ x, active h x → F x = G x) → P F = P G) ∧
  P (fun x => if x = θ then 1 else 0) = 1 ∧
  (∀ u ∈ moves h, ∀ s F, P (shift u s F) = P F) ∧
  (∀ F, (∀ x, active h x → (degree h x : ℤ) < x.wt d → F x = 0) → P F = 0)

lemma Roots.exclude (ha : Roots a) (θ d : R) (h : ℕ) (hh : 2 ≤ h)
    (ht : θ.ht + 1 = (h : ℤ)) (P : (R → k) → k) (hP : testInv h θ d P)
    (l : List (I × H k)) (hl : ∀ p ∈ l, allowed a h p) : ¬pass a θ.vec d.vec l := by
  obtain ⟨congrP,initP,stepP,endP⟩ := hP
  have inv : baseOK a (run a θ.vec l) ∧ P (frame a h (run a θ.vec l)) = 1 := by
    induction l using List.reverseRecOn with
    | nil =>
      simp only [run, List.map_nil, List.prod_nil, Matrix.vecMul_one]
      constructor
      · intro x hx he
        rw [ha.init θ x hx, ite_eq_left he]
        simp
      · refine (congrP _ _ ?_).trans initP
        intro x hx
        obtain ⟨hr,hd,he⟩ := hx
        have hm := Nat.le_mul_of_pos_right h hd
        rw [frame, ha.init θ x hr, ite_eq_right (by omega : ¬x.ht = -1)]
        by_cases e : x = θ
        · subst x
          have hidx := ht_index h 1 hh (x := θ) (by simpa using ht)
          simp [hidx]
        · simp [e]
    | append_singleton l p ih =>
      rw [List.forall_mem_append] at hl
      obtain ⟨hb,hf⟩ := ih hl.1
      rcases p with ⟨i,s⟩
      obtain ⟨_,j,hj,he,z,hz⟩ := hl.2 (i,s) (by simp)
      change s = _ at hz
      subst s
      let u := pack (a i)
      have hu : u.ht = ↑(h*j) := (hpack _).symm.trans he
      have hm : u ∈ moves h := by
        have hp := Nat.le_mul_of_pos_right h hj
        have hn : u.norm = 1 := (Bnorm _).symm.trans ((ha.ran _).mp ⟨i,rfl⟩)
        apply List.mem_filter.mpr
        constructor
        · rcases ha.cover u hn with hm | ⟨y,hy,he⟩
          · exact hm
          have := (bok hy).2
          rw [← he,hneg] at hu
          omega
        · rw [decide_eq_true_eq, hu, Nat.cast_mul, Int.mul_emod_right]
      rw [snoc]
      obtain ⟨h1,h2⟩ := ha.frame_step _ hb h j hh hj i u (unpack _).symm hu z
      exact ⟨h1, (congrP _ _ h2).trans ((stepP u hm z _).trans hf)⟩
  intro hc
  have he : P (frame a h (run a θ.vec l)) = 0 := by
    apply endP
    intro x hx hlt
    let i := Function.invFun a (-x.vec)
    have hi : a i = -x.vec := ha.index x hx.1
    rw [frame,ha.read _ _ i hi]
    exact hc i _ (by rwa [hi, wt_neg])
  exact one_ne_zero (inv.2.symm.trans he)


-- Height 6 steps preserve this weight-4 polynomial in the active coefficients.
def poly1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : k) : k :=
  (((((x0*x0*x0*x0 + x0*x0*x0*x2 + x0*x0*x0*x4) +
    (x0*x0*x0*x5 + x0*x0*x1*x4 + x0*x0*x2*x4)) +
    ((x0*x0*x3*x3 + x0*x0*x4*x4 + x0*x0*x5*x5) +
    ((x0*x0*x6*x6 + x0*x0*x7) +
    (x0*x0*x8 + x0*x0*x9)))) +
    (((x0*x0*x10 + x0*x1*x1*x2 + x0*x1*x1*x4) +
    (x0*x1*x1*x5 + x0*x2*x2*x2 + x0*x2*x2*x4)) +
    ((x0*x2*x2*x5 + x0*x2*x3*x3 + x0*x2*x5*x6) +
    ((x0*x2*x6*x6 + x0*x2*x12) +
    (x0*x3*x3*x4 + x0*x3*x3*x5))))) +
    ((((x0*x3*x4*x6 + x0*x3*x5*x6 + x0*x3*x11) +
    (x0*x3*x12 + x0*x6*x9 + x0*x6*x11)) +
    ((x0*x6*x12 + x0*x16 + x1*x1*x1*x4) +
    ((x1*x1*x2*x4 + x1*x1*x3*x3) +
    (x1*x1*x4*x4 + x1*x1*x5*x5)))) +
    (((x1*x1*x6*x6 + x1*x1*x7 + x1*x1*x8) +
    ((x1*x1*x9 + x1*x1*x10) +
    (x1*x2*x2*x4 + x1*x3*x3*x4))) +
    ((x1*x3*x4*x6 + x1*x3*x11 + x1*x4*x12) +
    ((x1*x5*x11 + x1*x6*x11) +
    (x2*x2*x2*x2 + x2*x2*x2*x4)))))) +
    (((((x2*x2*x3*x3 + x2*x2*x4*x4 + x2*x2*x5*x5) +
    (x2*x2*x6*x6 + x2*x2*x7 + x2*x2*x8)) +
    ((x2*x2*x9 + x2*x2*x10 + x2*x3*x3*x4) +
    ((x2*x3*x4*x6 + x2*x3*x10) +
    (x2*x3*x11 + x2*x4*x12)))) +
    (((x2*x5*x10 + x2*x5*x11 + x2*x6*x10) +
    (x2*x6*x11 + x3*x3*x4*x4 + x3*x3*x5*x5)) +
    ((x3*x3*x7 + x3*x3*x8 + x3*x3*x9) +
    ((x3*x4*x10 + x3*x5*x10) +
    (x3*x6*x8 + x3*x6*x9))))) +
    ((((x3*x14 + x3*x15 + x3*x16) +
    (x4*x15 + x4*x16 + x5*x6*x7)) +
    ((x5*x14 + x5*x15 + x5*x16) +
    ((x6*x6*x7 + x6*x13) +
    (x6*x14 + x6*x15)))) +
    (((x6*x16 + x7*x12 + x8*x11) +
    ((x8*x12 + x9*x10) +
    (x9*x11 + x9*x12))) +
    ((x10*x11 + x10*x12 + x11*x11) +
    ((x12*x12 + x17) +
    (x18 + x1*x1*x1*x1))))))

set_option maxHeartbeats 4000000 in
lemma move1_0 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 (x0 + s) (x1 + s) x2 x3 x4 x5 x6 (x7 + s * x2) (x8 + s * x5) x9 x10 x11 x12 (x13 + s * x9) x14 (x15 + s * x12) x16 (x17 + s * x16) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_1 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 (x0 + s) x1 (x2 + s) x3 (x4 + s) x5 x6 (x7 + s * x1) x8 (x9 + s * x5) x10 (x11 + s * x6) x12 (x13 + s * x8) x14 x15 (x16 + s * x12) (x17 + s * x15) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_2 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 (x1 + s) (x2 + s) x3 x4 x5 x6 (x7 + s * x0) x8 x9 x10 x11 x12 x13 (x14 + s * x10) x15 x16 x17 x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_3 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 (x2 + s) (x3 + s) x4 (x5 + s) x6 x7 x8 (x9 + s * x4) x10 x11 (x12 + s * x6) x13 x14 x15 (x16 + s * x11) x17 x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_4 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 (x3 + s) x4 x5 (x6 + s) x7 x8 x9 x10 (x11 + s * x4) (x12 + s * x5) x13 x14 (x15 + s * x8) (x16 + s * x9) (x17 + s * x13) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_5 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 (x4 + s) (x5 + s) x6 x7 (x8 + s * x1) (x9 + s * x2) x10 x11 x12 (x13 + s * x7) x14 x15 x16 x17 (x18 + s * x14) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_6 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 (x5 + s) (x6 + s) x7 x8 x9 (x10 + s * x0) x11 (x12 + s * x3) x13 (x14 + s * x7) x15 x16 x17 (x18 + s * x13) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_7 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 (x7 + s) (x8 + s) x9 x10 x11 x12 (x13 + s * x4) x14 (x15 + s * x6) x16 (x17 + s * x11) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_8 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 (x8 + s) (x9 + s) x10 x11 x12 (x13 + s * x0) x14 x15 x16 x17 (x18 + s * x10) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_9 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 (x8 + s) x9 (x10 + s) x11 x12 x13 (x14 + s * x2) (x15 + s * x3) x16 x17 (x18 + s * x9) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_10 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 (x9 + s) (x10 + s) (x11 + s) x12 x13 (x14 + s * x1) x15 (x16 + s * x3) x17 (x18 + s * x8) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_11 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (x11 + s) (x12 + s) x13 x14 (x15 + s * x1) (x16 + s * x2) (x17 + s * x7) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_12 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (x13 + s) (x14 + s) x15 x16 (x17 + s * x3) (x18 + s * x5) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_13 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (x14 + s) (x15 + s) x16 x17 (x18 + s * x4) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_14 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (x15 + s) (x16 + s) (x17 + s * x0) x18 =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

set_option maxHeartbeats 4000000 in
lemma move1_15 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 s : k) :
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (x17 + s) (x18 + s) =
    poly1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 := by
  unfold poly1
  grind

def inv1 (F : R → k) : k :=
  poly1 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩)

lemma moves1 : moves 6 = [⟨2,1,1,1,1,0,0,0⟩, ⟨1,1,1,1,1,1,0,0⟩, ⟨2,1,1,0,1,1,0,0⟩, ⟨1,1,1,0,1,1,1,0⟩, ⟨1,1,0,0,1,1,1,1⟩, ⟨1,0,1,1,1,1,1,0⟩, ⟨1,0,1,0,1,1,1,1⟩, ⟨3,2,2,1,2,1,1,0⟩, ⟨3,1,2,1,2,2,1,0⟩, ⟨3,1,2,1,2,1,1,1⟩, ⟨2,1,2,1,2,2,1,1⟩, ⟨2,1,1,1,2,2,2,1⟩, ⟨4,2,3,2,3,2,1,1⟩, ⟨4,2,3,1,3,2,2,1⟩, ⟨4,2,2,1,3,3,2,1⟩, ⟨5,3,4,2,4,3,2,1⟩] := by
  decide +kernel

set_option maxHeartbeats 6000000 in
lemma cert1 [CharP k 2] : testInv 6 th1 d1 (inv1 (k := k)) := by
  have h0 : active 6 ⟨1,1,1,1,1,0,0,0⟩ := by decide +kernel
  have h1 : active 6 ⟨2,1,1,0,1,0,0,0⟩ := by decide +kernel
  have h2 : active 6 ⟨1,1,1,0,1,1,0,0⟩ := by decide +kernel
  have h3 : active 6 ⟨1,1,0,0,1,1,1,0⟩ := by decide +kernel
  have h4 : active 6 ⟨1,0,1,1,1,1,0,0⟩ := by decide +kernel
  have h5 : active 6 ⟨1,0,1,0,1,1,1,0⟩ := by decide +kernel
  have h6 : active 6 ⟨1,0,0,0,1,1,1,1⟩ := by decide +kernel
  have h7 : active 6 ⟨3,2,2,1,2,1,0,0⟩ := by decide +kernel
  have h8 : active 6 ⟨3,1,2,1,2,1,1,0⟩ := by decide +kernel
  have h9 : active 6 ⟨2,1,2,1,2,2,1,0⟩ := by decide +kernel
  have h10 : active 6 ⟨2,1,2,1,2,1,1,1⟩ := by decide +kernel
  have h11 : active 6 ⟨2,1,1,1,2,2,1,1⟩ := by decide +kernel
  have h12 : active 6 ⟨2,1,1,0,2,2,2,1⟩ := by decide +kernel
  have h13 : active 6 ⟨4,2,3,2,3,2,1,0⟩ := by decide +kernel
  have h14 : active 6 ⟨4,2,3,1,3,2,1,1⟩ := by decide +kernel
  have h15 : active 6 ⟨4,2,2,1,3,2,2,1⟩ := by decide +kernel
  have h16 : active 6 ⟨3,2,2,1,3,3,2,1⟩ := by decide +kernel
  have h17 : active 6 ⟨5,3,3,2,4,3,2,1⟩ := by decide +kernel
  have h18 : active 6 ⟨5,2,4,2,4,3,2,1⟩ := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G he
    unfold inv1
    rw [he _ h0, he _ h1, he _ h2, he _ h3, he _ h4, he _ h5, he _ h6, he _ h7, he _ h8, he _ h9, he _ h10, he _ h11, he _ h12, he _ h13, he _ h14, he _ h15, he _ h16, he _ h17, he _ h18]
  · change poly1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (1 : k)
    simp [poly1]
  · intro u hu s F
    simp only [moves1, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact move1_0 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_1 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_2 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_3 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_4 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_5 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_6 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_7 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_8 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_9 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_10 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_11 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_12 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_13 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_14 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move1_15 (F ⟨1,1,1,1,1,0,0,0⟩) (F ⟨2,1,1,0,1,0,0,0⟩) (F ⟨1,1,1,0,1,1,0,0⟩) (F ⟨1,1,0,0,1,1,1,0⟩) (F ⟨1,0,1,1,1,1,0,0⟩) (F ⟨1,0,1,0,1,1,1,0⟩) (F ⟨1,0,0,0,1,1,1,1⟩) (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨4,2,3,2,3,2,1,0⟩) (F ⟨4,2,3,1,3,2,1,1⟩) (F ⟨4,2,2,1,3,2,2,1⟩) (F ⟨3,2,2,1,3,3,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
  · intro F he
    unfold inv1
    rw [he _ h0 (by decide +kernel), he _ h1 (by decide +kernel), he _ h2 (by decide +kernel), he _ h3 (by decide +kernel), he _ h7 (by decide +kernel), he _ h10 (by decide +kernel), he _ h11 (by decide +kernel), he _ h12 (by decide +kernel), he _ h13 (by decide +kernel), he _ h14 (by decide +kernel), he _ h15 (by decide +kernel), he _ h16 (by decide +kernel), he _ h17 (by decide +kernel), he _ h18 (by decide +kernel)]
    simp [poly1]

-- Height 12 steps preserve this weight-2 polynomial in the active coefficients.
def poly2 (x0 x1 x2 x3 x4 x5 x6 x7 : k) : k :=
  ((x0*x5 + x1*x4 + x1*x5) +
    (x2*x3 + x2*x4 + x2*x5)) +
    ((x3*x4 + x3*x5 + x4*x4) +
    (x6 + x7 + x5*x5))

set_option maxHeartbeats 4000000 in
lemma move2_0 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 (x0 + s) (x1 + s) x2 x3 x4 x5 (x6 + s * x4) x7 =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

set_option maxHeartbeats 4000000 in
lemma move2_1 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 x0 (x1 + s) (x2 + s) x3 x4 x5 x6 (x7 + s * x3) =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

set_option maxHeartbeats 4000000 in
lemma move2_2 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 x0 (x1 + s) x2 (x3 + s) x4 x5 x6 (x7 + s * x2) =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

set_option maxHeartbeats 4000000 in
lemma move2_3 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 x0 x1 (x2 + s) (x3 + s) (x4 + s) x5 x6 (x7 + s * x1) =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

set_option maxHeartbeats 4000000 in
lemma move2_4 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 x0 x1 x2 x3 (x4 + s) (x5 + s) (x6 + s * x0) x7 =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

set_option maxHeartbeats 4000000 in
lemma move2_5 [CharP k 2] (x0 x1 x2 x3 x4 x5 x6 x7 s : k) :
    poly2 x0 x1 x2 x3 x4 x5 (x6 + s) (x7 + s) =
    poly2 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold poly2
  grind

def inv2 (F : R → k) : k :=
  poly2 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩)

lemma moves2 : moves 12 = [⟨3,2,2,1,2,1,1,0⟩, ⟨3,1,2,1,2,2,1,0⟩, ⟨3,1,2,1,2,1,1,1⟩, ⟨2,1,2,1,2,2,1,1⟩, ⟨2,1,1,1,2,2,2,1⟩, ⟨5,3,4,2,4,3,2,1⟩] := by
  decide +kernel

set_option maxHeartbeats 6000000 in
lemma cert2 [CharP k 2] : testInv 12 th2 d2 (inv2 (k := k)) := by
  have h0 : active 12 ⟨3,2,2,1,2,1,0,0⟩ := by decide +kernel
  have h1 : active 12 ⟨3,1,2,1,2,1,1,0⟩ := by decide +kernel
  have h2 : active 12 ⟨2,1,2,1,2,2,1,0⟩ := by decide +kernel
  have h3 : active 12 ⟨2,1,2,1,2,1,1,1⟩ := by decide +kernel
  have h4 : active 12 ⟨2,1,1,1,2,2,1,1⟩ := by decide +kernel
  have h5 : active 12 ⟨2,1,1,0,2,2,2,1⟩ := by decide +kernel
  have h6 : active 12 ⟨5,3,3,2,4,3,2,1⟩ := by decide +kernel
  have h7 : active 12 ⟨5,2,4,2,4,3,2,1⟩ := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G he
    unfold inv2
    rw [he _ h0, he _ h1, he _ h2, he _ h3, he _ h4, he _ h5, he _ h6, he _ h7]
  · change poly2 0 0 0 0 0 1 0 0 = (1 : k)
    simp [poly2]
  · intro u hu s F
    simp only [moves2, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact move2_0 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move2_1 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move2_2 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move2_3 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move2_4 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
    · exact move2_5 (F ⟨3,2,2,1,2,1,0,0⟩) (F ⟨3,1,2,1,2,1,1,0⟩) (F ⟨2,1,2,1,2,2,1,0⟩) (F ⟨2,1,2,1,2,1,1,1⟩) (F ⟨2,1,1,1,2,2,1,1⟩) (F ⟨2,1,1,0,2,2,2,1⟩) (F ⟨5,3,3,2,4,3,2,1⟩) (F ⟨5,2,4,2,4,3,2,1⟩) s
  · intro F he
    unfold inv2
    rw [he _ h2 (by decide +kernel), he _ h4 (by decide +kernel), he _ h5 (by decide +kernel), he _ h6 (by decide +kernel), he _ h7 (by decide +kernel)]
    simp [poly2]

end

set_option maxHeartbeats 1000000 in
theorem exceptional_mixed_height_lifts_core
    (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    let I := Fin 240
    let J := Fin 8 ⊕ I
    let V := Fin 8 → ℤ
    let H := PowerSeries k
    let t := (PowerSeries.X : H)
    let B := fun x y : V => (∑ i, x i * y i) -
      (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
    let ht := fun x : V => ∑ i, x i
    let e := fun i : Fin 8 => fun j : Fin 8 => if i = j then (1 : ℤ) else 0
    ∀ a : I → V, (Function.Injective a →
      (∀ x : V, (x ∈ Set.range a ↔ B x x = 1)) →
      let mat : I × H → Matrix J J H := fun p =>
        let u := a p.1
        let s := p.2
        (1 : Matrix J J H) + Matrix.of (fun i j : J =>
          match i, j with
          | Sum.inl _, Sum.inl _ => (0 : H)
          | Sum.inl q, Sum.inr v => if a v = -u then s * (u q : H) else 0
          | Sum.inr w, Sum.inl q =>
              if a w = u then s * ((B u (e q) + B (e q) u : ℤ) : H) else 0
          | Sum.inr w, Sum.inr v =>
              if a v = -u ∧ a w = u then s ^ 2 else
              if a w = u + a v then s else 0)
      let check := fun (theta d : V) (l : List (I × H)) =>
        let field := fun j : J =>
          match j with
          | Sum.inl _ => (0 : H)
          | Sum.inr v => if ht (a v) = 1 then 1 else if a v = -theta then t else 0
        ∀ v : I, ∀ j : ℕ, ((j : ℤ) < -(∑ i, a v i * d i) →
          PowerSeries.coeff j (∑ i : J, field i * ((l.map mat).prod : Matrix J J H) i (Sum.inr v)) = 0)
      let assertion := fun (theta d : V) (h : ℕ) =>
        (∃ l, check theta d l) ∧
        (∀ l : List (I × H), ((∀ p ∈ l,
          (∀ i, 0 ≤ a p.1 i) ∧ ∃ j : ℕ, 1 ≤ j ∧ ht (a p.1) = (h * j : ℕ) ∧
            ∃ z : k, p.2 = PowerSeries.C z * t ^ j) → ¬ check theta d l))
      assertion ![2,1,1,0,1,0,0,0] ![0,2,0,0,0,0,0,1] 6 ∧
      assertion ![2,1,1,0,2,2,2,1] ![0,0,0,0,0,1,0,0] 12) := by
  intro I J V H t B ht e a hi hr mat check assertion
  have ha : Roots a := ⟨hi, hr⟩
  have hm : mat = ExceptionalLiftsSub.mat (k := k) a := by
    funext p
    ext i j : 1
    cases i <;> cases j <;> rfl
  have hc : check = pass (k := k) a := by
    funext θ d l
    dsimp only [check, pass, run]
    rw [hm]
    apply propext
    refine forall_congr' fun v => forall_congr' fun j => ?_
    apply imp_congr_right
    intro _
    rw [Matrix.vecMul_apply_eq_sum]
    apply iff_of_eq
    apply congrArg (fun y : H => PowerSeries.coeff j y = 0)
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> rfl
  unfold assertion
  rw [hc]
  exact ⟨⟨ha.exists_path (k := k) th1 d1 (by decide) (by decide) path1 ok1.1 ok1.2,
           ha.exclude th1 d1 6 (by decide) (by decide) inv1 (cert1 (k := k))⟩,
         ⟨ha.exists_path (k := k) th2 d2 (by decide) (by decide) path2 ok2.1 ok2.2,
           ha.exclude th2 d2 12 (by decide) (by decide) inv2 (cert2 (k := k))⟩⟩

end ExceptionalLiftsSub
theorem Conjectures.LanglandsBridges.ExceptionalMixedHeightLifts : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let I := Fin 240
      let J := Fin 8 ⊕ I
      let V := Fin 8 → ℤ
      let H := PowerSeries k
      let t := (PowerSeries.X : H)
      let B := fun x y : V => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
      let ht := fun x : V => ∑ i, x i
      let e := fun i : Fin 8 => fun j : Fin 8 => if i = j then (1 : ℤ) else 0
      ∀ a : I → V, (Function.Injective a →
        (∀ x : V, (x ∈ Set.range a ↔ B x x = 1)) →
        let mat : I × H → Matrix J J H := fun p =>
          let u := a p.1
          let s := p.2
          (1 : Matrix J J H) + Matrix.of (fun i j : J =>
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : H)
            | Sum.inl q, Sum.inr v => if a v = -u then s * (u q : H) else 0
            | Sum.inr w, Sum.inl q =>
                if a w = u then s * ((B u (e q) + B (e q) u : ℤ) : H) else 0
            | Sum.inr w, Sum.inr v =>
                if a v = -u ∧ a w = u then s ^ 2 else
                if a w = u + a v then s else 0)
        let check := fun (theta d : V) (l : List (I × H)) =>
          let field := fun j : J =>
            match j with
            | Sum.inl _ => (0 : H)
            | Sum.inr v => if ht (a v) = 1 then 1 else if a v = -theta then t else 0
          ∀ v : I, ∀ j : ℕ, ((j : ℤ) < -(∑ i, a v i * d i) →
            PowerSeries.coeff j (∑ i : J, field i * ((l.map mat).prod : Matrix J J H) i (Sum.inr v)) = 0)
        let assertion := fun (theta d : V) (h : ℕ) =>
          (∃ l, check theta d l) ∧
          (∀ l : List (I × H), ((∀ p ∈ l,
            (∀ i, 0 ≤ a p.1 i) ∧ ∃ j : ℕ, 1 ≤ j ∧ ht (a p.1) = (h * j : ℕ) ∧
              ∃ z : k, p.2 = PowerSeries.C z * t ^ j) → ¬ check theta d l))
        assertion ![2,1,1,0,1,0,0,0] ![0,2,0,0,0,0,0,1] 6 ∧
        assertion ![2,1,1,0,2,2,2,1] ![0,0,0,0,0,1,0,0] 12)) := by
  intro k _ _ _
  exact ExceptionalLiftsSub.exceptional_mixed_height_lifts_core k
