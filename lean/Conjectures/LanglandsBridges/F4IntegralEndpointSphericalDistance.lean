import Mathlib

noncomputable section
namespace F4Dist

abbrev H (k : Type) [Field k] := HahnSeries ℤ k
abbrev I := Fin 24
abbrev J := Fin 2 ⊕ I
abbrev V := Fin 4 → ℤ
abbrev M (k : Type) [Field k] := Matrix J J (H k)

def B (x y : V) : ℤ :=
  2*x 0*y 0 + 2*x 1*y 1 + x 2*y 2 + x 3*y 3 -
    (2*x 0*y 1 + 2*x 1*y 2 + x 2*y 3)
def e (i : Fin 2) (j : Fin 4) : ℤ := if i.val+2 = j.val then 1 else 0
def torExp (v : V) (m : ℕ) : ℤ :=
  (((m/2 : ℕ) : ℤ) - (m % 2 : ℕ)) * v 0 + (m % 2 : ℕ) * v 1

variable {k : Type} [Field k]
def t (k : Type) [Field k] : H k := HahnSeries.single 1 1
def lo (p : ℤ) (x : H k) : Prop := ∀ i : ℤ, i < p → x.coeff i = 0
def pole (x : H k) : ℕ := sInf {n : ℕ | ∀ i : ℤ, (i < -(n : ℤ) → x.coeff i = 0)}
def tail (x : H k) (n : ℕ) : Prop := ∀ i : ℤ, -(n : ℤ) ≤ i → x.coeff i = 0
def good (m : ℕ) (x y z : H k) : Prop :=
  tail x (m/2) ∧ tail y ((m+1)/2) ∧ pole y ≤ m ∧ tail z m

def neg (a : I → V) (w : V) (s : H k) : M k :=
  let u := -w
  (1 : M k) + Matrix.of (fun i j : J =>
    match i, j with
    | Sum.inl _, Sum.inl _ => (0 : H k)
    | Sum.inl q, Sum.inr v =>
        if a v = w then s * ((∑ i, u i * e q i : ℤ) : H k) else 0
    | Sum.inr v, Sum.inl q =>
        if a v = u then s * ((B u (e q) + B (e q) u : ℤ) : H k) else 0
    | Sum.inr v, Sum.inr l =>
        if a l = w ∧ a v = u then s ^ 2 else
        if a v = u + a l then s else 0)
def tor (k : Type) [Field k] (a : I → V) (m : ℕ) : M k :=
  Matrix.diagonal (fun i : J =>
    match i with
    | Sum.inl _ => (1 : H k)
    | Sum.inr v => t k ^ torExp (a v) m)
def left (a : I → V) (r : H k) (m : ℕ) (x y z : H k) : M k :=
  neg a ![1,0,0,0] (r*x) * neg a ![1,2,3,1] x * neg a ![1,2,2,2] x *
  neg a ![1,1,2,0] (r*y) * neg a ![1,1,1,1] (r*y) * neg a ![1,3,4,2] y *
  neg a ![1,1,2,2] (if m = 1 then r⁻¹ else 0) * neg a ![2,3,4,2] z
def mat (a : I → V) (r : H k) (m : ℕ) (x y z : H k) : M k :=
  left a r m x y z * tor k a m

def step (i j : ℕ) (x y z : H k) : Prop :=
  let h := max i j
  let d := (i-j) + (j-i)
  let u := if d = 2 then 0 else 1
  d ≤ 2 ∧ i+j ≠ 1 ∧ 2 * pole x ≤ h+u ∧
    2 * pole y ≤ h+u+1 ∧ pole z ≤ h + (if d = 0 then 1 else 0)
def path (m : ℕ) (x y z : H k) (n : ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (X Y Z : ℕ → H k),
    f 0 = 0 ∧ X 0 = 0 ∧ Y 0 = 0 ∧ Z 0 = 0 ∧
    f n = m ∧ X n = x ∧ Y n = y ∧ Z n = z ∧
    (∀ i, (i ≤ n → good (f i) (X i) (Y i) (Z i))) ∧
    ∀ i, (i < n → step (f i) (f (i+1))
      (X (i+1)-X i) (Y (i+1)-Y i) (Z (i+1)-Z i))
def bound (a : I → V) (r : H k) (m : ℕ) (x y z : H k) (n : ℕ) : Prop :=
  ∀ i j : J, pole (mat a r m x y z i j) ≤ n
def cap (m : ℕ) (x y z : H k) (n : ℕ) : Prop :=
  let h := n + m/2
  m ≤ h ∧ (m = 1 → 2 ≤ n) ∧ pole z ≤ h ∧
    2 * pole x ≤ h + m % 2 ∧ 2 * pole y ≤ h + 1 + m % 2
end F4Dist
end

noncomputable section
namespace F4Dist
open HahnSeries
variable {k : Type} [Field k] {x y : H k} {p q : ℤ} {n : ℕ}

lemma lo_order (hx : x ≠ 0) : lo p x ↔ p ≤ x.order := by
  constructor
  · intro h
    exact le_of_not_gt fun hl => hx (coeff_order_eq_zero.mp (h _ hl))
  · exact fun h _ hi => coeff_eq_zero_of_lt_order (hi.trans_le h)

lemma lo_zero (p : ℤ) : lo p (0 : H k) := by
  intro i hi
  rfl

lemma lo.mono (h : lo p x) (hqp : q ≤ p) : lo q x :=
  fun i hi => h i (hi.trans_le hqp)

lemma lo.add (hx : lo p x) (hy : lo p y) : lo p (x+y) := by
  intro i hi
  change x.coeff i + y.coeff i = 0
  rw [hx _ hi, hy _ hi, zero_add]

lemma lo.sub (hx : lo p x) (hy : lo p y) : lo p (x-y) := by
  intro i hi
  change x.coeff i - y.coeff i = 0
  rw [hx _ hi, hy _ hi, sub_zero]

lemma lo.mul (hx : lo p x) (hy : lo q y) : lo (p+q) (x*y) := by
  by_cases ex : x = 0
  · rw [ex, zero_mul]; exact lo_zero _
  by_cases ey : y = 0
  · rw [ey, mul_zero]; exact lo_zero _
  rw [lo_order (mul_ne_zero ex ey), order_mul ex ey]
  exact add_le_add ((lo_order ex).mp hx) ((lo_order ey).mp hy)

lemma lo_sum {ι : Type} (s : Finset ι) (f : ι → H k) (h : ∀ i ∈ s, lo p (f i)) :
    lo p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact lo_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma lo_one : lo 0 (1 : H k) :=
  (lo_order one_ne_zero).mpr (by rw [order_one])

lemma lo_intCast (i : ℤ) : lo 0 (i : H k) := by
  intro j hj
  exact coeff_single_of_ne hj.ne

lemma lo_pole (x : H k) : lo (-(pole x:ℤ)) x := by
  unfold pole
  apply Nat.sInf_mem (s := {n : ℕ | lo (-(n:ℤ)) x})
  refine ⟨(-x.order).toNat, ?_⟩
  intro i hi
  exact coeff_eq_zero_of_lt_order (by omega)

lemma pole_le_iff : pole x ≤ n ↔ lo (-(n:ℤ)) x := by
  constructor
  · exact fun h => (lo_pole x).mono (by omega)
  · exact fun h => Nat.sInf_le (s := {n : ℕ | lo (-(n:ℤ)) x}) h

@[simp] lemma pole_zero : pole (0 : H k) = 0 :=
  Nat.eq_zero_of_le_zero (pole_le_iff.mpr (lo_zero _))

lemma ord_inv (hx : x ≠ 0) : (x⁻¹).order = -x.order := by
  have h := order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

lemma t_ne (k : Type) [Field k] : t k ≠ 0 := single_ne_zero one_ne_zero

lemma lo_tpow (k : Type) [Field k] (p : ℤ) : lo p ((t k)^p) := by
  rw [lo_order (zpow_ne_zero _ (t_ne k))]
  have ht : (t k).order = 1 := order_single one_ne_zero
  cases p with
  | ofNat n => simp [order_pow, ht]
  | negSucc n =>
    rw [zpow_negSucc, ord_inv (pow_ne_zero _ (t_ne k))]
    simp [order_pow, ht]
    omega

lemma ord_one (hx : x.coeff 1 ≠ 0) (hl : lo 1 x) : x ≠ 0 ∧ x.order = 1 := by
  have hn : x ≠ 0 := by rintro rfl; exact hx rfl
  exact ⟨hn, le_antisymm (order_le_of_coeff_ne_zero hx) ((lo_order hn).mp hl)⟩

lemma lo_inv_one (hx : x.coeff 1 ≠ 0) (hl : lo 1 x) : lo (-1) x⁻¹ := by
  obtain ⟨hn, he⟩ := ord_one hx hl
  rw [lo_order (inv_ne_zero hn), ord_inv hn, he]

end F4Dist
end

namespace F4Dist

open Finset
noncomputable section
variable {k : Type} [Field k]

private def coordinate (a : I → V) (i : I) (A : M k) (v : V) : H k :=
  ∑ j : I, if a j = v then A (.inr i) (.inr j) else 0

private theorem coordAt {a : I → V} (hi : Function.Injective a) (i : I) (A : M k) (j : I) :
    coordinate a i A (a j) = A (.inr i) (.inr j) := by
  simp [coordinate, hi.eq_iff]

private theorem coordOff {a : I → V} (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (i : I) (A : M k) (v : V) (hb : B v v ≠ 1) :
    coordinate a i A v = 0 := by
  have hh (j : I) : a j ≠ v := fun h => hb ((ha v).mp ⟨j,h⟩)
  simp [coordinate, hh]

private theorem coordStart {a : I → V} (i : I) (v : V) :
    coordinate a i (1 : M k) v = if a i = v then 1 else 0 := by
  unfold coordinate
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem coordNext {a : I → V} (hi : Function.Injective a)
    (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (i : I) (A : M k) (w : V) (p : H k) (v : V) (hb : B v v = 1) (hne : v ≠ w) :
    coordinate a i (A * neg a w p) v =
      coordinate a i A v + coordinate a i A (-w + v) * p := by
  obtain ⟨j,rfl⟩ := (ha v).mpr hb
  rw [coordAt hi, coordAt hi]
  unfold neg
  dsimp only
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.of_apply, hne, coordinate, Finset.sum_mul, ite_mul, mul_ite]

set_option maxHeartbeats 1800000 in
theorem entries {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] (a : I → V) (r : H k)
    (hi : Function.Injective a) (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (m : ℕ) (x y z : H k) :
    ∃ i j l o : I, a i = ![-1,-2,-3,-2] ∧ a j = ![1,1,1,0] ∧
      a l = ![1,2,2,1] ∧ a o = ![0,-1,-1,0] ∧
      left a r m x y z (.inr i) (.inr i) = 1 ∧
      left a r m x y z (.inr i) (.inr j) = z ∧
      left a r m x y z (.inr i) (.inr l) = x^2+r*y^2 ∧
      left a r m x y z (.inr i) (.inr o) = (if m=1 then r⁻¹ else 0) := by
  obtain ⟨i, hI⟩ := (ha ![-1,-2,-3,-2]).mpr (by decide)
  obtain ⟨j, hJ⟩ := (ha ![1,1,1,0]).mpr (by decide)
  obtain ⟨l, hL⟩ := (ha ![1,2,2,1]).mpr (by decide)
  obtain ⟨o, hO⟩ := (ha ![0,-1,-1,0]).mpr (by decide)
  refine ⟨i, j, l, o, hI, hJ, hL, hO, ?_⟩
  rw [← coordAt hi i (left a r m x y z) i, ← coordAt hi i (left a r m x y z) j,
    ← coordAt hi i (left a r m x y z) l, ← coordAt hi i (left a r m x y z) o,
    hI, hJ, hL, hO]
  unfold left
  rw [← Matrix.one_mul (neg a ![1,0,0,0] (r*x))]
  simp +decide (disch := decide) only [coordOff ha, coordNext hi ha, coordStart, hI,
    zero_mul, add_zero, zero_add, ite_true, ite_false]
  have hadd (v : H k) : v + v = 0 := by
    ext i
    simp [CharTwo.add_self_eq_zero]
  simp [hadd]
  ring

end
end F4Dist

noncomputable section
namespace F4Dist
open HahnSeries
variable {k : Type} [Field k] {x y r : H k} {p : ℤ} {n : ℕ}

lemma lo_unshift (s : ℤ) (h : lo p (x * t k ^ s)) : lo (p - s) x := by
  have h' := h.mul (lo_tpow k (-s))
  rw [mul_assoc, ← zpow_add₀ (t_ne k), add_neg_cancel, zpow_zero, mul_one] at h'
  exact h'

lemma lo_part (hx : x ≠ 0) (hlt : x.order < y.order) (h : lo p (x+y)) : p ≤ x.order := by
  by_contra! hbad
  have h0 := h x.order hbad
  rw [coeff_add, coeff_eq_zero_of_lt_order hlt, add_zero] at h0
  exact hx (coeff_order_eq_zero.mp h0)

lemma lo_sep (hne : x ≠ 0 → y ≠ 0 → x.order ≠ y.order) (h : lo p (x+y)) :
    lo p x ∧ lo p y := by
  by_cases hx : x = 0
  · rw [hx, zero_add] at h
    exact ⟨hx.symm ▸ lo_zero p, h⟩
  by_cases hy : y = 0
  · rw [hy, add_zero] at h
    exact ⟨h, hy.symm ▸ lo_zero p⟩
  rw [lo_order hx, lo_order hy]
  rcases (hne hx hy).lt_or_gt with hlt | hgt
  · have ht := lo_part hx hlt h
    exact ⟨ht, ht.trans hlt.le⟩
  · rw [add_comm] at h
    have ht := lo_part hy hgt h
    exact ⟨ht.trans hgt.le, ht⟩

lemma double_pole (h : lo (-(n:ℤ)) (x^2)) : 2 * pole x ≤ n := by
  by_cases hx : x = 0
  · simp [hx]
  rw [lo_order (pow_ne_zero _ hx), order_pow, nsmul_eq_mul] at h
  have hp : pole x ≤ n / 2 := by
    rw [pole_le_iff, lo_order hx]
    norm_num at h
    omega
  omega

lemma polar_pair (hr : r.coeff 1 ≠ 0) (hl : lo 1 r) (h : lo (-(n:ℤ)) (x^2+r*y^2)) :
    2 * pole x ≤ n ∧ 2 * pole y ≤ n+1 := by
  obtain ⟨hn, he⟩ := ord_one hr hl
  have hs : x^2 ≠ 0 → r*y^2 ≠ 0 → (x^2).order ≠ (r*y^2).order := by
    intro _ hne
    have hy := right_ne_zero_of_mul hne
    rw [order_mul hn hy, he, order_pow, order_pow, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
    omega
  obtain ⟨h1, h2⟩ := lo_sep hs h
  refine ⟨double_pole h1, double_pole ?_⟩
  have h' := (lo_inv_one hr hl).mul h2
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul] at h'
  exact h'.mono (by omega)

lemma unscale {a : I → V} {m : ℕ} {z : H k} (hb : bound a r m x y z n) (i j : I) :
    lo (-(n:ℤ) - torExp (a j) m) (left a r m x y z (.inr i) (.inr j)) := by
  have h := pole_le_iff.mp (hb (.inr i) (.inr j))
  unfold mat tor at h
  rw [Matrix.mul_diagonal] at h
  exact lo_unshift _ h

theorem lower {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (a : I → V) (r : H k) (hi : Function.Injective a)
    (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1) (hr : r.coeff 1 ≠ 0)
    (hl : lo 1 r) (m : ℕ) (x y z : H k) (n : ℕ) (hb : bound a r m x y z n) :
    cap m x y z n := by
  obtain ⟨i, j, l, o, hI, hJ, hL, hO, ei, ej, el, eo⟩ := entries a r hi ha m x y z
  have bi := unscale hb i i
  have bj := unscale hb i j
  have bl := unscale hb i l
  have bo := unscale hb i o
  rw [ei, hI, lo_order one_ne_zero, order_one] at bi
  rw [ej, hJ] at bj
  rw [el, hL] at bl
  rw [eo, hO] at bo
  simp [torExp] at bi bj bl bo
  have hxy := polar_pair (x := x) (y := y) (n := n + m/2 + m % 2) hr hl (bl.mono (by omega))
  refine ⟨by omega, ?_, pole_le_iff.mpr (bj.mono (by omega)), hxy.1, by omega⟩
  intro hm
  obtain ⟨hn, he⟩ := ord_one hr hl
  rw [ite_eq_left hm, lo_order (inv_ne_zero hn), ord_inv hn, he] at bo
  omega

end F4Dist
end

noncomputable section
namespace F4Dist

section
variable {k : Type} [Field k]

-- Intersect the forward and backward speed bounds to choose the height.
private def f4Height (m n i : ℕ) : ℕ := min (2*i) (m+2*(n-i))

private theorem f4Sizes {m n i : ℕ} (h1 : m = 1 → 2 ≤ n) (hi : i < n) :
    let a := f4Height m n i
    let b := f4Height m n (i+1)
    (a-b)+(b-a) ≤ 2 ∧ a+b ≠ 1 := by
  dsimp only [f4Height]
  omega

-- At the change of direction the permitted displacement absorbs the full cap.
private theorem f4Turn {m n i : ℕ} (hi : i < n)
    (h : 2*i ≤ m+2*(n-i)) (h' : ¬2*(i+1) ≤ m+2*(n-(i+1))) :
    let a := f4Height m n i
    let b := f4Height m n (i+1)
    let d := (a-b)+(b-a)
    n + m/2 + m % 2 ≤ max a b + (if d = 2 then 0 else 1) ∧
    n + m/2 ≤ max a b + (if d = 0 then 1 else 0) := by
  dsimp only [f4Height]
  rw [min_eq_left h, min_eq_right (le_of_not_ge h')]
  split_ifs <;> omega

private theorem f4StepBound {m n a b : ℕ} {x y z : H k}
    (hs : step a b x y z) (h : a+b+2 ≤ 2*n+m) :
    pole z ≤ n+m/2 ∧ 2*pole x ≤ n+m/2+m % 2 ∧ 2*pole y ≤ n+m/2+1+m % 2 := by
  dsimp only [step] at hs
  split_ifs at hs <;> omega

private theorem f4Envelope {m n : ℕ} (f : ℕ → ℕ) (hf : f 0 = 0) (he : f n = m)
    (hs : ∀ i < n, (f i-f (i+1))+(f (i+1)-f i) ≤ 2 ∧ f i+f (i+1) ≠ 1) :
    m ≤ n+m/2 ∧ (m = 1 → 2 ≤ n) ∧
      ∀ i < n, f i+f (i+1)+2 ≤ 2*n+m := by
  have up (i : ℕ) (hi : i ≤ n) : f i ≤ 2*i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := hs i hi
      specialize ih (by omega)
      omega
  have down (i : ℕ) (hi : i ≤ n) : f i ≤ m+2*(n-i) := by
    refine Nat.decreasingInduction (motive := fun j _ => f j ≤ m+2*(n-j)) ?_ ?_ hi
    · intro j hj ih
      have := hs j hj
      omega
    · omega
  refine ⟨by have := up n le_rfl; omega, ?_, ?_⟩
  · intro hm
    by_contra! h
    have hn : n = 1 := by
      by_cases hn : n = 0
      · subst n; omega
      · omega
    subst n
    apply (hs 0 (by decide)).2
    simp [hf,he,hm]
  · intro i hi
    have hu := up i hi.le
    have hd := down (i+1) hi
    omega

private def f4Cut (x : H k) (p : ℕ) : H k := HahnSeries.truncLT (-(p:ℤ)) x

private theorem f4CutTail (x : H k) (p : ℕ) : tail (f4Cut x p) p :=
  fun _ hi => HahnSeries.coeff_truncLT_of_le hi _

private theorem f4CutFull {x : H k} {p : ℕ} (ht : tail x p) : f4Cut x p = x := by
  ext i
  rw [f4Cut,HahnSeries.coeff_truncLT]
  split
  · rfl
  · next h => exact (ht i (le_of_not_gt h)).symm

private theorem f4Supported {x : H k} {p : ℕ} (ht : tail x p) (hb : pole x ≤ p) :
    x = 0 := by
  ext i
  rw [HahnSeries.coeff_zero]
  rcases lt_or_ge i (-(p:ℤ)) with hi | hi
  · exact pole_le_iff.mp hb i hi
  · exact ht i hi

private theorem f4CutPole (x : H k) (p : ℕ) : pole (f4Cut x p) ≤ pole x := by
  apply pole_le_iff.mpr
  intro i hi
  rw [f4Cut,HahnSeries.coeff_truncLT,lo_pole x i hi,ite_self]

-- Consecutive truncations agree below the earlier cutoff.
private theorem f4CutDiff (x : H k) {a b : ℕ} (h : b ≤ a) :
    pole (f4Cut x b - f4Cut x a) ≤ a := by
  apply pole_le_iff.mpr
  intro i hi
  have hi' : i < -(b:ℤ) := by omega
  rw [HahnSeries.coeff_sub,f4Cut,f4Cut,HahnSeries.coeff_truncLT_of_lt hi',
    HahnSeries.coeff_truncLT_of_lt hi,sub_self]

private theorem f4Total (X : ℕ → H k) {n : ℕ} (p : ℕ) (h0 : X 0 = 0)
    (hs : ∀ i < n, pole (X (i+1)-X i) ≤ p) : pole (X n) ≤ p := by
  apply pole_le_iff.mpr
  intro j hj
  have aux (i : ℕ) (hi : i ≤ n) : (X i).coeff j = 0 := by
    induction i with
    | zero => rw [h0,HahnSeries.coeff_zero]
    | succ i ih =>
      have h := pole_le_iff.mp (hs i hi) j hj
      rw [HahnSeries.coeff_sub,ih (by omega),sub_zero] at h
      exact h
  exact aux n le_rfl

private theorem f4ToCap {m n : ℕ} {x y z : H k} (h : path m x y z n) :
    cap m x y z n := by
  obtain ⟨f,X,Y,Z,h0,hX,hY,hZ,hm,hx,hy,hz,_,hs⟩ := h
  obtain ⟨hm',h1,hh⟩ := f4Envelope f h0 hm
    (fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩)
  have hb := fun i hi => f4StepBound (hs i hi) (hh i hi)
  have hx' := f4Total X ((n+m/2+m % 2)/2) hX
    (fun i hi => by have := (hb i hi).2.1; omega)
  have hy' := f4Total Y ((n+m/2+1+m % 2)/2) hY
    (fun i hi => by have := (hb i hi).2.2; omega)
  have hz' := f4Total Z (n+m/2) hZ (fun i hi => (hb i hi).1)
  rw [← hx,← hy,← hz]
  exact ⟨hm',h1,hz',by omega,by omega⟩

private theorem f4Middle {m n i : ℕ} {x y z : H k} (hc : cap m x y z n)
    (hi : i < n) (h : 2*i ≤ m+2*(n-i)) (h' : ¬2*(i+1) ≤ m+2*(n-(i+1))) :
    let a := f4Height m n i
    let b := f4Height m n (i+1)
    step a b (f4Cut x (b/2)) (f4Cut y ((b+1)/2)) (f4Cut z b) := by
  intro a b
  obtain ⟨_,h1,hz,hx,hy⟩ := hc
  have hs := f4Sizes h1 hi
  obtain ⟨hu,hd⟩ := f4Turn hi h h'
  have hx' := f4CutPole x (b/2)
  have hy' := f4CutPole y ((b+1)/2)
  have hz' := f4CutPole z b
  refine ⟨hs.1,hs.2,?_,?_,?_⟩
  · exact le_trans (Nat.mul_le_mul_left 2 hx') (hx.trans hu)
  · refine le_trans (Nat.mul_le_mul_left 2 hy') (hy.trans ?_)
    rw [add_right_comm (n + m / 2) 1]
    exact Nat.add_le_add_right hu 1
  · exact hz'.trans (hz.trans hd)

private theorem f4Descend (x y z : H k) {a b : ℕ} (hab : b+2 = a) :
    step a b (f4Cut x (b/2) - f4Cut x (a/2))
      (f4Cut y ((b+1)/2) - f4Cut y ((a+1)/2)) (f4Cut z b - f4Cut z a) := by
  have h₁ := f4CutDiff x (by omega : b/2 ≤ a/2)
  have h₂ := f4CutDiff y (by omega : (b+1)/2 ≤ (a+1)/2)
  have h₃ := f4CutDiff z (by omega : b ≤ a)
  dsimp only [step]
  split_ifs <;> omega

private theorem f4FromCap {m n : ℕ} {x y z : H k} (hg : good m x y z)
    (hc : cap m x y z n) : path m x y z n := by
  have hm := hc.1
  let f := f4Height m n
  -- On the descending segment reveal the coefficients allowed by the new tail.
  let X (i : ℕ) := if 2*i ≤ m+2*(n-i) then 0 else f4Cut x (f i/2)
  let Y (i : ℕ) := if 2*i ≤ m+2*(n-i) then 0 else f4Cut y ((f i+1)/2)
  let Z (i : ℕ) := if 2*i ≤ m+2*(n-i) then 0 else f4Cut z (f i)
  have he : f n = m := by unfold f f4Height; omega
  have endpoint : X n = x ∧ Y n = y ∧ Z n = z := by
    by_cases h : 2*n ≤ m+2*(n-n)
    · simp only [X,Y,Z,h,↓reduceIte]
      have hx := hc.2.2.2.1
      have hy := hc.2.2.2.2
      have hz := hc.2.2.1
      exact ⟨(f4Supported hg.1 (by omega)).symm,
        (f4Supported hg.2.1 (by omega)).symm,
        (f4Supported hg.2.2.2 (by omega)).symm⟩
    · simp only [X,Y,Z,h,↓reduceIte,he]
      exact ⟨f4CutFull hg.1,f4CutFull hg.2.1,f4CutFull hg.2.2.2⟩
  refine ⟨f,X,Y,Z,by simp [f,f4Height],by simp [X],by simp [Y],by simp [Z],
    he,endpoint.1,endpoint.2.1,endpoint.2.2,?_,?_⟩
  · intro i _
    by_cases h : 2*i ≤ m+2*(n-i)
    · simp [X,Y,Z,h,good,tail]
    · simp only [X,Y,Z,h,↓reduceIte]
      have him : m ≤ f i := by unfold f f4Height; omega
      exact ⟨f4CutTail _ _,f4CutTail _ _,
        (f4CutPole _ _).trans (hg.2.2.1.trans him),f4CutTail _ _⟩
  · intro i hi
    by_cases h' : 2*(i+1) ≤ m+2*(n-(i+1))
    · have h : 2*i ≤ m+2*(n-i) := by omega
      simp only [X,Y,Z,h,h',↓reduceIte,sub_zero]
      have hs := f4Sizes hc.2.1 hi
      refine ⟨hs.1,hs.2,?_,?_,?_⟩ <;> simp
    · by_cases h : 2*i ≤ m+2*(n-i)
      · simp only [X,Y,Z,h,h',↓reduceIte,sub_zero]
        exact f4Middle hc hi h h'
      · simp only [X,Y,Z,h,h',↓reduceIte]
        exact f4Descend x y z (by unfold f f4Height; omega)

end

theorem paths {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ) (x y z : H k)
    (hg : good m x y z) (n : ℕ) : path m x y z n ↔ cap m x y z n := by
  exact ⟨f4ToCap, f4FromCap hg⟩

end F4Dist
end

noncomputable section
namespace F4Dist

-- The first two coordinates of a short root lie in a strip of seven lattice points.
private def strip4 (u v : ℤ) : Prop :=
  -1 ≤ u ∧ u ≤ 1 ∧ -2 ≤ 2*v-3*u ∧ 2*v-3*u ≤ 2

private theorem strip4_root (w : V) (hw : B w w = 1) : strip4 (w 0) (w 1) := by
  have hc : 6*(w 0)^2 + 2*(2*w 1-3*w 0)^2 ≤ 12 := by
    have h : 6*(w 0)^2 + 2*(2*w 1-3*w 0)^2 + (4*w 1-3*w 2)^2 +
        3*(2*w 3-w 2)^2 = 12 * B w w := by
      unfold B
      ring
    rw [hw] at h
    nlinarith [sq_nonneg (4*w 1-3*w 2), sq_nonneg (2*w 3-w 2)]
  generalize w 0 = u at *
  generalize w 1 = v at *
  unfold strip4
  generalize 2*v-3*u = t at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have : u ≤ -2 := by omega
    nlinarith [sq_nonneg t]
  · by_contra! h
    have : u ≥ 2 := by omega
    nlinarith [sq_nonneg t]
  · by_contra! h
    have : t ≤ -3 := by omega
    nlinarith [sq_nonneg u]
  · by_contra! h
    have : t ≥ 3 := by omega
    nlinarith [sq_nonneg u]

-- This weight bounds the pole accumulated on reaching a column.
-- Here h = n + m/2, b = m % 2 and (u,v) are the first two coordinates.
private def potential4 (h b u v : ℤ) : ℤ :=
  if u = -1 then 0 else if u = 0 then max 0 ((h+b+v)/2)
  else if v = 1 then h else h+b

-- The possible shifts (d,f) and the signed pole bounds of their scalar factors.
private def cost4 (h b d f p : ℤ) : Prop :=
  (d = 1 ∧ ((f = 0 ∧ p ≤ (h+b)/2-1) ∨ (f = 1 ∧ p ≤ (h+b+1)/2-1) ∨
    (f = 2 ∧ p ≤ (h+b)/2) ∨ (f = 3 ∧ p ≤ (h+b+1)/2))) ∨
  (d = 2 ∧ f = 3 ∧ p ≤ h)

set_option maxHeartbeats 1000000 in
private theorem cost4_le {h b d f p u v u' v' : ℤ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : b ≤ h)
    (hc : cost4 h b d f p) (ha : strip4 u v) (ha' : strip4 u' v')
    (hu : u+d=u') (hv : v+f=v') :
    potential4 h b u v + p ≤ potential4 h b u' v' := by
  unfold cost4 at hc
  unfold strip4 at ha ha'
  unfold potential4
  split_ifs <;> omega

private theorem potential4_bounds {u v : ℤ} (m n : ℕ) (h : m ≤ n+m/2)
    (ha : strip4 u v) :
    0 ≤ potential4 (n+(m/2:ℕ)) (m % 2:ℕ) u v ∧
      potential4 (n+(m/2:ℕ)) (m % 2:ℕ) u v ≤
        n + (((m/2:ℕ) : ℤ) - (m % 2:ℕ))*u + (m % 2:ℕ)*v := by
  unfold strip4 at ha
  have hcases : u = -1 ∧ v = -2 ∨ u = -1 ∧ v = -1 ∨ u = 0 ∧ v = -1 ∨
      u = 0 ∧ v = 0 ∨ u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 1 ∨ u = 1 ∧ v = 2 := by omega
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [potential4] <;> omega

private def site4 (a : I → V) : J → V
  | .inl _ => 0
  | .inr i => a i

private theorem site4_valid (a : I → V) (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1) (i : J) :
    strip4 (site4 a i 0) (site4 a i 1) := by
  cases i with
  | inl q => exact (show strip4 0 0 by unfold strip4; omega)
  | inr j => exact strip4_root (a j) ((ha _).mp ⟨j,rfl⟩)

private def wt4 (m n : ℕ) (a : I → V) (i : J) : ℤ :=
  potential4 (n+(m/2:ℕ)) (m % 2:ℕ) (site4 a i 0) (site4 a i 1)

private theorem wt4_bounds {m n : ℕ} {a : I → V} (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (hm : m ≤ n+m/2) (i : J) :
    0 ≤ wt4 m n a i ∧ wt4 m n a i ≤ n + torExp (site4 a i) m := by
  simpa only [torExp, wt4, add_assoc] using potential4_bounds m n hm (site4_valid a ha i)

private theorem wt4_step {m n : ℕ} {a : I → V} (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (hm : m ≤ n+m/2) {w : V} {p : ℤ}
    (hc : cost4 (n+(m/2:ℕ)) (m % 2:ℕ) (w 0) (w 1) p)
    (i j : J) (hij : site4 a i + w = site4 a j) :
    wt4 m n a i + p ≤ wt4 m n a j := by
  exact cost4_le (by omega) (by omega) (by omega) hc
    (site4_valid a ha i) (site4_valid a ha j) (congrFun hij 0) (congrFun hij 1)

variable {k : Type} [Field k]

-- The weight differences telescope in every summand of a product.
private def graded4 (P : J → ℤ) (A : M k) : Prop :=
  ∀ i j, lo (P i - P j) (A i j)

private theorem graded4_mul {P : J → ℤ} {A C : M k} (hA : graded4 P A)
    (hC : graded4 P C) : graded4 P (A*C) := by
  intro i j
  rw [Matrix.mul_apply]
  apply lo_sum
  intro l _
  exact lo.mono (lo.mul (hA i l) (hC l j)) (by omega)

private theorem graded4_neg {m n : ℕ} {a : I → V}
    (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1) (hm : m ≤ n+m/2)
    {w : V} {p : ℤ} (hc : cost4 (n+(m/2:ℕ)) (m % 2:ℕ) (w 0) (w 1) p)
    {s : H k} (hs : lo (-p) s) : graded4 (wt4 m n a) (neg a w s) := by
  have dir (i j : J) (hij : site4 a i + w = site4 a j) :
      lo (wt4 m n a i - wt4 m n a j) s :=
    lo.mono hs (by have := wt4_step ha hm hc i j hij; omega)
  intro i j
  unfold neg
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  apply lo.add
  · split
    · next h => subst j; rw [sub_self]; exact lo_one
    · exact lo_zero _
  cases i with
  | inl q =>
    cases j with
    | inl d => exact lo_zero _
    | inr v =>
      dsimp only
      split
      · next hw =>
        have h := dir (.inl q) (.inr v) (by simp [site4, hw])
        exact lo.mono (lo.mul h (lo_intCast _)) (by omega)
      · exact lo_zero _
  | inr i =>
    cases j with
    | inl q =>
      dsimp only
      split
      · next hw =>
        have h := dir (.inr i) (.inl q) (by simp [site4, hw])
        exact lo.mono (lo.mul h (lo_intCast _)) (by omega)
      · exact lo_zero _
    | inr j =>
      dsimp only
      split
      · next hw =>
        have h := dir (.inr i) (.inl 0) (by simp [site4, hw.2])
        have h' := dir (.inl 0) (.inr j) (by simp [site4, hw.1])
        rw [pow_two]
        exact lo.mono (lo.mul h h') (by omega)
      · split
        · next hw =>
          apply dir
          change a i + w = a j
          rw [hw]
          abel
        · exact lo_zero _


private theorem graded4_left {a : I → V} {m n : ℕ} {r x y z : H k}
    (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (hr : r.coeff 1 ≠ 0) (hl : lo 1 r) (hc : cap m x y z n) :
    graded4 (wt4 m n a) (left a r m x y z) := by
  obtain ⟨hm, hn, hz, hx, hy⟩ := hc
  have hrx : lo (-((pole x : ℤ)-1)) (r*x) :=
    (hl.mul (lo_pole x)).mono (by omega)
  have hry : lo (-((pole y : ℤ)-1)) (r*y) :=
    (hl.mul (lo_pole y)).mono (by omega)
  unfold left
  refine graded4_mul (graded4_mul (graded4_mul (graded4_mul (graded4_mul (graded4_mul
    (graded4_mul ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact graded4_neg ha hm (p := (pole x:ℤ)-1)
      (.inl ⟨rfl, .inl ⟨rfl, by omega⟩⟩) hrx
  · exact graded4_neg ha hm (p := pole x)
      (.inl ⟨rfl, .inr (.inr (.inl ⟨rfl, by omega⟩))⟩) (lo_pole x)
  · exact graded4_neg ha hm (p := pole x)
      (.inl ⟨rfl, .inr (.inr (.inl ⟨rfl, by omega⟩))⟩) (lo_pole x)
  · exact graded4_neg ha hm (p := (pole y:ℤ)-1)
      (.inl ⟨rfl, .inr (.inl ⟨rfl, by omega⟩)⟩) hry
  · exact graded4_neg ha hm (p := (pole y:ℤ)-1)
      (.inl ⟨rfl, .inr (.inl ⟨rfl, by omega⟩)⟩) hry
  · exact graded4_neg ha hm (p := pole y)
      (.inl ⟨rfl, .inr (.inr (.inr ⟨rfl, by omega⟩))⟩) (lo_pole y)
  · split
    · next h =>
      have := hn h
      exact graded4_neg ha hm (p := 1)
        (.inl ⟨rfl, .inr (.inl ⟨rfl, by omega⟩)⟩) (lo_inv_one hr hl)
    · exact graded4_neg ha hm (p := -1)
        (.inl ⟨rfl, .inr (.inl ⟨rfl, by omega⟩)⟩) (lo_zero _)
  · exact graded4_neg ha hm (p := pole z) (.inr ⟨rfl, rfl, by omega⟩) (lo_pole z)

theorem upper {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] (a : I → V) (r : H k)
    (_hi : Function.Injective a) (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1)
    (hr : r.coeff 1 ≠ 0) (hl : lo 1 r) (m : ℕ) (x y z : H k) (_hg : good m x y z)
    (n : ℕ) : cap m x y z n → bound a r m x y z n := by
  intro hc i j
  have hL := graded4_left ha hr hl hc i j
  have hi := (wt4_bounds ha hc.1 i).1
  have hj := (wt4_bounds ha hc.1 j).2
  rw [pole_le_iff, mat, tor, Matrix.mul_diagonal]
  have htor : lo (torExp (site4 a j) m) (match j with
      | .inl _ => (1 : H k)
      | .inr v => t k ^ torExp (a v) m) := by
    cases j with
    | inl q => simpa [torExp, site4] using (lo_one (k := k))
    | inr v => exact lo_tpow k _
  exact (hL.mul htor).mono (by omega)

end F4Dist
end

namespace F4Dist

theorem equivalent {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (a : I → V) (r : H k) (hi : Function.Injective a)
    (ha : ∀ v : V, v ∈ Set.range a ↔ B v v = 1) (hr : r.coeff 1 ≠ 0)
    (hl : lo 1 r) (m : ℕ) (x y z : H k) (hg : good m x y z) :
    (∀ n, (path m x y z n ↔ bound a r m x y z n) ∧ (bound a r m x y z n ↔ cap m x y z n)) ∧
    IsLeast {n | path m x y z n} (sInf {n | cap m x y z n}) := by
  have hp := F4Dist.paths m x y z hg
  have hb (n : ℕ) : F4Dist.bound a r m x y z n ↔ F4Dist.cap m x y z n :=
    ⟨F4Dist.lower a r hi ha hr hl m x y z n, F4Dist.upper a r hi ha hr hl m x y z hg n⟩
  have hc : {n | F4Dist.cap m x y z n}.Nonempty := by
    refine ⟨m + 2 + 2 * F4Dist.pole x + 2 * F4Dist.pole y + F4Dist.pole z, ?_⟩
    change F4Dist.cap m x y z _
    unfold F4Dist.cap
    dsimp only
    omega
  refine ⟨fun n => ⟨(hp n).trans (hb n).symm, hb n⟩, (hp _).mpr (Nat.sInf_mem hc), ?_⟩
  exact fun n hn => Nat.sInf_le (s := {i | F4Dist.cap m x y z i}) ((hp n).mp hn)

end F4Dist

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.F4IntegralEndpointSphericalDistance : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let K := HahnSeries ℤ k
      let t : K := HahnSeries.single 1 1
      let pole := fun x : K =>
        sInf {n : ℕ | ∀ i : ℤ, (i < -(n : ℤ) → x.coeff i = 0)}
      let tail := fun (x : K) (n : ℕ) =>
        ∀ i : ℤ, (-(n : ℤ) ≤ i → x.coeff i = 0)
      let good := fun (m : ℕ) (x y z : K) =>
        tail x (m/2) ∧ tail y ((m+1)/2) ∧ pole y ≤ m ∧ tail z m
      let I := Fin 24
      let J := Fin 2 ⊕ I
      let V := Fin 4 → ℤ
      let B := fun x y : V =>
        2*x 0*y 0 + 2*x 1*y 1 + x 2*y 2 + x 3*y 3 -
          (2*x 0*y 1 + 2*x 1*y 2 + x 2*y 3)
      let e := fun i : Fin 2 => fun j : Fin 4 =>
        if i.val+2 = j.val then (1 : ℤ) else 0
      ∀ (a : I → V) (r : K),
        (Function.Injective a →
        (∀ v : V, (v ∈ Set.range a ↔ B v v = 1)) →
        r.coeff 1 ≠ 0 → (∀ j : ℤ, (j < 1 → r.coeff j = 0)) →
        let M := Matrix J J K
        let neg := fun (w : V) (s : K) =>
          let u := -w
          (1 : M) + Matrix.of (fun i j : J =>
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : K)
            | Sum.inl q, Sum.inr v =>
                if a v = w then s * ((∑ i, u i * e q i : ℤ) : K) else 0
            | Sum.inr v, Sum.inl q =>
                if a v = u then s * ((B u (e q) + B (e q) u : ℤ) : K) else 0
            | Sum.inr v, Sum.inr l =>
                if a l = w ∧ a v = u then s ^ 2 else
                if a v = u + a l then s else 0)
        let tor := fun m : ℕ => Matrix.diagonal (fun i : J =>
          match i with
          | Sum.inl _ => (1 : K)
          | Sum.inr v =>
            t ^ ((((m/2 : ℕ) : ℤ) - (m % 2 : ℕ)) * a v 0 + (m % 2 : ℕ) * a v 1))
        let mat : ℕ → K → K → K → M := fun m x y z =>
          neg ![1,0,0,0] (r*x) * neg ![1,2,3,1] x * neg ![1,2,2,2] x *
          neg ![1,1,2,0] (r*y) * neg ![1,1,1,1] (r*y) * neg ![1,3,4,2] y *
          neg ![1,1,2,2] (if m = 1 then r⁻¹ else 0) * neg ![2,3,4,2] z * tor m
        let step := fun (i j : ℕ) (x y z : K) =>
          let h := max i j
          let d := (i-j) + (j-i)
          let u := if d = 2 then 0 else 1
          d ≤ 2 ∧ i+j ≠ 1 ∧ 2 * pole x ≤ h+u ∧
            2 * pole y ≤ h+u+1 ∧ pole z ≤ h + (if d = 0 then 1 else 0)
        ∀ (m : ℕ) (x y z : K), (good m x y z →
          let path := fun n : ℕ =>
            ∃ (f : ℕ → ℕ) (X Y Z : ℕ → K),
              f 0 = 0 ∧ X 0 = 0 ∧ Y 0 = 0 ∧ Z 0 = 0 ∧
              f n = m ∧ X n = x ∧ Y n = y ∧ Z n = z ∧
              (∀ i, (i ≤ n → good (f i) (X i) (Y i) (Z i))) ∧
              ∀ i, (i < n → step (f i) (f (i+1))
                (X (i+1)-X i) (Y (i+1)-Y i) (Z (i+1)-Z i))
          let bound := fun n : ℕ => ∀ i j : J, pole (mat m x y z i j) ≤ n
          let cap := fun n : ℕ =>
            let h := n + m/2
            m ≤ h ∧ (m = 1 → 2 ≤ n) ∧ pole z ≤ h ∧
              2 * pole x ≤ h + m % 2 ∧ 2 * pole y ≤ h + 1 + m % 2
          (∀ n, (path n ↔ bound n) ∧ (bound n ↔ cap n)) ∧
          IsLeast {n | path n} (sInf {n | cap n})))) := by
  classical
  intro k _ _ _ K t pole tail good I J V B e a r hi ha hr hl M neg tor mat step m x y z hg path bound cap
  have hneg : neg = F4Dist.neg a := by
    funext w s
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  have htor : tor = F4Dist.tor k a := by
    funext m
    apply congrArg (Matrix.diagonal (n := J) (α := K))
    funext j
    cases j <;> rfl
  have hb : bound = F4Dist.bound a r m x y z := by
    let assemble := fun (u : V → K → M) (d : ℕ → M) =>
      u ![1,0,0,0] (r*x) * u ![1,2,3,1] x * u ![1,2,2,2] x *
      u ![1,1,2,0] (r*y) * u ![1,1,1,1] (r*y) * u ![1,3,4,2] y *
      u ![1,1,2,2] (if m = 1 then r⁻¹ else 0) * u ![2,3,4,2] z * d m
    exact congrArg (fun A : M => fun n : ℕ => ∀ i j : J, pole (A i j) ≤ n)
      (congrArg₂ assemble hneg htor)
  rw [hb]
  exact F4Dist.equivalent a r hi ha hr hl m x y z hg
