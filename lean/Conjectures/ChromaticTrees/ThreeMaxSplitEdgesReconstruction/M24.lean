import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M01
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M16
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M22
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M23
import Mathlib.Algebra.Polynomial.Bivariate

noncomputable section

-- === StanleyM3.Cross.Opening ===
section
/-! The first weight H of variation among the distinct paired remainders. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

structure Opening (a m s c k w H : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Mixed a m s c k l h u v where
  paired : Aligned k l h x y
  account' : Book a m s k l h u v (rate a k) w 1 0
  least : ∀ i j, i ≠ j → H ≤ contact k (x i) (x j)
  achieved : ∃ i j, i ≠ j ∧ H = contact k (x i) (x j)

structure Alternate (a m s c k w H : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  different : Different k x y

theorem opening (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) :
    ∃ w H, Opening a m s c k w H l h u v x y := by
  obtain ⟨w,b⟩ := q.account
  have hm := q.three
  let E := (univ : Finset (Fin m × Fin m)).filter (fun z => z.1 ≠ z.2)
  have hh (i j : Fin m) : (i,j) ∈ E ↔ i ≠ j := by simp [E]
  have he : E.Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),(hh ..).mpr (by simp)⟩
  obtain ⟨⟨i,j⟩,he',hl⟩ := exists_min_image E (fun z => contact k (x z.1) (x z.2)) he
  exact ⟨w,contact k (x i) (x j),q,p₀,b,fun u v e => hl (u,v) ((hh ..).mpr e),
    i,j,(hh ..).mp he',rfl⟩

variable (g : Opening a m s c k w H l h u v x y)
include g

theorem Opening.hpos : 0 < H := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  rw [he]
  exact contact_pos (g.paired.unique.ne hn.symm)

theorem Opening.hlt : H < k := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  rw [he]
  exact g.contact_lt (by simp [g.paired.mem_left i]) (by simp [g.paired.mem_left j])
    (g.paired.unique.ne hn.symm)

theorem Opening.left_mem (i : Fin m) : x i ∈ l+h := by simp [g.paired.mem_left i]

theorem Opening.right_mem (i : Fin m) : y i ∈ l+h := by simp [g.paired.mem_right i]

theorem Opening.left_order (i : Fin m) : (x i).order = a := g.left _ (g.paired.mem_left i)

theorem Opening.right_order (i : Fin m) : (y i).order = a := g.right _ (g.paired.mem_right i)

theorem Opening.upper_index {z : RTree} (hz : z ∈ l+h) : ∃ i, kind k z = kind k (x i) := by
  rcases Multiset.mem_add.mp hz with h|h
  · obtain ⟨i,rfl⟩ := g.paired.cover_left h
    exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := g.paired.cover_right h
  exact ⟨i,g.paired.same i⟩

theorem Opening.gamma_low (i b : Fin m) (hj : j < H) : gamma k j (x i) = gamma k j (x b) := by
  by_cases hb : b=i
  · rw [hb]
  exact agree_sub.mp (gamma_start (k:=k) (x:=x b) (y:=x i) (g.paired.unique.ne (Ne.symm hb))).1 j (hj.trans_le (g.least b i hb))

theorem Opening.gamma_varies : ¬∀ i b, gamma k H (x i) = gamma k H (x b) := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  intro hh
  have hd := gamma_ne (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hn.symm)
  rw [← he,hh j i,sub_self] at hd
  exact hd rfl

theorem Opening.initial_column : Column a k (a-k) H l h := by
  have hr := g.half
  have hk := g.positive
  refine ⟨by omega,by omega,g.hlt.le,?_⟩
  intro z hz t ht
  obtain ⟨i,hi⟩ := g.upper_index hz
  obtain ⟨b,hb⟩ := g.upper_index ht
  apply agree_sub.mp
  apply agree_zero.mpr
  intro j hj
  rw [g.slope_layer ht hz (hj.trans g.hlt),sub_eq_zero,gamma,gamma,hi,hb]
  exact g.gamma_low i b hj

theorem Opening.aw : w < a := (gap_strict g.toMixed g.paired g.account').trans g.gap_lt

theorem Opening.weights (i : Fin m) : rho (x i) (y i) + rowSum k x i = w :=
  row_sum g.toMixed g.paired g.account' i

end StanleyM3.Cross
end

-- === StanleyM3.Pairing.Supports ===
section
/-! Triangular coordinates as directional derivatives. An admissible
column lists the values of one and the same direction on all attachment
factors. Inversion of the triangular kernel is carried out recursively. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {t : Multiset RTree} {f g : RTree → R}

theorem low_layer (F : R) (hi : i ≤ L) : Low L (layer F i) := by
  apply low_degree
  rw [layer_pure]
  exact (natDegree_C_mul_X_pow_le ..).trans hi

theorem Low.sum {ι : Type} {S : Finset ι} {f : ι → R} (hf : ∀ i ∈ S, Low L (f i)) :
    Low L (∑ i ∈ S, f i) := by
  intro i hi
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => hf j hj i hi

theorem Low.neg (h : Low L A) : Low L (-A) := by
  intro i hi
  rw [map_neg,h i hi,neg_zero]

def Supports (a L e : ℕ) (t : Multiset RTree) (f : RTree → R) : Prop :=
  ∃ D, Direction a L (price a L e) D ∧ ∀ z ∈ t, D z.Q = f z

namespace Supports

theorem congr (h : Supports a L e t f) (hh : ∀ z ∈ t, f z = g z) : Supports a L e t g := by
  obtain ⟨D,hd,hf⟩ := h
  exact ⟨D,hd,fun z hz => (hf z hz).trans (hh z hz)⟩

theorem zero (a L e : ℕ) (t : Multiset RTree) : Supports a L e t (fun _ => 0) :=
  ⟨0,.zero,fun _ _ => rfl⟩

theorem plus (h : Supports a L e t f) (k : Supports a L e t g) :
    Supports a L e t (fun z => f z+g z) := by
  obtain ⟨D,hd,hf⟩ := h
  obtain ⟨E,he,hg⟩ := k
  exact ⟨D+E,hd.add he,fun z hz => by rw [LinearMap.add_apply,hf z hz,hg z hz]⟩

theorem minus (h : Supports a L e t f) (k : Supports a L e t g) :
    Supports a L e t (fun z => f z-g z) := by
  obtain ⟨D,hd,hf⟩ := h
  obtain ⟨E,he,hg⟩ := k
  exact ⟨D-E,hd.sub he,fun z hz => by rw [LinearMap.sub_apply,hf z hz,hg z hz]⟩

theorem scale (h : Supports a L e t f) (ha : Low L A) :
    Supports a L e t (fun z => A*f z) := by
  obtain ⟨D,hd,hf⟩ := h
  exact ⟨A • D,hd.scale ha,fun z hz => by rw [LinearMap.smul_apply,smul_eq_mul,hf z hz]⟩

theorem sum {ι : Type} {S : Finset ι} {f : ι → RTree → R}
    (hf : ∀ i ∈ S, Supports a L e t (f i)) :
    Supports a L e t (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero a L e t
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).plus (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end Supports

def shift (e : ℕ) : R := (p 1)^e

theorem shift_pure (e : ℕ) : Pure e (shift e) := by
  rw [Pure,shift,map_pow,wt_p,pow_one,mul_pow,map_pow]

theorem shift_ne (e : ℕ) : shift e ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem top : Direction a L (price a L e) (part a) :=
  Direction.free (by have := w.half; omega) le_rfl (by omega) w.price_a

theorem constant (ha : Low L A) : Supports a L e (l+h) (fun _ => A) :=
  ⟨A • part a,w.top.scale ha,fun z hz => by
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply,top_deriv (w.maximal z hz),mul_one]⟩

theorem free (hj : j ≤ L) (he : j < L ∨ e = 0) :
    Direction a L (price a L e) (part (a-j)) := by
  have hb := w.half
  apply Direction.free (by omega) (Nat.sub_le ..) (by omega)
  rcases hj.eq_or_lt with h|h
  · subst j; rw [price_last]; omega
  exact price_mark hb e h

theorem shift_low : Low L (shift e) := by
  apply low_degree
  rw [shift_pure]
  exact (natDegree_C_mul_X_pow_le ..).trans (w.charge.trans w.cover)

theorem last_direction : Direction a L (price a L e) (shift e • part (a-L)) := by
  have hb := w.half
  apply Direction.atom _ _ (by omega) (Nat.sub_le ..) (by omega) w.shift_low
  have hp : 1 ≤ L := w.positive.trans_le w.cover
  rw [price_last,CostLow,shift,map_pow,cost_p,price_low hb _ _ hp,pow_one,mul_pow]
  exact dvd_mul_left _ _

theorem last_column : Supports a L e (l+h) (fun z => shift e * E z L) :=
  ⟨_,w.last_direction,fun z hz => by
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply,← E_eq (w.maximal z hz)]⟩

theorem raw (hj : j ≤ L) (he : j < L ∨ e = 0) :
    Supports a L e (l+h) (fun z => E z j) :=
  ⟨_,w.free hj he,fun z hz => by rw [part_apply,← E_eq (w.maximal z hz)]⟩

/-- Eliminate the earlier columns of the common unitriangular kernel. -/
theorem coordinate (hj : j ≤ L) (he : j < L ∨ e = 0) (hu : CommonUpper (l+h) j) :
    Supports a L e (l+h) (label j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨y,hy⟩ := w.exists_left
    have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inl hy)
    have hh : Supports a L e (l+h) (fun z =>
        ∑ i ∈ Finset.range j, K y (j-i) * label i z) := by
      apply Supports.sum (f := fun i z => K y (j-i)*label i z)
      intro i hi
      have ht := Finset.mem_range.mp hi
      exact (ih i ht (by omega) (.inl (by omega)) (fun d hd => hu d (by omega))).scale
        (low_degree ((K_bound y _).trans (by omega)))
    apply ((w.raw hj he).minus hh).congr
    intro z hz
    have hs := hu.same hy' hz ((w.maximal y hy').trans (w.maximal z hz).symm)
    have hb := w.half
    have ho := w.maximal z hz
    have heq : E z j = ∑ i ∈ Finset.range (j+1), K y (j-i) * label i z := by
      rw [convolution z (by omega)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs.K_eq (Nat.sub_le j i) (by rw [w.maximal y hy']; omega)]
      rfl
    rw [heq,Finset.sum_range_succ,Nat.sub_self,K_zero,one_mul,add_sub_cancel_left]

theorem theta (he : k < L ∨ e = 0) :
    Supports a L e (l+h) (label k) :=
  w.coordinate w.cover he w.toGamma.upper

end Stage
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Pencil ===
section
/-! A single parameter records the number of chosen high marks.
Factorial multiples of its coefficients are iterated derivatives. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {D : Op} {c : ℕ → ℕ}
variable {f g f' g' : RTree → R}

def product (f : RTree → R) (l : Multiset RTree) := (l.map f).prod

def linProd (g f : RTree → R) (l : Multiset RTree) :=
  (l.map fun z => C (g z) + X*C (f z)).prod

def pencil (f : RTree → R) (l : Multiset RTree) := linProd Q f l

theorem lin_congr (hg : ∀ x ∈ l, g x = g' x) (hf : ∀ x ∈ l, f x = f' x) :
    linProd g f l = linProd g' f' l := by
  unfold linProd
  congr 1
  exact Multiset.map_congr rfl fun x hx => by rw [hf x hx,hg x hx]

theorem lin_cons (g f : RTree → R) (x : RTree) (l : Multiset RTree) :
    linProd g f (x ::ₘ l) = (C (g x)+X*C (f x)) * linProd g f l := by simp [linProd]

theorem lin_coeff (g f : RTree → R) (x : RTree) (l : Multiset RTree) (i : ℕ) :
    (linProd g f (x ::ₘ l)).coeff (i+1) =
      g x * (linProd g f l).coeff (i+1) + f x * (linProd g f l).coeff i := by
  rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul]

theorem lin_zero (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).coeff 0 = product g l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul_zero,add_zero,ih]
    simp [product]

theorem lin_eval (g f : RTree → R) (l : Multiset RTree) (z : R) :
    (linProd g f l).eval z = product (fun x => g x+z*f x) l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [lin_cons,eval_mul,eval_add,eval_mul,eval_X,eval_C,eval_C,ih]
    simp [product]

theorem lin_degree (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons x l ih =>
    rw [lin_cons,Multiset.card_cons,Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_add_le_of_degree_le (by simp)
        (natDegree_mul_le.trans (by simp))) ih)

theorem lin_top (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).coeff l.card = product f l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [Multiset.card_cons,lin_coeff,coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (lin_degree g f l)),ih,mul_zero,zero_add]
    simp [product]

theorem Direction.iter_affine (hd : Direction a L c D) (hb : Low L B)
    (he : D F = B) (G : R) (j : ℕ) :
    (D^j) (F*G) = F*(D^j) G + j • (B*(D^(j-1)) G) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,hd.leibniz,hd.leibniz,
      he,hd.kill hb,zero_mul,zero_add,Nat.add_sub_cancel,mul_apply_eq_comp]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      rw [Nat.add_sub_cancel,← mul_apply_eq_comp D (D^j),← pow_succ']
      simp only [nsmul_eq_mul,Nat.cast_succ]
      ring

theorem Direction.iter_one (hd : Direction a L c D) (i : ℕ) : (D^(i+1)) 1 = 0 := by
  rw [pow_succ,mul_apply_eq_comp,hd.kill (low_degree (by simp)),map_zero]

theorem pencil_coeff (hd : Direction a L c D) (ha : ∀ z ∈ l, z.order = a)
    (hf : ∀ z ∈ l, D z.Q = f z) (i : ℕ) :
    (D^i) (forest l) = i.factorial • (pencil f l).coeff i := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp [pencil,linProd]
    | succ i =>
      rw [forest_zero,hd.iter_one,pencil,linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one]
      simp
  | @cons x l ih =>
    have hm := Multiset.mem_cons_self x l
    have hb := hd.affine ((bounds x).1.trans_eq (ha x hm))
    rw [hf x hm] at hb
    have hl := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
    cases i with
    | zero => rw [pencil,lin_zero]; simp [product,forest]
    | succ i =>
      rw [forest_cons,hd.iter_affine hb (hf x hm),Nat.add_sub_cancel,hl,hl]
      unfold pencil
      rw [lin_coeff,Nat.factorial_succ]
      simp only [nsmul_eq_mul,Nat.cast_mul]
      ring

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Coefficients ===
section
/-! Extract weight coefficientwise in a marking parameter. Rational
values suffice to identify the resulting polynomial. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {P Q : R[X]}

abbrev scalar (z : ℚ) : R := MvPolynomial.C z

theorem pure_scalar (z : ℚ) : Pure 0 (scalar z) := by
  simp [Pure,scalar,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]

theorem pure_mul {A B : R} (ha : Pure i A) (hb : Pure j B) : Pure (i+j) (A*B) := by
  rw [Pure,map_mul,ha,hb,map_mul,pow_add,mul_mul_mul_comm]

theorem pure_pow {A : R} (ha : Pure i A) (n : ℕ) : Pure (i*n) (A^n) := by
  rw [Pure,map_pow,ha,mul_pow,map_pow,pow_mul]

theorem layer_zero_mul (ha : Pure 0 A) (F : R) (i : ℕ) :
    layer (A*F) i = A * layer F i := by
  rw [layer,map_mul,ha,pow_zero,mul_one,coeff_C_mul]; rfl

theorem layer_mul_zero (ha : Pure 0 A) (F : R) (i : ℕ) :
    layer (F*A) i = layer F i * A := by
  rw [mul_comm,layer_zero_mul ha,mul_comm]

theorem layer_sum {ι : Type} (s : Finset ι) (f : ι → R) (i : ℕ) :
    layer (∑ j ∈ s, f j) i = ∑ j ∈ s, layer (f j) i := by
  simp only [layer,map_sum,finsetSum_coeff]

theorem layer_pure_eq (h : Pure i F) : layer F i = F := by
  rw [layer,h,coeff_C_mul_X_pow,ite_eq_left rfl]

def focus (i : ℕ) (P : R[X]) : R[X] :=
  P.sum fun j c => monomial j (layer c i)

theorem focus_add (i : ℕ) (P Q : R[X]) : focus i (P+Q) = focus i P + focus i Q := by
  exact sum_add_index _ _ _ (by simp [layer]) (by simp [Connected.layer_add])

theorem focus_monomial (i j : ℕ) (c : R) :
    focus i (monomial j c) = monomial j (layer c i) := by
  rw [focus,sum_monomial_index _ _ (by simp [layer])]

theorem focus_coeff (P : R[X]) (i j : ℕ) : (focus i P).coeff j = layer (P.coeff j) i := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [focus_add,coeff_add,coeff_add,Connected.layer_add,h,k]
  | monomial n a =>
    rw [focus_monomial,coeff_monomial_apply,coeff_monomial_apply]
    split <;> simp [layer]

theorem focus_eval (P : R[X]) (i : ℕ) (ha : Pure 0 A) :
    (focus i P).eval A = layer (P.eval A) i := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [focus_add,eval_add,eval_add,Connected.layer_add,h,k]
  | monomial n a =>
    have ha' := pure_pow ha n
    rw [zero_mul] at ha'
    rw [focus_monomial,eval_monomial,eval_monomial,layer_mul_zero ha']

theorem scalar_ext (h : ∀ z : ℚ, P.eval (scalar z) = Q.eval (scalar z)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (show Function.Injective scalar from MvPolynomial.C_injective _ _))
  rintro _ ⟨z,rfl⟩
  exact h z

theorem agree_coeff (h : ∀ z : ℚ, Agree n (P.eval (scalar z)) (Q.eval (scalar z))) (j : ℕ) :
    Agree n (P.coeff j) (Q.coeff j) := by
  intro i hi
  have he : focus i P = focus i Q := scalar_ext (fun z => by
    rw [focus_eval P i (pure_scalar z),focus_eval Q i (pure_scalar z),h z i hi])
  rw [← focus_coeff,← focus_coeff,he]

theorem focus_eval_add (P Q : R[X]) (i : ℕ) (h : ∀ z : ℚ,
    layer (P.eval (scalar z)) i = Q.eval (scalar z)) : focus i P = Q := by
  apply scalar_ext
  intro z
  rw [focus_eval _ _ (pure_scalar z),h]

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Projection ===
section
/-! The pencil retains the entire free-cost pref. At weight mk only
the two highest powers, m-1 and m, can contribute. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {c : ℕ → ℕ} {D : Op} {f g : RTree → R}

def bigDelta (l h : Multiset RTree) := forest l-forest h

def panel (l h : Multiset RTree) (f : RTree → R) (j : ℕ) :=
  (pencil f l-pencil f h).coeff j

def T (n j : ℕ) (l h : Multiset RTree) (f : RTree → R) := layer (panel l h f j) n

theorem Direction.cost_pow (hd : Direction a L c D) (hf : CostLow c n F) (j : ℕ) :
    CostLow c n ((D^j) F) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_apply_eq_comp]; exact hd.cost ih

theorem Direction.original_pow (hd : Direction a L c D) (hf : Agree (j*a+n) F 0) :
    Agree n ((D^j) F) 0 := by
  induction j generalizing n with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    apply hd.original
    rw [Nat.succ_mul,add_assoc] at hf
    exact ih hf

theorem pencil_difference (p : Pair a m s l h u u) (hd : Direction a L c D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (j : ℕ) :
    (D^j) (bigDelta l h) = j.factorial • panel l h f j := by
  rw [bigDelta,map_sub,pencil_coeff hd p.left
    (f := f) (fun x hx => hf x (Multiset.mem_add.mpr (.inl hx))),
    pencil_coeff hd p.right (f := f) (fun x hx => hf x (Multiset.mem_add.mpr (.inr hx))),
    panel,coeff_sub,smul_sub]

theorem remove_factorial (hn : Agree n (j.factorial • F) 0) : Agree n F 0 := by
  apply Agree.cancel_smul (Nat.factorial_ne_zero j)
  rwa [smul_zero]

theorem panel_top (p : Pair a m s l h u u) (f : RTree → R) :
    panel l h f m = product f l - product f h := by
  rw [panel,coeff_sub,pencil,pencil,← p.lenL,lin_top,p.lenL,← p.lenR,lin_top]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem low (hf : Supports a L e (l+h) f) (j : ℕ) :
    Agree (m*k) (panel l h f j) 0 := by
  obtain ⟨D,hd,hf⟩ := hf
  have hh := (hd.cost_pow w.precision j).original w.price_le
  rw [← bigDelta,pencil_difference w.toPair hd hf] at hh
  exact remove_factorial hh

theorem weight_low (hf : Supports a L e (l+h) f) (hi : j*a+i ≤ (m-1)*a+s) :
    layer (panel l h f j) i = 0 := by
  obtain ⟨D,hd,hf⟩ := hf
  have hh : Agree (j*a+(i+1)) (bigDelta l h) 0 :=
    (agree_sub.mpr w.original).mono (by omega)
  have hh' := hd.original_pow hh
  rw [pencil_difference w.toPair hd hf] at hh'
  exact layers_agree (remove_factorial hh') (Nat.lt_succ_self _)

theorem lower_zero (hf : Supports a L e (l+h) f) (hj : j < m-1) :
    T (m*k) j l h f = 0 := by
  have hm := Nat.mul_le_mul_right a hj
  rw [Nat.succ_mul] at hm
  exact w.weight_low hf (by have := w.narrow; omega)

theorem prod_agree (hf : Supports a L e (l+h) f) :
    Agree (m*k) (product f l) (product f h) := by
  have h := w.low hf m
  rwa [panel_top w.toPair,agree_sub] at h

theorem sel_agree (hf : Supports a L e (l+h) f) (j : ℕ) :
    Agree (m*k) (sel f l j) (sel f h j) := by
  have h1 := w.constant (low_degree (F := 1) (by simp))
  have h := agree_coeff (P := linProd (fun _ => 1) f l)
    (Q := linProd (fun _ => 1) f h) (n := m*k) (fun z => by
      rw [lin_eval,lin_eval]
      exact w.prod_agree (h1.plus (hf.scale (low_const _ z)))) j
  simpa only [linProd,map_one,sel] using h

theorem mixed_agree (hg : Supports a L e (l+h) g) (hf : Supports a L e (l+h) f)
    (j : ℕ) : Agree (m*k) ((linProd g f l).coeff j) ((linProd g f h).coeff j) := by
  apply agree_coeff
  intro z
  rw [lin_eval,lin_eval]
  exact w.prod_agree (hg.plus (hf.scale (low_const _ z)))

end Stage
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Newton ===
section
/-! Newton identities in the truncated weight ring. We use one arbitrary
direction at a time, and then polarize the resulting power identities. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ} {f g : RTree → R} {S : Type} [CommRing S]

theorem lin_reverse (g f : RTree → R) (l : Multiset RTree) :
    reflect l.card (linProd g f l) = linProd f g l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,reflect_one]
  | cons x l ih =>
    have hd : (C (g x)+X*C (f x)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
    rw [Multiset.card_cons,Nat.add_comm,lin_cons,lin_cons,
      reflect_mul _ _ hd (lin_degree g f l),ih,reflect_add]
    have he (A : R) : reflect 1 (C A) = X * C A := by
      rw [reflect_C,pow_one,mul_comm]
    have hf : reflect 1 (X*C (f x)) = C (f x) := by
      rw [mul_comm,← pow_one (X:R[X]),reflect_C_mul_X_pow,revAt_le le_rfl]
      simp
    rw [he,hf,add_comm]

theorem lin_sel (f : RTree → R) (l : Multiset RTree) (hj : j ≤ l.card) :
    (linProd f (fun _ => 1) l).coeff j = sel f l (l.card-j) := by
  rw [← lin_reverse,coeff_reflect,revAt_le hj]
  simp only [sel,linProd,map_one]

theorem elem_sel (π : R →+* S) {xs : Fin m → RTree} (hx : univ.val.map xs = l)
    (f : RTree → R) (hj : j ≤ m) :
    Moments.elem (fun i => π (f (xs i))) j = π (sel f l j) := by
  have hc : l.card = m := by rw [← hx,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have ht : m-j ≤ l.card := by omega
  have he := Multiset.prod_X_add_C_coeff' l (fun z => π (f z)) ht
  rw [hc,Nat.sub_sub_self hj] at he
  have hmap : (linProd f (fun _ => 1) l).map π =
      (l.map fun z => X + C (π (f z))).prod := by
    simp only [linProd,Polynomial.map_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,map_one,mul_one, add_comm]
  rw [← hmap,coeff_map,lin_sel f _ ht,hc,Nat.sub_sub_self hj] at he
  rw [he,← hx,Multiset.map_map]
  rfl

theorem newton_match (π : R →+* S) (p : Pair a m s l h u u)
    (he : ∀ j ≤ n, j ≤ m → π (sel f l j) = π (sel f h j)) :
    Match l h (fun x => π (f x)^n) := by
  obtain ⟨xs,hx⟩ := listing l p.lenL
  obtain ⟨ys,hy⟩ := listing h p.lenR
  rw [Match,list_sum hx,list_sum hy]
  apply Moments.power_of_elem (x := fun i => π (f (xs i))) (y := fun i => π (f (ys i)))
  intro j hj
  by_cases hm : j ≤ m
  · rw [elem_sel π hx f hm,elem_sel π hy f hm,he j hj hm]
  rw [Moments.elem_vanish _ (by simp; omega),Moments.elem_vanish _ (by simp; omega)]

theorem Stage.powers (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) (n : ℕ) :
    Agree (m*k) (l.map fun x => f x^n).sum (h.map fun x => f x^n).sum := by
  have he := newton_match (S := Jet (m*k)) (jet (m*k)).toRingHom w.toPair (f := f) (n := n)
    (fun j _ _ => jet_eq.mpr (w.sel_agree hf j))
  rw [← jet_eq,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_pow]
  exact he

theorem Gamma.theta (g : Gamma a m s k l h u) : Supports a k 0 (l+h) (label k) :=
  (g.stage le_rfl g.short g.upper).theta (.inr rfl)

theorem Gamma.sel (g : Gamma a m s k l h u) (hj : j < m) :
    M3.sel (label k) l j = M3.sel (label k) h j := by
  have ht (z : RTree) : (wt (label k z)).natDegree ≤ k := by
    rw [label,layer_pure]; exact natDegree_C_mul_X_pow_le ..
  have hh := Nat.mul_lt_mul_of_pos_right hj g.positive
  exact ((g.stage le_rfl g.short g.upper).sel_agree g.theta j).eq_of_bound
    ((sel_bound (f := label k) (fun z _ => ht z) j).trans_lt hh)
    ((sel_bound (f := label k) (fun z _ => ht z) j).trans_lt hh)

theorem Gamma.powers (g : Gamma a m s k l h u) (hj : j < m) :
    Match l h (fun x => label k x^j) := by
  exact newton_match (RingHom.id R) g.toPair (f := label k) (n := j)
    (fun _ hi _ => g.sel (hi.trans_lt hj))

end StanleyM3.Pairing
end

-- === StanleyM3.Cross.SlopeTop ===
section
/-! Reading the top polynomial in the two marks from the low lift. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

theorem first_cost_layer {D : ℕ → ℕ} (hd : ∀ i, D i ≤ i) (hf : Pairing.CostLow D w F) :
    layer (part D w F) w = layer F w := by
  rw [part,(cost_graded D).comm]
  have ht : ∀ i < w, (cost D (layer F w)).coeff i = 0 := fun i hi => by
    rw [← (cost_graded D).comm,X_pow_dvd_iff.mp hf i hi]
    simp [layer]
  have hm := Pairing.cost_degree hd F w
  have he := Pairing.cost_eval D (layer F w)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hm),sum_eq_single_of_mem w
    (mem_range.mpr (Nat.lt_succ_self _)),one_pow,mul_one] at he
  · exact he
  intro j hj hne
  rw [ht j (by have := mem_range.mp hj;omega),zero_mul]

theorem top_slice (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (j t : ℕ) :
    layer (mix a (a-k) j t (headTerm a k w l h)) w =
      layer (mix a (a-k) j t (core l h)) w := by
  have hp : 0 < a-k := by have := q.half;omega
  have hc := cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl j) hp (Nat.sub_le _ _) t
  rw [headTerm,mix,pd_part b.free.x,pd_part b.free.z,part,rate_price hc]
  apply first_cost_layer (price_le (Nat.zero_le _))
  rw [Pairing.CostLow,← rate_price hc]
  exact zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big _) _

theorem pd_killed (hf : pderiv a F = 0) (hn : 0 < n) : pd a n F = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change pd a n (pderiv a F) = 0
  rw [hf,pd_zero_poly]

theorem mix_monomial (hA : pderiv a A = 0) (hz : pderiv r A = 0) (hr : r ≠ a)
    (hm : j+t=m) (hm₀ : 0 < m) :
    mix a r j t (-(A*p r^(m-1)*p a)) =
      (j.factorial*t.factorial) • (if j=1 then -A else 0) := by
  have hp (n : ℕ) : pderiv a (p r^n) = 0 := by
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_of_ne hr,mul_zero]
  have he : pderiv a (-(A*p r^(m-1)*p a)) = -A*p r^(m-1) := by
    rw [map_neg,pderiv_mul,pderiv_mul,hp,hA,p,pderiv_X_self]
    simp
  cases j with
  | zero =>
    rw [mix,pd_zero,ite_eq_right (by decide : 0 ≠ 1),smul_zero,
      show -(A*p r^(m-1)*p a) = (-A*p a)*p r^(m-1) by ring,
      pd_const_mul (show pderiv r (-A*p a) = 0 by
        rw [pderiv_mul,map_neg,hz,p,pderiv_X_of_ne hr.symm];simp),
      show pd r t (p r^(m-1)) = 0 by
        rw [show t=m-1+1 by omega,pd_higher],mul_zero]
  | succ j =>
    rw [mix,show pd a (j+1) (-(A*p r^(m-1)*p a)) =
      pd a j (pderiv a (-(A*p r^(m-1)*p a))) from rfl,he]
    cases j with
    | zero =>
      rw [pd_zero,ite_eq_left rfl,pd_const_mul (show pderiv r (-A) = 0 by simp [hz]),
        show m-1=t by omega,pd_pow]
      simp [nsmul_eq_mul,mul_comm]
    | succ j =>
      rw [pd_killed (show pderiv a (-A*p r^(m-1)) = 0 by rw [pderiv_mul,map_neg,hA,hp];simp)
        (by omega),pd_zero_poly,ite_eq_right (by omega),smul_zero]

def Epoly (a k : ℕ) (l h : Multiset RTree) :=
  Pairing.linProd (slope (a-k)) (fun _ => 1) l -
  Pairing.linProd (slope (a-k)) (fun _ => 1) h

theorem derivative_top (q : Mixed a m s c k l h u v) (hm : j+t=m) :
    mix a (a-k) j t (core l h) = (j.factorial*t.factorial) • (Epoly a k l h).coeff j := by
  have hh : a < 2*(a-k) := by have := q.half;omega
  rw [core,mix_sub,mix_top q.left hh (hm.trans q.lenL.symm),mix_top q.right hh (hm.trans q.lenR.symm),
    Epoly,coeff_sub,Pairing.lin_sel _ _ (show j ≤ l.card by rw [q.lenL];omega),
    Pairing.lin_sel _ _ (show j ≤ h.card by rw [q.lenR];omega),
    q.lenL,q.lenR,show m-j=t by omega,smul_sub]

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.head (i : Fin m) :
    headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1)*p a) :=
  (different_window z.toMixed z.paired z.account' z.different).2 i

theorem Alternate.element (i : Fin m) (j : ℕ) :
    Agree w ((Epoly a k l h).coeff j) 0 ∧
      layer ((Epoly a k l h).coeff j) w = if j=1 then -rowLead k x y i else 0 := by
  by_cases hj : m < j
  · have hd : (Epoly a k l h).natDegree ≤ m :=
      (natDegree_sub_le ..).trans (max_le ((Pairing.lin_degree ..).trans_eq z.lenL)
        ((Pairing.lin_degree ..).trans_eq z.lenR))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),
      ite_eq_right (by have := z.three;omega)]
    exact ⟨Agree.refl _ _,by simp [layer]⟩
  have hm : j+(m-j)=m := by omega
  have hv := precision z.toMixed z.account' j (m-j)
  rw [derivative_top z.toMixed hm] at hv
  have hn := mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (m-j))
  refine ⟨Agree.cancel_smul hn (by rw [smul_zero];exact hv),?_⟩
  have he := top_slice z.toMixed z.account' j (m-j)
  have hp := lead_pure z.toMixed z.paired z.account' i
  rw [z.head i,mix_monomial (pure_fixed hp z.aw) (lead_pd z.toMixed z.paired i)
    (by have := z.positive;have := z.half;omega) hm (by have := z.three;omega),
    derivative_top z.toMixed hm,layer_smul,layer_smul,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [← mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) he]
  split
  · rw [layer,map_neg,coeff_neg]
    exact congrArg Neg.neg (layer_self hp)
  simp [layer]

end StanleyM3.Cross
end

-- === StanleyM3.Pairing.Labels ===
section
/-! The first label comparison. Leading label products differ only in
their constant term. If the multisets differ then the signed product
is nonzero, all cross orders equal k, and their sum is mk. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

def bracket {S : Type*} [AddCommGroup S] (l h : Multiset RTree) (f : RTree → S) :=
  (l.map f).sum - (h.map f).sum

def labelDelta (k : ℕ) (l h : Multiset RTree) :=
  product (label k) l - product (label k) h

theorem Gamma.label_poly (g : Gamma a m s k l h u) :
    linProd (label k) (fun _ => 1) l - linProd (label k) (fun _ => 1) h =
      C (labelDelta k l h) := by
  ext i : 2
  rw [coeff_sub]
  by_cases hi : i = 0
  · rw [hi,lin_zero,lin_zero,coeff_C_zero]
    rfl
  rw [coeff_C,ite_eq_right hi]
  by_cases hm : i ≤ m
  · rw [lin_sel _ _ (hm.trans_eq g.lenL.symm),lin_sel _ _ (hm.trans_eq g.lenR.symm),
      g.lenL,g.lenR,g.sel (by omega),sub_self]
  rw [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [g.lenL];omega)),
    coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [g.lenR];omega)),sub_self]

theorem lin_roots (f : RTree → R) (l : Multiset RTree) :
    (linProd f (fun _ => 1) l).roots = (l.map f).map Neg.neg := by
  rw [← roots_multiset_prod_X_sub_C ((l.map f).map Neg.neg)]
  simp only [linProd,Multiset.map_map,Function.comp_def,map_neg,sub_neg_eq_add,
    map_one,mul_one,add_comm]

theorem Gamma.last_power (g : Gamma a m s k l h u) :
    bracket l h (fun z => label k z ^ m) = (-1)^(m+1)*(m:R)*labelDelta k l h := by
  obtain ⟨xs,hx⟩ := listing l g.lenL
  obtain ⟨ys,hy⟩ := listing h g.lenR
  let Xs := fun i => label k (xs i)
  let Ys := fun i => label k (ys i)
  have hm : 0 < m := by have := g.three; omega
  have hh : ∀ j < m, Moments.elem Xs j = Moments.elem Ys j := by
    intro j hj
    exact (elem_sel (RingHom.id R) hx (label k) hj.le).trans
      ((congrArg (RingHom.id R) (g.sel hj)).trans
        (elem_sel (RingHom.id R) hy (label k) hj.le).symm)
  have hp : ∀ j < m, Moments.power Xs j = Moments.power Ys j :=
    fun j hj => Moments.power_of_elem (fun i hi => hh i (hi.trans_lt hj))
  have he : labelDelta k l h = Moments.elem Xs m - Moments.elem Ys m := by
    rw [labelDelta,product,product,list_prod hx,list_prod hy,elem_prod,elem_prod]
  rw [bracket,list_sum hx,list_sum hy,he]
  change Moments.power Xs m - Moments.power Ys m = _
  rw [Moments.newton_power Xs hm,Moments.newton_power Ys hm,mul_sub]
  have eq := fun a (ha : a ∈ (antidiagonal m).filter
    (fun a => a.1 ∈ Set.Ioo (0:ℕ) m)) =>
      show (-1:R)^a.1 * Moments.elem Xs a.1 * Moments.power Xs a.2 =
        (-1:R)^a.1 * Moments.elem Ys a.1 * Moments.power Ys a.2 from by
        obtain ⟨ha,hb⟩ := mem_filter.mp ha
        have := mem_antidiagonal.mp ha
        obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hb
        rw [hh _ h₂,hp _ (by omega)]
  rw [Finset.sum_congr rfl eq,sub_sub_sub_cancel_right]

structure Unmatched (a m s k : ℕ) (l h u : Multiset RTree) : Prop extends Gamma a m s k l h u where
  mismatch : l.map (label k) ≠ h.map (label k)

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem nonzero : labelDelta k l h ≠ 0 := by
  intro he
  have h := w.label_poly
  rw [he,map_zero,sub_eq_zero] at h
  have hh := congrArg Polynomial.roots h
  rw [lin_roots,lin_roots] at hh
  apply w.mismatch
  simpa only [Multiset.map_map,Function.comp_def,neg_neg,Multiset.map_id'] using
    congrArg (Multiset.map Neg.neg) hh

theorem disjoint (hx : x ∈ l) (hy : y ∈ h) : label k x ≠ label k y := by
  intro he
  have h := congrArg (eval (-label k x)) w.label_poly
  rw [eval_sub,eval_C,lin_eval,lin_eval] at h
  have hz (t : Multiset RTree) (z : RTree) (hm : z ∈ t) (he : label k x = label k z) :
      product (fun y => label k y + -label k x * 1) t = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hm,by rw [he,mul_one,add_neg_cancel]⟩)
  rw [hz _ _ hx rfl,hz _ _ hy he,sub_zero] at h
  exact w.nonzero h.symm

theorem row (hx : x ∈ l) (hy : y ∈ h) : rho x y = k :=
  w.labels_ne hx hy (w.disjoint hx hy)

theorem gap_eq : gap l h u u = m*k := by
  obtain ⟨x,hx⟩ := w.exists_left
  rw [← w.row_sum hx,show h.map (rho x) = h.map (fun _ => k) from
    Multiset.map_congr rfl fun _ hy => w.row hx hy]
  simp [w.lenR]

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Disjoint.Precision ===
section
/-! Cost precision for a graded deformation and its monic part.
The comparison includes both smaller products, even when they differ. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
open HighCol (scaled factors cross)
open Moments (rootsPoly)
variable {a m s n k j : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {φ : R →ₐ[ℚ] R[X]} {f : RTree → R[X]}

def Precision (f : RTree → R[X]) (l h : Multiset RTree) (n : ℕ) : Prop :=
  ∀ i, X^n ∣ (factors f l - factors f h).coeff i

theorem graded_product {t : Multiset RTree} {g : RTree → R}
    (he : ∀ y ∈ t, X^k ∣ φ (g y)) : X^(t.card*k) ∣ φ (t.map g).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,pow_add,Multiset.map_cons,
      Multiset.prod_cons,map_mul]
    exact mul_dvd_mul (he y (by simp)) (ih fun z hz => he z (by simp [hz]))

theorem graded_dvd (p : Pair a m s l h u v) (hφ : Graded φ)
    (hx : x ∈ l) (hc : ∀ y ∈ h, X^k ∣ φ (tailQ y-tailQ x)) :
    ∀ i, X^(m*k) ∣ (transformed a l h u v φ).coeff i := by
  have hz : layer ((φ (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [hφ.comm,show layer (-tailQ x) 0 = -layer (tailQ x) 0 by simp [layer],
      tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_neg,map_one,coeff_neg,coeff_one,
      ite_eq_left rfl,neg_ne_zero]; exact one_ne_zero
  apply p.eval_dvd hφ hz
  rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hx (p.left x hx),
    zero_mul,zero_sub,map_mul,other_product p.right,map_neg φ,map_mul φ,← p.lenR]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (graded_product (g := fun y => tailQ y-tailQ x) hc) _)

theorem remove_minor (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^n ∣ (transformed a l h u v φ).coeff i) : Precision (scaled φ) l h n := by
  have hh := hd m
  rw [transformed_coeff,p.col_top,map_sub] at hh
  intro i
  apply cancel_cost (HighCol.small_unit hφ u)
  have he := hd i
  rw [HighCol.transformed_difference p,HighCol.difference,coeff_sub,coeff_mul_C,coeff_mul_C] at he
  rw [coeff_sub,sub_mul,show ∀ A B D E : R[X], A*D-B*D = (A*D-B*E) - B*(D-E)
    from fun _ _ _ _ => by ring]
  exact dvd_sub he (dvd_mul_of_dvd_right hh _)

theorem graded_precision (p : Pair a m s l h u v) (hφ : Graded φ)
    (hx : x ∈ l) (hc : ∀ y ∈ h, X^k ∣ φ (tailQ y-tailQ x)) :
    Precision (scaled φ) l h (m*k) := remove_minor p hφ (graded_dvd p hφ hx hc)

theorem translated_roots {S : Type} [CommRing S] (π : R[X] →+* S)
    (f : RTree → R[X]) (B : R[X]) {x : Fin m → RTree} (hx : univ.val.map x = l) :
    ((factors f l).map π).comp (X-C (π B)) =
    rootsPoly (fun i => π (B-f (x i))) := by
  rw [HighCol.factors,list_prod hx,Polynomial.map_prod,Polynomial.prod_comp]
  change _ = ∏ i, (X-C (π (B-f (x i))))
  refine prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp,map_sub,map_sub]
  ring

theorem translated_power {S : Type} [CommRing S] (π : R[X] →+* S)
    (hl : l.card = m) (hh : h.card = m)
    (hd : ∀ i, π ((factors f l - factors f h).coeff i) = 0)
    (B : R[X]) (hj : j < m) : π (bracket l h (fun x => (f x-B)^j)) = 0 := by
  have hp : (factors f l).map π = (factors f h).map π := by
    ext i
    rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,← coeff_sub,hd]
  obtain ⟨xs,hx⟩ := listing l hl
  obtain ⟨ys,hy⟩ := listing h hh
  have he := congrArg (fun F => Polynomial.comp F (X-C (π B))) hp
  change ((_ : R[X][X]).map π).comp _ = _ at he
  have he' := (translated_roots π f B hx).symm.trans (he.trans (translated_roots π f B hy))
  have hq := Moments.powers_of_constant (a := 0) (by rw [he',sub_self,map_zero] :
    rootsPoly (fun i => π (B-f (xs i))) - rootsPoly (fun i => π (B-f (ys i))) = C 0) hj
  have ht : π (bracket l h (fun x => (f x-B)^j)) = 0 := by
    have hc (x : RTree) : π ((f x-B)^j) = (-1)^j * π (B-f x)^j := by
      rw [map_pow,← mul_pow]
      congr 1
      rw [map_sub,map_sub]
      ring
    rw [bracket,list_sum hx,list_sum hy,map_sub,map_sum,map_sum]
    simp only [hc,← mul_sum]
    unfold Moments.power at hq
    rw [hq,sub_self]
  exact ht

theorem Precision.power (hd : Precision f l h n) (hl : l.card = m) (hh : h.card = m)
    (B : R[X]) (hj : j < m) : X^n ∣ bracket l h (fun x => (f x-B)^j) := by
  let π := Ideal.Quotient.mk (truncation n)
  have hp (i) : π ((factors f l - factors f h).coeff i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i))
  have ht := translated_power (f := f) (S := Jet n) π hl hh hp B hj
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)


section Bracket
variable {K S : Type} [CommRing K] [CommRing S] {f g : RTree → K}

theorem bracket_eq (he : ∀ x ∈ l+h, f x = g x) : bracket l h f = bracket l h g := by
  have hh (t : Multiset RTree) (ht : ∀ x ∈ t, x ∈ l+h) : t.map f = t.map g :=
    Multiset.map_congr rfl fun x hx => he _ (ht x hx)
  rw [Pairing.bracket,Pairing.bracket,hh l (by intro x hx; simp [hx]),hh h (by intro x hx; simp [hx])]

theorem bracket_mul (l h : Multiset RTree) (c : K) (f : RTree → K) :
    bracket l h (fun x => c * f x) = c * bracket l h f := by
  have hh (t : Multiset RTree) : (t.map (fun x => c * f x)).sum = c * (t.map f).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [ih,mul_add]
  rw [bracket,bracket,hh,hh,mul_sub]

theorem bracket_map (l h : Multiset RTree) (π : K →+* S) (f : RTree → K) :
    π (bracket l h f) = bracket l h (fun x => π (f x)) := by
  simp only [bracket,map_sub,map_multiset_sum,Multiset.map_map,Function.comp_def]

end Bracket

theorem Precision.normalized (hd : Precision f l h (m*k)) (hl : l.card = m) (hh : h.card = m)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, f x = B + X^k * G x)
    (hj : j < m) : X^k ∣ bracket l h (fun x => (G x)^j) := by
  have hq := hd.power hl hh B hj
  have he' (x) (hx : x ∈ l+h) : (f x-B)^j = X^(j*k)*(G x)^j := by
    rw [he _ hx,add_sub_cancel_left,mul_pow,← pow_mul,mul_comm k]
  rw [bracket_eq he',bracket_mul] at hq
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← coeff_X_pow_mul _ (j*k)]
  exact X_pow_dvd_iff.mp hq _ (lt_of_lt_of_le (by omega : i+j*k < j*k+k)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hj))

theorem normalized_power (p : Pair a m s l h u v) (hφ : Graded φ)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, φ (tailQ x) = B + X^k * G x)
    (hj : j < m) : X^k ∣ bracket l h (fun x => (G x)^j) := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hh (y) (hy : y ∈ h) : X^k ∣ φ (tailQ y-tailQ x) := by
    rw [map_sub,he y (by simp [hy]),he x (by simp [hx]),add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_right _ _
  exact (graded_precision p hφ hx hh).normalized p.lenL p.lenR he hj


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Polarize ===
section
/-! Polarization in independent increments. Each direction may include
a nonzero constant multiplier, which disappears by coefficientwise
cancellation after the first derivative. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open Pairing (bracket)
open scoped Polynomial.Bivariate
variable {l h : Multiset RTree} {n k j m : ℕ}
variable {K : Type} [CommRing K]

theorem switched_coeff (F : K[X][Y]) (j i : ℕ) :
    ((Bivariate.swap F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hP,hQ]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split <;> simp_all

theorem switched_eval (F : K[X][Y]) (z : K) (j : ℕ) :
    ((Bivariate.swap F).coeff j).eval z = (F.eval (C z)).coeff j := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,eval_add,hP,hQ,eval_add,coeff_add]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,eval_mul,eval_C,eval_pow,eval_X,
      eval_monomial,← map_pow,coeff_mul_C]

theorem bracket_coeff (l h : Multiset RTree) (F : RTree → K[X]) (j : ℕ) :
    (bracket l h F).coeff j = bracket l h (fun x => (F x).coeff j) := by
  have he (t : Multiset RTree) : (t.map F).sum.coeff j =
      (t.map (fun x => (F x).coeff j)).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => rw [Multiset.map_cons,Multiset.sum_cons,coeff_add,ih,Multiset.map_cons,
        Multiset.sum_cons]
  rw [bracket,coeff_sub,he,he]
  rfl

theorem linear_coeff (A B : K) (n : ℕ) :
    ((C A + C B * X)^(n+1)).coeff 1 = ((n+1:ℕ):K) * B * A^n := by
  have he := coeff_derivative ((C A + C B * X)^(n+1)) 0
  rw [derivative_pow_succ,derivative_add,derivative_C,derivative_C_mul,derivative_X,
    coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_C,eval_pow,eval_add,eval_C,eval_mul,
    eval_C,eval_X,zero_add,mul_one,eval_C] at he
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add,mul_one] at he
  rw [← he,Nat.cast_add,Nat.cast_one]
  ring

variable [IsDomain K] [CharZero K]
variable {F : K[X][Y]} {A B H : RTree → K[X]} {b : K}

theorem coefficient_dvd (he : ∀ z : ℕ, X^k ∣ F.eval (C (z:K))) (j : ℕ) :
    X^k ∣ F.coeff j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hz : (Bivariate.swap F).coeff i = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (show Function.Injective (Nat.cast : ℕ → K) from Nat.cast_injective))
    rintro _ ⟨z,rfl⟩
    change eval _ _ = eval _ _
    rw [switched_eval,eval_zero]
    exact X_pow_dvd_iff.mp (he z) _ hi
  rw [← switched_coeff,hz,coeff_zero]

theorem polarize_one (hb : b ≠ 0)
    (he : ∀ z : ℕ, X^k ∣ bracket l h
      (fun x => H x * (A x + C (z:K) * (C b * B x))^(n+1))) :
    X^k ∣ bracket l h (fun x => (B x * H x) * A x^n) := by
  let P (x : RTree) := C (H x) * (C (A x) + C (C b * B x) * Y)^(n+1)
  have hh (z : ℕ) : X^k ∣ (bracket l h P).eval (C (z:K)) := by
    change X^k ∣ evalRingHom (C (z:K)) (bracket l h P)
    rw [bracket_map]
    simpa only [P,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_add,eval_X,
      mul_comm (C b * _) (C _)] using he z
  have ht := coefficient_dvd hh 1
  have hc (x : RTree) : (P x).coeff 1 =
      C (((n+1:ℕ):K)*b) * (B x * H x * A x^n) := by
    unfold P
    rw [coeff_C_mul,linear_coeff,map_mul,map_natCast]
    ring
  rw [bracket_coeff,show (fun x => (P x).coeff 1) = _ from funext hc,bracket_mul] at ht
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  have hz := X_pow_dvd_iff.mp ht _ hi
  rw [coeff_C_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hb)


variable {ι : Type} {S : Finset ι} {B : ι → RTree → K[X]} {b : ι → K}

/-- All independent increments are taken before truncating the cost
series. An arbitrary list of indices allows repeated mixed factors. -/
def Joint (l h : Multiset RTree) (k m : ℕ) (A : RTree → K[X]) (S : Finset ι)
    (B : ι → RTree → K[X]) : Prop :=
  ∀ (js : List ι), (∀ j ∈ js, j ∈ S) → ∀ n, js.length+n < m →
    X^k ∣ bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n)

def pencil (A : RTree → K[X]) (S : Finset ι) (b : ι → K)
    (B : ι → RTree → K[X]) (c : ι → ℕ) (x : RTree) :=
  A x + ∑ j ∈ S, C (c j : K) * (C (b j) * B j x)

omit [IsDomain K] [CharZero K] in
theorem pencil_step [DecidableEq ι] (A : RTree → K[X]) (b : ι → K)
    (B : ι → RTree → K[X]) (c : ι → ℕ) {i : ι} (hi : i ∈ S) (z : ℕ) (x : RTree) :
    pencil A S b B (fun j => c j + if i = j then z else 0) x =
    pencil A S b B c x + C (z:K) * (C (b i) * B i x) := by
  simp only [pencil,Nat.cast_add,map_add,add_mul,sum_add_distrib,← add_assoc]
  congr 1
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl]
  intro j _ hj
  rw [ite_eq_right hj.symm,Nat.cast_zero,map_zero,zero_mul]

theorem polarize (hb : ∀ j ∈ S, b j ≠ 0)
    (he : ∀ c : ι → ℕ, ∀ n < m,
      X^k ∣ bracket l h (fun x => pencil A S b B c x ^ n)) : Joint l h k m A S B := by
  classical
  have hh (js : List ι) (hs : ∀ j ∈ js, j ∈ S) (n : ℕ) (hn : js.length+n < m) (c : ι → ℕ) :
      X^k ∣ bracket l h
        (fun x => (js.map fun j => B j x).prod * pencil A S b B c x ^ n) := by
    induction js generalizing n c with
    | nil => simpa using he c n (by simpa using hn)
    | cons i js ih =>
      have hi := hs i (by simp)
      simp only [List.map_cons,List.prod_cons]
      apply polarize_one (hb i hi)
      intro z
      have hz := ih (fun j hj => hs _ (by simp [hj])) (n+1)
        (by rw [List.length_cons] at hn; omega) (fun j => c j + if i=j then z else 0)
      simpa only [pencil_step A b B c hi] using hz
  intro js hs n hn
  simpa [pencil] using hh js hs n hn (fun _ => 0)

omit [IsDomain K] [CharZero K] in
theorem Joint.base (hJ : Joint l h k m A S B) (hn : n < m) :
    X^k ∣ bracket l h (fun x => A x ^ n) := by
  simpa using hJ [] (by simp) n (by simpa using hn)


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Taylor ===
section
/-! Exact expansion along any finite list of increment variables.
Mixed second derivatives may agree only after the baseline specialization
provided that all third derivatives already vanish. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {K : Type} [CommRing K] [Algebra ℚ K]
variable {F G : R} {S : Finset ℕ} {T : R →ₐ[ℚ] K} {D : ℕ → K}

def ray (T : R →ₐ[ℚ] K) (D : ℕ → K) : R →ₐ[ℚ] K[X] :=
  MvPolynomial.aeval fun i => C (T (p i)) + X*C (D i)

def moved (T : R →ₐ[ℚ] K) (D : ℕ → K) : R →ₐ[ℚ] K :=
  MvPolynomial.aeval fun i => T (p i)+D i

theorem ray_p (T : R →ₐ[ℚ] K) (D : ℕ → K) (i : ℕ) :
    ray T D (p i) = C (T (p i)) + X*C (D i) := MvPolynomial.aeval_X ..

theorem moved_p (T : R →ₐ[ℚ] K) (D : ℕ → K) (i : ℕ) :
    moved T D (p i) = T (p i)+D i := MvPolynomial.aeval_X ..

theorem ray_zero (T : R →ₐ[ℚ] K) (D : ℕ → K) (F : R) :
    (ray T D F).eval 0 = T F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [ray,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,eval_C]
    exact (T.commutes c).symm
  | add F G hF hG => rw [map_add,eval_add,hF,hG,map_add]
  | mul_X F j hF =>
    rw [map_mul,ray_p,eval_mul,hF,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,map_mul]

theorem ray_one (T : R →ₐ[ℚ] K) (D : ℕ → K) (F : R) :
    (ray T D F).eval 1 = moved T D F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [ray,moved,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,eval_C,MvPolynomial.aeval_C]
  | add F G hF hG => rw [map_add,eval_add,hF,hG,map_add]
  | mul_X F j hF =>
    rw [map_mul,ray_p,eval_mul,hF,eval_add,eval_C,eval_mul,eval_X,one_mul,eval_C,
      map_mul,moved_p]

theorem ray_derivative (T : R →ₐ[ℚ] K) (hD : ∀ i ∉ S, D i = 0) (F : R) :
    derivative (ray T D F) = ∑ i ∈ S, C (D i) * ray T D (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [ray,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,derivative_C]
    simp
  | add F G hF hG =>
    rw [map_add,map_add,hF,hG,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [map_add,map_add,mul_add]
  | mul_X F j hF =>
    change derivative (ray T D (F*p j)) = ∑ i ∈ S, C (D i) * ray T D (pderiv i (F*p j))
    rw [map_mul,derivative_mul,hF,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,mul_add,← mul_assoc,sum_add_distrib]
    congr 1
    rw [ray_p,derivative_add,derivative_C,derivative_mul,derivative_X,derivative_C,mul_zero,one_mul,add_zero,zero_add]
    by_cases hj : j ∈ S
    · rw [sum_eq_single_of_mem j hj,p,pderiv_X_self,map_one,mul_one,mul_comm]
      intro i _ hi
      rw [p,pderiv_X_of_ne hi.symm,map_zero,mul_zero]
    rw [hD _ hj,map_zero,mul_zero]
    symm
    exact sum_eq_zero fun i hi => by
      rw [p,pderiv_X_of_ne (show j ≠ i by rintro rfl; contradiction),map_zero,mul_zero]

variable [IsDomain K] [CharZero K]

theorem ray_const (hD : ∀ i ∉ S, D i = 0) (hf : ∀ i ∈ S, ray T D (pderiv i F) = 0) :
    ray T D F = C (T F) := by
  have hd : derivative (ray T D F) = 0 := by
    rw [ray_derivative T hD]
    exact sum_eq_zero fun i hi => by rw [hf i hi,mul_zero]
  rw [eq_C_of_derivative_eq_zero hd,coeff_zero_eq_eval_zero,ray_zero]

theorem moved_eq (hD : ∀ i ∉ S, D i = 0)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ray T D (pderiv j (pderiv i F)) = 0) :
    moved T D F = T F + ∑ i ∈ S, D i * T (pderiv i F) := by
  let b := ∑ i ∈ S, D i * T (pderiv i F)
  have hd : derivative (ray T D F - X*C b) = 0 := by
    rw [derivative_sub,derivative_mul,derivative_X,derivative_C,mul_zero,one_mul,add_zero,sub_eq_zero,
      ray_derivative T hD,show b = _ from rfl,map_sum]
    exact sum_congr rfl fun i hi => by rw [ray_const hD (hf i hi),map_mul]
  have he := congrArg (eval 1) (eq_C_of_derivative_eq_zero hd)
  rw [eval_sub,ray_one,eval_mul,eval_X,one_mul,eval_C,eval_C,coeff_zero_eq_eval_zero,
    eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem moved_quadratic (hD : ∀ i ∉ S, D i = 0)
    (h₂ : ∀ i ∈ S, ∀ j ∈ S, T (pderiv j (pderiv i F)) = 0)
    (h₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    moved T D F = T F + ∑ i ∈ S, D i * T (pderiv i F) := by
  apply moved_eq hD
  intro i hi j hj
  rw [ray_const hD (fun k hk => by rw [h₃ i hi j hj k hk,map_zero]),h₂ i hi j hj,map_zero]

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Increments ===
section
/-! Cost deformations of a weight-preserving baseline. Each marked
variable is independently incremented by its own label times a scalar.
This makes every coefficient pure of its original weight. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff skipCost_restore)
variable {a m s c k i n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {χ : R →ₐ[ℚ] R} {F G : R}

def base (χ : R →ₐ[ℚ] R) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (χ (p i))*X^i

theorem base_p (χ : R →ₐ[ℚ] R) (i : ℕ) : base χ (p i) = C (χ (p i))*X^i :=
  MvPolynomial.aeval_X ..

theorem base_eq (χ : R →ₐ[ℚ] R) (F : R) : base χ F = (wt F).map χ.toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [base,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,hf,hg,map_add,Polynomial.map_add]
  | mul_X F i hf =>
    rw [map_mul,base_p,hf,map_mul,wt_p,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]; rfl

theorem base_coeff (χ : R →ₐ[ℚ] R) (F : R) (i : ℕ) :
    (base χ F).coeff i = χ (layer F i) := by rw [base_eq,coeff_map]; rfl

theorem base_agree (χ : R →ₐ[ℚ] R) (he : Agree i F G) :
    X^i ∣ base χ (F-G) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [base_coeff,Path.layer_sub,he _ hj,sub_self,map_zero]

def pay (S : Finset ℕ) (e z : ℕ → ℕ) (i : ℕ) : R[X] :=
  if i ∈ S then C (z i:R) * C (p i) * X ^ e i else 0

theorem pay_zero (S : Finset ℕ) (e z : ℕ → ℕ) (i : ℕ) (hi : i ∉ S) :
    pay S e z i = 0 := ite_eq_right hi

theorem moved_graded (hc : ∀ i, Pure i (χ (p i))) (S : Finset ℕ) (e z : ℕ → ℕ) :
    Graded (moved (base χ) (pay S e z)) := by
  intro i j
  have hz : Pure i ((z i:R) * p i) := by
    rw [Pure,map_mul,map_natCast,wt_p,map_mul,map_natCast,mul_assoc]
  rw [moved_p,base_p,pay,coeff_add,coeff_C_mul_X_pow,← map_mul]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,coeff_C_mul_X_pow]
    unfold Pure at hz hc
    split_ifs <;> simp only [add_zero,zero_add,Pure,map_zero,map_add,add_mul,hc i,hz,zero_mul]
  rw [ite_eq_right hi,coeff_zero,add_zero]
  split
  · exact hc i
  simp [Pure]

/-- Assumptions for the normalized joint moments. They are imposed only
on differences, so all common quadratic terms may be translated away. -/
structure Marks (χ : R →ₐ[ℚ] R) (k : ℕ) (t : Multiset RTree)
    (S : Finset ℕ) (d : ℕ → ℕ) : Prop where
  pure : ∀ i, Pure i (χ (p i))
  bound : ∀ i ∈ S, d i ≤ k
  common : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, X^(d i) ∣ base χ (pderiv i (x.Q-y.Q))
  quadratic : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, ∀ j ∈ S,
    base χ (pderiv j (pderiv i (x.Q-y.Q))) = 0
  cubic : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ S,
    pderiv u (pderiv j (pderiv i (x.Q-y.Q))) = 0

theorem skip_sub {K : Type} [CommRing K] {F G : K[X]} (hd : X^n ∣ F-G) :
    F-G = X^n * (skipCost n F - skipCost n G) := by
  have he : skipCost n F - skipCost n G = skipCost n (F-G) := by
    ext i
    rw [coeff_sub,skipCost_coeff,skipCost_coeff,skipCost_coeff,coeff_sub]
  rw [he,skipCost_restore hd]

def bare (χ : R →ₐ[ℚ] R) (k : ℕ) (x : RTree) := skipCost k (base χ x.Q)

def slope (χ : R →ₐ[ℚ] R) (d : ℕ → ℕ) (i : ℕ) (x : RTree) :=
  skipCost (d i) (base χ (pderiv i x.Q))


variable {q : Alpha a m s c k l h u v} {t : Multiset RTree}

def price (k : ℕ) (d : ℕ → ℕ) (i : ℕ) := k-d i
def charge (χ : R →ₐ[ℚ] R) (k : ℕ) (S : Finset ℕ) (d z : ℕ → ℕ) :=
  moved (base χ) (pay S (price k d) z)

theorem Marks.difference (w : Marks χ k t S d) (z : ℕ → ℕ) (hx : x ∈ t) (hy : y ∈ t) :
    charge χ k S d z (x.Q-y.Q) =
      base χ (x.Q-y.Q) + X^k * ∑ i ∈ S, C (z i:R) * (C (p i) * (slope χ d i x-slope χ d i y)) := by
  have hmq := moved_quadratic (S := S) (T := base χ) (D := pay S (price k d) z) (F := x.Q - y.Q)
    (pay_zero S (price k d) z) (w.quadratic _ hx _ hy) (w.cubic _ hx _ hy)
  change moved (base χ) (pay S (price k d) z) (x.Q - y.Q) = _
  rw [hmq, Finset.mul_sum]
  refine congrArg (base χ (x.Q - y.Q) + ·) ?_
  apply sum_congr rfl
  intro i hi
  have hd := w.common _ hx _ hy _ hi
  rw [map_sub,map_sub] at hd
  rw [pay,ite_eq_left hi,map_sub,map_sub,skip_sub hd,price,slope,slope]
  rw [← mul_assoc (C _ * C _ * _),mul_assoc (C _ * C _),← pow_add,Nat.sub_add_cancel (w.bound i hi)]
  ring

theorem Marks.normalized (q : Alpha a m s c k l h u v) (w : Marks χ k (l+h) S d)
    (z : ℕ → ℕ) : ∃ B, ∀ x ∈ l+h, charge χ k S d z (tailQ x) =
      B + X^k * pencil (bare χ k) S p (slope χ d) z x := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨charge χ k S d z (tailQ y) - X^k*pencil (bare χ k) S p (slope χ d) z y,?_⟩
  intro x hx
  have hh := base_agree χ (q.failure.pref.qagree q.toPair (by have := q.half; omega) hx hy')
  rw [map_sub] at hh
  have he : charge χ k S d z (tailQ x) - charge χ k S d z (tailQ y) =
      charge χ k S d z (x.Q-y.Q) := by
    rw [← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy',sub_sub_sub_cancel_right]
  rw [w.difference z hx hy',map_sub (base χ),skip_sub hh] at he
  simp only [mul_sub,sum_sub_distrib] at he
  unfold pencil bare
  linear_combination he

/-- All joint moments of the normalized columns through degree m−1
agree modulo tᵏ, including the case of unequal smaller forests. -/
theorem alphamom (q : Alpha a m s c k l h u v) (w : Marks χ k (l+h) S d) :
    Joint l h k m (bare χ k) S (slope χ d) := by
  apply polarize (b := p) (fun i _ => MvPolynomial.X_ne_zero i)
  intro z j hj
  obtain ⟨B,he⟩ := w.normalized q z
  exact normalized_power q.toPair (moved_graded w.pure S _ z) he hj


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.RawMoments ===
section
/-! The normalized joint moments in the original variables. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff)
open Pairing (bracket)
variable {a m s c k i j n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

theorem skip_map {K L : Type} [CommRing K] [CommRing L] (π : K →+* L)
    (F : K[X]) (k : ℕ) : (skipCost k F).map π = skipCost k (F.map π) := by
  ext i
  rw [coeff_map,skipCost_coeff,skipCost_coeff,coeff_map]

theorem Joint.map {K L : Type} [CommRing K] [CommRing L] {ι : Type} {S : Finset ι}
    {A : RTree → K[X]} {B : ι → RTree → K[X]} (hJ : Joint l h k m A S B)
    (π : K →+* L) : Joint l h k m (fun x => (A x).map π) S
    (fun i x => (B i x).map π) := by
  intro js hs n hn
  rcases hJ js hs n hn with ⟨q, hq⟩
  have hh : (X ^ k : K[X]).map π ∣
      (bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n)).map π :=
    ⟨q.map π, by rw [hq, Polynomial.map_mul]⟩
  rw [Polynomial.map_pow, Polynomial.map_X] at hh
  have hb : (bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n)).map π =
      bracket l h (fun x => (js.map fun j => (B j x).map π).prod * (A x).map π ^ n) := by
    change mapRingHom π (bracket l h _) = _
    rw [bracket_map]
    congr 1; funext x
    change ((js.map fun j => B j x).prod * A x ^ n).map π = _
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_list_prod,
      List.map_map, Function.comp_def]
  rwa [hb] at hh

theorem Joint.alone {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hn : 1+n < m) : X^k ∣ bracket l h (fun x => B i x * A x^n) := by
  simpa using hJ [i] (by simpa using hi) n hn

theorem Joint.single {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hm : 1 < m) : X^k ∣ bracket l h (B i) := by
  simpa using hJ.alone (n := 0) hi hm

theorem Joint.pair {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hj : j ∈ S) (hm : 2 < m) :
    X^k ∣ bracket l h (fun x => B i x * B j x) := by
  simpa using hJ [i,j] (by simp [hi,hj]) 0 hm

theorem quadratic_zero (ho : x.order = a) (he : a < i+j) (hi : i ≤ a) :
    pderiv j (pderiv i x.Q) = 0 :=
  Connected.pderiv_of_degree ((pd_bound ((bounds x).1.trans_eq ho) i).trans_lt (by omega))

theorem cubic_zero (ho : x.order = a) (he : a < i+j+n) (hn : 0 < n) :
    pderiv n (pderiv j (pderiv i x.Q)) = 0 :=
  Connected.pderiv_of_degree ((pd_bound (pd_bound ((bounds x).1.trans_eq ho) i) j).trans_lt
    (by omega))

theorem base_id (F : R) : base (AlgHom.id ℚ R) F = wt F := by
  ext i
  rw [base_coeff]; rfl

def rawA (k : ℕ) (x : RTree) := skipCost k (wt x.Q)
def rawB (d : ℕ → ℕ) (i : ℕ) (x : RTree) := skipCost (d i) (wt (pderiv i x.Q))

theorem raw_moments (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k)
    (hh : ∀ i ∈ S, i ≤ a ∧ a < 2*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Agree (d i) (pderiv i x.Q) (pderiv i y.Q)) :
    Joint l h k m (rawA k) S (rawB d) := by
  have he (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      pderiv j (pderiv i (x.Q-y.Q)) = 0 := by
    have hg : a < i+j := by have := hh i hi; have := hh j hj; omega
    rw [map_sub,map_sub,quadratic_zero (q.maximal _ hx) hg (hh i hi).1,
      quadratic_zero (q.maximal _ hy) hg (hh i hi).1,sub_zero]
  have hw : Marks (AlgHom.id ℚ R) k (l+h) S d := by
    refine ⟨fun i => wt_p i,hb,?_,?_,?_⟩
    · intro x hx y hy i hi
      rw [map_sub]
      exact base_agree _ (hc x hx y hy i hi)
    · intro x hx y hy i hi j hj
      rw [he x hx y hy i hi j hj,map_zero]
    intro x hx y hy i hi j hj z _
    rw [he x hx y hy i hi j hj,map_zero]
  have hA : bare (AlgHom.id ℚ R) k = rawA k := by funext z; rw [bare,base_id,rawA]
  have hB : slope (AlgHom.id ℚ R) d = rawB d := by funext i z; rw [slope,base_id,rawB]
  rw [← hA,← hB]
  exact alphamom q hw

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.GeoMoments ===
section
/-! The geometric specialization with a temporary weight marker.
Encoding the coefficient of degree j by p₁ʲ restores its original
weight and permits the same genuine-root comparison as before. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HFT.High
open MvPolynomial (pderiv)
open Obstruction (skipCost)
variable {a m s c k i j n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

def encode : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => p 0 * p 1^i
def reset : R →+* ℚ[X] := MvPolynomial.eval₂Hom C fun i => if i=0 then X else 1
def decode : ℚ[X] →+* R := eval₂RingHom MvPolynomial.C (p 0)

theorem encode_p (j : ℕ) : encode (p j) = p 0 * p 1^j := MvPolynomial.aeval_X ..
theorem reset_p (j : ℕ) : reset (p j) = if j=0 then X else 1 := MvPolynomial.eval₂Hom_X' ..
theorem decode_X : decode X = p 0 := eval₂_X _ _
theorem decode_C (a : ℚ) : decode (C a) = MvPolynomial.C a := eval₂_C _ _

theorem encode_pure (j : ℕ) : Pure j (encode (p j)) := by
  rw [encode_p,Pure,map_mul,map_pow,wt_p,wt_p,pow_zero,mul_one,pow_one,map_mul,map_pow,mul_pow,
    mul_assoc]

theorem reset_encode (F : R) : reset (encode F) = barR F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [reset,encode,barR]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,encode_p,map_mul,map_pow,reset_p,reset_p,map_mul,bar_p]
    simp

theorem encode_formula (F : R) : encode F = (geom F).eval₂ decode (p 1) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [encode,MvPolynomial.aeval_C,geom,RingHom.comp_apply]
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq,barR,decode_C]
  | add F G hf hg => rw [map_add,hf,hg,map_add,eval₂_add]
  | mul_X F i hf =>
    rw [map_mul,hf,encode_p,map_mul,geom_p,eval₂_mul,eval₂_mul,eval₂_C,decode_X,
      eval₂_pow,eval₂_X]

theorem encoded_layer (F : R) (j : ℕ) :
    (base encode F).coeff j = decode ((geom F).coeff j) * p 1^j := by
  rw [base_coeff,encode_formula,geom_coeff]
  change ((wt (layer F j)).map barR).eval₂ _ _ = _
  rw [layer_pure,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

theorem encode_order (hf : X^n ∣ geom F) : X^n ∣ base encode F := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [encoded_layer,X_pow_dvd_iff.mp hf _ hi,map_zero,zero_mul]

theorem encode_zero (hf : geom F = 0) : base encode F = 0 := by
  ext i
  rw [encoded_layer,hf,coeff_zero,map_zero,zero_mul,coeff_zero]

theorem decode_inj : Function.Injective decode := by
  have he (P : ℚ[X]) : reset (decode P) = P := by
    induction P using Polynomial.induction_on' with
    | add F G hf hg => rw [map_add,map_add,hf,hg]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,reset_p]
      simp [reset]
  exact Function.LeftInverse.injective (show Function.LeftInverse reset decode from he)

theorem encoded_ne {f : ℚ[X]} (hf : f ≠ 0) (j : ℕ) : decode f * p 1^j ≠ 0 :=
  mul_ne_zero (map_ne_zero_iff decode decode_inj |>.mpr hf) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem reset_base (F : R) : (base encode F).map reset = geom F := by
  ext i
  rw [coeff_map,base_coeff,reset_encode,geom_coeff]

def geoA (k : ℕ) (x : RTree) := skipCost k (geom x.Q)
def geoB (d : ℕ → ℕ) (i : ℕ) (x : RTree) := skipCost (d i) (geom (pderiv i x.Q))

theorem geo_marks (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k) (hh : ∀ i ∈ S, a < 3*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hq : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, ∀ j ∈ S,
      geom (pderiv j (pderiv i (x.Q-y.Q))) = 0) :
    Marks encode k (l+h) S d := by
  refine ⟨encode_pure,hb,fun x hx y hy i hi => encode_order (hc _ hx _ hy _ hi),
    fun x hx y hy i hi j hj => encode_zero (hq _ hx _ hy _ hi _ hj),?_⟩
  intro x hx y hy i hi j hj z hz
  have := hh i hi
  have := hh j hj
  have := hh z hz
  have he : a < i+j+z := by omega
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal x hx) he (by omega),
    cubic_zero (q.maximal y hy) he (by omega),sub_zero]

theorem geo_moments (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k) (hh : ∀ i ∈ S, a < 3*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hq : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, ∀ j ∈ S,
      geom (pderiv j (pderiv i (x.Q-y.Q))) = 0) :
    Joint l h k m (geoA k) S (geoB d) := by
  have ht := (alphamom q (geo_marks q hb hh hc hq)).map reset
  simp only [bare,slope,skip_map,reset_base] at ht
  exact ht

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Linear ===
section
/-! Moments of arbitrary integral affine combinations. The coefficient
ring may itself contain a polynomial cost parameter. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
variable {K : Type} [CommRing K] {ι : Type}
variable {l h t : Multiset RTree} {n m k : ℕ}
variable {A : RTree → K} {S : Finset ι} {B : ι → RTree → K} {F G : RTree → K}

inductive Generated (t : Multiset RTree) (A : RTree → K) (S : Finset ι) (B : ι → RTree → K) :
    (RTree → K) → Prop
  | base : Generated t A S B A
  | one : Generated t A S B (fun _ => 1)
  | slope (i : ι) (hi : i ∈ S) : Generated t A S B (B i)
  | scale (c : K) {F : RTree → K} (hf : Generated t A S B F) : Generated t A S B (fun x => c * F x)
  | add {F G : RTree → K} (hf : Generated t A S B F) (hg : Generated t A S B G) :
      Generated t A S B (fun x => F x + G x)
  | congr {F G : RTree → K} (hf : Generated t A S B F) (he : ∀ x ∈ t, F x = G x) : Generated t A S B G

theorem Generated.const (c : K) : Generated t A S B (fun _ => c) :=
  (Generated.scale c Generated.one).congr fun _ _ => mul_one _

theorem Generated.sub (hf : Generated t A S B F) (hg : Generated t A S B G) :
    Generated t A S B (fun x => F x - G x) :=
  (hf.add (Generated.scale (-1) hg)).congr fun _ _ => by ring

theorem Generated.difference (hf : Generated t A S B F)
    (he : ∀ x ∈ t, ∀ y ∈ t, G x - G y = F x - F y) (hz : ∃ z, z ∈ t) :
    Generated t A S B G := by
  obtain ⟨z,hz⟩ := hz
  exact (hf.add (Generated.const (G z - F z))).congr fun x hx => by
    linear_combination -(he _ hx _ hz)

def Moment (l h : Multiset RTree) (m : ℕ) (A : RTree → K) (S : Finset ι)
    (B : ι → RTree → K) (J : Ideal K) :=
  ∀ (js : List ι), (∀ j ∈ js, j ∈ S) → ∀ n, js.length+n < m →
    bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n) ∈ J

def applyList {ι : Type} (B : ι → RTree → K) (js : List ι) (x : RTree) :=
  (js.map fun j => B j x).prod

theorem bracket_add (l h : Multiset RTree) (f g : RTree → K) :
    bracket l h (fun x => f x + g x) = bracket l h f + bracket l h g := by
  rw [bracket,Multiset.sum_map_add,Multiset.sum_map_add,bracket,bracket]
  ring

variable {J : Ideal K}

theorem Moment.all (hm : Moment l h m A S B J)
    (fs : List (RTree → K)) (hs : ∀ f ∈ fs, Generated (l+h) A S B f)
    (js : List ι) (hj : ∀ j ∈ js, j ∈ S) (n : ℕ) (hn : fs.length+js.length+n < m) :
    bracket l h (fun x => (fs.map fun f => f x).prod * (applyList B js x * A x ^ n)) ∈ J := by
  induction fs generalizing js n with
  | nil => simpa [applyList] using hm js hj n (by simpa using hn)
  | cons f fs ih =>
    have hfs := ih (fun g hg => hs g (by simp [hg]))
    have hf := hs f (by simp)
    rw [List.length_cons] at hn
    clear ih hs
    simp only [List.map_cons,List.prod_cons]
    induction hf with
    | base =>
      have hh := hfs js hj (n+1) (by omega)
      convert hh using 1
      exact bracket_eq fun _ _ => by ring
    | one => simpa only [one_mul] using hfs js hj n (by omega)
    | slope i hi =>
      have hh := hfs (i::js) (by simpa [hi] using hj) n (by rw [List.length_cons]; omega)
      convert hh using 1
      exact bracket_eq fun _ _ => by simp only [applyList,List.map_cons,List.prod_cons]; ring
    | scale c _ ih =>
      convert J.mul_mem_left c ih using 1
      rw [← bracket_mul]
      exact bracket_eq fun _ _ => by ring
    | add _ _ ih₁ ih₂ =>
      convert J.add_mem ih₁ ih₂ using 1
      rw [← bracket_add]
      exact bracket_eq fun _ _ => by ring
    | congr _ he ih =>
      convert ih using 1
      exact bracket_eq fun x hx => by rw [he x hx]

theorem Moment.list (hm : Moment l h m A S B J)
    (fs : List (RTree → K)) (hs : ∀ f ∈ fs, Generated (l+h) A S B f)
    (hn : fs.length < m) : bracket l h (fun x => (fs.map fun f => f x).prod) ∈ J := by
  simpa [applyList] using hm.all fs hs [] (by simp) 0 (by simpa using hn)

theorem Moment.power (hm : Moment l h m A S B J) (hf : Generated (l+h) A S B F)
    (hn : n < m) : bracket l h (fun x => F x ^ n) ∈ J := by
  have he := hm.list (List.replicate n F) (by
    intro f h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact hf) (by simpa using hn)
  simpa using he


variable {A : RTree → K[X]} {B : ι → RTree → K[X]} {F : RTree → K[X]}

theorem Joint.moment (hm : Joint l h k m A S B) :
    Moment l h m A S B (Ideal.span ({X^k} : Set K[X])) :=
  fun _ hs _ hj => Ideal.mem_span_singleton.mpr (hm _ hs _ hj)

theorem Joint.power (hm : Joint l h k m A S B) (hf : Generated (l+h) A S B F)
    (hn : n < m) : X^k ∣ bracket l h (fun x => F x ^ n) :=
  Ideal.mem_span_singleton.mp (hm.moment.power hf hn)

def headMap (K : Type) [CommRing K] : K[X] →+* K[X] := C.comp (evalRingHom 0)

theorem headMap_eq (F : K[X]) : headMap K F = C (F.coeff 0) := by
  rw [headMap,RingHom.comp_apply,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem Joint.head (hm : Joint l h k m A S B) (hk : 0 < k) :
    Moment l h m (fun x => C ((A x).coeff 0)) S (fun i x => C ((B i x).coeff 0)) ⊥ := by
  intro js hs j hj
  have hz := X_pow_dvd_iff.mp (hm js hs j hj) 0 hk
  have he : headMap K (bracket l h (fun x => (js.map fun i => B i x).prod * A x^j)) = 0 := by
    rw [headMap_eq,hz,map_zero]
  rw [bracket_map] at he
  simp only [map_mul,map_list_prod,List.map_map,Function.comp_def,map_pow,headMap_eq] at he
  exact Ideal.mem_bot.mpr he

def Head (K : Type) [CommRing K] (F : RTree → K[X]) := fun x => C ((F x).coeff 0)

theorem Joint.head_power (hm : Joint l h k m A S B) (hk : 0 < k)
    (hf : Generated (l+h) (Head K A) S (fun i => Head K (B i)) F)
    (hn : n < m) : bracket l h (fun x => F x ^ n) = 0 :=
  Ideal.mem_bot.mp ((hm.head hk).power hf hn)


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Index ===
section
/-! Index two lists by a shared set of distinct labels. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)

variable {α : Type} {m : ℕ} {l h : Multiset RTree} {g : RTree → α} {x y : Fin m → RTree}

structure Index (g : RTree → α) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  paired : ∀ i, g (y i) = g (x i)
  unique : Function.Injective (g ∘ x)

theorem pairs (he : l.map g = h.map g) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, g z.2 = g z.1 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : g x ∈ h.map g := by rw [← he]; simp
    obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons,Multiset.map_cons,hxy,Multiset.cons_inj_right] at he
    obtain ⟨t,hl,hs,ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t,by simp [hl],by simp [hs],?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact hxy
    exact ht z hz

theorem indexing (hm : l.card = m) (he : l.map g = h.map g) (hn : (l.map g).Nodup) :
    ∃ x y : Fin m → RTree, Index g l h x y := by
  obtain ⟨t,h₁,h₂,ht⟩ := pairs he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,h₁,hm]
  clear hm
  subst m
  let z := t.toList.get
  have hz : univ.val.map z = t := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ z) = l := by rw [← Multiset.map_map,hz,h₁]
  refine ⟨Prod.fst ∘ z,Prod.snd ∘ z,hl,by rw [← Multiset.map_map,hz,h₂],?_,?_⟩
  · exact fun i => ht _ (by rw [← hz]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))
  rw [← hl,Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

namespace Index
variable (p : Index g l h x y)
include p

theorem swap : Index g h l y x := by
  refine ⟨p.right,p.left,fun i => (p.paired i).symm,?_⟩
  exact fun i j e => p.unique (by simpa only [Function.comp_apply,p.paired] using e)

theorem mem_left (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem mem_right (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem distinct {i j : Fin m} (hij : i ≠ j) : g (y i) ≠ g (x j) := by
  rw [p.paired]; exact p.unique.ne hij

theorem sum {K : Type} [CommRing K] (F : RTree → K) :
    bracket l h F = ∑ i, (F (x i)-F (y i)) := by
  rw [bracket,list_sum p.left,list_sum p.right,Finset.sum_sub_distrib]

end Index
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Order ===
section
/-! Congruence and contact in a single finite cost parameter. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
abbrev Series := ℚ[X][X]
variable {K : Type} [CommRing K] {m n j : ℕ} {F G A B : K[X]}

def Close (n : ℕ) (F G : K[X]) := X^n ∣ F-G

namespace Close
theorem refl (n : ℕ) (F : K[X]) : Close n F F := by simp [Close]

theorem symm (h : Close n F G) : Close n G F := by
  rw [Close,← neg_sub,dvd_neg]
  exact h

theorem trans (h : Close n F G) (h' : Close n G A) : Close n F A := by
  rw [Close,← sub_add_sub_cancel F G A]
  exact dvd_add h h'

theorem mono (h : Close n F G) (hm : m ≤ n) : Close m F G :=
  dvd_trans (pow_dvd_pow _ hm) h

theorem coeff (h : Close n F G) (hj : j < n) : F.coeff j = G.coeff j := by
  rw [← sub_eq_zero,← coeff_sub]; exact X_pow_dvd_iff.mp h j hj

theorem of_coeff (h : ∀ j < n, F.coeff j = G.coeff j) : Close n F G := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [coeff_sub,h j hj,sub_self]

theorem add (h : Close n F G) (h' : Close n A B) : Close n (F+A) (G+B) := by
  rw [Close,add_sub_add_comm]
  exact dvd_add h h'

theorem sub (h : Close n F G) (h' : Close n A B) : Close n (F-A) (G-B) := by
  rw [Close,sub_sub_sub_comm]
  exact dvd_sub h h'

theorem mul_left (h : Close n F G) (A : K[X]) : Close n (A*F) (A*G) := by
  rw [Close,← mul_sub]; exact dvd_mul_of_dvd_right h _

theorem mul_right (h : Close n F G) (A : K[X]) : Close n (F*A) (G*A) := by
  rw [Close,← sub_mul]; exact dvd_mul_of_dvd_left h _

theorem mul (h : Close n F G) (h' : Close n A B) : Close n (F*A) (G*B) :=
  (h.mul_right A).trans (h'.mul_left G)

theorem pow (h : Close n F G) (j : ℕ) : Close n (F^j) (G^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact refl ..
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {ι : Type} (s : Finset ι) {f g : ι → K[X]}
    (h : ∀ i ∈ s, Close n (f i) (g i)) :
    Close n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Close,← sum_sub_distrib]
  exact dvd_sum h

theorem times (h : Close n F G) (hd : X^m ∣ A) : Close (n+m) (F*A) (G*A) := by
  rw [Close,pow_add,← sub_mul]
  exact mul_dvd_mul h hd

theorem dvd (h : Close n F G) (hg : X^n ∣ G) : X^n ∣ F :=
  (dvd_sub_left hg).mp h

theorem of_dvd (hf : X^n ∣ F) (hg : X^n ∣ G) : Close n F G := dvd_sub hf hg

theorem plus (h : X^n ∣ G) (F : K[X]) : Close n (F+G) F := by
  rw [Close,add_sub_cancel_left]; exact h

theorem inc (h : Close n F G) (he : F.coeff n = G.coeff n) : Close (n+1) F G := by
  apply of_coeff
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · exact he
  exact h.coeff hj

end Close

theorem edge (F G : K[X]) (hf : X^n ∣ F) :
    (F*G).coeff n = F.coeff n * G.coeff 0 := by
  obtain ⟨F,rfl⟩ := hf
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,Obstruction.mul_0]

theorem left_edge (F G : K[X]) (hg : X^n ∣ G) :
    (F*G).coeff n = F.coeff 0 * G.coeff n := by rw [mul_comm,edge G F hg,mul_comm]

theorem Close.edge (h : Close n F G) (A : K[X]) :
    (F*A).coeff n - (G*A).coeff n = (F.coeff n-G.coeff n)*A.coeff 0 := by
  rw [← coeff_sub,← sub_mul,Disjoint.edge _ _ h,coeff_sub]

theorem Close.cancel [IsDomain K] (h : Close n (A*F) (A*G)) (ha : A.coeff 0 ≠ 0) :
    Close n F G := by
  apply Close.of_coeff
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he : Close j F G := Close.of_coeff (fun i hi => ih i hi (by omega))
    have hh := h.coeff hj
    rw [mul_comm A,mul_comm A] at hh
    have hz := he.edge A
    rw [hh,sub_self] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right ha)

theorem Close.left_cancel [IsDomain K] (h : Close n (A*F) (B*G)) (ha : Close n A B)
    (hn : A.coeff 0 ≠ 0) : Close n F G := (h.trans (ha.symm.mul_right G)).cancel hn

theorem mono_dvd (hf : X^n ∣ F) (hm : m ≤ n) : X^m ∣ F := dvd_trans (pow_dvd_pow _ hm) hf

theorem geom_close {F G : R} (hh : Agree n F G) : Close n (geom F) (geom G) :=
  Close.of_coeff fun j hj => by rw [geom_coeff,geom_coeff,hh _ hj]

theorem geom_pure {F : R} (hf : Pure n F) : geom F = C (HFT.High.barR F)*X^n := by
  change (wt F).map _ = _
  rw [hf,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

theorem geom_layer (F : R) (j : ℕ) : geom (layer F j) = C ((geom F).coeff j) * X^j := by
  rw [geom_pure (layer_pure ..),geom_coeff]

theorem geom_zero {F : R} (h : layer F 0 = 1) : (geom F).coeff 0 = 1 := by
  rw [geom_coeff,h,map_one]

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Corrections ===
section
/-! Accounting for a correction at a later order. Once the correction
is present, replacing the segment by its common pref changes no
coefficient below order d. -/
namespace StanleyM3.Disjoint
open Polynomial RTree
open Pairing (bracket)
variable {K : Type} [CommRing K] {ι : Type}
variable {l h t : Multiset RTree} {n m k d u : ℕ} {F G D : K[X]}

theorem bracket_sub (l h : Multiset RTree) (f g : RTree → K) :
    bracket l h (fun x => f x - g x) = bracket l h f - bracket l h g := by
  rw [bracket,Multiset.sum_map_sub,Multiset.sum_map_sub,bracket,bracket]
  ring

theorem close_sum {f g : RTree → K[X]} (hc : ∀ x ∈ t, Close n (f x) (g x)) :
    Close n (t.map f).sum (t.map g).sum := by
  induction t using Multiset.induction_on with
  | empty => rw [Multiset.map_zero,Multiset.map_zero]; exact Close.refl ..
  | cons x t ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (hc x (by simp)).add (ih fun y hy => hc y (by simp [hy]))

theorem bracket_close {f g : RTree → K[X]} (hc : ∀ x ∈ l+h, Close n (f x) (g x)) :
    Close n (bracket l h f) (bracket l h g) :=
  (close_sum (fun x hx => hc x (Multiset.mem_add.mpr (.inl hx)))).sub
    (close_sum (fun x hx => hc x (Multiset.mem_add.mpr (.inr hx))))

theorem replace_power (hg : Close u F G) (hd : X^k ∣ D) (n : ℕ) :
    Close (u+k) ((F+D)^n - F^n) ((G+D)^n-G^n) := by
  have hf := hg.add (Close.refl _ D)
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Close.refl ..
  | succ n ih =>
    have hh (U : K[X]) : (U+D)^(n+1)-U^(n+1) =
        F*((U+D)^n-U^n) + ((U-F)*((U+D)^n-U^n) + (U+D)^n * D) := by ring
    have he : X^k ∣ (G+D)^n-G^n := (Close.plus hd G).pow _
    rw [hh,hh,sub_self,zero_mul,← zero_mul ((G+D)^n-G^n)]
    apply (ih.mul_left _).add
    exact ((show Close u 0 (G-F) from by rw [Close,zero_sub,neg_sub]; exact hg).times he).add
      ((hf.pow n).times hd)

theorem power_corrected {A B H : RTree → K[X]}
    (he : ∀ x ∈ l+h, Close u (A x) (B x))
    (hf : ∀ x ∈ l+h, X^k ∣ H x) (hu : d ≤ u+k)
    (ha : X^d ∣ bracket l h (fun x => (A x+H x)^n))
    (hb : bracket l h (fun x => (B x+H x)^n) = 0)
    (hg : bracket l h (fun x => B x^n) = 0) :
    X^d ∣ bracket l h (fun x => A x^n) := by
  have hc := bracket_close (l := l) (h := h) (f := fun x => (A x+H x)^n-A x^n)
    (g := fun x => (B x+H x)^n-B x^n) (fun x hx => (replace_power (he _ hx) (hf _ hx) n).mono hu)
  rw [bracket_sub,bracket_sub,hb,hg,sub_zero,Close,sub_zero] at hc
  exact (dvd_sub_right ha).mp hc


theorem correction_moments [IsDomain K] {S : Finset ι} {A : RTree → K[X]}
    {B : ι → RTree → K[X]} (hm : Joint l h k m A S B) (hk : 0 < k)
    (hd : d ≤ k) (hu : u ≤ d) {P H : K[X]} (hH : H.coeff 0 = 1)
    {R U Γ V : RTree → K[X]}
    (hR : ∀ x ∈ l+h, Close u (R x) P)
    (hU : Generated (l+h) A S B U)
    (hΓ : Generated (l+h) (Head K A) S (fun i => Head K (B i)) Γ)
    (hV : Generated (l+h) (Head K A) S (fun i => Head K (B i)) V)
    (hv : ∀ x ∈ l+h, X^(d-u) ∣ V x)
    (he : ∀ x ∈ l+h, Close d (U x) (H * (R x * Γ x) + V x)) (hn : n < m) :
    X^d ∣ bracket l h (fun x => (R x * Γ x)^n) := by
  have hh : X^d ∣ bracket l h (fun x => (H * (R x * Γ x) + V x)^n) :=
    (bracket_close (fun x hx => (he _ hx).pow n)).symm.dvd (mono_dvd (hm.power hU hn) hd)
  have hg := Generated.scale P hΓ
  have hb := Generated.scale H hg
  have hc := power_corrected (A := fun x => H * (R x * Γ x))
    (B := fun x => H * (P * Γ x)) (H := V)
    (fun x hx => ((hR x hx).mul_right _).mul_left _) hv (by omega) hh
    (hm.head_power hk (hb.add hV) hn) (hm.head_power hk hb hn)
  simp only [mul_pow H,bracket_mul] at hc
  apply (Close.cancel (A := H^n) (F := bracket l h (fun x => (R x * Γ x)^n))
    (G := 0) (n := d) (by rw [Close,mul_zero,sub_zero]; exact hc)
    (by rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hH,one_pow]; exact one_ne_zero)).dvd
  exact dvd_zero _


end StanleyM3.Disjoint
end

end
