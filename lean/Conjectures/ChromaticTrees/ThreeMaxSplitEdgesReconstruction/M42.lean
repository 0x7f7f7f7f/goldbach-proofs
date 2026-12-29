import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M37
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M41

noncomputable section

-- === StanleyM3.Three.RawEnd ===
section
/-! The last moment argument for a disjoint segment in the original
variables, uniform for the first and all subsequent records. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} (p : Record q)

def portion (z : RTree) := tail p.raw (p.seg z).P
def base (z : RTree) := wt (p.seg z).P - X^p.raw * portion p z
def weighted (z : RTree) := C (p.α z) * wt (p.seg z).P

theorem portion_const (x : RTree) : (portion p x).coeff 0 = p.α x := by
  rw [portion,tail_coeff,Nat.add_zero]
  rfl

theorem base_unit (x : RTree) : (base p x).coeff 0 = 1 := by
  rw [base,coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.raw_pos),sub_zero]
  exact P_zero _

theorem base_common (hx : x ∈ l+h) (hy : y ∈ l+h) : base p x = base p y := by
  ext i : 2
  rw [base,base,coeff_sub,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · next hi =>
    rw [portion,portion,tail_coeff,tail_coeff,Nat.add_sub_of_le hi]
    simp [layer]
  next hi =>
    rw [sub_zero,sub_zero]
    exact p.raw_agree hx hy i (lt_of_not_ge hi)

structure EndData (p : Record q) : Prop where
  paired : l.map p.α = h.map p.α
  zero : X^(p.d-p.raw) ∣ bracket l h (portion p)
  square : X^(p.d-p.raw) ∣ bracket l h (fun z => portion p z ^ 2)
  mixed : X^(p.d-p.raw) ∣ bracket l h (fun z => weighted p z * portion p z)
  last : X^(p.d-p.raw) ∣ bracket l h (fun z => weighted p z ^ 2)

namespace EndData
variable {p} (w : EndData p) (D : Deck 3 l h)
variable (ha : ∀ i, p.α (D.left i) = p.α (D.right i))

def pairSum (p : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  portion p (D.left i) + portion p (D.right i)

def diff (p : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  difference p.raw (p.seg (D.left i)) (p.seg (D.right i))

theorem diff_eq (p : Record q) (D : Deck 3 l h) (i : Fin 3) :
    diff p D i = portion p (D.left i) - portion p (D.right i) := rfl

include ha

theorem common_all (he : p.α (D.left 0) = p.α (D.left 2) ∧
    p.α (D.left 1) = p.α (D.left 2)) : False := by
  have hz (x) (hx : x ∈ l+h) : p.α x = p.α (D.left 2) := by
    have hl (i : Fin 3) : p.α (D.left i) = p.α (D.left 2) := by
      fin_cases i
      · exact he.1
      · exact he.2
      rfl
    obtain ⟨i,rfl⟩ := D.occurs hx
    cases i with
    | inl i => exact hl i
    | inr i => exact (ha i).symm.trans (hl i)
  exact p.raw_change (fun x hx y hy => (hz x hx).trans (hz y hy).symm)

theorem pairSum_const (i : Fin 3) : (pairSum p D i).coeff 0 = 2 * p.α (D.left i) := by
  rw [pairSum,coeff_add,portion_const,portion_const,ha,two_mul]

theorem mixed_eq (S : R[X]) (hp : ∀ z ∈ l+h, base p z = S) (i : Fin 3) :
    weighted p (D.left i) * portion p (D.left i) - weighted p (D.right i) * portion p (D.right i) =
    C (p.α (D.left i)) * (S+X^p.raw * pairSum p D i) * diff p D i := by
  have hv (z) (hz : z ∈ l+h) : weighted p z = C (p.α z)*(S+X^p.raw * portion p z) := by
    rw [weighted,← hp z hz,base,sub_add_cancel]
  rw [hv _ (Multiset.mem_add.mpr (.inl (D.left_mem i))),
    hv _ (Multiset.mem_add.mpr (.inr (D.right_mem i))),ha,diff_eq,pairSum]
  ring

theorem square_eq (S : R[X]) (hp : ∀ z ∈ l+h, base p z = S) (i : Fin 3) :
    weighted p (D.left i) ^ 2 - weighted p (D.right i) ^ 2 =
    C (p.α (D.left i))^2 * (2*S+X^p.raw * pairSum p D i) * (X^p.raw * diff p D i) := by
  have hv (z) (hz : z ∈ l+h) : weighted p z = C (p.α z)*(S+X^p.raw * portion p z) := by
    rw [weighted,← hp z hz,base,sub_add_cancel]
  rw [hv _ (Multiset.mem_add.mpr (.inl (D.left_mem i))),
    hv _ (Multiset.mem_add.mpr (.inr (D.right_mem i))),ha,diff_eq,pairSum]
  ring

include w

theorem system :
    ResSys (p.d-p.raw) p.raw (base p (D.left 0))
      (p.α (D.left 0)) (p.α (D.left 1)) (p.α (D.left 2))
      (pairSum p D 0) (pairSum p D 1) (pairSum p D 2)
      (diff p D 0) (diff p D 1) (diff p D 2) := by
  have hp (z) (hz : z ∈ l+h) : base p z = base p (D.left 0) :=
    base_common p hz (Multiset.mem_add.mpr (.inl (D.left_mem 0)))
  refine ⟨p.raw_pos,base_unit _ _,pairSum_const D ha _,pairSum_const D ha _,pairSum_const D ha _,
    ?_,?_,?_,?_⟩
  · rw [← show bracket l h (portion p) = diff p D 0 + diff p D 1 + diff p D 2
      from bracket_three D _]
    exact w.zero
  · have hh := w.square
    rw [bracket_three D] at hh
    have he (i : Fin 3) : pairSum p D i * diff p D i =
        portion p (D.left i) ^ 2 - portion p (D.right i) ^ 2 := by
      rw [pairSum,diff_eq];ring
    rwa [he,he,he]
  · have hh := w.mixed
    rwa [bracket_three D,mixed_eq D ha _ hp,mixed_eq D ha _ hp,mixed_eq D ha _ hp] at hh
  have hh := w.last
  rwa [bracket_three D,square_eq D ha _ hp,square_eq D ha _ hp,square_eq D ha _ hp] at hh

omit ha in
theorem impossible (hd : p.disjoint) : False := by
  obtain ⟨D,ha⟩ := aligned q.lenL w.paired
  have hl (i) : D.left i ∈ l+h := Multiset.mem_add.mpr (.inl (D.left_mem i))
  have hr (i) : D.right i ∈ l+h := Multiset.mem_add.mpr (.inr (D.right_mem i))
  exact kernel_obstruction (common_all D ha)
    (hd _ (D.left_mem 0) _ (D.right_mem 0)) (hd _ (D.left_mem 1) _ (D.right_mem 1))
    (hd _ (D.left_mem 2) _ (D.right_mem 2))
    (p.order (hl _)) (p.order (hl _)) (p.order (hl _)) (p.order (hr _)) (p.order (hr _))
    (p.order (hr _)) (p.raw_agree (hl _) (hr _)) (p.raw_agree (hl _) (hr _))
    (p.raw_agree (hl _) (hr _)) (w.system D ha)

end EndData
end StanleyM3.Three
end

-- === StanleyM3.Three.PathWeights ===
section
/-! Cutting the branch just above a segment gives all mark layers
before the first outer completion in one calculation. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {q : Alpha a m s c k l h u v} {p z : Record q}


def routeProduct (b : ℕ) (x : RTree) := Path.product x b
def markRow (b : ℕ) (x : RTree) := E x b
def segmentP (p : Record q) (x : RTree) := (p.seg x).P
def bottom (b : ℕ) (x : RTree) := Path.lower x b

theorem route_zero (b : ℕ) (x : RTree) : layer (routeProduct b x) 0 = 1 := product_zero ..

theorem off_bound (P : List RTree) : (wt (off P)).natDegree ≤ Path.span P := by
  induction P with
  | nil => simp [off,Path.span]
  | cons x P ih =>
    rw [off,Path.span,map_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add x.P_degree.le ih)

theorem route_bound (hb : Present x b) : (wt (routeProduct b x)).natDegree ≤ b :=
  (off_bound _).trans_eq hb.spec.1

theorem off_single (x : RTree) : off [x] = x.P := by rw [off,off,mul_one]

theorem route_segment (hx : x ∈ l+h) (p : Record q) :
    routeProduct p.b x = routeProduct (p.b-p.d) x * segmentP p x := by
  rw [routeProduct,Path.product,(p.segment_eq hx).1,off_append,off_single]
  rfl

theorem through_segment (p : Record q) (hx : x ∈ l+h) :
    Agree (a-p.b+p.d) x.Q (routeProduct p.b x * (bottom p.b x).Q) := by
  have hh := remove_path (p.cut x hx).1
  have hb := p.half
  have hd := p.size
  rw [q.maximal x hx,(p.segment_eq hx).2.1,P_link,← mul_assoc,show a-(p.b-p.d)=a-p.b+p.d
    by omega] at hh
  rw [route_segment hx p]
  exact ((truncate_Q x).mono (by rw [q.maximal x hx]; omega)).trans hh

theorem return_mark (p : Record q) (hx : x ∈ l+h) (he : p.b+(p.b+e) < a) :
    Agree (p.d+e) (markRow (p.b+e) x) (routeProduct p.b x * E (bottom p.b x) e) := by
  have hz := (through_segment p hx).pd (a-(p.b+e))
  rw [pderiv_mul,Connected.pderiv_of_degree
    ((route_bound (p.present hx)).trans_lt (show p.b < a-(p.b+e) by omega)),
    zero_mul,zero_add] at hz
  rw [markRow,E_eq (q.maximal _ hx),E,show (bottom p.b x).order = a-p.b from p.lower_order hx,
    Nat.sub_sub]
  exact hz.mono (by omega)

theorem mark_route (p : Record q) (hx : x ∈ l+h) :
    Agree p.d (markRow p.b x) (routeProduct p.b x) := by
  have he := return_mark p hx (e := 0) (by have := p.half;omega)
  rwa [Nat.add_zero,Nat.add_zero,E_zero,mul_one] at he

end StanleyM3.Three
end

-- === StanleyM3.Three.Step ===
section
/-! A step under the strengthened spacing bound. The route between
its two varying segments is independent of the row. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


structure Step (p z : Record q) : Prop where
  old : Trail q true p
  next : p.Next (z.b-p.b)
  tight : z.b-p.b ≤ p.raw

namespace Step
variable (w : Step p z)
include w

theorem lt : p.b < z.b := by have := w.next.pos;omega
theorem size : z.d ≤ z.b-p.b := Record.ordered w.lt
theorem descending : z.d ≤ p.raw := w.size.trans w.tight
theorem short : z.b-p.b < k := w.tight.trans_lt (p.raw_lt.trans_le w.old.small)
theorem lower : z.b-p.b < p.d := w.tight.trans_lt p.raw_lt
theorem trail : Trail q true z := .step w.old w.next (fun _ => w.tight)

theorem bridge :
    ∃ P : List RTree, ∀ x ∈ l+h,
      route x (z.b-z.d) = route x p.b ++ P ∧
      route (bottom p.b x) (z.b-p.b) = P ++ [z.seg x] ∧
      p.new (z.b-p.b) x = Path.plug P (z.seg x) := by
  have ha := z.half
  have hb := w.lt
  have he : p.b+(z.b-p.b) = z.b := by omega
  obtain ⟨i,hi,hc⟩ := w.next.last (by omega)
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  let P := route (bottom p.b y) i
  refine ⟨P,?_⟩
  intro x hx
  have hX := q.maximal _ hx
  have hs : route (Path.lower x p.b) i = P :=
    (w.next.through hx hy').route_eq (by omega) (by rw [p.lower_order hx]; omega)
  have hh := lastSeg_eq (hc _ hx) (by rw [p.lower_order hx];omega)
  have hr := (local_route (p.present hx) (hc _ hx).2.1 (by omega)).1
  rw [he,hh.1,hs,← List.append_assoc] at hr
  have hd := (z.segment_eq hx).1
  rw [hr] at hd
  have len : (route x p.b ++ P).length = (route x (z.b-z.d)).length := by
    have hh := congrArg List.length hd
    simp only [List.length_append,List.length_singleton] at hh ⊢
    omega
  have hp := List.append_inj_left hd len
  have hz := List.append_inj_right hd len
  have ht : lastSeg (z.b-p.b) (Path.lower x p.b) = z.seg x := by simpa using hz
  exact ⟨hp.symm,by rw [bottom,hh.1,hs,ht],by rw [Record.new,hh.2.2.2,hs,ht]⟩

theorem route_step : ∃ C : R, layer C 0 = 1 ∧ ∀ x ∈ l+h,
    routeProduct (z.b-z.d) x = C * routeProduct p.b x := by
  obtain ⟨P,hP⟩ := w.bridge
  refine ⟨off P,off_zero _,?_⟩
  intro x hx
  rw [routeProduct,Path.product,(hP x hx).1,off_append,mul_comm]
  rfl

end Step

theorem initial_path (p : Record q) (hb : p.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    route x (p.b-p.d) = route y (p.b-p.d) := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  exact hs.route_eq (by have := p.geo_le;omega)
    (by rw [q.maximal _ hx];have := p.half;omega)

theorem initial_or_step (h : Trail q true z) : z.b = k ∨ ∃ p : Record q, Step p z := by
  cases h with
  | initial _ he => exact .inl he
  | step old adj hs => exact .inr ⟨_,old,adj,hs rfl⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.Prefix ===
section
/-! Leading variation of the path product and its complementary
descendant. Both statements keep the variables independent. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


theorem route_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (routeProduct p.b x) (routeProduct p.b y) := by
  induction tr with
  | initial p he =>
    rw [route_segment hx p,route_segment hy p,routeProduct,Path.product,initial_path p he hx hy]
    exact (Agree.refl _ _).mul (p.raw_agree hx hy)
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨C,_,hc⟩ := w.route_step
    rw [route_segment hx z,route_segment hy z,hc _ hx,hc _ hy]
    exact ((Agree.refl _ C).mul (ih.mono (z.raw_lt.le.trans w.descending))).mul
      (z.raw_agree hx hy)

theorem head_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (routeProduct (p.b-p.d) x) (routeProduct (p.b-p.d) y) := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · rw [routeProduct,routeProduct,Path.product,Path.product,initial_path p he hx hy]
    exact Agree.refl _ _
  obtain ⟨C,_,hc⟩ := w.route_step
  rw [hc _ hx,hc _ hy]
  exact (Agree.refl _ C).mul ((route_agree w.old hx hy).mono w.descending)

theorem prefix_mul (he : Agree (n+1) F G) (ha : Agree n A B) (hf : layer F 0 = 1) :
    layer (F*A) n - layer (G*B) n = layer A n - layer B n := by
  rw [← (he.mul (Agree.refl _ B)) n (Nat.lt_succ_self _),← StanleyM3.Path.layer_sub,← mul_sub,
    layer_right (agree_sub.mpr ha),hf,one_mul,StanleyM3.Path.layer_sub]

theorem route_lead (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (routeProduct p.b x) p.raw - layer (routeProduct p.b y) p.raw =
      p.α x - p.α y := by
  rw [route_segment hx p,route_segment hy p]
  exact prefix_mul ((head_agree tr hx hy).mono p.raw_lt) (p.raw_agree hx hy) (route_zero ..)

theorem below_k (tr : Trail q true p) : p.raw < k := p.raw_lt.trans_le tr.small

theorem route_factor (p : Record q) (hx : x ∈ l+h) :
    Agree k x.P (routeProduct p.b x * (bottom p.b x).P) := by
  exact (remove_path (p.present hx)).mono
    (by rw [q.maximal x hx];have := p.half;have := p.lower;omega)

theorem bottom_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (bottom p.b x).P (bottom p.b y).P := by
  have he := (route_factor p hx).symm.trans
    ((show Agree k x.P y.P from fun _ hi => q.common _ hi x hx y hy).trans (route_factor p hy))
  have hh := (he.mono (below_k tr).le).trans
    ((route_agree tr hy hx).mul (Agree.refl _ _))
  rw [mul_comm,mul_comm (routeProduct ..)] at hh
  exact hh.cancel (off_start _)

theorem product_variation (h : Agree n F G) (g : Agree n A B)
    (hu : layer F 0 = 1) (hv : layer B 0 = 1) :
    layer (F*A) n - layer (G*B) n =
      (layer F n-layer G n)+(layer A n-layer B n) := by
  rw [← StanleyM3.Path.layer_sub,show F*A-G*B=(F-G)*B+F*(A-B) by ring,Connected.layer_add,
    layer_left (agree_sub.mpr h),layer_right (agree_sub.mpr g),hu,hv,mul_one,one_mul,
    StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub]

theorem bottom_lead (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (bottom p.b x).P p.raw - layer (bottom p.b y).P p.raw =
      -(p.α x-p.α y) := by
  have he := product_variation (route_agree tr hx hy) (bottom_agree tr hx hy)
    (route_zero ..) (P_zero _)
  rw [← route_factor p hx _ (below_k tr),← route_factor p hy _ (below_k tr),
    show layer x.P p.raw = layer y.P p.raw from q.common _ (below_k tr) x hx y hy,sub_self,route_lead tr hx hy] at he
  linear_combination -he

end StanleyM3.Three
end

-- === StanleyM3.Three.Observations ===
section
/-! Normalize each large mark at its largest common pref through k.
All shorter normalizations will be affine combinations of these. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)
open scoped Classical
variable {q : Alpha a m s c k l h u v} {p z : Record q}

variable {f g : RTree → R[X]} {P : R[X]}

def marksBy (a : ℕ) := (Finset.range (a+1)).filter (fun i => a < 2*i)
def uniformMark (l h : Multiset RTree) (i n : ℕ) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (pderiv i x.Q) (pderiv i y.Q)
def normAt (l h : Multiset RTree) (k i : ℕ) :=
  Nat.findGreatest (uniformMark l h i) k

theorem uniform_at (l h : Multiset RTree) (k i : ℕ) :
    uniformMark l h i (normAt l h k i) :=
  Nat.findGreatest_spec (Nat.zero_le k)
    (show uniformMark l h i 0 from fun _ _ _ _ _ hi => by omega)

theorem joint_all (q : Alpha a m s c k l h u v) :
    Joint l h k m (rawA k) (marksBy a) (rawB (normAt l h k)) := by
  refine raw_moments q (fun _ _ => Nat.findGreatest_le _) ?_ ?_
  · intro i hi
    simpa only [marksBy,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using hi
  exact fun _ hx _ hy _ _ => uniform_at _ _ _ _ _ hx _ hy

inductive Atom (a k : ℕ) (l h : Multiset RTree) : (RTree → R[X]) → Prop
  | one : Atom a k l h (fun _ => 1)
  | original : Atom a k l h (rawA k)
  | marked {i : ℕ} (hi : i ∈ marksBy a) : Atom a k l h (rawB (normAt l h k) i)

inductive Observable (a k : ℕ) (l h : Multiset RTree) : (RTree → R[X]) → Prop
  | atom {f : RTree → R[X]} : Atom a k l h f → Observable a k l h f
  | plus {f g : RTree → R[X]} : Observable a k l h f → Observable a k l h g →
      Observable a k l h (fun z => f z + g z)
  | scale {f : RTree → R[X]} (P : R[X]) : Observable a k l h f → Observable a k l h (fun z => P * f z)
  | congr {f g : RTree → R[X]} : Observable a k l h f → (∀ z ∈ l+h, f z = g z) → Observable a k l h g

theorem bracket_plus {S : Type} [CommRing S] (l h : Multiset RTree) (f g : RTree → S) :
    bracket l h (fun z => f z + g z) = bracket l h f + bracket l h g := by
  simp only [bracket,Multiset.sum_map_add]
  ring

theorem bracket_minus {S : Type} [CommRing S] (l h : Multiset RTree) (f g : RTree → S) :
    bracket l h (fun z => f z - g z) = bracket l h f - bracket l h g := by
  simp only [bracket,Multiset.sum_map_sub]
  ring

theorem atom_joint (q : Alpha a m s c k l h u v) (hf : Atom a k l h f) (hg : Atom a k l h g) :
    X^k ∣ bracket l h (fun z => f z * g z) := by
  have hJ := joint_all q
  have hm := q.three
  have hA : X^k ∣ bracket l h (rawA k) := by simpa using hJ.base (n := 1) (by omega)
  cases hf <;> cases hg
  · simpa using hJ.base (n := 0) (by omega)
  · simpa using hA
  · next h => simpa using hJ.single h (by omega)
  · simpa using hA
  · simpa only [sq] using hJ.base (n := 2) (by omega)
  · next h =>
    simpa only [pow_one,mul_comm] using hJ.alone (n := 1) h (by omega)
  · next h => simpa using hJ.single h (by omega)
  · next h => simpa using hJ.alone (n := 1) h (by omega)
  next i h j h' => exact hJ.pair h h' hm

namespace Observable

theorem test (hf : Observable a k l h f)
    (hh : ∀ T, Atom a k l h T → X^k ∣ bracket l h (fun z => T z * g z)) :
    X^k ∣ bracket l h (fun z => f z * g z) := by
  induction hf with
  | atom h => exact hh _ h
  | plus _ _ h₁ h₂ =>
    simp only [add_mul,bracket_plus]
    exact dvd_add h₁ h₂
  | scale P _ h =>
    simp only [mul_assoc,bracket_mul]
    exact dvd_mul_of_dvd_right h _
  | @congr f f' _ he ih =>
    rw [← bracket_eq (f := fun z => f z*g z) (g := fun z => f' z*g z)
      (fun z hz => congrArg (· * g z) (he z hz))]
    exact ih

theorem joint (q : Alpha a m s c k l h u v) (hf : Observable a k l h f)
    (hg : Observable a k l h g) : X^k ∣ bracket l h (fun z => f z * g z) := by
  apply hf.test
  intro T hT
  rw [show (fun z => T z * g z) = fun z => g z * T z from funext fun _ => mul_comm ..]
  exact hg.test (fun _ h => atom_joint q h hT)

theorem first (q : Alpha a m s c k l h u v) (hf : Observable a k l h f) :
    X^k ∣ bracket l h f := by simpa using hf.joint q (.atom .one)

theorem fixed (a k : ℕ) (l h : Multiset RTree) (P : R[X]) :
    Observable a k l h (fun _ => P) :=
  ((atom Atom.one).scale P).congr (fun _ _ => mul_one _)

theorem minus (hf : Observable a k l h f) (hg : Observable a k l h g) :
    Observable a k l h (fun z => f z - g z) :=
  (hf.plus (hg.scale (-1))).congr (fun _ _ => by ring)

end Observable
end StanleyM3.Three
end

-- === StanleyM3.Three.Normalized ===
section
/-! Shorter normalizations and common scalar multiples of marked
columns are again observable by the moment comparison. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}

variable {f g : RTree → R}

def columnAt (n : ℕ) (f : RTree → R) (z : RTree) := tail n (f z)

theorem restore_tail (he : Agree n F G) :
    wt F - wt G = X^n * (tail n F - tail n G) :=
  skip_sub (by rw [← map_sub];exact agree_iff.mp he)

theorem change_tail (he : Agree d F G) (hn : n ≤ d) :
    tail n F - tail n G = X^(d-n)*(tail d F-tail d G) := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  rw [← restore_tail (he.mono hn),← mul_assoc,← pow_add,Nat.add_sub_of_le hn,← restore_tail he]

theorem scalar_tail (he : Agree n F G) (A : R) :
    tail n (A*F) - tail n (A*G) = wt A*(tail n F-tail n G) := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  rw [← restore_tail ((Agree.refl n A).mul he),mul_left_comm,← restore_tail he,
    map_mul,map_mul,mul_sub]

theorem tail_sub (n : ℕ) (F G : R) : tail n (F-G) = tail n F-tail n G := by
  ext i : 2
  rw [tail_coeff,coeff_sub,tail_coeff,tail_coeff,StanleyM3.Path.layer_sub]

theorem tail_precision (he : Agree (n+i) F G) : X^i ∣ tail n F-tail n G := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,tail_coeff,tail_coeff,he _ (by omega),sub_self]

theorem tail_pure (he : Pure n A) (F : R) : tail n (F*A) = C A * wt F := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  have hh : Agree n (F*A) 0 := (weight_pure he).low.vanish_right _
  have ht : tail n 0 = 0 := by
    ext i : 2
    rw [tail_coeff,coeff_zero,(WeightAt.zero _).value]
  have hs := restore_tail hh
  rw [map_zero,sub_zero,ht,sub_zero] at hs
  rw [← hs,map_mul,he]
  ring

theorem Observable.mark (q : Alpha a m s c k l h u v) (hi : 2*i < a) (hn : n ≤ k)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (markRow i x) (markRow i y)) :
    Observable a k l h (columnAt n (markRow i)) := by
  classical
  let d := normAt l h k (a-i)
  have hd : n ≤ d := by
    refine Nat.le_findGreatest hn ?_
    intro x hx y hy
    rw [← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)]
    exact hc x hx y hy
  have hm : Observable a k l h (columnAt d (markRow i)) := by
    have hu : a-i ∈ marksBy a := by rw [marksBy,Finset.mem_filter,Finset.mem_range]; omega
    apply (Observable.atom (Atom.marked hu)).congr
    intro z hz
    rw [columnAt,markRow,E_eq (q.maximal _ hz)]
    rfl
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let A := tail n (markRow i x) - X^(d-n)*tail d (markRow i x)
  apply ((hm.scale (X^(d-n))).plus (fixed _ _ _ _ A)).congr
  intro z hz
  have he : Agree d (markRow i z) (markRow i x) := by
    rw [markRow,markRow,E_eq (q.maximal _ hz),E_eq (q.maximal _ hx')]
    exact uniform_at _ _ _ _ z hz _ hx'
  unfold A columnAt
  linear_combination -(change_tail he hd)

theorem Observable.scalar (q : Alpha a m s c k l h u v)
    (hf : Observable a k l h (columnAt n f))
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (f x) (f y)) (A : R) :
    Observable a k l h (columnAt n (fun x => A*f x)) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let B := tail n (A*f x) - wt A * tail n (f x)
  apply ((hf.scale (wt A)).plus (fixed _ _ _ _ B)).congr
  intro z hz
  unfold B columnAt
  linear_combination -(scalar_tail (hc z hz x hx') A)

theorem mark_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (markRow p.b x) (markRow p.b y) :=
  ((mark_route p hx).mono p.raw_lt.le).trans
    ((route_agree tr hx hy).trans ((mark_route p hy).mono p.raw_lt.le).symm)

theorem observe (tr : Trail q true p) :
    Observable a k l h (columnAt p.raw (markRow p.b)) :=
  Observable.mark q p.half (below_k tr).le fun _ hx _ hy => mark_agree tr hx hy

end StanleyM3.Three
end

-- === StanleyM3.Three.Quiet ===
section
/-! Absence of a new variation fixes the local mark up to the
negative of the current first coefficient, even if the position
itself is absent. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


def Proceed (p : Record q) := ∃ e ≤ p.raw, p.Next e

structure Quiet (p : Record q) (G : R) : Prop where
  trail : Trail q true p
  room : 2*(p.b+p.raw) < a
  localMark : ∀ x ∈ l+h, E (bottom p.b x) p.raw = G - p.α x

def followMark (p : Record q) := markRow (p.b+p.raw)
def errorMark (p : Record q) (x : RTree) := markRow p.b x - routeProduct p.b x
def corrected (p : Record q) (G : R) (x : RTree) := G * markRow p.b x - followMark p x

theorem no_change (p : Record q) (ha : 2*(p.b+p.raw) < a) (hn : ¬Proceed p)
    (hi : i ≤ p.raw) : Common (l+h) (fun x => code (bottom p.b x) i) := by
  classical
  by_contra hv
  have h₀ : ∃ r, ¬ Common (l+h) (fun x => code (bottom p.b x) r) := ⟨i,hv⟩
  let e := Nat.find h₀
  have he : e ≤ p.raw := (Nat.find_min' h₀ hv).trans hi
  have hp : 0 < e := by
    by_contra! h
    have hz := Nat.find_spec h₀
    rw [show Nat.find h₀ = 0 by omega] at hz
    exact hz fun x _ y _ => by simp [StanleyM3.Path.code,present_zero,upper]
  exact hn ⟨e,he,hp,he.trans p.raw_le,by omega,
    fun j hj => not_not.mp (Nat.find_min h₀ hj),Nat.find_spec h₀⟩

theorem quiet (tr : Trail q true p) (ha : 2*(p.b+p.raw) < a) (hn : ¬Proceed p) :
    ∃ G, Quiet p G := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨E (bottom p.b y) p.raw + p.α y,tr,ha,?_⟩
  intro x hx
  have hs : SameThrough (bottom p.b x) (bottom p.b y) (p.raw-1) := by
    apply (sameThrough_iff ((p.lower_order hx).trans (p.lower_order hy').symm)).mpr
    intro i hi _
    exact no_change p ha hn (by omega) x hx y hy'
  have he := hs.first_eq p.raw_pos (by rw [bottom,p.lower_order hx]; omega)
    (bottom_agree tr hx hy')
  rw [extra_eq (no_change p ha hn le_rfl x hx y hy'),sub_self,add_zero,bottom_lead tr hx hy'] at he
  linear_combination he

theorem alpha_weight (p : Record q) (x : RTree) : Pure p.raw (p.α x) := layer_pure _ _

theorem mark_error (p : Record q) (hx : x ∈ l+h) : Agree p.d (errorMark p x) 0 :=
  agree_sub.mpr (mark_route p hx)

namespace Quiet
variable (w : Quiet p G)
include w

theorem follow (hx : x ∈ l+h) : Agree (p.d+p.raw) (followMark p x)
    (routeProduct p.b x * (G-p.α x)) := by
  rw [← w.localMark _ hx]
  exact return_mark _ hx (by have := w.room;omega)

theorem follow_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (followMark p x) (followMark p y) := by
  have h (z : RTree) : Agree p.raw (p.α z) 0 := (weight_pure (alpha_weight p z)).low
  exact ((w.follow hx).mono (by omega)).trans
    (((route_agree w.trail hx hy).mul ((Agree.refl _ G).sub ((h x).trans (h y).symm))).trans
      ((w.follow hy).mono (by omega)).symm)

theorem observable : Observable a k l h (columnAt p.raw (corrected p G)) := by
  have hf := (observe w.trail).scalar q (fun _ hx _ hy => mark_agree w.trail hx hy) G
  have hb := Observable.mark q w.room (below_k w.trail).le
    (fun _ hx _ hy => w.follow_agree hx hy)
  apply (hf.minus hb).congr
  intro x _
  rw [columnAt,columnAt,columnAt,corrected,followMark,tail_sub]

theorem expansion (hx : x ∈ l+h) :
    Agree (p.d+p.raw) (corrected p G x)
      (routeProduct p.b x * p.α x + G*errorMark p x) := by
  have he := (Agree.refl _ (G*markRow p.b x)).sub (w.follow hx)
  rw [corrected,errorMark]
  convert he using 1
  ring

end Quiet
end StanleyM3.Three
end

-- === StanleyM3.Three.Approximate ===
section
/-! A normalized column may be computed to a shorter precision up
to a common series with nonzero constant coefficient. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g f' g' : RTree → R[X]} {P : R[X]}

def Near (l h : Multiset RTree) (n : ℕ) (f g : RTree → R[X]) : Prop :=
  ∀ x ∈ l+h, X^n ∣ f x - g x

namespace Near

theorem refl (l h : Multiset RTree) (n : ℕ) (f : RTree → R[X]) : Near l h n f f :=
  fun _ _ => by rw [sub_self];exact dvd_zero _

theorem symm (he : Near l h n f g) : Near l h n g f := by
  intro z hz
  rw [← neg_sub]
  exact dvd_neg.mpr (he z hz)

theorem trans (he : Near l h n f g) (hg : Near l h n g f') : Near l h n f f' := by
  intro z hz
  rw [← sub_add_sub_cancel (f z) (g z) (f' z)]
  exact dvd_add (he z hz) (hg z hz)

theorem mul (he : Near l h n f g) (he' : Near l h n f' g') :
    Near l h n (fun z => f z*f' z) (fun z => g z*g' z) := by
  intro z hz
  rw [show f z*f' z-g z*g' z = (f z-g z)*f' z+g z*(f' z-g' z) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (he z hz) _) (dvd_mul_of_dvd_right (he' z hz) _)

theorem signed (he : Near l h n f g) (hz : X^n ∣ bracket l h g) :
    X^n ∣ bracket l h f := by
  have hd (v : Multiset RTree) (hs : ∀ z ∈ v, z ∈ l+h) :
      X^n ∣ (v.map fun z => f z - g z).sum := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons x v ih =>
      rw [Multiset.map_cons,Multiset.sum_cons]
      exact dvd_add (he x (hs _ (Multiset.mem_cons_self ..)))
        (ih fun _ hx => hs _ (Multiset.mem_cons_of_mem hx))
  have hh : X^n ∣ bracket l h (fun z => f z - g z) :=
    dvd_sub (hd l (fun _ hm => Multiset.mem_add.mpr (.inl hm)))
      (hd h (fun _ hm => Multiset.mem_add.mpr (.inr hm)))
  rw [bracket_minus] at hh
  simpa only [sub_add_cancel] using dvd_add hh hz

end Near

def Measured (a k n : ℕ) (l h : Multiset RTree) (f : RTree → R[X]) : Prop :=
  ∃ c : R[X], c.coeff 0 ≠ 0 ∧ ∃ g, Observable a k l h g ∧ Near l h n (fun z => c*f z) g

namespace Measured
variable (q : Alpha a m s c k l h u v)
include q

theorem first (hf : Measured a k n l h f) (hn : n ≤ k) :
    X^n ∣ bracket l h f := by
  obtain ⟨C,hc,g,hg,he⟩ := hf
  have hh := he.signed ((pow_dvd_pow (X:R[X]) hn).trans (hg.first q))
  rw [bracket_mul,mul_comm] at hh
  exact cancel_cost hc hh

theorem joint (hf : Measured a k n l h f) (hg : Measured a k n l h g) (hn : n ≤ k) :
    X^n ∣ bracket l h (fun z => f z*g z) := by
  obtain ⟨C,hc,F,hF,he⟩ := hf
  obtain ⟨D,hd,G,hG,he'⟩ := hg
  have hh := (he.mul he').signed ((pow_dvd_pow (X:R[X]) hn).trans (hF.joint q hG))
  rw [show (fun z => C*f z*(D*g z)) = fun z => C*D*(f z*g z) from
    funext fun _ => mul_mul_mul_comm _ _ _ _,bracket_mul,mul_comm (C*D)] at hh
  apply cancel_cost _ hh
  rw [Obstruction.mul_0]
  exact mul_ne_zero hc hd

theorem square (hf : Measured a k n l h f) (hn : n ≤ k) :
    X^n ∣ bracket l h (fun z => f z^2) := by
  simpa only [sq] using hf.joint q hf hn

end Measured
end StanleyM3.Three
end

-- === StanleyM3.Three.RawTests ===
section
/-! Reduction of the two normalized mark columns to the polynomial
and its product with the leading residue. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem route_approx (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (routeProduct p.b y) (routeProduct (p.b-p.d) x * segmentP p y) := by
  rw [route_segment hy p]
  exact (head_agree tr hy hx).mul (Agree.refl _ _)

theorem mark_approx (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (markRow p.b y) (routeProduct (p.b-p.d) x * segmentP p y) :=
  (mark_route p hy).trans (route_approx tr hx hy)

theorem measured_portion (tr : Trail q true p) :
    Measured a k (p.d-p.raw) l h (portion p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let C := routeProduct (p.b-p.d) x
  let A := tail p.raw (C * segmentP p x) - wt C * portion p x
  refine ⟨wt C,(route_zero _ _).trans_ne one_ne_zero,_,(observe tr).minus
    (Observable.fixed _ _ _ _ A),?_⟩
  intro y hy
  have ht := tail_precision ((mark_approx tr hx' hy).mono
    (show p.raw+(p.d-p.raw) ≤ p.d by have := p.raw_lt;omega))
  have he : tail p.raw (C * segmentP p y) = A + wt C * portion p y := by
    unfold A portion segmentP
    linear_combination scalar_tail (p.raw_agree hy hx') C
  change X^(p.d-p.raw) ∣ tail p.raw (markRow p.b y) - tail p.raw (C*segmentP p y) at ht
  rw [he] at ht
  change X^(p.d-p.raw) ∣ wt C * portion p y - (tail p.raw (markRow p.b y) - A)
  rw [show wt C * portion p y - (tail p.raw (markRow p.b y) - A) =
    -(tail p.raw (markRow p.b y) - (A+wt C * portion p y)) by ring]
  exact dvd_neg.mpr ht

namespace Quiet
variable (w : Quiet p G)
include w

theorem corrected_approx (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (corrected p G y) ((routeProduct (p.b-p.d) x * segmentP p y)*p.α y) := by
  apply ((w.expansion hy).mono (show p.d ≤ p.d+p.raw by omega)).trans
  simpa only [add_zero] using ((route_approx w.trail hx hy).mul (Agree.refl _ (p.α y))).add
    ((mark_error p hy).vanish_right G)

theorem measured_weighted : Measured a k (p.d-p.raw) l h (weighted p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let A := routeProduct (p.b-p.d) x
  refine ⟨wt A,(route_zero _ _).trans_ne one_ne_zero,_,w.observable,?_⟩
  intro y hy
  have ht := tail_precision ((w.corrected_approx hx' hy).symm.mono
    (show p.raw+(p.d-p.raw) ≤ p.d by have := p.raw_lt;omega))
  rw [tail_pure (alpha_weight _ _),map_mul,mul_left_comm] at ht
  exact ht

theorem disjoint_contra (hd : p.disjoint) (he : l.map p.α = h.map p.α) : False := by
  have hn : p.d-p.raw ≤ k := (Nat.sub_le _ _).trans w.trail.small
  have hu := measured_portion w.trail
  have hz := w.measured_weighted
  exact (EndData.mk he (hu.first q hn) (hu.square q hn)
      (hz.joint q hu hn) (hz.square q hn)).impossible hd

end Quiet
end StanleyM3.Three
end

-- === StanleyM3.Three.Tracks ===
section
/-! Coefficients of normalized series as vectors on six signed slots.
Moment equations are finite bilinear convolutions. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev V := Vec Fr 3
abbrev Seq := ℕ → V
abbrev Space := Submodule Fr V
variable {U T Z : Seq} {α β γ : V} {f g : RTree → R[X]}

def track (D : Deck 3 l h) (f : RTree → R[X]) : Seq :=
  fun i => D.col (fun z => (f z).coeff i)

theorem track_level (D : Deck 3 l h) (f : RTree → R) (i j : ℕ) :
    track D (columnAt i f) j = D.level f (i+j) := by
  apply D.col_congr
  intro z _
  rw [columnAt,tail_coeff]

theorem track_product (D : Deck 3 l h) (f g : RTree → R[X]) (i : ℕ) :
    track D (fun z => f z*g z) i =
      ∑ p ∈ antidiagonal i, track D f p.1 * track D g p.2 := by
  funext r
  simp only [track,Deck.col_apply,coeff_mul,map_sum,map_mul,Finset.sum_apply,Pi.mul_apply]

def Paired (k : ℕ) (U T : Seq) :=
  ∀ i < k, (∑ p ∈ antidiagonal i, form Fr 3 (U p.1) (T p.2)) = 0

def Balanced (k : ℕ) (U : Seq) :=
  ∀ i < k, contrast Fr 3 (U i) = 0

theorem balance (D : Deck 3 l h) (hd : X^k ∣ bracket l h f) : Balanced k (track D f) := by
  intro i hi
  rw [track,D.contrast_col,← bracket_coeff,X_pow_dvd_iff.mp hd _ hi,map_zero]

theorem pairing (D : Deck 3 l h) (hd : X^k ∣ bracket l h (fun z => f z*g z)) :
    Paired k (track D f) (track D g) := by
  intro i hi
  have hh := balance D hd i hi
  rw [track_product,map_sum] at hh
  exact hh

theorem paired_at (hp : Paired k U T) (hk : 0 < k) : form Fr 3 (U 0) (T 0) = 0 := by
  simpa using hp 0 hk

def perpendicular (α : V) := (form Fr 3).orthogonal (affineLine α)

theorem mem_perpendicular : β ∈ perpendicular α ↔
    contrast Fr 3 β = 0 ∧ form Fr 3 α β = 0 := by
  rw [perpendicular,LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h => ⟨?_,h α (index_line _)⟩,?_⟩
  · simpa only [form_apply,one_mul] using h _ (base_line _)
  rintro ⟨hc,hf⟩ v hv
  obtain ⟨a,b,rfl⟩ := line_mem.mp hv
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hf,form_apply,one_mul,hc,smul_zero,smul_zero,zero_add]

theorem perp_pair (hu : β ∈ affineLine α) (hv : γ ∈ perpendicular α) :
    form Fr 3 β γ = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hv _ hu

theorem perp_base (ha : contrast Fr 3 α = 0) : (1:V) ∈ perpendicular α := by
  rw [mem_perpendicular,form_apply,mul_one,ha]
  exact ⟨contrast_one _ _,rfl⟩

theorem first_perp (hz : Balanced k U) (hp : Paired k Z U)
    (hZ : ∀ i < n, Z i ∈ affineLine (Z 0)) (hn : n ≤ k) (hi : i < n) :
    U i ∈ perpendicular (Z 0) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    refine mem_perpendicular.mpr ⟨hz _ (by omega),?_⟩
    have he := hp i (by omega)
    rw [sum_eq_single_of_mem (0,i) (by simp)] at he
    · exact he
    rintro ⟨p,q⟩ h hne
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
    exact perp_pair (hZ p (by omega)) (ih q (by omega) (by omega))

end StanleyM3.Three
end

-- === StanleyM3.Three.Isotropic ===
section
/-! On the six slots, an isotropic three-space coincides with its own
orthogonal complement. The first vector need only be nonconstant. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Submodule Module
variable {α β γ : V} {W : Space} {U T Z : Seq}

def Nonconstant (α : V) := ∀ c : Fr, α ≠ c • (1:V)
def Isotropic (W : Space) := ∀ x ∈ W, ∀ y ∈ W, form Fr 3 x y = 0

structure Contains (W : Space) (α : V) (U T : Seq) (n : ℕ) : Prop where
  one : (1:V) ∈ W
  first : α ∈ W
  extra : T 0 ∈ W
  head : ∀ i < n, U i ∈ W

theorem plane_iso (ha : α ∈ perpendicular α) (hb : β ∈ perpendicular α)
    (hh : form Fr 3 β β = 0) : Isotropic (affinePlane α β) := by
  have h₁ := perp_base (mem_perpendicular.mp ha).1
  have hz (z : V) (hz : z ∈ affinePlane α β) :
      z ∈ perpendicular α ∧ form Fr 3 β z = 0 := by
    obtain ⟨x,y,w,rfl⟩ := plane_mem.mp hz
    refine ⟨add_mem (add_mem (Submodule.smul_mem _ _ hb)
      (Submodule.smul_mem _ _ ha)) (Submodule.smul_mem _ _ h₁),?_⟩
    rw [map_add,map_add,map_smul,map_smul,map_smul,hh,form_symm β α,
      (mem_perpendicular.mp hb).2,form_apply,mul_one,(mem_perpendicular.mp hb).1]
    simp
  intro x hx y hy
  obtain ⟨hp,hβ⟩ := hz y hy
  obtain ⟨r,s,t,rfl⟩ := plane_mem.mp hx
  rw [map_add,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,hβ,
    (mem_perpendicular.mp hp).2,form_apply,one_mul,(mem_perpendicular.mp hp).1]
  simp

theorem full_plane (ha : Nonconstant α) (hb : β ∉ affineLine α)
    (hv : Isotropic (affinePlane α β)) :
    affinePlane α β = (form Fr 3).orthogonal (affinePlane α β) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hx => hv _ hx _ hz
  have hn : α ∉ Fr ∙ (1:V) := fun h => by
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h
    exact ha c hc.symm
  have hx : Fr ∙ (1:V) < affineLine α :=
    lt_of_le_not_ge (Submodule.span_mono (by simp)) (fun h => hn (h (index_line _)))
  have hy : affineLine α < affinePlane α β :=
    lt_of_le_not_ge (line_plane _ _) (fun h => hb (h (second_plane _ _)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hx
  have h₂ := Submodule.finrank_lt_finrank_of_lt hy
  rw [finrank_span_singleton (one_ne_zero : (1:V) ≠ 0)] at h₁
  have h₃ : 3 ≤ finrank Fr (affinePlane α β) := (Nat.succ_le_succ h₁).trans h₂
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  omega

theorem complete_plane (ha : Nonconstant α) (hb : β ∉ affineLine α)
    (hv : Isotropic (affinePlane α β)) (hp : γ ∈ perpendicular α)
    (he : form Fr 3 β γ = 0) : γ ∈ affinePlane α β := by
  rw [full_plane ha hb hv,LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  obtain ⟨r,s,t,rfl⟩ := plane_mem.mp hx
  rw [map_add,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,he,
    (mem_perpendicular.mp hp).2,form_apply,one_mul,(mem_perpendicular.mp hp).1]
  simp

end StanleyM3.Three
end

-- === StanleyM3.Three.Cover ===
section
/-! Instead of splitting a binary quadratic form, use the first
coefficient outside the isotropic line. The convolution at that index
plus each successive index forces the next coefficient into the plane. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {α : V} {U T : Seq}

theorem first_null (hr : r < n) (hn : 2*n ≤ k) (hs : Paired k U U)
    (hU : ∀ i < 2*n, U i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α) :
    form Fr 3 (U r) (U r) = 0 := by
  have he := hs (r+r) (by omega)
  rw [sum_eq_single_of_mem (r,r) (by simp)] at he
  · exact he
  rintro ⟨i,j⟩ h hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  change form Fr 3 (U i) (U j) = 0
  by_cases hi : i < r
  · exact perp_pair (hl i hi) (hU j (by omega))
  rw [form_symm]
  exact perp_pair (hl j (by omega)) (hU i (by omega))

theorem next_null (ha : Nonconstant α) (hn : 2*n ≤ k) (hs : Paired k U U)
    (hU : ∀ i < 2*n, U i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α)
    (hh : U r ∉ affineLine α) (hv : Isotropic (affinePlane α (U r)))
    (hi : i < n) : U i ∈ affinePlane α (U r) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_trichotomy i r with h|h|h
    · exact line_plane _ _ (hl i h)
    · rw [h];exact second_plane _ _
    apply complete_plane ha hh hv (hU i (by omega))
    have he := hs (r+i) (by omega)
    rw [← add_sum_erase _ _ (show (r,i) ∈ antidiagonal (r+i) by simp),
      sum_eq_single_of_mem (i,r) (by simp [Nat.add_comm,h.ne'])] at he
    · change form Fr 3 (U r) (U i) + form Fr 3 (U i) (U r) = 0 at he
      rw [form_symm (U i),← two_mul] at he
      exact (mul_eq_zero.mp he).resolve_left two_ne_zero
    rintro ⟨j,t⟩ h₁ h₂
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at h₁ h₂
    change form Fr 3 (U j) (U t) = 0
    by_cases hj : j < r
    · exact perp_pair (hl j hj) (hU t (by omega))
    by_cases ht : t < r
    · rw [form_symm]
      exact perp_pair (hl t ht) (hU j (by omega))
    exact hv _ (ih j (by omega) (by omega)) _ (ih t (by omega) (by omega))

theorem extra_null (hr : r < n) (hn : n ≤ k) (hs : Paired k U T)
    (hT : ∀ i < n, T i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α) :
    form Fr 3 (U r) (T 0) = 0 := by
  have he := hs r (by omega)
  rw [sum_eq_single_of_mem (r,0) (by simp)] at he
  · exact he
  rintro ⟨i,j⟩ h hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  exact perp_pair (hl i (by omega)) (hT j (by omega))

theorem isotropic_cover (ha : Nonconstant α) (hp : 0 < n) (hn : 2*n ≤ k)
    (hs : Paired k U U) (ht : Paired k U T) (hv : Paired k T T)
    (hα : α ∈ perpendicular α) (hU : ∀ i < 2*n, U i ∈ perpendicular α)
    (hT : ∀ i < n, T i ∈ perpendicular α) :
    ∃ W, Isotropic W ∧ Contains W α U T n := by
  classical
  by_cases hl : ∀ i < n, U i ∈ affineLine α
  · exact ⟨affinePlane α (T 0),plane_iso hα (hT 0 hp) (paired_at hv (by omega)),
      base_plane _ _,first_plane _ _,second_plane _ _,fun i hi => line_plane _ _ (hl i hi)⟩
  push Not at hl
  let r := Nat.find hl
  obtain ⟨hr,hh⟩ := Nat.find_spec hl
  have h₀ (i) (hi : i < r) : U i ∈ affineLine α :=
    not_not.mp (fun he => Nat.find_min hl hi ⟨hi.trans hr,he⟩)
  have h₁ := first_null hr hn hs hU h₀
  have h₂ := plane_iso hα (hU r (by omega)) h₁
  exact ⟨affinePlane α (U r),h₂,base_plane _ _,first_plane _ _,
    complete_plane ha hh h₂ (hT 0 hp) (extra_null hr (by omega) ht hT h₀),
    fun _ hi => next_null ha hn hs hU h₀ hh h₂ hi⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.Cubic ===
section
/-! The coefficient of weight r in the square of the corrected
column isolates the third moment. The control range is n=min(d-r,r). -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {U T Z : Seq}

structure TestData (k r n : ℕ) (U T Z : Seq) : Prop where
  pos : 0 < n
  width : n ≤ r
  room : r < k
  vary : Nonconstant (Z 0)
  balU : Balanced k U
  balT : Balanced k T
  balZ : Balanced k Z
  UU : Paired k U U
  UT : Paired k U T
  TT : Paired k T T
  ZU : Paired k Z U
  ZT : Paired k Z T
  ZZ : Paired k Z Z
  early : ∀ i < n, Z i ∈ affineLine (Z 0)
  controlled : ∀ W, Contains W (Z 0) U T n →
    (∀ i < r, Z i ∈ W) ∧ Z r - Z 0 ^ 2 ∈ W
  long : 2*n ≤ r → ∀ i < 2*n, U i ∈ perpendicular (Z 0)

namespace TestData
variable (w : TestData k r n U T Z)
include w

theorem n_le : n ≤ k := w.width.trans w.room.le
theorem positive : 0 < r := w.pos.trans_le w.width
theorem nonempty : 0 < k := w.positive.trans w.room

theorem first : contrast Fr 3 (Z 0) = 0 := w.balZ 0 w.nonempty
theorem second : form Fr 3 (Z 0) (Z 0) = 0 := paired_at w.ZZ w.nonempty
theorem self : Z 0 ∈ perpendicular (Z 0) := mem_perpendicular.mpr ⟨w.first,w.second⟩

theorem extra (hi : i < n) : T i ∈ perpendicular (Z 0) :=
  first_perp w.balT w.ZT w.early w.n_le hi

theorem short : Contains (perpendicular (Z 0)) (Z 0) U T n :=
  ⟨perp_base w.first,w.self,w.extra w.pos,
    fun _ hi => first_perp w.balU w.ZU w.early w.n_le hi⟩

theorem middle_zero (hi : 0 < i) (hj : 0 < j) (he : i+j = r) :
    form Fr 3 (Z i) (Z j) = 0 := by
  by_cases hh : 2*n ≤ r
  · obtain ⟨W,hW,hc⟩ := isotropic_cover w.vary w.pos (hh.trans w.room.le)
      w.UU w.UT w.TT w.self (w.long hh) (fun _ hi => w.extra hi)
    exact hW _ ((w.controlled W hc).1 _ (by omega)) _ ((w.controlled W hc).1 _ (by omega))
  have hp := (w.controlled _ w.short).1
  by_cases hl : i < n
  · exact perp_pair (w.early i hl) (hp j (by omega))
  rw [form_symm]
  exact perp_pair (w.early j (by omega)) (hp i (by omega))

theorem last : form Fr 3 (Z 0) (Z r) = 0 := by
  have he := w.ZZ r w.room
  rw [← add_sum_erase _ _ (show (0,r) ∈ antidiagonal r by simp),
    sum_eq_single_of_mem (r,0) (by simp [w.positive.ne'])] at he
  · change form Fr 3 (Z 0) (Z r) + form Fr 3 (Z r) (Z 0) = 0 at he
    rw [form_symm (Z r),← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  rintro ⟨i,j⟩ h hne
  simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  exact w.middle_zero (by omega) (by omega) h.2

theorem cubic : contrast Fr 3 (Z 0 ^ 3) = 0 := by
  have he := (mem_perpendicular.mp (w.controlled _ w.short).2).2
  rw [map_sub,w.last,zero_sub,neg_eq_zero,form_apply,← pow_succ'] at he
  exact he

theorem matched (D : Deck 3 l h) {f : RTree → R} (he : Z 0 = D.col f) :
    l.map f = h.map f := by
  apply all_powers D
  intro j hj
  apply emb_injective
  rw [← D.contrast_col,map_zero,show D.col (fun z => f z ^ j) = D.col f ^ j from
    map_pow D.col f j,← he]
  interval_cases j
  · rw [pow_zero,contrast_one]
  · rw [pow_one,w.first]
  · rw [sq];exact w.second
  exact w.cubic

end TestData
end StanleyM3.Three
end

-- === StanleyM3.Three.Held ===
section
/-! Propagate a linear constraint on coefficient vectors through
fixed factors and through products in which at most one factor can
vary at each weight. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D : Deck 3 l h} {W : Space} {f g : RTree → R}

def Held (D : Deck 3 l h) (W : Space) (n : ℕ) (f : RTree → R) : Prop :=
  ∀ i < n, D.level f i ∈ W

def Same (l h : Multiset RTree) (n : ℕ) (f : RTree → R) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (f x) (f y)

theorem Same.scalar (hc : Same l h n f) (D : Deck 3 l h) (hi : i < n) :
    ∃ c : Fr, D.level f i = c • (1:V) :=
  D.col_common (fun x hx y hy => hc x hx y hy i hi)

theorem Same.held (hc : Same l h n f) (D : Deck 3 l h) (h₁ : (1:V) ∈ W) : Held D W n f := by
  intro i hi
  obtain ⟨c,hc⟩ := hc.scalar D hi
  rw [hc]
  exact W.smul_mem _ h₁

theorem linear_common (D : Deck 3 l h) (h₁ : (1:V) ∈ W) (hc : Common (l+h) f) :
    D.col f ∈ W := by
  obtain ⟨c,he⟩ := D.col_common hc
  rw [he]
  exact W.smul_mem c h₁

theorem linear_shift (D : Deck 3 l h) (h₁ : (1:V) ∈ W)
    (he : ∀ x ∈ l+h, ∀ y ∈ l+h, f x - f y = g x - g y)
    (hg : D.col g ∈ W) : D.col f ∈ W := by
  have hc : Common (l+h) (fun z => f z - g z) := by
    intro x hx y hy
    linear_combination he x hx y hy
  have hh := linear_common D h₁ hc
  rw [show D.col (fun z => f z - g z) = D.col f - D.col g from map_sub D.col f g] at hh
  exact (W.sub_mem_iff_left hg).mp hh

theorem space_common (D : Deck 3 l h) (h₁ : (1:V) ∈ W) (hc : Common (l+h) f) :
    D.InSpace W f :=
  fun _ => linear_common D h₁ (fun _ hx _ hy => congrArg (layer · _) (hc _ hx _ hy))

theorem space_layer (D : Deck 3 l h) (hc : ∀ x ∈ l+h, Pure n (f x))
    (hf : D.col f ∈ W) : D.InSpace W f := by
  intro i
  by_cases he : i = n
  · rw [he,D.level_top (f := f) (g := f) (fun _ hx => weight_pure (hc _ hx))]
    exact hf
  have hh : D.level f i = 0 := by
    funext z
    rw [Deck.level,Deck.col_apply,layer_pure_zero (hc _ (D.mem z)) he,map_zero]
    rfl
  rw [hh];exact W.zero_mem

namespace Held

theorem mono (hh : Held D W n f) (hi : i ≤ n) : Held D W i f :=
  fun j hj => hh j (hj.trans_le hi)

theorem congr (hh : Held D W n f) (he : ∀ z ∈ l+h, Agree n (f z) (g z)) :
    Held D W n g := fun _ hi => by rw [← D.level_congr he hi];exact hh _ hi

theorem fixed (hh : Held D W n f) (A : R) : Held D W n (fun z => A*f z) := by
  intro i hi
  rw [D.level_scalar]
  apply Submodule.sum_mem
  rintro ⟨d,r⟩ hd
  have : d+r=i := mem_antidiagonal.mp hd
  exact W.smul_mem _ (hh r (by omega))

theorem add (hf : Held D W n f) (hg : Held D W n g) : Held D W n (fun z => f z+g z) := by
  intro i hi
  rw [D.level_add]
  exact W.add_mem (hf i hi) (hg i hi)

theorem sub (hf : Held D W n f) (hg : Held D W n g) : Held D W n (fun z => f z-g z) := by
  intro i hi
  rw [D.level_sub]
  exact W.sub_mem (hf i hi) (hg i hi)

theorem mul (hf : Held D W n f) (hg : Held D W n g)
    (hu : Same l h i f) (hv : Same l h j g) (hn : n ≤ i+j) :
    Held D W n (fun z => f z*g z) := by
  intro r hr
  rw [D.level_mul]
  apply Submodule.sum_mem
  rintro ⟨s,t⟩ hs
  have hst : s+t=r := mem_antidiagonal.mp hs
  by_cases he : s < i
  · obtain ⟨c,hc⟩ := hu.scalar D he
    rw [hc,smul_mul_assoc,one_mul]
    exact W.smul_mem _ (hg t (by omega))
  obtain ⟨c,hc⟩ := hv.scalar D (i := t) (by omega)
  rw [hc,mul_smul_comm,mul_one]
  exact W.smul_mem _ (hf s (by omega))

end Held
end StanleyM3.Three
end

-- === StanleyM3.Three.RouteSpace ===
section
/-! Earlier segments vary late enough that one variable layer at a
time suffices. Recover each segment by cancelling a common unit. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space}

def signal (p : Record q) := columnAt p.raw (markRow p.b)
def Absorbs (a k n : ℕ) (D : Deck 3 l h) (W : Space) :=
  ∀ f, Observable a k l h f → ∀ i < n, track D f i ∈ W

theorem signal_level (p : Record q) (D : Deck 3 l h) (i : ℕ) :
    track D (signal p) i = D.level (markRow p.b) (p.raw+i) := track_level ..

theorem route_initial (p : Record q) (D : Deck 3 l h) (hi : i < p.d) :
    D.level (markRow p.b) i = D.level (routeProduct p.b) i :=
  D.level_congr (fun _ hx => mark_route p hx) hi

theorem initial_segment (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hu : ∀ i < n, track D (signal p) i ∈ W) {r : ℕ} (hr : r ≤ p.d)
    (hn : r ≤ p.raw + n) : Held D W r (segmentP p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have hm : Held D W r (markRow p.b) := by
    intro i hi
    by_cases he : i < p.raw
    · exact Same.held (f := markRow p.b) (n := p.raw)
        (fun _ hz _ hy => mark_agree tr hz hy) D h₁ i he
    have hh := hu (i-p.raw) (by omega)
    rwa [signal_level,Nat.add_sub_of_le (by omega)] at hh
  have he := hm.congr (g := fun z => routeProduct (p.b-p.d) x * segmentP p z)
    (fun _ hz => (mark_approx tr hx' hz).mono hr)
  exact fun _ hi => D.cancel_fixed (route_zero ..) he hi

theorem segment_space (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hu : ∀ i < n, track D (signal p) i ∈ W) (hn : p.d ≤ p.raw + n) :
    D.InSpace W (segmentP p) := by
  intro i
  by_cases hi : i < p.d
  · exact initial_segment tr h₁ hu le_rfl hn i hi
  have he : D.level (segmentP p) i = 0 := by
    funext v
    rw [Deck.level,Deck.col_apply,layer,segmentP,coeff_eq_zero_of_natDegree_lt
      ((p.seg (D.tree v)).P_degree.trans_le ((p.order (D.mem v)).trans_le (not_lt.mp hi))),map_zero]
    rfl
  rw [he];exact W.zero_mem

theorem initial_head (p : Record q) (hb : p.b = k) (D : Deck 3 l h) (h₁ : (1:V) ∈ W) :
    D.InSpace W (routeProduct (p.b-p.d)) := by
  apply space_common D h₁
  intro x hx y hy
  rw [routeProduct,routeProduct,Path.product,Path.product,initial_path p hb hx hy]

theorem old_route (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hw : Absorbs a k n D W) (hd : d ≤ p.raw) (hn : n ≤ d) :
    Held D W (d+n) (routeProduct p.b) := by
  induction tr with
  | initial p hb =>
    have tr : Trail q true p := .initial p hb
    have he : Held D W (d+n) (routeProduct (p.b-p.d)) :=
      fun i _ => initial_head p hb D h₁ i
    have hf : Held D W (d+n) (segmentP p) := by
      by_cases h : p.d ≤ d+n
      · exact fun i _ => segment_space tr h₁ (hw _ (observe tr)) (by omega) i
      exact initial_segment tr h₁ (hw _ (observe tr)) (by omega) (by omega)
    apply (he.mul hf (i := p.d) (j := p.raw)
      (fun _ hx _ hy => head_agree tr hx hy) (fun _ hx _ hy => p.raw_agree hx hy)
      (by have := p.raw_lt;omega)).congr
    intro z hz;rw [route_segment hz p];exact Agree.refl _ _
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨C,_,hc⟩ := w.route_step
    have he : Held D W (d+n) (routeProduct (z.b-z.d)) := by
      apply ((ih (hd.trans (z.raw_lt.le.trans w.descending))).fixed C).congr
      intro x hx; rw [hc x hx];exact Agree.refl _ _
    have hf : Held D W (d+n) (segmentP z) := by
      by_cases h : z.d ≤ d+n
      · exact fun i _ => segment_space w.trail h₁ (hw _ (observe w.trail)) (by omega) i
      exact initial_segment w.trail h₁ (hw _ (observe w.trail)) (by omega) (by omega)
    apply (he.mul hf (i := z.d) (j := z.raw)
      (fun _ hx _ hy => head_agree w.trail hx hy) (fun _ hx _ hy => z.raw_agree hx hy)
      (by have := z.raw_lt;omega)).congr
    intro x hx;rw [route_segment hx z];exact Agree.refl _ _

theorem head_space (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hw : Absorbs a k n D W) (hn : n ≤ p.d) :
    Held D W (p.d+n) (routeProduct (p.b-p.d)) := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · exact fun i _ => initial_head p he D h₁ i
  obtain ⟨C,_,hc⟩ := w.route_step
  apply ((old_route w.old h₁ hw w.descending hn).fixed C).congr
  intro x hx;rw [hc _ hx];exact Agree.refl _ _

end StanleyM3.Three
end

-- === StanleyM3.Three.LocalError ===
section
/-! The local completion error is linear in the current omitted
coefficients and one extra column. The latter is the first omitted
layer at the original failure or the previous normalized mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space} {f : RTree → RTree}

def localError (f : RTree → RTree) (i : ℕ) (x : RTree) :=
  E (f x) i - routeProduct i (f x)

theorem space_sub {f g : RTree → R} (hf : D.InSpace W f) (hg : D.InSpace W g) :
    D.InSpace W (fun x => f x - g x) := by
  intro i
  rw [D.level_sub]
  exact W.sub_mem (hf _) (hg _)

theorem local_error (p : Record q) (P : List RTree) (hi : 0 < i)
    (hp : ∀ x ∈ l+h, Present (f x) i)
    (ha : ∀ x ∈ l+h, 2*i < (f x).order)
    (hu : ∀ x ∈ l+h, upper (f x) i = Path.plug P (p.seg x))
    (hr : ∀ x ∈ l+h, route (f x) i = P ++ [p.seg x])
    (he : Common (l+h) (fun x => StanleyM3.Path.earlier (f x) i))
    (h₁ : (1:V) ∈ W) (hs : D.InSpace W (segmentP p))
    (hc : D.col (fun x => layer (f x).P i) ∈ W) :
    D.InSpace W (localError f i) := by
  have hh := space_common D h₁ he
  have hb := space_layer D (f := fun x => layer (f x).P i)
    (fun _ _ => layer_pure _ i) hc
  have hv : D.InSpace W (fun x => (upper (f x) i).P) := by
    apply (Deck.InSpace.path (Y := p.seg) hs (fun _ hx => p.order hx) P).congr
    intro x hx
    rw [hu _ hx]
  have hq := hv.attach (n := i) (fun _ hx => (hp _ hx).upper_order hi)
  apply (space_sub ((hh.add hb).add hq) (hs.fixed (off P))).congr
  intro x hx
  rw [localError,firstmark _ hi (ha _ hx),ite_eq_left (hp _ hx),routeProduct,Path.product,
    hr _ hx,off_append,off_single]
  rfl

theorem lead_signal (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (markRow p.b x) p.raw - layer (markRow p.b y) p.raw = p.α x - p.α y := by
  rw [mark_route p hx _ p.raw_lt,mark_route p hy _ p.raw_lt,route_lead tr hx hy]

theorem lead_member (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hc : track D (signal p) 0 ∈ W) : D.col p.α ∈ W := by
  rw [signal_level,Nat.add_zero] at hc
  exact linear_shift D h₁ (fun _ hx _ hy => (lead_signal tr hx hy).symm) hc

def Supplies (p : Record q) (D : Deck 3 l h) (T : RTree → R[X]) :=
  Observable a k l h T ∧ ∀ W : Space, (1:V) ∈ W → track D T 0 ∈ W →
    D.InSpace W (segmentP p) → Held D W (p.d+p.raw) (errorMark p)

theorem initial_supply (p : Record q) (hb : p.b = k) (D : Deck 3 l h) :
    Supplies p D (rawA k) := by
  refine ⟨.atom .original,?_⟩
  intro W h₁ hc hs
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  let P := route y (p.b-p.d)
  have he : D.col (fun x => layer (id x : RTree).P p.b) ∈ W := by
    have hh : track D (rawA k) 0 = D.col (fun x => layer (id x : RTree).P p.b) := by
      change track D (columnAt k Q) 0 = _
      rw [track_level,Nat.add_zero,hb]
      apply D.col_congr
      intro z hz
      exact truncate_Q z k (by rw [q.maximal _ hz];have := q.half;omega)
    rwa [← hh]
  have hu (x) (hx : x ∈ l+h) : upper (id x) p.b = Path.plug P (p.seg x) := by
    rw [id,(p.segment_eq hx).2.2.2,initial_path p hb hx hy']
  have hr (x) (hx : x ∈ l+h) : route (id x) p.b = P ++ [p.seg x] := by
    rw [id,(p.segment_eq hx).1,initial_path p hb hx hy']
  have hv : Common (l+h) (fun x => StanleyM3.Path.earlier (id x) p.b) := by
    rw [hb]
    exact q.failure.common_earlier q.maximal
  have hq := local_error p P p.b_pos (f := id) (fun _ hx => p.present hx)
    (fun _ hx => p.half.trans_eq (q.maximal _ hx).symm) hu hr hv h₁ hs he
  exact fun i _ => hq i

end StanleyM3.Three
end

-- === StanleyM3.Three.Previous ===
section
/-! For a later record the previous branch is large enough that
its first outer completion has not yet been reached. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space}

namespace Step
variable (w : Step p z)
include w

theorem bottom_layer (h₁ : (1:V) ∈ W) (hc : track D (signal p) 0 ∈ W) :
    D.col (fun x => layer (bottom p.b x).P (z.b-p.b)) ∈ W := by
  rcases w.tight.eq_or_lt with he|he
  · rw [he]
    have hα := lead_member w.old h₁ hc
    have hβ : D.col (fun x => -p.α x) ∈ W := by
      rw [show D.col (fun x => -p.α x) = -D.col p.α from map_neg D.col p.α]
      exact W.neg_mem hα
    apply linear_shift D h₁ _ hβ
    intro x hx y hy
    rw [bottom_lead w.old hx hy];ring
  exact linear_common D h₁ fun _ hx _ hy => bottom_agree w.old hx hy _ he

theorem local_space (h₁ : (1:V) ∈ W) (hc : track D (signal p) 0 ∈ W)
    (hs : D.InSpace W (segmentP z)) :
    D.InSpace W (localError (bottom p.b) (z.b-p.b)) := by
  obtain ⟨P,hP⟩ := w.bridge
  have ha := z.half
  have hb := w.lt
  have hu (x) (hx : x ∈ l+h) : 2*(z.b-p.b) < (bottom p.b x).order := by
    rw [bottom,p.lower_order hx]; omega
  apply local_error z P w.next.pos (fun _ hx => w.next.actual (by omega) hx) hu
    (fun _ hx => (hP _ hx).2.2) (fun _ hx => (hP _ hx).2.1) _ h₁ hs (w.bottom_layer h₁ hc)
  intro x hx y hy
  exact (w.next.through hx hy).earlier_eq (hu _ hx) ((bottom_agree w.old hx hy).mono w.tight)

theorem path_product (hx : x ∈ l+h) :
    routeProduct z.b x = routeProduct p.b x * routeProduct (z.b-p.b) (bottom p.b x) := by
  have ha := z.half
  have hb := w.lt
  have he := (local_route (p.present hx) (w.next.actual (by omega) hx)
    (by rw [q.maximal x hx];omega)).1
  rw [show p.b+(z.b-p.b)=z.b by omega] at he
  rw [routeProduct,Path.product,he,off_append]
  rfl

theorem before_completion (hx : x ∈ l+h) :
    Agree (z.d+z.raw) (errorMark z x)
      (routeProduct p.b x * localError (bottom p.b) (z.b-p.b) x) := by
  have h₁ := w.size
  have h₂ := w.lower
  have h₃ := z.raw_lt
  have ha := z.half
  have hb := w.lt
  have he := return_mark p hx (e := z.b-p.b) (by omega)
  rw [show p.b+(z.b-p.b)=z.b by omega] at he
  rw [errorMark,w.path_product hx,localError,mul_sub]
  exact (he.mono (by omega)).sub (Agree.refl _ _)

theorem local_low (hx : x ∈ l+h) :
    Agree z.d (localError (bottom p.b) (z.b-p.b) x) 0 := by
  have he := ((w.before_completion hx).symm.mono (Nat.le_add_right _ _)).trans (mark_error z hx)
  apply Agree.cancel (H := routeProduct p.b x) _ (off_start _)
  rwa [zero_mul,mul_comm]

theorem supply (D : Deck 3 l h) : Supplies z D (signal p) := by
  refine ⟨observe w.old,?_⟩
  intro W h₁ hc hs
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  have hh := (w.local_space h₁ hc hs).fixed (routeProduct p.b y)
  have he : Held D W (z.d+z.raw)
      (fun x => routeProduct p.b y * localError (bottom p.b) (z.b-p.b) x) := fun i _ => hh i
  apply he.congr
  intro x hx
  have hm := mul_vanish (w.local_low hx)
    ((route_agree w.old hy' hx).mono (z.raw_lt.le.trans w.descending))
  rw [mul_comm,mul_comm (localError ..)] at hm
  exact hm.trans (w.before_completion hx).symm

end Step

theorem supply (tr : Trail q true p) (D : Deck 3 l h) : ∃ T, Supplies p D T := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · exact ⟨_,initial_supply p he D⟩
  exact ⟨_,w.supply D⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.Correction ===
section
/-! The normalized corrected column has leading term α. At weight
h its sole uncontrolled term is α². -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space} {T : RTree → R[X]}

def reach (p : Record q) := min (p.d-p.raw) p.raw
def probe (p : Record q) (G : R) := columnAt p.raw (corrected p G)
def residue (p : Record q) (D : Deck 3 l h) := D.col p.α
def noise (p : Record q) (G : R) (D : Deck 3 l h) (i : ℕ) :=
  D.level (fun x => G * errorMark p x) (p.raw+i)

theorem reach_pos (p : Record q) : 0 < reach p :=
  lt_min (Nat.sub_pos_of_lt p.raw_lt) p.raw_pos

theorem reach_le (p : Record q) : reach p ≤ p.raw := min_le_right ..

theorem noise_zero (p : Record q) (G : R) (D : Deck 3 l h) (hi : p.raw+i < p.d) :
    noise p G D i = 0 :=
  D.level_low (fun _ hx => (mark_error p hx).vanish_right G) hi

theorem varying_residue (p : Record q) (D : Deck 3 l h) : Nonconstant (residue p D) :=
  fun _ he => p.raw_change (D.common_of_col he)

theorem route_constant (tr : Trail q true p) (D : Deck 3 l h) (hi : i < p.raw) :
    ∃ c : Fr, D.level (routeProduct p.b) i = c • (1:V) :=
  Same.scalar (n := p.raw) (fun _ hx _ hy => route_agree tr hx hy) D hi

theorem route_residue (tr : Trail q true p) (D : Deck 3 l h) :
    ∃ c : Fr, D.level (routeProduct p.b) p.raw = residue p D + c • (1:V) := by
  have hc : Common (l+h) (fun x => layer (routeProduct p.b x) p.raw - p.α x) := by
    intro x hx y hy
    linear_combination route_lead tr hx hy
  obtain ⟨c,he⟩ := D.col_common hc
  refine ⟨c,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  exact (map_sub D.col (fun x => layer (routeProduct p.b x) p.raw) p.α).symm.trans he

namespace Quiet
variable (w : Quiet p G)
include w

theorem probe_level (D : Deck 3 l h) (hi : i < p.d) :
    track D (probe p G) i =
    residue p D * D.level (routeProduct p.b) i + noise p G D i := by
  rw [probe,track_level,D.level_congr (fun z hz => w.expansion hz) (by omega),
    D.level_add,show (fun x => routeProduct p.b x * p.α x) =
    (fun x => p.α x * routeProduct p.b x) from funext fun _ => mul_comm ..,
    D.level_pure (f := p.α) (fun x _ => alpha_weight p x)]
  rfl

theorem probe_zero (D : Deck 3 l h) :
    track D (probe p G) 0 = residue p D := by
  have hz : D.level (routeProduct p.b) 0 = 1 := by
    funext i
    rw [Deck.level,Deck.col_apply,route_zero,map_one];rfl
  rw [w.probe_level D (p.raw_pos.trans p.raw_lt),hz,mul_one,
    noise_zero _ _ _ (by simpa using p.raw_lt),add_zero]

theorem probe_early (D : Deck 3 l h) (hi : i < reach p) :
    track D (probe p G) i ∈ affineLine (residue p D) := by
  have hn := hi.trans_le (reach_le p)
  have hd := p.raw_lt
  obtain ⟨c,hc⟩ := route_constant w.trail D hn
  rw [w.probe_level D (by omega),hc,noise_zero _ _ _ (by unfold reach at hi;omega),
    mul_smul_comm,mul_one,add_zero]
  exact Submodule.smul_mem _ _ (index_line _)


theorem noise_held (ht : Supplies p D T)
    (hc : Contains W (residue p D) (track D (signal p)) (track D T) (reach p))
    (hi : i ≤ p.raw) : noise p G D i ∈ W := by
  have hd := p.raw_lt
  by_cases he : p.raw + i < p.d
  · rw [noise_zero _ _ _ he];exact W.zero_mem
  have hs := segment_space w.trail hc.one hc.head (by unfold reach;omega)
  exact (ht.2 W hc.one hc.extra hs).fixed G (p.raw+i) (by omega)

theorem probe_control (ht : Supplies p D T)
    (hc : Contains W (residue p D) (track D (signal p)) (track D T) (reach p)) :
    (∀ i < p.raw, track D (probe p G) i ∈ W) ∧
      track D (probe p G) p.raw - residue p D ^ 2 ∈ W := by
  constructor
  · intro i hi
    obtain ⟨c,he⟩ := route_constant w.trail D hi
    rw [w.probe_level D (hi.trans p.raw_lt),he,mul_smul_comm,mul_one]
    exact W.add_mem (W.smul_mem c hc.first) (w.noise_held ht hc hi.le)
  obtain ⟨c,he⟩ := route_residue w.trail D
  rw [w.probe_level D p.raw_lt,he,mul_add,mul_smul_comm,mul_one,sq, add_assoc,add_sub_cancel_left]
  exact W.add_mem (W.smul_mem c hc.first) (w.noise_held ht hc le_rfl)

end Quiet
end StanleyM3.Three
end

-- === StanleyM3.Three.RawDisjoint ===
section
/-! Original-weight descent at a disjoint record. The argument treats
the initial and later cases with one normalized square calculation. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {T : RTree → R[X]}

namespace Quiet
variable (w : Quiet p G)
include w

theorem short_tests (D : Deck 3 l h) : Absorbs a k (reach p) D (perpendicular (residue p D)) := by
  intro f hf i hi
  have hZ (r) (hr : r < reach p) :
      track D (probe p G) r ∈ affineLine (track D (probe p G) 0) := by
    rw [w.probe_zero D]
    exact w.probe_early D hr
  rw [← w.probe_zero D]
  exact first_perp (balance D (hf.first q)) (pairing D (w.observable.joint q hf))
    hZ ((reach_le p).trans (below_k w.trail).le) hi

theorem long_tests (ht : Supplies p D T) (hn : 2*reach p ≤ p.raw) (hi : i < 2*reach p) :
    track D (signal p) i ∈ perpendicular (residue p D) := by
  let W := perpendicular (residue p D)
  have hw := w.short_tests D
  have hn' := reach_le p
  have hd := p.raw_lt
  have h₁ : (1:V) ∈ W := by
    apply perp_base
    rw [← w.probe_zero D]
    exact balance D (w.observable.first q) _ q.positive
  have hs : D.InSpace W (segmentP p) := by
    apply segment_space w.trail h₁ (hw _ (observe w.trail))
    unfold reach at hn ⊢
    have := p.raw_pos
    omega
  have he := ht.2 W h₁ (hw _ ht.1 0 (reach_pos p)) hs
  have hh := head_space w.trail h₁ hw (hn'.trans hd.le)
  have hL : Held D W (p.d+reach p) (routeProduct p.b) := by
    have hp : Held D W (p.d+reach p) (segmentP p) := fun _ _ => hs _
    apply (hh.mul hp (i := p.d) (j := p.raw) (fun _ hx _ hy => head_agree w.trail hx hy)
      (fun _ hx _ hy => p.raw_agree hx hy) (by omega)).congr
    intro x hx
    rw [route_segment hx p];exact Agree.refl _ _
  have hE : Held D W (p.d+reach p) (markRow p.b) := by
    apply ((he.mono (by omega : p.d+reach p ≤ p.d+p.raw)).add hL).congr
    intro x _
    rw [errorMark,sub_add_cancel];exact Agree.refl _ _
  rw [signal_level]
  exact hE _ (by have : reach p ≤ p.d-p.raw := min_le_left ..;omega)

theorem data (ht : Supplies p D T) :
    TestData k p.raw (reach p) (track D (signal p)) (track D T) (track D (probe p G)) := by
  have hu : Observable a k l h (signal p) := observe w.trail
  have hz : Observable a k l h (probe p G) := w.observable
  have hv := ht.1
  refine ⟨reach_pos p,reach_le p,below_k w.trail,?_,
    balance D (hu.first q),balance D (hv.first q),balance D (hz.first q),
    pairing D (hu.joint q hu),pairing D (hu.joint q hv),pairing D (hv.joint q hv),
    pairing D (hz.joint q hu),pairing D (hz.joint q hv),pairing D (hz.joint q hz),?_,?_,?_⟩
  · rw [w.probe_zero D];exact varying_residue p D
  · rw [w.probe_zero D];exact fun _ hi => w.probe_early D hi
  · rw [w.probe_zero D]
    exact fun _ hc => w.probe_control ht hc
  rw [w.probe_zero D]
  exact fun hn _ hi => w.long_tests ht hn hi

theorem match_residues : l.map p.α = h.map p.α := by
  obtain ⟨D⟩ := has_deck q.toPair
  obtain ⟨_,ht⟩ := supply w.trail D
  exact (w.data ht).matched D (w.probe_zero D)

end Quiet

theorem raw_disjoint (tr : Trail q true p) (hd : p.disjoint) (ha : 2*(p.b+p.raw)<a) :
    Proceed p := by
  by_contra hn
  obtain ⟨_,w⟩ := quiet tr ha hn
  exact w.disjoint_contra hd w.match_residues

/-- At the initial disjoint record, the next variation is no later
than the first differing original weight. -/
theorem rawfirst (p : Record q) (hb : p.b = k) (ha : 2*(k+p.raw)<a) :
    Proceed p := by
  have hd : p.disjoint := by
    rw [Record.disjoint,Record.seg,hb]
    exact fun _ hx _ hy => q.first_disjoint hx hy
  exact raw_disjoint (.initial p hb) hd (by rwa [hb])

/-- The same spacing improvement at any subsequent disjoint record.
No disjointness is needed for the intervening records. -/
theorem rawlater (tr : Trail q true p) (hd : p.disjoint) (ha : 2*(p.b+p.raw)<a) :
    Proceed p := raw_disjoint tr hd ha

end StanleyM3.Three
end

-- === StanleyM3.Three.Parallel ===
section
/-! Simultaneous agreement of the segments of two routes. A mark
returned along such routes agrees below the same weight whenever the
local omitted prefixes and the local marked columns do. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {P Q' P' Q'' : List RTree}

inductive Parallel (n : ℕ) : List RTree → List RTree → Prop
  | nil : Parallel n [] []
  | cons {x y : RTree} {p q : List RTree} :
      x.order = y.order → Agree n x.P y.P → Parallel n p q →
      Parallel n (x :: p) (y :: q)

theorem return_agree (ho : x.order = y.order) (hi : i < x.order)
    (hf : Agree n x.P y.P) (hd : Agree n (pderiv (x.order-i) x.P) (pderiv (y.order-i) y.P)) :
    Agree n (E x i) (E y i) := by
  rw [E,E,Connected.pderiv_Q _ hi,Connected.pderiv_Q _ (hi.trans_eq ho)]
  by_cases hb : i < n
  · have he : complete i (pderiv (x.order-i) x.P) = complete i (pderiv (y.order-i) y.P) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hd _ ((Finset.mem_range.mp hj).trans hb)]
    rw [hf i hb,he]
    exact ((Agree.refl _ _).add hd).add (Agree.refl _ _)
  have hp {F G : R} (hF : Pure i F) (hG : Pure i G) : Agree n F G :=
    fun j hj => (layer_pure_zero hF (by omega)).trans (layer_pure_zero hG (by omega)).symm
  exact ((hp (layer_pure ..) (layer_pure ..)).add hd).add
    (hp (complete_pure ..) (complete_pure ..))

namespace Parallel

theorem refl (n : ℕ) (P : List RTree) : Parallel n P P := by
  induction P with
  | nil => exact .nil
  | cons x p ih => exact .cons rfl (Agree.refl _ _) ih

theorem append (h : Parallel n P Q') (g : Parallel n P' Q'') :
    Parallel n (P++P') (Q'++Q'') := by
  induction h with
  | nil => exact g
  | cons ho he _ ih => exact .cons ho he ih

theorem mono (h : Parallel n P Q') (hi : i ≤ n) : Parallel i P Q' := by
  induction h with
  | nil => exact .nil
  | cons ho he _ ih => exact .cons ho (he.mono hi) ih

theorem length_eq (h : Parallel n P Q') : Path.span P = Path.span Q' := by
  induction h with
  | nil => rfl
  | cons ho _ _ ih => rw [Path.span,Path.span,ho,ih]

theorem product (h : Parallel n P Q') : Agree n (off P) (off Q') := by
  induction h with
  | nil => exact Agree.refl _ _
  | cons _ he _ ih => exact he.mul ih

theorem up (h : Parallel n P Q') (ho : x.order = y.order)
    (hs : Path.span P < i) (hi : i ≤ x.order) (hn : n ≤ x.order)
    (hf : Agree n x.P y.P) (hd : Agree n (pderiv i x.Q) (pderiv i y.Q)) :
    Agree n (Path.plug P x).Q (Path.plug Q' y).Q ∧
    Agree n (pderiv i (Path.plug P x).Q) (pderiv i (Path.plug Q' y).Q) := by
  induction h with
  | nil =>
    exact ⟨((truncate_Q x).mono hn).trans (hf.trans ((truncate_Q y).mono (hn.trans_eq ho)).symm),hd⟩
  | @cons w z p q he hw hp ih =>
    rw [Path.span] at hs
    obtain ⟨hQ,hD⟩ := ih (by omega)
    have hl : (link w (Path.plug p x)).order = (link z (Path.plug q y)).order := by
      rw [order_link,order_link,order_plug,order_plug,hp.length_eq,he,ho]
    have hf' : Agree n (link w (Path.plug p x)).P (link z (Path.plug q y)).P := by
      rw [P_link,P_link];exact hw.mul hQ
    have hd' : Agree n (pderiv i (link w (Path.plug p x)).P)
        (pderiv i (link z (Path.plug q y)).P) := by
      rw [P_link,P_link,pderiv_mul,pderiv_mul,
        Connected.pderiv_of_degree (w.P_degree.trans (by omega : w.order < i)),
        Connected.pderiv_of_degree (z.P_degree.trans (by omega : z.order < i)),
        zero_mul,zero_add,zero_mul,zero_add]
      exact hw.mul hD
    rw [Path.plug,Path.plug]
    have h₀ : n ≤ (link w (Path.plug p x)).order := by rw [order_link,order_plug];omega
    refine ⟨((truncate_Q _).mono h₀).trans
      (hf'.trans ((truncate_Q _).mono (h₀.trans_eq hl)).symm),?_⟩
    have hm : i ≤ (link w (Path.plug p x)).order := by rw [order_link,order_plug];omega
    have hx : (link w (Path.plug p x)).order-i < (link w (Path.plug p x)).order := by omega
    have hh : Agree n (E (link w (Path.plug p x)) ((link w (Path.plug p x)).order-i))
        (E (link z (Path.plug q y)) ((link w (Path.plug p x)).order-i)) := by
      apply return_agree hl hx hf'
      rw [← hl,Nat.sub_sub_self hm]
      exact hd'
    rwa [E,E,← hl,Nat.sub_sub_self hm] at hh

end Parallel
end StanleyM3.Three
end

-- === StanleyM3.Three.OlderMarks ===
section
/-! Old marked columns detect all earlier varying segments. It suffices
to retain positions strictly before the current record whose marks
have a common pref through weight d-1. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def Old (p : Record q) (i : ℕ) : Prop :=
  i < p.b ∧ Same l h p.d (markRow i)

def OldAgree (p : Record q) (x y : RTree) (n : ℕ) : Prop :=
  ∀ i, Old p i → Agree n (markRow i x) (markRow i y)

theorem segment_test (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : Agree n (markRow p.b x) (markRow p.b y)) :
    Agree n (segmentP p x) (segmentP p y) := by
  let r := min n p.d
  have h₁ := ((mark_approx tr hx hx).symm.mono (min_le_right n p.d)).trans
    ((he.mono (min_le_left n p.d)).trans ((mark_approx tr hx hy).mono (min_le_right n p.d)))
  rw [mul_comm,mul_comm (routeProduct ..)] at h₁
  have h₂ : Agree r (segmentP p x) (segmentP p y) := h₁.cancel (off_start _)
  by_cases hn : n ≤ p.d
  · simpa only [r,min_eq_left hn] using h₂
  rw [show r = p.d from min_eq_right (by omega)] at h₂
  have hs := h₂.eq_of_bound ((p.seg x).P_degree.trans_eq (p.order hx))
    ((p.seg y).P_degree.trans_eq (p.order hy))
  rw [hs];exact Agree.refl _ _

namespace Step
variable (w : Step p z)
include w

theorem before : Old z p.b :=
  ⟨w.lt,fun _ hx _ hy => (mark_agree w.old hx hy).mono w.descending⟩

theorem earlier (hi : Old p i) : Old z i :=
  ⟨hi.1.trans w.lt,fun _ hx _ hy => (hi.2 _ hx _ hy).mono
    (w.descending.trans p.raw_lt.le)⟩

end Step

theorem parallel_step (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hp : Parallel n (route x (p.b-p.d)) (route y (p.b-p.d)))
    (hs : Agree n (segmentP p x) (segmentP p y)) :
    Parallel n (route x p.b) (route y p.b) := by
  rw [(p.segment_eq hx).1,(p.segment_eq hy).1]
  exact hp.append (.cons ((p.order hx).trans (p.order hy).symm) hs .nil)

theorem head_parallel (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : OldAgree p x y n) :
    Parallel n (route x (p.b-p.d)) (route y (p.b-p.d)) := by
  induction tr with
  | initial p hb =>
    rw [initial_path p hb hx hy];exact .refl ..
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨P,hP⟩ := w.bridge
    rw [(hP _ hx).1,(hP _ hy).1]
    apply Parallel.append _ (.refl n P)
    apply parallel_step (p := p) hx hy
    · exact ih (fun i hi => he i (w.earlier hi))
    exact segment_test old hx hy (he _ w.before)

theorem full_parallel (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) (he : OldAgree p x y n) :
    Parallel n (route x p.b) (route y p.b) :=
  parallel_step (p := p) hx hy (head_parallel tr hx hy he)
    (by rw [segmentP,segmentP,hs];exact Agree.refl _ _)

theorem parallel_bottom (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (hp : Parallel n (route x p.b) (route y p.b)) :
    Agree n (bottom p.b x).P (bottom p.b y).P := by
  have he := (route_factor p hx).symm.trans
    ((show Agree k x.P y.P from fun _ hi => q.common _ hi x hx y hy).trans (route_factor p hy))
  have hh := (he.mono hn).trans (hp.product.symm.mul (Agree.refl n _))
  rw [mul_comm,mul_comm (off ..)] at hh
  exact hh.cancel (off_start _)

end StanleyM3.Three
end

-- === StanleyM3.Three.Contact ===
section
/-! First old contact of a pair. Equal current segments preserve its
precision, whereas unequal segments differ strictly before d. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem first_old (tr : Trail q true p) (hb : k < p.b) : Old p k := by
  induction tr with
  | initial p he => omega
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    rcases p.lower.eq_or_lt with e|e
    · exact Eq.mp (congrArg (Old z) e.symm) w.before
    exact w.earlier (ih e)

def contact (p : Record q) (x y : RTree) :=
  Nat.findGreatest (OldAgree p x y) k

theorem contact_le (p : Record q) (x y : RTree) : contact p x y ≤ k := Nat.findGreatest_le _

theorem contact_spec (p : Record q) (x y : RTree) : OldAgree p x y (contact p x y) :=
  Nat.findGreatest_spec (Nat.zero_le k)
    (show OldAgree p x y 0 from fun _ _ _ hi => by omega)

theorem contact_ge (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    p.d ≤ contact p x y :=
  Nat.le_findGreatest tr.small (fun _ hi => hi.2 x hx y hy)

theorem contact_lt (tr : Trail q true p) (hb : k < p.b) (hx : x ∈ l) (hy : y ∈ h) :
    contact p x y < k := by
  obtain ⟨r,hr,hd⟩ := q.initial
  apply lt_of_le_of_ne (contact_le p x y)
  intro he
  have hh := contact_spec p x y k (first_old tr hb)
  rw [he,← hr] at hh
  have hu := segment_test (.initial r hr) (Multiset.mem_add.mpr (.inl hx))
    (Multiset.mem_add.mpr (.inr hy)) hh
  exact hd _ hx _ hy (P_injective (hu.eq_of_bound
    ((r.seg x).P_degree.trans_le ((r.order (by simp [hx])).trans_le r.size))
    ((r.seg y).P_degree.trans_le ((r.order (by simp [hy])).trans_le r.size))))

theorem contact_witness (tr : Trail q true p) (hb : k < p.b) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ i, Old p i ∧ ¬ Agree (contact p x y+1) (markRow i x) (markRow i y) := by
  by_contra! hn
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (contact_lt tr hb hx hy)
    (show OldAgree p x y (contact p x y+1) from hn))

theorem parallel_return (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (hp : Parallel n (route x p.b) (route y p.b))
    (ha : p.b+(p.b+e) < a)
    (he : E (bottom p.b x) e = E (bottom p.b y) e) :
    Agree n (markRow (p.b+e) x) (markRow (p.b+e) y) := by
  have ho (z) (hz : z ∈ l+h) : (bottom p.b z).order = a-p.b := p.lower_order hz
  rw [E_eq (ho _ hx),E_eq (ho _ hy),Nat.sub_sub] at he
  have h₀ : n ≤ (bottom p.b x).order := by rw [ho _ hx]; have := p.lower;omega
  have hh := (hp.up ((ho _ hx).trans (ho _ hy).symm) (i := a-(p.b+e))
    (by rw [(p.present hx).spec.1];omega) (by rw [ho _ hx];omega) h₀
    (parallel_bottom p hx hy hn hp) (by rw [he]; exact Agree.refl _ _)).2
  rw [bottom,bottom,(p.present hx).spec.2,(p.present hy).spec.2] at hh
  rw [markRow,markRow,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)]
  exact hh

theorem contact_same (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) :
    Agree (contact p x y) (markRow p.b x) (markRow p.b y) := by
  have hp := full_parallel tr hx hy hs (contact_spec p x y)
  simpa only [Nat.add_zero] using parallel_return p hx hy (contact_le p x y) hp
    (e := 0) (by have := p.half;omega) (by rw [E_zero,E_zero])

theorem Quiet.contact_follow (w : Quiet p G) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) :
    Agree (contact p x y) (followMark p x) (followMark p y) := by
  apply parallel_return p hx hy (contact_le p x y)
    (full_parallel w.trail hx hy hs (contact_spec p x y)) (by have := w.room;omega)
  rw [w.localMark _ hx,w.localMark _ hy,
    show p.α x = p.α y from congrArg (fun z : RTree => layer z.P p.raw) hs]

theorem distinct_early (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x ≠ p.seg y) : ¬ Agree p.d (markRow p.b x) (markRow p.b y) :=
  fun e => hs (P_injective ((segment_test tr hx hy e).eq_of_bound
    ((p.seg x).P_degree.trans_eq (p.order hx)) ((p.seg y).P_degree.trans_eq (p.order hy))))

end StanleyM3.Three
end

end
