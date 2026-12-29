import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M25

noncomputable section

-- === StanleyM3.Disjoint.Older ===
section
/-! The sole possible varying correction at a later record comes from
the immediately preceding varying segment, and only at equality of
the spacing bound. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open scoped Classical
variable {a m s c k i e : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def Record.correction (r : Record q) (e : ℕ) (z : RTree) : Series :=
  if e=r.geo then -geom (upper z r.b).Q else 0

namespace Record.Next
variable (n : r.Next e)
include n

theorem spacing (ht : t.b=r.b+e) : t.d ≤ e ∧ t.d + t.geo ≤ t.b := by
  have hh := n.pos
  have hg := n.bounded
  have := r.geo_lt
  have := r.size
  have := t.geo_lt
  have := Record.ordered (r := r) (t := t) (by omega)
  omega

theorem earlier_piece (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ∈ Ico 1 t.b) (hne : i ≠ r.b) :
    Close (t.d+t.geo) (pieceAt x t.b i) (pieceAt y t.b i) := by
  obtain ⟨hi,hb⟩ := mem_Ico.mp hi
  have hp := t.half
  have hx' : t.b < x.order := by rw [q.maximal _ hx]; omega
  have hy' : t.b < y.order := by rw [q.maximal _ hy]; omega
  have he := n.bounded
  have hs := (n.spacing ht).1
  have hg := t.geo_lt
  have hh := r.geo_lt
  by_cases hv : Present x i
  · rcases lt_or_gt_of_ne hne with hl|hl
    · have hi' : i ≤ r.b-r.d := le_of_not_gt fun hn => (r.cut _ hx).2.2.2 i hn hl hv
      exact Close.of_dvd (mono_dvd (pieceAt_cost x hb.le hx') (by omega))
        (mono_dvd (pieceAt_cost y hb.le hy') (by omega))
    have hv' : Present y i := (show Present x i = Present y i from
      q.table.present q.maximal (by omega) x hx y hy).mp hv
    have hd : i ≤ t.b-t.d := le_of_not_gt fun hn => (t.cut _ hx).2.2.2 i hn hb hv
    have hσ (j : ℕ) (hj : j ≤ i) : Similar r.geo (route x j) (route y j) :=
      n.between (by omega) tr.prior hx hy (by omega)
    have hh' := lower_close q hx hy (by omega) hv tr.geo_lt.le (hσ i le_rfl).product
    have hu := common_upper hx hy (by omega) hv hi hσ q
    rw [pieceAt_eq _ hb.le hx',pieceAt_eq _ hb.le hy',ite_eq_left hv,ite_eq_left hv',
      leafAt,leafAt,hh'.coeff (by omega)]
    exact (hu.times (dvd_mul_left (X^(t.b-i)) _)).mono (by omega)
  have hv' : ¬Present y i := by
    rw [show Present y i = Present x i from q.table.present q.maximal (by omega) _ hy _ hx]
    exact hv
  rw [pieceAt_eq _ hb.le hx',pieceAt_eq _ hb.le hy',ite_eq_right hv,ite_eq_right hv']
  exact Close.refl ..

theorem prior_piece (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (pieceAt x t.b r.b)
      (geom (upper z r.b).Q * (C (leafAt (Path.lower x r.b) e) * X^e)) := by
  have he := n.pos
  have hf := t.half
  have hg := t.geo_lt
  have := n.bounded
  have := (n.spacing ht).1
  have hu := common_upper hx hz r.half (r.present hx) r.b_pos
    (fun _ hi => r.current_head tr.prior hx hz hi) q
  rw [pieceAt_eq _ (by omega) (by rw [q.maximal _ hx]; omega),ite_eq_left (r.present hx),
    show t.b-r.b=e by omega]
  exact (hu.times (dvd_mul_left (X^e) _)).mono (by omega)

theorem prior_diff (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (pieceAt x t.b r.b - pieceAt y t.b r.b)
      (C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have he := (n.prior_piece ht tr hx hz).sub (n.prior_piece ht tr hy hz)
  have hh : geom (upper z r.b).Q * (C (leafAt (Path.lower x r.b) e) * X^e) -
      geom (upper z r.b).Q * (C (leafAt (Path.lower y r.b) e) * X^e) =
      C (r.γ x-r.γ y) * X^e * r.correction e z := by
    rw [← mul_sub,← sub_mul,← map_sub,correction,leafAt,leafAt]
    rcases n.bounded.eq_or_lt with h|h
    · rw [ite_eq_left h,h,Record.lower_leading tr hx hy,map_neg]; ring
    have hv := lower_close q hx hy r.half (r.present hx) tr.geo_lt.le
      (r.current tr.prior hx hy).product
    rw [ite_eq_right h.ne,hv.coeff h,sub_self,map_zero,zero_mul,mul_zero,mul_zero]
  rwa [← hh]

end Record.Next

namespace Record.Next
variable (n : r.Next e)
include n

theorem term_diff (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (termAt x t.b - termAt y t.b)
      (C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have hm : r.b ∈ Ico 1 t.b := mem_Ico.mpr ⟨r.b_pos,by have := n.pos; omega⟩
  have he := Close.sum ((Ico 1 t.b).erase r.b) (f := pieceAt x t.b) (g := pieceAt y t.b)
    (fun _ hi => n.earlier_piece ht tr hx hy (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  rw [termAt_eq,termAt_eq,← add_sum_erase _ _ hm,← add_sum_erase _ (pieceAt y t.b) hm, add_sub_add_comm,Close,add_sub_right_comm]
  exact dvd_add (n.prior_diff ht tr hx hy hz) he

/-- Equation (alphaE), with a freely chosen reference row z. -/
theorem slope_later (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (t.slope x - t.slope y)
      (t.L x - t.L y + C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have hp : Prior t t.d := by
    intro w hw z hz i hi
    exact (n.between (by rw [← ht]; exact t.half) tr.prior hw hz (by omega)).mono
      ((n.spacing ht).1.trans n.bounded)
  have hc := current_return t hp hx hy
  have hh : Close (t.d+t.geo) (C (leafAt x t.b)*X^t.b) (C (leafAt y t.b)*X^t.b) :=
    Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (n.spacing ht).2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (n.spacing ht).2) _)
  have he := n.term_diff ht tr hx hy hz
  rw [t.slope_eq hx,t.slope_eq hy,add_sub_add_comm,add_sub_add_comm,add_comm _ (geom _ - geom _)]
  have hu : Close (t.d+t.geo) (geom (upper x t.b).Q - geom (upper y t.b).Q)
      (t.L x - t.L y) := by
    rw [Close,sub_sub_sub_comm]; exact hc
  apply hu.add
  rw [Close,add_sub_right_comm]
  exact dvd_add he hh

end Record.Next


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Inside ===
section
/-! Moving a later mark through the current descendant. Only one level
of division is needed. All earlier hosts cost at least d+e. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k i j e b : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem mark_link (w y : RTree) (hw : w.order < i) (hi : i ≤ y.order) :
    Agree (w.order+y.order-i) (pderiv i (link w y).Q) (w.P * pderiv i y.Q) := by
  have he : pderiv i w.P = 0 := Connected.pderiv_of_degree (w.P_degree.trans hw)
  have hv : pderiv i (link w y).P = w.P * pderiv i y.Q := by
    rw [P_link,pderiv_mul,he,zero_mul,zero_add]
  rw [← hv,← order_link]
  intro j hj
  have hh := (link w y).order
  have hu := order_link w y
  have hq := Connected.pderiv_Q_below (link w y) hj (by omega)
  rwa [Nat.sub_sub_self (by omega : i ≤ (link w y).order)] at hq

theorem mark_through (p : List RTree) (w y : RTree) (hv : span p + w.order < i)
    (hi : i ≤ y.order) : Agree (w.order+y.order-i)
      (pderiv i (Path.plug p (link w y)).Q)
      (off (p++[w])*pderiv i y.Q) := by
  induction p with
  | nil =>
    simp only [span,zero_add] at hv
    simp only [Path.plug,List.nil_append,off,mul_one]
    exact mark_link w y hv hi
  | cons z p ih =>
    rw [span] at hv
    have he := order_plug p (link w y)
    rw [order_link] at he
    have ht := mark_link z (Path.plug p (link w y)) (by omega : z.order < i) (by omega)
    rw [Path.plug,List.cons_append,off,mul_assoc]
    exact (ht.mono (by omega)).trans ((Agree.refl _ _).mul (ih (by omega)))

theorem local_earlier (hx : 2*e < x.order) (hs : SameThrough x y (e-1))
    (hg : Close e (geom x.P) (geom y.P)) : termAt x e = termAt y e := by
  rw [termAt_eq,termAt_eq]
  refine sum_congr rfl fun i hi => ?_
  have ⟨hp,hb⟩ := mem_Ico.mp hi
  have hy := hs.order
  have hv := hs.present i (by omega)
  rw [pieceAt_eq _ hb.le (by omega),pieceAt_eq _ hb.le (by omega),propext hv]
  split
  · rename_i ha
    have hl := geom_close ((remove_path (hv.mpr ha)).mono (by omega : e ≤ x.order-i))
    have hr := geom_close ((remove_path ha).mono (by omega : e ≤ y.order-i))
    rw [map_mul,hs.product_eq (by omega : i ≤ e-1) (by omega)] at hl
    rw [map_mul] at hr
    have hc := ((hl.symm.trans hg).trans hr).cancel (by rw [geom_zero (product_zero ..)]; exact one_ne_zero)
    rw [hs.upper _ (by omega) hp (hv.mpr ha),leafAt,leafAt,hc.coeff (by omega)]
  rfl

theorem local_difference (hp : 0 < e) (hx : 2*e < x.order) (hs : SameThrough x y (e-1))
    (hg : Close e (geom x.P) (geom y.P)) : markAt x e - markAt y e =
      C (leafAt x e-leafAt y e)*X^e +
      ((if Present x e then geom (upper x e).Q else 0) -
        (if Present y e then geom (upper y e).Q else 0)) := by
  rw [markAt_eq x hp hx,markAt_eq y hp (by rw [← hs.order]; exact hx),
    local_earlier hx hs hg,map_sub]
  ring

namespace Record
variable (r : Record q)

/-- Exact local shift, including the potentially quadratic outer range. -/
theorem transfer (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Agree (r.d+e) (E x (r.b+e))
      (Path.product x r.b * E (Path.lower x r.b) e) := by
  have hc := r.segment_eq hx
  let p := route x (r.b-r.d)
  have hp : span p + (r.seg x).order = r.b := by
    have ht := (r.present hx).spec.1
    rw [hc.1,span_append,span,span,add_zero] at ht
    exact ht
  have hv := mark_through p (r.seg x) (Path.lower x r.b)
    (i := a-(r.b+e)) (by omega) (by rw [r.lower_order hx]; omega)
  have he : Path.plug p (link (r.seg x) (Path.lower x r.b)) = x := by
    have hh := (r.present hx).spec.2
    rw [hc.1,plug_append] at hh
    exact hh
  rw [he,r.order hx,r.lower_order hx,show r.d+(a-r.b)-(a-(r.b+e))=r.d+e by omega] at hv
  rw [E,q.maximal _ hx,Path.product,hc.1,E,r.lower_order hx,Nat.sub_sub]
  exact hv

theorem transfer_geom (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Close (r.d+e) (r.B e x) (r.L x * markAt (Path.lower x r.b) e) := by
  have hh := geom_close (r.transfer hx hb)
  rw [map_mul] at hh; exact hh

theorem local_common (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (geom (Path.lower x r.b).P) (geom (Path.lower y r.b).P) :=
  lower_close q hx hy r.half (r.present hx) tr.geo_lt.le (r.current tr.prior hx hy).product

def defect (e : ℕ) (x : RTree) : Series :=
  if e = r.geo then C (r.γ x)*X^e else 0

def corrected (e : ℕ) (x : RTree) : Series := markAt (Path.lower x r.b) e + r.defect e x

theorem defect_diff (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) (he : e ≤ r.geo) :
    C (leafAt (Path.lower x r.b) e - leafAt (Path.lower y r.b) e) * X^e =
      r.defect e y - r.defect e x := by
  unfold defect leafAt
  rcases he.eq_or_lt with rfl|he
  · rw [Record.lower_leading tr hx hy,ite_eq_left rfl,ite_eq_left rfl,map_neg,map_sub]
    ring
  rw [ite_eq_right he.ne,ite_eq_right he.ne,(r.local_common tr hx hy).coeff he,sub_self,
    map_zero,zero_mul,sub_zero]

end Record

namespace Record
variable (r : Record q)

def Quiet (e : ℕ) := ∀ i ≤ e, Common (l+h) (fun x => Path.code (Path.lower x r.b) i)

theorem corrected_transfer (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Close (r.d+e) (r.B e x) (r.L x * (r.corrected e x - r.defect e x)) := by
  rw [corrected,add_sub_cancel_right]
  exact r.transfer_geom hx hb

theorem local_same (hs : r.Quiet e) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    SameThrough (Path.lower x r.b) (Path.lower y r.b) e :=
  (sameThrough_iff ((r.lower_order hx).trans (r.lower_order hy).symm)).mpr
    fun i hi _ => hs i hi _ hx _ hy

theorem corrected_common (tr : Trail q strong r) (hs : r.Quiet e)
    (he : e ≤ r.geo) (hb : 2*e < a-r.b) :
    Common (l+h) (r.corrected e) := by
  intro x hx y hy
  have hv := r.local_same hs hx hy
  rcases e.eq_zero_or_pos with rfl|hp
  · have hh := r.positive
    simp [corrected,markAt_zero,defect,hh.ne]
  have hg := local_difference hp (by rw [r.lower_order hx]; exact hb)
    (hv.mono (Nat.sub_le _ 1)) ((r.local_common tr hx hy).mono he)
  rw [r.defect_diff tr hx hy he,propext (hv.present e le_rfl)] at hg
  have hu : (if Present (Path.lower y r.b) e then geom (upper (Path.lower x r.b) e).Q else 0) =
      if Present (Path.lower y r.b) e then geom (upper (Path.lower y r.b) e).Q else 0 := by
    split
    · rename_i ha
      rw [hv.upper e le_rfl hp ((hv.present e le_rfl).mpr ha)]
    rfl
  rw [hu,sub_self,add_zero] at hg
  rw [corrected,corrected]
  linear_combination hg

theorem next_or_quiet (hb : 2*r.geo < a-r.b) :
    (∃ e, r.Next e) ∨ r.Quiet r.geo := by
  by_cases he : r.Quiet r.geo
  · exact .inr he
  unfold Quiet at he
  push Not at he
  let e := Nat.find he
  obtain ⟨he₁,he₂⟩ := Nat.find_spec he
  change e ≤ r.geo at he₁
  refine .inl ⟨e,?_,he₁,by omega,?_,he₂⟩
  · by_contra! hh
    apply he₂
    rw [show Nat.find he = 0 from Nat.eq_zero_of_le_zero hh]
    exact fun x hx y hy => by simp [Path.code,present_zero,upper]
  exact fun j hj => not_not.mp fun hn => Nat.find_min he hj ⟨by omega,hn⟩

end Record

namespace Record.Next
variable (n : r.Next e)
include n

theorem corrected_difference (tr : Trail q strong r) (hb : 2*r.b+e < a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.corrected e x - r.corrected e y = geom (r.new e x).P - geom (r.new e y).P := by
  have hv := n.actual (by omega) hx
  have hw := n.actual (by omega) hy
  have hg := local_difference n.pos (by rw [r.lower_order hx]; exact n.inner)
    (n.through hx hy) ((r.local_common tr hx hy).mono n.bounded)
  rw [r.defect_diff tr hx hy n.bounded,ite_eq_left hv,ite_eq_left hw,
    geom_sub ((hv.upper_order n.pos).trans (hw.upper_order n.pos).symm)] at hg
  rw [Record.corrected,Record.corrected,Record.new,Record.new]
  linear_combination hg

theorem corrected_zero (hb : 2*r.b+e < a) (hx : x ∈ l+h) : (r.corrected e x).coeff 0 = 1 := by
  have hv := n.actual (by omega) hx
  have hh := n.pos
  have hh' : layer (E (Path.lower x r.b) e) 0 = 1 := by
    have hu := convolution (Path.lower x r.b) (j := e) (by rw [r.lower_order hx]; exact n.inner)
    rw [hu,layer,map_sum,finsetSum_coeff,sum_eq_single_of_mem 0 (by simp)]
    · rw [Nat.sub_zero,P_zero,mul_one]
      exact (K_constant _ _).trans (ite_eq_left hv)
    intro j hj hj'
    change layer (_ * _) _ = _
    rw [layer_product_pure _ (layer_pure ..),ite_eq_right (by omega)]
  rw [Record.corrected,coeff_add,markAt,geom_zero hh',Record.defect]
  split
  · rw [coeff_C_mul_X_pow,ite_eq_right hh.ne,add_zero]
  rw [coeff_zero,add_zero]

theorem earlier (j : ℕ) (hj : j < e) : r.Quiet j :=
  fun _ hi => n.before _ (hi.trans_lt hj)

end Record.Next


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.HighPair ===
section
/-! The mixed derivative recursion for two high marks. The ordinary
quadratic coefficient for a repeated mark is half of this derivative.
The recursion itself needs no distinction between equal and unequal marks. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
variable {a m s c k i j e n b : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {F G : R}

theorem geo_complete (F : R) (b : ℕ) :
    geom (complete b F) = C (X * ∑ i ∈ range b, (geom F).coeff i) * X^b := by
  rw [geom_pure (complete_pure ..)]
  congr 2
  simp only [complete,map_sum,map_mul,HFT.High.bar_p,geom_coeff,mul_sum]

theorem close_layer (h : Close n (geom F) (geom G)) (b : ℕ) :
    Close n (geom (layer F b)) (geom (layer G b)) := by
  rw [geom_layer,geom_layer]
  rcases lt_or_ge b n with hb|hb
  · rw [h.coeff hb]; exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)

theorem close_complete (h : Close n (geom F) (geom G)) (b : ℕ) :
    Close n (geom (complete b F)) (geom (complete b G)) := by
  rw [geo_complete,geo_complete]
  rcases lt_or_ge b n with hb|hb
  · rw [sum_congr rfl (fun i (hi : i ∈ range b) => h.coeff ((mem_range.mp hi).trans hb))]
    exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)

def deriv (i : ℕ) (x : RTree) := geom (pderiv i x.Q)
def mix (i j : ℕ) (x : RTree) := geom (pderiv j (pderiv i x.Q))

theorem double_host (x : RTree) (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ x.order) :
    pderiv j (pderiv i x.Q) =
      pderiv j (pderiv i x.P) + (layer (pderiv j x.P) (x.order-(i+j)) +
        (layer (pderiv i x.P) (x.order-(i+j)) +
          complete (x.order-(i+j)) (pderiv j (pderiv i x.P)))) := by
  rw [Q_eq,U,map_add,Connected.pderiv_complete _ hi (by omega),map_add,map_add,
    Connected.pderiv_layer,ite_eq_left (by omega),Connected.pderiv_complete _ hj (by omega),
    Nat.sub_sub]

structure MarkPair (n i j : ℕ) (x y : RTree) : Prop where
  first : Close n (deriv i x) (deriv i y)
  second : Close n (deriv j x) (deriv j y)
  both : Close n (mix i j x) (mix i j y)

theorem at_link_mark (hs : Close n (geom w.P) (geom z.P)) (hi : w.order < i)
    (ho : x.order = y.order) (hw : w.order = z.order) (hk : i ≤ x.order)
    (hn : n ≤ w.order+x.order-i)
    (hx : Close n (deriv i x) (deriv i y)) :
    Close n (deriv i (link w x)) (deriv i (link z y)) := by
  have h₁ := geom_close ((mark_link w x hi hk).mono hn)
  have h₂ := geom_close ((mark_link z y (i := i) (by omega) (by omega)).mono (show n ≤ _ by omega))
  rw [map_mul] at h₁ h₂
  exact (h₁.trans (hs.mul hx)).trans h₂.symm

theorem ordinary_one (w x : RTree) (hi : w.order < i) :
    pderiv i (link w x).P = w.P * pderiv i x.Q := by
  rw [P_link,pderiv_mul,Connected.pderiv_of_degree (w.P_degree.trans hi),zero_mul,zero_add]

theorem ordinary_two (w x : RTree) (hi : w.order < i) (hj : w.order < j) :
    pderiv j (pderiv i (link w x).P) = w.P * pderiv j (pderiv i x.Q) := by
  rw [ordinary_one w x hi,pderiv_mul,Connected.pderiv_of_degree (w.P_degree.trans hj),
    zero_mul,zero_add]

theorem MarkPair.step (h : MarkPair n i j x y) (hs : Close n (geom w.P) (geom z.P))
    (ho : x.order = y.order) (hw : w.order = z.order)
    (hi : w.order < i) (hj : w.order < j) (hi' : i ≤ x.order) (hj' : j ≤ x.order)
    (hn : n ≤ w.order+x.order-i) (hn' : n ≤ w.order+x.order-j) :
    MarkPair n i j (link w x) (link z y) := by
  refine ⟨at_link_mark hs hi ho hw hi' hn h.first,at_link_mark hs hj ho hw hj' hn' h.second,?_⟩
  have ht : (link w x).order = (link z y).order := by rw [order_link,order_link,hw,ho]
  rcases le_or_gt (i+j) (link w x).order with hb|hb
  · have h₁ : Close n (geom (pderiv i (link w x).P)) (geom (pderiv i (link z y).P)) := by
      rw [ordinary_one w x hi,ordinary_one z y (by omega),map_mul,map_mul]
      exact hs.mul h.first
    have h₂ : Close n (geom (pderiv j (link w x).P)) (geom (pderiv j (link z y).P)) := by
      rw [ordinary_one w x hj,ordinary_one z y (by omega),map_mul,map_mul]
      exact hs.mul h.second
    have h₃ : Close n (geom (pderiv j (pderiv i (link w x).P)))
        (geom (pderiv j (pderiv i (link z y).P))) := by
      rw [ordinary_two w x hi hj,ordinary_two z y (by omega) (by omega),map_mul,map_mul]
      exact hs.mul h.both
    rw [mix,mix,double_host _ (by omega) (by omega) hb,
      double_host _ (by omega) (by omega) (hb.trans_eq ht),ht]
    simp only [map_add]
    exact h₃.add ((close_layer h₂ _).add ((close_layer h₁ _).add (close_complete h₃ _)))
  rw [mix,mix,quadratic_zero rfl hb (by rw [order_link]; omega),
    quadratic_zero ht.symm hb (by rw [order_link]; omega)]
  exact Close.refl ..


variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem local_frame (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hb : b ≤ r.b) (hc : Consecutive x e b) :
    Close r.geo (geom (lastSeg b x).P) (geom (lastSeg b y).P) := by
  have he := hc.2.2.1
  have hh := r.half
  have hc' := q.table.consecutive q.maximal (by omega) hx hy hc
  have h₁ : Close r.geo (pathProd x b) (pathProd y b) := (r.current_head tr.prior hx hy hb).product
  rw [path_step hc (by rw [q.maximal _ hx]; omega),path_step hc' (by rw [q.maximal _ hy]; omega)] at h₁
  exact h₁.left_cancel (r.current_head tr.prior hx hy (he.le.trans hb)).product
    (by rw [path_zero]; exact one_ne_zero)

theorem lift_pair (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hn : n ≤ r.geo) (hb : b ≤ r.b) (ha : Present x b)
    (hg : MarkPair n i j (Path.lower x b) (Path.lower y b)) : MarkPair n i j x y := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hz : b = 0
    · simpa only [hz,lower_zero] using hg
    obtain ⟨e,hc⟩ := previous ha (Nat.pos_of_ne_zero hz)
    have he := hc.2.2.1
    have hh := r.half
    have hc' := q.table.consecutive q.maximal (by omega) hx hy hc
    obtain ⟨_,hl,ho,_⟩ := lastSeg_eq hc (by rw [q.maximal _ hx]; omega)
    obtain ⟨_,hl',ho',_⟩ := lastSeg_eq hc' (by rw [q.maximal _ hy]; omega)
    have hx' := ha.add_order.trans (q.maximal _ hx)
    have hy' := hc'.2.1.add_order.trans (q.maximal _ hy)
    have hd : e ≤ r.b-r.d := le_of_not_gt fun he' =>
      (r.cut _ hx).2.2.2 e he' (he.trans_le hb) hc.1
    have := r.geo_lt
    have := r.size
    apply ih e he (by omega) hc.1
    rw [hl,hl']
    apply hg.step ((local_frame tr hx hy hb hc).mono hn) <;> omega

theorem twohigh_order (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hij : a-r.b < i+j) (hn : n ≤ r.geo)
    (hv : Close n (deriv i (Path.lower x r.b)) (deriv i (Path.lower y r.b)))
    (hw : Close n (deriv j (Path.lower x r.b)) (deriv j (Path.lower y r.b))) :
    Close n (mix i j x) (mix i j y) := by
  have hxy : Close n (mix i j (Path.lower x r.b)) (mix i j (Path.lower y r.b)) := by
    rw [mix,mix,quadratic_zero (r.lower_order hx) hij hi',quadratic_zero (r.lower_order hy) hij hi']
    exact Close.refl ..
  exact (lift_pair tr hx hy hi hj hi' hj' hn le_rfl (r.present hx) ⟨hv,hw,hxy⟩).both

theorem mix_bound (ho : x.order = a) (i j : ℕ) :
    (mix i j x).natDegree ≤ a-(i+j) := by
  have he := pd_bound (pd_bound ((bounds x).1.trans_eq ho) i) j
  rw [Nat.sub_sub] at he
  exact Polynomial.natDegree_map_le.trans he

theorem twohigh_eq (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hij : a-r.b < i+j) (hn : n ≤ r.geo) (hg : a-(i+j)<n)
    (hv : Close n (deriv i (Path.lower x r.b)) (deriv i (Path.lower y r.b)))
    (hw : Close n (deriv j (Path.lower x r.b)) (deriv j (Path.lower y r.b))) :
    mix i j x = mix i j y := by
  have he := twohigh_order tr hx hy hi hj hi' hj' hij hn hv hw
  ext d : 2
  rcases lt_or_ge d n with hd|hd
  · exact he.coeff hd
  rw [coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hx) i j).trans_lt (hg.trans_le hd)),
    coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hy) i j).trans_lt (hg.trans_le hd))]



theorem local_deriv (r : Record q) (hx : x ∈ l+h) (e : ℕ) :
    deriv (a-(r.b+e)) (Path.lower x r.b) = markAt (Path.lower x r.b) e := by
  rw [deriv,markAt,E,r.lower_order hx,Nat.sub_sub]

theorem local_quiet (tr : Trail q strong r) (hs : r.Quiet e) (he : e ≤ r.geo)
    (hb : 2*e < a-r.b) (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e) :
    Close e (deriv (a-(r.b+i)) (Path.lower x r.b)) (deriv (a-(r.b+i)) (Path.lower y r.b)) := by
  have hs' : r.Quiet i := fun j hj => hs j (hj.trans hi)
  have hv := r.corrected_common tr hs' (hi.trans he) (by omega) _ hx _ hy
  rw [Record.corrected,Record.corrected] at hv
  rw [local_deriv r hx,local_deriv r hy,Close,show markAt (Path.lower x r.b) i -
    markAt (Path.lower y r.b) i = r.defect i y - r.defect i x by linear_combination hv]
  · unfold Record.defect
    split
    · rename_i hi'
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    simp

theorem twohigh_quiet (tr : Trail q strong r) (hs : r.Quiet e) (he : e ≤ r.geo)
    (hb : 2*e < a-r.b) (hr : 2*r.b+e < a) (hp : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e) (hj : j ≤ e) :
    mix (a-(r.b+i)) (a-(r.b+j)) x = mix (a-(r.b+i)) (a-(r.b+j)) y := by
  apply twohigh_eq tr hx hy (n := e) _ _ _ _ _ he _
    (local_quiet tr hs he hb hx hy hi) (local_quiet tr hs he hb hx hy hj)
  all_goals omega


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Filter ===
section
/-! Two nested filtrations. A fixed first cost is projected again by
the number of selected increments. The original weight interval still
separates all root-variable powers after this second projection. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (factors scaled)
open scoped Classical
variable {a m n s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {D : R[X][X]} {φ : R →ₐ[ℚ] R[X]} {d : ℕ → ℕ} {b F : R}

def stage (D : R[X][X]) (w : ℕ) : R[X] := (Bivariate.swap D).coeff w

theorem stage_coeff (D : R[X][X]) (w i : ℕ) :
    (stage D w).coeff i = (D.coeff i).coeff w := switched_coeff ..

theorem stage_eval (D : R[X][X]) (w : ℕ) (b : R) :
    (stage D w).eval b = (D.eval (C b)).coeff w := switched_eval ..

theorem stage_eval_at (D : R[X][X]) (w : ℕ) (A : R[X])
    (hD : ∀ i, X^w ∣ D.coeff i) :
    (stage D w).eval (A.coeff 0) = (D.eval A).coeff w := by
  rw [stage_eval]
  obtain ⟨G,hG⟩ := (C_dvd_iff_dvd_coeff ..).mpr hD
  rw [hG,eval_mul,eval_mul,eval_C,eval_C,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self]
  exact HighCol.eval_same_zero _ coeff_C_zero

def Compatible (a : ℕ) (l h u v : Multiset RTree) (D : R[X][X]) : Prop :=
  ∀ i j w, layer (col a l h u v i) j = 0 → layer ((D.coeff i).coeff w) j = 0

theorem nested_compatible (a : ℕ) (l h u v : Multiset RTree) (w : ℕ) (hφ : Graded φ)
    (d : ℕ → ℕ) : Compatible a l h u v
      ((stage (transformed a l h u v φ) w).map (cost d).toRingHom) := by
  intro i j v' he
  rw [coeff_map,stage_coeff,transformed_coeff]
  change layer ((cost d ((φ (col a l h u v i)).coeff w)).coeff v') j = 0
  rw [(cost_graded d).comm,hφ.comm,he,map_zero,coeff_zero,map_zero,coeff_zero]

theorem compatible_eval (p : Pair a m s l h u v) (hc : Compatible a l h u v D)
    {A : R[X]} (ha : layer (A.coeff 0) 0 ≠ 0) (hv : X^n ∣ D.eval A) :
    ∀ i, X^n ∣ D.coeff i := by
  intro i
  refine X_pow_dvd_iff.mpr fun w hw => ?_
  induction w using Nat.strong_induction_on generalizing i with
  | ind w ih =>
    by_contra he
    have hex : ∃ j k, layer ((D.coeff k).coeff w) j ≠ 0 := ⟨_,i,(starts he).2⟩
    let j := Nat.find hex
    obtain ⟨k,hk⟩ := Nat.find_spec hex
    have hzero (k' d) (hd : d < j) : layer ((D.coeff k').coeff w) d = 0 :=
      by_contra fun hh => hd.not_ge (Nat.find_min' hex ⟨k',hh⟩)
    have hn : k < D.natDegree+1 := by
      by_contra! hh
      rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < k),coeff_zero] at hk
      exact hk (by simp [layer])
    have eq := initial_eval D A w j (fun i d hd => ih d hd i (by omega)) hzero
    rw [X_pow_dvd_iff.mp hv _ hw,sum_eq_single_of_mem k (mem_range.mpr hn)] at eq
    · exact mul_ne_zero hk (pow_ne_zero k ha) (eq.symm.trans (by simp [layer]))
    intro b _ hne
    apply mul_eq_zero_of_left
    by_contra hb
    exact hne (p.unique_column (mt (hc b j w) hb) (mt (hc k j w) hk))

def High (d : ℕ → ℕ) (n : ℕ) (F : R) := X^n ∣ cost d F

theorem high_columns (p : Pair a m s l h u v) (hφ : Graded φ)
    (hb : layer b 0 = -1)
    (he : High d n ((stage (transformed a l h u v φ) w).eval b)) :
    ∀ j, High d n ((φ (col a l h u v j)).coeff w) := by
  have hh : layer ((cost d b).coeff 0) 0 ≠ 0 := by
    rw [(cost_graded d).comm]
    rw [hb,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl,neg_ne_zero]
    exact one_ne_zero
  have ht : X^n ∣ (((stage (transformed a l h u v φ) w).map (cost d).toRingHom).eval
      ((cost d).toRingHom b)) := by
    rw [eval_map_apply]
    exact he
  intro j
  have hz := compatible_eval p (nested_compatible _ _ _ _ _ w hφ d) hh ht j
  rw [coeff_map,stage_coeff,transformed_coeff] at hz
  exact hz


def Thin (d : ℕ → ℕ) (n : ℕ) (F : R) := (cost d F).natDegree ≤ n

theorem Thin.sub {F G : R} (hF : Thin d n F) (hG : Thin d n G) : Thin d n (F-G) := by
  rw [Thin,map_sub]
  exact (natDegree_sub_le ..).trans (max_le hF hG)

theorem Thin.add {F G : R} (hF : Thin d n F) (hG : Thin d n G) : Thin d n (F+G) := by
  rw [Thin,map_add]
  exact natDegree_add_le_of_degree_le hF hG

theorem Thin.mul {F G : R} (hF : Thin d n F) (hG : Thin d m G) : Thin d (n+m) (F*G) := by
  rw [Thin,map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hF hG)

theorem Thin.zero (hF : Thin d n F) (hG : High d m F) (hm : n < m) : F = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd hG (nonzero_cost d hn)
  rw [natDegree_X_pow] at he
  exact hm.not_ge (he.trans hF)

theorem graded_unit (hφ : Graded φ) (d : ℕ → ℕ) (u : Multiset RTree) :
    (cost d ((φ (forest u)).coeff 0)).coeff 0 ≠ 0 := by
  have he : layer ((φ (forest u)).coeff 0) 0 = 1 := by
    rw [hφ.comm,(forest_bound _).2,map_one,coeff_one,ite_eq_left rfl]
  intro hz
  have ht := cost_constant d he
  rw [hz] at ht
  simp [layer] at ht

theorem remove_minor_at (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^w ∣ (transformed a l h u v φ).coeff i)
    (hm : (φ (forest u-forest v)).coeff w = 0) (i : ℕ) :
    (φ (col a l h u v i)).coeff w =
      ((factors (scaled φ) l - factors (scaled φ) h).coeff i).coeff w * (φ (forest u)).coeff 0 := by
  have hs := hd m
  rw [transformed_coeff,p.col_top] at hs
  have hc := remove_minor p hφ hd i
  have he : (transformed a l h u v φ).coeff i =
      (factors (scaled φ) l - factors (scaled φ) h).coeff i * φ (forest u) +
        (factors (scaled φ) h).coeff i * φ (forest u-forest v) := by
    rw [HighCol.transformed_difference p,HighCol.difference,coeff_sub,coeff_mul_C,coeff_mul_C,
      coeff_sub,map_sub]
    ring
  rw [← transformed_coeff,he,coeff_add,edge _ _ hc,left_edge _ _ hs,hm,mul_zero,add_zero]

theorem high_core (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^w ∣ (transformed a l h u v φ).coeff i)
    (hb : layer b 0 = -1)
    (he : High d m ((stage (transformed a l h u v φ) w).eval b))
    (hs : Thin d 1 ((φ (forest u-forest v)).coeff w)) :
    (φ (forest u-forest v)).coeff w = 0 ∧ ∀ i,
      High d m (((factors (scaled φ) l - factors (scaled φ) h).coeff i).coeff w) := by
  have hh := high_columns p hφ hb he
  have hm := hh m
  rw [p.col_top] at hm
  have hz := hs.zero hm (by have := p.three; omega)
  refine ⟨hz,fun i => ?_⟩
  have hi := hh i
  rw [remove_minor_at p hφ hd hz i,High,map_mul] at hi
  exact cancel_cost (graded_unit hφ _ _) hi


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.MarkDegrees ===
section
/-! Degree in the chosen increments after specialization. If all selected
marks exceed half the ambient order, each factor has increment degree at
most one. Positive root-variable powers lower this bound strictly. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (scaled factors)
open MvPolynomial (pderiv)
variable {a m n j s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {P Q : R[X]} {F G : R}

def Sparse (d : ℕ → ℕ) (n : ℕ) (P : R[X]) := ∀ j, Thin d n (P.coeff j)

theorem Sparse.zero (d : ℕ → ℕ) (n : ℕ) : Sparse d n 0 := by
  intro j; simp [Thin]

theorem Sparse.one (d : ℕ → ℕ) : Sparse d 0 1 := by
  intro j; rw [coeff_one]; split <;> simp [Thin]

theorem Sparse.mono (hp : Sparse d n P) (hn : n ≤ m) : Sparse d m P :=
  fun j => le_trans (hp j) hn

theorem Sparse.add (hp : Sparse d n P) (hq : Sparse d n Q) : Sparse d n (P+Q) := by
  intro j; rw [coeff_add]; exact (hp j).add (hq j)

theorem Sparse.sub (hp : Sparse d n P) (hq : Sparse d n Q) : Sparse d n (P-Q) := by
  intro j; rw [coeff_sub]; exact (hp j).sub (hq j)

theorem Sparse.mul (hp : Sparse d n P) (hq : Sparse d m Q) : Sparse d (n+m) (P*Q) := by
  intro j
  rw [Thin,coeff_mul,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun t _ => (hp t.1).mul (hq t.2)

theorem Sparse.sum {ι : Type} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, Sparse d n (f i)) : Sparse d n (∑ i ∈ s, f i) := by
  intro j
  rw [Thin,finsetSum_coeff,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun t ht => hf t ht j

theorem Sparse.constant (h : Thin d n F) : Sparse d n (C F) := by
  intro j; rw [coeff_C]; split
  · exact h
  simp [Thin]

theorem degree_factors (f : RTree → R[X]) (l : Multiset RTree) :
    (factors f l).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [HighCol.factors]
  | cons x l ih =>
    rw [HighCol.factors_cons,Multiset.card_cons,Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (by simp) ih)

theorem factor_bound {f : RTree → R[X]} (hf : ∀ x ∈ l, Sparse d 1 (f x)) (i : ℕ) :
    Sparse d (l.card-i) ((factors f l).coeff i) := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    rw [HighCol.factors,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact (Sparse.one d).mono (Nat.zero_le _)
    exact Sparse.zero _ _
  | cons x l ih =>
    have hx := hf x (by simp)
    have hh := ih (fun y hy => hf y (by simp [hy]))
    rw [HighCol.factors_cons,add_mul,coeff_add,coeff_C_mul,Multiset.card_cons]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,zero_add,Nat.add_comm]
      exact hx.mul (hh 0)
    | succ i =>
      rw [coeff_X_mul,Nat.add_sub_add_right]
      apply (hh i).add
      by_cases hi : i < l.card
      · exact (hx.mul (hh (i+1))).mono (by omega)
      have hd := degree_factors f l
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (factors f l).natDegree < i+1),mul_zero]
      exact Sparse.zero _ _

theorem cost_encoded (hd : d 0 = 0) (he : d 1 = 0) (F : R) :
    cost d (encode F) = C (encode F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [encode,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add]
  | mul_X F i hF =>
    rw [map_mul,map_mul,hF,encode_p,map_mul,map_pow,cost_p,cost_p,hd,he,pow_zero,mul_one,mul_one,
      map_mul,map_mul,map_pow]

theorem sparse_base (hd : d 0 = 0) (he : d 1 = 0) (F : R) : Sparse d 0 (base encode F) := by
  intro j
  rw [Thin,base_coeff,cost_encoded hd he,natDegree_C]

def free (S : Finset ℕ) := moved (base encode) (pay S (fun _ => 0) (fun _ => 1))

theorem free_graded (S : Finset ℕ) : Graded (free S) := moved_graded encode_pure _ _ _

theorem free_p (S : Finset ℕ) (i : ℕ) :
    free S (p i) = C (encode (p i))*X^i + (if i ∈ S then C (p i) else 0) := by
  simp [free,moved_p,base_p,pay]

theorem free_linear (hh : ∀ i ∈ S, i ≤ a ∧ a < 2*i)
    (hf : (wt F).natDegree ≤ a) :
    free S F = base encode F + ∑ i ∈ S, C (p i)*base encode (pderiv i F) := by
  rw [free,moved_eq (pay_zero S _ _)]
  · simp only [pay,Nat.cast_one,map_one,pow_zero,mul_one,one_mul]
    refine congrArg (base encode F + ·) ?_
    exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  intro i hi j hj
  have := hh _ hi
  have := hh _ hj
  rw [Connected.pderiv_of_degree ((pd_bound hf i).trans_lt (by omega : a-i < j)),map_zero]


structure Tall (a : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) : Prop where
  tall : ∀ i ∈ S, i ≤ a ∧ a < 2*i
  counted : ∀ i ∈ S, d i ≤ 1
  zero : d 0 = 0
  one : d 1 = 0

variable {q : Alpha a m s c k l h u v}

namespace Tall
variable (hh : Tall a S d)
include hh

theorem sparse (hf : (wt F).natDegree ≤ a) : Sparse d 1 (free S F) := by
  rw [free_linear hh.tall hf]
  refine ((sparse_base hh.zero hh.one F).mono (by decide : 0 ≤ 1)).add (Sparse.sum _ ?_)
  intro i hi
  have ht : Thin d 1 (p i) := by
    rw [Thin,cost_p]
    exact (natDegree_C_mul_X_pow_le ..).trans (hh.counted i hi)
  exact (Sparse.constant ht).mul (sparse_base hh.zero hh.one _)

theorem slope (hx : x.order = a) : Sparse d 1 (scaled (free S) x) :=
  hh.sparse (Obstruction.tail_bound hx)

theorem column (p : Pair a m s l h u v) (j : ℕ) :
    Sparse d (m-j) ((factors (scaled (free S)) l - factors (scaled (free S)) h).coeff j) := by
  have hl := factor_bound (f := scaled (free S)) (l := l) (fun _ hx => hh.slope (p.left _ hx)) j
  have hr := factor_bound (f := scaled (free S)) (l := h) (fun _ hx => hh.slope (p.right _ hx)) j
  rw [p.lenL] at hl
  rw [p.lenR] at hr
  rw [coeff_sub]
  exact hl.sub hr

theorem minor (q : Alpha a m s c k l h u v) : Sparse d 1 (free S (forest u - forest v)) := by
  apply hh.sparse
  rw [map_sub]
  have hs := q.small_lt.trans q.smaller
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound u).1.trans (q.totL.trans_le hs.le))
    ((forest_bound v).1.trans (q.totR.trans_le hs.le)))

end Tall

def Main (S : Finset ℕ) (l h : Multiset RTree) :=
  factors (scaled (free S)) l - factors (scaled (free S)) h

structure Leading (a : ℕ) (l h u v : Multiset RTree) (S : Finset ℕ) (w : ℕ) : Prop where
  full : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i
  monic : Precision (scaled (free S)) l h w
  small : (free S (forest u-forest v)).coeff w = 0
  positive : ∀ i, 0 < i → X^(w+1) ∣ (Main S l h).coeff i

theorem filtered (q : Alpha a m s c k l h u v) (hh : Tall a S d)
    (hd : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i)
    {b : R} (hb : layer b 0 = -1)
    (he : High d m ((stage (transformed a l h u v (free S)) w).eval b)) :
    Leading a l h u v S w := by
  have hp := remove_minor q.toPair (free_graded S) hd
  obtain ⟨hs,hg⟩ := high_core q.toPair (free_graded S) hd hb he (hh.minor q w)
  refine ⟨hd,hp,hs,fun i hi => X_pow_dvd_iff.mpr fun j hj => ?_⟩
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · exact (hh.column q.toPair _ _).zero (hg _) (by have := q.three; omega)
  exact X_pow_dvd_iff.mp (hp _) _ hj


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Lift ===
section
/-! If the leading genuine-root product has increment degree at least m,
the leading monic difference is independent of the root variable.
The first layer of the full difference is recovered before evaluation. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At factors scaled cross)
variable {a m n j s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

abbrev entries (S : Finset ℕ) := scaled (free S)
abbrev array (S : Finset ℕ) (h : Multiset RTree) (x : RTree) := cross (entries S) h x

theorem at_root (q : Pair a m s l h u v) (S : Finset ℕ) (hx : x ∈ l) :
    (transformed a l h u v (free S)).eval (-entries S x) = array S h x * (-free S (forest v)) := by
  rw [HighCol.transformed_difference q]
  exact HighCol.difference_eval hx _ _ _ _

theorem root_constant (S : Finset ℕ) (x : RTree) :
    layer ((-entries S x).coeff 0) 0 = -1 := by
  rw [entries,scaled,coeff_neg,show ∀ F, layer (-F) 0 = -layer F 0 by simp [layer],
    (free_graded S).comm,tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_one,coeff_one,ite_eq_left rfl]

theorem root_precision (q : Pair a m s l h u v) (hx : x ∈ l)
    (hd : X^w ∣ array S h x) : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i := by
  apply q.eval_dvd (free_graded S) (z := -entries S x)
    ((root_constant S x).trans_ne (neg_ne_zero.mpr one_ne_zero))
  rw [at_root q S hx]
  exact dvd_mul_of_dvd_left hd _

theorem root_coeff (q : Pair a m s l h u v) (hx : x ∈ l) (hd : X^w ∣ array S h x) :
    (stage (transformed a l h u v (free S)) w).eval ((-entries S x).coeff 0) =
      -(array S h x).coeff w * (free S (forest v)).coeff 0 := by
  rw [stage_eval_at _ _ _ (root_precision q hx hd),at_root q S hx,edge _ _ hd,coeff_neg]
  ring

theorem root_lift (q : Alpha a m s c k l h u v) (hx : x ∈ l) (hh : Tall a S d)
    (hd : X^w ∣ array S h x) (hg : High d m ((array S h x).coeff w)) :
    Leading a l h u v S w := by
  apply filtered q hh (root_precision q.toPair hx hd) (root_constant S x)
  rw [root_coeff q.toPair hx hd, High, map_mul, map_neg]
  rcases hg with ⟨t, ht⟩
  exact ⟨-(t * cost d ((free S (forest v)).coeff 0)), by rw [ht]; ring⟩

namespace Leading
variable (p : Leading a l h u v S w)
include p

theorem stage_constant :
    stage (Main S l h) w = C (((Main S l h).coeff 0).coeff w) := by
  ext i : 2
  rw [stage_coeff,coeff_C]
  split
  · subst i; rfl
  · rename_i hi
    exact X_pow_dvd_iff.mp (p.positive _ (Nat.pos_of_ne_zero hi)) _ (Nat.lt_succ_self _)

theorem full_constant (q : Pair a m s l h u v) :
    stage (transformed a l h u v (free S)) w = C ((free S (delta l h u v)).coeff w) := by
  let D := transformed a l h u v (free S)
  have he : stage D w = C ((D.coeff 0).coeff w) := by
    ext i : 2
    rw [stage_coeff,coeff_C]
    split
    · subst i; rfl
    · rename_i hi
      have hz := X_pow_dvd_iff.mp (p.positive _ (Nat.pos_of_ne_zero hi)) w (Nat.lt_succ_self _)
      rw [show D = transformed _ _ _ _ _ _ from rfl,transformed_coeff,
        remove_minor_at q (free_graded S) p.full p.small]
      exact mul_eq_zero_of_left hz _
  have hs := stage_eval_at D w (free S (StanleyM3.p a)) p.full
  rw [he,eval_C] at hs
  unfold D transformed at hs
  rw [cost_full] at hs
  exact he.trans (congrArg C hs)

theorem full_low : X^w ∣ free S (delta l h u v) := by
  rw [← cost_full (free S) a]
  exact dvd_eval p.full _

theorem full_value (q : Pair a m s l h u v) (hx : x ∈ l) (hd : X^w ∣ array S h x) :
    (free S (delta l h u v)).coeff w =
      -(array S h x).coeff w * (free S (forest v)).coeff 0 := by
  rw [← root_coeff q hx hd,p.full_constant q,eval_C]

theorem eval_monic (A : R[X]) :
    ((Main S l h).eval A).coeff w = ((Main S l h).coeff 0).coeff w := by
  rw [← stage_eval_at (Main S l h) _ _ p.monic,p.stage_constant,eval_C]

end Leading
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.OldMarks ===
section
/-! At a disjoint record, freeing any earlier marks preserves every
leading cross factor. Its only mark is the current one. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open HighCol (At scaled cross)
open MvPolynomial (pderiv)
variable {a m n i j s c k w b : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {S : Finset ℕ} {F G : R}

def stamp (i : ℕ) (c : ℚ[X]) := decode c * p 1^i

theorem stamp_mul (i j : ℕ) (c d : ℚ[X]) :
    stamp (i+j) (c*d) = stamp i c * stamp j d := by
  rw [stamp,stamp,stamp,pow_add,map_mul]; ring

def indicator (n i : ℕ) := if i=n then 1 else 0

structure Earlier (a b : ℕ) (S : Finset ℕ) : Prop where
  mem : a-b ∈ S
  high : ∀ i ∈ S, a-b ≤ i ∧ i ≤ a

theorem Earlier.tall (he : Earlier a b S) (hb : 2*b < a) (hp : 0 < b) :
    Tall a S (indicator (a-b)) := by
  refine ⟨fun i hi => ⟨(he.high _ hi).2,by have := he.high _ hi; omega⟩,?_,?_,?_⟩
  · intro i _; unfold indicator; split <;> omega
  · exact ite_eq_right (by omega)
  exact ite_eq_right (by omega)

theorem earlier_mark_order (tr : Trail q strong r) (he : Earlier a r.b S)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ∈ S) (hne : i ≠ a-r.b) :
    X^r.d ∣ base encode (pderiv i (x.Q-y.Q)) := by
  have ht := he.high i hi
  have hh := Record.earlier_mark tr hx hy (j := a-i) (by omega)
  rw [markAt,markAt,E_eq (q.maximal x hx),E_eq (q.maximal y hy),
    Nat.sub_sub_self ht.2] at hh
  apply encode_order
  rw [map_sub,map_sub]
  exact hh

theorem old_cross (tr : Trail q strong r) (he : Earlier a r.b S)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.d (entries S y - entries S x)
      (C (p (a-r.b)) * base encode (pderiv (a-r.b) (y.Q-x.Q))) := by
  have hg : (wt (y.Q-x.Q)).natDegree ≤ a := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((bounds _).1.trans_eq (q.maximal _ hy))
      ((bounds _).1.trans_eq (q.maximal _ hx)))
  have ht : X^r.d ∣ base encode (y.Q-x.Q) := base_agree _
    ((q.failure.pref.qagree q.toPair (by have := q.half; omega) hy hx).mono tr.small)
  rw [entries,scaled,scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy,
    sub_sub_sub_cancel_right,free_linear (he.tall r.half r.b_pos).tall hg]
  rw [← add_sum_erase _ _ he.mem,Close,← add_assoc,add_sub_right_comm,add_sub_cancel_right]
  exact dvd_add ht (dvd_sum fun i hi => dvd_mul_of_dvd_right
    (earlier_mark_order tr he hy hx (mem_erase.mp hi).2 (mem_erase.mp hi).1) _)

theorem lead_of_close {P Q : R[X]} (he : Close n P Q) (hi : i < n) (hq : At Q i F) :
    At P i F := ⟨(he.mono hi.le).dvd hq.dvd,(he.coeff hi).trans hq.coeff⟩

theorem old_factor (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg y ≠ r.seg x) : ∃ i f, r.geo ≤ i ∧ i ≤ r.d-2 ∧ f ≠ 0 ∧
    ∀ S, Earlier a r.b S →
      At (entries S y - entries S x) i (p (a-r.b) * stamp i f) := by
  have hh := r.slope_contact tr hy hx hn
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < r.d-1 at hi
  let G := pderiv (a-r.b) (y.Q-x.Q)
  have he : geom G = r.slope y - r.slope x := by
    simp only [G,map_sub,Record.slope,markAt,E_eq (q.maximal x hx),E_eq (q.maximal y hy)]
  have hz : X^i ∣ geom G := by
    rw [he]
    exact X_pow_dvd_iff.mpr fun j hj => not_not.mp (fun hn => Nat.find_min hh hj ⟨by omega,hn⟩)
  have hf : (geom G).coeff i ≠ 0 := he.symm ▸ hn
  have hmin := r.slope_agree tr hy hx
  have hg : r.geo ≤ i := le_of_not_gt fun h => hn (X_pow_dvd_iff.mp hmin _ h)
  refine ⟨i,_,hg,by omega,hf,fun S hS => ?_⟩
  apply lead_of_close (old_cross tr hS hx hy) (by omega)
  refine ⟨dvd_mul_of_dvd_right (encode_order hz) _,?_⟩
  rw [coeff_C_mul,encoded_layer]; rfl


theorem old_product (tr : Trail q strong r) (hx : x ∈ l+h)
    {t : Multiset RTree} (ht : ∀ y ∈ t, y ∈ l+h ∧ r.seg y ≠ r.seg x) :
    ∃ i f, t.card*r.geo ≤ i ∧ i ≤ t.card*(r.d-2) ∧ f ≠ 0 ∧
    ∀ S, Earlier a r.b S →
      At (array S t x) i (p (a-r.b)^t.card * stamp i f) := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,by simp,by simp,one_ne_zero,fun S _ => ?_⟩
    simp only [array,cross,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,stamp,
      pow_zero,map_one,mul_one]
    exact ⟨by simp,by simp⟩
  | @cons y t ih =>
    obtain ⟨hy,hn⟩ := ht y (Multiset.mem_cons_self ..)
    obtain ⟨j,c,hj,hj',hc,h₁⟩ := old_factor tr hx hy hn
    obtain ⟨i,d,hi,hi',hd,h₂⟩ := ih (fun z hz => ht _ (Multiset.mem_cons_of_mem hz))
    rw [Multiset.card_cons,Nat.succ_mul,Nat.succ_mul]
    refine ⟨j+i,c*d,by omega,by omega,mul_ne_zero hc hd,fun S hS => ?_⟩
    rw [array,HighCol.cross_cons,pow_succ',stamp_mul,mul_mul_mul_comm]
    exact (h₁ S hS).mul (h₂ S hS)

structure Row (r : Record q) (x : RTree) (w : ℕ) (f : ℚ[X]) : Prop where
  left : x ∈ l
  lower : m*r.geo ≤ w
  upper : w ≤ m*(r.d-2)
  ne : f ≠ 0
  cross : ∀ S, Earlier a r.b S → At (array S h x) w (p (a-r.b)^m * stamp w f)

theorem Record.row (tr : Trail q strong r) (hd : r.disjoint) (hx : x ∈ l) :
    ∃ w f, Row r x w f := by
  obtain ⟨i,f,h₁,h₂,h₃,h₄⟩ := old_product tr (show x ∈ l+h by simp [hx]) (t := h)
    (fun y hy => ⟨by simp [hy],(hd x hx y hy).symm⟩)
  rw [q.lenR] at h₁ h₂ h₄
  exact ⟨i,f,hx,h₁,h₂,h₃,h₄⟩

variable {f : ℚ[X]}
namespace Row
variable (row : Row r x w f)
include row

theorem lift (he : Earlier a r.b S) : Leading a l h u v S w := by
  have hr := row.cross _ he
  apply root_lift q row.left (he.tall r.half r.b_pos) hr.dvd
  rw [hr.coeff,High,map_mul,map_pow,cost_p,indicator,ite_eq_left rfl,pow_one,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem value (he : Earlier a r.b S) :
    (free S (delta l h u v)).coeff w =
      -(p (a-r.b)^m * stamp w f) * (free S (forest v)).coeff 0 := by
  rw [(row.lift he).full_value q.toPair row.left (row.cross S he).dvd,(row.cross S he).coeff]

end Row


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Extract ===
section
/-! Evaluate geometric coefficients after differentiating in free marks.
The two encodings p₀, p₁ keep the parameters independent of the marks. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HFT.High
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {a m n i j s c k w b : ℕ} {S : Finset ℕ} {F G : R}

def clearMarks : R →+* ℚ[X] :=
  MvPolynomial.eval₂Hom C fun i => if i=0 then X else if i=1 then 1 else 0

theorem clear_p (j : ℕ) :
    clearMarks (p j) = if j=0 then X else if j=1 then 1 else 0 := MvPolynomial.eval₂Hom_X' ..

theorem clear_high (hi : 1 < i) : clearMarks (p i) = 0 := by
  rw [clear_p,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem clear_decode (P : ℚ[X]) : clearMarks (decode P) = P := by
  induction P using Polynomial.induction_on' with
  | add F G hf hg => rw [map_add,map_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,clear_p]
    simp [clearMarks]

theorem clear_stamp (j : ℕ) (P : ℚ[X]) : clearMarks (stamp j P) = P := by
  rw [stamp,map_mul,map_pow,clear_decode,clear_p]
  simp

theorem clear_free (hS : ∀ i ∈ S, 1 < i) (F : R) :
    (free S F).map clearMarks = geom F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [free,moved,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,
      Polynomial.map_C,geom,RingHom.comp_apply]
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq,barR,clearMarks]
  | add F G hf hg => rw [map_add,Polynomial.map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,Polynomial.map_mul,hf,free_p,map_mul,geom_p,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,encode_p,
      map_mul,map_pow,clear_p,clear_p]
    split_ifs <;> simp_all [clear_high]

theorem clear_coeff (hS : ∀ i ∈ S, 1 < i) (F : R) (w : ℕ) :
    clearMarks ((free S F).coeff w) = (geom F).coeff w := by
  rw [← coeff_map,clear_free hS]

theorem free_pd (hi : i ∈ S) (hp : 1 < i) (F : R) (w : ℕ) :
    pderiv i ((free S F).coeff w) = (free S (pderiv i F)).coeff w := by
  induction F using MvPolynomial.induction_on generalizing w with
  | C c => cases w <;> simp [free,moved,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,coeff_add,map_add,hf,hg,map_add (pderiv i),map_add,coeff_add]
  | mul_X F j hf =>
    have he : pderiv i (encode (p j)) = 0 := by
      simp [encode_p,p,pderiv_X_of_ne (show 0 ≠ i by omega),
        pderiv_X_of_ne (show 1 ≠ i by omega)]
    change pderiv i ((free S (F*p j)).coeff w) = (free S (pderiv i (F*p j))).coeff w
    rw [map_mul,free_p,mul_add,coeff_add,map_add,pderiv_mul,map_add (free S),coeff_add,
      map_mul (free S),free_p,mul_add,coeff_add,← mul_assoc,← mul_assoc,coeff_mul_X_pow',
      coeff_mul_X_pow',coeff_mul_C,coeff_mul_C]
    have hu : pderiv i (if j ≤ w then (free S F).coeff (w-j) * encode (p j) else 0) =
        if j ≤ w then (free S (pderiv i F)).coeff (w-j) * encode (p j) else 0 := by
      split
      · rw [pderiv_mul,he,mul_zero,add_zero,hf]
      exact map_zero _
    rw [hu,add_assoc]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left hi,coeff_mul_C,coeff_mul_C,pderiv_mul,hf,p,pderiv_X_self,mul_one,mul_one]
    rw [show pderiv i (p j) = 0 from pderiv_X_of_ne hj,mul_zero,map_zero,coeff_zero,add_zero]
    congr 1
    split
    · rw [coeff_mul_C,coeff_mul_C,pderiv_mul,hf,
        show pderiv i (p j) = 0 from pderiv_X_of_ne hj,mul_zero,add_zero]
    rw [mul_zero,mul_zero,coeff_zero,map_zero]

theorem free_pd_iter (hi : i ∈ S) (hp : 1 < i) (F : R) (w m : ℕ) :
    pd i m ((free S F).coeff w) = (free S (pd i m F)).coeff w := by
  induction m with
  | zero => rfl
  | succ n ih => rw [pd_succ,ih,free_pd hi hp,pd_succ]

theorem clear_pd (hp : 1 < i) (F : R) (m : ℕ) :
    clearMarks (pd i m (p i ^ m * F)) = (m.factorial:ℚ[X]) * clearMarks F := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,pd_affine MvPolynomial.pderiv_one
      (show pderiv i (p i)=1 from pderiv_X_self i),map_add,map_mul,clear_high hp,zero_mul,
      zero_add,map_nsmul,one_mul,Nat.add_sub_cancel,ih,nsmul_eq_mul,Nat.factorial_succ,
      Nat.cast_mul,mul_assoc]

theorem clear_lower (hp : 1 < i) (F : R) (m : ℕ) :
    clearMarks (pd i m (p i ^ (m+1) * F)) = 0 := by
  rw [pow_succ,mul_assoc,clear_pd hp,map_mul,clear_high hp,zero_mul,mul_zero]

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Room ===
section
/-! Earlier completion. Differentiating before the geometric
specialization isolates a single possible completion, including the
endpoint where the last mark is repeated. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_pow pderiv_X_of_ne)
variable {a m n i j s c k w b : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {S : Finset ℕ} {F : R} {f : ℚ[X]}

theorem Earlier.above (he : Earlier a b S) (hh : 2*b<a) (hp : 0<b) :
    ∀ i ∈ S, 1 < i := fun i hi => by have := he.high _ hi; omega

theorem Earlier.single (a b : ℕ) : Earlier a b {a-b} :=
  ⟨by simp,by intro i hi; rw [mem_singleton.mp hi]; exact ⟨le_rfl,Nat.sub_le _ _⟩⟩

theorem Earlier.pair (hi : a-b ≤ i) (hi' : i ≤ a) : Earlier a b {i,a-b} := by
  refine ⟨by simp,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨hi,hi'⟩
  rw [mem_singleton.mp hj]
  exact ⟨le_rfl,Nat.sub_le _ _⟩

theorem pd_mixed_extract (he : Earlier a b S) (hh : 2*b<a) (hp : 0<b)
    (hi : i ∈ S) (F : R) (m j : ℕ) :
    (geom (pderiv i (pd (a-b) m F))).coeff j =
      clearMarks (pderiv i (pd (a-b) m ((free S F).coeff j))) := by
  have hu := he.above hh hp
  rw [free_pd_iter he.mem (hu _ he.mem),free_pd hi (hu _ hi),clear_coeff hu]

theorem mixed_completion (hz : complete n F = 0) (hb : 0 < b) (hi : 0 < i)
    (he : n = m*b+i+w) :
    m • layer (pderiv i (pd b (m-1) F)) w + (layer (pd b m F) w +
      complete w (pderiv i (pd b m F))) = 0 := by
  have ht := congrArg (fun G => pderiv i (pd b m G)) hz
  rw [pd_complete F hb (by omega),map_add,map_nsmul,Connected.pderiv_layer,
    ite_eq_left (by omega),Connected.pderiv_complete _ hi (by omega),
    show n-m*b-i=w by omega,pd_zero_poly,map_zero] at ht
  exact ht

theorem early_complete (h : X^w ∣ geom F) : geom (complete w F) = 0 := by
  rw [geo_complete,sum_eq_zero (fun i hi => X_pow_dvd_iff.mp h _ (mem_range.mp hi)),
    mul_zero,map_zero,zero_mul]

namespace Row
variable (hr : Row r x w f)
include hr

theorem form (he : Earlier a r.b S) :
    (free S (delta l h u v)).coeff w =
      p (a-r.b)^m * (-(stamp w f * (free S (forest v)).coeff 0)) := by
  rw [hr.value he]; ring

theorem main :
    (geom (pd (a-r.b) m (delta l h u v))).coeff w = -(m.factorial:ℚ[X])*f := by
  let S := ({a-r.b} : Finset ℕ)
  have hs : Earlier a r.b S := Earlier.single ..
  have hp := hs.above r.half r.b_pos
  rw [← clear_coeff hp,← free_pd_iter hs.mem (hp _ hs.mem),hr.form hs,clear_pd (hp _ hs.mem),
    map_neg,map_mul,clear_stamp,clear_coeff hp,geom_zero (forest_bound _).2]
  ring

theorem nonzero : (geom (pd (a-r.b) m (delta l h u v))).coeff w ≠ 0 := by
  rw [hr.main]
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hr.ne

theorem lower_weight : (m-1)*a+s < m*(a-r.b)+w := by
  by_contra! hn
  have hh : layer (delta l h u v) (m*(a-r.b)+w) = 0 :=
    layers_agree (agree_sub.mpr q.interval) (by omega)
  have he := congrArg (pd (a-r.b) m) hh
  rw [pd_layer,ite_eq_left (by omega),Nat.add_sub_cancel_left,pd_zero_poly] at he
  exact hr.nonzero (by rw [geom_coeff,he,map_zero])

theorem mixed_before (hi : a-r.b ≤ i) (hi' : i ≤ a) :
    X^w ∣ geom (pderiv i (pd (a-r.b) m (delta l h u v))) := by
  have he := Earlier.pair hi hi'
  have hz := (hr.lift he).full_low
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [pd_mixed_extract he r.half r.b_pos (by simp),X_pow_dvd_iff.mp hz j hj,pd_zero_poly,
    map_zero,map_zero]

theorem mixed_low (hi : a-r.b < i) (hi' : i ≤ a) :
    (geom (pderiv i (pd (a-r.b) (m-1) (delta l h u v)))).coeff w = 0 := by
  have he := Earlier.pair hi.le hi'
  have hm := q.three
  have hp := he.above r.half r.b_pos _ he.mem
  rw [pd_mixed_extract he r.half r.b_pos (by simp),hr.form he,pd_comm,pderiv_mul,pderiv_pow,
    show pderiv i (p (a-r.b)) = 0 from pderiv_X_of_ne hi.ne,mul_zero,zero_mul,zero_add]
  rw [show p (a-r.b)^m = p (a-r.b)^(m-1+1) from congrArg _ (Nat.sub_add_cancel (by omega)).symm]
  exact clear_lower hp _ _

end Row

namespace Row
variable (hr : Row r x w f)
include hr

theorem forbidden (hi : a-r.b ≤ i) (hi' : i ≤ a)
    (he : m*a+s+1=m*(a-r.b)+i+w) : False := by
  have hb := r.half
  have hm := q.three
  have hv := mixed_completion (zero_delta q.toPair) (by omega : 0 < a-r.b)
    (by omega : 0 < i) he
  have hq := congrArg (fun F => (geom F).coeff w) hv
  rw [map_add,map_nsmul,map_add,early_complete (hr.mixed_before hi hi'),add_zero,
    geom_layer,geom_layer,coeff_add,nsmul_eq_mul,coeff_natCast_mul,← nsmul_eq_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    ite_eq_left rfl,ite_eq_left rfl,map_zero,coeff_zero] at hq
  rcases hi.eq_or_lt with rfl|hi
  · have he' : pderiv (a-r.b) (pd (a-r.b) (m-1) (delta l h u v)) =
        pd (a-r.b) m (delta l h u v) := by rw [← pd_succ,Nat.sub_add_cancel (by omega)]
    rw [he',← succ_nsmul,nsmul_eq_mul] at hq
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hr.nonzero hq
  rw [hr.mixed_low hi hi',smul_zero,zero_add] at hq
  exact hr.nonzero hq

theorem long : (m+1)*r.b+s+2 ≤ a+w := by
  have hb := r.half
  have hm := q.three
  have hn := hr.lower_weight
  have hg := hr.upper
  have h₁ : w ≤ m*r.b := hg.trans (Nat.mul_le_mul_left _ (by have := r.size; omega))
  have h₂ : m*(a-r.b)+m*r.b = m*a := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have h₃ : (m-1)*a+a = m*a := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [Nat.succ_mul]
  by_contra! he
  exact hr.forbidden (i := m*r.b+s+1-w) (by omega) (by omega) (by omega)

end Row

/-- The earlier-completion interval, valid also at m = 3. -/
theorem alpharoom (tr : Trail q strong r) (hd : r.disjoint) :
    (m+1)*r.b+s+2 ≤ a+m*(r.d-2) := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨w,f,hw⟩ := Record.row tr hd hx
  exact hw.long.trans (Nat.add_le_add_left hw.upper a)



theorem budget (tr : Trail q strong r) (hd : r.disjoint) :
    m*(r.b-r.d+2)+r.b+s+2 ≤ a := by
  have hr := alpharoom tr hd
  have he : m*(r.b-r.d+2)+m*(r.d-2)=m*r.b := by
    rw [← Nat.mul_add]
    congr 1
    have := r.geo_le
    have := r.size
    omega
  rw [Nat.succ_mul] at hr
  omega

theorem spaced (tr : Trail q strong r) (hd : r.disjoint) : 2*r.b+k < a := by
  rcases tr.segment with he|⟨ht,hh⟩
  · have hv := (Nat.mul_le_mul_right k q.three).trans_lt q.narrow
    omega
  have hu := Nat.mul_le_mul_right (r.b-r.d+2) q.three
  have hb := budget tr hd
  omega

theorem room_four (tr : Trail q strong r) (hd : r.disjoint) (hm : 4 ≤ m) :
    2*(r.b+r.geo) < a := by
  have hg := r.geo_lt
  rcases tr.segment with he|⟨ht,hh⟩
  · have hv := (Nat.mul_le_mul_right k hm).trans_lt q.narrow
    have := tr.small
    omega
  have hu := Nat.mul_le_mul_right (r.b-r.d+2) hm
  have hb := budget tr hd
  omega

structure LocalBudget (a b e : ℕ) : Prop where
  outer : 2*b+e < a
  inner : 2*e < a-b
  third : a < 3*(a-(b+e))
  second : a-2*(a-(b+e)) < e

theorem local_budget (tr : Trail q strong r) (hd : r.disjoint) {e : ℕ}
    (hp : 0 < e) (he : e ≤ r.geo) : LocalBudget a r.b e := by
  have := spaced tr hd
  have := tr.geo_lt
  have := r.lower
  constructor <;> omega


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.TwoMoves ===
section
/-! With two free marks, only the later one can occur twice.
The second derivative is kept as a scalar multiple of the coefficient. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open StanleyM3.Path (E E_eq)
open MvPolynomial (pderiv pderiv_mul)
variable {K : Type} [CommRing K] [Algebra ℚ K] [IsDomain K] [CharZero K]
variable {T : R →ₐ[ℚ] K} {D : ℕ → K} {i j : ℕ} {F : R}

omit [Algebra ℚ K] in
theorem affine_eval (P : K[X]) (d e : K) (hd : derivative P = C d + X*C e) :
    2 * P.eval 1 = 2 * (P.eval 0 + d) + e := by
  have hz : derivative (C 2 * P - (C (2*d)*X + C e * X^2)) = 0 := by
    rw [derivative_sub,derivative_C_mul,hd,derivative_add,derivative_C_mul,derivative_C_mul,
      derivative_X,derivative_X_pow,map_mul]
    norm_num
    ring
  have he := congrArg (eval 1) (eq_C_of_derivative_eq_zero hz)
  rw [eval_sub,eval_mul,eval_C,eval_add,eval_mul,eval_C,eval_X,eval_mul,eval_C,eval_pow,
    eval_X,eval_C,coeff_zero_eq_eval_zero] at he
  simp only [eval_sub,eval_mul,eval_C,eval_add,eval_X,eval_pow,one_pow,mul_one,mul_zero,
    zero_pow (show 2 ≠ 0 by decide),zero_add,sub_zero] at he
  linear_combination he

theorem two_moves (hij : i ≠ j) (hD : ∀ r ∉ ({i,j} : Finset ℕ), D r = 0)
    (hh : pderiv i (pderiv i F) = 0)
    (hm : pderiv j (pderiv i F) = 0)
    (ht : pderiv j (pderiv j (pderiv j F)) = 0) :
    2 * moved T D F = 2 * (T F + D i*T (pderiv i F) + D j*T (pderiv j F)) +
      D j ^ 2*T (pderiv j (pderiv j F)) := by
  have hi : ray T D (pderiv i F) = C (T (pderiv i F)) := by
    apply ray_const hD
    intro t hu
    rcases mem_insert.mp hu with rfl|ht'
    · rw [hh,map_zero]
    rw [mem_singleton.mp ht',hm,map_zero]
  have ht' : ray T D (pderiv j (pderiv j F)) = C (T (pderiv j (pderiv j F))) := by
    apply ray_const hD
    intro t hu
    rcases mem_insert.mp hu with rfl|ht'
    · rw [MvPolynomial.pderiv_comm,MvPolynomial.pderiv_comm t j,hm,map_zero,map_zero]
    rw [mem_singleton.mp ht',ht,map_zero]
  have hu : ray T D (pderiv j F) = C (T (pderiv j F)) +
      X*C (D j*T (pderiv j (pderiv j F))) := by
    have hz : derivative (ray T D (pderiv j F) - X*C (D j*T (pderiv j (pderiv j F)))) = 0 := by
      rw [derivative_sub,ray_derivative T hD,sum_pair hij,ht',MvPolynomial.pderiv_comm i j,hm,
        map_zero,mul_zero,zero_add,derivative_mul,derivative_X,derivative_C,mul_zero, add_zero,one_mul,map_mul,sub_self]
    have he := eq_C_of_derivative_eq_zero hz
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
    exact sub_eq_iff_eq_add.mp he
  rw [← ray_one,← ray_zero T D F,add_assoc (eval 0 _)]
  apply affine_eval
  rw [ray_derivative T hD,sum_pair hij,hi,hu]
  simp only [map_mul,map_add,map_pow]
  ring


variable {a m s c k e n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def half : R := MvPolynomial.C (1/2)

theorem half_mul : half * 2 = 1 := by
  change MvPolynomial.C _ * (2:R) = _
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* R) 2,← map_mul]
  norm_num

theorem pair_free (hi : i ≤ a) (_hj : j ≤ a) (hij : j < i)
    (hh : a < i+j) (ht : a < 3*j) (ho : x.order = a) :
    free {i,j} x.Q = base encode x.Q + C (p i) * base encode (pderiv i x.Q) +
      C (p j)*base encode (pderiv j x.Q) +
      C half * (C (p j)^2 * base encode (pderiv j (pderiv j x.Q))) := by
  have he := two_moves (T := base encode) hij.ne'
    (pay_zero _ (fun _ => 0) (fun _ => 1))
    (quadratic_zero ho (i := i) (j := i) (by omega) hi)
    (quadratic_zero ho hh hi) (cubic_zero ho (by omega) (by omega))
  have hs := congrArg (fun f : R[X] => C half * f) he
  have h2 : C half * (2:R[X]) = 1 := by rw [← map_ofNat C 2,← map_mul,half_mul,map_one]
  simp only [pay,mem_insert,mem_singleton,true_or,or_true,ite_true,Nat.cast_one,map_one,
    one_mul,pow_zero,mul_one,← mul_assoc (C half) 2,h2] at hs
  rw [free]
  rw [mul_add,← mul_assoc (C half) 2,h2,one_mul] at hs
  exact hs

namespace Record
variable (r : Record q)

abbrev marks (e : ℕ) : Finset ℕ := {a-r.b,a-(r.b+e)}
abbrev dataAt (e : ℕ) := entries (r.marks e)
abbrev quad (e : ℕ) := mix (a-(r.b+e)) (a-(r.b+e))

theorem data_formula (hb : LocalBudget a r.b e) (he : 0 < e) (ho : x.order = a) :
    free (r.marks e) x.Q = base encode x.Q +
      C (p (a-r.b)) * base encode (E x r.b) +
      C (p (a-(r.b+e)))*base encode (E x (r.b+e)) +
      C Disjoint.half * (C (p (a-(r.b+e)))^2 *
        base encode (pderiv (a-(r.b+e)) (pderiv (a-(r.b+e)) x.Q))) := by
  have := hb.outer
  rw [E_eq ho,E_eq ho]
  exact pair_free (by omega) (by omega) (by omega) (by omega) hb.third ho

theorem data_coeff (hb : LocalBudget a r.b e) (he : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < k) :
    (r.dataAt e y - r.dataAt e x).coeff n =
      p (a-r.b) * stamp n ((r.slope y - r.slope x).coeff n) +
      p (a-(r.b+e)) * stamp n ((r.B e y - r.B e x).coeff n) +
      Disjoint.half * p (a-(r.b+e))^2 * stamp n ((r.quad e y - r.quad e x).coeff n) := by
  have ht := base_agree encode (q.failure.pref.qagree q.toPair (by have := q.half; omega) hy hx)
  have hh := X_pow_dvd_iff.mp ht n hn
  rw [map_sub,coeff_sub,sub_eq_zero] at hh
  rw [dataAt,entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right,map_sub,r.data_formula hb he (q.maximal _ hy),
    r.data_formula hb he (q.maximal _ hx)]
  simp only [coeff_sub,coeff_add,coeff_C_mul,← map_pow C,hh,stamp,map_sub decode,
    slope,markAt,B,quad,mix]
  simp only [encoded_layer]
  ring

end Record


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Projection ===
section
/-! Read a plane section of a leading product over the field ℚ(ξ).
Both the carrier label p₁ and the cost parameter t are independent
of the two direction parameters. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At)
variable {a m n i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

abbrev K := FractionRing ℚ[X]
abbrev emb := algebraMap ℚ[X] K

theorem emb_inj : Function.Injective emb := IsFractionRing.injective ℚ[X] K
theorem emb_ne {f : ℚ[X]} (hf : f ≠ 0) : emb f ≠ 0 := (map_ne_zero_iff _ emb_inj).mpr hf

def plane (i j : ℕ) (Z V : K[X]) : R →+* K[X] :=
  MvPolynomial.eval₂Hom (C.comp (emb.comp C)) fun k =>
    if k=0 then C (emb X) else if k=1 then 1 else if k=i then Z else if k=j then V else 0

theorem plane_p (i j : ℕ) (Z V : K[X]) (k : ℕ) : plane i j Z V (p k) =
    if k=0 then C (emb X) else if k=1 then 1 else if k=i then Z else if k=j then V else 0 :=
  MvPolynomial.eval₂Hom_X' ..

theorem plane_scalar (i j : ℕ) (Z V : K[X]) (F : ℚ[X]) :
    plane i j Z V (decode F) = C (emb F) := by
  induction F using Polynomial.induction_on' with
  | add F G h k => rw [map_add,map_add,h,k,map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,plane_p,
      ite_eq_left rfl,map_mul,map_pow,map_mul,map_pow]
    have he : plane i j Z V (MvPolynomial.C a) = C (emb (C a)) := by simp [plane]
    rw [he]

theorem plane_stamp (i j : ℕ) (Z V : K[X]) (F : ℚ[X]) (n : ℕ) :
    plane i j Z V (stamp n F) = C (emb F) := by
  rw [stamp,map_mul,plane_scalar,map_pow,plane_p,ite_eq_right one_ne_zero,ite_eq_left rfl,
    one_pow,mul_one]

def Record.out (r : Record q) (e : ℕ) := plane (a-r.b) (a-(r.b+e))

theorem Record.projected (hb : LocalBudget a r.b e) (hp : 0 < e) (Z V : K[X])
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < k) :
    r.out e Z V ((r.dataAt e y - r.dataAt e x).coeff n) =
      Z * C (emb ((r.slope y-r.slope x).coeff n)) +
      V * C (emb ((r.B e y-r.B e x).coeff n)) +
      r.out e Z V Disjoint.half * V^2 * C (emb ((r.quad e y-r.quad e x).coeff n)) := by
  have := hb.outer
  have := r.b_pos
  have hi (i j : ℕ) (hh : 1 < j) (hlt : j < i) :
      plane i j Z V (p i) = Z ∧ plane i j Z V (p j) = V := by
    rw [plane_p,plane_p]
    split_ifs <;> first | omega | simp_all
  obtain ⟨h₁,h₂⟩ := hi (a-r.b) (a-(r.b+e)) (by omega) (by omega)
  rw [r.data_coeff hb hp hx hy hn]
  simp only [out,map_add,map_mul,map_pow,plane_stamp,h₁,h₂]

theorem Record.data_close (hb : LocalBudget a r.b e) (hp : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ k)
    (hs : Close n (r.slope y) (r.slope x))
    (hv : Close n (r.B e y) (r.B e x))
    (hq : Close n (r.quad e y) (r.quad e x)) :
    Close n (r.dataAt e y) (r.dataAt e x) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [r.data_coeff hb hp hx hy (by omega),X_pow_dvd_iff.mp hs _ hj,
    X_pow_dvd_iff.mp hv _ hj,X_pow_dvd_iff.mp hq _ hj]
  simp [stamp]

theorem lead_projection {K : Type} [Field K] {D : R[X]} {π : R →+* K[X]} {P : K[X]}
    (hd : X^n ∣ D) (he : π (D.coeff n) = P) (hn : P ≠ 0) :
    D.natTrailingDegree = n ∧ π D.trailingCoeff = P ∧ D ≠ 0 := by
  have hh : D.coeff n ≠ 0 := fun e => hn (by rw [← he,e,map_zero])
  have ht : At D n (D.coeff n) := ⟨hd,rfl⟩
  exact ⟨ht.order hh,by rw [ht.trail hh,he],ht.nonzero hh⟩

def curve (F : Series) : K[X] := F.map emb

theorem curve_inj : Function.Injective curve := Polynomial.map_injective _ emb_inj

theorem curve_sub (F G : Series) : curve (F-G) = curve F - curve G := Polynomial.map_sub ..

theorem curve_coeff (F : Series) (j : ℕ) : (curve F).coeff j = emb (F.coeff j) := coeff_map ..

theorem curve_order (F : Series) :
    (curve F).natTrailingDegree = F.natTrailingDegree := by
  by_cases h : F = 0
  · simp [h,curve]
  have hh : X^F.natTrailingDegree ∣ curve F := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [curve_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,map_zero]
  exact (Lead.order (F := curve F) (n := F.natTrailingDegree)
    ⟨hh,curve_coeff F _⟩ (emb_ne (trailingCoeff_ne_zero.mpr h)))


theorem cross_rows {S : Finset ℕ} (p : Pair a m s l h u v)
    (hd : ∀ x ∈ l, ∀ y ∈ h,
      entries S y-entries S x ≠ 0 ∧ 0 < (entries S y-entries S x).natTrailingDegree) :
    ∃ w, HighCol.Rows (entries S) l h w ∧ HighCol.Rows (entries S) h l w := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hh : Common (l+h) (fun z => (entries S z).coeff 0) := by
    apply p.cross_common
    intro z hz y hy
    have he := coeff_eq_zero_of_lt_natTrailingDegree (hd z hz y hy).2
    rw [coeff_sub,sub_eq_zero] at he
    exact he.symm
  apply HighCol.rows_of_pair p (free_graded S)
    (b := (entries S x).coeff 0) (fun z hz y hy => sub_ne_zero.mp (hd z hz y hy).1)
    _ (fun z hz => hh z hz x (by simp [hx]))
  have he := root_constant S x
  rw [coeff_neg,show ∀ A, layer (-A) 0 = -layer A 0 by simp [layer],neg_inj] at he
  exact he.trans_ne one_ne_zero

theorem Face.positive {D : R[X]} {G : K[X]} {π : R →+* K[X]}
    (h : Face π D G) (hn : G ≠ 0) :
    D ≠ 0 ∧ 0 < D.natTrailingDegree :=
  ⟨trailingCoeff_ne_zero.mp (face_ne h hn),(h.other hn).1.trans_eq (h.other hn).2.1.symm⟩


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Contact ===
section
/-! Old contacts at a pair of rows, including the possible loss of
the v term when both the spacing and the old contact are minimal. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At)
variable {a m n i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

structure Touch (r : Record q) (x y : RTree) (i : ℕ) : Prop where
  left : x ∈ l+h
  right : y ∈ l+h
  low : r.geo ≤ i
  high : i+2 ≤ r.d
  close : Close i (r.slope y) (r.slope x)
  hit : (r.slope y-r.slope x).coeff i ≠ 0

theorem contact (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg y ≠ r.seg x) : ∃ i, Touch r x y i := by
  have hh := r.slope_contact tr hy hx hn
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < r.d-1 at hi
  have he : Close i (r.slope y) (r.slope x) := X_pow_dvd_iff.mpr fun j hj =>
    not_not.mp (fun hn => Nat.find_min hh hj ⟨by omega,hn⟩)
  have hg : r.geo ≤ i := le_of_not_gt fun h => hn (X_pow_dvd_iff.mp (r.slope_agree tr hy hx) _ h)
  exact ⟨i,hx,hy,hg,by omega,he,hn⟩

theorem cross_contact (tr : Trail q strong r) (hd : r.disjoint) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ i, Touch r x y i := contact tr (by simp [hx]) (by simp [hy]) (hd _ hx _ hy).symm

namespace Touch
variable (ht : Touch r x y i)
include ht

theorem pos : 0 < i := r.positive.trans_le ht.low
theorem bound (tr : Trail q strong r) : i < k := by have := ht.high; have := tr.small; omega
theorem L_close (tr : Trail q strong r) : Close i (r.L y) (r.L x) :=
  ((r.slope_difference tr ht.right ht.left).symm.mono (by have := ht.high; omega)).dvd ht.close

theorem L_head (tr : Trail q strong r) :
    (r.L y-r.L x).coeff i = (r.slope y-r.slope x).coeff i :=
  (r.slope_difference tr ht.right ht.left).symm.coeff (by have := ht.high; omega)

theorem gamma_head (tr : Trail q strong r) (hi : i = r.geo) :
    r.γ y-r.γ x = (r.slope y-r.slope x).coeff i := by
  rw [← ht.L_head tr,hi,coeff_sub]
  exact (r.leading tr.prior ht.right ht.left).symm

theorem gamma_eq (tr : Trail q strong r) : r.γ y = r.γ x ↔ r.geo < i := by
  constructor
  · intro he
    exact ht.low.lt_of_ne (fun h => ht.hit (by rw [← ht.gamma_head tr h.symm,he,sub_self]))
  intro hh
  apply sub_eq_zero.mp
  rw [← r.leading tr.prior ht.right ht.left]
  exact sub_eq_zero.mpr ((ht.L_close tr).coeff hh)

theorem R_close (tr : Trail q strong r) : Close i (r.Rseg y) (r.Rseg x) := by
  have he := ht.L_close tr
  rw [Record.L,Record.L,r.current_path ht.right,r.current_path ht.left] at he
  have hp : Close r.d (pathProd y (r.b-r.d)) (pathProd x (r.b-r.d)) :=
    (tr.prior _ ht.right _ ht.left _ (r.cut _ ht.right).2.2.1).product
  exact he.left_cancel (hp.mono (by have := ht.high; omega)) (by rw [path_zero]; exact one_ne_zero)

theorem R_head (tr : Trail q strong r) :
    (r.Rseg y-r.Rseg x).coeff i = (r.slope y-r.slope x).coeff i := by
  have hp : Close r.d (pathProd y (r.b-r.d)) (pathProd x (r.b-r.d)) :=
    (tr.prior _ ht.right _ ht.left _ (r.cut _ ht.right).2.2.1).product
  rw [← ht.L_head tr,Record.L,Record.L,r.current_path ht.right,r.current_path ht.left,
    coeff_sub _ _ i,coeff_sub _ _ i,(hp.mul_right _).coeff (by have := ht.high; omega),
    ← coeff_sub (pathProd _ _ * _),← mul_sub]
  rw [left_edge _ _ (ht.R_close tr),path_zero,one_mul,coeff_sub]

end Touch

theorem local_delta (r : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : r.corrected e y = r.corrected e x) :
    deriv (a-(r.b+e)) (Path.lower y r.b) - deriv (a-(r.b+e)) (Path.lower x r.b) =
      r.defect e x - r.defect e y := by
  rw [local_deriv r hx,local_deriv r hy]
  unfold Record.corrected at he
  linear_combination he

theorem quad_eq (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (he : e ≤ r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : r.corrected e y = r.corrected e x) : r.quad e y = r.quad e x := by
  have := hb.outer
  have := hb.inner
  have := hb.second
  have hd : Close e (deriv (a-(r.b+e)) (Path.lower y r.b))
      (deriv (a-(r.b+e)) (Path.lower x r.b)) := by
    rw [Close,local_delta r hx hy hs]
    unfold Record.defect
    split
    · exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact dvd_sub (dvd_zero _) (dvd_zero _)
  exact twohigh_eq tr hy hx (by omega) (by omega) (by omega) (by omega) (by omega)
    he (by omega) hd hd

namespace Touch
variable (ht : Touch r x y i)
include ht

theorem defect_close (tr : Trail q strong r) : Close i (r.defect e x) (r.defect e y) := by
  unfold Record.defect
  split
  · rename_i hh
    rcases ht.low.eq_or_lt with he|he
    · rw [hh,he]
      exact Close.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)
    rw [(ht.gamma_eq tr).mpr he]; exact Close.refl ..
  exact Close.refl ..

theorem defect_head (tr : Trail q strong r) (e : ℕ) :
    (r.defect e x-r.defect e y).coeff i =
      if e=r.geo ∧ i=r.geo then -(r.slope y-r.slope x).coeff i else 0 := by
  unfold Record.defect
  by_cases he : e=r.geo
  · rw [ite_eq_left he,ite_eq_left he,← sub_mul,← map_sub,coeff_C_mul_X_pow]
    by_cases hi : i=r.geo
    · rw [ite_eq_left (hi.trans he.symm),ite_eq_left (And.intro he hi),
        ← ht.gamma_head tr hi,neg_sub]
    rw [ite_eq_right (show i ≠ e by omega),ite_eq_right (by simp [hi])]
  rw [ite_eq_right he,ite_eq_right he,ite_eq_right (by simp [he]),sub_zero,coeff_zero]

theorem B_relation (_tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hs : r.corrected e y = r.corrected e x) :
    Close (r.d+e) (r.B e y - r.B e x)
      ((r.L y-r.L x) * (r.corrected e y - r.defect e y) +
        r.L x * (r.defect e x - r.defect e y)) := by
  have he := (r.corrected_transfer ht.right hb.outer).sub (r.corrected_transfer ht.left hb.outer)
  rw [hs] at *
  convert he using 1
  ring

theorem B_close (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hs : r.corrected e y = r.corrected e x) : Close i (r.B e y) (r.B e x) := by
  have he := (ht.B_relation tr hb hs).mono (show i ≤ r.d+e by have := ht.high; omega)
  exact he.dvd (dvd_add (dvd_mul_of_dvd_left (ht.L_close tr) _)
    (dvd_mul_of_dvd_right (ht.defect_close tr) _))

theorem B_head (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (hs : r.corrected e y = r.corrected e x) :
    (r.B e y - r.B e x).coeff i = (r.slope y-r.slope x).coeff i *
      ((r.corrected e x).coeff 0 - (if e=r.geo ∧ i=r.geo then 1 else 0)) := by
  have he := (ht.B_relation tr hb hs).coeff (show i < r.d+e by have := ht.high; omega)
  have h₀ : (r.defect e y).coeff 0 = 0 := by
    rw [Record.defect]
    split
    · rw [coeff_C_mul_X_pow,ite_eq_right hp.ne]
    rw [coeff_zero]
  rw [he,coeff_add,edge _ _ (ht.L_close tr),ht.L_head tr,left_edge _ _ (ht.defect_close tr),
    ht.defect_head tr e,Record.L,path_zero,one_mul,hs,coeff_sub (r.corrected e x),h₀]
  split <;> ring

end Touch



namespace Touch
variable (ht : Touch r x y i)
include ht

theorem data_close (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x) :
    Close i (r.dataAt e y) (r.dataAt e x) :=
  Record.data_close hb hp ht.left ht.right (ht.bound tr).le ht.close (ht.B_close tr hb hs)
    (by rw [quad_eq tr hb he ht.left ht.right hs]; exact Close.refl ..)

theorem data_head (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x)
    (Z V : K[X]) :
    r.out e Z V ((r.dataAt e y-r.dataAt e x).coeff i) =
      (Z + V*C (emb ((r.corrected e x).coeff 0 - (if e=r.geo ∧ i=r.geo then 1 else 0)))) *
        C (emb ((r.slope y-r.slope x).coeff i)) := by
  rw [Record.projected hb hp Z V ht.left ht.right (ht.bound tr),ht.B_head tr hb hp hs,
    quad_eq tr hb he ht.left ht.right hs,sub_self,coeff_zero,map_zero emb,map_zero C,mul_zero,add_zero,
    map_mul,map_mul]
  ring

theorem data_order (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x) :
    (r.dataAt e y-r.dataAt e x).natTrailingDegree = i ∧ r.dataAt e y-r.dataAt e x ≠ 0 := by
  have he' := ht.data_head tr hb hp he hs 1 0
  rw [zero_mul,add_zero,one_mul] at he'
  obtain ⟨hh,_,hn⟩ := lead_projection (ht.data_close tr hb hp he hs) he'
    (C_ne_zero.mpr (emb_ne ht.hit))
  exact ⟨hh,hn⟩

end Touch


end StanleyM3.Disjoint
end

end
