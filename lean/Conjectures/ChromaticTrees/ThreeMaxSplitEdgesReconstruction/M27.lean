import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M26

noncomputable section

-- === StanleyM3.Disjoint.Change ===
section
/-! Off-label contacts of a new segment. The first derivative in the
new direction determines the linear coefficient of every projected
factor, even in the presence of the quadratic term. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
variable {a m i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def Record.label (r : Record q) (e : ℕ) (x : RTree) := curve (r.corrected e x)

namespace Record.Next
variable (n : r.Next e)
include n

theorem contact_range (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : r.new e y ≠ r.new e x) :
    ¬Close (e-1) (r.corrected e y) (r.corrected e x) := by
  intro he
  have h₁ : (r.new e y).order = e := (n.actual (by omega) hy).upper_order n.pos
  have h₂ : (r.new e x).order = e := (n.actual (by omega) hx).upper_order n.pos
  apply hd
  apply geometric_prefix (h₁.trans h₂.symm)
  intro j hj
  rw [h₁] at hj
  rw [← geom_coeff,map_sub,← n.corrected_difference tr hb hy hx]
  exact X_pow_dvd_iff.mp he j hj

theorem label_iff (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.label e y = r.label e x ↔ r.new e y = r.new e x := by
  constructor
  · intro he
    by_contra hh
    apply n.contact_range tr hb hx hy hh
    rw [show r.corrected e y = r.corrected e x from curve_inj he]
    exact Close.refl ..
  intro he
  apply curve_inj.eq_iff.mpr
  rw [← sub_eq_zero,n.corrected_difference tr hb hy hx,he,sub_self]

theorem label_varies (tr : Trail q strong r) (hb : 2*r.b+e<a) :
    ¬Common (l+h) (r.label e) := by
  intro he
  apply n.vary
  intro x hx y hy
  exact code_eq_iff.mpr ⟨iff_of_true (n.actual (by omega) hx) (n.actual (by omega) hy),
    fun _ => (n.label_iff tr hb hy hx).mp (he _ hx _ hy)⟩

theorem contact_pos (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : r.label e y ≠ r.label e x) :
    ∃ i, 0 < i ∧ i < e-1 ∧ Close i (r.corrected e y) (r.corrected e x) ∧
      (r.corrected e y - r.corrected e x).coeff i ≠ 0 := by
  have hh := n.contact_range tr hb hx hy (mt (n.label_iff tr hb hx hy).mpr hd)
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < e-1 at hi
  refine ⟨i,Nat.pos_of_ne_zero (fun h => hn ?_),hi,?_,hn⟩
  · rw [show Nat.find hh = 0 from h,coeff_sub,n.corrected_zero hb hy,n.corrected_zero hb hx,sub_self]
  exact X_pow_dvd_iff.mpr fun j hj => not_not.mp (fun hv => Nat.find_min hh hj ⟨by omega,hv⟩)

end Record.Next

theorem corr_local (r : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e)
    (hc : Close i (r.corrected e y) (r.corrected e x)) :
    Close i (deriv (a-(r.b+e)) (Path.lower y r.b)) (deriv (a-(r.b+e)) (Path.lower x r.b)) := by
  have hd (z) : X^i ∣ r.defect e z := by
    rw [Record.defect]
    split
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
    exact dvd_zero _
  rw [local_deriv r hx,local_deriv r hy]
  have he := hc.sub (Close.of_dvd (hd y) (hd x))
  rwa [Record.corrected,Record.corrected,add_sub_cancel_right,add_sub_cancel_right] at he

theorem corr_quad (tr : Trail q strong r) (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e)
    (hc : Close i (r.corrected e y) (r.corrected e x)) :
    Close i (r.quad e y) (r.quad e x) := by
  have := hb.inner
  have := hb.outer
  have hh := corr_local r hx hy hi hc
  exact twohigh_order tr hy hx (by omega) (by omega) (by omega) (by omega)
    (by omega) (hi.trans he) hh hh

theorem B_difference (tr : Trail q strong r) (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close e (r.B e y - r.B e x) (r.L x * (r.corrected e y - r.corrected e x)) := by
  have ht (z) (hz : z ∈ l+h) : Close e (r.B e z) (r.L x * r.corrected e z) := by
    have hg : Close e (r.L z) (r.L x) := (r.current tr.prior hz hx).product.mono he
    have hv : X^e ∣ r.defect e z := by
      rw [Record.defect]; split
      · exact dvd_mul_left _ _
      exact dvd_zero _
    have hh : Close e (r.corrected e z-r.defect e z) (r.corrected e z) := by
      rw [Close,sub_right_comm,sub_self,zero_sub,dvd_neg]; exact hv
    exact ((r.corrected_transfer hz hb.outer).mono (Nat.le_add_left _ _)).trans (hg.mul hh)
  rw [mul_sub]
  exact (ht _ hy).sub (ht _ hx)


theorem order_at {F : Series} (hf : X^i ∣ F) (hn : F.coeff i ≠ 0) :
    F.natTrailingDegree = i := by
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hn)
  have he : F ≠ 0 := by intro he; rw [he,coeff_zero] at hn; contradiction
  exact le_of_not_gt fun hh => trailingCoeff_ne_zero.mpr he (X_pow_dvd_iff.mp hf _ hh)

theorem lead_linear (v : K) (P Q : K[X]) :
    Lead (X*C v + P*X^2*Q) 1 v := by
  have hd : X^2 ∣ P*X^2*Q := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : Lead (X*C v) 1 v := by simpa using (Lead.zero (C v)).shift
  exact ⟨dvd_add he.dvd (mono_dvd hd (by decide)),by
    rw [coeff_add,he.coeff,X_pow_dvd_iff.mp hd _ (by decide : 1 < 2),add_zero]⟩

namespace Record.Next
variable (n : r.Next e)
include n

theorem project_off_order (Z : K[X]) (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hne : r.label e y ≠ r.label e x) :
    Face (r.out e Z X) (r.dataAt e y-r.dataAt e x) (r.label e y-r.label e x) := by
  obtain ⟨i,hi,hie,hc,hn⟩ := n.contact_pos tr hb.outer hx hy hne
  have h₁ : i < r.geo := by have := n.bounded; omega
  have h₂ := B_difference tr hb n.bounded hx hy
  have h₃ : Close i (r.B e y) (r.B e x) :=
    (h₂.mono (by omega : i ≤ e)).dvd (dvd_mul_of_dvd_right hc _)
  have h₄ := Record.data_close hb n.pos hx hy (h₁.trans tr.geo_lt).le
    ((r.slope_agree tr hy hx).mono h₁.le) h₃ (corr_quad tr hb n.bounded hx hy (by omega) hc)
  have hv := Record.projected hb n.pos Z X hx hy (h₁.trans tr.geo_lt)
  rw [X_pow_dvd_iff.mp (r.slope_agree tr hy hx) _ h₁,map_zero emb,map_zero C,mul_zero,zero_add,
    h₂.coeff (by omega),left_edge _ _ hc,Record.L,path_zero,one_mul] at hv
  have he : Lead (r.out e Z X ((r.dataAt e y-r.dataAt e x).coeff i)) 1
      (emb ((r.corrected e y-r.corrected e x).coeff i)) := by
    rw [hv]
    exact lead_linear _ _ _
  obtain ⟨hd,ht,_⟩ := lead_projection (π := r.out e Z X) h₄ rfl
    (fun hh => emb_ne hn (by rw [← he.coeff,hh,coeff_zero]))
  have hq : (r.label e y-r.label e x).natTrailingDegree = i := by
    rw [Record.label,Record.label,← curve_sub,curve_order]
    exact order_at hc hn
  refine ⟨fun hz => (hne (sub_eq_zero.mp hz)).elim,fun _ => ⟨by omega,by omega,?_⟩⟩
  rw [ht,trailingCoeff,hq,Record.label,Record.label,← curve_sub,
    curve_coeff]
  exact he

theorem same_order (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (ht : Touch r x y i) (h : r.label e y = r.label e x) :
    Face (r.out e 1 X) (r.dataAt e y-r.dataAt e x) (r.label e y-r.label e x) := by
  have hs : r.corrected e y = r.corrected e x := curve_inj h
  have he := ht.data_head tr hb n.pos n.bounded hs 1 X
  obtain ⟨hd,_⟩ := ht.data_order tr hb n.pos n.bounded hs
  refine ⟨fun _ => ?_,fun hn => (hn (sub_eq_zero.mpr h)).elim⟩
  rw [trailingCoeff,hd,he,Obstruction.mul_0,coeff_C_zero,coeff_add,coeff_X_mul_zero, add_zero,coeff_one,ite_eq_left rfl,one_mul]
  exact emb_ne ht.hit

theorem faces (tr : Trail q strong r) (hd : r.disjoint) :
    Faces (r.out e 1 X) (r.dataAt e) (r.label e) l h := by
  have hb := local_budget tr hd n.pos n.bounded
  intro x hx y hy
  by_cases he : r.label e y = r.label e x
  · obtain ⟨_,ht⟩ := cross_contact tr hd hx hy
    exact n.same_order tr hb ht he
  exact n.project_off_order 1 tr hb (by simp [hx]) (by simp [hy]) he

theorem rows (tr : Trail q strong r) (hd : r.disjoint) :
    ∃ w, HighCol.Rows (r.dataAt e) l h w ∧ HighCol.Rows (r.dataAt e) h l w := by
  have hb := local_budget tr hd n.pos n.bounded
  apply cross_rows q.toPair
  intro x hx y hy
  by_cases he : r.label e y = r.label e x
  · obtain ⟨_,ht⟩ := cross_contact tr hd hx hy
    obtain ⟨ho,hn⟩ := ht.data_order tr hb n.pos n.bounded (curve_inj he)
    exact ⟨hn,ht.pos.trans_eq ho.symm⟩
  exact (n.faces tr hd _ hx _ hy).positive (sub_ne_zero.mpr he)

end Record.Next



theorem transfer_match {α β : Type} {f : RTree → α} {g : RTree → β}
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, f x = f y ↔ g x = g y)
    (he : l.map f = h.map f) (hn : (l.map f).Nodup) :
    l.map g = h.map g ∧ (l.map g).Nodup := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    rw [Multiset.map_zero] at he
    have hp : h = 0 := Multiset.card_eq_zero.mp (by rw [← Multiset.card_map f,← he]; simp)
    simp [hp]
  | @cons x l ih =>
    have hh : f x ∈ h.map f := by rw [← he]; simp
    obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp hh
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hy
    have h' : g y = g x := (hc _ (by simp) _ (by simp)).mp hxy
    rw [Multiset.map_cons,Multiset.map_cons,hxy,Multiset.cons_inj_right] at he
    rw [Multiset.map_cons,Multiset.nodup_cons] at hn
    have hs (z) (hz : z ∈ l+t) : z ∈ x ::ₘ l + (y ::ₘ t) := by
      rcases Multiset.mem_add.mp hz with h|h <;> simp [h]
    obtain ⟨he',hn'⟩ := ih (fun _ hz _ hv => hc _ (hs _ hz) _ (hs _ hv)) he hn.2
    rw [Multiset.map_cons,Multiset.map_cons,h',Multiset.nodup_cons]
    refine ⟨by rw [he'],?_,hn'⟩
    intro hh
    obtain ⟨z,hz,hzx⟩ := Multiset.mem_map.mp hh
    exact hn.1 (Multiset.mem_map.mpr ⟨z,hz,(hc _ (by simp [hz]) _ (by simp)).mpr hzx⟩)

/-- The multiplicity assertion of Lemma alphamatch, valid also when
the new mark can be repeated. -/
theorem Record.Next.alphamatch (n : r.Next e) (tr : Trail q strong r) (hd : r.disjoint)
    (hb : 2*r.b+e < a) :
    (∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y) ∨
    (l.map (r.new e) = h.map (r.new e) ∧ (l.map (r.new e)).Nodup) := by
  by_cases he : ∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y
  · exact .inl he
  push Not at he
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  obtain ⟨w,h₁,h₂⟩ := n.rows tr hd
  have hh := n.label_iff tr hb (show y ∈ l+h by simp [hy]) (show x ∈ l+h by simp [hx])
  have hm := (n.faces tr hd).matching h₁ h₂ hx hy (hh.mpr hxy) (n.label_varies tr hb)
  exact .inr (transfer_match (fun _ hu _ hv => n.label_iff tr hb hv hu) hm.1 hm.2)


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.AlphaOrder ===
section
/-! Every equal new type contributes the old contact order. Evaluating
the old variable at zero detects simultaneously on all rows whether
the correction in the later slope drops the new variable. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (Rows cross)
variable {a m i j s c k w e : ℕ} {l h u v t : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def sumDepth (g : RTree → K[X]) (h : Multiset RTree) (x : RTree) :=
  (h.map fun y => depth (g x) (g y)).sum

theorem count_order {f : RTree → R[X]} {g : RTree → K[X]}
    (hh : ∀ y ∈ h, f y-f x ≠ 0 ∧ (f y-f x).natTrailingDegree = depth (g x) (g y)) :
    (cross f h x).natTrailingDegree = sumDepth g h x ∧ cross f h x ≠ 0 := by
  induction h using Multiset.induction_on with
  | empty => simp [cross,sumDepth]
  | @cons y h ih =>
    obtain ⟨he,hn⟩ := ih (fun _ h => hh _ (Multiset.mem_cons_of_mem h))
    obtain ⟨hy,ht⟩ := hh y (Multiset.mem_cons_self ..)
    rw [HighCol.cross_cons,natTrailingDegree_mul hy hn,ht,he,sumDepth,sumDepth,
      Multiset.map_cons,Multiset.sum_cons]
    exact ⟨rfl,mul_ne_zero hy hn⟩

theorem cross_ne_proj {f : RTree → R[X]} {π : R →+* K[X]}
    (hh : ∀ y ∈ t, π (f y-f x).trailingCoeff ≠ 0) :
    π (cross f t x).trailingCoeff ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    rw [HighCol.cross_cons,trailingCoeff_mul,map_mul]
    exact mul_ne_zero (hh y (Multiset.mem_cons_self ..))
      (ih fun _ h => hh _ (Multiset.mem_cons_of_mem h))

namespace Record.Next
variable (n : r.Next e)
include n

theorem off_ne (tr : Trail q strong r) (hd : r.disjoint)
    (hx : x ∈ l) (hy : y ∈ h) (hne : r.new e y ≠ r.new e x) :
    (r.dataAt e y-r.dataAt e x).natTrailingDegree = depth (r.label e x) (r.label e y) ∧
      r.dataAt e y-r.dataAt e x ≠ 0 ∧
      r.out e 0 X (r.dataAt e y-r.dataAt e x).trailingCoeff ≠ 0 := by
  have hb := local_budget tr hd n.pos n.bounded
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  have hn : r.label e y ≠ r.label e x := mt (n.label_iff tr hb.outer hx' hy').mp hne
  have hh := n.project_off_order 0 tr hb hx' hy' hn
  have he := (hh.other (sub_ne_zero.mpr hn)).2
  refine ⟨he.1,(hh.positive (sub_ne_zero.mpr hn)).1,fun hz => ?_⟩
  have ha := he.2.coeff
  rw [hz,coeff_zero] at ha
  exact (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)) ha.symm

theorem on_zero (tr : Trail q strong r) (hd : r.disjoint)
    (ht : Touch r x y i) (hh : r.new e y = r.new e x) :
    r.out e 0 X (r.dataAt e y-r.dataAt e x).trailingCoeff = 0 ↔ e=r.geo ∧ i=r.geo := by
  have hb := local_budget tr hd n.pos n.bounded
  have he := (n.label_iff tr hb.outer ht.left ht.right).mpr hh
  have ha := ht.data_order tr hb n.pos n.bounded (curve_inj he)
  rw [trailingCoeff,ha.1,ht.data_head tr hb n.pos n.bounded (curve_inj he),
    n.corrected_zero hb.outer ht.left]
  split
  · simp_all only [sub_self,map_zero,mul_zero,zero_add,zero_mul,true_and]
  rename_i hf
  rw [sub_zero,map_one,map_one,mul_one,zero_add]
  exact iff_of_false (mul_ne_zero X_ne_zero (C_ne_zero.mpr (emb_ne ht.hit))) hf

theorem row_order (tr : Trail q strong r) (hd : r.disjoint)
    (hn : (h.map (r.new e)).Nodup) (hr : Rows (r.dataAt e) l h w)
    (hx : x ∈ l) (hy : y ∈ h) (he : r.new e y = r.new e x) (ht : Touch r x y i) :
    w = i + sumDepth (r.label e) h x ∧
    (r.out e 0 X (cross (r.dataAt e) h x).trailingCoeff = 0 ↔ e=r.geo ∧ i=r.geo) := by
  obtain ⟨t,hs⟩ := Multiset.exists_cons_of_mem hy
  have hb := local_budget tr hd n.pos n.bounded
  have hv := (n.label_iff tr hb.outer ht.left ht.right).mpr he
  have ha := ht.data_order tr hb n.pos n.bounded (curve_inj hv)
  simp only [hs,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hu (z) (hz : z ∈ t) := n.off_ne tr hd hx
    (show z ∈ h from hs.symm ▸ Multiset.mem_cons_of_mem hz)
    (fun hh => hn.1 (Multiset.mem_map.mpr ⟨z,hz,hh.trans he.symm⟩))
  obtain ⟨ho,hc⟩ := count_order (h := t) (f := r.dataAt e) (x := x) (g := r.label e) (fun z hz => ⟨(hu z hz).2.1,(hu z hz).1⟩)
  have hp := cross_ne_proj (t := t) (x := x) (π := r.out e 0 X) (f := r.dataAt e) (fun z hz => (hu z hz).2.2)
  constructor
  · rw [← hr.order x hx]
    simp only [hs,HighCol.cross_cons,natTrailingDegree_mul ha.2 hc,ha.1,ho,
      sumDepth,Multiset.map_cons,Multiset.sum_cons,hv,same_depth,zero_add]
  simp only [hs,HighCol.cross_cons,trailingCoeff_mul,map_mul,mul_eq_zero,or_iff_left hp]
  exact n.on_zero tr hd ht he

end Record.Next

theorem Record.Next.alphaorder (n : r.Next e) (tr : Trail q strong r) (hd : r.disjoint)
    (hn : (h.map (r.new e)).Nodup) :
    ∃ w, (∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x →
      ∀ i, Touch r x y i → w = i + sumDepth (r.label e) h x) ∧
    ((e = r.geo ∧ ∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x →
      ∀ i, Touch r x y i → i = r.geo) ∨
    (e = r.geo → ∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x → r.γ y = r.γ x)) := by
  obtain ⟨w,hL,_⟩ := n.rows tr hd
  refine ⟨w,fun x hx y hy he i ht => (n.row_order tr hd hn hL hx hy he ht).1,?_⟩
  obtain ⟨z,hz⟩ := q.exists_left
  by_cases he : e = r.geo ∧ r.out e 0 X (cross (r.dataAt e) h z).trailingCoeff = 0
  · left
    refine ⟨he.1,fun x hx y hy hxy i ht => ?_⟩
    exact (((n.row_order tr hd hn hL hx hy hxy ht).2).mp (by
      rw [hL.common _ hx _ hz]; exact he.2)).2
  right
  intro h₀ x hx y hy hxy
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  apply (ht.gamma_eq tr).mpr
  refine ht.low.lt_of_ne fun hi => he ⟨h₀,?_⟩
  rw [hL.common _ hz _ hx]
  exact (n.row_order tr hd hn hL hx hy hxy ht).2.mpr ⟨h₀,hi.symm⟩


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Quiet ===
section
/-! The two marks used if the current record is followed by no variation.
The third index is the preceding record, or the constant root derivative
at the initial step. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open Obstruction (skipCost skipCost_coeff)
open MvPolynomial (pderiv)
variable {a m s c k n i j f t e : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r r' : Record q} {strong : Bool}
variable {V : RTree → Series} {S : Finset ℕ} {d : ℕ → ℕ}

abbrev Gen (l h : Multiset RTree) (k : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :=
  Generated (l+h) (geoA k) S (geoB d)

abbrev Residues (l h : Multiset RTree) (k : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :=
  Generated (l+h) (Head ℚ[X] (geoA k)) S (fun i => Head ℚ[X] (geoB d i))

namespace Record
variable (r : Record q)

def select (j : ℕ) : Finset ℕ := insert j (r.marks r.geo)
def rate (j t : ℕ) (i : ℕ) := if i=j then t else r.geo
abbrev E₀ (x : RTree) := skipCost r.geo (r.slope x)
abbrev B₀ (x : RTree) := skipCost r.geo (r.B r.geo x)
abbrev Γ (x : RTree) : Series := C (r.γ x)

theorem generate_E (hs : a-r.b ∈ S) (hd : d (a-r.b) = r.geo) :
    Gen l h k S d r.E₀ := by
  apply (Generated.slope _ hs).congr
  intro x hx
  rw [geoB,hd,E₀,slope,markAt,E_eq (q.maximal _ hx)]

theorem generate_B (hs : a-(r.b+r.geo) ∈ S) (hd : d (a-(r.b+r.geo)) = r.geo) :
    Gen l h k S d r.B₀ := by
  apply (Generated.slope _ hs).congr
  intro x hx
  rw [geoB,hd,B₀,B,markAt,E_eq (q.maximal _ hx)]

theorem generate_gamma (tr : Trail q strong r) (hs : a-r.b ∈ S) (hd : d (a-r.b) = r.geo) :
    Residues l h k S d r.Γ := by
  obtain ⟨x,hx⟩ := q.exists_left
  apply (Generated.slope _ hs).difference _ ⟨x,by simp [hx]⟩
  intro y hy z hz
  rw [Γ,Γ,← map_sub,Head,geoB,Head,geoB,hd,skipCost_coeff,skipCost_coeff,Nat.add_zero,
    ← map_sub]
  have he := (r.slope_difference tr hy hz).coeff r.geo_lt
  rw [coeff_sub,coeff_sub,slope,slope,markAt,markAt,E_eq (q.maximal _ hy),
    E_eq (q.maximal _ hz)] at he
  exact congrArg C ((r.leading tr.prior hy hz).symm.trans he.symm)

theorem quiet_agree (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (r.B r.geo y) (r.B r.geo x) := by
  have hh := B_difference tr hb le_rfl hx hy
  rw [r.corrected_common tr hs le_rfl hb.inner _ hy _ hx,sub_self,mul_zero,Close,sub_zero] at hh
  exact hh

theorem quiet_quad (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.quad r.geo y = r.quad r.geo x :=
  quad_eq tr hb le_rfl hx hy (r.corrected_common tr hs le_rfl hb.inner _ hy _ hx)

end Record

structure EarlierPlan (r : Record q) (j t : ℕ) (V : RTree → Series) : Prop where
  high : a-r.b < j
  upper : j ≤ a
  limit : t ≤ k
  common : ∀ x ∈ l+h, ∀ y ∈ l+h, Close t (deriv j x) (deriv j y)
  coefficient : Residues l h k (r.select j) (r.rate j t) V
  paid : ∀ x ∈ l+h, X^(r.d-r.geo) ∣ V x
  formula : ∀ x ∈ l+h, ∀ y ∈ l+h,
    Close (r.d+r.geo) (r.slope x - r.slope y) (r.L x - r.L y + X^r.geo * (V x - V y))

theorem earlier_initial (he : r.b=k) :
    EarlierPlan r a 0 (fun x => X^(k-r.geo) * C (leafAt x k)) := by
  have := r.half
  have := r.b_pos
  have := r.size
  have := r.geo_lt
  refine ⟨by omega,le_rfl,Nat.zero_le _,fun x _ y _ => by simp [Close],?_,?_,?_⟩
  · apply Generated.scale
    apply Generated.base.congr
    intro x hx
    rw [Head,geoA,skipCost_coeff,add_zero,leafAt,geom_coeff,geom_coeff,
      truncate_Q x k (by rw [q.maximal _ hx]; omega)]
  · intro x _
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  intro x hx y hy
  rw [r.slope_initial he hx hy,← mul_sub,← map_sub,← mul_assoc (X^r.geo),← pow_add,
    Nat.add_sub_of_le (by omega : r.geo ≤ k),mul_comm (X^k)]
  exact Close.refl ..

theorem earlier_later (nt : r'.Next e) (he : r.b=r'.b+e) (tr : Trail q strong r')
    (z : RTree) (hz : z ∈ l+h) :
    EarlierPlan r (a-r'.b) r'.geo
      (fun x => X^(e-r.geo) * r'.correction e z * r'.Γ x) := by
  have := r.half
  have := nt.pos
  have := (nt.spacing he).1
  have := r.geo_lt
  refine ⟨by omega,Nat.sub_le ..,tr.geo_lt.le,?_,?_,?_,?_⟩
  · intro x hx y hy
    have hh := r'.slope_agree tr hx hy
    rwa [Record.slope,Record.slope,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
  · exact Generated.scale _ (r'.generate_gamma tr (mem_insert_self ..) (by simp [Record.rate]))
  · intro x _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  intro x hx y hy
  rw [← mul_sub,Record.Γ,Record.Γ,← map_sub,← mul_assoc (X^r.geo),← mul_assoc (X^r.geo),
    ← pow_add,Nat.add_sub_of_le (by omega : r.geo ≤ e),mul_comm _ (C _),← mul_assoc (C _)]
  exact nt.slope_later he tr hx hy hz

theorem plan (tr : Trail q strong r) : ∃ j t V, EarlierPlan r j t V := by
  obtain ⟨z,hz⟩ := q.exists_left
  cases tr with
  | initial r he => exact ⟨_,_,_,earlier_initial he⟩
  | @step r' _ old adj _ =>
    exact ⟨_,_,_,earlier_later adj (by have := adj.pos; omega) old z (by simp [hz])⟩


namespace EarlierPlan
variable (p₀ : EarlierPlan r j t V)
include p₀

theorem slope_mark : Gen l h k (r.select j) (r.rate j t) r.E₀ :=
  r.generate_E (by simp [Record.select,Record.marks])
    (by simp [Record.rate,p₀.high.ne])

theorem new_mark : Gen l h k (r.select j) (r.rate j t) r.B₀ :=
  r.generate_B (by simp [Record.select,Record.marks]) (by
    have := p₀.high
    rw [Record.rate,ite_eq_right (by omega)])

theorem gamma (tr : Trail q strong r) : Residues l h k (r.select j) (r.rate j t) r.Γ :=
  r.generate_gamma tr (by simp [Record.select,Record.marks])
    (by simp [Record.rate,p₀.high.ne])

theorem moments (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    Joint l h k m (geoA k) (r.select j) (geoB (r.rate j t)) := by
  have hb := local_budget tr hd r.positive le_rfl
  have := hb.third
  have := hb.outer
  have := p₀.high
  have := p₀.upper
  have := p₀.limit
  have := tr.geo_lt
  have limits (i) (hi : i ∈ r.select j) :
      a-(r.b+r.geo) ≤ i ∧ i ≤ a ∧ (a-r.b ≤ i ∨ i=a-(r.b+r.geo)) := by
    simp only [Record.select,Record.marks,mem_insert,mem_singleton] at hi
    omega
  apply geo_moments q
  · intro i _
    rw [Record.rate]
    split <;> omega
  · intro i hi; have := limits i hi; omega
  · intro x hx y hy i hi
    rw [map_sub,map_sub,Record.rate]
    split
    · rename_i he; subst i; exact p₀.common x hx y hy
    · rename_i he
      simp only [Record.select,Record.marks,mem_insert,mem_singleton,he,false_or] at hi
      rcases hi with rfl|rfl
      · have hh := r.slope_agree tr hx hy
        rwa [Record.slope,Record.slope,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
      have hh := r.quiet_agree tr hs hb hy hx
      rwa [Record.B,Record.B,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
  intro x hx y hy i hi u hu
  have := limits i hi
  have := limits u hu
  rw [map_sub,map_sub,map_sub,sub_eq_zero]
  by_cases h : a < i+u
  · rw [quadratic_zero (q.maximal x hx) h (by omega),
      quadratic_zero (q.maximal y hy) h (by omega)]
  rw [show i = a-(r.b+r.geo) by omega,show u = a-(r.b+r.geo) by omega]
  exact r.quiet_quad tr hs hb hy hx

end EarlierPlan


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.ExtraMoment ===
section
/-! The extra moment when no new segment varies through u.
The common and the varying first-order contributions are separated
before any division by the formal parameter. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3
open Obstruction (skipCost skipCost_coeff)
open Pairing (bracket)
variable {a m s c k n i j t e d : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {V : RTree → Series}

theorem Close.cancel_power {F G : Series}
    (h : Close (d+e) (X^e*F) (X^e*G)) : Close d F G := by
  apply Close.of_coeff
  intro i hi
  have he := h.coeff (show i+e < d+e by omega)
  rwa [coeff_X_pow_mul,coeff_X_pow_mul] at he

namespace Record
variable (r : Record q)

def deltaB (G : Series) (x : RTree) := G * r.E₀ x - r.B₀ x
def leadingB (V : RTree → Series) (G : Series) (x : RTree) := r.L x * r.Γ x + G * V x

theorem B_quiet (tr : Trail q strong r) (hs : r.Quiet r.geo) (hb : LocalBudget a r.b r.geo)
    (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Close (r.d+r.geo) (r.B r.geo x)
      (r.L x * (r.corrected r.geo z - X^r.geo*r.Γ x)) := by
  have he := r.corrected_transfer hx hb.outer
  rw [r.corrected_common tr hs le_rfl hb.inner _ hx _ hz,defect,ite_eq_left rfl,mul_comm (C _)] at he
  exact he

theorem deltaB_eq (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) (G : Series) :
    X^r.geo * (r.deltaB G x-r.deltaB G y) =
      G*(r.slope x-r.slope y) - (r.B r.geo x-r.B r.geo y) := by
  rw [deltaB,deltaB,E₀,E₀,B₀,B₀,
    skip_sub (r.slope_agree tr hx hy),skip_sub (r.quiet_agree tr hs hb hy hx)]
  ring

theorem leadingB_eq (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (p₀ : EarlierPlan r j t V)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close r.d (r.deltaB (r.corrected r.geo z) x-r.deltaB (r.corrected r.geo z) y)
      (r.leadingB V (r.corrected r.geo z) x-r.leadingB V (r.corrected r.geo z) y) := by
  apply Close.cancel_power (e := r.geo)
  rw [r.deltaB_eq tr hs hb hx hy]
  have he := ((p₀.formula x hx y hy).mul_left (r.corrected r.geo z)).sub
    ((r.B_quiet tr hs hb hx hz).sub (r.B_quiet tr hs hb hy hz))
  convert he using 1
  rw [leadingB,leadingB]
  ring

theorem shifted (tr : Trail q strong r) (hs : r.Quiet r.geo) (hb : LocalBudget a r.b r.geo)
    (p₀ : EarlierPlan r j t V) (hz : z ∈ l+h) :
    ∃ U, Gen l h k (r.select j) (r.rate j t) U ∧ ∀ x ∈ l+h, Close r.d (U x)
      (pathProd z (r.b-r.d) * (r.Rseg x * r.Γ x) + r.corrected r.geo z * V x) := by
  let G := r.corrected r.geo z
  let b := r.leadingB V G z - r.deltaB G z
  refine ⟨fun x => r.deltaB G x + b,?_,?_⟩
  · exact ((Generated.scale G p₀.slope_mark).sub p₀.new_mark).add (Generated.const b)
  intro x hx
  have he := r.leadingB_eq tr hs hb p₀ hx hz hz
  have ht : Close r.d (r.deltaB G x + b) (r.leadingB V G x) := by
    rw [Close,show r.deltaB G x + b - r.leadingB V G x =
      (r.deltaB G x-r.deltaB G z)-(r.leadingB V G x-r.leadingB V G z) by unfold b; ring]
    exact he
  apply ht.trans
  rw [leadingB,L,r.current_path hx,mul_assoc]
  have hp : Close r.d (pathProd x (r.b-r.d)) (pathProd z (r.b-r.d)) :=
    (tr.prior x hx z hz _ (r.cut _ hx).2.2.1).product
  exact (hp.mul_right _).add (Close.refl ..)

end Record

theorem extramoment (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) : X^r.d ∣ bracket l h (fun x => (r.Rseg x * r.Γ x)^n) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  obtain ⟨j,t,V,p₀⟩ := plan tr
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨U,hu,he⟩ := r.shifted tr hs hb p₀ hz'
  refine correction_moments (p₀.moments tr hd hs) q.positive tr.small r.geo_lt.le
    (path_zero z (r.b-r.d)) (P := r.Rseg z) ?_ hu (p₀.gamma tr)
    (Generated.scale (r.corrected r.geo z) p₀.coefficient) ?_ he hn
  · intro x hx
    have hh := r.geo_agree hx hz'
    rw [map_sub] at hh; exact hh
  exact fun x hx => dvd_mul_of_dvd_right (p₀.paid _ hx) _

theorem gamma_moment (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) : bracket l h (fun x => r.γ x ^ n) = 0 := by
  obtain ⟨_,_,_,p₀⟩ := plan tr
  have he := (p₀.moments tr hd hs).head_power q.positive (p₀.gamma tr) hn
  apply C_injective
  rw [bracket_map,map_zero]
  simp only [map_pow]
  exact he

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.GammaList ===
section
/-! Restoring the one missing moment by reading the next coefficient. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
open Moments (power elem rootsPoly rootsPoly_coeff)
variable {a m s c k n i j : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem pow_edge {K : Type} [CommRing K] {F G : K[X]}
    (he : Close i F G) (hf : F.coeff 0 = 1) (hg : G.coeff 0 = 1) (n : ℕ) :
    (F^n).coeff i - (G^n).coeff i = n*(F.coeff i-G.coeff i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (he.pow n).edge F
    have hk := he.edge (G^n)
    have hh' : (G^n).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hg,one_pow]
    rw [hf,mul_one,ih] at hh
    rw [hh',mul_one,mul_comm F,mul_comm G (G^n)] at hk
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination hh+hk

theorem coeff_extra (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) (hi : i < r.d) :
    bracket l h (fun x => (r.Rseg x^n).coeff i * r.γ x^n) = 0 := by
  have hh := X_pow_dvd_iff.mp (extramoment tr hd hs hn) i hi
  rw [bracket_coeff] at hh
  simp only [Record.Γ,mul_pow,← map_pow C,coeff_mul_C] at hh
  exact hh

theorem gamma_next (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) (hp : 0 < n) : bracket l h (fun x => r.γ x^(n+1)) = 0 := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  let b := (r.Rseg z^n).coeff r.geo - n*r.γ z
  have he (x) (hx : x ∈ l+h) :
      (r.Rseg x^n).coeff r.geo * r.γ x^n = b * r.γ x^n + n * r.γ x^(n+1) := by
    have hc : Close r.geo (r.Rseg x) (r.Rseg z) := by
      rw [Close,Record.Rseg,Record.Rseg,← map_sub]
      exact r.geo_agree hx hz'
    have hh := pow_edge hc (geom_zero (P_zero _)) (geom_zero (P_zero _)) n
    have ht (z) : (r.Rseg z).coeff r.geo = r.γ z := geom_coeff _ _
    rw [ht,ht] at hh
    unfold b
    linear_combination r.γ x^n * hh
  have hv := coeff_extra tr hd hs hn r.geo_lt
  rw [bracket_eq he,bracket_add,bracket_mul,bracket_mul,gamma_moment tr hd hs hn,mul_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hp.ne')

theorem list_recover {K : Type} [CommRing K] [IsDomain K] [Algebra ℚ K]
    {f : RTree → K} (hl : l.card = m) (hh : h.card = m)
    (hm : ∀ i ≤ m, bracket l h (fun x => f x^i) = 0) : l.map f = h.map f := by
  obtain ⟨xs,hx⟩ := listing l hl
  obtain ⟨ys,hy⟩ := listing h hh
  have he (i) (hi : i ≤ m) : power (f ∘ xs) i = power (f ∘ ys) i := by
    have hv := hm i hi
    rw [bracket,list_sum hx,list_sum hy,sub_eq_zero] at hv
    exact hv
  have hp : rootsPoly (f ∘ xs) = rootsPoly (f ∘ ys) := by
    ext i
    rcases le_or_gt i m with hi|hi
    · rw [rootsPoly_coeff _ hi,rootsPoly_coeff _ hi,Moments.elem_of_power (fun j hj => he j
        (hj.trans (Nat.sub_le m i)))]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree]; exact hi),
      coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree]; exact hi)]
  rw [← roots_multiset_prod_X_sub_C (l.map f),← roots_multiset_prod_X_sub_C (h.map f),
    ← hx,← hy,Multiset.map_map,Multiset.map_map,Multiset.map_map,Multiset.map_map]
  exact congrArg roots hp

theorem gamma_list (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    l.map r.γ = h.map r.γ := by
  apply list_recover q.lenL q.lenR
  intro i hi
  rcases hi.eq_or_lt with he|he
  · have := q.three
    rw [show i=m-1+1 by omega]
    exact gamma_next tr hd hs (by omega) (by omega)
  exact gamma_moment tr hd hs he

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.QuietFaces ===
section
/-! In the absence of a new segment, the two directions at minimal
and nonminimal old contacts differ by one. The pole test separates all
residues and the unscaled orders give one common contact for the pairs. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HighCol
variable {a m s c k i w : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

namespace Record
variable (r : Record q)

def label₀ (x : RTree) : K[X] := X^r.geo * C (emb (r.γ x))
def probe (z : RTree) : K[X] := X - C (emb ((r.corrected r.geo z).coeff 0 - 1))
abbrev screen (z : RTree) := r.out r.geo (r.probe z) 1

theorem label₀_iff (x y : RTree) : r.label₀ x = r.label₀ y ↔ r.γ x = r.γ y := by
  rw [label₀,label₀,mul_right_inj' (pow_ne_zero _ X_ne_zero),C_injective.eq_iff,emb_inj.eq_iff]

theorem label₀_first (x y : RTree) :
    Lead (r.label₀ y-r.label₀ x) r.geo (emb (r.γ y-r.γ x)) := by
  rw [label₀,label₀,← mul_sub,← map_sub,← map_sub]
  exact ⟨dvd_mul_right _ _,by rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_C_zero]⟩

theorem label₀_varies : ¬Common (l+h) r.label₀ :=
  fun h => r.geo_change fun x hx y hy => (r.label₀_iff _ _).mp (h x hx y hy)

end Record

theorem quiet_face (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hz : z ∈ l+h) (ht : Touch r x y i) :
    Face (r.screen z) (r.dataAt r.geo y-r.dataAt r.geo x) (r.label₀ y-r.label₀ x) := by
  have hc := r.corrected_common tr hs le_rfl hb.inner
  have hxy := hc y ht.right x ht.left
  have he := ht.data_head tr hb r.positive le_rfl hxy (r.probe z) 1
  have ho := (ht.data_order tr hb r.positive le_rfl hxy).1
  have hu : r.screen z (r.dataAt r.geo y-r.dataAt r.geo x).trailingCoeff =
      (X + if i=r.geo then 0 else 1) * C (emb ((r.slope y-r.slope x).coeff i)) := by
    rw [trailingCoeff,ho,Record.screen,he,hc x ht.left z hz,Record.probe]
    simp only [true_and,map_sub,map_one,one_mul]
    split <;> simp only [map_zero,map_one] <;> ring
  constructor
  · intro hh
    have hg := (ht.gamma_eq tr).mp ((r.label₀_iff ..).mp (sub_eq_zero.mp hh))
    rw [hu,ite_eq_right hg.ne',Obstruction.mul_0,coeff_add,coeff_X_zero,coeff_one,
      ite_eq_left rfl,zero_add,one_mul,coeff_C_zero]
    exact emb_ne ht.hit
  intro hn
  have hg : r.γ y ≠ r.γ x := mt (r.label₀_iff y x).mpr (sub_ne_zero.mp hn)
  have hi := ht.low.eq_of_not_lt (mt (ht.gamma_eq tr).mpr hg)
  have hq := r.label₀_first x y
  have hd := hq.order (emb_ne (sub_ne_zero.mpr hg))
  refine ⟨by rw [hd]; exact r.positive,by rw [ho,hd,hi],?_⟩
  rw [hu,ite_eq_left hi.symm,add_zero,trailingCoeff,hd,hq.coeff,ht.gamma_head tr hi.symm]
  simpa using (Lead.zero (C (emb ((r.slope y-r.slope x).coeff i)))).shift

theorem quiet_rows (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    ∃ w, Rows (r.dataAt r.geo) l h w ∧ Rows (r.dataAt r.geo) h l w := by
  have hb := local_budget tr hd r.positive le_rfl
  apply cross_rows q.toPair
  intro x hx y hy
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  have he := r.corrected_common tr hs le_rfl hb.inner y ht.right x ht.left
  have ho := ht.data_order tr hb r.positive le_rfl he
  exact ⟨ho.2,ht.pos.trans_eq ho.1.symm⟩

theorem gamma_distinct (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    (l.map r.γ).Nodup := by
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have hh : r.γ x ∈ h.map r.γ := by rw [← gamma_list tr hd hs]; exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hy'⟩ := Multiset.mem_map.mp hh
  have hf : Faces (r.screen x) (r.dataAt r.geo) r.label₀ l h := by
    intro z hz t ht
    obtain ⟨_,h₁⟩ := cross_contact tr hd hz ht
    exact quiet_face tr hs hb hx' h₁
  obtain ⟨w,hr,hr'⟩ := quiet_rows tr hd hs
  have hm := hf.matching hr hr' hx hy ((r.label₀_iff ..).mpr hy'.symm) r.label₀_varies
  exact (transfer_match (fun x _ y _ => r.label₀_iff x y) hm.1 hm.2).2


theorem cross_order {f : RTree → R[X]}
    (hh : ∀ y ∈ h, f y-f x ≠ 0 ∧ (f y-f x).natTrailingDegree = i) :
    (cross f h x).natTrailingDegree = h.card*i ∧ cross f h x ≠ 0 := by
  induction h using Multiset.induction_on with
  | empty => simp [cross]
  | @cons y h ih =>
    obtain ⟨ho,hn⟩ := ih (fun _ hh' => hh _ (Multiset.mem_cons_of_mem hh'))
    obtain ⟨hy,ht⟩ := hh _ (Multiset.mem_cons_self ..)
    rw [cross_cons,natTrailingDegree_mul hy hn,ht,ho,Multiset.card_cons,Nat.succ_mul,add_comm]
    exact ⟨rfl,mul_ne_zero hy hn⟩

theorem quiet_order (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hr : Rows (r.dataAt r.geo) l h w) (hx : x ∈ l) (hy : y ∈ h)
    (he : r.γ y = r.γ x) : Touch r x y (w-(m-1)*r.geo) := by
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  have hD {z j} (ht : Touch r x z j) := ht.data_order tr hb r.positive le_rfl
    (r.corrected_common tr hs le_rfl hb.inner _ ht.right _ ht.left)
  obtain ⟨t,h₁⟩ := Multiset.exists_cons_of_mem hy
  have hn := gamma_distinct tr hd hs
  rw [gamma_list tr hd hs] at hn
  simp only [h₁,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hc (z) (hz : z ∈ t) :
      r.dataAt r.geo z - r.dataAt r.geo x ≠ 0 ∧
      (r.dataAt r.geo z - r.dataAt r.geo x).natTrailingDegree = r.geo := by
    obtain ⟨j,hj⟩ := cross_contact tr hd hx (show z ∈ h by rw [h₁];exact Multiset.mem_cons_of_mem hz)
    have hv : r.γ z ≠ r.γ x := fun h => hn.1 (Multiset.mem_map.mpr ⟨z,hz,h.trans he.symm⟩)
    exact ⟨(hD hj).2,(hD hj).1.trans (hj.low.eq_of_not_lt (mt (hj.gamma_eq tr).mpr hv)).symm⟩
  obtain ⟨hu,hu'⟩ := cross_order (f := r.dataAt r.geo) (x := x) hc
  have hw := hr.order _ hx
  simp only [h₁,cross_cons] at hw
  rw [natTrailingDegree_mul (hD ht).2 hu',(hD ht).1,hu] at hw
  have hm := congrArg Multiset.card h₁
  rw [q.lenR,Multiset.card_cons] at hm
  rw [show m-1=t.card by omega,← hw,Nat.add_sub_cancel]
  exact ht


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.GeoNext ===
section
/-! The extra moments and the common contact give the full Vandermonde
system for the pairwise first differences. Its constant row comes
from the old normalized slope. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Obstruction (skipCost_coeff)
open Pairing (bracket)
variable {a m s c k i w : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem sum_slope (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (ix : Index r.γ l h x y) (ht : ∀ j, Touch r (x j) (y j) i) :
    ∑ j, ((r.slope (y j)-r.slope (x j)).coeff i) = 0 := by
  obtain ⟨_,_,_,p₀⟩ := plan tr
  have hv := (p₀.moments tr hd hs).power p₀.slope_mark (by have := q.three;omega : 1 < m)
  let z : Fin m := ⟨0,by have := q.three; omega⟩
  have hi := (ht z).bound tr
  have hh := X_pow_dvd_iff.mp hv (i-r.geo) (by omega)
  rw [bracket_coeff,ix.sum] at hh
  simp only [pow_one,Record.E₀,skipCost_coeff,Nat.add_sub_of_le (ht z).low] at hh
  rw [← neg_eq_zero,← sum_neg_distrib]
  simpa only [coeff_sub,neg_sub] using hh

theorem slope_power (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (ix : Index r.γ l h x y) (ht : ∀ j, Touch r (x j) (y j) i) (n : Fin m) :
    ∑ j, (r.slope (y j)-r.slope (x j)).coeff i * r.γ (x j)^n.val = 0 := by
  rcases n.val.eq_zero_or_pos with hn|hn
  · simp only [hn,pow_zero,mul_one]
    exact sum_slope tr hd hs ix ht
  have hh := coeff_extra tr hd hs n.isLt (show i < r.d by have := (ht n).high; omega)
  rw [ix.sum,← neg_eq_zero,← sum_neg_distrib] at hh
  simp only [neg_sub] at hh
  have he (j : Fin m) :
      (r.Rseg (y j)^n.val).coeff i*r.γ (y j)^n.val -
      (r.Rseg (x j)^n.val).coeff i*r.γ (x j)^n.val =
        n.val*((r.slope (y j) - r.slope (x j)).coeff i*r.γ (x j)^n.val) := by
    rw [ix.paired,← sub_mul,pow_edge ((ht j).R_close tr) (geom_zero (P_zero _))
      (geom_zero (P_zero _)),← coeff_sub,(ht j).R_head tr,mul_assoc]
  simp_rw [he,← mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem no_quiet (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) : False := by
  obtain ⟨x,y,ix⟩ := indexing q.lenL (gamma_list tr hd hs) (gamma_distinct tr hd hs)
  obtain ⟨w,hr,_⟩ := quiet_rows tr hd hs
  let i := w-(m-1)*r.geo
  have ht (j) : Touch r (x j) (y j) i :=
    quiet_order tr hd hs hr (ix.mem_left j) (ix.mem_right j) (ix.paired j)
  let D (j) := (r.slope (y j)-r.slope (x j)).coeff i
  have hz : D = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ix.unique (slope_power tr hd hs ix ht)
  let z : Fin m := ⟨0,by have := q.three;omega⟩
  exact (ht z).hit (congrFun hz z)

/-- Lemma geomnext. No global half-order assumption is made for the
new position. -/
theorem geomnext (tr : Trail q strong r) (hd : r.disjoint) : ∃ e, r.Next e :=
  (r.next_or_quiet (local_budget tr hd r.positive le_rfl).inner).resolve_right
    (no_quiet tr hd)

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Isolate ===
section
/-! Isolation of a single pair by a product of all the other slopes.
In an off-target row the error in the vanishing self-factor pays the
contact omitted at the target. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
variable {a m s c k d e w p n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {α : Type} {g : RTree → α}
variable {A B : Fin m → Series} {L U : RTree → Series} {τ : Fin m → ℕ}

theorem product_order {t : Finset (Fin m)} (hne : ∀ j ∈ t, A j ≠ 0)
    (hτ : ∀ j ∈ t, (A j).natTrailingDegree = τ j) :
    (∏ j ∈ t, A j).natTrailingDegree = ∑ j ∈ t, τ j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hx j (hj : j ∈ t) := hne j (mem_insert_of_mem hj)
    rw [prod_insert hi,natTrailingDegree_mul (hne i (by simp)) (prod_ne_zero_iff.mpr hx),
      hτ i (by simp),ih hx (fun j hj => hτ _ (mem_insert_of_mem hj)),sum_insert hi]

theorem product_change (t : Finset (Fin m))
    (he : ∀ j ∈ t, Close (τ j+n) (A j) (B j))
    (hb : ∀ j ∈ t, X^(τ j) ∣ B j) :
    (X^(∑ j ∈ t, τ j) ∣ ∏ j ∈ t, B j) ∧
    Close ((∑ j ∈ t, τ j)+n) (∏ j ∈ t, A j) (∏ j ∈ t, B j) := by
  induction t using Finset.induction_on with
  | empty => simp [Close]
  | @insert i t hi ih =>
    obtain ⟨ht,hc⟩ := ih (fun j hj => he _ (mem_insert_of_mem hj))
      (fun j hj => hb _ (mem_insert_of_mem hj))
    have hh := hb i (mem_insert_self ..)
    have ha := he i (mem_insert_self ..)
    have hd := (ha.mono (Nat.le_add_right _ _)).dvd hh
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    refine ⟨by rw [pow_add]; exact mul_dvd_mul hh ht,?_⟩
    rw [Close,show A i * _ - B i * _ =
      ((∏ j ∈ t, A j) - ∏ j ∈ t, B j) * A i +
        (A i-B i) * ∏ j ∈ t, B j by ring]
    apply dvd_add
    · rw [Nat.add_assoc,Nat.add_comm (τ i),pow_add]
      exact mul_dvd_mul hc hd
    rw [Nat.add_right_comm,pow_add]
    exact mul_dvd_mul ha ht

def isolateAt (T : Fin m → Series) (L U : RTree → Series) (j : Fin m) (x : RTree) :=
  ∏ k ∈ univ.erase j, (U x-T k*L x)

def isolateLead (T : Fin m → Series) (i j : Fin m) := ∏ k ∈ univ.erase j, (T i-T k)

theorem isolate_row {T : Fin m → Series} {x : RTree} {i j : Fin m}
    (he : Close (d+e) (U x) (T i*L x)) (hτ : ∀ k ∈ univ.erase j, τ k ≤ e)
    (hd : ∀ k ∈ univ.erase j, X^(τ k) ∣ T i-T k) :
    Close ((∑ k ∈ univ.erase j, τ k)+d) (isolateAt T L U j x)
      (isolateLead T i j * L x^(m-1)) := by
  have hh := product_change (τ := τ) (A := fun k => U x - T k*L x)
    (B := fun k => (T i - T k)*L x) (n := d) (univ.erase j)
    (fun k hk => by
      rw [sub_mul]
      exact (he.mono (by have := hτ k hk; omega)).sub (Close.refl ..))
    (fun k hk => dvd_mul_of_dvd_left (hd _ hk) _)
  have hv := hh.2
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin] at hv
  exact hv

def reach (T : Fin m → Series) (i j : Fin m) := (T i-T j).natTrailingDegree

def fill (T : Fin m → Series) (i j k : Fin m) :=
  if k=i then reach T i j else reach T i k

theorem sum_fill (T : Fin m → Series) (i j : Fin m) :
    (∑ k ∈ univ.erase j, fill T i j k) = ∑ k, reach T i k := by
  have he : (∑ k, fill T i j k) = reach T i j + ∑ k, reach T i k := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (reach T i) (mem_univ i)]
    have ht : reach T i i = 0 := by simp [reach]
    rw [ht,zero_add,show fill T i j i = _ from ite_eq_left rfl]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1)
  rw [← add_sum_erase _ _ (mem_univ j),show fill T i j j = reach T i j by simp [fill]] at he
  exact add_left_cancel he


variable {T : Fin m → Series}

structure Criterion (d e w : ℕ) (x y : Fin m → RTree) (T : Fin m → Series)
    (L U : RTree → Series) : Prop where
  size : 2 ≤ m
  separate : Function.Injective T
  short : ∀ i j, reach T i j ≤ e
  unit : ∀ i, (L (x i)).coeff 0 = 1 ∧ (L (y i)).coeff 0 = 1
  product : ∀ i, Close (d+e) (U (x i)) (T i*L (x i)) ∧ Close (d+e) (U (y i)) (T i*L (y i))
  contact : ∀ i, ∃ p < d, w = p + ∑ j, reach T i j ∧
    Close p (L (x i)) (L (y i)) ∧ (L (x i)-L (y i)).coeff p ≠ 0

namespace Criterion
variable (h₀ : Criterion d e w x y T L U)
include h₀

theorem expansion (i j : Fin m) :
    Close (w+1) (isolateAt T L U j (x i) - isolateAt T L U j (y i))
      (isolateLead T i j * (L (x i)^(m-1)-L (y i)^(m-1))) := by
  obtain ⟨p,hp,hw,_⟩ := h₀.contact i
  have hτ (k : Fin m) (_ : k ∈ univ.erase j) : fill T i j k ≤ e := by
    unfold fill; split <;> apply h₀.short
  have hd (k : Fin m) (_ : k ∈ univ.erase j) : X^(fill T i j k) ∣ T i-T k := by
    unfold fill
    split
    · subst k; rw [sub_self]; exact dvd_zero _
    exact X_pow_dvd_iff.mpr fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have he := (isolate_row (h₀.product i).1 hτ hd).sub (isolate_row (h₀.product i).2 hτ hd)
  rw [sum_fill,← mul_sub] at he
  exact he.mono (by omega)

theorem away (i j : Fin m) (hne : i ≠ j) :
    (isolateAt T L U j (x i) - isolateAt T L U j (y i)).coeff w = 0 := by
  have he : isolateLead T i j = 0 := prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ i⟩) (sub_self _)
  rw [(h₀.expansion i j).coeff (Nat.lt_succ_self _),he,zero_mul,coeff_zero]

theorem here (j : Fin m) :
    (isolateAt T L U j (x j) - isolateAt T L U j (y j)).coeff w ≠ 0 := by
  obtain ⟨p,hp,hw,he,hn⟩ := h₀.contact j
  have hne (i) (hi : i ∈ univ.erase j) : T j - T i ≠ 0 :=
    sub_ne_zero.mpr (h₀.separate.ne (mem_erase.mp hi).1.symm)
  have hh : (isolateLead T j j).natTrailingDegree = ∑ i, reach T j i := by
    rw [isolateLead,product_order (τ := reach T j) hne (fun _ _ => rfl),
      Finset.sum_erase _ (by simp [reach])]
  have ht : isolateLead T j j ≠ 0 := prod_ne_zero_iff.mpr hne
  have hv : (L (x j)^(m-1)-L (y j)^(m-1)).natTrailingDegree = p := by
    apply order_at (he.pow _)
    rw [coeff_sub,pow_edge he (h₀.unit j).1 (h₀.unit j).2,← coeff_sub]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := h₀.size; omega)) hn
  have hz : L (x j)^(m-1)-L (y j)^(m-1) ≠ 0 := by
    have hh' : 0 < p := by
      by_contra! hv'
      have hh := Nat.eq_zero_of_le_zero hv'
      rw [hh,coeff_sub,(h₀.unit j).1,(h₀.unit j).2,sub_self] at hn
      exact hn rfl
    intro hz
    rw [hz,natTrailingDegree_zero] at hv
    omega
  rw [(h₀.expansion j j).coeff (Nat.lt_succ_self _),hw,Nat.add_comm,
    ← hh,← hv,← natTrailingDegree_mul ht hz]
  exact trailingCoeff_ne_zero.mpr (mul_ne_zero ht hz)

/-- Lemma isolate. Each of the m possible targets supplies a separating
polynomial moment of degree m−1. -/
theorem isolate (ix : Index g l h x y) (j : Fin m) :
    ¬ X^(w+1) ∣ bracket l h (isolateAt T L U j) := by
  intro hd
  have hh := X_pow_dvd_iff.mp hd w (Nat.lt_succ_self _)
  rw [ix.sum,finsetSum_coeff,sum_eq_single_of_mem j (mem_univ j)
    (fun i _ hi => h₀.away i j hi)] at hh
  exact h₀.here j hh

end Criterion



theorem Criterion.impossible {ι : Type} {A : RTree → Series} {S : Finset ι}
    {B : ι → RTree → Series} (h₀ : Criterion d e w x y T L U)
    (ix : Index g l h x y) (hm : Joint l h (w+1) m A S B)
    (hL : Generated (l+h) A S B L) (hU : Generated (l+h) A S B U) : False := by
  let j : Fin m := ⟨0,by have := h₀.size; omega⟩
  let φ (i : Fin m) (z : RTree) := U z-T i*L z
  let t := univ.erase j
  let fs := t.toList.map φ
  have he (F) (hF : F ∈ fs) : Generated (l+h) A S B F := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hF
    exact hU.sub (Generated.scale _ hL)
  have hd : fs.length < m := by
    rw [show fs = t.toList.map φ from rfl,List.length_map,Finset.length_toList,
      card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    have := h₀.size
    omega
  have hu := Ideal.mem_span_singleton.mp (hm.moment.list fs he hd)
  apply h₀.isolate ix j
  have hh (z : RTree) :
      (fs.map fun f => f z).prod = isolateAt T L U j z := by
    rw [show fs = t.toList.map φ from rfl,List.map_map,Finset.prod_map_toList]
    rfl
  simp_rw [hh] at hu
  exact hu


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Diagonal ===
section
/-! A second, formal parameter indexes the convolution rows. Diagonal
series retain the power of the original cost variable in each row.
This makes a coefficient comparison valid at repeated marks as well. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

abbrev Rows := PowerSeries Series

def diag (F : Series) : Rows := PowerSeries.mk fun n => C (F.coeff n) * X^n

theorem diag_coeff (F : Series) (n : ℕ) :
    PowerSeries.coeff n (diag F) = C (F.coeff n)*X^n := PowerSeries.coeff_mk ..

theorem diag_mul (F G : Series) : diag (F*G) = diag F * diag G := by
  ext1 n
  rw [diag_coeff,coeff_mul,map_sum,sum_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have ht : i+j=n := mem_antidiagonal.mp hij
  rw [diag_coeff,diag_coeff,map_mul,← ht,pow_add]
  ring

def invRows (K : Rows) : Rows := K.invOfUnit 1

theorem inv_mul {K : Rows} (h : PowerSeries.coeff 0 K = 1) : invRows K * K = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,h];rfl)

theorem diag_unit (h : F.coeff 0 = 1) : PowerSeries.coeff 0 (diag F) = 1 := by
  rw [diag_coeff,h,map_one,pow_zero,mul_one]

def atZero : Rows →+* PowerSeries ℚ[X] := PowerSeries.map (evalRingHom 0)

theorem atZero_coeff (K : Rows) (n : ℕ) :
    PowerSeries.coeff n (atZero K) = (PowerSeries.coeff n K).coeff 0 := by
  rw [atZero,PowerSeries.coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem atZero_diag (h : F.coeff 0 = 1) : atZero (diag F) = 1 := by
  ext1 n
  rw [atZero_coeff,diag_coeff,coeff_C_mul_X_pow,PowerSeries.coeff_one]
  split_ifs <;> first | rfl | (subst n; exact h) | omega

theorem atZero_inv (h : F.coeff 0 = 1) : atZero (invRows (diag F)) = 1 := by
  have he := congrArg atZero (inv_mul (diag_unit h))
  rwa [map_mul,atZero_diag h,mul_one,map_one] at he

/-- The root component is restored after a path edge has been crossed. -/
def repair (j : ℕ) (F : Series) := F + C (X * F.eval 1) * X^j

theorem repair_add (j : ℕ) (F G : Series) :
    repair j (F+G) = repair j F + repair j G := by
  rw [repair,repair,repair,eval_add,mul_add,map_add]; ring

theorem repair_sub (j : ℕ) (F G : Series) :
    repair j (F-G) = repair j F - repair j G := by
  rw [repair,repair,repair,eval_sub,mul_sub,map_sub]; ring

theorem repair_sum (t : Finset ℕ) (f : ℕ → Series) (j : ℕ) :
    repair j (∑ i ∈ t, f i) = ∑ i ∈ t, repair j (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [repair]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,repair_add,ih]

theorem repair_origin (hj : 0 < j) (F : Series) : (repair j F).coeff 0 = F.coeff 0 := by
  rw [repair,coeff_add,coeff_C_mul_X_pow,ite_eq_right hj.ne,add_zero]

theorem repair_diag (F G : Series) (hq : i ≤ j) :
    repair j (F * PowerSeries.coeff i (diag G)) =
      repair (j-i) F * PowerSeries.coeff i (diag G) := by
  rw [diag_coeff,repair,repair,eval_mul,eval_mul,eval_pow,eval_X,one_pow,mul_one,eval_C,
    map_mul,map_mul,map_mul,show (X:Series)^j = X^(j-i)*X^i from
      by rw [← pow_add,Nat.sub_add_cancel hq]]
  ring

theorem geom_eval (F : R) : (geom F).eval 1 = barR F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [geom,wt,barR,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,eval_add,hf,hg,map_add]
  | mul_X F i hf => rw [map_mul,geom_p,eval_mul,hf,map_mul,HFT.High.bar_p,eval_mul,
      eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem geom_restore {F : R} (h : (wt F).natDegree < j) :
    geom F + geom (complete j F) = repair j (geom F) := by
  have hj : (geom F).natDegree < j := natDegree_map_le.trans_lt h
  rw [repair,geo_complete,eval_eq_sum_range' hj]
  simp

theorem mark_frame (hw : w.order < x.order-j) (hj : j < x.order) :
    markAt (link w x) (w.order+j) =
      PowerSeries.coeff (w.order+j) (diag (geom (link w x).P)) +
      repair (w.order+j) (geom w.P * markAt x j) := by
  have hn := order_link w x
  have hz := Connected.pderiv_of_degree (w.P_degree.trans hw)
  have hp : pderiv (x.order-j) (link w x).P = w.P * pderiv (x.order-j) x.Q := by
    rw [P_link,pderiv_mul,hz,zero_mul,zero_add]
  have hd := pd_bound (Nat.le_sub_one_of_lt (link w x).P_degree) (x.order-j)
  have he := geom_restore (hd.trans_lt (show _ < w.order+j by have := w.order_pos; omega))
  rw [hp,map_mul] at he
  rw [markAt,E,Connected.pderiv_Q _ (by omega),hn,Nat.add_sub_add_left,hp,map_add,map_add,
    map_mul,geom_layer,diag_coeff,add_assoc,he]
  rfl

end Conv
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Kernel ===
section
/-! Passing a marked component through a fixed frame gives a kernel
whose constant terms have support only at positions along the frame list. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

def crossFrame (w : RTree) (K : Rows) : Rows :=
  PowerSeries.mk fun j => if w.order ≤ j then
    repair j (geom w.P * PowerSeries.coeff (j-w.order) K) else 0

theorem cross_coeff (w : RTree) (K : Rows) (j : ℕ) :
    PowerSeries.coeff j (crossFrame w K) =
      if w.order ≤ j then repair j (geom w.P * PowerSeries.coeff (j-w.order) K) else 0 :=
  PowerSeries.coeff_mk ..

theorem cross_mul (w : RTree) (K : Rows) (F : Series) (j : ℕ) :
    PowerSeries.coeff (w.order+j) (crossFrame w K * diag F) =
      repair (w.order+j) (geom w.P * PowerSeries.coeff j (K * diag F)) := by
  rw [mul_comm _ (diag F),mul_comm K,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,repair_sum]
  rw [← sum_subset (s₁ := range (j+1)) (range_mono (by omega : j+1 ≤ w.order+j+1))]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [cross_coeff,ite_eq_left (by omega),show w.order+j-i-w.order=j-i by omega,
      mul_comm (PowerSeries.coeff i _),mul_comm (PowerSeries.coeff i _),← mul_assoc,
      repair_diag _ _ (by omega)]
  intro i hi hn
  simp only [mem_range] at hi hn
  rw [cross_coeff,ite_eq_right (by omega),mul_zero]

def kernel : List RTree → Rows
  | [] => 1
  | w::p => 1 + crossFrame w (kernel p * invRows (diag (geom w.P)))

theorem kernel_zero (p : List RTree) : PowerSeries.coeff 0 (kernel p) = 1 := by
  cases p with
  | nil => rw [kernel,PowerSeries.coeff_one]; simp
  | cons w p =>
    rw [kernel,map_add,cross_coeff,ite_eq_right (not_le_of_gt w.order_pos),add_zero,
      PowerSeries.coeff_one]; simp

theorem kernel_step (w : RTree) (p : List RTree) (F : Series) (j : ℕ) :
    PowerSeries.coeff (w.order+j) (kernel (w::p) * diag (geom w.P*F)) =
      PowerSeries.coeff (w.order+j) (diag (geom w.P*F)) +
        repair (w.order+j) (geom w.P * PowerSeries.coeff j (kernel p * diag F)) := by
  rw [kernel,add_mul,one_mul,map_add,cross_mul,diag_mul,← mul_assoc (kernel p * _),
    mul_assoc (kernel p) _ (diag (geom w.P)),inv_mul (diag_unit (geom_zero (P_zero w))),mul_one]

theorem kernel_const (w : RTree) (p : List RTree) (hi : 0 < i) :
    (PowerSeries.coeff i (kernel (w::p))).coeff 0 =
      if w.order ≤ i then (PowerSeries.coeff (i-w.order) (kernel p)).coeff 0 else 0 := by
  rw [kernel,map_add,PowerSeries.coeff_one,ite_eq_right (by omega),zero_add,cross_coeff]
  split
  · rw [repair_origin hi,Obstruction.mul_0,geom_zero (P_zero w),one_mul,
      ← atZero_coeff,map_mul,atZero_inv (geom_zero (P_zero w)),mul_one,atZero_coeff]
  rw [coeff_zero]

theorem kernel_short (p : List RTree) (hi : span p < i) :
    (PowerSeries.coeff i (kernel p)).coeff 0 = 0 := by
  induction p generalizing i with
  | nil => rw [kernel,PowerSeries.coeff_one,ite_eq_right (by omega),coeff_zero]
  | cons w p ih =>
    rw [span] at hi
    rw [kernel_const w p (by omega),ite_eq_left (by omega)]
    exact ih (by omega)

theorem kernel_binary (p : List RTree) (i : ℕ) :
    (PowerSeries.coeff i (kernel p)).coeff 0 = 0 ∨
    (PowerSeries.coeff i (kernel p)).coeff 0 = 1 := by
  induction p generalizing i with
  | nil => rw [kernel,PowerSeries.coeff_one]; split <;> simp
  | cons w p ih =>
    rcases i.eq_zero_or_pos with rfl|hi
    · rw [kernel_zero]; simp
    rw [kernel_const w p hi]
    split
    · exact ih _
    exact .inl rfl

end Conv
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Host ===
section
/-! The convolution identity for a pair of branches sharing an initial
string of frames. At the last frame the derivative on the lower
branch is common and the completion of the varying factor cancels. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

theorem diag_sub (F G : Series) : diag (F-G) = diag F - diag G := by
  ext1 j
  rw [map_sub,diag_coeff,diag_coeff,diag_coeff,coeff_sub,map_sub,sub_mul]

theorem eval_equal (hw : w.order = z.order) :
    (geom w.P - geom z.P).eval 1 = 0 := by
  rw [eval_sub,geom_eval,geom_eval,HighCol.bar_P,HighCol.bar_P,hw,sub_self]

theorem frame_initial (hw : w.order = z.order) (ho : x.order = y.order)
    (hh : w.order < x.order-j) (hc : markAt x j = markAt y j) :
    markAt (link w x) (w.order+j) - markAt (link z y) (w.order+j) =
      PowerSeries.coeff (w.order+j) (diag (geom (link w x).P - geom (link z y).P)) +
        (geom w.P - geom z.P) * markAt x j := by
  rw [mark_frame hh (by omega),show markAt (link z y) (w.order+j) =
    markAt (link z y) (z.order+j) by rw [hw],
    mark_frame (by omega) (by omega),← hw,← hc,add_sub_add_comm,
    ← repair_sub,← sub_mul,diag_sub,map_sub]
  rw [repair,eval_mul,eval_equal hw,zero_mul,mul_zero,map_zero,zero_mul,add_zero]

theorem frame_step (p : List RTree) (hw : w.order < x.order-j) (ho : x.order=y.order)
    (hc : markAt x j - markAt y j =
      PowerSeries.coeff j (kernel p * diag (geom x.P-geom y.P)) + F * G)
    (hf : F.eval 1 = 0) :
    markAt (link w x) (w.order+j) - markAt (link w y) (w.order+j) =
      PowerSeries.coeff (w.order+j) (kernel (w::p) *
        diag (geom (link w x).P - geom (link w y).P)) +
          (geom w.P * F) * G := by
  rw [mark_frame hw (by omega),mark_frame (by omega) (by omega),add_sub_add_comm,
    ← repair_sub,← mul_sub,hc,mul_add,repair_add,← map_sub,← diag_sub,
    P_link,P_link,map_mul geom,map_mul geom,← mul_sub,geom_sub ho,kernel_step,add_assoc]
  rw [show repair (w.order+j) (geom w.P * (F * G)) = geom w.P * F * G by
    rw [repair,eval_mul,eval_mul,hf,zero_mul,mul_zero,mul_zero,map_zero,zero_mul,add_zero,
      mul_assoc]]

theorem host (p : List RTree) (hw : w.order=z.order) (ho : x.order=y.order)
    (hh : span p + w.order < x.order-j) (hc : markAt x j = markAt y j) :
    markAt (Path.plug p (link w x)) (span p + w.order + j) -
      markAt (Path.plug p (link z y)) (span p + w.order + j) =
    PowerSeries.coeff (span p + w.order + j) (kernel p *
      diag (geom (Path.plug p (link w x)).P - geom (Path.plug p (link z y)).P)) +
        (geom (off p) * (geom w.P - geom z.P)) * markAt x j := by
  induction p with
  | nil =>
    simp only [Path.plug,span,zero_add,off,map_one,one_mul,kernel] at hh ⊢
    exact frame_initial hw ho hh hc
  | cons v p ih =>
    rw [span] at hh
    rw [span,Path.plug,Path.plug,off,map_mul geom,add_assoc v.order,add_assoc v.order,
      mul_assoc (geom v.P)]
    refine frame_step p ?_ ?_ (ih (by omega)) ?_
    · rw [order_plug,order_link]; omega
    · rw [order_plug,order_plug,order_link,order_link,ho,hw]
    rw [eval_mul,eval_equal hw,mul_zero]

end Conv

namespace Conv

def tail (k : ℕ) (F : Series) : Rows :=
  PowerSeries.mk fun i => PowerSeries.coeff (k+i) (diag F)

theorem tail_coeff (k : ℕ) (F : Series) (i : ℕ) :
    PowerSeries.coeff i (tail k F) = C (F.coeff (k+i)) * X^(k+i) := by
  rw [tail,PowerSeries.coeff_mk,diag_coeff]

theorem tail_mul (K : Rows) (hj : X^k ∣ F) (j : ℕ) :
    PowerSeries.coeff (k+j) (K * diag F) = PowerSeries.coeff j (K * tail k F) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (s₁ := range (j+1)) (range_mono (by omega : j+1 ≤ k+j+1))]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [tail,PowerSeries.coeff_mk,show k+j-i=k+(j-i) by omega]
  intro i hi hn
  simp only [mem_range] at hi hn
  rw [diag_coeff,X_pow_dvd_iff.mp hj _ (by omega),map_zero,zero_mul,mul_zero]

def totals : Rows := PowerSeries.mk fun _ => 1

theorem totals_mul (K : Rows) (n : ℕ) :
    PowerSeries.coeff n (totals*K) = ∑ i ∈ range (n+1), PowerSeries.coeff i K := by
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [totals]

theorem tail_totals (hj : X^k ∣ F) (n : ℕ) :
    Close (k+n+1) (PowerSeries.coeff n (totals*tail k F)) F := by
  refine Close.of_coeff fun i hi => ?_
  rw [totals_mul,finsetSum_coeff]
  by_cases he : i < k
  · rw [X_pow_dvd_iff.mp hj _ he]
    exact sum_eq_zero fun _ _ => by rw [tail_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)]
  rw [sum_eq_single_of_mem (i-k) (mem_range.mpr (by omega))]
  · rw [tail_coeff,coeff_C_mul_X_pow,show k+(i-k)=i by omega,ite_eq_left rfl]
  exact fun j _ hne => by rw [tail_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)]

end Conv

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Recover ===
section
/-! Inverting the path kernel. The sum of the initial constant terms
is positive, so one of the last admissible coefficients is a unit.
The final inverse is a finite polynomial at the requested precision. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

def recover (p : List RTree) : Rows := totals * invRows (kernel p)

theorem recover_mul (p : List RTree) : recover p * kernel p = totals := by
  rw [recover,mul_assoc,inv_mul (kernel_zero _),mul_one]

theorem recover_identity (p : List RTree) (G : Rows) (i : ℕ) :
    (∑ j ∈ range (i+1), (PowerSeries.coeff j (recover p * G)).coeff 0 *
      (PowerSeries.coeff (i-j) (kernel p)).coeff 0) =
    ∑ j ∈ range (i+1), (PowerSeries.coeff j G).coeff 0 := by
  have he : (recover p * G) * kernel p = totals * G := by rw [mul_right_comm,recover_mul]
  have hh := congrArg (PowerSeries.coeff i) he
  rw [totals_mul,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  exact show _ from by
    simpa only [finsetSum_coeff,Obstruction.mul_0] using congrArg (fun A : Series => A.coeff 0) hh

theorem rational_binary {A : ℚ[X]} (h : A = 0 ∨ A = 1) : headMap ℚ A = A := by
  rcases h with rfl|rfl <;> simp

def Binary (e : ℕ) (G : Rows) :=
  ∀ i < e, (PowerSeries.coeff i G).coeff 0 = 0 ∨ (PowerSeries.coeff i G).coeff 0 = 1

theorem recover_rational (p : List RTree) {G : Rows} (hg : Binary e G) (hi : i < e) :
    headMap ℚ ((PowerSeries.coeff i (recover p * G)).coeff 0) =
      (PowerSeries.coeff i (recover p * G)).coeff 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := recover_identity p G i
    rw [sum_range_succ,Nat.sub_self,kernel_zero,show (1:Series).coeff 0 = 1 by simp,mul_one] at he
    have ht := congrArg (headMap ℚ) he
    rw [map_add,map_sum,map_sum,
      sum_congr rfl (fun j (hj : j ∈ range i) => by
        rw [map_mul,ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi),
          rational_binary (kernel_binary p (i-j))]),
      sum_congr rfl (fun j (hj : j ∈ range (i+1)) => rational_binary
        (hg j (by have := mem_range.mp hj; omega)))] at ht
    exact add_left_cancel (ht.trans he.symm)

theorem binary_pos {G : Rows} (hg : Binary e G) (hu : PowerSeries.coeff 0 G = 1)
    (he : 0 < e) : (∑ j ∈ range e, (PowerSeries.coeff j G).coeff 0) ≠ 0 := by
  have hp : 0 < (∑ j ∈ range e, (PowerSeries.coeff j G).coeff 0).coeff 0 := by
    rw [finsetSum_coeff]
    refine sum_pos' (fun i hi => ?_) ⟨0,mem_range.mpr he,by rw [hu]; simp⟩
    rcases hg i (mem_range.mp hi) with hh|hh <;> rw [hh] <;> simp
  intro hh
  rw [hh,coeff_zero] at hp
  exact lt_irrefl 0 hp

theorem good_coeff (p : List RTree) {G : Rows} (hg : Binary e G)
    (hu : PowerSeries.coeff 0 G = 1) (he : 0 < e) :
    ∃ n < e, e ≤ n+1+span p ∧
      ∃ b : ℚ, b ≠ 0 ∧ (PowerSeries.coeff n (recover p*G)).coeff 0 = C b := by
  by_contra! hn
  apply binary_pos hg hu he
  have hh := recover_identity p G (e-1)
  rw [Nat.sub_add_cancel he] at hh
  rw [← hh]
  refine sum_eq_zero fun n hne => ?_
  have ht := mem_range.mp hne
  by_cases hv : e ≤ n+1+span p
  · have hr := recover_rational p hg ht
    rw [headMap_eq] at hr
    have hz := not_not.mp fun h => hn n ht hv _ h hr.symm
    rw [← hr,hz,map_zero,zero_mul]
  rw [kernel_short p (by omega),mul_zero]

theorem unit_approx (n : ℕ) (h : F.coeff 0 = 1) :
    ∃ V : Series, Close n (V * F) 1 := by
  induction n with
  | zero => exact ⟨0,by simp [Close]⟩
  | succ n ih =>
    obtain ⟨V,hv⟩ := ih
    refine ⟨V + (1 - V*F),?_⟩
    have hd : X^n ∣ 1 - V*F := hv.symm
    have hu : X^1 ∣ F-1 := by rw [pow_one,X_dvd_iff,coeff_sub,h,show (1:Series).coeff 0 = 1 by simp,sub_self]
    rw [Close,show (V+(1-V*F))*F - 1 = (1-V*F)*(F-1) by ring,pow_succ]
    rw [pow_one] at hu
    exact mul_dvd_mul hd hu

theorem rational_approx (n : ℕ) {b : ℚ} (hb : b ≠ 0) (h : F.coeff 0 = C b) :
    ∃ V : Series, Close n (V * F) 1 := by
  have hp : (C (C b⁻¹) * F).coeff 0 = 1 := by
    rw [Obstruction.mul_0,coeff_C_zero,h,← map_mul,inv_mul_cancel₀ hb,map_one]
  obtain ⟨V,hv⟩ := unit_approx n hp
  exact ⟨V * C (C b⁻¹),by rwa [mul_assoc]⟩

end Conv
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.AffineComb ===
section
/-! Recovery of an affine column from the diagonal convolution.
Only finitely many input slopes are used. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

variable {ι : Type} {A L : RTree → Series} {S : Finset ι} {B : ι → RTree → Series}
variable {t : Multiset RTree} {D : ℕ → RTree → Series}

theorem generated_sum (s : Finset ℕ) (h : ∀ i ∈ s, Generated t A S B (D i)) :
    Generated t A S B (fun x => ∑ i ∈ s, D i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Generated.const (t := t) (A := A) (S := S) (B := B) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

def comb (p : List RTree) (D : ℕ → RTree → Series) (n : ℕ) (x : RTree) :=
  ∑ i ∈ range (n+1), PowerSeries.coeff (n-i) (recover p) * D i x

theorem comb_generated (p : List RTree) (h : ∀ i ≤ n, Generated t A S B (D i)) :
    Generated t A S B (comb p D n) :=
  generated_sum (D := fun i x => PowerSeries.coeff (n-i) (recover p) * D i x)
    _ fun i hi => Generated.scale _ (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem comb_difference (p : List RTree) {G : Rows} {x y : RTree}
    (hh : ∀ i ≤ n, D i x - D i y = PowerSeries.coeff i (kernel p * tail k F) +
        (L x - L y) * PowerSeries.coeff i G) :
    comb p D n x - comb p D n y =
      PowerSeries.coeff n (totals * tail k F) +
        PowerSeries.coeff n (recover p * G) * (L x-L y) := by
  rw [comb,comb,← sum_sub_distrib,← recover_mul p,mul_assoc,mul_comm (recover p) _,
    mul_comm (recover p) G,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sub,hh i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem affine (p : List RTree) {G : Rows} (hz : ∃ z, z ∈ t) (he : 0 < e)
    (hg : Binary e G) (hu : PowerSeries.coeff 0 G = 1)
    (hd : ∀ i < e, Generated t A S B (D i))
    (hc : ∀ x ∈ t, ∀ y ∈ t, X^k ∣ A x - A y)
    (hh : ∀ x ∈ t, ∀ y ∈ t, ∀ i < e, D i x - D i y =
      PowerSeries.coeff i (kernel p * tail k (A x - A y)) +
        (L x - L y) * PowerSeries.coeff i G)
    (hn : span p + d = k) :
    ∃ U, Generated t A S B U ∧ ∀ x ∈ t, Close (d+e) (U x) (L x) := by
  obtain ⟨n,hne,hn',b,hb,hb'⟩ := good_coeff p hg hu he
  obtain ⟨V,hv⟩ := rational_approx (d+e) hb hb'
  obtain ⟨z,hz⟩ := hz
  let H (x) := V * (comb p D n x - A x)
  have hH : Generated t A S B H := Generated.scale V ((comb_generated p
    (fun i hi => hd i (hi.trans_lt hne))).sub Generated.base)
  refine ⟨_,hH.add (Generated.const (L z-H z)),fun x hx => ?_⟩
  have hc' := (tail_totals (hc x hx z hz) n).mono (show d+e ≤ k+n+1 by omega)
  have ha := hv.mul_right (L x-L z)
  rw [one_mul] at ha
  have he' := hc'.mul_left V
  rw [Close,← mul_sub] at he'
  change Close (d+e) (H x + (L z-H z)) (L x)
  rw [show H x + (L z - H z) =
    V * ((comb p D n x-comb p D n z) - (A x-A z)) + L z by unfold H; ring,
    comb_difference p (fun i hi => hh x hx z hz i (hi.trans_lt hne)), add_sub_right_comm, mul_add,← mul_assoc V,Close,add_sub_assoc,add_assoc]
  apply dvd_add he'
  rw [← neg_sub (L x) (L z),← sub_eq_add_neg]
  exact ha

end Conv
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.AffPath ===
section
/-! Recover the initial varying path product to precision d+e even
when k+e crosses the half-order threshold. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

theorem markAt_origin (hi : 2*i < x.order) :
    (markAt x i).coeff 0 = if Present x i then 1 else 0 := by
  have hh : layer (E x i) 0 = if Present x i then 1 else 0 := by
    rw [convolution x hi,layer,map_sum,finsetSum_coeff,sum_eq_single_of_mem 0 (by simp)]
    · rw [Nat.sub_zero,P_zero,mul_one]; exact K_constant ..
    intro j hj hj'
    change layer (_ * _) _ = _
    rw [layer_product_pure _ (layer_pure ..),ite_eq_right (by omega)]
  rw [markAt,geom_coeff,hh]; split <;> simp

theorem Alpha.close_Q (q : Alpha a m s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close k (geom x.Q) (geom y.Q) :=
  geom_Q ((q.maximal _ hx).trans (q.maximal _ hy).symm)
    (geom_close (fun _ hj => q.common _ hj _ hx _ hy))

theorem Record.initial_route (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    route x (r.b-r.d) = route y (r.b-r.d) := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  exact hs.route_eq (by have := (r.cut _ hx).2.2.1; omega)
    (by rw [q.maximal _ hx]; have := r.half; omega)

theorem Record.initial_plug (hb : r.b = k) (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Path.plug (route z (r.b-r.d)) (link (r.seg x) (Path.lower x r.b)) = x := by
  rw [Record.initial_route hb hz hx,← (r.segment_eq hx).2.1]
  exact (r.cut _ hx).1.spec.2

theorem Record.initial_span (hb : r.b = k) (hz : z ∈ l+h) :
    span (route z (r.b-r.d)) + r.d = k := by
  rw [(r.cut _ hz).1.spec.1,Nat.sub_add_cancel r.size,hb]

def localMarks (r : Record q) (z : RTree) : Conv.Rows :=
  PowerSeries.mk fun i => markAt (Path.lower z r.b) i

namespace Record.Next
variable (n₀ : r.Next e)
include n₀

theorem localMarks_binary (hz : z ∈ l+h) : Conv.Binary e (localMarks r z) := by
  intro j hj
  rw [localMarks,PowerSeries.coeff_mk,markAt_origin (by rw [r.lower_order hz]; have := n₀.inner;omega)]
  split <;> simp

theorem lower_mark (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < e) :
    markAt (Path.lower x r.b) j = markAt (Path.lower y r.b) j := by
  have he := n₀.bounded
  have ht := r.corrected_common (Trail.initial (strong := false) r hb) (n₀.earlier j hj)
    (by omega) (by have := n₀.inner;omega) _ hx _ hy
  simpa [Record.corrected,Record.defect,show j ≠ r.geo by omega] using ht

theorem convpath (hb : r.b = k) (hz : z ∈ l+h)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < e) :
    r.B j x - r.B j y =
      PowerSeries.coeff j (Conv.kernel (route z (r.b-r.d)) *
        Conv.tail k (geom x.Q - geom y.Q)) + (r.L x - r.L y) * PowerSeries.coeff j (localMarks r z) := by
  have hxy := (q.maximal _ hx).trans (q.maximal _ hy).symm
  have ho := (r.order hx).trans (r.order hy).symm
  have hp := (r.lower_order hx).trans (r.lower_order hy).symm
  have hs := Record.initial_span hb hz
  have hh : span (route z (r.b-r.d)) + (r.seg x).order < (Path.lower x r.b).order-j := by
    rw [r.order hx,r.lower_order hx]
    have := n₀.bounded
    have := r.geo_lt
    have := r.size
    have := (Nat.mul_le_mul_right k q.three).trans_lt q.narrow
    omega
  have he := Conv.host _ ho hp hh (n₀.lower_mark hb hx hy hj)
  rw [Record.initial_plug hb hx hz,Record.initial_plug hb hy hz,r.order hx,hs,← geom_sub hxy,
    Conv.tail_mul _ (q.close_Q hx hy),n₀.lower_mark hb hx hz hj] at he
  rw [localMarks,PowerSeries.coeff_mk,Record.L,Record.L,r.current_path hx,r.current_path hy,
    pathProd,pathProd,Path.product,Path.product,Record.initial_route hb hx hz,
    Record.initial_route hb hy hz,← mul_sub,Record.B,Record.B]
  rw [show r.b + j = k+j by rw [hb]]
  exact he

/-- Lemma affpath, for any set of marks containing the k+j columns
strictly before the next record. -/
theorem affpath (hb : r.b = k) {S : Finset ℕ}
    (hs : ∀ j < e, a-(r.b+j) ∈ S) :
    ∃ L, Generated (l+h) (fun x => geom x.Q) S deriv L ∧
      ∀ x ∈ l+h, Close (r.d+e) (L x) (r.L x) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  refine Conv.affine (D := r.B) _ ⟨z,hz'⟩ n₀.pos (n₀.localMarks_binary hz') ?_ ?_
    (fun _ hx _ hy => q.close_Q hx hy) (fun _ hx _ hy _ hj => n₀.convpath hb hz' hx hy hj)
    (Record.initial_span hb hz')
  · rw [localMarks,PowerSeries.coeff_mk,markAt_zero]
  intro j hj
  refine (Generated.slope _ (hs j hj)).congr fun x hx => ?_
  rw [Record.B,markAt,E,q.maximal _ hx]; rfl

end Record.Next
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Gain ===
section
/-! Extra precision from known cross contacts. Scaling every free
increment by one more power yields the entire first layer, including
its last coefficient, for all moments of degree less than m. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
open HighCol (scaled cross)
open Pairing (bracket)
open Obstruction (skipCost skipCost_coeff)
variable {t₀ : Multiset RTree} {f : RTree → R[X]} {φ : R →ₐ[ℚ] R[X]}
variable {D : ℕ → ℕ} {S : Finset ℕ} {η : RTree → ℕ} {χ : R →ₐ[ℚ] R}

theorem scaled_gain (hc : ∀ y ∈ t₀, X^(b+η y) ∣ f y - f x) :
    X^(t₀.card*b+(t₀.map η).sum) ∣ cross f t₀ x := by
  induction t₀ using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [HighCol.cross_cons,Multiset.card_cons,Nat.succ_mul,Multiset.map_cons,Multiset.sum_cons,
      show t.card*b+b+(η y + (t.map η).sum) = b + η y + (t.card*b+(t.map η).sum) by omega,
      pow_add]
    exact mul_dvd_mul (hc _ (by simp)) (ih fun z hz => hc _ (Multiset.mem_cons_of_mem hz))

theorem graded_gain (q : Pair a m s l h u v) (hφ : Graded φ) (hx : x ∈ l)
    (hc : ∀ y ∈ h, X^(b+η y) ∣ scaled φ y - scaled φ x) :
    Precision (scaled φ) l h (m*b+(h.map η).sum) := by
  have hz : layer ((φ (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [hφ.comm,show layer (-tailQ x) 0 = -layer (tailQ x) 0 by simp [layer],
      tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_neg,map_one,coeff_neg,coeff_one,
      ite_eq_left rfl,neg_ne_zero]; exact one_ne_zero
  apply remove_minor q hφ
  apply q.eval_dvd hφ hz
  rw [map_neg,HighCol.transformed_difference q,show φ (tailQ x) = scaled φ x from rfl,HighCol.difference_eval hx]
  rw [← q.lenR]
  exact dvd_mul_of_dvd_left (scaled_gain hc) _

theorem Precision.gain (hd : Precision f l h (m*b+w)) (hl : l.card = m) (hh : h.card = m)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, f x = B + X^b * G x)
    (hj : j < m) : X^(w+b) ∣ bracket l h (fun x => (G x)^j) := by
  have hq := hd.power hl hh B hj
  have he' (x) (hx : x ∈ l+h) : (f x-B)^j = X^(j*b)*(G x)^j := by
    rw [he _ hx,add_sub_cancel_left,mul_pow,← pow_mul,mul_comm b]
  rw [bracket_eq he',bracket_mul] at hq
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← coeff_X_pow_mul _ (j*b)]
  have := Nat.mul_le_mul_right b hj
  rw [Nat.succ_mul] at this
  exact X_pow_dvd_iff.mp hq _ (by omega)

theorem Marks.translate (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hw : Marks χ b (l+h) S D) (Z : ℕ → ℕ) :
    ∃ B, ∀ x ∈ l+h, scaled (charge χ b S D Z) x =
      B + X^b * pencil (bare χ b) S p (slope χ D) Z x := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨charge χ b S D Z (tailQ y) - X^b*pencil (bare χ b) S p (slope χ D) Z y,?_⟩
  intro x hx
  have hh := mono_dvd (base_agree χ (q.failure.pref.qagree q.toPair
    (by have := q.half; omega) hx hy')) hb
  rw [map_sub] at hh
  have he : scaled (charge χ b S D Z) x - charge χ b S D Z (tailQ y) =
      charge χ b S D Z (x.Q-y.Q) := by
    rw [scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy',sub_sub_sub_cancel_right]
  rw [hw.difference Z hx hy',map_sub (base χ),skip_sub hh] at he
  simp only [mul_sub,sum_sub_distrib] at he
  unfold pencil bare
  linear_combination he

theorem close_skip {K : Type} [CommRing K] {F G : K[X]} (hc : Close (d+n) F G) :
    Close n (skipCost d F) (skipCost d G) := by
  apply Close.of_coeff
  intro i hi
  rw [skipCost_coeff,skipCost_coeff,hc.coeff (by omega)]

theorem Marks.gain (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hw : Marks χ b (l+h) S D) (hx : x ∈ l)
    (hc : ∀ y ∈ h, b+η y ≤ k ∧
      ∀ i ∈ S, X^(D i+η y) ∣ base χ (pderiv i (y.Q-x.Q))) :
    Joint l h ((h.map η).sum+b) m (bare χ b) S (slope χ D) := by
  apply polarize (b := p) (fun i _ => MvPolynomial.X_ne_zero i)
  intro Z j hj
  obtain ⟨B,he⟩ := hw.translate q hb Z
  apply Precision.gain _ q.lenL q.lenR he hj
  apply graded_gain q.toPair (moved_graded hw.pure S _ Z) hx
  intro y hy
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨hn,hc'⟩ := hc _ hy
  change X^(b+η y) ∣ scaled (charge χ b S D Z) y - scaled (charge χ b S D Z) x
  rw [he _ hy',he _ hx',add_sub_add_left_eq_sub,← mul_sub,pow_add]
  refine mul_dvd_mul (dvd_refl _) ?_
  rw [pencil,pencil,add_sub_add_comm,← sum_sub_distrib]
  apply dvd_add
  · have ha := mono_dvd (base_agree χ (q.failure.pref.qagree q.toPair
      (by have := q.half; omega) hy' hx')) hn
    rw [map_sub] at ha
    exact close_skip (show Close _ _ _ from ha)
  apply dvd_sum
  intro i hi
  have ht := hc' _ hi
  rw [map_sub,map_sub] at ht
  rw [← mul_sub,← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (close_skip (show Close _ _ _ from ht)) _) _


def Exclusive (a : ℕ) (S : Finset ℕ) := ∀ i ∈ S, i ≤ a ∧ a < 2*i

theorem geo_gain (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hh : Exclusive a S) (hd : ∀ i ∈ S, D i ≤ b)
    (hs : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Close (D i) (deriv i x) (deriv i y))
    (hx : x ∈ l) (hc : ∀ y ∈ h, b+η y ≤ k ∧
      ∀ i ∈ S, Close (D i+η y) (deriv i y) (deriv i x)) :
    Joint l h ((h.map η).sum+b) m (geoA b) S (geoB D) := by
  have he (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      pderiv j (pderiv i (x.Q-y.Q)) = 0 := by
    have hg : a < i+j := by have := hh i hi; have := hh j hj; omega
    rw [map_sub,map_sub,quadratic_zero (q.maximal _ hx) hg (hh i hi).1,
      quadratic_zero (q.maximal _ hy) hg (hh i hi).1,sub_zero]
  have hw : Marks encode b (l+h) S D := by
    refine ⟨encode_pure,hd,?_,?_,?_⟩
    · intro x hx y hy i hi
      apply encode_order
      rw [map_sub,map_sub]; exact hs _ hx _ hy _ hi
    · intro x hx y hy i hi j hj
      rw [he x hx y hy i hi j hj,map_zero]
    intro x hx y hy i hi j hj z _
    rw [he x hx y hy i hi j hj,map_zero]
  have ht := (hw.gain (η := η) q hb hx (fun y hy =>
    ⟨(hc y hy).1,fun i hi => encode_order (by rw [map_sub,map_sub]; exact (hc y hy).2 _ hi)⟩)).map reset
  simp only [bare,slope,skip_map,reset_base] at ht
  exact ht

theorem geo_margin (q : Alpha a m s c k l h u v)
    (hh : Exclusive a S) (hx : x ∈ l)
    (hc : ∀ y ∈ h, η y < k ∧ ∀ i ∈ S, Close (η y) (deriv i y) (deriv i x)) :
    Joint l h ((h.map η).sum+1) m (geoA 1) S deriv := by
  have ht := geo_gain (b := 1) (η := η) (D := fun _ => 0) q q.positive hh
    (fun _ _ => by decide) (fun _ _ _ _ _ _ => by simp [Close]) hx
    (fun y hy => ⟨by have := (hc y hy).1; omega,fun i hi => by
      rw [zero_add]; exact (hc y hy).2 i hi⟩)
  have he : geoB (fun _ => 0) = deriv := by
    funext i x
    ext j
    rw [geoB,skipCost_coeff,deriv,Nat.zero_add]
  rwa [he] at ht

theorem generated_Q (q : Alpha a m s c k l h u v) (S : Finset ℕ) :
    Generated (l+h) (geoA 1) S deriv (fun x => geom x.Q) := by
  refine (Generated.scale X Generated.base).difference ?_ ?_
  · intro x hx y hy
    have he := skip_sub ((q.close_Q hx hy).mono q.positive)
    rw [pow_one,mul_sub] at he
    exact he
  obtain ⟨x,hx⟩ := q.exists_left
  exact ⟨x,by simp [hx]⟩

end StanleyM3.Disjoint
end

end
