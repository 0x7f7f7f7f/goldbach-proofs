import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M10
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Valuation.Algebraic

noncomputable section

-- === StanleyM3.HFT.NaturalValues ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem whole_val (hw : Place.Base (lower π (j-1)) w)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (ht : 1 < w t) :
    w t^j = w (π (p j)) := by
  have hm := (monic_A j z).map (coord π (j-1))
  have he := hw.large ht hm.ne_zero
  have e := whole_root ho hz
  unfold partA at e
  rw [e,w.map_neg,(monic_A j z).natDegree_map,deg_A,ho] at he
  exact he.symm

theorem whole_size (hw : Place.Base (lower π (j-1)) w)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (hu : 1 < w (π (p j))) :
    1 < w t ∧ w t^j = w (π (p j)) := by
  have ht : 1 < w t := by
    by_contra! hb
    have he := hw.small hb (partA π j z)
    rw [whole_root ho hz,w.map_neg] at he
    exact hu.not_ge he
  exact ⟨ht,whole_val hw ho hz ht⟩

theorem child_val (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hu : w (π (p j)) = w t^j) (ho : z.order ≤ j) :
    w ((z.D.map π).eval t) ≤ w t^z.order := by
  rcases ho.eq_or_lt with h|h
  · rw [remove_top h,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      ← coord_back π (low_A j z),eval_map,← aeval_def]
    apply (w.map_add _ _).trans
    rw [hw.large ht ((monic_A j z).map _).ne_zero,(monic_A j z).natDegree_map,deg_A,h,hu,max_self]
  have hl : LowPoly j z.D := cut_tree (Nat.le_sub_one_of_lt h)
  rw [← coord_back π hl,eval_map,← aeval_def,hw.large ht (z.D_monic.map _).ne_zero,
    z.D_monic.natDegree_map,D_degree]

theorem natural_forest (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hu : w (π (p j)) = w t^j) (hs : ∀ y ∈ s, y.order ≤ j) :
    w (((s.map D).prod.map π).eval t) ≤ w t^total s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,map_mul,total_cons,pow_add]
    exact mul_le_mul (child_val hw ht hu (hs _ (Multiset.mem_cons_self ..)))
      (ih fun _ hy => hs _ (Multiset.mem_cons_of_mem hy)) zero_le zero_le

theorem whole_drop (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (ho : z.order = j) (he : y.order = j) (hz : (z.D.map π).IsRoot t) :
    w ((y.D.map π).eval t) < w t^y.order := by
  let F := partA π j y - partA π j z
  have hd : F.natDegree < j :=
    den_bound ((monic_A j y).map _) ((monic_A j z).map _)
      (by rw [partA,(monic_A j y).natDegree_map,deg_A,he])
      (by rw [partA,(monic_A j z).natDegree_map,deg_A,ho]) (ho ▸ z.order_pos)
  have hh : (y.D.map π).eval t = aeval t F := by
    rw [show F = partA π j y - partA π j z from rfl,map_sub,whole_root ho hz,sub_neg_eq_add,
      remove_top he,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← coord_back π (low_A j y),
      eval_map,← aeval_def]
    rfl
  rw [hh,he]
  by_cases hf : F = 0
  · rw [hf,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans ht) _
  rw [hw.large ht hf]
  exact pow_lt_pow_right₀ ht hd


theorem core_bounded (hw : Place.Base (lower π (j-1)) w)
    (hs : Short j x) (ht : w t ≤ 1) (hu : w (π (p j)) ≤ 1) :
    w ((x.L.map π).eval t) ≤ 1 := by
  have he := width_core π hs (rfl : count j x.children = _)
  rw [eval_eq_sum_range]
  apply w.map_sum_le
  intro i _
  obtain ⟨f,_,hf⟩ := he i
  rw [← hf,map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (hw.small hu f)).trans (pow_le_one₀ zero_le ht)

omit [CharZero E] in
theorem gamma_root (hx : (x.D.map π).IsRoot t) (w : Valuation E Γ) :
    w (π x.U) = w ((x.L.map π).eval t) := by
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at hx
  rw [eq_neg_of_add_eq_zero_right hx,w.map_neg]

theorem gamma_drop (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (hs : Short j x) (hy : y ∈ x.children) (he : y.order = j)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (hx : (x.D.map π).IsRoot t) :
    w (π x.U)^j < w (π (p j))^x.order := by
  obtain ⟨ht,hj⟩ := whole_size hw ho hz hu
  obtain ⟨s,h⟩ := Multiset.exists_cons_of_mem hy
  have h' : ∀ a ∈ s, a.order ≤ j := fun a ha => hs a (by rw [h]; exact Multiset.mem_cons_of_mem ha)
  have hh := order_node x.children
  rw [node_children,h,total_cons] at hh
  rw [gamma_root hx w,← hj,pow_right_comm _ j]
  apply pow_lt_pow_left₀ _ zero_le (ho ▸ z.order_pos.ne')
  rw [L_eq,h,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_X,eval_mul,eval_X,eval_mul,map_mul,map_mul,hh,pow_succ',pow_add]
  have hp := zero_lt_one.trans ht
  apply mul_lt_mul_of_pos_left _ hp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (natural_forest hw ht hj.symm h') zero_le)
  exact mul_lt_mul_of_pos_right (whole_drop hw ht ho he hz) (pow_pos hp _)

theorem big_value (hw : Place.Base (lower π (j-1)) w)
    (hs : Short j x) (ht : 1 < w t) (hu : w (π (p j)) < w t^j)
    (hx : (x.D.map π).IsRoot t) : w (π x.U) = w t^x.order := by
  have he := close_core hw ht hu hs (rfl : x.order = _)
  rw [gamma_root hx w,near_value (he.trans_eq (map_pow w t _).symm),map_pow]

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.WholeMatch ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

def Whole (π : R →+* E) (j : ℕ) (t : E) := ∃ z : RTree, z.order = j ∧ (z.D.map π).IsRoot t

def HasWhole (π : R →+* E) (j : ℕ) (x : RTree) :=
  ∃ a : E, (x.D.map π).IsRoot a ∧ Whole π j a

theorem core_large (hw : Place.Base (lower π (j-1)) w) (hs : Short j x) (ht : 1 < w t)
    (hu : w (π (p j)) < w t^j) (hx : (x.D.map π).IsRoot t) :
    w (π (p j))^x.order < w (π x.U)^j := by
  rw [big_value hw hs ht hu hx,pow_right_comm]
  exact pow_lt_pow_left₀ hu zero_le x.order_pos.ne'

variable [IsAlgClosed E]

theorem hasWhole_of_small (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (hg : w (π x.U)^j ≤ w (π (p j))^x.order) : HasWhole π j x := by
  obtain ⟨z,hz,he⟩ := h.child hx ho
  obtain ⟨a,ha⟩ := root_exists π z
  obtain ⟨ht,hj⟩ := whole_size hw he ha hu
  have hroot : ∃ t, (x.D.map π).IsRoot t ∧ 1 < w t := by
    by_contra! hb
    have h0 : w (π x.U) ≤ 1 := by
      have heq : (x.D.map π).coeff 0 = π x.U := by simp [D_eq,core_zero]
      rw [← heq]
      exact le_of_not_gt (fun hg => by
        obtain ⟨t,h₀,hl⟩ := large_root (x.D_monic.map π) hg
        exact hl.not_ge (hb t h₀))
    have hval : (x.D.map π).eval a = π x.U := by
      obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
      rw [D_eq,L_eq,hs,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_add,
        Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_C,eval_mul,
        eval_mul,IsRoot.def.mp ha,zero_mul,mul_zero,zero_add]
    obtain ⟨t,h₀,hnear⟩ := near_root (x.D_monic.map π) (a := a) (w := w) (c := w a)
      (by rw [hval,x.D_monic.natDegree_map,D_degree]
          exact h0.trans_lt (one_lt_pow₀ ht x.order_pos.ne'))
    rw [w.map_sub_eq_of_lt_left ((hb _ h₀).trans_lt ht)] at hnear
    exact lt_irrefl _ hnear
  obtain ⟨t,h₀,ht⟩ := hroot
  obtain ⟨y,_,hy,hy'⟩ := natural_partner d h hx ho hn h₀ hw hu ht
    (le_of_not_gt fun e => hg.not_gt (core_large hw (short_of_max d.toSizes hx ho le_rfl) ht e h₀))
  exact ⟨t,h₀,y,hy,hy'⟩

theorem whole_all (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) (hh : HasWhole π j x)
    (h₀ : (x.D.map π).IsRoot t) (htr : Transcendental (lower π (j-1)) t) : Whole π j t := by
  obtain ⟨W,hw,ht⟩ := infinity htr
  obtain ⟨a,ha,z,he,hz⟩ := hh
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hu : 1 < W.valuation (π (p j)) := by
    by_contra! hb
    have hab : W.valuation a ≤ 1 := by
      by_contra! hl
      rw [← whole_val hw he hz hl] at hb
      exact (one_lt_pow₀ hl d.pos.ne').not_ge hb
    have hsmall := core_bounded hw hs hab hb
    rw [← gamma_root ha W.valuation,big_value hw hs ht (hb.trans_lt
      (one_lt_pow₀ ht d.pos.ne')) h₀] at hsmall
    exact (one_lt_pow₀ ht x.order_pos.ne').not_ge hsmall
  obtain ⟨y,hy,hy'⟩ := h.child hx ho
  have hg := gamma_drop hw hu hs hy hy' he hz ha
  obtain ⟨z',_,he',hz'⟩ := natural_partner d h hx ho hn h₀ hw hu ht
    (le_of_not_gt fun e => hg.not_gt (core_large hw hs ht e h₀))
  exact ⟨z',he',hz'⟩

theorem has_constant (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) (hh : HasWhole π j x) :
    ∃ a : E, (x.D.map π).IsRoot a ∧ IsAlgebraic (lower π (j-1)) a := by
  obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  obtain ⟨a,ha,z,he,hz⟩ := hh
  obtain ⟨y,hy,hy'⟩ := h.child hx ho
  have hg := gamma_drop hw hu (short_of_max d.toSizes hx ho le_rfl) hy hy' he hz ha
  obtain ⟨_,h₁⟩ := whole_size hw he hz hu
  by_contra! bad
  have hall (t : E) (ht : (x.D.map π).IsRoot t) : W.valuation t = W.valuation a := by
    obtain ⟨z',he',hz'⟩ := whole_all d h hx ho hn ⟨a,ha,z,he,hz⟩ ht (bad t ht)
    exact (pow_left_inj₀ zero_le zero_le d.pos.ne').mp ((whole_size hw he' hz' hu).2.trans h₁.symm)
  have hv := value_zero (x.D_monic.map π) hall
  rw [x.D_monic.natDegree_map,D_degree,← coeff_zero_eq_eval_zero,coeff_map,D_eq,
    coeff_add,core_zero,zero_add,coeff_C_zero] at hv
  rw [hv,pow_right_comm _ x.order,h₁] at hg
  exact lt_irrefl _ hg

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.NaturalField ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

abbrev constants (π : R →+* E) (j : ℕ) := algebraicClosure (lower π (j-1)) E
abbrev rational (π : R →+* E) (j : ℕ) := (constants π j)⟮π (p j)⟯

theorem rat_mem {a : E} (ha : a ∈ lower π j) : a ∈ rational π j := by
  have h : (lower π (j-1))⟮π (p j)⟯ ≤ (rational π j).restrictScalars (lower π (j-1)) :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (constants π j) (π (p j)))
  exact h (low_adjoin π j ha)

theorem const_mem {a : E} (ha : IsAlgebraic (lower π (j-1)) a) : a ∈ rational π j :=
  (rational π j).algebraMap_mem (⟨a,mem_algebraicClosure_iff.mpr ha⟩ : constants π j)

theorem rat_low (π : R →+* E) {P : R[X]} (h : LowPoly (j+1) P) :
    P.map π ∈ lifts (algebraMap (rational π j) E) := by
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  rw [coeff_map]
  have he : cut j (P.coeff i) = P.coeff i := h.coeff i
  exact ⟨⟨_,rat_mem (he ▸ low_mem π j (P.coeff i))⟩,rfl⟩

theorem root_lift (hs : Short j x) (ht : (x.D.map π).IsRoot t)
    (ha : IsAlgebraic (lower π (j-1)) t) :
    x.D.map π ∈ lifts (algebraMap (rational π j) E) := by
  have hl := rat_low π (low_core hs)
  obtain ⟨P,he⟩ := (mem_lifts _).mp hl
  have hc : π x.U ∈ rational π j := by
    let a : rational π j := ⟨_,const_mem ha⟩
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← he] at ht
    rw [eq_neg_of_add_eq_zero_right ht]
    apply neg_mem
    change (P.map (algebraMap (rational π j) E)).eval (algebraMap (rational π j) E a) ∈ _
    rw [eval_map_apply]
    exact (P.eval a).property
  rw [D_eq,Polynomial.map_add,Polynomial.map_C]
  exact add_mem hl (C'_mem_lifts ⟨⟨_,hc⟩,rfl⟩)

theorem whole_dvd (hi : Independent π r) (hj : j < r) (hz : z.order = j)
    (he : (z.D.map π).IsRoot t) {P : E[X]}
    (hl : P ∈ lifts (algebraMap (rational π j) E)) (hp : P.IsRoot t) :
    ∃ Q, Q ∈ lifts (algebraMap (rational π j) E) ∧ P = z.D.map π * Q := by
  let H := constants π j
  let F := rational π j
  let φ := algebraMap F E
  obtain ⟨Z,hZ⟩ := (mem_lifts _).mp (rat_low π (low_whole hz))
  obtain ⟨P₀,hP⟩ := (mem_lifts _).mp hl
  have hm : Z.Monic := monic_of_injective φ.injective (by rw [hZ]; exact z.D_monic.map _)
  have hd : Z.natDegree = j := by
    rw [← hm.natDegree_map φ,hZ,z.D_monic.natDegree_map,D_degree,hz]
  have htr := (independent_variable hi (show 1 ≤ j from hz ▸ z.order_pos) hj).extendScalars H
  obtain ⟨W,hw,hu⟩ := infinity htr
  have hbase : Place.Base (lower π (j-1)) W.valuation :=
    fun c => hw (algebraMap (lower π (j-1)) H c)
  obtain ⟨ht,hu'⟩ := whole_size hbase hz he hu
  have h₀ : aeval t Z = 0 := by rw [← eval_map_algebraMap,hZ]; exact he
  have hir := forced_irred hw hu ht hu' (fun a : F => a.property) hm.ne_zero h₀ hd.le
  have hdv : Z ∣ P₀ := by
    by_contra h
    have hc := (hir.coprime_iff_not_dvd.mpr h).map (aeval (R := F) t).toRingHom
    change IsCoprime (aeval t Z) (aeval t P₀) at hc
    have h₁ : aeval t P₀ = 0 := by rw [← eval_map_algebraMap,hP]; exact hp
    rw [h₀,h₁] at hc
    exact (hc.isUnit_of_dvd (dvd_refl _)).ne_zero rfl
  obtain ⟨q,hq⟩ := hdv
  exact ⟨q.map φ,(mem_lifts _).mpr ⟨q,rfl⟩,by rw [← hP,hq,Polynomial.map_mul,hZ]⟩


theorem residual [IsAlgClosed E] (hi : Independent π r) (hj : j < r)
    {P : E[X]} (hm : P.Monic) (hl : P ∈ lifts (algebraMap (rational π j) E))
    (h : ∀ a, P.IsRoot a → Transcendental (lower π (j-1)) a → Whole π j a) :
    ∃ (B : E[X]) (s : Multiset RTree), B.Monic ∧ B ∈ lifts (algebraMap (constants π j) E) ∧
      (∀ y ∈ s, y.order = j) ∧ P = B * (s.map D).prod.map π := by
  classical
  induction P using WellFounded.induction (measure (fun P : E[X] => P.natDegree)).wf with
  | h P ih =>
    by_cases hb : ∀ a ∈ P.roots, IsAlgebraic (lower π (j-1)) a
    · refine ⟨P,0,hm,?_,by simp,by simp⟩
      rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
      apply multiset_prod_mem
      intro Q hQ
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hQ
      let b : constants π j := ⟨_,mem_algebraicClosure_iff.mpr (hb a ha)⟩
      exact (mem_lifts _).mpr ⟨X-C b,by rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]; rfl⟩
    push Not at hb
    obtain ⟨a,ha,htr⟩ := hb
    have ht := (mem_roots hm.ne_zero).mp ha
    obtain ⟨z,hz,he⟩ := h a ht htr
    obtain ⟨Q,hq,e⟩ := whole_dvd hi hj hz he hl ht
    have hm' := (z.D_monic.map π).of_mul_monic_left (e ▸ hm : (z.D.map π * Q).Monic)
    have hd : Q.natDegree < P.natDegree := by
      rw [e,natDegree_mul (z.D_monic.map π).ne_zero hm'.ne_zero,z.D_monic.natDegree_map,D_degree]
      exact Nat.lt_add_of_pos_left z.order_pos
    obtain ⟨B,s,hmB,hB,hs,eq⟩ := ih Q hd hm' hq (fun t ht => h t (by
      rw [e,IsRoot.def,eval_mul,IsRoot.def.mp ht,mul_zero]))
    refine ⟨B,z ::ₘ s,hmB,hB,?_,?_⟩
    · simpa [hz] using hs
    rw [e,eq,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,mul_left_comm]

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.TopComparison ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem eval_top (π : R →+* E) (hs : ∀ z ∈ s, z.order = j)
    (a : constants π j) :
    ∃ P : (constants π j)[X], P.Monic ∧ P.natDegree = s.card ∧
      aeval (π (p j)) P = ((s.map D).prod.map π).eval (a : E) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,monic_one,by simp,by simp⟩
  | cons z s ih =>
    have ho := hs _ (Multiset.mem_cons_self ..)
    obtain ⟨P,hP,hd,he⟩ := ih (fun _ hy => hs _ (Multiset.mem_cons_of_mem hy))
    let c : constants π j := ⟨_,mem_algebraicClosure_iff.mpr
      (algebraic_eval (mem_algebraicClosure_iff.mp a.property) (partA π j z))⟩
    have hc : algebraMap (constants π j) E c = aeval (a : E) (partA π j z) := rfl
    refine ⟨(X + C c)*P,(monic_X_add_C _).mul hP,?_,?_⟩
    · rw [natDegree_mul (monic_X_add_C _).ne_zero hP.ne_zero,natDegree_X_add_C,
        hd,Multiset.card_cons,add_comm]
    rw [map_mul,map_add,aeval_X,aeval_C,hc,he,Multiset.map_cons,Multiset.prod_cons,
      Polynomial.map_mul,eval_mul,remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C, add_comm (π (p j)),← coord_back π (low_A j z),eval_map_algebraMap]
    rfl

omit [CharZero E] in
theorem top_comparison {K : Type} [Field K] [Infinite K] [Algebra K E]
    {u : E} {J B : K[X]} {m n : ℕ} (hu : Transcendental K u)
    (hj : J ≠ 0) (hb : B ≠ C (B.eval 0))
    (eq : ∀ a : K, ∃ P Q Q₀ : K[X], P.Monic ∧ Q.Monic ∧ Q₀.Monic ∧
      P.natDegree = m ∧ Q.natDegree = n ∧ Q₀.natDegree = n ∧
      algebraMap K E (J.eval a) * aeval u P =
        algebraMap K E (B.eval a) * aeval u Q - algebraMap K E (B.eval 0) * aeval u Q₀) :
    m = n ∧ B = J + C (B.eval 0) := by
  have he (a : K) (i : ℕ) (hi : m ≤ i) (hi' : n ≤ i) :
      J.eval a * (if i = m then 1 else 0) =
        (B.eval a - B.eval 0) * (if i = n then 1 else 0) := by
    obtain ⟨P,Q,Q₀,hP,hQ,hQ₀,hd,hq,hq₀,e⟩ := eq a
    have ee : C (J.eval a) * P = C (B.eval a) * Q - C (B.eval 0) * Q₀ :=
      transcendental_iff_injective.mp hu (by rw [map_sub,map_mul,map_mul,map_mul,
        aeval_C,aeval_C,aeval_C,e])
    have coeff {P : K[X]} {b : ℕ} (hm : P.Monic) (hd : P.natDegree = b) (h : b ≤ i) :
        P.coeff i = if i = b then 1 else 0 := by
      split
      · next h' => rw [h',← hd,hm.coeff_natDegree]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h := congrArg (fun W : K[X] => W.coeff i) ee
    simp only [coeff_sub,coeff_C_mul,coeff hP hd hi,coeff hQ hq hi',coeff hQ₀ hq₀ hi',
      ← sub_mul] at h
    exact h
  rcases lt_trichotomy m n with h|rfl|h
  · exfalso
    apply hb
    apply Polynomial.funext
    intro a
    have hh := he a n h.le le_rfl
    rw [eval_C]
    simpa [h.ne',sub_eq_zero] using hh.symm
  · refine ⟨rfl,Polynomial.funext fun a => ?_⟩
    have hh := he a m le_rfl le_rfl
    simp only [↓reduceIte,mul_one] at hh
    rw [eval_add,eval_C,hh,sub_add_cancel]
  exfalso
  apply hj
  apply Polynomial.funext
  intro a
  simpa [h.ne'] using he a m le_rfl h.le


theorem strips (hs : Short j x) :
    ∃ (v : RTree) (s : Multiset RTree), Short (j-1) v ∧
      (∀ z ∈ s, z.order = j) ∧ x.L = v.L * (s.map D).prod := by
  let l := x.children.filter (fun z => z.order ≠ j)
  let s := x.children.filter (fun z => ¬z.order ≠ j)
  have h : l+s = x.children := Multiset.filter_add_not _ _
  refine ⟨node l,s,?_,?_,?_⟩
  · intro y hy
    rw [children_node] at hy
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp hy
    exact Nat.le_sub_one_of_lt ((hs _ hm).lt_of_ne hn)
  · exact fun z hz => not_not.mp (Multiset.mem_filter.mp hz).2
  rw [L_eq,L_eq,children_node,← h,Multiset.map_add,Multiset.prod_add,mul_assoc]

theorem compare_split (hi : Independent π r) (hj : j < r) (hp : 0 < j)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hv : Short (j-1) v) (he : x.L = v.L * (s.map D).prod)
    {B : E[X]} (hB : B ∈ lifts (algebraMap (constants π j) E))
    (hb : B ≠ C (B.eval 0))
    (eq : x.D.map π = B * (l.map D).prod.map π) :
    s.card = l.card ∧ B = v.L.map π + C (B.eval 0) := by
  let H := constants π j
  let φ := algebraMap H E
  have hj' : v.L.map π ∈ lifts φ := by
    obtain ⟨P,hP⟩ : ∃ P : (lower π (j-1))[X], P.map (algebraMap (lower π (j-1)) E) = v.L.map π :=
      ⟨_,core_coord π hv⟩
    apply (mem_lifts _).mpr
    refine ⟨P.map (algebraMap (lower π (j-1)) H),?_⟩
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,hP]
  obtain ⟨J,hJ⟩ := (mem_lifts _).mp hj'
  obtain ⟨F,hF⟩ := (mem_lifts _).mp hB
  have hjn : J ≠ 0 := by
    intro hz
    rw [hz,Polynomial.map_zero] at hJ
    exact (v.L_monic.map π).ne_zero hJ.symm
  have hfn : F ≠ C (F.eval 0) := by
    intro hz
    apply hb
    rw [← hF]
    conv_lhs => rw [hz,Polynomial.map_C]
    rw [← map_zero (algebraMap H E),eval_map_apply]
  have hu := (independent_variable hi hp hj).extendScalars H
  suffices hh : s.card = l.card ∧ F = J + C (F.eval 0) by
    refine ⟨hh.1,?_⟩
    rw [← hF,← hJ,← map_zero φ,eval_map_apply]
    conv_lhs => rw [hh.2,Polynomial.map_add,Polynomial.map_C]
  apply top_comparison hu hjn hfn
  intro a
  obtain ⟨P,hP,hp',ep⟩ := eval_top π hs a
  obtain ⟨Q,hQ,hq',eq'⟩ := eval_top π hl a
  obtain ⟨Q₀,hQ₀,hq₀,eq₀⟩ := eval_top π hl 0
  refine ⟨P,Q,Q₀,hP,hQ,hQ₀,hp',hq',hq₀,?_⟩
  have hγ := congrArg (eval (0:E)) eq
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← coeff_zero_eq_eval_zero,
    coeff_map,core_zero,map_zero,zero_add,eval_mul] at hγ
  have hh := congrArg (eval (a:E)) eq
  rw [D_eq,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C,
    eval_mul,hγ,← hJ,← hF] at hh
  rw [ep,eq',eq₀,← eval_map_apply,← eval_map_apply,← eval_map_apply]
  exact eq_sub_of_add_eq hh

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.StripIdentity ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

def groupD (s : Multiset RTree) := (s.map D).prod

theorem group_low (h : ∀ z ∈ s, z.order = j) : LowPoly (j+1) (groupD s) := by
  unfold LowPoly groupD
  exact mapped_prod _ (fun _ hz => low_whole (h _ hz))

theorem group_top (h : ∀ z ∈ s, z.order = j) :
    ((groupD s).map barR).eval 1 = ((1+X)^j)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [groupD]
  | cons z s ih =>
    unfold groupD at *
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,
      ih (fun _ hz => h _ (Multiset.mem_cons_of_mem hz)),Multiset.card_cons,pow_succ']
    exact congrArg (· * _) ((barred_values z).1.trans (by rw [h _ (Multiset.mem_cons_self ..)]))

def strip0 (F : R[X]) := F - C (F.coeff 0)

theorem strip_ne (hne : s ≠ 0) (h : ∀ z ∈ s, z.order = j) :
    ((strip0 (groupD s)).map barR).eval 1 ≠ 0 := by
  rw [strip0,Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C,group_top h]
  intro e
  have h0 := congrArg (eval (0:ℚ)) (sub_eq_zero.mp e)
  have hp := total_pos hne
  rw [eval_pow,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,one_pow,
    ← coeff_zero_eq_eval_zero,bar_zero,← coeff_map aug,groupD,aug_forest,coeff_X_pow,
    ite_eq_right hp.ne] at h0
  exact one_ne_zero h0

theorem group_injective (e : (groupD s).map barR = (groupD l).map barR) : s = l := by
  have hs : stripped (node s) = stripped (node l) := by
    rw [stripped,stripped,L_eq,L_eq,children_node,children_node,Polynomial.map_mul,
      Polynomial.map_mul,show (s.map D).prod.map barR = _ from e]
    rfl
  have he : barred (node s) = barred (node l) := by
    rw [barred_eq,barred_eq,bar_completion,bar_completion,hs]
  simpa only [children_node] using congrArg children (barred_injective he)

omit [CharZero E] in
theorem strip_impossible (hi : Independent π r) (hj : j < r)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hn : l ≠ 0) (hc : s.card = l.card) (hv : Short (j-1) v)
    {c : E} (h0 : c ≠ 0)
    (he : (v.L * (groupD s - groupD l)).map π = C c * (strip0 (groupD l)).map π) : False := by
  have hh : LowPoly (j+1) (strip0 (groupD l)) := by
    apply (group_low hl).sub
    unfold LowPoly
    rw [Polynomial.map_C]
    exact congrArg C ((group_low hl).coeff 0)
  have hne := strip_ne hn hl
  have hne' : (strip0 (groupD l)).map barR ≠ 0 := fun e => hne (by rw [e,eval_zero])
  have hvs : Short j v := fun _ h => (hv _ h).trans (Nat.sub_le _ _)
  obtain ⟨a,b,ha,hab⟩ := specialize_scalar hi hj
    ((low_core hvs).mul ((group_low hs).sub (group_low hl))) hh he hne'
  rw [Polynomial.map_mul,Polynomial.map_sub] at hab
  have h1 := congrArg (eval 1) hab
  rw [eval_mul,eval_mul,eval_sub,eval_mul,eval_C,eval_C,group_top hs,group_top hl,hc,
    sub_self,mul_zero,mul_zero] at h1
  have hb := (mul_eq_zero.mp h1.symm).resolve_right hne
  rw [hb,map_zero,zero_mul] at hab
  have e := group_injective (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hab).resolve_left (C_ne_zero.mpr ha))).resolve_left (stripped_ne _)))
  rw [e,sub_self,mul_zero,Polynomial.map_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr h0)
  have hz' := low_equal hi hj hh (show LowPoly (j+1) 0 from Polynomial.map_zero _)
    (hz.trans (Polynomial.map_zero _).symm)
  exact hne' (by rw [hz',Polynomial.map_zero])


omit [CharZero E] in
theorem apply_strip (hi : Independent π r) (hj : j < r)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hn : l ≠ 0) (hc : s.card = l.card) (hv : Short (j-1) v)
    (h0 : π x.U ≠ 0) (he : x.L = v.L * groupD s)
    {c : E} (eq : x.D.map π = (v.L.map π + C c) * (groupD l).map π) : False := by
  have hg := congrArg (fun P : E[X] => P.coeff 0) eq
  simp only [D_eq,coeff_map,coeff_add,core_zero,zero_add,map_zero,coeff_C_zero,
    mul_coeff_zero] at hg
  have hn' : c ≠ 0 := left_ne_zero_of_mul (hg ▸ h0 : c * π ((groupD l).coeff 0) ≠ 0)
  apply strip_impossible hi hj hs hl hn hc hv hn'
  rw [D_eq,he,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,hg,map_mul] at eq
  rw [strip0,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_C]
  linear_combination eq

theorem product_nonzero (hi : Independent π r) (hp : 0 < j) (hj : j < r)
    (ht : IsAlgebraic (lower π (j-1)) t) (hs : ∀ z ∈ s, z.order = j) :
    ((s.map D).prod.map π).eval t ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul]
    apply mul_ne_zero _ (ih (fun _ hz => hs _ (Multiset.mem_cons_of_mem hz)))
    intro h
    have he := (algebraic_eval ht (partA π j z)).neg
    rw [whole_root (hs z (Multiset.mem_cons_self ..)) (IsRoot.def.mpr h),neg_neg] at he
    exact independent_variable hi hp hj he

theorem no_whole [IsAlgClosed E] (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) : ¬ HasWhole π j x := by
  intro hh
  obtain ⟨a,ha,hal⟩ := has_constant d h hx ho hn hh
  have hs := short_of_max d.toSizes hx ho le_rfl
  obtain ⟨B,s,hm,hB,h₁,he⟩ := residual d.ind d.lt (x.D_monic.map π)
    (root_lift hs ha hal) (fun _ ht => whole_all d h hx ho hn hh ht)
  have hnc : B ≠ C (B.eval 0) := by
    intro e
    rw [IsRoot.def,he,e,eval_mul,eval_C] at ha
    have h0 := (mul_eq_zero.mp ha).resolve_right (product_nonzero d.ind d.pos d.lt hal h₁)
    exact hm.ne_zero (by rw [e,h0,map_zero])
  obtain ⟨v,s',hv,h₂,hL⟩ := strips hs
  obtain ⟨hc,hF⟩ := compare_split d.ind d.lt d.pos h₂ h₁ hv hL hB hnc he
  have hs' : s ≠ 0 := by
    intro e
    have e' := Multiset.card_eq_zero.mp (hc.trans (by rw [e,Multiset.card_zero]))
    rw [e',Multiset.map_zero,Multiset.prod_zero,mul_one] at hL
    have hvo : x.order = v.order := by rw [← L_degree,← L_degree v,hL]
    obtain ⟨z,hz,hz'⟩ := h.child hx ho
    rw [core_inj hvo hL] at hz
    have := hv z hz
    have := d.pos
    omega
  rw [hF] at he
  exact apply_strip d.ind d.lt h₂ h₁ hs' hc hv hn hL he

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Scale ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem scale_bound (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    w (π (p j))^x.order < w (π x.U)^j :=
  lt_of_not_ge fun hg => no_whole d h hx ho hn (hasWhole_of_small d h hx ho hn hw hu hg)

theorem root_large (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (ht : (x.D.map π).IsRoot t) : 1 < w t ∧ w (π (p j)) < w t^j := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hg := scale_bound d h hx ho hn hw hu
  have hbig : 1 < w t := by
    by_contra! hb
    have hc : w (π x.U) ≤ w (π (p j))^k := by
      rw [gamma_root ht w,eval_eq_sum_range]
      apply w.map_sum_le
      intro i _
      obtain ⟨f,hf,he⟩ := width_core π hs (h.number _ hx ho) i
      rw [← he,map_mul,map_pow]
      apply (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb)).trans
      by_cases hz : f = 0
      · rw [hz,map_zero,map_zero]; exact zero_le
      rw [hw.large hu hz]
      exact pow_le_pow_right₀ hu.le hf
    have hk := count_bound j x.children
    rw [h.number _ hx ho] at hk
    have he := order_node x.children
    rw [node_children] at he
    have hp := pow_le_pow_left₀ zero_le hc j
    rw [← pow_mul] at hp
    exact hg.not_ge (hp.trans (pow_le_pow_right₀ hu.le (by omega)))
  refine ⟨hbig,lt_of_not_ge fun he => ?_⟩
  obtain ⟨y,_,hy,hy'⟩ := natural_partner d h hx ho hn ht hw hu hbig he
  exact no_whole d h hx ho hn ⟨t,ht,y,hy,hy'⟩

theorem only_max (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) (hx : x ∈ l+m) : x.order = r := by
  rcases d.split x hx with ⟨ho,_⟩|ho
  · exact ho
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
    have hl := (root_large d h hy he (hn _ he) hw hu ht').1
    have htr : Transcendental (lower π (j-1)) t := fun ha => hl.not_ge (trivial_alg hw ha)
    exact (no_whole d h hy he (hn _ he) ⟨t,ht',x,(small_match d.lt ho htr ht).1,ht⟩).elim
  exact (hne (smaller_unique d.ind d.lt ho he ht ht')).elim

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low RTree Unused High WeightFace Polynomial
variable {r j k : ℕ} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E}

/-- Exclusion of the natural scale at every place above u = infinity.
All trees have maximal order. The assertion is uniform over valuations. -/
theorem scale (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) :
    (∀ x ∈ l+m, x.order = r ∧ count j x.children = k) ∧
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ),
      Place.Base (lower π (j-1)) w → 1 < w (π (p j)) →
      ∀ x ∈ l+m, w (π (p j))^r < w (π x.U)^j ∧
        ∀ t, (x.D.map π).IsRoot t → 1 < w t ∧ w (π (p j)) < w t^j := by
  have hall : ∀ x ∈ l+m, x.order = r := fun _ hx => only_max d h hn hx
  refine ⟨fun x hx => ⟨hall x hx,h.number _ hx (hall x hx)⟩,?_⟩
  intro Γ _ w hw hu x hx
  have ho := hall _ hx
  exact ⟨(ho ▸ scale_bound d h hx ho (hn _ ho) hw hu),
    fun _ ht => root_large d h hx ho (hn _ ho) hw hu ht⟩

end StanleyM3.HFT
end

-- === StanleyM3.HFT.LeadingScalar ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

theorem exchange (ht : Transcendental K t) (ha : IsAlgebraic K⟮u⟯ t) :
    IsAlgebraic K⟮t⟯ u := by
  by_contra h
  have hu : Transcendental K⟮t⟯ u := h
  let f := fun _ : Unit => t
  have h1 : AlgebraicIndependent K f := algebraicIndependent_unique_type_iff.mpr ht
  have h2 := (h1.option_iff_transcendental u).mpr (by
    rw [show Set.range f = {t} by ext; simp [f]]
    exact IntermediateField.transcendental_adjoin_iff.mp hu)
  have h3 := h2.transcendental_adjoin (s := {none}) (i := some ()) (by simp)
  rw [Set.image_singleton] at h3
  exact (IntermediateField.transcendental_adjoin_iff.mpr h3) ha

theorem residue_scalar [IsAlgClosed E] (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : w t ≤ 1) :
    ∃ b : E, IsAlgebraic K b ∧ w (t-b) < 1 := by
  by_contra! bad
  have htr : Transcendental K t := fun h => by simpa using bad t h
  have hb (P : K[X]) (hp : P ≠ 0) : w (aeval t P) = 1 := by
    apply le_antisymm (hw.small ht P)
    rw [← eval_map_algebraMap,(IsAlgClosed.splits _).eval_eq_prod_roots,map_mul,
      leadingCoeff_map_of_injective (algebraMap K E).injective,hw.eq (leadingCoeff_ne_zero.mpr hp),
      one_mul]
    have hn : P.map (algebraMap K E) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hp
    have h := prod_lower w (P.map (algebraMap K E)).roots t 1 (by
      intro a h
      have he := (mem_roots hn).mp h
      rw [IsRoot.def,eval_map_algebraMap] at he
      exact bad a ⟨P,hp,he⟩)
    rwa [one_pow] at h
  apply hu.not_ge
  apply trivial_alg _ (exchange htr ha)
  intro c
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff _ _).mp c.property
  rw [IntermediateField.algebraMap_apply,e,map_div₀]
  by_cases hn : Q = 0
  · rw [hn,map_zero,map_zero,div_zero]; exact zero_le
  rw [hb Q hn,div_one]
  exact hw.small ht _

theorem magnitude (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : 1 < w t) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ w t^p = w u^q := by
  obtain ⟨n,a,hn,_,he⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic ha
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff _ _).mp a.property
  rw [IntermediateField.algebraMap_apply,e,map_div₀] at he
  have hp := zero_lt_one.trans ht
  have hP : P ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero,zero_div] at he
    exact (pow_pos hp n).ne' he
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero,div_zero] at he
    exact (pow_pos hp n).ne' he
  rw [hw.large hu hP,hw.large hu hQ] at he
  have hu₀ := zero_lt_one.trans hu
  have hd : Q.natDegree < P.natDegree := (pow_right_strictMono₀ hu).lt_iff_lt.mp
    ((one_lt_div₀ (pow_pos hu₀ _)).mp ((one_lt_pow₀ ht hn.ne').trans_eq he))
  rw [div_eq_mul_inv,← pow_sub₀ _ hu₀.ne' hd.le] at he
  let m := P.natDegree - Q.natDegree
  have hm : 0 < m := Nat.sub_pos_of_lt hd
  have hg := Nat.gcd_pos_of_pos_left m hn
  have hd₁ := Nat.gcd_dvd_left n m
  have hd₂ := Nat.gcd_dvd_right n m
  refine ⟨_,_,Nat.div_pos (Nat.le_of_dvd hn hd₁) hg,
    Nat.div_pos (Nat.le_of_dvd hm hd₂) hg,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply (pow_left_inj₀ zero_le zero_le hg.ne').mp
  rw [← pow_mul,← pow_mul,Nat.div_mul_cancel hd₁,Nat.div_mul_cancel hd₂]
  exact he


theorem leading_scalar [IsAlgClosed E] (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : 1 < w t) :
    ∃ (p q : ℕ) (y b : E), 0 < p ∧ 0 < q ∧ p.Coprime q ∧ u = y^p ∧
      1 < w y ∧ w t = w y^q ∧ IsAlgebraic K b ∧ b ≠ 0 ∧ w (t-b*y^q) < w t := by
  obtain ⟨p,q,hp,hq,hco,he⟩ := magnitude hw hu ha ht
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq u hp
  have hval : w y^p = w u := by rw [← map_pow,hy]
  have hyl : 1 < w y := by
    by_contra! hb
    exact hu.not_ge (hval ▸ pow_le_one₀ zero_le hb)
  have hty : w t = w y^q := (pow_left_inj₀ zero_le zero_le hp.ne').mp
    (by rw [pow_right_comm _ q,hval,he])
  have hya : IsAlgebraic K⟮u⟯ y := IsAlgebraic.of_pow hp (by
    rw [hy]; exact isAlgebraic_algebraMap (⟨u,mem_adjoin_simple_self K u⟩ : K⟮u⟯))
  have h0 := pow_pos (zero_lt_one.trans hyl) q
  have h₁ : w (t / y^q) = 1 := by rw [map_div₀,map_pow,hty,div_self h0.ne']
  obtain ⟨b,hb,hd⟩ := residue_scalar hw hu (mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr (hya.pow q)))) h₁.le
  have hn : b ≠ 0 := by
    intro h
    rw [h,sub_zero,h₁] at hd
    exact lt_irrefl _ hd
  have hy0 : y^q ≠ 0 := w.pos_iff.mp (by rw [map_pow]; exact h0)
  refine ⟨p,q,y,b,hp,hq,hco,hy.symm,hyl,hty,hb,hn,?_⟩
  rw [show t-b*y^q = (t/y^q-b)*y^q by rw [sub_mul,div_mul_cancel₀ _ hy0],map_mul,map_pow,hty]
  exact mul_lt_of_lt_one_left h0 hd

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.BranchChoice ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem joint_alg (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    IsAlgebraic (lower π (j-1))⟮π (p j)⟯ t := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  have ho := only_max d h hn hx
  have ho' := only_max d h hn hy
  have hl := low_delta (short_of_max d.toSizes hx ho le_rfl) (short_of_max d.toSizes hy ho' le_rfl)
    ho ho' d.lt (common d x hx ho y hy ho')
  let F := (lower π (j-1))⟮π (p j)⟯
  have he : (y.D-x.D).map π ∈ lifts (algebraMap F E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_map]
    have e : cut j ((y.D-x.D).coeff i) = (y.D-x.D).coeff i := hl.coeff i
    exact ⟨⟨_,low_adjoin π j (e ▸ low_mem π j ((y.D-x.D).coeff i))⟩,rfl⟩
  obtain ⟨P,hP⟩ := (mem_lifts _).mp he
  refine ⟨P,?_,?_⟩
  · intro e
    rw [e,Polynomial.map_zero] at hP
    have eh := low_equal d.ind d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
      (hP.symm.trans (Polynomial.map_zero _).symm)
    exact hne (barred_injective (congrArg (Polynomial.map barR) (sub_eq_zero.mp eh).symm))
  rw [← eval_map_algebraMap,hP,Polynomial.map_sub,eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self]

theorem choose_branch (d : Data π r j l m) (h : Separated r j k l m)
    (hj : 2*j < r) (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    ∃ (M d p : ℕ) (y : E) (c : constants π j), 0 < p ∧ r = M*p ∧
      Direction M d k p j ∧ π (StanleyM3.p j) = y^p ∧ 1 < w y ∧ w t = w y ∧ c ≠ 0 ∧
      w (π x.U - (c:E)*y^r) < w y^r ∧ RootDegrees (lower π (j-1)) c M d := by
  obtain ⟨hall,hs⟩ := scale d h hn
  have ho := (hall _ hx).1
  obtain ⟨hl,hb⟩ := (hs Γ w hw hu x hx).2 t ht
  obtain ⟨p,q,Y,b,hp,hq,hco,eu,hY,hv,ha,hne,hnear⟩ :=
    leading_scalar hw hu (joint_alg d h hn hx ht) hl
  have hs' : p < q*j := (pow_right_strictMono₀ hY).lt_iff_lt.mp (by
    rw [pow_mul,← hv,← map_pow,← eu]; exact hb)
  let c : constants π j := ⟨-(b^r),mem_algebraicClosure_iff.mpr (ha.pow r).neg⟩
  have hc : c ≠ 0 := fun h => neg_ne_zero.mpr (pow_ne_zero r hne) (congrArg Subtype.val h)
  have hh : w (π x.U - (c:E)*Y^(q*r)) < w Y^(q*r) := by
    have he := close_core hw hl hb (short_of_max d.toSizes hx ho le_rfl) ho
    have e := near_pow ((w.map_sub_swap _ _).trans_lt hnear) r
    rw [w.map_sub_swap] at e
    have e' := near_chain he e
    rw [hv,← pow_mul,mul_pow,← pow_mul] at e'
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    change w (π x.U - -(b^r)*Y^(q*r)) < _
    rw [eq_neg_of_add_eq_zero_right ht,neg_mul,← neg_sub',w.map_neg]
    exact e'
  obtain ⟨hq',hr,hd,he⟩ := directions_at_infinity d hx hall hj hp hq hco hs' hw hY eu hc hh rfl rfl
  rw [hq',one_mul] at hh
  rw [hq',pow_one] at hv
  exact ⟨_,_,p,Y,c,hp,hr,hd,eu,hY,hv,hc,hh,he⟩

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ExtendPlace ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

/-- Extend a valuation from a subfield while preserving its full order.
There is no rank-one hypothesis. -/
theorem extend_place {L : Type} [Field L] (ι : L →+* E) (v : Valuation L Γ) :
    ∃ W : ValuationSubring E, ∀ a b : L, v a ≤ v b ↔ W.valuation (ι a) ≤ W.valuation (ι b) := by
  let B := v.valuationSubring.toSubring.map ι
  have lift (x : B) : ∃ a, ι a = x.val ∧ v a ≤ 1 := by
    obtain ⟨a,h,e⟩ := Subring.mem_map.mp x.property
    exact ⟨a,e,(v.mem_valuationSubring_iff a).mp h⟩
  let I : Ideal B := {
    carrier := {x | ∃ a, ι a = x.val ∧ v a < 1}
    zero_mem' := ⟨0, map_zero ι,by simp⟩, add_mem' := by
      rintro x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
      exact ⟨a+b,by rw [map_add,ha,hb]; rfl,(v.map_add _ _).trans_lt (max_lt ha' hb')⟩
    smul_mem' := by
      rintro x y ⟨b,hb,hb'⟩
      obtain ⟨a,ha,ha'⟩ := lift x
      exact ⟨a*b,by rw [map_mul,ha,hb]; rfl,by
        rw [map_mul]; exact (mul_le_of_le_one_left zero_le ha').trans_lt hb'⟩ }
  have hI : I ≠ ⊤ := by
    intro e
    have h : (1:B) ∈ I := by rw [e]; exact Submodule.mem_top
    obtain ⟨a,ha,ha'⟩ := h
    have he : a = 1 := ι.injective (ha.trans (map_one ι).symm)
    rw [he,map_one] at ha'
    exact lt_irrefl _ ha'
  obtain ⟨W,hW,hI'⟩ := I.image_subset_nonunits_valuationSubring hI
  have bound (a : L) (ha : v a ≤ 1) : ι a ∈ B :=
    Subring.mem_map.mpr ⟨a,(v.mem_valuationSubring_iff a).mpr ha,rfl⟩
  have strict (a : L) (ha : v a < 1) : W.valuation (ι a) < 1 :=
    W.mem_nonunits_iff.mp (hI' ⟨⟨_,bound a ha.le⟩,⟨a,rfl,ha⟩,rfl⟩)
  have le (a b : L) (h : v a ≤ v b) : W.valuation (ι a) ≤ W.valuation (ι b) := by
    by_cases hb : b = 0
    · rw [hb,map_zero,nonpos_iff_eq_zero] at h
      rw [(map_eq_zero_iff _ ι.injective).mpr (v.zero_iff.mp h),map_zero]
      exact zero_le
    have hh := (W.valuation_le_one_iff _).mpr (hW (bound (a/b) (by
      rw [map_div₀,div_le_one₀ (v.pos_iff.mpr hb)]; exact h)))
    rwa [map_div₀,map_div₀,div_le_one₀ (W.valuation.pos_iff.mpr
      ((map_ne_zero_iff ι ι.injective).mpr hb))] at hh
  refine ⟨W,fun a b => ⟨le a b,fun h => le_of_not_gt fun h' => ?_⟩⟩
  have hp := zero_le.trans_lt h'
  have he := strict (b/a) (by rwa [map_div₀,div_lt_one₀ hp])
  rw [map_div₀,map_div₀,div_lt_one₀ (W.valuation.pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (v.pos_iff.mp hp)))] at he
  exact he.not_ge h


def Cap (K : Type) [Field K] [Algebra K E] (t u : E) (p : ℕ) :=
  ∀ W : ValuationSubring E, Place.Base K W.valuation →
    W.valuation u ≤ max 1 (W.valuation t^p)

theorem conjugate_cap (hw : Place.Base K w) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) (hz : z ∈ (minpoly K⟮t⟯ u).aroots E) :
    w z ≤ max 1 (w t^p) := by
  let F := K⟮t⟯
  let L := F⟮u⟯
  let φ : L →ₐ[F] E := (algHomAdjoinIntegralEquiv F ha.isIntegral).symm ⟨z,hz⟩
  let ι := algebraMap L E
  obtain ⟨W,hW⟩ := extend_place ι (w.comap φ.toRingHom)
  have h (b : F) : ι (algebraMap F L b) = algebraMap F E b := by
    exact IsScalarTower.algebraMap_apply F L E b |>.symm
  have h' (b : F) : w (algebraMap F E b) ≤ 1 ↔ W.valuation (algebraMap F E b) ≤ 1 := by
    have e := hW (algebraMap F L b) 1
    simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,map_one,h] at e
    exact e
  have hb : Place.Base K W.valuation := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F E]
    exact (h' _).mp (by rw [← IsScalarTower.algebraMap_apply]; exact hw c)
  let a := AdjoinSimple.gen F u
  have ea : φ a = z := algHomAdjoinIntegralEquiv_symm_apply_gen F ha.isIntegral ⟨z,hz⟩
  have ea' : ι a = u := rfl
  have transfer (b : F) : w z ≤ w (algebraMap F E b) ↔ W.valuation u ≤ W.valuation (algebraMap F E b) := by
    have e := hW a (algebraMap F L b)
    simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,h,ea,ea'] at e
    exact e
  have e₁ := transfer 1
  have e₂ := transfer ((AdjoinSimple.gen K t)^p)
  rw [map_one,map_one,map_one] at e₁
  rw [map_pow,map_pow,map_pow] at e₂
  exact (le_max_iff.mpr ((le_max_iff.mp (hc W hb)).imp e₁.mpr e₂.mpr))

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ReverseMonic ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

def along (K : Type) [Field K] [Algebra K E] (t : E) : K[X] →+* E :=
  (aeval t).toRingHom

def revPoly (K : Type) [Field K] [Algebra K E] (t u : E) :=
  (minpoly K⟮t⟯ u).map (algebraMap K⟮t⟯ E)

theorem rev_monic (ha : IsAlgebraic K⟮t⟯ u) : (revPoly K t u).Monic :=
  (minpoly.monic ha.isIntegral).map _

theorem rev_eval (K : Type) [Field K] [Algebra K E] (t u : E) :
    (revPoly K t u).IsRoot u := by
  rw [revPoly,IsRoot.def,eval_map_algebraMap,minpoly.aeval]

theorem rev_degree (K : Type) [Field K] [Algebra K E] (t u : E) :
    (revPoly K t u).natDegree = (minpoly K⟮t⟯ u).natDegree :=
  natDegree_map_eq_of_injective (algebraMap K⟮t⟯ E).injective _

theorem rev_cap (hw : Place.Base K w) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) (hz : (revPoly K t u).IsRoot z) : w z ≤ max 1 (w t^p) :=
  conjugate_cap hw ha hc ((mem_roots (rev_monic ha).ne_zero).mpr hz)

theorem polynomial_lift (ht : Transcendental K t) (hm : a ∈ K⟮t⟯)
    (h : ∀ W : ValuationSubring E, Place.Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation a ≤ 1) : ∃ P : K[X], aeval t P = a := by
  obtain ⟨N,Q,he⟩ := (mem_adjoin_simple_iff K _).mp hm
  by_cases hz : aeval t Q = 0
  · exact ⟨0,by rw [he,hz,div_zero,map_zero]⟩
  have hq : Q ≠ 0 := fun e => hz (by rw [e,map_zero])
  have e := (eq_div_iff hz).mp he
  obtain ⟨P,hP⟩ := polynomial_of_bounded ht hq e.symm h
  exact ⟨P,by rw [he,hP,map_mul,mul_div_cancel_left₀ _ hz]⟩

theorem monic_reverse [IsAlgClosed E] (ht : Transcendental K t) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) :
    ∃ P : K[X][X], P.Monic ∧ P.map (along K t) = revPoly K t u := by
  have hl : revPoly K t u ∈ lifts (along K t) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply polynomial_lift ht
    · rw [revPoly,coeff_map]
      exact ((minpoly K⟮t⟯ u).coeff i).property
    intro W hw htb
    by_contra! bad
    obtain ⟨z,hz,he⟩ := large_root (rev_monic ha) bad
    exact he.not_ge ((rev_cap hw ha hc hz).trans (max_le le_rfl (pow_le_one₀ zero_le htb)))
  obtain ⟨P,hP⟩ := (mem_lifts _).mp hl
  exact ⟨P,monic_of_injective (show Function.Injective (along K t) from
    transcendental_iff_injective.mp ht) (hP.symm ▸ rev_monic ha),hP⟩

theorem some_unbounded [IsAlgClosed E] (hw : Place.Base K w) (ht : 1 < w t)
    (htu : Transcendental K u) (ha : IsAlgebraic K⟮t⟯ u) (hc : Cap K t u p) :
    ∃ z, (revPoly K t u).IsRoot z ∧ 1 < w z := by
  have htr : Transcendental K t := fun hal => ht.not_ge (trivial_alg hw hal)
  obtain ⟨P,hP,he⟩ := monic_reverse htr ha hc
  by_contra! bad
  have hh : revPoly K t u ∈ lifts (algebraMap K E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hb : w ((revPoly K t u).coeff i) ≤ 1 := by
      by_contra! hl
      obtain ⟨z,hz,h⟩ := large_root (rev_monic ha) hl
      exact h.not_ge (bad _ hz)
    rw [← he,coeff_map] at hb ⊢
    change w (aeval t (P.coeff i)) ≤ 1 at hb
    have hd : (P.coeff i).natDegree = 0 := by
      by_contra hd
      rw [hw.large ht (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd))] at hb
      exact (one_lt_pow₀ ht hd).not_ge hb
    exact ⟨_,by rw [eq_C_of_natDegree_eq_zero hd]; exact (aeval_C _ _).symm⟩
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hh
  apply htu
  refine ⟨Q,fun e => (rev_monic ha).ne_zero (by rw [← hQ,e,Polynomial.map_zero]),?_⟩
  rw [← eval_map_algebraMap,hQ]
  exact rev_eval _ _ _

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.BivariateLift ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

open Polynomial.Bivariate WeightFace
variable {F G : K[X][X]} {P : E[X]} {k : ℕ}

theorem swap_coeff (F : K[X][X]) (i b : ℕ) :
    ((swap F).coeff i).coeff b = (F.coeff b).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,h,h']
  | monomial n f =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow]
    split <;> simp

theorem swap_degree (h : ∀ b, (F.coeff b).natDegree ≤ k) : (swap F).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  ext b
  rw [swap_coeff,coeff_eq_zero_of_natDegree_lt ((h b).trans_lt hi),coeff_zero]

theorem swap_eval (u t : E) (F : K[X][X]) :
    ((swap F).map (along K t)).eval u = (F.map (along K u)).eval t := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,Polynomial.map_add,Polynomial.map_add,eval_add,eval_add,h,h']
  | monomial n f =>
    have he : (along K t).comp C = algebraMap K E := RingHom.ext fun a => aeval_C t a
    rw [swap_monomial,Polynomial.map_mul,Polynomial.map_map,he,Polynomial.map_C,
      eval_mul,eval_C,eval_map_algebraMap,← C_mul_X_pow_eq_monomial,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X]
    change _ * (aeval t (X^n : K[X])) = _
    rw [map_pow,aeval_X]; rfl

theorem width_lift (h : Width K u k P) :
    ∃ F : K[X][X], F.map (along K u) = P ∧ (swap F).natDegree ≤ k := by
  classical
  choose f hd he using h
  let F := ∑ i ∈ Finset.range (P.natDegree+1), C (f i) * X^i
  refine ⟨F,?_,swap_degree ?_⟩
  · unfold F
    rw [Polynomial.map_sum]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    change C (aeval u (f i)) * _ = _
    rw [he]
  intro b
  unfold F
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => by
    rw [coeff_C_mul_X_pow]
    split
    · exact hd i
    simp

theorem rev_dvd (ht : Transcendental K t) {R : K[X][X]}
    (hm : R.Monic) (hr : R.map (along K t) = revPoly K t u)
    (he : (F.map (along K t)).eval u = 0) : R ∣ F := by
  let H := K⟮t⟯
  let φ : K[X] →+* H := (along K t).codRestrict H (fun f => poly_mem f t)
  have hφ : (algebraMap H E).comp φ = along K t := rfl
  have hf : aeval u (F.map φ) = 0 := by
    rw [← eval_map_algebraMap,Polynomial.map_map,hφ,he]
  have hd : (minpoly H u).map (algebraMap H E) ∣ (F.map φ).map (algebraMap H E) := by
    rcases minpoly.dvd H u hf with ⟨q, hq⟩
    exact ⟨q.map (algebraMap H E), by rw [hq, Polynomial.map_mul]⟩
  change revPoly K t u ∣ (F.map φ).map (algebraMap H E) at hd
  rw [Polynomial.map_map,hφ,← hr] at hd
  exact (Polynomial.map_dvd_map _ (show Function.Injective (along K t) from
    transcendental_iff_injective.mp ht) hm).mp hd

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.CrossWidth ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

omit [CharZero E] in
theorem width_value {K : Type} [Field K] [Algebra K E] {u : E}
    {P : E[X]} (h : Width K u k P) (hw : Place.Base K w) (hu : 1 < w u) (i : ℕ) :
    w (P.coeff i) ≤ w u^k := by
  obtain ⟨F,hF,e⟩ := h i
  rw [← e]
  by_cases hf : F = 0
  · rw [hf,map_zero,map_zero]; exact zero_le
  rw [hw.large hu hf]
  exact pow_le_pow_right₀ hu.le hF

theorem leading_gap {P : E[X]} (hp : 0 < j)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (ht : 1 < w t) (hs : w (π (p j)) < w t^j)
    (h : Width (lower π (j-1)) (π (p j)) k P)
    (he : ∑ i ∈ Finset.Ico 1 (j+1), P.coeff i * (t^i + π (p i)) = 0) :
    w (P.coeff j) < w (π (p j))^k := by
  by_contra! hl
  have heq := (width_value h hw hu j).antisymm hl
  have hj : w (t^j + π (p j)) = w t^j := by rw [w.map_add_eq_of_lt_left (by rwa [map_pow]),map_pow]
  have hpos := pow_pos (zero_lt_one.trans hu) k
  have hz := congrArg w he
  rw [w.map_sum_eq_of_lt (Finset.mem_Ico.mpr ⟨hp,Nat.lt_succ_self j⟩),map_zero,
    map_mul,hj,heq] at hz
  · exact (mul_pos hpos (pow_pos (zero_lt_one.trans ht) j)).ne' hz
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_singleton] at hi
  rw [map_mul,map_mul,hj,heq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (width_value h hw hu i) zero_le)
  apply mul_lt_mul_of_pos_left _ hpos
  apply (w.map_add _ _).trans_lt
  rw [map_pow]
  have hi' : w (π (p i)) ≤ 1 := hw ⟨_,Eliminate.lower_p π hi.1.1 (by omega : i ≤ j-1)⟩
  exact max_lt (pow_lt_pow_right₀ ht (by omega)) (hi'.trans_lt (hu.trans hs))

theorem completion_width {P : E[X]} (hk : 0 < k)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (h : Width (lower π (j-1)) (π (p j)) k P) (hl : w (P.coeff j) < w (π (p j))^k) :
    ∃ F : (lower π (j-1))[X], F.natDegree ≤ k ∧ aeval (π (p j)) F =
      ∑ i ∈ Finset.Ico 1 (j+1), π (p i) * P.coeff i := by
  let I := Finset.Ico 1 (j+1)
  have hh (i : ℕ) (hi : i ∈ I) : ∃ f : (lower π (j-1))[X],
      f.natDegree ≤ k ∧ aeval (π (p j)) f = π (p i) * P.coeff i := by
    obtain ⟨f,hf,e⟩ := h i
    have := Finset.mem_Ico.mp hi
    by_cases he : i = j
    · subst i
      have hs : f.natDegree < k := by
        by_cases hz : f = 0
        · simpa [hz] using hk
        rw [← e,hw.large hu hz] at hl
        exact (pow_right_strictMono₀ hu).lt_iff_lt.mp hl
      exact ⟨X*f, natDegree_mul_le.trans (by rw [natDegree_X]; omega),by rw [map_mul,aeval_X,e]⟩
    let c : lower π (j-1) := ⟨_,Eliminate.lower_p π this.1 (by omega : i ≤ j-1)⟩
    exact ⟨C c*f,(natDegree_C_mul_le _ _).trans hf,by rw [map_mul,aeval_C,e]; rfl⟩
  choose! f hd hf using hh
  exact ⟨∑ i ∈ I, f i,natDegree_sum_le_of_forall_le _ _ hd,by
    rw [map_sum]; exact Finset.sum_congr rfl hf⟩


variable [IsAlgClosed E]

theorem cross_width (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (ht' : (y.D.map π).IsRoot t) :
    Width (lower π (j-1)) (π (p j)) k (x.D.map π - y.D.map π) := by
  obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  have ⟨ho,hk⟩ := (scale d h hn).1 x hx
  have ⟨ho',hk'⟩ := (scale d h hn).1 y hy
  obtain ⟨hl,hs⟩ := root_large d h hx ho (hn x ho) hw hu ht
  let P := x.L.map π - y.L.map π
  have hP : Width (lower π (j-1)) (π (p j)) k P :=
    (width_core π (short_of_max d.toSizes hx ho le_rfl) hk).sub
      (width_core π (short_of_max d.toSizes hy ho' le_rfl) hk')
  have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
  have hd : P.natDegree ≤ j := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    unfold P
    rw [coeff_sub,coeff_map,coeff_map,common d y hy ho' x hx ho b hb,sub_self]
  have he := difference_relation ho ho' d.lt.le ht ht' (P := P) rfl h0 hd
  have hg := leading_gap d.pos hw hu hl hs hP he
  obtain ⟨F,hF,eF⟩ := completion_width h.pos hw hu hP hg
  have hh : π x.U - π y.U = ∑ i ∈ Finset.Ico 1 (j+1), π (p i) * P.coeff i := by
    have he' : Eliminate.L r (π ∘ p) (x.D.map π-y.D.map π) = 0 := by
      rw [Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
    have e : x.D.map π-y.D.map π = P + C (π x.U - π y.U) := by
      unfold P
      rw [D_eq,D_eq,Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C,map_sub]
      ring
    rw [e,Eliminate.L_add,Eliminate.L_C,Eliminate.L_cut (hd.trans d.lt.le),
      ← Eliminate.L_cut hd,Eliminate.L,h0,sub_zero,add_neg_eq_zero] at he'
    exact he'.symm
  intro i
  by_cases hi : i = 0
  · refine ⟨F,hF,?_⟩
    simp only [hi,coeff_sub,coeff_map,D_eq,coeff_add,core_zero,zero_add,coeff_C_zero,hh,eF]
  obtain ⟨f,hf,ef⟩ := hP i
  exact ⟨f,hf,by rw [ef]; simp [P,D_eq,coeff_C,hi]⟩

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ReverseBound ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

structure Frame (π : R →+* E) (r j k : ℕ) (l m : Multiset RTree) : Prop where
  d : Data π r j l m
  sep : Separated r j k l m
  hj : 2*j < r
  hn : ∀ x : RTree, x.order = r → π x.U ≠ 0

def limit (r k : ℕ) := if k = 3 then r/8 else if 4 ≤ k then r/24 else r/6

structure Reverse (K : Type) [Field K] [Algebra K E] (t u : E) (P : K[X][X]) : Prop where
  tr : Transcendental K t
  alg : IsAlgebraic K⟮t⟯ u
  monic : P.Monic
  eqn : P.map (along K t) = revPoly K t u

theorem row_bound {M D b : ℕ} (h : Direction M D k b j) (hr : r = M*b) :
    b ≤ limit r k ∧ (k = 3 → M = 8 ∧ D = 2 ∧ b = limit r k) := by
  unfold limit
  rcases h with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,h,_,_⟩|⟨rfl,rfl,h,_,_⟩ <;> split_ifs <;> omega

variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

omit [IsAlgClosed E] in
theorem Frame.utr (f : Frame π r j k l m) : Transcendental (lower π (j-1)) (π (p j)) :=
  independent_variable f.d.ind f.d.pos f.d.lt

theorem Frame.cap (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    Cap (lower π (j-1)) t (π (p j)) (limit r k) := by
  intro W hw
  by_cases h : W.valuation (π (p j)) ≤ 1
  · exact le_max_of_le_left h
  obtain ⟨M,D,b,Y,c,hb,hr,hd,he,hY,hv,_⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw (lt_of_not_ge h)
  rw [he,map_pow,hv]
  exact le_max_of_le_right (pow_le_pow_right₀ hY.le (row_bound hd hr).1)

theorem Frame.tr (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    Transcendental (lower π (j-1)) t := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  have ht' := ((((scale f.d f.sep f.hn).2 _ _ hw hu x hx).2 t ht).1)
  exact fun ha => ht'.not_ge (trivial_alg hw ha)

theorem Frame.different (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hne : x ≠ y) : x.D.map π - y.D.map π ≠ 0 := by
  have ho := only_max f.d f.sep f.hn hx
  have ho' := only_max f.d f.sep f.hn hy
  have hl := low_delta (short_of_max f.d.toSizes hy ho' le_rfl)
    (short_of_max f.d.toSizes hx ho le_rfl) ho' ho f.d.lt (common f.d y hy ho' x hx ho)
  intro he
  rw [← Polynomial.map_sub] at he
  have eh := low_equal f.d.ind f.d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
    (he.trans (Polynomial.map_zero _).symm)
  exact hne (barred_injective (congrArg (Polynomial.map barR) (sub_eq_zero.mp eh)))

open Polynomial.Bivariate
theorem Frame.degree (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) : P.natDegree ≤ k := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner f.d hx ht
  obtain ⟨F,hF,hk⟩ := width_lift (cross_width f.d f.sep f.hn hx hy ht ht')
  have he : ((swap F).map (along (lower π (j-1)) t)).eval (π (p j)) = 0 := by
    rw [swap_eval,hF,eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self]
  apply le_trans _ hk
  apply natDegree_le_of_dvd (rev_dvd hP.tr hP.monic hP.eqn he)
  intro hz
  have h' : F = 0 := by
    ext i b
    rw [← swap_coeff F,hz]; simp
  rw [h',Polynomial.map_zero] at hF
  exact f.different hx hy hne hF.symm

theorem Frame.poly (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P := by
  have ha := exchange (f.tr hx ht) (joint_alg f.d f.sep f.hn hx ht)
  obtain ⟨P,hP,he⟩ := monic_reverse (f.tr hx ht) ha (f.cap hx ht)
  exact ⟨P,f.tr hx ht,ha,hP,he⟩

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.CoefficientBox ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

def Box (p n : ℕ) (P : K[X][X]) := ∀ i, P.coeff i ≠ 0 →
  (P.coeff i).natDegree + p*i ≤ n

def val₂ (P : K[X][X]) (t u : E) := (P.map (along K t)).eval u

theorem Reverse.vanish (h : Reverse K t u P) : val₂ P t u = 0 := by
  rw [val₂,h.eqn]
  exact rev_eval _ _ _

theorem Reverse.degree (h : Reverse K t u P) :
    P.natDegree = (minpoly K⟮t⟯ u).natDegree := by
  rw [← rev_degree,← h.eqn,h.monic.natDegree_map]

theorem coeff_radius (s : Multiset E) {c : Γ} (_hc : 1 ≤ c)
    (hs : ∀ t ∈ s, w t ≤ c) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) * c^i ≤ c^s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Polynomial.coeff_one,Multiset.card_zero]
    split <;> simp_all
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    have h := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (X - C a),Multiset.card_cons,pow_succ]
    cases i with
    | zero =>
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,← coeff_zero_eq_eval_zero,
        zero_sub,map_mul,w.map_neg,mul_right_comm]
      exact mul_le_mul (h 0) ha zero_le zero_le
    | succ i =>
      rw [coeff_mul_X_sub_C,sub_eq_add_neg]
      apply (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans
      rw [← max_mul_mul_right,w.map_neg,map_mul]
      apply max_le
      · rw [pow_succ,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h i) zero_le
      rw [mul_right_comm]
      exact mul_le_mul (h _) ha zero_le zero_le

theorem Reverse.box [IsAlgClosed E] (h : Reverse K t u P) (hc : Cap K t u p) :
    Box p (p*P.natDegree) P := by
  obtain ⟨W,hw,ht⟩ := infinity h.tr
  have hl := one_le_pow₀ ht.le (n := p)
  have hh (z) (hz : z ∈ (revPoly K t u).roots) : W.valuation z ≤ W.valuation t^p := by
    simpa only [max_eq_right hl] using rev_cap hw h.alg hc ((mem_roots (rev_monic h.alg).ne_zero).mp hz)
  intro i hi
  have e := coeff_radius _ hl hh i
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (rev_monic h.alg),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,← h.eqn,h.monic.natDegree_map,coeff_map] at e
  change W.valuation (aeval t (P.coeff i)) * _ ≤ _ at e
  rw [hw.large ht hi,← pow_mul,← pow_mul,← pow_add] at e
  exact (pow_right_strictMono₀ ht).le_iff_le.mp e

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.TopForm ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

def roof (p n : ℕ) (P : K[X][X]) : K[X] :=
  ∑ i ∈ Finset.range (P.natDegree+1), C ((P.coeff i).coeff (n-p*i))*X^i

theorem roof_coeff (p n : ℕ) (P : K[X][X]) (i : ℕ) :
    (roof p n P).coeff i = (P.coeff i).coeff (n-p*i) := by
  unfold roof
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rename_i hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),coeff_zero]

theorem roof_bound (p n : ℕ) (P : K[X][X]) :
    (roof p n P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [roof_coeff,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]

theorem roof_monic (p : ℕ) (hm : P.Monic) :
    (roof p (p*P.natDegree) P).Monic ∧
    (roof p (p*P.natDegree) P).natDegree = P.natDegree := by
  have he : (roof p (p*P.natDegree) P).coeff P.natDegree = 1 := by
    rw [roof_coeff,← leadingCoeff,hm.leadingCoeff,Nat.sub_self]; simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ (roof_bound ..) he,
    natDegree_eq_of_le_of_coeff_ne_zero (roof_bound ..) (he ▸ one_ne_zero)⟩

theorem single_lead (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]}
    (h : F.natDegree ≤ n) :
    w (aeval t F - algebraMap K E (F.coeff n) * t^n) < w t^n := by
  have hp := pow_pos (zero_lt_one.trans ht) n
  by_cases hf : F = 0
  · simpa [hf] using hp
  rcases h.eq_or_lt with e | e
  · subst n
    have he := congrArg (aeval t) (eraseLead_add_C_mul_X_pow F)
    rw [map_add,map_mul,aeval_C,map_pow,aeval_X] at he
    rw [← leadingCoeff,← eq_sub_iff_add_eq.mpr he]
    by_cases hz : F.eraseLead = 0
    · rw [hz,map_zero,map_zero]; exact hp
    have hn : 0 < F.natDegree := by
      by_contra! h0
      apply hz
      have h' := eraseLead_add_C_mul_X_pow F
      rw [Nat.eq_zero_of_le_zero h0,pow_zero,mul_one,leadingCoeff,
        Nat.eq_zero_of_le_zero h0,← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)] at h'
      exact add_right_cancel (h'.trans (zero_add _).symm)
    rw [hw.large ht hz]
    exact pow_lt_pow_right₀ ht (F.eraseLead_natDegree_le.trans_lt (by omega))
  rw [coeff_eq_zero_of_natDegree_lt e,map_zero,zero_mul,sub_zero,hw.large ht hf]
  exact pow_lt_pow_right₀ ht e

theorem approx_pow {c : Γ} (hc : 0 < c) (ha : w a ≤ c) (hu : w (u-a) < c) (i : ℕ) :
    w (u^i-a^i) < c^i := by
  have hv : w u ≤ c := by
    rw [← sub_add_cancel u a]
    exact (w.map_add _ _).trans (max_le hu.le ha)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show u^(i+1)-a^(i+1) = u*(u^i-a^i)+(u-a)*a^i by ring,pow_succ']
    apply (w.map_add _ _).trans_lt
    rw [map_mul,map_mul,map_pow]
    exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv zero_le)
      (mul_lt_mul_of_pos_left ih hc)) (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le ha i) zero_le)
          (mul_lt_mul_of_pos_right hu (pow_pos hc _)))

theorem approx_mul {c b : Γ} {v : E} (hc : 0 < c) (hb : 0 < b) (ha : w a ≤ c) (hz : w z ≤ b)
    (hu : w (u-a) < c) (hv : w (v-z) < b) : w (u*v-a*z) < c*b := by
  have hh : w u ≤ c := by
    rw [← sub_add_cancel u a]
    exact (w.map_add _ _).trans (max_le hu.le ha)
  rw [show u*v-a*z = u*(v-z)+(u-a)*z by ring]
  apply (w.map_add _ _).trans_lt
  rw [map_mul,map_mul]
  exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh zero_le)
    (mul_lt_mul_of_pos_left hv hc)) (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hz zero_le) (mul_lt_mul_of_pos_right hu hb))

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.TopValue ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem Box.approx (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (ha : w a ≤ 1) (hu : w (u-a*t^p) < w t^p) :
    w (val₂ P t u - aeval a (roof p n P)*t^n) < w t^n := by
  have hb : w (a*t^p) ≤ w t^p := by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le ha
  have hp := zero_lt_one.trans ht
  have hh (i : ℕ) (_ : i ∈ Finset.range (P.natDegree+1)) :
      w (aeval t (P.coeff i)*u^i - algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n) < w t^n := by
    by_cases hi : P.coeff i = 0
    · simpa [hi] using pow_pos hp n
    have hi' := h i hi
    have h₁ := single_lead hw ht (show (P.coeff i).natDegree ≤ n-p*i by omega)
    have h₂ := approx_pow (pow_pos hp p) hb hu i
    have h₃ := approx_mul (pow_pos hp _) (pow_pos (pow_pos hp p) i)
      (by rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le (hw _))
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hb _) h₁ h₂
    rw [mul_pow,← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel (show p*i ≤ n by omega)] at h₃
    rw [show algebraMap K E ((P.coeff i).coeff (n-p*i))*t^(n-p*i)*(a^i*t^(p*i)) =
       algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n by
         conv_rhs => arg 2; rw [← Nat.sub_add_cancel (show p*i ≤ n by omega),pow_add]
         ring] at h₃
    exact h₃
  have H := w.map_sum_lt (pow_pos hp n).ne' hh
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at H
  rw [val₂,eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),roof,map_sum]
  simp only [coeff_map,map_mul,aeval_C,map_pow,aeval_X]
  exact H

theorem Box.zero_top (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K a) (hu : w (u-a*t^p) < w t^p)
    (he : w (val₂ P t u) < w t^n) : aeval a (roof p n P) = 0 := by
  have h₁ := h.approx hw ht (trivial_alg hw ha) hu
  have h₂ := near_chain (a := 0) (by rwa [zero_sub,w.map_neg]) h₁
  rw [zero_sub,w.map_neg,map_mul,map_pow] at h₂
  by_contra hn
  have hi : IsAlgebraic K (aeval a (roof p n P)) :=
    by
      rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
      apply mem_algebraicClosure_iff.mp
      exact sum_mem fun i _ => mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap _).mul (ha.pow _))
  rw [unit_alg hw hi hn,one_mul] at h₂
  exact lt_irrefl _ h₂


theorem detect (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (he : w (val₂ P t u) < 1)
    (hd : P.natDegree < (minpoly K a).natDegree) : P = 0 := by
  by_contra hn
  let g := fun i => (P.coeff i).natDegree + p*i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ g (support_nonempty.mpr hn)
  have hb : Box p (g i) P := fun b h => hm b (mem_support_iff.mpr h)
  have hz := hb.zero_top hw ht ha hu (he.trans_le (one_le_pow₀ ht.le))
  have hne : roof p (g i) P ≠ 0 := by
    intro e
    have h := roof_coeff p (g i) P i
    rw [e,coeff_zero,show g i - p*i = (P.coeff i).natDegree from Nat.add_sub_cancel ..,
      ← leadingCoeff] at h
    exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) h.symm
  exact hd.not_ge ((natDegree_le_of_dvd (minpoly.dvd K a hz) hne).trans (roof_bound ..))

theorem Reverse.leading (h : Reverse K t u P) (hb : Box p (p*P.natDegree) P)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) : minpoly K a ∣ roof p (p*P.natDegree) P :=
  minpoly.dvd K a (hb.zero_top hw ht ha hu (by
    rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _))

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Octagon ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

open Module WeightFace
theorem eight_degree [CharZero E] [CharZero K] [IsAlgClosure K E] (hc : Cyclotomic K)
    (hd : RootDegrees K b 8 2) (he : 1 + b*a^8 = 0) : (minpoly K a).natDegree = 2 := by
  let _ : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hu := hd.1 _ he
  have hn : a ≠ 0 := by intro hz; simp [hz] at he
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 8
  have hv := hd.1 (a*ζ) (by rw [mul_pow,hζ.pow_eq_one,mul_one]; exact he)
  let H := K⟮a⟯ ⊔ K⟮a*ζ⟯
  have hf (z : E) := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) z)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) a)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (a*ζ))
  have hz : K⟮ζ⟯ ≤ H := by
    rw [adjoin_simple_le_iff]
    have hm := H.div_mem ((show K⟮a*ζ⟯ ≤ H from le_sup_right) (mem_adjoin_simple_self K _))
      ((show K⟮a⟯ ≤ H from le_sup_left) (mem_adjoin_simple_self K _))
    rwa [mul_div_cancel_left₀ _ hn] at hm
  have hdiv := finrank_dvd_of_le_right hz
  rw [hf,← hζ.minpoly_eq_cyclotomic_of_irreducible (hc _ (by decide)),natDegree_cyclotomic,
    phi8] at hdiv
  have h₄ := Nat.le_of_dvd (Module.finrank_pos (R := K) (M := H)) hdiv
  have hhh := h₄.trans (finrank_sup_le K⟮a⟯ K⟮a*ζ⟯)
  rw [hf,hf] at hhh
  exact le_antisymm hu (by nlinarith)

theorem residue_ratio [IsAlgClosed E] (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K⟮t⟯ u) (hu : w u = w t^p) :
    ∃ a, IsAlgebraic K a ∧ a ≠ 0 ∧ w (u-a*t^p) < w t^p := by
  have hp := pow_pos (zero_lt_one.trans ht) p
  have he : w (u/t^p) = 1 := by rw [map_div₀,map_pow,hu,div_self hp.ne']
  have hh : IsAlgebraic K⟮t⟯ t := isAlgebraic_algebraMap (AdjoinSimple.gen K t)
  obtain ⟨a,hal,hn⟩ := residue_scalar hw ht (mem_algebraicClosure_iff.mp
    (div_mem (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr (hh.pow p)))) he.le
  have ht₀ : t^p ≠ 0 := w.pos_iff.mp (by rwa [map_pow])
  refine ⟨a,hal,fun e => ?_,?_⟩
  · rw [e,sub_zero,he] at hn
    exact lt_irrefl _ hn
  rw [show u-a*t^p = (u/t^p-a)*t^p by rw [sub_mul,div_mul_cancel₀ _ ht₀],map_mul,map_pow]
  exact mul_lt_of_lt_one_left hp hn

theorem transfer_lead (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) (hu : w (u-a*t^p) < w t^p)
    (he : w (t^(p*r) - -b*u^r) < w t^(p*r)) : 1 + b*a^r = 0 := by
  have hp := zero_lt_one.trans ht
  have hv := approx_pow (pow_pos hp p) (show w (a*t^p) ≤ w t^p by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le (trivial_alg hw ha)) hu r
  have hi : w (-b*u^r - -b*(a*t^p)^r) < w t^(p*r) := by
    rw [← mul_sub,map_mul,w.map_neg,pow_mul]
    exact (mul_le_of_le_one_left zero_le (trivial_alg hw hb)).trans_lt hv
  have hs := near_chain he hi
  rw [mul_pow,← pow_mul,show t^(p*r) - -b*(a^r*t^(p*r)) = (1+b*a^r)*t^(p*r) by ring,
    map_mul,map_pow] at hs
  by_contra hn
  rw [unit_alg hw ((isAlgebraic_one).add (hb.mul (ha.pow _))) hn,one_mul] at hs
  exact lt_irrefl _ hs

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.LiftDirection ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem lift_near (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K⟮t⟯ u)
    (hz : z ∈ (minpoly K⟮t⟯ u).aroots E) (c : K)
    (hc : w (z-algebraMap K E c*t^p) < w t^p) :
    ∃ W : ValuationSubring E, Place.Base K W.valuation ∧ 1 < W.valuation t ∧
      W.valuation (u-algebraMap K E c*t^p) < W.valuation t^p := by
  let F := K⟮t⟯
  let L := F⟮u⟯
  let φ : L →ₐ[F] E := (algHomAdjoinIntegralEquiv F ha.isIntegral).symm ⟨z,hz⟩
  let ι := algebraMap L E
  obtain ⟨W,hW⟩ := extend_place ι (w.comap φ.toRingHom)
  have h (b : F) : ι (algebraMap F L b) = algebraMap F E b := by
    exact IsScalarTower.algebraMap_apply F L E b |>.symm
  have h' (b : F) : w (algebraMap F E b) ≤ 1 ↔ W.valuation (algebraMap F E b) ≤ 1 := by
    have e := hW (algebraMap F L b) 1
    simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,map_one,h] at e
    exact e
  have hb : Place.Base K W.valuation := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F E]
    exact (h' _).mp (by rw [← IsScalarTower.algebraMap_apply]; exact hw c)
  let a := AdjoinSimple.gen F u
  have ea : φ a = z := algHomAdjoinIntegralEquiv_symm_apply_gen F ha.isIntegral ⟨z,hz⟩
  have ea' : ι a = u := rfl

  have htt : 1 < W.valuation t :=
    lt_of_not_ge fun hle => ht.not_ge ((h' (AdjoinSimple.gen K t)).mpr hle)
  refine ⟨W,hb,htt,?_⟩
  let T := AdjoinSimple.gen K t
  have e := hW (algebraMap F L (T^p)) (a - algebraMap F L (algebraMap K F c * T^p))
  simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,AlgHom.commutes,h,ea,ea'] at e
  rw [map_mul,map_pow,← IsScalarTower.algebraMap_apply,map_pow,map_pow] at e
  exact lt_of_not_ge fun he => hc.not_ge (e.mpr he)

theorem Reverse.lift [IsAlgClosed E] (h : Reverse K t u P)
    (hb : Box p (p*P.natDegree) P) {c : K}
    (hc : (roof p (p*P.natDegree) P).IsRoot c) :
    ∃ W : ValuationSubring E, Place.Base K W.valuation ∧ 1 < W.valuation t ∧
      W.valuation (u-algebraMap K E c*t^p) < W.valuation t^p := by
  obtain ⟨W,hw,ht⟩ := infinity h.tr
  have hl := hb.approx hw ht (hw c) (u := algebraMap K E c*t^p)
    (by rw [sub_self,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  rw [aeval_algebraMap_apply,show aeval c (roof p (p*P.natDegree) P) = 0 by simpa [aeval_def] using IsRoot.def.mp hc,map_zero,zero_mul,sub_zero,val₂,
    h.eqn,pow_mul,← h.monic.natDegree_map (along K t),h.eqn] at hl
  obtain ⟨z,hz,he⟩ := near_root (rev_monic h.alg) hl
  rw [W.valuation.map_sub_swap] at he
  exact lift_near hw ht h.alg ((mem_roots (rev_monic h.alg).ne_zero).mpr hz) c he

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.CubicDirection ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

theorem Frame.oct (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    0 < limit r 3 ∧ r = 8*limit r 3 ∧ 1 < w t ∧ w (π (p j)) = w t^(limit r 3) ∧
    ∃ a : E, IsAlgebraic (lower π (j-1)) a ∧ a ≠ 0 ∧
      w (π (p j)-a*t^(limit r 3)) < w t^(limit r 3) ∧
      (minpoly (lower π (j-1)) a).natDegree = 2 := by
  obtain ⟨M,D,b,Y,c,hb,hr,hd,he,hY,hv,hne,hl,hdeg⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw hu
  obtain ⟨rfl,rfl,hb'⟩ := (row_bound hd hr).2 rfl
  subst b
  have heq : w (π (p j)) = w t^limit r 3 := by rw [he,map_pow,hv]
  have htt := hY.trans_eq hv.symm
  have ha := exchange (f.tr hx ht) (joint_alg f.d f.sep f.hn hx ht)
  obtain ⟨a,hal,hn,hh⟩ := residue_ratio hw htt ha heq
  refine ⟨hb,hr,htt,heq,a,hal,hn,hh,?_⟩
  have ho := only_max f.d f.sep f.hn hx
  have hl' := close_core hw htt (((scale f.d f.sep f.hn).2 _ w hw hu x hx).2 t ht).2
    (short_of_max f.d.toSizes hx ho le_rfl) ho
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
  rw [eq_neg_of_add_eq_zero_left ht,hv,← neg_add',w.map_neg,add_comm,← sub_neg_eq_add] at hl'
  rw [w.map_sub_swap] at hl'
  have hz : w (t^(limit r 3*8) - -(c:E)*(π (p j))^8) < w t^(limit r 3*8) := by
    rw [he,← pow_mul,mul_comm (limit r 3) 8,← hr,hv,neg_mul,sub_neg_eq_add,add_comm]
    rw [show (c:E)*Y^r+t^r = -((π x.U-(c:E)*Y^r)+(-π x.U-t^r)) by ring,w.map_neg]
    exact (w.map_add _ _).trans_lt (max_lt hl hl')
  have hx' := transfer_lead hw htt hal (mem_algebraicClosure_iff.mp c.property) hh hz
  let a' : constants π j := ⟨_,mem_algebraicClosure_iff.mpr hal⟩
  have hh' : 1 + c*a'^8 = 0 := by
    apply (algebraMap (constants π j) E).injective
    rw [map_add,map_one,map_mul,map_pow,map_zero]
    exact hx'
  have hd' := eight_degree (lower_cyclotomic f.d.ind (by have := f.d.lt; omega : j-1 < r)) hdeg hh'
  rw [← minpoly.algHom_eq (constants π j).val (constants π j).val.injective] at hd'
  exact hd'


theorem Frame.lift_bounded (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) {c : lower π (j-1)}
    (hc : (roof (limit r 3) (limit r 3*P.natDegree) P).IsRoot c) :
    ∃ W : ValuationSubring E, Place.Base (lower π (j-1)) W.valuation ∧
      1 < W.valuation t ∧ W.valuation (π (p j)) ≤ 1 := by
  obtain ⟨W,hw,htt,hu⟩ := hP.lift (hP.box (f.cap hx ht)) hc
  refine ⟨W,hw,htt,le_of_not_gt fun hb => ?_⟩
  obtain ⟨_,_,_,_,a,ha,_,hh,hd⟩ := f.oct hx ht hw hb
  rw [W.valuation.map_sub_swap] at hu
  have e := near_chain hu hh
  rw [← sub_mul,map_mul,map_pow] at e
  have hn : algebraMap (lower π (j-1)) E c ≠ a := by
    intro he
    have := minpoly.natDegree_eq_one_iff.mpr
      (show a ∈ (algebraMap (lower π (j-1)) E).range from ⟨c,he⟩)
    omega
  rw [unit_alg hw ((isAlgebraic_algebraMap c).sub ha) (sub_ne_zero.mpr hn),one_mul] at e
  exact lt_irrefl _ e

theorem Frame.quadratic (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) :
    0 < limit r 3 ∧ r = 8*limit r 3 ∧
      ∃ Q : (lower π (j-1))[X], Q.Monic ∧ Q.natDegree = 2 ∧ Q.coeff 0 ≠ 0 ∧
        Q ∣ roof (limit r 3) (limit r 3*P.natDegree) P := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  obtain ⟨hp,hr,htt,_,a,ha,hn,hh,hd⟩ := f.oct hx ht hw hu
  refine ⟨hp,hr,_,minpoly.monic ha.isIntegral,hd,?_,hP.leading (hP.box (f.cap hx ht)) hw htt ha hh⟩
  exact minpoly.coeff_zero_ne_zero ha.isIntegral hn

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.CubicShape ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem linear_leftover {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (he : A ∣ B)
    (hd : B.natDegree = A.natDegree+1) :
    ∃ c, B.IsRoot c := by
  obtain ⟨Q,rfl⟩ := he
  have hm := hA.of_mul_monic_left hB
  rw [natDegree_mul hA.ne_zero hm.ne_zero] at hd
  obtain ⟨c,hc⟩ := exists_root_of_natDegree_eq_one (Nat.add_left_cancel hd)
  exact ⟨c,by rw [IsRoot.def,eval_mul,IsRoot.def.mp hc,mul_zero]⟩

theorem zero_extra {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (he : A ∣ B)
    (hd : B.natDegree ≤ A.natDegree+1) (hn : A.coeff 0 ≠ 0) (hz : B.IsRoot 0) :
    B = A*X := by
  obtain ⟨Q,rfl⟩ := he
  have hm := hA.of_mul_monic_left hB
  rw [natDegree_mul hA.ne_zero hm.ne_zero] at hd
  rw [IsRoot.def,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left hn
  have hd' : Q.natDegree = 1 := by
    by_contra h
    exact hm.ne_zero (by rw [eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega),hq,map_zero])
  rw [hm.eq_X_add_C hd',hq,map_zero,add_zero]

theorem bounded_cubic (h : Reverse K t u P) (hb : Box p (p*P.natDegree) P)
    (hp : 0 < p) (hw : Place.Base K w) (ht : 1 < w t) (hu : w u ≤ 1) (hd : P.natDegree ≤ 3)
    {A : K[X]} (hA : A.Monic) (ha : A.natDegree = 2) (hn : A.coeff 0 ≠ 0)
    (he : A ∣ roof p (p*P.natDegree) P) :
    P.natDegree = 3 ∧ (P.coeff 1).natDegree = 2*p ∧ (P.coeff 2).natDegree ≤ p := by
  obtain ⟨hm,hdeg⟩ := roof_monic p h.monic
  have hh := hb.zero_top hw ht (isAlgebraic_zero (R := K)) (u := u)
    (by rw [zero_mul,sub_zero]; exact hu.trans_lt (one_lt_pow₀ ht hp.ne'))
    (by rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  have hz : (roof p (p*P.natDegree) P).IsRoot 0 := by
    rw [IsRoot.def]
    apply (algebraMap K E).injective
    rw [← eval_map_apply,map_zero,eval_map_algebraMap]
    exact hh
  have eq := zero_extra hA hm he (by omega) hn hz
  rw [eq,natDegree_mul hA.ne_zero X_ne_zero,natDegree_X,ha] at hdeg
  have h₁ := roof_coeff p (p*P.natDegree) P 1
  rw [eq,coeff_mul_X,hdeg.symm,show p*(2+1)-p*1 = 2*p by omega] at h₁
  rw [h₁] at hn
  have hne : P.coeff 1 ≠ 0 := fun e => hn (by rw [e,coeff_zero])
  have hbound := hb 1 hne
  rw [hdeg.symm] at hbound
  refine ⟨hdeg.symm,natDegree_eq_of_le_of_coeff_ne_zero (by omega) hn,?_⟩
  by_cases h₂ : P.coeff 2 = 0
  · simp [h₂]
  have := hb 2 h₂
  rw [hdeg.symm] at this
  omega

end StanleyM3.HFT.Low
end

end
