import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M05
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M09

noncomputable section

-- === StanleyM3.HFT.MixedPartners ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def Mixed (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) :=
  ∃ B N : K[X], B.Monic ∧ B.natDegree = j ∧ N.natDegree ≤ j ∧
    u * (u + aeval t B) = -aeval t N ∧ ((rem j B N).natDegree = 0 → rem j B N = 0)

theorem of_plain (hm : B.Monic) (hd : B.natDegree = j) (he : aeval t B = -u) :
    Mixed K u t j :=
  ⟨B,0,hm,hd,by simp,by rw [he]; simp,fun _ => by simp [rem]⟩

theorem of_linear {a : K} (ha : a ≠ 0) (hd : N.natDegree ≤ j)
    (hc : N.coeff j = a) (he : aeval t N = -(algebraMap K E a * u)) :
    Mixed K u t j := by
  have h := natDegree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne ha)
  have hg : (C a⁻¹*N).natDegree = j := by rw [natDegree_C_mul (inv_ne_zero ha),h]
  apply of_plain _ hg
  · rw [map_mul,aeval_C,map_inv₀,he,mul_neg,inv_mul_cancel_left₀
      ((map_ne_zero_iff _ (algebraMap K E).injective).mpr ha)]
  rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,leadingCoeff,h,hc,inv_mul_cancel₀ ha]

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

def constant (π : R →+* E) (j : ℕ) (x : RTree) :=
  π (translated (2*j) j x) + π (theta j x)*π (p j)

theorem plain_form (π : R →+* E) (ho : x.order = 2*j) (hs : Short j x) (hm : Missing j x) :
    (partA π j x).map (algebraMap (lower π (j-1)) E) + C (constant π j x) = x.D.map π := by
  have := x.order_pos
  rw [partA,coord_back π (low_A _ _),missing_form hs (by omega) (by omega) hm,ho]
  simp only [constant,map_add,map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  ring

theorem theta_low (π : R →+* E) (hs : Short j x) (hm : Missing j x) :
    algebraMap (lower π (j-1)) E (coord π (j-1) (theta j x)) = π (theta j x) := by
  rw [coord_apply,theta,cut_coeff (short_missing hs hm)]

theorem plain_high (π : R →+* E) (hj : 0 < j) (hs : Short j x) (hm : Missing j x) :
    (partA π j x).coeff j = coord π (j-1) (theta j x) := by
  rw [partA,High.A,coeff_map,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hj.ne',add_zero]
  change coord _ _ (cut (j-1) _) = _
  rw [cut_coeff (short_missing hs hm)]
  rfl

variable [IsAlgClosed E]
theorem plain_pair (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : Missing j x) (g : Missing j y) (hne : x ≠ y)
    (htr : Transcendental (lower π (j-1)) t)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  let a := coord π (j-1) (theta j y) - coord π (j-1) (theta j x)
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hs' := short_of_max d.toSizes hy ho' le_rfl
  have e : y.D.map π - x.D.map π = (partA π j y-partA π j x).map (algebraMap (lower π (j-1)) E)
      + C (algebraMap (lower π (j-1)) E a * π (p j)) := by
    unfold a
    rw [← plain_form π ho hs h,← plain_form π ho' hs' g,constant,constant,
      translated_same ho ho' (common d x hx ho y hy ho'),map_sub,theta_low π hs' g,theta_low π hs h]
    simp only [Polynomial.map_sub,map_mul,map_add,map_sub]; ring
  have he := congrArg (Polynomial.eval t) e
  rw [eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self,eval_add,eval_C,eval_map_algebraMap] at he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,add_zero] at he
    have he' := transcendental_iff_injective.mp htr (he.symm.trans (map_zero _).symm)
    rw [he',Polynomial.map_zero,hz,map_zero,zero_mul,map_zero,zero_add] at e
    exact hne (same_D d.ind d.lt ho ho' hs hs' (sub_eq_zero.mp e).symm)
  apply of_linear ha (num_bound d hx hy ho ho') _ (eq_neg_of_add_eq_zero_left he.symm)
  rw [coeff_sub,plain_high π d.pos hs' g,plain_high π d.pos hs h]

theorem mixed_pair (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : Missing j x) (g : WithChild j y Y W)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hs' := short_of_max d.toSizes hy ho' le_rfl
  let B := slope π j y W-C (coord π (j-1) (theta j x))
  let N := partA π j y-partA π j x
  have hB := bisect_shape π g ho'
  have hm : B.Monic := by
    unfold B
    rw [Monic.def,leadingCoeff_sub_of_degree_lt
      (degree_lt_degree (by rw [natDegree_C,hB.db]; exact d.pos)),hB.mb.leadingCoeff]
  have hd : B.natDegree = j := by unfold B; rw [natDegree_sub_C,hB.db]
  have e : y.D.map π - x.D.map π = mix (π (p j)) B N := by
    unfold B N
    rw [← plain_form π ho hs h,← bisect_curve π g ho' hs',constant,
      translated_same ho ho' (common d x hx ho y hy ho'),curve,mix,
      Polynomial.map_sub,Polynomial.map_C,theta_low π hs h]
    simp only [Polynomial.map_sub,map_mul,map_add,map_pow]; ring
  have hv := congrArg (Polynomial.eval t) e
  rw [eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self,mix,eval_add,eval_mul,eval_add,
    eval_C,eval_map_algebraMap,eval_map_algebraMap] at hv
  refine ⟨B,N,hm,hd,num_bound d hx hy ho ho',eq_neg_of_add_eq_zero_left hv.symm,
    no_constant (independent_variable d.ind d.pos d.lt) d.pos hm hd ?_⟩
  rw [← e,Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]

theorem mixed_all (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x)
    (htr : Transcendental (lower π (j-1)) t) (ht : (x.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨ho',_⟩|h'
  · rcases shape y j with g|⟨Y,W,g⟩
    · exact plain_pair d hx hy ho ho' h g hne htr ht ht'
    exact mixed_pair d hx hy ho ho' h g ht ht'
  have hy' := (small_match d.lt h' htr ht').1
  exact of_plain ((monic_A j y).map _) (by rw [(monic_A j y).natDegree_map,deg_A,hy'])
    (whole_root hy' ht')

end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.MixedDirections ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem adjacent [CharZero K] (hc : Cyclotomic K) (hw : Place.Base K w)
    (hj : 0 < j) (hu : Transcendental K u) (hs : 1 < w s)
    (hz : IsPrimitiveRoot z (2*j)) (ht : w (z*s-t) < w s)
    (h₁ : Mixed K u s j) (h₂ : Mixed K u t j) : False := by
  obtain ⟨B,N,hm,hd,hn,he,hr⟩ := h₁
  obtain ⟨B',N',hm',hd',hn',he',hr'⟩ := h₂
  have hp : 0 < 2*j := by omega
  have hv : w (z*s) = w s := by rw [map_mul,power_unit hp hz.pow_eq_one,one_mul]
  have hl : 1 < w t := hs.trans_eq (hv.symm.trans
    (near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq hv.symm))).symm)
  rcases lt_or_ge 1 (w u) with h|h
  · have ha := top_phase hw hs h hm hd hn he
    have hb := top_phase hw hl h hm' hd' hn' he'
    have hh := (ha.compare hw hs hp hz.pow_eq_one ht hb).2
    rw [div_one,map_one] at hh
    have := Nat.le_of_dvd hj (hz.dvd_of_pow_eq_one j hh)
    omega
  obtain ⟨_,_,_,hi,hi',ha⟩ := bounded_phase hw hs hj hu h hm hd hn he hr
  obtain ⟨_,_,_,hn,_,hb⟩ := bounded_phase hw hl hj hu h hm' hd' hn' he' hr'
  exact short_phase hc hw hs hj hz ht ha hb hi hi' hn

theorem mixed_constant [CharZero K] [CharZero E] [IsAlgClosed E]
    (hc : Cyclotomic K) (hj : 0 < j) (hu : Transcendental K u)
    (hm : A.Monic) (hd : A.natDegree = 2*j)
    (all : ∀ t, Transcendental K t → (A.map (algebraMap K E) + C v).IsRoot t →
      Mixed K u t j) : IsAlgebraic K v := by
  by_contra hn
  have h : Shape A (X^j) j j :=
    ⟨hj,hj,hm,monic_X_pow _,by rw [hd,two_mul],natDegree_X_pow _⟩
  have e : curve A (X^j) (0 : E) v = A.map (algebraMap K E)+C v := by simp [curve]
  have ht (t : E) (h₁ : (curve A (X^j) 0 v).IsRoot t) : Transcendental K t := by
    intro ha
    apply hn
    rw [root_equation h₁,zero_mul,add_zero]
    exact (algebraic_eval ha A).neg
  have hp : (curve A (X^j) (0:E) v).degree ≠ 0 := by
    rw [degree_eq_natDegree (h.monic _ _).1.ne_zero,(h.monic _ _).2]
    exact_mod_cast (show j+j ≠ 0 by omega)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨W,hw,hl⟩ := infinity (ht s hs)
  let : NeZero (2*j) := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (2*j)
  obtain ⟨t,h₁,h₂⟩ := direction hw h hl (by rw [map_zero]; exact pow_pos (zero_lt_one.trans hl) j)
    hs (z := z) (by rw [← two_mul,hz.pow_eq_one])
  exact adjacent hc hw hj hu hl hz h₂ (all _ (ht s hs) (e ▸ hs)) (all _ (ht t h₁) (e ▸ h₁))

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem missing_algebraic [IsAlgClosed E] (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x) :
    IsAlgebraic (lower π (j-1)) (constant π j x) := by
  apply mixed_constant (lower_cyclotomic d.ind ((Nat.sub_le _ _).trans_lt d.lt))
    d.pos (independent_variable d.ind d.pos d.lt) ((monic_A j x).map (coord π (j-1)))
    (by rw [(monic_A j x).natDegree_map,deg_A,ho])
  intro t ht he
  have eq := plain_form π ho (short_of_max d.toSizes hx ho le_rfl) h
  exact mixed_all d hx ho h ht (eq ▸ he)
end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.MixedExclusion ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem exclude_whole (hw : Place.Base K w) (hs : Shape A B j j) (hl : 1 < w t)
    (hv : w v ≤ w u) (ht : (curve A B u (v+u^2)).IsRoot t)
    (hm : P.Monic) (hd : P.natDegree = j) (he : aeval t P = -u) : False := by
  have hu : w u = w t^j := by
    have hh := hw.large hl hm.ne_zero
    rwa [he,w.map_neg,hd] at hh
  have hb : w (u+aeval t B) < w t^j := by
    rw [show u+aeval t B = aeval t (B-P) by rw [map_sub,he]; ring]
    by_cases hn : B-P = 0
    · rw [hn,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hl) _
    rw [hw.large hl hn]
    exact pow_lt_pow_right₀ hl (den_bound hs.mb hm hs.db hd hs.hj)
  have ha : aeval t A = -(u*(u+aeval t B)+v) := by
    rw [IsRoot.def,curve_eval] at ht
    linear_combination ht
  have h₀ := hw.large hl hs.ma.ne_zero
  rw [ha,w.map_neg,hs.da] at h₀
  apply h₀.not_lt
  apply (w.map_add _ _).trans_lt
  rw [map_mul,hu]
  apply max_lt
  · rw [pow_add]
    exact mul_lt_mul_of_pos_left hb (pow_pos (zero_lt_one.trans hl) _)
  rw [hu] at hv
  exact hv.trans_lt (pow_lt_pow_right₀ hl (Nat.lt_add_of_pos_right hs.hj))

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

theorem plain_no_root (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x)
    (hw : Place.Base (lower π (j-1)) w) (hl : 1 < w t) (ht : (x.D.map π).IsRoot t) : False := by
  have hh := trivial_alg hw (missing_algebraic d hx ho h)
  rw [← plain_form π ho (short_of_max d.toSizes hx ho le_rfl) h,IsRoot.def,eval_add,
    eval_map_algebraMap,eval_C] at ht
  rw [eq_neg_of_add_eq_zero_right ht,w.map_neg,partA,
    hw.large hl ((monic_A j x).map (coord π (j-1))).ne_zero,
    (monic_A j x).natDegree_map,deg_A] at hh
  exact hh.not_gt (one_lt_pow₀ hl x.order_pos.ne')

theorem coexist (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : WithChild j x Z V)
    (hy : y ∈ l+m) (ho' : y.order = 2*j) (g : Missing j y) : False := by
  obtain ⟨W,t,hw,hu,hl,ht,htr⟩ := half_large d hx ho h
  have hv : W.valuation (π (translated (2*j) j x)) ≤ W.valuation (π (p j)) := by
    have ha := trivial_alg hw (missing_algebraic d hy ho' g)
    have hθ := hw (coord π (j-1) (theta j y))
    rw [theta_low π (short_of_max d.toSizes hy ho' le_rfl) g] at hθ
    rw [translated_same ho' ho (common d y hy ho' x hx ho),
      show π (translated (2*j) j y) = constant π j y - π (theta j y)*π (p j) by
        rw [constant,add_sub_cancel_right]]
    exact W.valuation.map_sub_le (ha.trans hu.le)
      (by rw [map_mul]; exact mul_le_of_le_one_left zero_le hθ)
  have ht₁ := ht
  rw [← bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)] at ht₁
  have hs := bisect_shape π h ho
  obtain ⟨b,hb,hne,hb'⟩ := root_partner d hx ht
  rcases d.split b hb with ⟨hs',_⟩|he
  · rcases shape b j with hm|⟨Y,U,hg⟩
    · exact plain_no_root d hb hs' hm hw hl hb'
    apply match_too_small hw hs ht₁ hl _
      (balanced_match d hx hb ho hs' h hg hne ht hb') (slope_gap d hx hb ho hs' h hg hne).1
    apply (W.valuation.map_add _ _).trans
    rw [map_pow]
    exact max_le (hv.trans (by rw [sq]; exact le_mul_of_one_le_right zero_le hu.le)) le_rfl
  have he' := (small_match d.lt he htr hb').1
  exact exclude_whole hw hs hl hv ht₁ ((monic_A j b).map _)
    (by rw [(monic_A j b).natDegree_map,deg_A,he']) (whole_root he' hb')

theorem with_plain (d : Data π (2*j) j l m)
    (ha : Attained (2*j) j l m)
    (hy : y ∈ l+m) (ho : y.order = 2*j) (g : Missing j y) : False := by
  have plain (b : RTree) (hb : b ∈ l+m) (he : b.order = 2*j) : Missing j b := by
    rcases shape b j with h|⟨Z,V,h⟩
    · exact h
    exact (coexist d hb he h hy ho g).elim
  obtain ⟨x,hx,he⟩ := ha
  rcases he with h|⟨h,Z,hz,he⟩
  · obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
    have hp : (x.D.map π).degree ≠ 0 := by
      rw [degree_eq_natDegree (x.D_monic.map π).ne_zero,x.D_monic.natDegree_map,D_degree]
      exact_mod_cast x.order_pos.ne'
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hp
    have hl : 1 < W.valuation t := by
      by_contra! hn
      have hh := hw.small hn (partA π j x)
      rw [whole_root h ht,W.valuation.map_neg] at hh
      exact hu.not_ge hh
    obtain ⟨b,hb,hne,hb'⟩ := root_partner d hx ht
    rcases d.split b hb with ⟨hs,_⟩|hs
    · exact plain_no_root d hb hs (plain b hb hs) hw hl hb'
    exact hne (smaller_unique d.ind d.lt h.le hs ht hb')
  exact plain x hx h Z hz he

end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.Balanced ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem exclude [IsAlgClosed E] (d : Data π (2*j) j l m)
    (hn : ∀ x : RTree, x.order = 2*j → π x.U ≠ 0)
    (ha : Attained (2*j) j l m) (occ : ∃ x ∈ l+m, x.order = 2*j) : False := by
  have hall : Every j l m := by
    intro x hx ho
    rcases shape x j with h|h
    · exact (with_plain d ha hx ho h).elim
    exact h
  obtain ⟨x,hx,ho⟩ := occ
  exact all_balanced d hall hx ho (all_no_line d hall hx ho (hn x ho))

end StanleyM3.HFT.Half

namespace StanleyM3.HFT
open Unused High
/-- Both kinds of maximal trees and all mixed matches at equality. -/
theorem balanced {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : 2*j = r) (ha : Attained r j s t) : False := by
  subst r
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f (2*j)) (AlgebraicClosure (Kf f (2*j)))
  have d := from_bags hf b hs φ φ.injective
  exact Half.exclude d (fun y hy => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha b.occurs
end StanleyM3.HFT
end

-- === StanleyM3.HFT.Remaining ===
section
namespace StanleyM3.HFT
open RTree High Unused

/-- The secondary index is a maximum, hence is attained. -/
theorem secondary_index {f : R} {r : ℕ} {s t : Multiset RTree}
    (b : Bags f r s t) (hr : 1 < r) :
    ∃ j, Sizes r j s t ∧ Attained r j s t := by
  classical
  obtain ⟨x,hx,ho⟩ := b.occurs
  have hn : x.children ≠ 0 := by
    intro he
    have h := order_node x.children
    rw [node_children,he,total_zero,ho] at h
    omega
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hn
  let F := fun i => Attained r i s t
  let j := Nat.findGreatest F (r-1)
  have ha : F z.order := ⟨x,hx,Or.inr ⟨ho,z,hz,rfl⟩⟩
  have hl : z.order ≤ r-1 := Nat.le_sub_one_of_lt ((child_lt hz).trans_eq ho)
  have hj : z.order ≤ j := Nat.le_findGreatest hl ha
  have hu : j ≤ r-1 := Nat.findGreatest_le _
  refine ⟨j,⟨z.order_pos.trans_le hj,by omega,?_⟩,Nat.findGreatest_spec hl ha⟩
  intro y hy
  rcases (b.bound y hy).eq_or_lt with h|h
  · refine Or.inl ⟨h,?_⟩
    intro w hw
    exact Nat.le_findGreatest (Nat.le_sub_one_of_lt ((child_lt hw).trans_eq h))
      (show F w.order from ⟨y,hy,Or.inr ⟨h,w,hw,rfl⟩⟩)
  exact Or.inr (Nat.le_findGreatest (Nat.le_sub_one_of_lt h)
    (show F y.order from ⟨y,hy,Or.inl rfl⟩))

/-- Phase I interface. Any failure of HFT yields precisely the remaining
range of §3, without assuming an index, an extremal pair, or any bags. -/
theorem remaining {f : R} {r : ℕ} (hf : Factor f r) {x y : RTree}
    (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P - y.P)
    (fail : ∀ z : RTree, z.order = r → ¬ Associated f z.U) :
    4 < r ∧ ∃ (j : ℕ) (s t : Multiset RTree), Bags f r s t ∧
      Sizes r j s t ∧ Attained r j s t ∧ 2*j < r := by
  obtain ⟨s,t,hb⟩ := bags hf hne he hd fail
  have hr := lt_of_not_ge fun h => small hf h hb
  obtain ⟨j,hs,ha⟩ := secondary_index hb (by omega)
  refine ⟨hr,j,s,t,hb,hs,ha,?_⟩
  rcases lt_trichotomy (2*j) r with h|h|h
  · exact h
  · exact (balanced hf hb hs h ha).elim
  exact (noquad hf hb hs h ha).elim

end StanleyM3.HFT
end

-- === StanleyM3.HFT.LatticeFace ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

def wt (p q : ℕ) (i : ℕ × ℕ) := p*i.1+q*i.2
def step (p : ℕ) (m i : ℕ × ℕ) := (m.2-i.2)/p

theorem lattice (hp : 0 < p) (_hq : 0 < q) (hco : p.Coprime q)
    {m i : ℕ × ℕ} (he : wt p q m = wt p q i) (hi : i.2 ≤ m.2) :
    m.2 = i.2+p*step p m i ∧ i.1 = m.1+q*step p m i := by
  unfold wt at he
  have hh : q*(m.2-i.2) = p*(i.1-m.1) := by rw [Nat.mul_sub,Nat.mul_sub]; omega
  have hd := hco.dvd_of_dvd_mul_left (show p ∣ q*(m.2-i.2) by rw [hh]; exact dvd_mul_right _ _)
  have e : p*step p m i = m.2-i.2 := Nat.mul_div_cancel' hd
  refine ⟨by omega,?_⟩
  have he' : p*(q*step p m i) = p*(i.1-m.1) := by rw [mul_left_comm,e,hh]
  have hl : m.1 ≤ i.1 := by
    have := Nat.mul_le_mul_left q hi
    exact Nat.le_of_mul_le_mul_left (by omega) hp
  have := Nat.mul_left_cancel hp he'
  omega

theorem face_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hne : s.Nonempty) (hb : ∀ i ∈ s, i.1 ≤ k ∧ 1 ≤ i.2 ∧ i.2 ≤ j)
    (hn : ∀ i ∈ s, c i ≠ 0) (hw : ∀ i ∈ s, wt p q i = d)
    (ha : a ≠ 0) (he : ∑ i ∈ s, algebraMap K E (c i) * a^i.2 = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  classical
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s Prod.snd hne
  have h (i) (hi : i ∈ s) :=
    lattice hp hq hco ((hw m hm).trans (hw i hi).symm) (hmax i hi)
  let f : K[X] := ∑ i ∈ s, C (c i) * X ^ step p m i
  have hf : f ≠ 0 := by
    have hc : f.coeff 0 = c m := by
      unfold f
      rw [finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
      · simp [step]
      intro i hi hm'
      have hs : step p m i ≠ 0 := by
        intro hz
        have e := h i hi
        rw [hz,mul_zero,mul_zero,add_zero,add_zero] at e
        exact hm' (Prod.ext e.2 e.1.symm)
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]
    intro hz
    rw [hz,coeff_zero] at hc
    exact hn _ hm hc.symm
  have hl : f.natDegree ≤ min (k/q) ((j-1)/p) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow,le_min_iff,Nat.le_div_iff_mul_le hq,Nat.le_div_iff_mul_le hp,
      Nat.mul_comm _ q,Nat.mul_comm _ p]
    have := h i hi
    have := hb m hm
    have := hb i hi
    omega
  have hv : aeval (a^p)⁻¹ f = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m.2 ha)
    rw [mul_zero,← he]
    unfold f
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul,aeval_C,map_pow,aeval_X,inv_pow,← pow_mul]
    conv_lhs => arg 1; rw [(h i hi).1,pow_add]
    field_simp
  exact (natDegree_le_of_dvd (minpoly.dvd K _ hv) hf).trans hl
end StanleyM3.HFT.WeightFace
end

-- === StanleyM3.HFT.WeightedSum ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem initial_term (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (hn : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (i : ℕ × ℕ) (c : K) (b : E) (hb : w b < w y^(q*i.2)) :
    w (algebraMap K E c * (y^p)^i.1 * (t^i.2 + b) -
      algebraMap K E c * a^i.2 * y^(wt p q i)) < w y^(wt p q i) := by
  have he : w (a*y^q) = w y^q := by rw [map_mul,unit_alg hw ha hn,map_pow,one_mul]
  have hh := near_pow (ht.trans_eq he.symm) i.2
  rw [he,← pow_mul] at hh
  have hv : w (t^i.2+b-(a*y^q)^i.2) < w y^(q*i.2) := by
    rw [add_sub_right_comm]
    exact (w.map_add _ _).trans_lt (max_lt hh hb)
  rw [show algebraMap K E c*a^i.2*y^(wt p q i) =
       algebraMap K E c*(y^p)^i.1*(a*y^q)^i.2 by
         rw [wt,pow_add,pow_mul,pow_mul,mul_pow]; ring,← mul_sub,map_mul,map_mul,map_pow,map_pow,
    ← pow_mul,wt,pow_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le (hw c)) zero_le)
  exact mul_lt_mul_of_pos_left hv (pow_pos (zero_lt_one.trans hy) _)

theorem initial_sum (hw : Place.Base K w) (hy : 1 < w y) (ha : IsAlgebraic K a)
    (hs : ∀ i ∈ s, wt p q i ≤ d) (F : ℕ × ℕ → E)
    (ht : ∀ i ∈ s, w (F i - algebraMap K E (c i) * a^i.2 * y^(wt p q i)) < w y^(wt p q i))
    (hz : ∑ i ∈ s, F i = 0) :
    ∑ i ∈ s with wt p q i = d, algebraMap K E (c i) * a^i.2 = 0 := by
  let b := fun i => algebraMap K E (c i) * a^i.2
  have hal (i) : IsAlgebraic K (b i) := (isAlgebraic_algebraMap _).mul (ha.pow _)
  have hl (i) (hi : i ∈ s) :
      w (F i - (if wt p q i = d then b i else 0) * y^d) < w y^d := by
    rcases (hs i hi).eq_or_lt with e|e
    · rw [ite_eq_left e,← e]
      exact ht i hi
    rw [ite_eq_right e.ne,zero_mul,sub_zero]
    have hm : w (b i * y^(wt p q i)) < w y ^ d := by
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (trivial_alg hw (hal _))).trans_lt (pow_lt_pow_right₀ hy e)
    rw [← sub_add_cancel (F i) (b i * y^(wt p q i))]
    exact (w.map_add _ _).trans_lt (max_lt ((ht i hi).trans (pow_lt_pow_right₀ hy e)) hm)
  have h := w.map_sum_lt (pow_pos (zero_lt_one.trans hy) d).ne' hl
  rw [Finset.sum_sub_distrib,hz,zero_sub,w.map_neg,← Finset.sum_mul,map_mul,map_pow] at h
  rw [Finset.sum_filter]
  change ∑ i ∈ s, (if wt p q i = d then b i else 0) = 0
  by_contra hn
  have ha' : IsAlgebraic K (∑ i ∈ s, if wt p q i = d then b i else 0) := by
    rw [← mem_algebraicClosure_iff]
    apply sum_mem
    intro i _
    split
    · exact mem_algebraicClosure_iff.mpr (hal _)
    exact zero_mem _
  rw [unit_alg hw ha' hn,one_mul] at h
  exact lt_irrefl _ h

theorem weighted_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hne : s.Nonempty) (hb : ∀ i ∈ s, i.1 ≤ k ∧ 1 ≤ i.2 ∧ i.2 ≤ j)
    (hn : ∀ i ∈ s, c i ≠ 0) (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (f : ℕ → E) (hf : ∀ b, 1 ≤ b → b ≤ j → w (f b) < w y^(q*b))
    (he : ∑ i ∈ s, algebraMap K E (c i) * (y^p)^i.1 * (t^i.2+f i.2) = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (wt p q) hne
  have rel := initial_sum hw hy ha hmax _
    (fun i hi => initial_term (p := p) hw hy ha ha' ht i (c i) (f i.2)
      (hf _ (hb i hi).2.1 (hb i hi).2.2)) he
  exact face_degree (s := s.filter (fun i => wt p q i = wt p q m)) (d := wt p q m) (c := c) hp hq hco ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
    (fun _ hi => hb _ (Finset.mem_filter.mp hi).1) (fun _ hi => hn _ (Finset.mem_filter.mp hi).1)
    (fun _ hi => (Finset.mem_filter.mp hi).2) ha' rel
end StanleyM3.HFT.WeightFace
end

-- === StanleyM3.HFT.ChildDegrees ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

def Width (K : Type) [Field K] [Algebra K E] (u : E) (k : ℕ) (P : E[X]) :=
  ∀ i, ∃ f : K[X], f.natDegree ≤ k ∧ aeval u f = P.coeff i

variable {P Q : E[X]} {h : ℕ}

theorem width_map (P : K[X]) (u : E) : Width K u 0 (P.map (algebraMap K E)) := by
  intro i
  exact ⟨C (P.coeff i),by simp,by rw [coeff_map,aeval_C]⟩

theorem Width.sub (a : Width K u k P) (b : Width K u k Q) : Width K u k (P-Q) := by
  intro i
  obtain ⟨f,hf,ef⟩ := a i
  obtain ⟨g,hg,eg⟩ := b i
  exact ⟨f-g,(natDegree_sub_le _ _).trans (max_le hf hg),by rw [coeff_sub,map_sub,ef,eg]⟩

theorem Width.mul (a : Width K u k P) (b : Width K u h Q) : Width K u (k+h) (P*Q) := by
  choose f hf ef using a
  choose g hg eg using b
  intro i
  refine ⟨∑ x ∈ Finset.antidiagonal i, f x.1 * g x.2,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hf _) (hg _))
  rw [coeff_mul,map_sum]
  simp only [map_mul,ef,eg]

open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

def count (j : ℕ) (l : Multiset RTree) :=
  (l.map (fun x => if x.order = j then 1 else 0 : RTree → ℕ)).sum

theorem width_child (π : R →+* E) (hz : Z.order ≤ j) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) (if Z.order = j then 1 else 0) (Z.D.map π) := by
  split
  next ho =>
    rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,← coord_back π (low_A j Z)]
    intro i
    let f := partA π j Z
    refine ⟨C (f.coeff i) + (if i = 0 then X else 0), ?_,?_⟩
    · apply (natDegree_add_le _ _).trans
      split <;> simp
    rw [map_add,aeval_C,coeff_add,coeff_C,coeff_map]
    split <;> simp [f,partA]
  next h =>
    have hl : LowPoly j Z.D := cut_tree (by omega : Z.order ≤ j-1)
    rw [← coord_back π hl]
    exact width_map _ _

theorem width_forest (π : R →+* E) (hl : ∀ Z ∈ l, Z.order ≤ j) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) (count j l) ((l.map D).prod.map π) := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [count,Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero,Polynomial.map_one]
    simpa only [Polynomial.map_one] using width_map (1 : (lower π (j-1))[X]) (π (StanleyM3.p j))
  | cons x l ih =>
    have hh := (width_child π (hl _ (Multiset.mem_cons_self ..))).mul
      (ih (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy)))
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    simpa only [count,Multiset.map_cons,Multiset.sum_cons] using hh

theorem width_core (π : R →+* E) (hs : Short j X₀) (hk : count j X₀.children = k) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) k (X₀.L.map π) := by
  have he := (width_map (X : (lower π (j-1))[X]) (π (StanleyM3.p j))).mul (width_forest π hs)
  rw [Polynomial.map_X,zero_add,hk] at he
  rw [L_eq,Polynomial.map_mul,Polynomial.map_X]
  exact he
end StanleyM3.HFT.WeightFace
end

-- === StanleyM3.HFT.FaceRelation ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem relation_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (f : ℕ → E) (hf : ∀ b, 1 ≤ b → b ≤ j → w (f b) < w y^(q*b))
    {P : E[X]} (h0 : P.coeff 0 = 0) (hne : P ≠ 0) (hd : P.natDegree ≤ j)
    (hwidth : Width K (y^p) k P)
    (he : ∑ b ∈ Finset.Ico 1 (j+1), P.coeff b * (t^b+f b) = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  classical
  choose F hdF hF using hwidth
  let S := Finset.range (k+1) ×ˢ Finset.Ico 1 (j+1)
  let c := fun i : ℕ × ℕ => (F i.2).coeff i.1
  let s := S.filter (fun i => c i ≠ 0)
  have eq (b : ℕ) : ∑ i ∈ Finset.range (k+1),
      algebraMap K E ((F b).coeff i)*(y^p)^i = P.coeff b := by
    rw [← hF b,aeval_eq_sum_range' (Nat.lt_succ_of_le (hdF b))]
    simp only [Algebra.smul_def]
  have hs : s.Nonempty := by
    by_contra hem
    have hl : 0 < P.natDegree := by
      by_contra! h
      exact hne (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),h0,map_zero])
    apply leadingCoeff_ne_zero.mpr hne
    rw [leadingCoeff,← eq]
    apply Finset.sum_eq_zero
    intro i hi
    have : c (i,P.natDegree) = 0 := by
      by_contra bad
      exact hem ⟨(i,P.natDegree),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hi,Finset.mem_Ico.mpr ⟨hl,Nat.lt_succ_of_le hd⟩⟩,bad⟩⟩
    change (F P.natDegree).coeff i = 0 at this
    rw [this,map_zero,zero_mul]
  refine weighted_degree (c := c) hp hq hco hs ?_
    (fun _ hi => (Finset.mem_filter.mp hi).2) hw hy ha ha' ht f hf ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h₁),(Finset.mem_Ico.mp h₂).1,
      Nat.le_of_lt_succ (Finset.mem_Ico.mp h₂).2⟩
  rw [Finset.sum_subset (show s ⊆ S from Finset.filter_subset ..) ?_]
  · rw [Finset.sum_product,Finset.sum_comm]
    simp only [c,← Finset.sum_mul,eq]
    exact he
  intro i hi hn
  have : c i = 0 := by
    by_contra hc
    exact hn (Finset.mem_filter.mpr ⟨hi,hc⟩)
  rw [this,map_zero,zero_mul,zero_mul]
open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

omit [CharZero E] in
theorem difference_relation (ho : X₀.order = r) (ho' : X₁.order = r) (hj : j ≤ r)
    (h₀ : (X₀.D.map π).IsRoot t) (h₁ : (X₁.D.map π).IsRoot t)
    {P : E[X]} (e : P = X₀.L.map π - X₁.L.map π) (h0 : P.coeff 0 = 0) (hd : P.natDegree ≤ j) :
    ∑ b ∈ Finset.Ico 1 (j+1), P.coeff b * (t^b+π (StanleyM3.p b)) = 0 := by
  let c := π X₀.U - π X₁.U
  have ef : P + C c = X₀.D.map π - X₁.D.map π := by
    rw [e,D_eq,D_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_add,Polynomial.map_C]
    unfold c
    rw [map_sub]
    ring
  have hd' : (P+C c).natDegree ≤ j := by rwa [natDegree_add_C]
  have hl : Eliminate.L j (π ∘ StanleyM3.p) (P+C c) = 0 := by
    rw [Eliminate.L_cut hd',← Eliminate.L_cut (hd'.trans hj),ef,Eliminate.L_sub,
      Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
  rw [Eliminate.L_add,Eliminate.L_C,Eliminate.L,h0,sub_zero,add_neg_eq_zero] at hl
  have he : (P+C c).eval t = 0 := by
    rw [ef,eval_sub,IsRoot.def.mp h₀,IsRoot.def.mp h₁,sub_self]
  rw [eval_add,eval_C,eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),h0,zero_mul,zero_add,← hl] at he
  simp only [mul_add,Finset.sum_add_distrib]
  simpa only [Function.comp_apply,mul_comm] using he

variable [IsAlgClosed E]

theorem upper_of_partner (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    (ht : w (t-a*y^q) < w y^q) (h₀ : (X₀.D.map π).IsRoot t) :
    (minpoly (lower π (j-1)) ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  obtain ⟨X₁,hx',hne,h₁⟩ := root_partner d hx h₀
  obtain ⟨ho,hk⟩ := hmax _ hx
  obtain ⟨ho',hk'⟩ := hmax _ hx'
  have hsh := short_of_max d.toSizes hx ho le_rfl
  have hsh' := short_of_max d.toSizes hx' ho' le_rfl
  let P := X₀.L.map π - X₁.L.map π
  have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
  have hne' : P ≠ 0 := fun h => hne (core_inj (ho.trans ho'.symm)
    (low_equal d.ind d.lt (low_core hsh) (low_core hsh') (sub_eq_zero.mp h)))
  have hd : P.natDegree ≤ j := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    unfold P
    rw [coeff_sub,coeff_map,coeff_map,common d _ hx' ho' _ hx ho b hb,sub_self]
  have hwidth := (width_core π hsh hk).sub (width_core π hsh' hk')
  rw [hu] at hwidth
  refine relation_degree hp hq hco hw hy ha ha' ht (π ∘ StanleyM3.p) ?_ h0 hne' hd hwidth
    (difference_relation ho ho' d.lt.le h₀ h₁ rfl h0 hd)
  intro b hb hb'
  rcases hb'.eq_or_lt with rfl|h
  · rw [Function.comp_apply,hu,map_pow]
    exact pow_lt_pow_right₀ hy hs
  exact (hw ⟨_,Eliminate.lower_p π hb (by omega : b ≤ j-1)⟩).trans_lt
    (one_lt_pow₀ hy (Nat.mul_pos hq hb).ne')

end StanleyM3.HFT.WeightFace
end

-- === StanleyM3.HFT.BranchRoots ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem close_mul {b : E} (ht : 1 < w t)
    (ha : w (a-t^p) < w t^p) (hb : w (b-t^q) < w t^q) :
    w (a*b - t^(p+q)) < w t^(p+q) := by
  have he : w b = w t^q := (near_value (hb.trans_eq (map_pow w t _).symm)).trans (map_pow w t _)
  rw [pow_add,pow_add,show a*b-t^p*t^q = (a-t^p)*b+t^p*(b-t^q) by ring]
  apply (w.map_add _ _).trans_lt
  rw [map_mul,map_mul,map_pow,he]
  exact max_lt (mul_lt_mul_of_pos_right ha (pow_pos (zero_lt_one.trans ht) _))
    (mul_lt_mul_of_pos_left hb (pow_pos (zero_lt_one.trans ht) _))

theorem close_monic (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]} (hm : F.Monic)
    (hd : F.natDegree = d) :
    w ((F.map (algebraMap K E)).eval t-t^d) < w t^d := by
  have he := leading hw ht F
  rwa [hm.leadingCoeff,map_one,one_mul,hd,aeval_def,← eval_map] at he

open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

theorem close_child (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hz : Z.order ≤ j) :
    w ((Z.D.map π).eval t - t^Z.order) < w t^Z.order := by
  rcases hz.eq_or_lt with ho|ho
  · rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C, add_sub_right_comm,← coord_back π (low_A j Z)]
    apply (w.map_add _ _).trans_lt
    exact max_lt (close_monic hw ht ((monic_A j Z).map _)
      (((monic_A j Z).natDegree_map _).trans (deg_A j Z))) (by rwa [ho])
  have hl : LowPoly j Z.D := cut_tree (by omega : Z.order ≤ j-1)
  rw [← coord_back π hl]
  exact close_monic hw ht (Z.D_monic.map _) ((Z.D_monic.natDegree_map _).trans Z.D_degree)

theorem close_forest (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hl : ∀ Z ∈ l, Z.order ≤ j) :
    w (((l.map D).prod.map π).eval t-t^(total l)) < w t^(total l) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [total_cons,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul]
    exact close_mul ht (close_child hw ht hu (hl _ (Multiset.mem_cons_self ..)))
      (ih (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy)))

theorem close_core (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hx : Short j X₀) (ho : X₀.order = r) :
    w ((X₀.L.map π).eval t-t^r) < w t^r := by
  have he := order_node X₀.children
  rw [node_children,ho,add_comm] at he
  rw [he,L_eq,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]
  exact close_mul ht (by simpa using zero_lt_one.trans ht) (close_forest hw ht hu hx)

variable [IsAlgClosed E]

theorem root_from_lead (hsh : Short j X₀) (ho : X₀.order = r)
    (hq : 0 < q) (hs : p < q*j) (hw : Place.Base (lower π (j-1)) w)
    (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    {c₀ : E} (he : a^r = -c₀) (hb : w (π X₀.U - c₀*y^(q*r)) < w y^(q*r)) :
    ∃ t, (X₀.D.map π).IsRoot t ∧ w (t-a*y^q) < w y^q := by
  have hv : w (a*y^q) = w y^q := by rw [map_mul,unit_alg hw ha ha',map_pow,one_mul]
  have ht := (one_lt_pow₀ hy hq.ne').trans_eq hv.symm
  have hu' : w (π (StanleyM3.p j)) < w (a*y^q)^j := by
    rw [hu,map_pow,hv,← pow_mul]
    exact pow_lt_pow_right₀ hy hs
  have hl := close_core hw ht hu' hsh ho
  rw [hv,← pow_mul,mul_pow,he,← pow_mul,neg_mul] at hl
  have h : w ((X₀.D.map π).eval (a*y^q)) < (w y^q)^(X₀.D.map π).natDegree := by
    rw [X₀.D_monic.natDegree_map _,D_degree,ho,← pow_mul,D_eq,Polynomial.map_add,
      Polynomial.map_C,eval_add,eval_C]
    rw [show (X₀.L.map π).eval (a*y^q) + π X₀.U =
      ((X₀.L.map π).eval (a*y^q) - -(c₀*y^(q*r))) + (π X₀.U - c₀*y^(q*r)) by ring]
    exact (w.map_add _ _).trans_lt (max_lt hl hb)
  obtain ⟨t,ht',he'⟩ := near_root (X₀.D_monic.map π) h
  exact ⟨t,ht',by rwa [w.map_sub_swap]⟩

theorem upper_degree (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    {c₀ : E} (he : a^r = -c₀) (hb : w (π X₀.U - c₀*y^(q*r)) < w y^(q*r)) :
    (minpoly (lower π (j-1)) ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  have ho := (hmax _ hx).1
  obtain ⟨t,h₀,ht⟩ := root_from_lead (short_of_max d.toSizes hx ho le_rfl)
    ho hq hs hw hy hu ha ha' he hb
  exact upper_of_partner d hx hmax hp hq hco hs hw hy hu ha ha' ht h₀

end StanleyM3.HFT.WeightFace
end

-- === StanleyM3.HFT.DirectionsAtInfinity ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

variable {M D : ℕ}

/-- All roots of the direction equation in an algebraic closure, and
two witnesses from different full-degree conjugacy classes. -/
def RootDegrees (K : Type) [Field K] [Algebra K E] (c₀ : E) (M D : ℕ) :=
  (∀ x : E, 1 + c₀*x^M = 0 → (minpoly K x).natDegree ≤ D) ∧
    ∃ x y : E, 1 + c₀*x^M = 0 ∧ 1 + c₀*y^M = 0 ∧
      (minpoly K x).natDegree = D ∧ (minpoly K y).natDegree = D ∧
      minpoly K x ≠ minpoly K y

theorem power_classes [CharZero K] [IsAlgClosure K E] [CharZero E]
    (hc : Cyclotomic K) (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    {c₀ : E} (hn : c₀ ≠ 0)
    (hupper : ∀ a : E, a^r = -c₀ → (minpoly K ((a^p)⁻¹)).natDegree ≤ D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧ RootDegrees K c₀ M D := by
  let _ : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hr : 0 < r := by omega
  have hg := Nat.gcd_pos_of_pos_left p hr
  have hm : 0 < M := by
    rw [hM]
    exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r p)) hg
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c₀) hr
  have hbn : b ≠ 0 := by
    intro h
    rw [h,zero_pow hr.ne'] at hb
    exact (neg_ne_zero.mpr hn) hb.symm
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  let η := (ζ^p)⁻¹
  let z := (b^p)⁻¹
  have hη : IsPrimitiveRoot η M := by rw [hM]; exact (hζ.pow_div_gcd p hg.ne').inv
  have hz : z ≠ 0 := inv_ne_zero (pow_ne_zero _ hbn)
  have hu (i : ZMod M) : (minpoly K (Galois.val z η i)).natDegree ≤ D := by
    have he : (b*ζ^i.val)^r = -c₀ := by
      rw [mul_pow,hb,pow_right_comm ζ,hζ.pow_eq_one,one_pow,mul_one]
    have hh := hupper _ he
    rw [mul_pow,pow_right_comm ζ,mul_inv,← inv_pow (ζ^p)] at hh
    exact hh
  obtain ⟨i,hi⟩ := Galois.degree_orbit K hη hz (hc _ hm)
  have hh := hi.trans (Nat.mul_le_mul_left _ (hu i))
  have hφ : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D := by
    unfold Affine.loss at hh
    split at hh
    · exact Or.inr ⟨by assumption,hh⟩
    exact Or.inl (by simpa using hh)
  obtain ⟨hq',hr',hd⟩ := directions hp hq hj hk hM hD hφ
  obtain ⟨i₁,i₂,hi₁,hi₂,hne⟩ := two_classes K hd hη hz (hc _ hm) hu
  have hrz (i : ZMod M) : 1+c₀*(Galois.val z η i)^M = 0 := by
    rw [Galois.val,mul_pow,pow_right_comm η,hη.pow_eq_one,one_pow,mul_one]
    unfold z
    rw [inv_pow,← pow_mul,mul_comm p,← hr',hb,inv_neg,mul_neg,mul_inv_cancel₀ hn,add_neg_cancel]
  refine ⟨hq',hr',hd,?_,_,_,hrz i₁,hrz i₂,hi₁,hi₂,hne⟩
  intro x hx
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hp
  have he : a^r = -c₀ := by
    rw [hr',mul_comm,pow_mul,ha,inv_pow]
    have he' : -c₀ * x^M = 1 := by rw [neg_mul,eq_neg_of_add_eq_zero_right hx,neg_neg]
    exact (eq_inv_of_mul_eq_one_left he').symm
  simpa only [ha,inv_inv] using hupper _ he
open RTree

theorem count_bound (j : ℕ) (l : Multiset RTree) : count j l * j ≤ total l := by
  induction l using Multiset.induction_on with
  | empty => simp [count]
  | cons x l ih =>
    rw [total_cons]
    simp only [count,Multiset.map_cons,Multiset.sum_cons,add_mul] at ih ⊢
    split <;> simp_all
    omega

end StanleyM3.HFT.WeightFace

namespace StanleyM3.HFT
open WeightFace Branch
variable {E : Type} [Field E] [IsAlgClosed E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {p q r j k M D : ℕ} {y : E}
open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

/-- Lemma on possible directions. We specify a chosen place at infinity
by u = y^p, w(y) > 1 and the leading-term inequality for the constant
coefficient of D. The scale and common child count are inputs. -/
theorem directions_at_infinity (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hj : 2*j < r) (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    {c₀ : algebraicClosure (lower π (j-1)) E} (hn : c₀ ≠ 0)
    (hb : w (π X₀.U - (c₀ : E)*y^(q*r)) < w y^(q*r))
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p)) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧ RootDegrees (lower π (j-1)) c₀ M D := by
  obtain ⟨ho,hk⟩ := hmax _ hx
  have hkj : k*j < r := by
    have he := order_node X₀.children
    rw [node_children,ho] at he
    have hw' := count_bound j X₀.children
    rw [hk] at hw'
    omega
  let H := algebraicClosure (lower π (j-1)) E
  have hc := lower_cyclotomic d.ind ((Nat.sub_le j 1).trans_lt d.lt)
  refine power_classes hc hp hq hj hkj hM hD hn ?_
  intro a ha
  have han : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : r ≠ 0)] at ha
    exact (neg_ne_zero.mpr hn) ha.symm
  rw [← minpoly.algHom_eq H.val H.val.injective _,map_inv₀,map_pow,hD]
  have he : (H.val a)^r = -H.val c₀ := by rw [← map_pow,ha,map_neg]
  exact upper_degree d hx hmax hp hq hco hs hw hy hu (mem_algebraicClosure_iff.mp a.property)
    ((map_ne_zero_iff H.val H.val.injective).mpr han) he hb
end StanleyM3.HFT
end

-- === StanleyM3.HFT.ChildCount ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem linear_child (hz : z.order ≤ j) (he : i+j = z.order) :
    (lin z.D).coeff i = if z.order = j then 1 else 0 := by
  have e : z.order = j := by omega
  rw [ite_eq_left e,show i = 0 by omega,coeff_lin,D_eq,coeff_add,core_zero,zero_add,
    coeff_C_zero,linear_U]

theorem forest_count (hj : 0 < j) (hs : ∀ z ∈ s, z.order ≤ j)
    (hi : i+j = total s) :
    (lin (s.map D).prod).coeff i = (count j s : ℚ) := by
  induction s using Multiset.induction_on generalizing i with
  | empty => rw [total_zero] at hi; omega
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self ..)
    have hrest : ∀ w ∈ s, w.order ≤ j := fun _ hw => hs _ (Multiset.mem_cons_of_mem hw)
    rw [total_cons] at hi
    rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,aug_forest,coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',add_comm]
    simp only [count,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add]
    congr 1
    · split
      · rw [linear_child hz (by omega)]; split <;> simp
      · rw [ite_eq_right (by omega : z.order ≠ j),Nat.cast_zero]
    · split
      · exact ih hrest (by omega)
      · have h : count j s = 0 := by
          unfold count
          apply Multiset.sum_eq_zero
          intro a ha
          obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp ha
          have := order_le_total hw
          exact ite_eq_right (by omega)
        unfold count at h
        rw [h,Nat.cast_zero]

theorem child_count (hs : Short j x) (hj : 0 < j) (hi : j < x.order) :
    (lin x.L).coeff (x.order-j) = (count j x.children : ℚ) := by
  have he := order_node x.children
  rw [node_children] at he
  rw [L_eq,lin_mul,lin_X,zero_mul,add_zero,Polynomial.map_X,
    show x.order-j = (x.order-j-1)+1 by omega,coeff_X_mul]
  exact forest_count hj hs (by omega)

theorem common_count [IsAlgClosed E] (d : Data π r j l m) (h : 2*j < r)
    (hx : x ∈ l+m) (ho : x.order = r) (hy : y ∈ l+m) (ho' : y.order = r) :
    count j x.children = count j y.children := by
  have he := child_count (short_of_max d.toSizes hx ho le_rfl) d.pos (d.lt.trans_eq ho.symm)
  have hf := child_count (short_of_max d.toSizes hy ho' le_rfl) d.pos (d.lt.trans_eq ho'.symm)
  rw [ho,coeff_lin,common d y hy ho' x hx ho _ (by omega),← coeff_lin,← ho',hf] at he
  exact_mod_cast he.symm

theorem count_zero : count j s = 0 ↔ ∀ z ∈ s, z.order ≠ j := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons z s ih =>
    simp only [count,Multiset.map_cons,Multiset.sum_cons,Nat.add_eq_zero_iff] at ih ⊢
    by_cases h : z.order = j <;> simp [h,ih]


theorem child_factor (hz : z ∈ x.children) : X*z.D ∣ x.L := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  rw [L_eq,hs,Multiset.map_cons,Multiset.prod_cons,← mul_assoc]
  exact dvd_mul_right _ _

theorem separated (hxy : x ≠ y) (he : x.order = y.order)
    (ha : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (hz : z ∈ x.children) (ho : z.order = j) : z ∉ y.children := by
  intro hy
  have hne : x.L-y.L ≠ 0 := fun h => hxy (core_inj he (sub_eq_zero.mp h))
  have hn := natDegree_le_of_dvd (dvd_sub (child_factor hz) (child_factor hy)) hne
  rw [natDegree_mul X_ne_zero z.D_monic.ne_zero,natDegree_X,D_degree,ho] at hn
  have hd : (x.L-y.L).natDegree ≤ j := by
    exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [coeff_sub,ha i hi,sub_self])
  omega

omit [CharZero E] in
theorem child_not_root (hn : π x.U ≠ 0) (hz : z ∈ x.children)
    (hx : (x.D.map π).IsRoot t) (ht : (z.D.map π).IsRoot t) : False := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  rw [IsRoot.def,D_eq,L_eq,hs,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_C,eval_mul,
    eval_mul,IsRoot.def.mp ht,zero_mul,mul_zero,zero_add] at hx
  exact hn hx

omit [CharZero E] in
theorem root_exists [IsAlgClosed E] (π : R →+* E) (x : RTree) : ∃ t, (x.D.map π).IsRoot t := by
  apply IsAlgClosed.exists_root
  intro he
  have hd : (x.D.map π).natDegree = 0 := by rw [natDegree,he]; rfl
  rw [x.D_monic.natDegree_map,D_degree] at hd
  exact x.order_pos.ne' hd

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Absent ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem absent_candidate (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (hmy : Missing j y) (hne : y ≠ x)
    (hj : j < r) (hj0 : 0 < j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    ∃ N Q, Candidate j N Q ∧ difference r x y = C (p j)*Q-N := by
  have hq {w : RTree} (ha : Short j w) (hb : Missing j w) :
      LowPoly j (C (theta j w)) := by
    unfold LowPoly theta
    rw [Polynomial.map_C]
    exact congrArg C (cut_coeff (short_missing ha hb) _)
  have hc {w : RTree} (ha : Short j w) (hb : Missing j w) :
      (A j w).coeff j = theta j w := by
    rw [A,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hj0.ne',add_zero]
    exact cut_coeff (short_missing ha hb) _
  have ex := missing_form hs (hj.trans_eq hx.symm) hj0 hm
  have ey := missing_form hsy (hj.trans_eq hy.symm) hj0 hmy
  rw [hx] at ex
  rw [hy,translated_same hx hy ht] at ey
  refine ⟨A j x - A j y,C (theta j y) - C (theta j x),?_,?_⟩
  · apply constant_den ((low_A _ _).sub (low_A _ _))
      ((hq hsy hmy).sub (hq hs hm)) (num_le ht)
    · rw [← map_sub,natDegree_C]
    · rw [coeff_sub,hc hs hm,hc hsy hmy,← map_sub,leadingCoeff_C,neg_sub]
    · intro he hn
      have hD : y.D = x.D := by rw [ey,ex,sub_eq_zero.mp hn,sub_eq_zero.mp he]
      exact hne (barred_injective (congrArg (Polynomial.map barR) hD))
  rw [difference,ite_eq_left hy,ex,ey]
  ring

variable [IsAlgClosed E]

theorem absent_left (d : Data π r j l m) (hx : x ∈ l) (ho : x.order = r)
    (hall : ∀ y ∈ l+m, y.order = r → Missing j y) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  have hs : x ∈ l+m := Multiset.mem_add.mpr (.inl hx)
  have hxs := short_of_max d.toSizes hs ho le_rfl
  apply trace_product d.ind d.lt d.pos (x.L_monic.map (coord π (j-1)))
    (by rw [x.L_monic.natDegree_map,L_degree,ho]) (m.map (difference r x))
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hf
    have h : y ∈ l+m := Multiset.mem_add.mpr (.inr hy)
    rcases d.split y h with ⟨he,hsy⟩|he
    · exact absent_candidate hxs (hall x hs ho) ho he hsy (hall _ h he)
        (fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy)) d.lt d.pos (common d x hs ho y h he)
    have := d.lt
    rw [difference,ite_eq_right (by omega : y.order ≠ r)]
    exact smaller_pair he
  rw [core_coord π (short_missing hxs (hall x hs ho)),← Polynomial.map_C,← Polynomial.map_add,← D_eq]
  apply difference_dvd
  rw [← d.eq]
  obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
  rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
  exact dvd_mul_right _ _

theorem some_present (d : Data π r j l m) (ha : Attained r j l m) :
    ∃ x ∈ l+m, x.order = r ∧ ∃ z ∈ x.children, z.order = j := by
  by_contra! hall
  obtain ⟨z,hz,ho|⟨ho,w,hw,he⟩⟩ := ha
  case inr => exact hall z hz ho w hw he
  obtain ⟨t,ht⟩ := root_exists π z
  obtain ⟨x,hx,hne,ht'⟩ := root_partner d hz ht
  rcases d.split x hx with ⟨ho',hs⟩|he
  case inr => exact hne (smaller_unique d.ind d.lt ho.le he ht ht')
  have hal : IsAlgebraic (lower π (j-1)) (π x.U) := by
    rcases Multiset.mem_add.mp hx with h|h
    · exact absent_left d h ho' hall
    exact absent_left (data_swap d) h ho' (by rw [add_comm]; exact hall)
  have htr : Transcendental (lower π (j-1)) t := by
    intro h
    have e := (algebraic_eval h (partA π j z)).neg
    rw [whole_root ho ht,neg_neg] at e
    exact independent_variable d.ind d.pos d.lt e
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
    ← core_coord π (short_missing hs (hall _ hx ho')),eval_map,← aeval_def] at ht'
  have hl := (x.L.map (coord π (j-1))).transcendental
    (by rw [x.L_monic.natDegree_map,L_degree]; exact x.order_pos.ne')
    (by rw [(x.L_monic.map _).leadingCoeff]; exact one_mem _)
  exact htr.aeval_of_transcendental hl (by rw [eq_neg_of_add_eq_zero_left ht']; exact hal.neg)

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Separate ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

structure Separated (r j k : ℕ) (l m : Multiset RTree) : Prop where
  pos : 0 < k
  two : 2 ≤ j
  number : ∀ x ∈ l+m, x.order = r → count j x.children = k
  disjoint : ∀ x ∈ l+m, x.order = r → ∀ y ∈ l+m, y.order = r → x ≠ y →
    ∀ z ∈ x.children, z.order = j → z ∉ y.children

theorem Separated.child (h : Separated r j k l m) (hx : x ∈ l+m) (ho : x.order = r) :
    ∃ z ∈ x.children, z.order = j := by
  by_contra! bad
  exact h.pos.ne' ((h.number x hx ho).symm.trans (count_zero.mpr bad))

theorem separate [IsAlgClosed E] (d : Data π r j l m) (h : 2*j < r)
    (ha : Attained r j l m) (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) :
    ∃ k, Separated r j k l m := by
  obtain ⟨x,hx,ho,z,hz,hz'⟩ := some_present d ha
  let k := count j x.children
  have hp : 0 < k := Nat.pos_of_ne_zero (fun e => count_zero.mp e z hz hz')
  have hh (a) (ha : a ∈ l+m) (he : a.order = r) : count j a.children = k :=
    common_count d h ha he hx ho
  have hs (a) (ha : a ∈ l+m) (he : a.order = r)
      (b) (hb : b ∈ l+m) (hf : b.order = r) (hne : a ≠ b) : ∀ z ∈ a.children, z.order = j → z ∉ b.children :=
    fun (z : RTree) (hz : z ∈ a.children) (ho : z.order = j) =>
      separated hne (he.trans hf.symm) (common d b hb hf a ha he) hz ho
  refine ⟨k,hp,?_,hh,hs⟩
  by_contra! hj
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · have hch : ∃ w ∈ y.children, w.order = j := by
      by_contra! hall
      exact hp.ne' ((hh y hy he).symm.trans (count_zero.mpr hall))
    obtain ⟨w,hw,hw'⟩ := hch
    have ew := (Small.class1 z (by omega)).trans (Small.class1 w (by omega)).symm
    exact hs x hx ho y hy he hne z hz hz' (ew.symm ▸ hw)
  have ey := (Small.class1 y (by omega)).trans (Small.class1 z (by omega)).symm
  exact child_not_root (hn _ ho) hz ht (ey ▸ ht')

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low High Unused

/-- Presence and separation of maximal children. -/
theorem separateHFT {f : R} {r j : ℕ} {l m : Multiset RTree}
    (hf : Factor f r) (b : Bags f r l m) (hs : Sizes r j l m)
    (h : 2*j < r) (ha : Attained r j l m) : ∃ k, Separated r j k l m := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact separate (from_bags hf b hs φ φ.injective) h ha
    (fun x ho => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero x ho))

end StanleyM3.HFT
end

-- === StanleyM3.HFT.SpecialFiber ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

omit [CharZero E] in
/-- Transfer to a special fibre, even when the T degree drops. -/
theorem specialize_root {B K S : Type} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [Field K] [CommRing S] [IsDomain S]
    (ι : B →+* K) (hi : Function.Injective ι) (ρ : K →+* E) (σ : B →+* S)
    {P G : B[X]} (hir : Irreducible (P.map ι))
    (ht : (P.map (ρ.comp ι)).eval t = 0)
    (hn : P.map σ ≠ 0) (hz : (P.map σ).eval 0 = 0)
    (he : (G.map (ρ.comp ι)).eval t = 0) : (G.map σ).eval 0 = 0 := by
  have hp : P ≠ 0 := by intro h; rw [h,Polynomial.map_zero] at hn; contradiction
  obtain ⟨g,hg,hp',hd,⟨b,rfl⟩,eg⟩ := primitive_factor (ρ.comp ι) (ρ.injective.comp hi) t P hp ht
  have hG := gauss_dvd (ρ.comp ι) (ρ.injective.comp hi) t hg hp' eg he
  rw [Polynomial.map_mul] at hir hn hz
  have hb := (hir.isUnit_or_isUnit rfl).resolve_left (fun hu => by
    have he := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_of_injective hi] at he
    omega)
  have hd' := natDegree_eq_zero_of_isUnit hb
  rw [natDegree_map_eq_of_injective hi] at hd'
  have hb' : (b.map σ).eval 0 ≠ 0 := by
    have h := right_ne_zero_of_mul hn
    rw [eq_C_of_natDegree_eq_zero hd',Polynomial.map_C] at h ⊢
    rw [eval_C]
    exact fun e => h (C_eq_zero.mpr e)
  rw [eval_mul] at hz
  obtain ⟨d,rfl⟩ := hG
  rw [Polynomial.map_mul,eval_mul,(mul_eq_zero.mp hz).resolve_right hb',zero_mul]

abbrev Vars (j : ℕ) := ↥(Set.Icc 1 j)
abbrev RingAt (j : ℕ) := MvPolynomial (Vars j) ℚ

def restrictVars (j : ℕ) : R →+* RingAt j :=
  (MvPolynomial.aeval (fun i => if h : 1 ≤ i ∧ i ≤ j then
    (MvPolynomial.X ⟨i,h⟩ : RingAt j) else 0)).toRingHom

def includeVars (j : ℕ) : RingAt j →+* R :=
  (MvPolynomial.rename (R := ℚ) Subtype.val).toRingHom

theorem retract (j : ℕ) : (includeVars j).comp (restrictVars j) = (cut j).toRingHom := by
  let g : ℕ → RingAt j := fun i => if h : 1 ≤ i ∧ i ≤ j then
    MvPolynomial.X ⟨i,h⟩ else 0
  suffices h : (MvPolynomial.rename (R := ℚ) (Subtype.val : Vars j → ℕ)).comp
      (MvPolynomial.aeval g) = cut j by exact congrArg AlgHom.toRingHom h
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
  by_cases hi : 1 ≤ i ∧ i ≤ j
  · simp [g,hi,cut,p]
  simp [g,hi,cut,p]

theorem incl_fixed (a : RingAt j) : cut j (includeVars j a) = includeVars j a := by
  have h : (cut j).comp (MvPolynomial.rename (R := ℚ) (Subtype.val : Vars j → ℕ)) =
      MvPolynomial.rename Subtype.val := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.rename_X]
    exact cut_p i.property.1 i.property.2
  exact DFunLike.congr_fun h a

theorem ci_inj (hi : Independent π r) (hj : j < r) :
    Function.Injective ((coord π j).comp (includeVars j)) := by
  intro a b e
  have hh := congrArg (algebraMap (lower π j) E) e
  rw [RingHom.comp_apply,RingHom.comp_apply,coord_apply,coord_apply,incl_fixed,incl_fixed] at hh
  exact MvPolynomial.rename_injective _ Subtype.val_injective
    (hi j hj _ _ (incl_fixed a) (incl_fixed b) hh)

theorem coord_cut (π : R →+* E) (j : ℕ) :
    (coord π j).comp (cut j).toRingHom = coord π j := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact congrArg (fun b => π b) (cut_nested (le_refl j) a)


def point {S : Type} [CommRing S] (π : R →+* S) (j : ℕ) (t : S) : R[X] →+* S :=
  (evalRingHom t).comp (mapRingHom (π.comp (cut j).toRingHom))

def diagonal (j : ℕ) : R[X] →+* ℚ[X] := point barR j 0

theorem transfer_at (hi : Independent π r) (hj : j < r)
    {P : R[X]} (hir : Irreducible (P.map (coord π j))) (ht : point π j t P = 0)
    (hn : (P.map (cut j).toRingHom).map barR ≠ 0) (hz : diagonal j P = 0)
    {G : R[X]} (he : point π j t G = 0) : diagonal j G = 0 := by
  let ι := (coord π j).comp (includeVars j)
  let ρ := algebraMap (lower π j) E
  let σ := barR.comp (includeVars j)
  have h₁ : ι.comp (restrictVars j) = coord π j := by
    unfold ι
    rw [RingHom.comp_assoc,retract,coord_cut]
  have h₂ : (ρ.comp ι).comp (restrictVars j) = π.comp (cut j).toRingHom := by
    rw [RingHom.comp_assoc,h₁]
    rfl
  have h₃ : σ.comp (restrictVars j) = barR.comp (cut j).toRingHom := by
    unfold σ
    rw [RingHom.comp_assoc,retract]
  have hh : ((G.map (restrictVars j)).map σ).eval 0 = 0 := by
    apply specialize_root ι (ci_inj hi hj) ρ σ (P := P.map (restrictVars j)) (t := t)
    · rwa [Polynomial.map_map,h₁]
    · rw [Polynomial.map_map,h₂]; exact ht
    · rwa [Polynomial.map_map,h₃,← Polynomial.map_map]
    · rw [Polynomial.map_map,h₃]; exact hz
    · rw [Polynomial.map_map,h₂]; exact he
  rw [Polynomial.map_map,h₃] at hh
  exact hh

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Deformation ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem low_sub (sx : Short j x) (sy : Short j y) (hx : x.order = r) (hy : y.order = r)
    (hj : j < r) (ha : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    cut j (y.U - x.U) = y.U - x.U := by
  have h := translated_same hx hy ha
  rw [translated_eq hx sx hj,translated_eq hy sy hj] at h
  rw [map_sub]
  linear_combination -h

theorem low_delta (sx : Short j x) (sy : Short j y) (hx : x.order = r) (hy : y.order = r)
    (hj : j < r) (ha : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    LowPoly (j+1) (y.D-x.D) := by
  rw [D_eq,D_eq,add_sub_add_comm,← map_sub]
  apply ((low_core sy).sub (low_core sx)).add
  unfold LowPoly
  rw [Polynomial.map_C]
  exact congrArg C (low_sub sx sy hx hy hj ha)

theorem diagonal_delta (hne : x ≠ y) (ho : x.order = y.order)
    (hl : LowPoly (j+1) (y.D-x.D)) :
    ((y.D-x.D).map (cut j).toRingHom).map barR ≠ 0 ∧ diagonal j (y.D-x.D) = 0 := by
  change (y.D-x.D).map (cut j).toRingHom = _ at hl
  constructor
  · rw [hl,Polynomial.map_sub]
    exact sub_ne_zero.mpr (fun e => hne (barred_injective e.symm))
  change ((y.D-x.D).map (barR.comp (cut j).toRingHom)).eval 0 = 0
  rw [← Polynomial.map_map,hl,Polynomial.map_sub,eval_sub,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero,coeff_map,coeff_map,D_eq,D_eq,coeff_add,coeff_add,
    core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero,same_bar_U ho,sub_self]

/-- Replace the common free constant by the expression at a root of x. -/
def model (r : ℕ) (x y : RTree) : R[X][X] :=
  if y.order = r then y.L.map C + C (C (y.U - x.U) - x.L) else y.D.map C

def special (r : ℕ) (y : RTree) : ℚ[X][X] :=
  if y.order = r then stripped y else barred y

omit [CharZero E] in
theorem model_at (hj : j < r) (sx : Short j x) (ho : x.order = r)
    (ht : (x.D.map π).IsRoot t)
    (hy : y.order = r ∧ Short j y ∧ (∀ i, j < i → y.L.coeff i = x.L.coeff i) ∨ y.order ≤ j) :
    (model r x y).map (point π j t) = y.D.map π ∧
    (model r x y).map (diagonal j) = special r y := by
  have h {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
      (point φ j a).comp C = φ.comp (cut j).toRingHom := by
    apply RingHom.ext
    intro b
    change ((C b).map _).eval a = _
    rw [Polynomial.map_C,eval_C]
  unfold model special diagonal
  rcases hy with ⟨he,sy,ha⟩|he
  · rw [ite_eq_left he,ite_eq_left he]
    have h₁ {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
        (model r x y).map (point φ j a) =
          y.L.map φ + C (φ (y.U - x.U) - (x.L.map φ).eval a) := by
      rw [model,ite_eq_left he,Polynomial.map_add,Polynomial.map_C,Polynomial.map_map,h,
        ← Polynomial.map_map,cut_core sy,map_sub]
      change _ + C (((C _).map _).eval a - (x.L.map _).eval a) = _
      rw [Polynomial.map_C,eval_C,← Polynomial.map_map,cut_core sx]
      change _ + C (φ (cut j _) - _) = _
      rw [low_sub sx sy ho he hj ha]
    simp only [model,ite_eq_left he] at h₁
    rw [h₁,h₁]
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    rw [D_eq,Polynomial.map_add,Polynomial.map_C,map_sub π,map_sub barR,same_bar_U (he.trans ho.symm),
      sub_self,← coeff_zero_eq_eval_zero,coeff_map,core_zero,map_zero,sub_zero,map_zero,add_zero]
    exact ⟨by rw [eq_neg_of_add_eq_zero_left ht,sub_neg_eq_add,sub_add_cancel],rfl⟩
  rw [ite_eq_right (by omega : y.order ≠ r),ite_eq_right (by omega : y.order ≠ r),
    Polynomial.map_map,Polynomial.map_map,h,h,← Polynomial.map_map,← Polynomial.map_map
      (p := y.D) (f := (cut j).toRingHom) (g := barR),cut_tree he]
  exact ⟨rfl,rfl⟩


def Descends {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
    (φ : A →+* B) (ψ : A →+* S) := ∀ a, φ a = 0 → ψ a = 0

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
variable {φ : A →+* B} {ψ : A →+* S}

theorem Descends.poly (h : Descends φ ψ) {P Q : A[X]} (e : P.map φ = Q.map φ) :
    P.map ψ = Q.map ψ := by
  ext i
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,← coeff_map,← coeff_map,e,sub_self]

theorem Descends.dvd (h : Descends φ ψ) {P Q : A[X]} (hm : P.Monic)
    (e : P.map φ ∣ Q.map φ) : P.map ψ ∣ Q.map ψ := by
  rw [← modByMonic_eq_zero_iff_dvd (hm.map _),← map_modByMonic _ hm] at e ⊢
  exact (h.poly (e.trans (Polynomial.map_zero _).symm)).trans (Polynomial.map_zero _)

theorem point_descends (hi : Independent π r) (hj : j < r)
    (hne : x ≠ y) (ho : x.order = y.order) (hl : LowPoly (j+1) (y.D-x.D))
    (hir : Irreducible ((y.D-x.D).map (coord π j)))
    (hx : (x.D.map π).IsRoot t) (hy : (y.D.map π).IsRoot t) :
    Descends (point π j t) (diagonal j) := by
  obtain ⟨hn,hz⟩ := diagonal_delta hne ho hl
  have ht : point π j t (y.D-x.D) = 0 := by
    change ((y.D-x.D).map (π.comp (cut j).toRingHom)).eval t = 0
    change (y.D-x.D).map (cut j).toRingHom = _ at hl
    rw [← Polynomial.map_map,hl,Polynomial.map_sub,eval_sub,IsRoot.def.mp hy,IsRoot.def.mp hx,sub_self]
  exact fun _ he => transfer_at hi hj hir ht hn hz he

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.SpecialPartner ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem mapped_prod {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) {F : RTree → A[X]} {G : RTree → B[X]}
    (h : ∀ y ∈ s, (F y).map φ = G y) :
    (s.map F).prod.map φ = (s.map G).prod := by
  rw [Polynomial.map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl h)

theorem in_prod {A : Type} [CommRing A] (F : RTree → A) (hx : x ∈ s) :
    F x ∣ (s.map F).prod := by
  obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons,Multiset.prod_cons]
  exact dvd_mul_right _ _

theorem special_partner (hz : z.order = j) (hj : 2 ≤ j)
    (hd : barred z ∣ (s.map (special r)).prod) :
    ∃ y ∈ s, (y.order = r ∧ z ∈ y.children) ∨ z = y := by
  have hp := (barred_irr z).prime
  have he {w : RTree} (h : barred z ∣ barred w) : z = w :=
    barred_injective (eq_of_monic_of_associated (barred_monic _) (barred_monic _)
      (associated_of_dvd_dvd h ((barred_irr z).dvd_symm (barred_irr w) h)))
  obtain ⟨a,ha,h⟩ := hp.exists_mem_multiset_dvd hd
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
  refine ⟨y,hy,?_⟩
  unfold special at h
  split at h
  next ho =>
    rw [stripped_eq,hp.dvd_mul] at h
    rcases h with h|h
    · have := natDegree_le_of_dvd h X_ne_zero
      rw [barred_deg,natDegree_X] at this
      omega
    obtain ⟨b,hb,hb'⟩ := hp.exists_mem_multiset_dvd h
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hb
    exact .inl ⟨ho, (he hb').symm ▸ hw⟩
  exact .inr (he h)

omit [CharZero E] in
theorem coprime_child (hz : z ∈ x.children) (hn : π x.U ≠ 0) :
    IsCoprime (z.D.map π) (x.D.map π) := by
  have hd : z.D ∣ x.L := (dvd_mul_left _ _).trans (child_factor hz)
  obtain ⟨q,hq⟩ := hd
  refine ⟨-(C (π x.U)⁻¹ * q.map π),C (π x.U)⁻¹,?_⟩
  rw [D_eq x,hq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul]
  have he : C (π x.U)⁻¹ * C (π x.U) = (1 : E[X]) := by
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination he

theorem trim {A : Type} [CommRing A] (F : RTree → A) {a : A} (hc : IsCoprime a (F x))
    (hd : a ∣ (s.map F).prod) :
    ∃ s' : Multiset RTree, (∀ y ∈ s', y ∈ s ∧ x ≠ y) ∧ a ∣ (s'.map F).prod := by
  classical
  let p := fun y => x ≠ y
  let l := s.filter p
  let m := s.filter (fun y => ¬p y)
  have he : l+m = s := Multiset.filter_add_not _ _
  have hcp : IsCoprime a (m.map F).prod := by
    have hm : ∀ y ∈ m, x = y := fun y hy => by
      simpa [p] using (Multiset.mem_filter.mp hy).2
    suffices all : ∀ n : Multiset RTree, (∀ y ∈ n, x = y) → IsCoprime a (n.map F).prod from all m hm
    intro n hn
    induction n using Multiset.induction_on with
    | empty => rw [Multiset.map_zero,Multiset.prod_zero]; exact ⟨0,1,by simp⟩
    | cons y m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,← hn y (Multiset.mem_cons_self ..)]
      exact hc.mul_right (ih (fun _ hy => hn _ (Multiset.mem_cons_of_mem hy)))
  refine ⟨l,fun _ hy => Multiset.mem_filter.mp hy,hcp.dvd_of_dvd_mul_right ?_⟩
  rwa [← Multiset.prod_add,← Multiset.map_add,he]


variable [IsAlgClosed E]

theorem models (d : Data π r j l m)
    (hx : x ∈ l+m) (ho : x.order = r) (ht : (x.D.map π).IsRoot t)
    (hs : ∀ y ∈ s, y ∈ l+m) :
    (s.map (model r x)).prod.map (point π j t) = (s.map D).prod.map π ∧
    (s.map (model r x)).prod.map (diagonal j) = (s.map (special r)).prod := by
  have he (y : RTree) (hy : y ∈ s) : ((model r x y).map (point π j t) = y.D.map π ∧
      (model r x y).map (diagonal j) = special r y) := by
    apply model_at d.lt (short_of_max d.toSizes hx ho le_rfl) ho ht
    rcases d.split y (hs y hy) with ⟨he,hsy⟩|he
    · exact .inl ⟨he,hsy,common d x hx ho y (hs y hy) he⟩
    exact .inr he
  rw [Polynomial.map_multiset_prod π,Multiset.map_map]
  exact ⟨mapped_prod _ (fun y hy => (he y hy).1),mapped_prod _ (fun y hy => (he y hy).2)⟩

theorem whole_transfer (d : Data π r j l m)
    (hx : x ∈ l+m) (ho : x.order = r) (ht : (x.D.map π).IsRoot t)
    (hs : ∀ y ∈ s, y ∈ l+m) (hf : Descends (point π j t) (diagonal j))
    (hz : z.order = j) (hd : z.D.map π ∣ (s.map D).prod.map π) :
    barred z ∣ (s.map (special r)).prod := by
  have he {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
      (z.D.map C).map (point φ j a) = z.D.map φ := by
    have hh : (point φ j a).comp C = φ.comp (cut j).toRingHom := by
      apply RingHom.ext
      intro b
      change ((C b).map _).eval a = _
      rw [Polynomial.map_C,eval_C]
    rw [Polynomial.map_map,hh,← Polynomial.map_map,cut_tree hz.le]
  obtain ⟨h₁,h₂⟩ := models d hx ho ht hs
  rw [← h₂,barred,← he barR 0]
  apply hf.dvd (z.D_monic.map C)
  rwa [h₁,he]

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.IrrDiff ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem Separated.swap (h : Separated r j k l m) : Separated r j k m l where
  pos := h.pos
  two := h.two
  number := by rw [add_comm]; exact h.number
  disjoint := by rw [add_comm]; exact h.disjoint

variable [IsAlgClosed E]

theorem diagonal_impossible_left (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l) (ho : x.order = r) (hn : π x.U ≠ 0)
    (ht : (x.D.map π).IsRoot t) (hf : Descends (point π j t) (diagonal j)) : False := by
  have hl : ∀ y ∈ l, y ∈ l+m := fun y hy => Multiset.mem_add.mpr (.inl hy)
  have hm : ∀ y ∈ m, y ∈ l+m := fun y hy => Multiset.mem_add.mpr (.inr hy)
  have hx' := hl _ hx
  obtain ⟨z,hz,hz'⟩ := h.child hx' ho
  have hd : barred z ∣ (l.map (special r)).prod := by
    apply dvd_trans _ (in_prod (special r) hx)
    rw [special,ite_eq_left ho,stripped_eq]
    exact dvd_mul_of_dvd_right (in_prod barred hz) _
  obtain ⟨el,fl⟩ := models d hx' ho ht hl
  obtain ⟨em,fm⟩ := models d hx' ho ht hm
  rw [← fl,hf.poly (el.trans (d.eq.trans em.symm)),fm] at hd
  have hzm : z ∈ m := by
    obtain ⟨y,hy,⟨hey,hzy⟩|he⟩ := special_partner hz' h.two hd
    · have hne : x ≠ y := fun e => Multiset.disjoint_left.mp d.disj hx (e.symm ▸ hy)
      exact (h.disjoint x hx' ho y (hm _ hy) hey hne z hz hz' hzy).elim
    exact he.symm ▸ hy
  have hzD : z.D.map π ∣ (l.map D).prod.map π := by
    rw [d.eq]
    rcases in_prod D hzm with ⟨q, hq⟩
    exact ⟨q.map π, by rw [hq, Polynomial.map_mul]⟩
  rw [Polynomial.map_multiset_prod,Multiset.map_map] at hzD
  obtain ⟨s,hs,hsd⟩ := trim (fun y : RTree => y.D.map π) (coprime_child hz hn) hzD
  have hs' : ∀ y ∈ s, y ∈ l+m := fun _ hy => hl _ (hs _ hy).1
  have hd' : z.D.map π ∣ (s.map D).prod.map π := by
    rw [Polynomial.map_multiset_prod,Multiset.map_map]; exact hsd
  obtain ⟨y,hy,⟨hey,hzy⟩|he⟩ := special_partner hz' h.two (whole_transfer d hx' ho ht hs' hf hz' hd')
  · exact h.disjoint x hx' ho y (hs' _ hy) hey (hs _ hy).2 z hz hz' hzy
  exact Multiset.disjoint_left.mp d.disj (hs y hy).1 (he ▸ hzm)

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low High Unused Polynomial RTree
variable {r j k : ℕ} {x y : RTree} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E} {t : E}

/-- No irreducible difference in the lower field K(u) supplies a common
root. The conclusion does not require its leading coefficient to survive
specialization, or even a prescribed degree. -/
theorem irrdiff (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hy : y ∈ l+m) (ho' : y.order = r) (hne : x ≠ y)
    (hir : Irreducible ((y.D-x.D).map (coord π j)))
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : False := by
  have hl := low_delta (short_of_max d.toSizes hx ho le_rfl)
    (short_of_max d.toSizes hy ho' le_rfl) ho ho' d.lt (common d x hx ho y hy ho')
  have hf := point_descends d.ind d.lt hne (ho.trans ho'.symm) hl hir ht ht'
  rcases Multiset.mem_add.mp hx with ha|ha
  · exact diagonal_impossible_left d h ha ho hn ht hf
  exact diagonal_impossible_left (data_swap d) h.swap ha ho hn ht hf

end StanleyM3.HFT
end

-- === StanleyM3.HFT.ValueGap ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
open IntermediateField Place Branch
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {K : Type} [Field K] [Algebra K E] {u a b : E}

theorem low_adjoin (π : R →+* E) (j : ℕ) {a : E} (ha : a ∈ lower π j) :
    a ∈ (lower π (j-1))⟮π (p j)⟯ := by
  let F := (lower π (j-1))⟮π (p j)⟯
  have h : lower π j ≤ F.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
    rcases hj.eq_or_lt with h|h
    · subst i
      exact mem_adjoin_simple_self _ _
    exact F.algebraMap_mem ⟨_,Eliminate.lower_p π hi (by omega : i ≤ j-1)⟩
  exact h ha

omit [CharZero E] in
theorem value_gap (hw : Place.Base K w) (hu : 1 < w u)
    (ha : a ∈ K⟮u⟯) (hb : b ∈ K⟮u⟯) (h : w a < w b) : w a * w u ≤ w b := by
  by_cases h0 : w a = 0
  · rw [h0,zero_mul]; exact zero_le
  have hb' : 0 < w b := zero_le.trans_lt h
  have he : a / b ∈ K⟮u⟯ := div_mem ha hb
  obtain ⟨P,Q,hp⟩ := (mem_adjoin_simple_iff _ _).mp he
  have eh := congrArg w hp
  rw [map_div₀,map_div₀] at eh
  have hn : w a / w b ≠ 0 := div_ne_zero h0 hb'.ne'
  have hP : P ≠ 0 := fun e => hn (by rw [eh,e,map_zero,map_zero,zero_div])
  have hQ : Q ≠ 0 := fun e => hn (by rw [eh,e,map_zero,map_zero,div_zero])
  rw [hw.large hu hP,hw.large hu hQ] at eh
  have hl : w u^P.natDegree < w u^Q.natDegree :=
    (div_lt_one₀ (pow_pos (zero_lt_one.trans hu) _)).mp
      (eh ▸ (div_lt_one₀ hb').mpr h)
  have hd := (pow_right_strictMono₀ hu).lt_iff_lt.mp hl
  rw [← div_le_one₀ hb',mul_div_right_comm,eh,div_mul_eq_mul_div,
    div_le_one₀ (pow_pos (zero_lt_one.trans hu) _),← pow_succ]
  exact pow_le_pow_right₀ hu.le hd

omit [CharZero E] in
theorem single_term (hw : Place.Base K w) (hu : 1 < w u)
    {I : Finset ℕ} {c g : ℕ → E} (hc : ∀ i ∈ I, c i ∈ K⟮u⟯)
    (hn : ∃ i ∈ I, c i ≠ 0)
    (hg : ∀ i ∈ I, 0 < w (g i))
    (hinc : ∀ i ∈ I, ∀ b ∈ I, i < b → w (g i) < w (g b))
    (hgap : ∀ i ∈ I, ∀ b ∈ I, w (g i) < w u * w (g b)) :
    ∑ i ∈ I, c i * g i ≠ 0 := by
  obtain ⟨a,ha,hne⟩ := hn
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image I (fun i => w (c i)) ⟨a,ha⟩
  let S := I.filter (fun i => w (c i) = w (c d))
  obtain ⟨b,hb,hbig⟩ := Finset.exists_max_image S id ⟨d,Finset.mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨hb',hbe⟩ := Finset.mem_filter.mp hb
  have hb0 : 0 < w (c b) := (w.pos_iff.mpr hne).trans_le ((hmax a ha).trans_eq hbe.symm)
  apply w.pos_iff.mp
  rw [w.map_sum_eq_of_lt hb']
  · rw [map_mul]; exact mul_pos hb0 (hg b hb')
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_singleton] at hi
  rw [map_mul,map_mul]
  rcases ((hmax i hi.1).trans_eq hbe.symm).eq_or_lt with e|e
  · have hil : i ≤ b := hbig i (Finset.mem_filter.mpr ⟨hi.1, e.trans hbe⟩)
    rw [e]
    exact mul_lt_mul_of_pos_left (hinc i hi.1 b hb' (lt_of_le_of_ne hil hi.2)) hb0
  by_cases hz : w (c i) = 0
  · rw [hz,zero_mul]; exact mul_pos hb0 (hg b hb')
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (hgap i hi.1 b hb') (lt_of_le_of_ne zero_le (Ne.symm hz)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (value_gap hw hu (hc i hi.1) (hc b hb') e) zero_le


omit [CharZero E] in
theorem degree_floor (hw : Place.Base K w) (hu : 1 < w u) (ht : 1 < w t)
    (he : w t ^ j = w u)
    {F : Type} [Field F] [Algebra F E] (hF : ∀ a : F, algebraMap F E a ∈ K⟮u⟯)
    {P : F[X]} (hn : P ≠ 0) (hp : aeval t P = 0) : j ≤ P.natDegree := by
  by_contra! hd
  rw [aeval_eq_sum_range] at hp
  simp only [Algebra.smul_def] at hp
  refine single_term hw hu (I := Finset.range (P.natDegree+1))
    (c := fun i => algebraMap F E (P.coeff i)) (g := fun i => t^i)
    (fun _ _ => hF _) ⟨P.natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),
      (map_ne_zero_iff _ (algebraMap F E).injective).mpr (leadingCoeff_ne_zero.mpr hn)⟩
    (fun i _ => by rw [map_pow]; exact pow_pos (zero_lt_one.trans ht) _) ?_ ?_ hp
  · intro i _ b _ hib
    rw [map_pow,map_pow]
    exact pow_lt_pow_right₀ ht hib
  intro i hi b _
  rw [map_pow,map_pow,← he,← pow_add]
  have := Finset.mem_range.mp hi
  exact pow_lt_pow_right₀ ht (by omega)

omit [CharZero E] in
theorem forced_irred (hw : Place.Base K w) (hu : 1 < w u) (ht : 1 < w t)
    (he : w t ^ j = w u)
    {F : Type} [Field F] [Algebra F E] (hF : ∀ a : F, algebraMap F E a ∈ K⟮u⟯)
    {P : F[X]} (hn : P ≠ 0) (hp : aeval t P = 0) (hd : P.natDegree ≤ j) : Irreducible P := by
  have h : IsIntegral F t := (show IsAlgebraic F t from ⟨P,hn,hp⟩).isIntegral
  have hdeg := degree_floor hw hu ht he hF (minpoly.ne_zero h) (minpoly.aeval F t)
  obtain ⟨q,eq⟩ := minpoly.dvd F t hp
  rw [eq] at hn hd ⊢
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul (minpoly.ne_zero h) hq] at hd
  have hun : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hq, show q.natDegree = 0 by omega]; rfl)
  exact (associated_mul_unit_right _ _ hun).irreducible_iff.mp (minpoly.irreducible h)

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.MiddleScale ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
open IntermediateField Place Branch
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {K : Type} [Field K] [Algebra K E] {u a b : E}

omit [CharZero E] in
theorem middle_sum {c f : ℕ → E} (hw : Place.Base K w)
    (hu : 1 < w u) (ht : 1 < w t) (h : w t^j < w u)
    (hf : ∀ i, 1 ≤ i → i < j → w (f i) ≤ 1) (he : f j = u)
    (hc : ∀ i, c i ∈ K⟮u⟯) (hn : ∃ i ∈ Finset.Ico 1 (j+1), c i ≠ 0) :
    ∑ i ∈ Finset.Ico 1 (j+1), c i*(t^i+f i) ≠ 0 := by
  let I := Finset.Ico 1 (j+1)
  have hlow (i : ℕ) (hi : i ∈ I) (hb : i < j) : w (t^i+f i) = w t^i := by
    have h1 := (Finset.mem_Ico.mp hi).1
    rw [w.map_add_eq_of_lt_left (by
      rw [map_pow]; exact (hf i h1 hb).trans_lt (one_lt_pow₀ ht (by omega))),map_pow]
  have htop : w (t^j+f j) = w u := by
    rw [he,w.map_add_eq_of_lt_right (by rwa [map_pow])]
  have hboth (i : ℕ) (hi : i ∈ I) : 1 < w (t^i+f i) ∧ w (t^i+f i) ≤ w u := by
    have := Finset.mem_Ico.mp hi
    by_cases hi' : i = j
    · rw [hi',htop]; exact ⟨hu,le_rfl⟩
    rw [hlow i hi (by omega)]
    exact ⟨one_lt_pow₀ ht (by omega), (pow_le_pow_right₀ ht.le (by omega : i ≤ j)).trans h.le⟩
  refine single_term hw hu (fun i _ => hc i) hn
    (fun i hi => zero_lt_one.trans (hboth i hi).1) ?_ ?_
  · intro i hi b hb hib
    have := Finset.mem_Ico.mp hb
    rw [hlow i hi (by omega)]
    by_cases e : b = j
    · rw [e,htop]; exact (pow_lt_pow_right₀ ht (by omega : i < j)).trans h
    rw [hlow b hb (by omega)]
    exact pow_lt_pow_right₀ ht hib
  intro i hi b hb
  exact (hboth i hi).2.trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hu) (hboth b hb).1)

variable [IsAlgClosed E]

theorem shared_large (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hy : y ∈ l+m) (ho' : y.order = r) (hne : x ≠ y)
    (h₀ : (x.D.map π).IsRoot t) (h₁ : (y.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (ht : 1 < w t) :
    w (π (p j)) < w t^j := by
  have sx := short_of_max d.toSizes hx ho le_rfl
  have sy := short_of_max d.toSizes hy ho' le_rfl
  have ha := common d x hx ho y hy ho'
  have hl := low_delta sx sy ho ho' d.lt ha
  rcases lt_trichotomy (w t^j) (w (π (p j))) with hlt|he|hgt
  · let P := x.L.map π - y.L.map π
    have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
    have hne' : P ≠ 0 := fun hz => hne (core_inj (ho.trans ho'.symm)
      (low_equal d.ind d.lt (low_core sx) (low_core sy) (sub_eq_zero.mp hz)))
    have hd : P.natDegree ≤ j := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
      unfold P
      rw [coeff_sub,coeff_map,coeff_map,ha b hb,sub_self]
    have hp : 1 ≤ P.natDegree := by
      by_contra! hz
      exact hne' (by rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),h0,map_zero])
    have hc (i : ℕ) : P.coeff i ∈ (lower π (j-1))⟮π (p j)⟯ := by
      apply low_adjoin
      unfold P
      rw [coeff_sub,coeff_map,coeff_map]
      apply sub_mem
      · exact (cut_coeff sx i) ▸ low_mem π j (x.L.coeff i)
      · exact (cut_coeff sy i) ▸ low_mem π j (y.L.coeff i)
    exfalso
    apply middle_sum (f := π ∘ p) hw hu ht hlt ?_ rfl hc
      ⟨P.natDegree,Finset.mem_Ico.mpr ⟨hp,Nat.lt_succ_of_le hd⟩,leadingCoeff_ne_zero.mpr hne'⟩
      (difference_relation ho ho' d.lt.le h₀ h₁ rfl h0 hd)
    exact fun i hi hi' => hw ⟨_,Eliminate.lower_p π hi (by omega : i ≤ j-1)⟩
  · exfalso
    refine irrdiff d h hx ho hn hy ho' hne ?_ h₀ h₁
    have e := coord_back π hl
    change ((y.D-x.D).map (coord π j)).map (algebraMap (lower π j) E) = _ at e
    apply forced_irred hw hu ht he (fun a : lower π j => low_adjoin π j a.property)
    · intro hz
      rw [hz,Polynomial.map_zero] at e
      apply (diagonal_delta hne (ho.trans ho'.symm) hl).1
      rw [low_equal d.ind d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
        (e.symm.trans (Polynomial.map_zero _).symm),Polynomial.map_zero,Polynomial.map_zero]
    · rw [aeval_def,← eval_map,e,Polynomial.map_sub,eval_sub,
        IsRoot.def.mp h₀,IsRoot.def.mp h₁,sub_self]
    rw [Polynomial.map_sub]
    exact diff_degree _ ha
  exact hgt


theorem natural_partner (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (h₀ : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (ht : 1 < w t)
    (hbound : w t^j ≤ w (π (p j))) :
    ∃ z ∈ l+m, z.order = j ∧ (z.D.map π).IsRoot t := by
  obtain ⟨y,hy,hne,h₁⟩ := root_partner d hx h₀
  rcases d.split y hy with ⟨he,_⟩|he
  · exact ((shared_large d h hx ho hn hy he hne h₀ h₁ hw hu ht).not_ge hbound).elim
  have htr : Transcendental (lower π (j-1)) t := fun ha => ht.not_ge (trivial_alg hw ha)
  exact ⟨y,hy,(small_match d.lt he htr h₁).1,h₁⟩

end StanleyM3.HFT.Low
end

end
