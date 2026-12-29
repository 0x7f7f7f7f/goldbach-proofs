import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussCompletion
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalApproximation
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests

section WLDiscGraph

/-! Extension of a pair of isometric embeddings to an algebraic closure.
The closure of their graph has injective projections. Completeness is used
only for the base field, which need not be dense in its algebraic closure. -/

namespace WL

open Filter
open scoped Topology

private theorem extend_domain {A L R : Type} [CommRing A] [Field L] [Field R] [IsAlgClosed R]
    (p : A →+* L) (q : A →+* R) (hp : Function.Injective p) (hq : Function.Injective q)
    (ha : let := p.toAlgebra; Algebra.IsAlgebraic A L) :
    ∃ Y : L →+* R, ∀ a, Y (p a) = q a := by
  let := p.toAlgebra
  let := q.toAlgebra
  have : IsDomain A := hp.isDomain p
  have : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr hp
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_algebraMap_injective.mpr hq
  let Y : L →ₐ[A] R := IsAlgClosed.lift
  exact ⟨Y.toRingHom, Y.commutes⟩

variable {V Ω : Type} [NontriviallyNormedField V] [CompleteSpace V]
variable [NontriviallyNormedField Ω] [Algebra V Ω]

theorem extension_norm [IsAlgClosure V Ω] (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖) (Y : Ω →+* Ω)
    (h : ∀ x : V, ‖Y (algebraMap V Ω x)‖ = ‖x‖) (x : Ω) : ‖Y x‖ = ‖x‖ := by
  let A : MulAlgebraNorm V Ω := {
    toMulRingNorm := @NormedField.toMulRingNorm Ω (NormedField.induced Ω Ω Y Y.injective)
    smul' := by
      intro c a
      change ‖Y (c • a)‖ = ‖c‖ * ‖Y a‖
      rw [Algebra.smul_def, map_mul, norm_mul, h] }
  let B : MulAlgebraNorm V Ω := {
    toMulRingNorm := NormedField.toMulRingNorm Ω
    smul' := by
      intro c a
      change ‖c • a‖ = ‖c‖ * ‖a‖
      rw [Algebra.smul_def, norm_mul, hv] }
  exact DFunLike.congr_fun (MulAlgebraNorm.unique A B) x

private theorem complete_pair {F : Type} [Field F] (b c : F →+* V)
    (hd : DenseRange b) (he : ∀ z, ‖b z‖ = ‖c z‖)
    (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (S : Subring (Ω × Ω)) (hs : IsClosed (S : Set (Ω × Ω)))
    (hb : ∀ z, (algebraMap V Ω (b z), algebraMap V Ω (c z)) ∈ S) (x : V) :
    ∃ y : V, (algebraMap V Ω x, algebraMap V Ω y) ∈ S := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose z hz using hu
  have hcz : CauchySeq (fun n => c (z n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← he, map_sub, hz, hz, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcz
  have hc : Continuous (algebraMap V Ω) :=
    (Isometry.of_dist_eq (f := algebraMap V Ω) fun a b => by
      rw [dist_eq_norm, ← map_sub, hv, dist_eq_norm]).continuous
  refine ⟨y, hs.mem_of_tendsto ((hc.continuousAt.tendsto.comp ht).prodMk_nhds
    (hc.continuousAt.tendsto.comp hy)) (Eventually.of_forall fun n => ?_)⟩
  change (algebraMap V Ω (u n), algebraMap V Ω (c (z n))) ∈ S
  rw [← hz]
  exact hb _

theorem extend_pair [IsAlgClosure V Ω] {A F : Type} [Field A] [Field F] (u v : A →+* Ω)
    (h : ∀ a, ‖u a‖ = ‖v a‖) (b c : F →+* V) (hd : DenseRange b)
    (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hbc : ∀ z, ∃ a, u a = algebraMap V Ω (b z) ∧ v a = algebraMap V Ω (c z)) :
    ∃ Y : Ω →+* Ω, (∀ a, Y (u a) = v a) ∧ (∀ x, ‖Y x‖ = ‖x‖) ∧
      ∀ x : V, Y (algebraMap V Ω x) ∈ Set.range (algebraMap V Ω) := by
  let S := (u.prod v).range.topologicalClosure
  have he (z : F) : ‖b z‖ = ‖c z‖ := by
    obtain ⟨a, hu, hw⟩ := hbc z
    rw [← hv, ← hv (c z), ← hu, ← hw, h]
  have hb (z : F) : (algebraMap V Ω (b z), algebraMap V Ω (c z)) ∈ S := by
    obtain ⟨a, hu, hw⟩ := hbc z
    exact (u.prod v).range.le_topologicalClosure ⟨a, Prod.ext hu hw⟩
  choose y hy using complete_pair b c hd he hv S (Subring.isClosed_topologicalClosure _) hb
  let p := (RingHom.fst Ω Ω).comp S.subtype
  let q := (RingHom.snd Ω Ω).comp S.subtype
  have hn (a : S) : ‖p a‖ = ‖q a‖ := by
    have hsub : ((u.prod v).range : Set (Ω × Ω)) ⊆ {z | ‖z.1‖ = ‖z.2‖} := by
      rintro _ ⟨w, rfl⟩
      exact h w
    exact closure_minimal hsub (isClosed_eq continuous_fst.norm continuous_snd.norm) a.property
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hq : q a = 0 := norm_eq_zero.mp (by rw [← hn, ha, norm_zero])
    exact Subtype.ext (Prod.ext ha hq)
  have hq : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have h0 : p a = 0 := norm_eq_zero.mp (by rw [hn, ha, norm_zero])
    exact Subtype.ext (Prod.ext h0 ha)
  let t (x : V) : S := ⟨_, hy x⟩
  have ht (x : V) : p (t x) = algebraMap V Ω x := rfl
  let i : V →+* S := {
    toFun := t
    map_zero' := hp (by rw [ht, map_zero, map_zero])
    map_one' := hp (by rw [ht, map_one, map_one])
    map_add' := fun x z => hp (by rw [ht, map_add, map_add, ht, ht])
    map_mul' := fun x z => hp (by rw [ht, map_mul, map_mul, ht, ht]) }
  have halg : let := p.toAlgebra; Algebra.IsAlgebraic S Ω := by
    let := p.toAlgebra
    let := i.toAlgebra
    have : IsScalarTower V S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.extendScalars (R := V) (algebraMap V S).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed V
  obtain ⟨Y, hY⟩ := extend_domain p q hp hq halg
  refine ⟨Y, fun a => ?_, extension_norm hv Y (fun x => ?_), fun x => ⟨y x, (hY (t x)).symm⟩⟩
  · exact hY ⟨_, (u.prod v).range.le_topologicalClosure ⟨a, rfl⟩⟩
  · rw [← ht, hY, ← hn, ht, hv]

end WL

end WLDiscGraph

section WLDiscFieldMap

/-! Factoring an embedding through an algebraically closed field, and
invertibility of endomorphisms above nonconstant rational substitutions. -/

namespace WL

open Polynomial

theorem factor_field {K L T : Type} [Field K] [Field L] [Field T]
    (i : L →+* T) (f : K →+* T) (h : ∀ x, f x ∈ Set.range i) :
    ∃ g : K →+* L, ∀ x, i (g x) = f x := by
  choose g hg using h
  let G : K →+* L := {
    toFun := g
    map_zero' := i.injective (by rw [hg, map_zero, map_zero])
    map_one' := i.injective (by rw [hg, map_one, map_one])
    map_add' := fun x y => i.injective (by rw [hg, map_add, map_add, hg, hg])
    map_mul' := fun x y => i.injective (by rw [hg, map_mul, map_mul, hg, hg]) }
  exact ⟨G, hg⟩

theorem closed_field_image {K L T C : Type} [Field K] [Field L] [Field T] [Field C]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed C]
    (i : C →+* T) (f : L →+* T)
    (h : ∀ x : K, f (algebraMap K L x) ∈ Set.range i) (x : L) : f x ∈ Set.range i := by
  obtain ⟨b, hb⟩ := factor_field i (f.comp (algebraMap K L)) h
  have he : i.comp b = f.comp (algebraMap K L) := RingHom.ext hb
  let P := minpoly K x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hx : f x ∈ ((P.map b).map i).roots := by
    apply (mem_roots ((hm.map b).map i).ne_zero).mpr
    rw [IsRoot.def, Polynomial.map_map, he, ← Polynomial.map_map, eval_map_apply,
      eval_map_algebraMap, show P = minpoly K x from rfl, minpoly.aeval, map_zero]
  rw [(IsAlgClosed.splits _).roots_map_of_injective i.injective] at hx
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hx
  exact ⟨y, hy⟩

theorem ratfunc_auto_surjective {M : Type} [Field M]
    (w : AlgebraicClosure (RatFunc M) →+* AlgebraicClosure (RatFunc M))
    (hc : ∀ a, w (inc (RatFunc.C a)) = inc (RatFunc.C a))
    (hx : w (inc RatFunc.X) ∈ Set.range inc) : Function.Surjective w := by
  obtain ⟨y, hy⟩ := hx
  have hn : ¬ ∃ c, y = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    have he : (RatFunc.X : RatFunc M) = RatFunc.C c :=
      inc.injective (w.injective (hy.symm.trans (hc c).symm))
    exact RatFunc.transcendental_X (he.symm ▸ isAlgebraic_algebraMap c)
  let S := w.fieldRange.comap (inc (F := RatFunc M))
  have hS (a : M) : algebraMap M (RatFunc M) a ∈ S := ⟨_, hc a⟩
  let J := IntermediateField.adjoin M ({y} : Set (RatFunc M))
  have hJ : J ≤ S.toIntermediateField hS :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨_, hy.symm⟩
  have : Algebra.IsAlgebraic J (RatFunc M) := y.isAlgebraic_adjoin_simple_X' hn
  have hr : ∀ x : RatFunc M, inc x ∈ Set.range w :=
    closed_field_image (K := J) w inc (fun x => hJ x.property)
  exact closed_field_image (K := RatFunc M) w (RingHom.id _) hr

end WL

end WLDiscFieldMap

section WLDiscResFixed

/-! A closed subgroup of the absolute Galois group is determined by its fixed
elements even in positive characteristic. To compare fixed elements under
reduction, keep all multiplicities in the factorization of a minimal polynomial. -/

namespace WL

open Polynomial

theorem gal_surjective_of_fixed {G E : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Field E] (f : G →* AG E) (hc : Continuous f)
    (hf : ∀ x : AlgebraicClosure E, (∀ g, f g x = x) → ∀ σ : AG E, σ x = x) :
    Function.Surjective f := by
  let := compact_gal E (AlgebraicClosure E)
  let H : ClosedSubgroup (AG E) := ⟨f.range, (isCompact_range hc).isClosed⟩
  intro σ
  change σ ∈ H.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open H, Subgroup.mem_sInf]
  rintro U ⟨ho, hU⟩
  rw [← fixing_fixed_open U ho, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply hf x _ σ
  exact fun g => (IntermediateField.mem_fixedField_iff U x).mp hx (f g) (hU ⟨g, rfl⟩)

private theorem reduce_product {Ω R A : Type} [Field Ω] [Field R] [CommRing A]
    (i : A →+* Ω) (q : A →+* R) (z : R) (s : Multiset Ω)
    (hs : ∀ y ∈ s, ∃ a : A, i a = y ∧ q a = z) :
    ∃ P : A[X], P.map i = (s.map (X - C ·)).prod ∧ P.map q = (X - C z)^s.card := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @cons y s ih =>
    obtain ⟨a, ha, hq⟩ := hs y (Multiset.mem_cons_self _ _)
    obtain ⟨Q, hQ, hQ'⟩ := ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht))
    refine ⟨(X - C a) * Q, ?_, ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ha, hQ,
        Multiset.map_cons, Multiset.prod_cons]
    · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hq, hQ',
        Multiset.card_cons, pow_succ']

theorem ResidueLaws.fixed_of_conjugate {V Ω E R : Type} [NontriviallyNormedField V]
    [CompleteSpace V] [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    [Field E] [Field R] [Algebra E R] {res : Ω → R}
    (hs : ResidueLaws res) (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hr : ∀ x : V, ‖x‖ ≤ 1 → res (algebraMap V Ω x) ∈ Set.range (algebraMap E R))
    {x : Ω} (hx : ‖x‖ ≤ 1) (h : ∀ g : Gal(Ω/V), res (g x) = res x)
    (σ : Gal(R/E)) : σ (res x) = res x := by
  let := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hs.ultrametric
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  let i := algebraMap A Ω
  let q : A →+* R := {
    toFun := fun y => res y
    map_zero' := hs.res_zero
    map_one' := hs.res_one
    map_add' := fun a b => (hs.operations _ _ a.property b.property).1
    map_mul' := fun a b => (hs.operations _ _ a.property b.property).2 }
  have hi := Algebra.IsAlgebraic.isAlgebraic (R := V) x
  let P := minpoly V x
  let Q := P.map (algebraMap V Ω)
  have hm : Q.Monic := (minpoly.monic hi.isIntegral).map _
  have hroot (y : Ω) (hy : y ∈ Q.roots) : ∃ a : A, i a = y ∧ q a = res x := by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' hi ((mem_aroots'.mp hy).2)
    exact ⟨⟨g x, (aut_norm hv g x).le.trans hx⟩, rfl, h g⟩
  obtain ⟨T, hT, ht⟩ := reduce_product i q (res x) Q.roots hroot
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed V
  have hsplit := IsAlgClosed.splits Q
  rw [← hsplit.eq_prod_roots_of_monic hm] at hT
  have hfix : (T.map q).map σ.toRingEquiv.toRingHom = T.map q := by
    ext n
    rw [coeff_map, coeff_map]
    have he : i (T.coeff n) = algebraMap V Ω (P.coeff n) := by
      rw [← coeff_map, hT, show Q = P.map (algebraMap V Ω) from rfl, coeff_map]
    have hb : ‖P.coeff n‖ ≤ 1 := by
      rw [← hv, ← he]
      exact (T.coeff n).property
    obtain ⟨y, hy⟩ := hr _ hb
    change σ (res (i (T.coeff n))) = res (i (T.coeff n))
    rw [he, ← hy, σ.commutes]
  have hn : Q.roots.card ≠ 0 := by
    rw [← hsplit.natDegree_eq_card_roots, show Q = P.map (algebraMap V Ω) from rfl, natDegree_map]
    exact (minpoly.natDegree_pos hi.isIntegral).ne'
  rw [ht, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] at hfix
  have he := congrArg (fun T : R[X] => T.eval (res x)) hfix
  simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hn] at he
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)).symm

end WL

end WLDiscResFixed

section WLDiscResAut

/-! The two continuous maps from the Galois group over the Gauss completion.
The verified ProjectiveLiftsAndSelfTwists.Cyclic theorem
PL.continuous_gal_of_stabilizers tests continuity on point stabilizers. -/

namespace WL

open Polynomial

theorem ratfunc_hom_ext {k L : Type} [Field k] [Field L] (f g : RatFunc k →+* L)
    (hC : ∀ a, f (RatFunc.C a) = g (RatFunc.C a)) (hX : f RatFunc.X = g RatFunc.X) :
    f = g := by
  have he : f.comp RatFunc.C = g.comp RatFunc.C := RingHom.ext hC
  have hp (P : k[X]) : f (algebraMap k[X] (RatFunc k) P) =
      g (algebraMap k[X] (RatFunc k) P) := by
    rw [← eval_rat, ← eval_rat, he, hX]
  apply RingHom.ext
  intro z
  rw [← z.num_div_denom, map_div₀, map_div₀, hp, hp]

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem residue_range (hr : ResidueLaws r) (x : V) (hx : ‖x‖ ≤ 1) :
    D.res (algebraMap V Ω x) ∈ Set.range (inc (F := RatFunc k)) := by
  let i := (algebraMap V Ω).comp D.b
  have hi (P : M[X]) : ‖i (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1 :=
    (D.ext _).trans (D.gauss P)
  obtain ⟨q, hq, hX, hrat⟩ := residue_ratfunc hr D.laws i hi
  have he : q = inc := by
    refine ratfunc_hom_ext q inc ?_ (hX.symm.trans D.var)
    intro a
    obtain ⟨m, hm, rfl⟩ := hr.onto a
    exact (hq m hm).symm.trans (D.const m hm)
  rw [he] at hrat
  exact residue_completion D.laws D.ext D.b D.dense inc hrat x hx

theorem restriction :
    ∃ φ : Gal(Ω/V) →* AG (RatFunc M), Continuous φ ∧
      ∀ g x, D.j (φ g x) = g (D.j x) := by
  obtain ⟨φ, hφ⟩ := restrict_aut D.b D.j D.comm
  refine ⟨φ, PL.continuous_gal_of_stabilizers φ ?_, hφ⟩
  intro x
  have he : {g : Gal(Ω/V) | φ g x = x} = {g : Gal(Ω/V) | g (D.j x) = D.j x} := by
    ext g
    exact D.j.injective.eq_iff.symm.trans (by rw [hφ]; rfl)
  rw [he]
  exact stabilizer_isOpen_of_isIntegral (K := V) (D.j x)

theorem reduction (hr : ResidueLaws r) :
    ∃ ν : Gal(Ω/V) →* AG (RatFunc k), Continuous ν ∧ Function.Surjective ν ∧
      ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x) := by
  have hfix (f : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure (RatFunc k))
      (hf : ∀ x : V, ‖algebraMap V Ω x‖ ≤ 1 →
        f (D.res (algebraMap V Ω x)) = D.res (algebraMap V Ω x)) :
      ∀ a : RatFunc k, f (inc a) = inc a := by
    suffices f.comp inc = inc (F := RatFunc k) from DFunLike.congr_fun this
    apply ratfunc_hom_ext
    · intro a
      obtain ⟨m, hm, rfl⟩ := hr.onto a
      rw [RingHom.comp_apply, ← D.const m hm]
      exact hf _ (by rw [D.ext, D.norm_C]; exact hm)
    · rw [RingHom.comp_apply, ← D.var]
      exact hf _ (by rw [D.ext, D.norm_X])
  obtain ⟨ν, hν⟩ := D.laws.induce_group D.ext hfix
  have hc : Continuous ν := by
    apply PL.continuous_gal_of_stabilizers
    intro y
    obtain ⟨x, hx, rfl⟩ := D.laws.onto y
    change IsOpen (((MulAction.stabilizer (AG (RatFunc k)) (D.res x)).comap ν) : Set Gal(Ω/V))
    refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := V) x)
    intro g hg
    exact (hν g x hx).symm.trans (congrArg D.res hg)
  let := compact_gal V Ω
  refine ⟨ν, hc, gal_surjective_of_fixed ν hc ?_, hν⟩
  intro y hy σ
  obtain ⟨x, hx, rfl⟩ := D.laws.onto y
  exact D.laws.fixed_of_conjugate D.ext (D.residue_range hr) hx
    (fun g => (hν g x hx).trans (hy g)) σ

end GaussData
end WL

end WLDiscResAut

section WLDiscSubstitution

/-! Extending a rational substitution to the ambient algebraic closures
and descending it to an automorphism of the residue field. -/

namespace WL

theorem ResidueLaws.induce_embedding {Ω R : Type} [NontriviallyNormedField Ω] [Field R]
    {res : Ω → R} (hs : ResidueLaws res) (Y : Ω →+* Ω) (hY : ∀ x, ‖Y x‖ = ‖x‖) :
    ∃ w : R →+* R, ∀ x, ‖x‖ ≤ 1 → res (Y x) = w (res x) := by
  let := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hs.ultrametric
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  let q : A →+* R := {
    toFun := fun y => res y
    map_zero' := hs.res_zero
    map_one' := hs.res_one
    map_add' := fun a b => (hs.operations _ _ a.property b.property).1
    map_mul' := fun a b => (hs.operations _ _ a.property b.property).2 }
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨x, hx, rfl⟩ := hs.onto z
    exact ⟨⟨x, hx⟩, rfl⟩
  let b : A →+* A :=
    (Y.comp (algebraMap A Ω)).codRestrict A fun x => (hY x).le.trans x.property
  have hk : RingHom.ker q ≤ RingHom.ker (q.comp b) := by
    intro x hx
    exact (hs.zero_iff _ (b x).property).mpr
      ((hY x).trans_lt ((hs.zero_iff _ x.property).mp hx))
  refine ⟨q.liftOfSurjective hq ⟨q.comp b, hk⟩, fun x hx => ?_⟩
  exact (q.liftOfSurjective_comp_apply hq ⟨q.comp b, hk⟩ ⟨x, hx⟩).symm

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem extend_substitution {A : Type} [Field A]
    (u v : A →+* AlgebraicClosure (RatFunc M))
    (h : ∀ z, ‖D.j (u z)‖ = ‖D.j (v z)‖) (s : RatFunc M →+* RatFunc M)
    (hbc : ∀ x, ∃ z, u z = inc x ∧ v z = inc (s x))
    (hC : ∀ m, s (RatFunc.C m) = RatFunc.C m) :
    ∃ Y : Ω →+* Ω, ∃ ψ : AlgebraicClosure (RatFunc M) ≃+* AlgebraicClosure (RatFunc M),
      (∀ z, ψ (u z) = v z) ∧ (∀ x, ψ (inc x) = inc (s x)) ∧
      (∀ x, Y (D.j x) = D.j (ψ x)) ∧ (∀ x, ‖Y x‖ = ‖x‖) ∧
      ∀ x : V, Y (algebraMap V Ω x) ∈ Set.range (algebraMap V Ω) := by
  have hpair (x : RatFunc M) : ∃ z, D.j (u z) = algebraMap V Ω (D.b x) ∧
      D.j (v z) = algebraMap V Ω (D.b (s x)) := by
    obtain ⟨z, hu, hv⟩ := hbc x
    exact ⟨z, by rw [hu, D.comm], by rw [hv, D.comm]⟩
  obtain ⟨Y, hY, hy, hv⟩ := extend_pair (D.j.comp u) (D.j.comp v) h
    D.b (D.b.comp s) D.dense D.ext hpair
  have hbase (x : RatFunc M) : Y (D.j (inc x)) = D.j (inc (s x)) := by
    obtain ⟨z, hu, hw⟩ := hbc x
    rw [← hu, ← hw]
    exact hY z
  obtain ⟨w, hw⟩ := factor_field D.j (Y.comp D.j) (closed_field_image (K := RatFunc M)
    D.j (Y.comp D.j) (fun x => ⟨inc (s x), (hbase x).symm⟩))
  have hs (x : RatFunc M) : w (inc x) = inc (s x) := D.j.injective ((hw _).trans (hbase x))
  have hc (m : M) : w (inc (RatFunc.C m)) = inc (RatFunc.C m) := by rw [hs, hC]
  have ho := ratfunc_auto_surjective w hc ⟨_, (hs _).symm⟩
  exact ⟨Y, RingEquiv.ofBijective w ⟨w.injective, ho⟩,
    fun z => D.j.injective ((hw _).trans (hY z)), hs, fun x => (hw x).symm, hy, hv⟩

theorem residue_substitution (hr : ResidueLaws r) (Y : Ω →+* Ω)
    (hY : ∀ x, ‖Y x‖ = ‖x‖)
    (hv : ∀ x : V, Y (algebraMap V Ω x) ∈ Set.range (algebraMap V Ω))
    (hc : ∀ m : M, Y (D.j (inc (RatFunc.C m))) = D.j (inc (RatFunc.C m))) :
    ∃ Y₀ : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k),
      (∀ a, Y₀ (inc (RatFunc.C a)) = inc (RatFunc.C a)) ∧
      ∀ x, ‖x‖ ≤ 1 → D.res (Y x) = Y₀ (D.res x) := by
  obtain ⟨w, hw⟩ := D.laws.induce_embedding Y hY
  have hconst (a : k) : w (inc (RatFunc.C a)) = inc (RatFunc.C a) := by
    obtain ⟨m, hm, rfl⟩ := hr.onto a
    have h := hc m
    rw [D.comm] at h
    rw [← D.const _ hm, ← hw _ (by rw [D.ext, D.norm_C]; exact hm), h]
  have hX : w (inc RatFunc.X) ∈ Set.range inc := by
    obtain ⟨y, hy⟩ := hv (D.b RatFunc.X)
    have hnorm : ‖y‖ ≤ 1 := by rw [← D.ext, hy, hY, D.ext, D.norm_X]
    rw [← D.var, ← hw _ (by rw [D.ext, D.norm_X]), ← hy]
    exact D.residue_range hr _ hnorm
  exact ⟨RingEquiv.ofBijective w ⟨w.injective, ratfunc_auto_surjective w hconst hX⟩, hconst, hw⟩

end GaussData
end WL

end WLDiscSubstitution

section WLDiscPullback

/-! Pullback along a self-embedding of an algebraic closure. The conjugate
action is defined on its image; surjectivity of the embedding is unnecessary.
Continuity uses PL.continuous_gal_of_stabilizers from the verified
ProjectiveLiftsAndSelfTwists.Cyclic module. -/

namespace WL

theorem pullback_continuous {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (i : L →+* L)
    (hi : ∀ x : K, i (algebraMap K L x) ∈ Set.range (algebraMap K L)) :
    ∃ a : Gal(L/K) →* Gal(L/K), Continuous a ∧ ∀ g x, i (a g x) = g (i x) := by
  have hfix (g : Gal(L/K)) (x : K) : g (i (algebraMap K L x)) = i (algebraMap K L x) := by
    obtain ⟨y, hy⟩ := hi x
    rw [← hy, g.commutes]
  have lift (g : Gal(L/K)) : ∃ t : Gal(L/K), ∀ x, i (t x) = g (i x) := by
    let f := g.toRingEquiv.toRingHom.comp i
    obtain ⟨u, hu⟩ := factor_field i f
      (closed_field_image (K := K) i f (fun x => ⟨_, (hfix g x).symm⟩))
    let v : L →ₐ[K] L := { u with
      commutes' := fun x => i.injective ((hu _).trans (hfix g x)) }
    exact ⟨AlgEquiv.ofBijective v (Algebra.IsAlgebraic.algHom_bijective v), hu⟩
  choose t ht using lift
  have hm (g h : Gal(L/K)) : t (g*h) = t g * t h := by
    apply AlgEquiv.ext
    intro x
    apply i.injective
    rw [AlgEquiv.mul_apply, ht, ht, ht]
    rfl
  let a := MonoidHom.mk' t hm
  refine ⟨a, PL.continuous_gal_of_stabilizers a ?_, ht⟩
  intro x
  have he : {g | a g x = x} = {g : Gal(L/K) | g (i x) = i x} := by
    ext g
    change t g x = x ↔ g (i x) = i x
    rw [← i.injective.eq_iff, ht]
  rw [he]
  exact stabilizer_isOpen_of_isIntegral (K := K) (i x)

theorem GaussData.pullback {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
    (φ : Gal(Ω/V) →* AG (RatFunc M)) (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (Y : Ω →+* Ω) (ψ : AlgebraicClosure (RatFunc M) ≃+* AlgebraicClosure (RatFunc M))
    (hy : ∀ x, Y (D.j x) = D.j (ψ x))
    (hv : ∀ x : V, Y (algebraMap V Ω x) ∈ Set.range (algebraMap V Ω))
    (hψ : ∀ x, ψ (inc x) ∈ Set.range inc) :
    ∃ (a : AG (RatFunc M) →* AG (RatFunc M)) (d : Gal(Ω/V) →* Gal(Ω/V)),
      Continuous a ∧ Continuous d ∧ (∀ g x, ψ (a g x) = g (ψ x)) ∧
      (∀ g x, Y (d g x) = g (Y x)) ∧ ∀ g, a (φ g) = φ (d g) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed V
  obtain ⟨a, ha, ha'⟩ := pullback_continuous ψ.toRingHom hψ
  obtain ⟨d, hd, hd'⟩ := pullback_continuous Y hv
  refine ⟨a, d, ha, hd, ha', hd', fun g => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply ψ.injective
  apply D.j.injective
  rw [show ψ (a (φ g) x) = φ g (ψ x) from ha' _ _, hφ, ← hy, ← hy, hφ, hd']

end WL

end WLDiscPullback

section WLActLocal

/-! Local coordinates over a finite field. The parameter changes consist
of ordinary changes of uniformizer followed by powers of Frobenius. -/
namespace WL

def Parameter {k : Type} [Field k] (w : PowerSeries k) : Prop :=
  PowerSeries.constantCoeff w = 0 ∧ PowerSeries.coeff 1 w ≠ 0

structure LocalChange (k E : Type) [Field k] [Field E] [Algebra (PowerSeries k) E]
    (Y : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k)) : Prop where
  coeff : ∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a)
  base : ∀ x : RatFunc k, Y (inc x) ∈ Set.range inc
  parameter : ∀ w : PowerSeries k, Parameter w →
    ∃ (u : PowerSeries k) (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E) (N : ℕ),
      Parameter u ∧
      (∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a))) ∧
      j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E u) ∧
      j (Y (inc RatFunc.X)) = inc (algebraMap (PowerSeries k) E w) ^ (Nat.card k ^ N)

namespace Parameter

variable {k E : Type} [Field k] [Field E] [Algebra (PowerSeries k) E]
  [IsFractionRing (PowerSeries k) E]

theorem variable_X (k : Type) [Field k] : Parameter (PowerSeries.X : PowerSeries k) := by
  simp [Parameter]

theorem transcendental {w : PowerSeries k} (hw : Parameter w) : Transcendental k w := by
  have hne : w ≠ 0 := by
    intro h
    exact hw.2 (by rw [h,map_zero])
  intro h
  exact ((h.isIntegral.isUnit hne).map PowerSeries.constantCoeff).ne_zero hw.1

open Polynomial in
theorem field (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {w : PowerSeries k} (hw : Parameter w) :
    ∃ b : RatFunc k →+* E,
      (∀ a : k, b (RatFunc.C a) = algebraMap (PowerSeries k) E (PowerSeries.C a)) ∧
      b RatFunc.X = algebraMap (PowerSeries k) E w := by
  let p := (algebraMap (PowerSeries k) E).comp (aeval (R := k) w).toRingHom
  have hi : Function.Injective p := (IsFractionRing.injective (PowerSeries k) E).comp
    (transcendental_iff_injective.mp hw.transcendental)
  let b : RatFunc k →+* E := IsFractionRing.lift hi
  have hf (x : Polynomial k) :
      b (algebraMap (Polynomial k) (RatFunc k) x) = algebraMap (PowerSeries k) E (aeval w x) :=
    IsFractionRing.lift_algebraMap hi x
  refine ⟨b,fun a => ?_,?_⟩
  · rw [← RatFunc.algebraMap_C,hf,aeval_C]
    rfl
  · rw [← RatFunc.algebraMap_X,hf,aeval_X]

theorem pair (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {w : PowerSeries k} (hw : Parameter w) :
    ∃ j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E,
      (∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a))) ∧
      j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E w) ∧
      ∃ π : AG E →* AG (RatFunc k), ∀ g x, g (j x) = j (π g x) := by
  obtain ⟨b,hb,hx⟩ := field E hw
  obtain ⟨j,hj,hπ⟩ := closure_pair b
  exact ⟨j,fun a => (hj _).trans (congrArg inc (hb a)),(hj _).trans (congrArg inc hx),hπ⟩

theorem restriction {w : PowerSeries k} (hw : Parameter w)
    (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (hjX : j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E w)) :
    ∃ π : AG E →* AG (RatFunc k), ∀ g x, g (j x) = j (π g x) := by
  obtain ⟨b,hb,hx⟩ := field E hw
  have h : j.comp inc = inc.comp b := ratfunc_hom_ext _ _
    (fun a => (hjC a).trans (congrArg inc (hb a).symm)) (hjX.trans (congrArg inc hx.symm))
  obtain ⟨π,hπ⟩ := restrict_aut b j (DFunLike.congr_fun h)
  exact ⟨π,fun g x => (hπ g x).symm⟩

open Polynomial in
theorem untwist {w : PowerSeries k} (hw : Parameter w) {r : ℕ} (hr : 0 < r) (e : ℕ)
    {a : k} (ha : a ≠ 0) :
    ∃ u : PowerSeries k, Parameter u ∧ u * (u^r - PowerSeries.C a)^e = w := by
  let I := Ideal.span ({PowerSeries.X} : Set (PowerSeries k))
  let P := (X ^ r - C (PowerSeries.C a)) ^ e
  let f := X * P - C w
  have hm : P.Monic := (monic_X_pow_sub_C _ hr.ne').pow _
  have hf : f.Monic := by
    apply (monic_X.mul hm).sub_of_left
    apply degree_C_le.trans_lt
    rw [← natDegree_pos_iff_degree_pos,natDegree_X_mul hm.ne_zero]
    exact Nat.succ_pos _
  have h0 : f.eval 0 ∈ I := by
    have hw' : w ∈ I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr hw.1)
    simpa [f] using I.neg_mem hw'
  have h1 : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 0)) := by
    have he : f.derivative.eval 0 = (-PowerSeries.C a)^e := by
      unfold f
      rw [derivative_sub,derivative_mul,derivative_X,derivative_C,eval_sub,eval_add,eval_mul,
        eval_mul,eval_X,eval_zero,eval_one,zero_mul,one_mul,add_zero,sub_zero]
      unfold P
      rw [eval_pow,eval_sub,eval_pow,eval_X,eval_C,zero_pow hr.ne',zero_sub]
    rw [he]
    exact ((((isUnit_iff_ne_zero.mpr ha).map PowerSeries.C).neg).pow e).map _
  obtain ⟨u,hu,hI⟩ := HenselianRing.is_henselian f hf 0 h0 h1
  have hc : PowerSeries.constantCoeff u = 0 :=
    PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (by rwa [sub_zero] at hI))
  have he : u * (u^r - PowerSeries.C a)^e = w := by
    unfold f P at hu
    rwa [IsRoot.def,eval_sub,eval_mul,eval_pow,eval_sub,eval_pow,eval_X,eval_C,eval_C,
      sub_eq_zero] at hu
  refine ⟨u,⟨hc,?_⟩,he⟩
  intro h
  apply hw.2
  rw [← he,PowerSeries.coeff_one_mul,h,hc,zero_mul,mul_zero,add_zero]

end Parameter

end WL

end WLActLocal

section WLActChange

/-! Closure under composition of local parameter changes, and conjugacy of the
Galois restriction of the resulting rational representation. -/
namespace WL.LocalChange

variable {k E : Type} [Field k] [Field E] [Algebra (PowerSeries k) E]
  {Y Y' : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k)}

theorem base_of_X (Y : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k))
    (hc : ∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a))
    (hx : Y (inc RatFunc.X) ∈ Set.range inc) :
    ∀ x : RatFunc k, Y (inc x) ∈ Set.range inc := by
  let S := (inc (F := RatFunc k)).fieldRange.comap (Y.toRingHom.comp inc)
  have hC (a : k) : algebraMap k (RatFunc k) a ∈ S := ⟨RatFunc.C a,(hc a).symm⟩
  have h : IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k)) ≤ S.toIntermediateField hC :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  rw [RatFunc.adjoin_X] at h
  exact fun x => h (show x ∈ (⊤ : IntermediateField k (RatFunc k)) from trivial)

theorem power (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (Y : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k))
    (hc : ∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a)) (N : ℕ)
    (hX : Y (inc RatFunc.X) = inc RatFunc.X ^ (Nat.card k ^ N)) :
    LocalChange k E Y := by
  refine ⟨hc,base_of_X Y hc ⟨RatFunc.X ^ (Nat.card k ^ N),by rw [map_pow,hX]⟩,?_⟩
  intro w hw
  obtain ⟨j,hj,hx,_⟩ := hw.pair E
  exact ⟨w,j,N,hw,hj,hx,by rw [hX,map_pow,hx]⟩

theorem refl (k E : Type) [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] :
    LocalChange k E (RingEquiv.refl _) := by
  apply power E _ (fun _ => rfl) 0
  rw [pow_zero,pow_one]
  rfl

theorem twist (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (Y : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k))
    (hc : ∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a))
    {r : ℕ} (hr : 0 < r) (e : ℕ) {a : k} (ha : a ≠ 0)
    (hX : Y (inc RatFunc.X) = inc RatFunc.X * (inc RatFunc.X ^ r - inc (RatFunc.C a)) ^ e) :
    LocalChange k E Y := by
  refine ⟨hc,base_of_X Y hc ⟨RatFunc.X * (RatFunc.X ^ r - RatFunc.C a) ^ e,?_⟩,?_⟩
  · rw [map_mul,map_pow,map_sub,map_pow,hX]
  intro w hw
  obtain ⟨u,hu,he⟩ := hw.untwist hr e ha
  obtain ⟨j,hj,hx,_⟩ := hu.pair E
  refine ⟨u,j,0,hu,hj,hx,?_⟩
  rw [pow_zero,pow_one,hX,map_mul,map_pow,map_sub,map_pow,hx,hj,← he]
  simp only [map_mul,map_sub,map_pow]

theorem pullback (H : LocalChange k E Y) :
    ∃ a : AG (RatFunc k) →* AG (RatFunc k), Continuous a ∧ ∀ g x, Y (a g x) = g (Y x) :=
  pullback_continuous Y.toRingHom H.base

variable [Finite k]

private theorem agree_power (H : LocalChange k E Y)
    (j f : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hj : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (hf : ∀ a : k, f (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (N : ℕ) (hX : f (Y (inc RatFunc.X)) = j (inc RatFunc.X) ^ (Nat.card k ^ N)) :
    ∃ φ : AlgebraicClosure E →+* AlgebraicClosure E,
      (∀ x, φ x = x ^ (Nat.card k ^ N)) ∧ ∀ x : RatFunc k, f (Y (inc x)) = φ (j (inc x)) := by
  let c := inc.comp ((algebraMap (PowerSeries k) E).comp PowerSeries.C)
  let _ : Algebra k (AlgebraicClosure E) := c.toAlgebra
  obtain ⟨φ,hφ,hφ'⟩ := card_frobenius (k := k) (L := AlgebraicClosure E) N
  have he : (f.comp Y.toRingHom).comp inc = (φ.comp j).comp inc := by
    apply ratfunc_hom_ext
    · intro a
      change f (Y (inc (RatFunc.C a))) = φ (j (inc (RatFunc.C a)))
      rw [H.coeff,hf,hj]
      exact (hφ' a).symm
    · exact hX.trans (hφ _).symm
  exact ⟨φ,hφ,DFunLike.congr_fun he⟩

theorem trans (H : LocalChange k E Y) (H' : LocalChange k E Y') :
    LocalChange k E (Y.trans Y') := by
  refine ⟨fun a => ?_,fun x => ?_,fun w hw => ?_⟩
  · rw [RingEquiv.trans_apply,H.coeff,H'.coeff]
  · obtain ⟨u,hu⟩ := H.base x
    rw [RingEquiv.trans_apply,← hu]
    exact H'.base u
  obtain ⟨u,j,n,hu,hj,hx,hy⟩ := H.parameter w hw
  obtain ⟨v,f,m,hv,hf,hx',hy'⟩ := H'.parameter u hu
  obtain ⟨φ,hφ,hφ'⟩ := H'.agree_power j f hj hf m (by rw [hx,hy'])
  obtain ⟨t,ht⟩ := H.base RatFunc.X
  refine ⟨v,f,n+m,hv,hf,hx',?_⟩
  rw [RingEquiv.trans_apply,← ht,hφ',ht,hφ,hy,pow_add,pow_mul]


private theorem conjugate_embeddings {F T : Type} [Field F] [Field T]
    (i j : AlgebraicClosure F →+* T) (he : ∀ b : F, i (inc b) = j (inc b)) :
    ∃ t : AG F, ∀ x, i (t x) = j x := by
  obtain ⟨u,hu⟩ := factor_field i j (closed_field_image (K := F) i j (fun b => ⟨inc b,he b⟩))
  let t : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    { u with commutes' := fun b => i.injective ((hu _).trans (he b).symm) }
  exact ⟨AlgEquiv.ofBijective t (Algebra.IsAlgebraic.algHom_bijective t),hu⟩

section Lift

variable [IsFractionRing (PowerSeries k) E]
    {G : Type} [Group G] (H : LocalChange k E Y)
    (a : AG (RatFunc k) →* AG (RatFunc k))
    (ha : ∀ g x, Y (a g x) = g (Y x))
    (j₀ : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjC : ∀ b : k, j₀ (inc (RatFunc.C b)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    (hjX : j₀ (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (π₀ : AG E →* AG (RatFunc k)) (hπ₀ : ∀ g x, g (j₀ x) = j₀ (π₀ g x))
    (θ₀ : AG (RatFunc k) →* G) (θ : AG E →* G) (hθπ : ∀ g, θ₀ (π₀ g) = θ g)

include H ha hjC hjX hπ₀ hθπ

theorem lift :
    ∃ (u : PowerSeries k) (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
      (π : AG E →* AG (RatFunc k)) (h : G), Parameter u ∧
      (∀ b : k, j (inc (RatFunc.C b)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b))) ∧
      j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E u) ∧
      (∀ g x, g (j x) = j (π g x)) ∧ ∀ g, θ₀ (a (π g)) = h * θ g * h⁻¹ := by
  obtain ⟨u,j,N,hu,hj,hx,hy⟩ := H.parameter _ (Parameter.variable_X k)
  obtain ⟨π,hπ⟩ := hu.restriction j hj hx
  obtain ⟨F,hF,hF'⟩ := H.agree_power j₀ j hjC hj N (by rw [hjX,hy])
  obtain ⟨t,ht⟩ := conjugate_embeddings (j.comp Y.toRingHom) (F.comp j₀) hF'
  have he (x) : j (Y (t x)) = F (j₀ x) := ht x
  refine ⟨u,j,π,θ₀ t,hu,hj,hx,hπ,fun g => ?_⟩
  have h : a (π g) * t = t * π₀ g := by
    apply AlgEquiv.ext
    intro x
    apply Y.injective
    apply j.injective
    rw [AlgEquiv.mul_apply,ha,← hπ,he,AlgEquiv.mul_apply,he,hF,hF,map_pow,hπ₀]
  rw [eq_mul_inv_of_mul_eq h,map_mul,map_mul,map_inv,hθπ]

theorem surjective (hθ : Function.Surjective θ) : Function.Surjective (θ₀.comp a) := by
  obtain ⟨_,_,π,h,_,_,_,_,he⟩ := H.lift a ha j₀ hjC hjX π₀ hπ₀ θ₀ θ hθπ
  intro z
  obtain ⟨g,hg⟩ := hθ (h⁻¹ * z * h)
  refine ⟨π g,?_⟩
  rw [MonoidHom.comp_apply,he,hg]
  group

end Lift

end WL.LocalChange

end WLActChange
