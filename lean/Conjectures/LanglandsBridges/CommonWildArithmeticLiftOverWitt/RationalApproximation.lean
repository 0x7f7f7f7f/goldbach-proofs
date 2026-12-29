import Mathlib
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ScalarObstructions
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.WildInertia

section WLActLift

/-! The norm and the algebraic restriction of an automorphism of the completed field's
algebraic closure. -/
noncomputable section
namespace WL

section Norm

variable {V Ω : Type} [NontriviallyNormedField V] [NontriviallyNormedField Ω] [Algebra V Ω]

private def pulledNorm (hV : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (t : Ω ≃ₐ[V] Ω) : MulAlgebraNorm V Ω where
  toMulRingNorm := @NormedField.toMulRingNorm Ω (NormedField.induced Ω Ω t t.injective)
  smul' x y := by
    change ‖t (x • y)‖ = ‖x‖ * ‖t y‖
    rw [Algebra.smul_def, map_mul, t.commutes, norm_mul, hV]

theorem aut_norm [CompleteSpace V] [IsAlgClosure V Ω]
    (hV : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖) (t : Ω ≃ₐ[V] Ω) (x : Ω) :
    ‖t x‖ = ‖x‖ :=
  DFunLike.congr_fun (MulAlgebraNorm.unique (pulledNorm hV t) (pulledNorm hV 1)) x

end Norm

theorem restrict_aut {K V Ω : Type} [Field K] [Field V] [Field Ω] [Algebra V Ω]
    (b : K →+* V) (j : AlgebraicClosure K →+* Ω)
    (hj : ∀ x : K, j (algebraMap K (AlgebraicClosure K) x) = algebraMap V Ω (b x)) :
    ∃ ρ : (Ω ≃ₐ[V] Ω) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K),
      ∀ t x, j (ρ t x) = t (j x) := by
  let _ : Algebra K V := b.toAlgebra
  let _ : Algebra K Ω := ((algebraMap V Ω).comp b).toAlgebra
  let _ : Algebra (AlgebraicClosure K) Ω := j.toAlgebra
  let _ : IsScalarTower K V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K (AlgebraicClosure K) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (hj x).symm
  let f : (Ω ≃ₐ[V] Ω) →* (Ω ≃ₐ[K] Ω) := AlgEquiv.restrictScalarsHom K
  let g : (Ω ≃ₐ[K] Ω) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    AlgEquiv.restrictNormalHom (AlgebraicClosure K)
  exact ⟨g.comp f, fun t x => (f t).restrictNormal_commutes (AlgebraicClosure K) x⟩

end WL

end

end WLActLift

section WLDiscDense

/-! Fixed fields of open subgroups and density after adjoining a base field.
Finite normal subextensions suffice even for an imperfect base field. -/

namespace WL

open IntermediateField

variable {F V L Ω : Type} [Field F] [Field V] [Field L] [NormedField Ω]
variable [Algebra F L] [Algebra V Ω]

theorem fixing_fixed_open [Normal F L] (U : Subgroup Gal(L/F))
    (ho : IsOpen (U : Set Gal(L/F))) : (fixedField U).fixingSubgroup = U := by
  obtain ⟨T, hf, hN, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F L _).mp (ho.mem_nhds U.one_mem)
  let r : Gal(L/F) →* Gal(T/F) := AlgEquiv.restrictNormalHom T
  have hk : r.ker ≤ U := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact hsub
  apply le_antisymm _ ((le_fixedField_iff_le_fixingSubgroup U _).mp le_rfl)
  intro g hg
  have hres : r g ∈ U.map r := by
    rw [← IntermediateField.fixingSubgroup_fixedField (U.map r), IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx' : (x : L) ∈ fixedField U := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have he := (IntermediateField.mem_fixedField_iff (U.map r) x).mp hx (r σ) ⟨σ, hσ, rfl⟩
      exact (AlgEquiv.restrictNormalHom_apply T σ x).symm.trans (congrArg Subtype.val he)
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply T g x).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ hx')
  exact (show (U.map r).comap r ≤ U from (Subgroup.comap_map_eq_self hk).le) hres

theorem compositum_dense [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (j : L →+* Ω) (φ : Gal(Ω/V) →* Gal(L/F))
    (hφ : ∀ g x, g (j x) = j (φ g x))
    (hd : ∀ a : V, algebraMap V Ω a ∈ closure (Set.range fun b : F => j (algebraMap F L b)))
    (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F))) :
    ∃ (S : IntermediateField F L) (K : IntermediateField V Ω),
      S.fixingSubgroup = U ∧ K.fixingSubgroup = U.comap φ ∧
      ∀ a : K, ∀ ε : ℝ, 0 < ε → ∃ b : S, ‖(a : Ω) - j b‖ < ε := by
  have : IsAlgClosure F L := ⟨inferInstance, inferInstance⟩
  let S := fixedField U
  have hS : S.fixingSubgroup = U := fixing_fixed_open U ho
  let K := adjoin V (j '' (S : Set L))
  refine ⟨S, K, hS, ?_, ?_⟩
  · ext g
    rw [Subgroup.mem_comap, ← hS, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    change (∀ x ∈ K, g • x = x) ↔ _
    rw [forall_mem_adjoin_smul_eq_self_iff]
    constructor
    · intro h x hx
      apply j.injective
      exact (hφ g x).symm.trans (h _ ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact (hφ g x).trans (congrArg j (h x hx))
  · let W := S.toSubfield.map j
    have hW (a : V) : algebraMap V Ω a ∈ W.topologicalClosure := by
      apply closure_mono _ (hd a)
      rintro _ ⟨b, rfl⟩
      exact ⟨_, S.algebraMap_mem b, rfl⟩
    have hK : K ≤ W.topologicalClosure.toIntermediateField hW :=
      adjoin_le_iff.mpr (show W ≤ W.topologicalClosure from W.le_topologicalClosure)
    intro a ε hε
    have ha : (a : Ω) ∈ closure (W : Set Ω) := hK a.property
    obtain ⟨_, ⟨b, hb, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp ha ε hε
    exact ⟨⟨b, hb⟩, by rwa [dist_eq_norm] at hh⟩

end WL

end WLDiscDense

section WLActAS

/-! Scalar lifting in characteristic p. The continuous additive Hilbert 90
and Artin–Schreier root character are from Naganori Yamaguchi's
NyllGeometry GaloisCohomology modules. We pass through the separable
closure to apply Hilbert 90 also over imperfect fields. -/
namespace WL

open Polynomial
open scoped NNReal

section Characters

variable (p : ℕ) [Fact p.Prime] {E L : Type} [Field E] [Field L]
  [Algebra E L] [Algebra.IsAlgebraic E L] [IsAlgClosed L] [CharP L p]

omit [Algebra.IsAlgebraic E L] [IsAlgClosed L] in
private theorem primitive_galois [IsGalois E L]
    (c : Gal(L/E) →* Multiplicative (ZMod p)) (hc : IsLocallyConstant c) :
    ∃ (a : E) (β : L), β^p - β = algebraMap E L a ∧
      ∀ g, g β - β = (ZMod.castHom (dvd_refl p) L) (c g).toAdd := by
  let f := ZMod.castHom (dvd_refl p) L
  let b (g : Gal(L/E)) := f (c g).toAdd
  have hb (g h : Gal(L/E)) : b (g*h) = g (b h) + b g := by
    have hfix : g (b h) = b h := by
      simp only [b,f,ZMod.castHom_apply,ZMod.cast_eq_val,map_natCast]
    rw [hfix,add_comm]
    simp only [b,map_mul]
    exact map_add f (c g).toAdd (c h).toAdd
  obtain ⟨β,hβ⟩ := GaloisCohomology.additiveHilbert90_of_isLocallyConstant b hb
    (hc.comp (fun t => f t.toAdd))
  have hfix (g : Gal(L/E)) : g (β^p - β) = β^p - β := by
    have h : (g β - β)^p = g β - β := by
      rw [hβ]
      exact (map_pow f _ _).symm.trans (congrArg f (ZMod.pow_card _))
    rw [sub_pow_char] at h
    rw [map_sub,map_pow]
    linear_combination h
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  exact ⟨a,β,ha.symm,hβ⟩

theorem char_primitive (c : Gal(L/E) →* Multiplicative (ZMod p)) (hc : IsLocallyConstant c) :
    ∃ (a : E) (β : L), β^p - β = algebraMap E L a ∧
      ∀ g, g β - β = (ZMod.castHom (dvd_refl p) L) (c g).toAdd := by
  let S := separableClosure E L
  let e := PL.sep_equiv E L
  have : IsSepClosed S := PL.sep_closed E L
  have : CharP S p := S.val.toRingHom.charP S.val.injective p
  obtain ⟨a,β,hβ,h⟩ := primitive_galois p (c.comp e.symm.toMonoidHom)
    (hc.comp_continuous e.symm.continuous)
  refine ⟨a,(β : L),?_,?_⟩
  · exact congrArg Subtype.val hβ
  · intro g
    have hg := h (e g)
    change e g β - β = (ZMod.castHom (dvd_refl p) S) (c (e.symm (e g))).toAdd at hg
    rw [e.symm_apply_apply] at hg
    have hv := congrArg S.val hg
    simp only [map_sub,ZMod.castHom_apply,ZMod.cast_eq_val,map_natCast] at hv ⊢
    exact (congrArg (fun y => y - (β : L)) (PL.sep_equiv_apply E L g β).symm).trans hv

theorem subgroup_primitive (K : IntermediateField E L) {U : Subgroup Gal(L/E)}
    (hU : K.fixingSubgroup = U)
    (c : U →* Multiplicative (ZMod p)) (hc : IsLocallyConstant c) :
    ∃ (a : K) (β : L), β^p - β = (a : L) ∧
      ∀ g : U, g.val β - β = (ZMod.castHom (dvd_refl p) L) (c g).toAdd := by
  subst U
  let e := PL.fixing_equiv K
  obtain ⟨a,β,hβ,h⟩ := char_primitive p (c.comp e.symm.toMonoidHom)
    (hc.comp_continuous e.symm.continuous)
  refine ⟨a,β,hβ,fun g => ?_⟩
  have hg := h (e g)
  change e g β - β = (ZMod.castHom (dvd_refl p) L) (c (e.symm (e g))).toAdd at hg
  rw [e.symm_apply_apply] at hg
  exact hg

omit [IsAlgClosed L] in
theorem subgroup_character (K : IntermediateField E L) {U : Subgroup Gal(L/E)}
    (hU : K.fixingSubgroup = U) (a : K) (β : L) (hβ : β^p - β = (a : L)) :
    ∃ c : U →* Multiplicative (ZMod p), IsLocallyConstant c ∧
      ∀ g : U, (ZMod.castHom (dvd_refl p) L) (c g).toAdd = g.val β - β := by
  subst U
  let e := PL.fixing_equiv K
  let c := ArtinSchreierTheory.rootCharacter p L a β hβ
  refine ⟨c.toMonoidHom.comp e.toMonoidHom, ?_, ?_⟩
  · exact (IsLocallyConstant.iff_continuous _).mpr (c.continuous.comp e.continuous)
  · exact fun g => ArtinSchreierTheory.rootCharacter_cast p L a β hβ (e g)

end Characters

section Approximation

variable {p : ℕ} [Fact p.Prime] {E M : Type} [Field E] [NormedField M] [Algebra E M]
  [IsAlgClosed M] [IsUltrametricDist M] [CharP M p]

omit [CharP M p] in
private theorem small_AS {x : M} (hx : ‖x^p - x‖ < 1) :
    ∃ b : M, b^p = b ∧ ‖x-b‖ < 1 := by
  let f : Polynomial M := X^p - X
  have hp : p.Prime := Fact.out
  have hm : f.Monic := monic_X_pow_sub (by simpa using hp.one_lt)
  let v : Valuation M ℝ≥0 := NormedField.valuation
  have h : v (eval x f) < 1 := by
    rw [show f = X^p-X from rfl,eval_sub,eval_pow,eval_X]
    exact hx
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm,map_multiset_prod,
    Multiset.map_map] at h
  by_contra! hn
  apply h.not_ge
  apply Multiset.one_le_prod_map
  intro b hb
  have he := (mem_roots hm.ne_zero).mp hb
  simp only [f,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero] at he
  exact hn b he

theorem AS_near_fixed {x : M} (hx : ‖x^p - x‖ < 1)
    (g : Gal(M/E)) (hg : ∀ a, ‖g a‖ = ‖a‖) (he : g (x^p-x) = x^p-x) : g x = x := by
  obtain ⟨b,hb,hb'⟩ := small_AS hx
  obtain ⟨i,hi⟩ := ArtinSchreierTheory.exists_zmod_of_pow_eq p M hb
  have hgb : g b = b := by rw [← hi,ZMod.castHom_apply,ZMod.cast_eq_val,map_natCast]
  have h : ‖g x - x‖ < 1 := by
    have h' := (hg (x-b)).trans_lt hb'
    rw [map_sub,hgb] at h'
    have ht := dist_triangle_max (g x) b x
    rw [dist_comm b x,dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
    exact ht.trans_lt (max_lt h' hb')
  have hf : (g x - x)^p = g x - x := by
    rw [map_sub,map_pow] at he
    rw [sub_pow_char]
    linear_combination he
  by_contra hne
  have hp : p.Prime := Fact.out
  have hz : ‖g x - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  apply h.ne
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show p - 1 ≠ 0 by have := hp.one_lt; omega)).mp
  apply mul_right_cancel₀ hz
  rw [← pow_succ,Nat.sub_add_cancel hp.one_le,← norm_pow,hf,one_pow,one_mul]

end Approximation

section Lifting

variable {F E L M : Type} [Field F] [Field E] [Field L] [NormedField M]
  [IsUltrametricDist M] [Algebra F L] [Algebra E M] [IsAlgClosed L] [IsAlgClosed M]
  [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic E M]

theorem h1_char_approx (p : ℕ) [Fact p.Prime] [CharP L p] [CharP M p]
    (j : L →+* M) (φ : Gal(M/E) →* Gal(L/F))
    (hφ : ∀ g x, g (j x) = j (φ g x))
    (hi : ∀ g : Gal(M/E), ∀ x, ‖g x‖ = ‖x‖)
    (U : Subgroup Gal(L/F)) (S : IntermediateField F L) (K : IntermediateField E M)
    (hS : S.fixingSubgroup = U) (hK : K.fixingSubgroup = U.comap φ)
    (hd : ∀ a : K, ∃ b : S, ‖(a : M) - j b‖ < 1) : H1Onto p (overSubgroup φ U) := by
  intro c hc
  obtain ⟨a,β,hβ,hcβ⟩ := subgroup_primitive p K hK c hc
  obtain ⟨b,hb⟩ := hd a
  obtain ⟨y,hy⟩ := ArtinSchreierTheory.exists_root p L b
  obtain ⟨d,hd',hdy⟩ := subgroup_character p S hS b y hy
  refine ⟨d,hd',fun g => ?_⟩
  have hga : g.val a = a := (K.mem_fixingSubgroup_iff g.val).mp
    (hK.symm ▸ g.property) _ a.property
  have hgb : φ g.val b = b := (S.mem_fixingSubgroup_iff (φ g.val)).mp
    (hS.symm ▸ (show φ g.val ∈ U from g.property)) _ b.property
  have he : (β - j y)^p - (β - j y) = a - j b := by
    rw [sub_pow_char, ← map_pow, ← hy, map_sub, ← hβ]
    abel
  have hfix : g.val (β - j y) = β - j y := by
    refine AS_near_fixed (p := p) (by rwa [he]) g.val (hi _) ?_
    rw [he,map_sub,hga,hφ,hgb]
  rw [map_sub,hφ] at hfix
  apply Multiplicative.toAdd.injective
  apply (ZMod.castHom (dvd_refl p) M).injective
  have hh := congrArg j (hdy (overSubgroup φ U g))
  change j ((ZMod.castHom (dvd_refl p) L) (d (overSubgroup φ U g)).toAdd) =
    j (φ g.val y - y) at hh
  rw [← hcβ]
  simp only [map_sub,ZMod.castHom_apply,ZMod.cast_eq_val,map_natCast] at hh ⊢
  exact hh.trans (by linear_combination -hfix)

end Lifting

theorem h1_char_dense (p : ℕ) [Fact p.Prime]
    {F E L M : Type} [Field F] [Field E] [Field L] [NormedField M] [IsUltrametricDist M]
    [Algebra F L] [Algebra E M] [IsAlgClosed L] [IsAlgClosed M]
    [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic E M] [CharP L p] [CharP M p]
    (j : L →+* M) (φ : Gal(M/E) →* Gal(L/F)) (hφ : ∀ g x, g (j x) = j (φ g x))
    (hi : ∀ g : Gal(M/E), ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ a : E, algebraMap E M a ∈ closure (Set.range fun b : F => j (algebraMap F L b)))
    (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F))) :
    H1Onto p (overSubgroup φ U) := by
  obtain ⟨S,K,hS,hK,hd'⟩ := compositum_dense j φ hφ hd U ho
  exact h1_char_approx p j φ hφ hi U S K hS hK (fun a => hd' a 1 zero_lt_one)

theorem h1_char_complete (p : ℕ) [Fact p.Prime]
    {F E L M : Type} [Field F] [NontriviallyNormedField E] [CompleteSpace E]
    [IsUltrametricDist E] [Field L] [Field M] [Algebra F L] [Algebra E M]
    [IsAlgClosed L] [IsAlgClosed M] [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic E M]
    [CharP L p] [CharP M p]
    (j : L →+* M) (φ : Gal(M/E) →* Gal(L/F)) (hφ : ∀ g x, g (j x) = j (φ g x))
    (f : F → E) (hf : DenseRange f) (hj : ∀ a, j (algebraMap F L a) = algebraMap E M (f a))
    (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F))) :
    H1Onto p (overSubgroup φ U) := by
  let nm := spectralNorm.normedField E M
  let na := spectralNorm.normedAlgebra E M
  have : IsUltrametricDist M :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  apply h1_char_dense p j φ hφ (fun g x => (spectralNorm_eq_of_equiv g x).symm) _ U ho
  intro a
  have hc := mem_closure_image (continuous_algebraMap E M).continuousAt (hf a)
  rw [← Set.range_comp] at hc
  rw [show (fun b => j (algebraMap F L b)) = (algebraMap E M) ∘ f from funext hj]
  exact hc

theorem h1_char_transport (p : ℕ) [Fact p.Prime]
    {F E L M K : Type} [Field F] [Field E] [Field L] [Field M] [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    [Algebra F L] [Algebra E M] [IsAlgClosed L] [IsAlgClosed M]
    [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic E M] [CharP L p] [CharP M p]
    (j : L →+* M) (φ : Gal(M/E) →* Gal(L/F)) (hφ : ∀ g x, g (j x) = j (φ g x))
    (e : E ≃+* K) (f : F → K) (hf : DenseRange f)
    (hj : ∀ a, j (algebraMap F L a) = algebraMap E M (e.symm (f a)))
    (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F))) :
    H1Onto p (overSubgroup φ U) := by
  let ne : NontriviallyNormedField E := {
    NormedField.induced E K e e.injective with
    non_trivial := by
      obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := K)
      refine ⟨e.symm x,?_⟩
      change 1 < ‖e (e.symm x)‖
      rwa [e.apply_symm_apply] }
  have hi : Isometry e := fun _ _ => rfl
  have : CompleteSpace E :=
    (completeSpace_congr (e := e.toEquiv) hi.isUniformEmbedding).mpr inferInstance
  have : IsUltrametricDist E :=
    ⟨fun x y z => dist_triangle_max (e x) (e y) (e z)⟩
  have hs : Isometry e.symm := by
    intro x y
    rw [← hi.edist_eq, e.apply_symm_apply,e.apply_symm_apply]
  exact h1_char_complete p j φ hφ (e.symm ∘ f)
    (e.symm.surjective.denseRange.comp hf hs.continuous) hj U ho

end WL

end WLActAS

section WLGlue

noncomputable section
open scoped Classical
namespace WL

/-! Reconstruct the full profinite homomorphism from one finite image
and all the tame coordinates. The same divisor will work for every open subgroup. -/

abbrev AG (F : Type) [Field F] := Gal((AlgebraicClosure F)/F)
abbrev inc {F : Type} [Field F] := algebraMap F (AlgebraicClosure F)

variable {p : ℕ} {E K Q Ω : Type} [Field E] [Field K] [Group Q]
    [TopologicalSpace Q] [NontriviallyNormedField Ω]

def RootAgree (p : ℕ) (z : K) (red : AlgebraicClosure K → AlgebraicClosure E)
    (h : AG K) (g : AG E) : Prop :=
  ∀ x, IsRootData p (inc z) x → g (red x) = red (h x)

def WildAvoid (p : ℕ) (z : E) (σ : AG E →* Q) (N : Subgroup Q) : Prop :=
  ∀ g : AG E, (∀ x, SpecialRoot p (inc z) x → g x = x) → σ g ∈ N → σ g = 1

theorem choose_quotient [CompactSpace Q] [T2Space Q] [IsTopologicalGroup Q]
    [TotallyDisconnectedSpace Q] (z : E) (σ : AG E →* Q)
    (h : Set.Finite {a : Q | ∃ g : AG E, σ g = a ∧
      ∀ x, SpecialRoot p (inc z) x → g x = x}) :
    ∃ N : Subgroup Q, N.Normal ∧ IsOpen (N : Set Q) ∧ WildAvoid p z σ N := by
  obtain ⟨N,hN,ho,ha⟩ := avoid_finite _ h
  exact ⟨N,hN,ho,fun g hg => ha _ ⟨g,rfl,hg⟩⟩

theorem glue_tame {z : K} {w : E} {j : AlgebraicClosure K →+* Ω}
    {res : Ω → AlgebraicClosure E} (R : RootReduction p z w j res)
    (σ : AG E →* Q) (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) →
      ∃ T : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ T, g x = x) → σ g ∈ M)
    (N : Subgroup Q) [N.Normal] (hn : IsOpen (N : Set Q)) (ha : WildAvoid p w σ N)
    (f : AG K →* Q ⧸ N)
    (hex : ∀ h, ∃ g, RootAgree p z (res ∘ j) h g ∧ QuotientGroup.mk' N (σ g) = f h) :
    ∃ τ : AG K →* Q,
      (∀ h g, RootAgree p z (res ∘ j) h g → QuotientGroup.mk' N (σ g) = f h →
        τ h = σ g) ∧
      ∀ M : Subgroup Q, IsOpen (M : Set Q) →
        ∃ T : Finset (AlgebraicClosure K), (∀ x ∈ T, IsRootData p (inc z) x) ∧
          ∀ h, f h = 1 → (∀ x ∈ T, h x = x) → τ h ∈ M := by
  let S : Set (AlgebraicClosure E) := {x | SpecialRoot p (inc w) x ∧ x ≠ 0}
  have sec (b : S) : ∃ x, IsRootData p (inc z) x ∧ res (j x) = b.val :=
    R.bij.surjOn b.property
  choose r hr he using sec
  let ψ := fun (h : AG K) (b : S) => res (j (h (r b)))
  have heq (h : AG K) (g : AG E) :
      RootAgree p z (res ∘ j) h g ↔ (∀ b : S, g b = ψ h b) := by
    constructor
    · intro hg b
      simpa only [Function.comp_apply, he, ψ] using hg (r b) (hr b)
    · intro hg x hx
      let b : S := ⟨res (j x), R.bij.mapsTo hx⟩
      have hxb : r b = x := R.bij.injOn (hr b) hx (he b)
      change g b = res (j (h x))
      rw [hg b]
      simp only [ψ, hxb]
  have hm (h h' : AG K) (g g' : AG E)
      (hg : ∀ b : S, g b = ψ h b) (hg' : ∀ b : S, g' b = ψ h' b) :
      ∀ b : S, (g * g') b = ψ (h * h') b := by
    apply (heq _ _).mp
    intro x hx
    exact (congrArg (fun a => g a) ((heq _ _).mpr hg' x hx)).trans
      ((heq _ _).mpr hg _ (hx.gal h'))
  have havoid (g : AG E) (hg : ∀ b : S, g b = b.val) : σ g ∈ N → σ g = 1 := by
    apply ha
    intro x hx
    by_cases h : x = 0
    · rw [h, map_zero]
    exact hg ⟨x,hx,h⟩
  obtain ⟨τ,hτ,hfin⟩ := combine_gal S σ hσ N hn havoid f ψ
    (fun h => (hex h).imp fun g hg => ⟨(heq h g).mp hg.1,hg.2⟩) hm
  refine ⟨τ, fun h g hg => hτ h g ((heq h g).mp hg), fun M hM => ?_⟩
  obtain ⟨T,hT⟩ := hfin M hM
  refine ⟨T.image r, ?_, fun h hf hh => hT h hf fun b hb => ?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hr b
  · change res (j (h (r b))) = _
    rw [hh _ (Finset.mem_image_of_mem r hb), he]

end WL

end

end WLGlue

section WLActRational

/-! Artin–Schreier lifting for the rational function field inside a local field. -/
namespace WL

section Rational

open scoped Valued WithZero RatFunc

variable {k E : Type} [Field k] [Field E] [Algebra (PowerSeries k) E]
  [IsFractionRing (PowerSeries k) E]
  (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
  (hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
  (hjX : j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))

include hjC hjX

omit [IsFractionRing (PowerSeries k) E] in
theorem rational_compatible (e : E ≃ₐ[PowerSeries k] LaurentSeries k) (f : RatFunc k) :
    j (inc f) = inc (e.symm (algebraMap (RatFunc k) (LaurentSeries k) f)) := by
  let i := algebraMap (RatFunc k) (LaurentSeries k)
  let t := algebraMap (Polynomial k) (RatFunc k)
  let u := algebraMap (PowerSeries k) (LaurentSeries k)
  have he (a : Polynomial k) : i (t a) = u (a : PowerSeries k) := (RatFunc.coe_coe a).symm
  have hp : (j.comp inc).comp t = ((inc.comp e.symm.toRingEquiv.toRingHom).comp i).comp t := by
    apply Polynomial.ringHom_ext
    · intro b
      change j (inc (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C b))) =
        inc (e.symm (i (t _)))
      rw [he, RatFunc.algebraMap_C, hjC, Polynomial.coe_C, e.symm.commutes]
    · change j (inc (algebraMap (Polynomial k) (RatFunc k) Polynomial.X)) =
        inc (e.symm (i (t _)))
      rw [he, RatFunc.algebraMap_X, hjX, Polynomial.coe_X, e.symm.commutes]
  exact DFunLike.congr_fun (IsFractionRing.injective_comp_algebraMap (A := Polynomial k) hp) f

theorem rational_h1 (p : ℕ) [Fact p.Prime] [CharP k p] (π : AG E →* AG (RatFunc k))
    (hπ : ∀ g x, g (j x) = j (π g x)) (U : Subgroup (AG (RatFunc k)))
    (ho : IsOpen (U : Set (AG (RatFunc k)))) : H1Onto p (overSubgroup π U) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors (PowerSeries k)) E (LaurentSeries k)
  have : CharP E p := charP_of_injective_ringHom
    ((algebraMap (PowerSeries k) E).comp (PowerSeries.C (R := k))).injective p
  have : CharP (RatFunc k) p := charP_of_injective_ringHom
    (RatFunc.C : k →+* RatFunc k).injective p
  let rank := laurentRank k
  exact h1_char_transport p j π hπ e.toRingEquiv (algebraMap (RatFunc k) (LaurentSeries k))
    LaurentSeries.coe_range_dense (rational_compatible j hjC hjX e) U ho

end Rational

section TrivialStep

variable {Γ Δ : Type} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]

def unchanged (a : Γ →* Γ) (d : Δ →* Δ) : Prop :=
  a = MonoidHom.id Γ ∧ d = MonoidHom.id Δ

theorem unchanged_steps (φ : Δ →* Γ) : Steps φ unchanged where
  refl := ⟨rfl,rfl⟩
  comp := by rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  continuous_left := by rintro _ _ ⟨rfl,_⟩; exact continuous_id
  continuous_right := by rintro _ _ ⟨_,rfl⟩; exact continuous_id
  comm := by rintro _ _ ⟨rfl,rfl⟩ _; rfl

theorem char_solvable {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : Δ →* Gal(L/F)) (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F)))
    (h₁ : H1Onto p (overSubgroup φ U)) : SolvableOn p φ unchanged U := by
  have : IsAlgClosure F L := ⟨inferInstance,inferInstance⟩
  let S := IntermediateField.fixedField U
  have hS : S.fixingSubgroup = U := fixing_fixed_open U ho
  have hs : H2Pull p (MonoidHom.id U) := by
    rw [← hS]
    have : CharP S p := charP_of_injective_ringHom (algebraMap F S).injective p
    exact h2_congr p (PL.fixing_equiv S) (h2_char p S L)
  refine ⟨h₁,?_⟩
  intro I _ c hc
  refine ⟨MonoidHom.id _,MonoidHom.id _,fun _ h => h,⟨rfl,rfl⟩,fun i => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hs (c i) (hc i).1 (hc i).2
  exact ⟨b,hb,hb'⟩

end TrivialStep

section Sylow

variable {p : ℕ} [Fact p.Prime] {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B]
  [Finite H] [Finite B] [TopologicalSpace Γ] [TopologicalSpace Δ]

omit [TopologicalSpace Δ] in
theorem tame_sylow (p : ℕ) [Fact p.Prime] (φ : Δ →* Γ) (f : Γ →* B)
    (hf : IsLocallyConstant f) (hs : Function.Surjective (f.comp φ)) :
    ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ p.Coprime U.index ∧
      Function.Surjective (fun d : Δ => (φ d : Γ ⧸ U)) ∧ IsPGroup p (f.comp U.subtype).range := by
  let T : Sylow p B := Classical.arbitrary _
  let S := T.toSubgroup
  let U := S.comap f
  have hs' : Function.Surjective f := by
    intro b
    obtain ⟨d,hd⟩ := hs b
    exact ⟨φ d,hd⟩
  refine ⟨U,hf S, ?_,?_,?_⟩
  · rw [show U = S.comap f from rfl,S.index_comap_of_surjective hs']
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr T.not_dvd_index
  · intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨d,hd⟩ := hs (f a)
    refine ⟨d, QuotientGroup.eq.mpr ?_⟩
    change f ((φ d)⁻¹ * a) ∈ S
    rw [map_mul,map_inv, show f (φ d) = f a from hd,inv_mul_cancel]
    exact S.one_mem
  · apply T.isPGroup.to_le
    rintro _ ⟨u,rfl⟩
    exact u.property

theorem lift_unchanged [IsTopologicalGroup Γ] [CompactSpace Γ]
    {φ : Δ →* Γ} (hφ : Continuous φ)
    (q : H →* B) (hq : Function.Surjective q) (hk : IsPGroup p q.ker)
    (f : Γ →* B) (hf : IsLocallyConstant f) (θ : Δ →* H) (hθ : IsLocallyConstant θ)
    (honto : Function.Surjective θ) (hc : ∀ g, q (θ g) = f (φ g))
    (hs : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → SolvableOn p φ unchanged U) :
    ∃ τ : Γ →* H, IsLocallyConstant τ ∧ (∀ g, q (τ g) = f g) ∧ ∀ d, τ (φ d) = θ d := by
  have hsur : Function.Surjective (f.comp φ) := by
    intro b
    obtain ⟨a,rfl⟩ := hq b
    obtain ⟨g,rfl⟩ := honto a
    exact ⟨g,(hc g).symm⟩
  obtain ⟨U,ho,hcop,hcos,hu⟩ := tame_sylow p φ f hf hsur
  obtain ⟨_,_,τ,⟨rfl,rfl⟩,hτ,hτf,hτθ⟩ :=
    kernel_lift hφ (unchanged_steps φ) q hq hk f hf θ hθ hc U ho hcop hcos hu (hs U ho)
  exact ⟨τ,hτ,hτf,hτθ⟩

end Sylow

theorem wild_normal (p : ℕ) {F : Type} [Field F] (z : F) : (wild p z).Normal := by
  constructor
  intro g hg h x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ (hx.gal h⁻¹)]
  exact h.apply_symm_apply x

theorem finite_test {E L H : Type} [Field E] [Field L] [Algebra E L] [Group H]
    (θ : Gal(L/E) →* H) (hθ : IsLocallyConstant θ) :
    ∃ S : Finset L, ∀ g : Gal(L/E), (∀ x ∈ S, g x = x) → θ g = 1 := by
  classical
  have ho := (locally_constant_iff_open_ker θ).mp hθ
  obtain ⟨T,hfin,hT⟩ := (krullTopology_mem_nhds_one_iff E L _).mp (ho.mem_nhds θ.ker.one_mem)
  let b := Module.finBasis E T
  refine ⟨Finset.univ.image (fun i => (b i : L)), ?_⟩
  intro g hg
  apply hT
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  have he : g.toLinearMap.comp T.val.toLinearMap = T.val.toLinearMap := by
    apply b.ext
    intro i
    exact hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact fun x hx => DFunLike.congr_fun he (⟨x,hx⟩ : T)

section Tame

variable {p : ℕ} [Fact p.Prime] {F E H : Type} [Field F] [Field E] [Group H]

omit [Fact p.Prime] in
theorem special_image {z : F} {w : E} {j : AlgebraicClosure F →+* AlgebraicClosure E}
    (hj : j (inc z) = inc w) (x : AlgebraicClosure F) (hx : SpecialRoot p (inc z) x) :
    SpecialRoot p (inc w) (j x) := by
  obtain ⟨n,⟨hn,he⟩ | ⟨hn,he⟩⟩ := hx
  · exact ⟨n,Or.inl ⟨hn, by rw [← map_pow,he]⟩⟩
  · exact ⟨n,Or.inr ⟨hn, by rw [← map_pow,he,hj]⟩⟩

open Polynomial in
theorem special_surj {z : F} {w : E} {j : AlgebraicClosure F →+* AlgebraicClosure E}
    (hj : j (inc z) = inc w) (y : AlgebraicClosure E) (hy : SpecialRoot p (inc w) y) :
    ∃ x, SpecialRoot p (inc z) x ∧ j x = y := by
  obtain ⟨n,⟨hn,he⟩ | ⟨hn,he⟩⟩ := hy
  · have hp := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt hn.ne'
    let f : Polynomial (AlgebraicClosure F) := X^(p^n) - X
    have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
    have h : (f.map j).IsRoot y := by simp [f, IsRoot.def, he]
    obtain ⟨x,rfl⟩ := (IsAlgClosed.splits f).mem_range_of_isRoot hm.ne_zero h
    exact ⟨x,⟨n,Or.inl ⟨hn,j.injective (by rw [map_pow,he])⟩⟩,rfl⟩
  · have hn0 : n ≠ 0 := fun e => hn (by rw [e]; exact dvd_zero _)
    let f := X^n - C (inc z)
    have hm : f.Monic := monic_X_pow_sub_C _ hn0
    have h : (f.map j).IsRoot y := by simp [f, IsRoot.def, he,hj]
    obtain ⟨x,rfl⟩ := (IsAlgClosed.splits f).mem_range_of_isRoot hm.ne_zero h
    exact ⟨x,⟨n,Or.inr ⟨hn,j.injective (by rw [map_pow,he,hj])⟩⟩,rfl⟩

theorem tame_descend {z : F} {w : E} (j : AlgebraicClosure F →+* AlgebraicClosure E)
    (hj : j (inc z) = inc w) (π : AG E →* AG F)
    (hπ : ∀ g x, g (j x) = j (π g x))
    (hex : ∀ h : AG F, ∃ g : AG E, ∀ x, SpecialRoot p (inc z) x → g (j x) = j (h x))
    (χ : AG E →* H) (hχ : IsLocallyConstant χ) (hk : wild p w ≤ χ.ker) :
    ∃ f : AG F →* H, IsLocallyConstant f ∧ (∀ g, χ g = f (π g)) ∧
      ∀ h g, (∀ x, SpecialRoot p (inc z) x → g (j x) = j (h x)) → χ g = f h := by
  choose G hG using hex
  have hu (h : AG F) (g : AG E)
      (hg : ∀ x, SpecialRoot p (inc z) x → g (j x) = j (h x)) : χ g = χ (G h) := by
    have hw : (G h)⁻¹ * g ∈ wild p w := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := special_surj hj y hy
      change (G h).symm (g (j x)) = j x
      rw [hg _ hx,← hG h _ hx,AlgEquiv.symm_apply_apply]
    have he := MonoidHom.mem_ker.mp (hk hw)
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact he.symm
  let f : AG F →* H := MonoidHom.mk' (fun h => χ (G h)) (by
    intro h t
    rw [← map_mul]
    exact (hu _ _ (fun x hx => by
      rw [AlgEquiv.mul_apply, hG t _ hx, hG h _ (hx.gal t),AlgEquiv.mul_apply])).symm)
  refine ⟨f,?_,fun g => hu _ g (fun x _ => hπ g x),hu⟩
  let T := {x : AlgebraicClosure F // SpecialRoot p (inc z) x}
  let : TopologicalSpace (AlgebraicClosure E) := ⊥
  have : DiscreteTopology (AlgebraicClosure E) := ⟨rfl⟩
  have := compact_gal E (AlgebraicClosure E)
  let s (g : AG E) (x : T) := g (j x)
  let t (h : AG F) (x : T) := j (h x)
  have hs : Continuous s := continuous_pi fun x =>
    (GaloisCohomology.isLocallyConstant_galois_apply (K := E) (j x)).continuous
  have ht : Continuous t := continuous_pi fun x =>
    ((GaloisCohomology.isLocallyConstant_galois_apply (K := F) x.val).comp j).continuous
  intro A
  have hclosed : IsClosed (χ ⁻¹' Aᶜ) := isClosed_compl_iff.mpr (hχ A)
  have hpre : (f ⁻¹' A)ᶜ = t ⁻¹' (s '' (χ ⁻¹' Aᶜ)) := by
    ext h
    constructor
    · exact fun he => ⟨G h,he,funext fun x => hG h _ x.property⟩
    · rintro ⟨g,hg,hgt⟩
      have he : χ g = f h := hu h g (fun x hx => congrFun hgt (⟨x,hx⟩ : T))
      exact fun ha => hg (he.symm ▸ (show f h ∈ A from ha))
  exact isClosed_compl_iff.mp (hpre ▸ (hclosed.isCompact.image hs).isClosed.preimage ht)

end Tame

end WL

end WLActRational

section WLActParameter

/-! The parameter extension is totally ramified, and its algebraic constants
are exactly the coefficients of the power series base field. -/
namespace WL

open Polynomial IntermediateField

section Parameter

variable {k E : Type} [Field k] [Field E] [Algebra (PowerSeries k) E]
  [IsFractionRing (PowerSeries k) E]

theorem parameter_irred (k E : Type) [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X^n - C (algebraMap (PowerSeries k) E PowerSeries.X)) := by
  let x := PowerSeries.X (R := k)
  let f : Polynomial (PowerSeries k) := X^n - C x
  have hp : Prime x := PowerSeries.prime_X
  have hm : f.Monic := monic_X_pow_sub_C x hn
  have hd : f.natDegree = n := natDegree_X_pow_sub_C x
  have hirr : Irreducible f := by
    apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime hp)
      _ _ _ _ hm.isPrimitive
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
      exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
    · intro i hi
      have hi' : i < n := (coe_lt_degree.mp hi).trans_eq hd
      rw [Ideal.mem_span_singleton,show f = X^n-C x from rfl,coeff_sub,coeff_X_pow,coeff_C]
      simp only [ite_eq_right hi'.ne,zero_sub,dvd_neg]
      split <;> simp
    · rw [← natDegree_pos_iff_degree_pos,hd]
      exact Nat.pos_of_ne_zero hn
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      have h : f.coeff 0 = -x := by simp [f,coeff_X_pow,Ne.symm hn]
      rw [h,dvd_neg]
      intro h'
      have : x ^ 2 ∣ x ^ 1 := by rwa [pow_one]
      exact (by decide : ¬ (2 : ℕ) ≤ 1) ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp this)
  have hmap : Irreducible (f.map (algebraMap (PowerSeries k) E)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hirr
  simpa [f,x] using hmap

theorem parameter_minpoly {n : ℕ} (hn : n ≠ 0) {u : AlgebraicClosure E}
    (hu : u^n = inc (algebraMap (PowerSeries k) E PowerSeries.X)) :
    minpoly E u = X^n - C (algebraMap (PowerSeries k) E PowerSeries.X) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic (parameter_irred k E hn) _ (monic_X_pow_sub_C _ hn)
  rw [map_sub,map_pow,aeval_X,aeval_C,hu,sub_self]

private theorem expand_injective (k : Type) [Field k] (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (PowerSeries.expand (R := k) n hn) := by
  intro x y h
  ext i
  rw [← PowerSeries.coeff_expand_mul n hn x,← PowerSeries.coeff_expand_mul n hn y,h]

theorem parameter_embed {n : ℕ} (hn : n ≠ 0) {u : AlgebraicClosure E}
    (hu : u^n = inc (algebraMap (PowerSeries k) E PowerSeries.X)) :
    ∃ g : adjoin E {u} →+* FractionRing (PowerSeries k),
      ∀ b : k, g (algebraMap E (adjoin E {u}) (algebraMap (PowerSeries k) E (PowerSeries.C b))) =
        algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (PowerSeries.C b) := by
  let T := FractionRing (PowerSeries k)
  let i := algebraMap (PowerSeries k) T
  let r := i.comp (PowerSeries.expand (R := k) n hn).toRingHom
  have hr : Function.Injective r :=
    (IsFractionRing.injective (PowerSeries k) T).comp (expand_injective k n hn)
  let ψ : E →+* T := IsFractionRing.lift hr
  let A : Algebra E T := ψ.toAlgebra
  have he (x : PowerSeries k) :
      algebraMap E T (algebraMap (PowerSeries k) E x) = i (PowerSeries.expand n hn x) :=
    IsFractionRing.lift_algebraMap hr x
  have hi : IsIntegral E u := Algebra.IsIntegral.isIntegral u
  have hw : i PowerSeries.X ∈ (minpoly E u).aroots T := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hi,?_⟩
    rw [parameter_minpoly hn hu,map_sub,map_pow,aeval_X,aeval_C,he,PowerSeries.expand_X,
      map_pow,sub_self]
  let g : adjoin E {u} →ₐ[E] T := (algHomAdjoinIntegralEquiv E hi).symm ⟨_,hw⟩
  refine ⟨g.toRingHom,fun b => ?_⟩
  change g (algebraMap E _ _) = i _
  rw [g.commutes,he,PowerSeries.expand_C]

end Parameter

section Constants

theorem fraction_constants {k T : Type} [Field k] [Field T]
    [Algebra (PowerSeries k) T] [IsFractionRing (PowerSeries k) T]
    [Algebra k T] [IsScalarTower k (PowerSeries k) T] {x : T} (hx : IsIntegral k x) :
    ∃ b : k, algebraMap k T b = x := by
  obtain ⟨f,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := PowerSeries k))
  let b := PowerSeries.constantCoeff f
  refine ⟨b,?_⟩
  let i := algebraMap (PowerSeries k) T
  have hb : algebraMap k T b = i (PowerSeries.C b) :=
    IsScalarTower.algebraMap_apply k (PowerSeries k) T b
  have h : IsIntegral k (i (f - PowerSeries.C b)) := by
    rw [map_sub,← hb]
    exact hx.sub (isIntegral_algebraMap)
  by_contra hne
  have hne' : i (f - PowerSeries.C b) ≠ 0 := by
    rw [map_sub,← hb]
    exact sub_ne_zero.mpr (Ne.symm hne)
  have hinv : IsIntegral k (i (f - PowerSeries.C b))⁻¹ := h.isAlgebraic.inv.isIntegral
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hinv.tower_top (A := PowerSeries k))
  have hm : (f - PowerSeries.C b) * g = 1 := by
    apply IsFractionRing.injective (PowerSeries k) T
    rw [map_mul,hg,map_one]
    exact mul_inv_cancel₀ hne'
  have hz := congrArg PowerSeries.constantCoeff hm
  simp [b] at hz

theorem parameter_constants {k E : Type} [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] {n : ℕ} (hn : n ≠ 0) {u : AlgebraicClosure E}
    (hu : u^n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    [Algebra k (adjoin E {u})]
    (hc : ∀ b : k, algebraMap k (adjoin E {u}) b =
      algebraMap E (adjoin E {u}) (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    {x : adjoin E {u}} (hx : IsIntegral k x) : ∃ b : k, algebraMap k (adjoin E {u}) b = x := by
  obtain ⟨g,hg⟩ := parameter_embed hn hu
  let T := FractionRing (PowerSeries k)
  let h : adjoin E {u} →ₐ[k] T := { g with
    commutes' := fun b => by
      rw [hc,IsScalarTower.algebraMap_apply k (PowerSeries k) T b]
      exact hg b }
  obtain ⟨b,hb⟩ := fraction_constants (hx.map h)
  exact ⟨b,h.injective ((h.commutes b).trans hb)⟩


theorem match_constant {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra K M] [Normal K M]
    (hc : ∀ {a : K}, IsIntegral k a → ∃ b : k, algebraMap k K b = a)
    (j j' : L →+* M)
    (hj : (algebraMap K M).comp (algebraMap k K) = j.comp (algebraMap k L))
    (hj' : (algebraMap K M).comp (algebraMap k K) = j'.comp (algebraMap k L))
    (x : L) (hx : IsIntegral k x) : ∃ g : Gal(M/K), g (j x) = j' x := by
  let P := minpoly k x
  let Q := minpoly K (j x)
  have hu : IsIntegral K (j x) := Algebra.IsIntegral.isIntegral _
  have hdiv : Q ∣ P.map (algebraMap k K) := by
    apply minpoly.dvd
    rw [← map_aeval_eq_aeval_map hj]
    unfold P
    rw [minpoly.aeval,map_zero]
  have hcoeff (i : ℕ) : ∃ b : k, algebraMap k K b = Q.coeff i :=
    hc (isIntegral_coeff_of_dvd P Q (minpoly.monic hx) (minpoly.monic hu) hdiv i)
  choose b hb using hcoeff
  let R := ∑ i ∈ Finset.range (Q.natDegree+1), C (b i) * X^i
  have hR : Q = R.map (algebraMap k K) := by
    refine Q.as_sum_range_C_mul_X_pow.trans ?_
    simp [R,Polynomial.map_sum,hb]
  have hz : aeval x R = 0 := by
    apply j.injective
    rw [map_aeval_eq_aeval_map hj,← hR]
    unfold Q
    rw [minpoly.aeval,map_zero]
  have hr : IsConjRoot K (j x) (j' x) := by
    apply isConjRoot_of_aeval_eq_zero hu
    change aeval (j' x) Q = 0
    rw [hR,← map_aeval_eq_aeval_map hj',hz,map_zero]
  exact hr.symm.exists_algEquiv

end Constants

theorem match_pair {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (j j' : L →+* AlgebraicClosure E)
    (hj : ∀ b : k, j (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    (hj' : ∀ b : k, j' (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    {n : ℕ} (hn : n ≠ 0) {u v : AlgebraicClosure E}
    (hu : u ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (hu' : v ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (x : L) (hx : IsIntegral k x) : ∃ g : AG E, g (u) = v ∧ g (j x) = j' x := by
  have hr : IsConjRoot E (v) (u) :=
    (parameter_minpoly hn hu').trans (parameter_minpoly hn hu).symm
  obtain ⟨g,hg⟩ := hr.exists_algEquiv
  let K := adjoin E {u}
  let Ck := (algebraMap (PowerSeries k) E).comp PowerSeries.C
  let A := ((algebraMap E K).comp Ck).toAlgebra
  have hc : ∀ {a : K}, IsIntegral k a → ∃ b : k, algebraMap k K b = a :=
    fun ha => parameter_constants hn hu (fun _ => rfl) ha
  let j'' := g.symm.toRingEquiv.toRingHom.comp j'
  have hi : (algebraMap K (AlgebraicClosure E)).comp (algebraMap k K) =
      j.comp (algebraMap k L) := RingHom.ext fun b => (hj b).symm
  have hi' : (algebraMap K (AlgebraicClosure E)).comp (algebraMap k K) =
      j''.comp (algebraMap k L) := by
    ext b
    change inc (Ck b) = g.symm (j' (algebraMap k L b))
    rw [hj',g.symm.commutes]
    rfl
  obtain ⟨h,hh⟩ := match_constant hc j j'' hi hi' x hx
  let t := K.fixingSubgroupEquiv.symm h
  have ht : t.val (u) = u :=
    (K.mem_fixingSubgroup_iff _).mp t.property _ (mem_adjoin_simple_self E (u))
  refine ⟨g * t.val,by rw [AlgEquiv.mul_apply,ht,hg],?_⟩
  change g (h (j x)) = j' x
  rw [hh]
  exact g.apply_symm_apply _

theorem finite_constants (k : Type) [Field k] [Finite k] {L : Type} [Field L] [Algebra k L]
    {I : Type} [Finite I] (c : I → L) (hc : ∀ i, IsIntegral k (c i)) :
    ∃ b : L, IsIntegral k b ∧ ∀ i, c i = 0 ∨ ∃ a : ℕ, b^a = c i := by
  let K := adjoin k (Set.range c)
  have : FiniteDimensional k K := finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact hc i)
  have : Finite K := Module.finite_of_finite k
  obtain ⟨b,hb⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  refine ⟨((b : K) : L),(Algebra.IsIntegral.isIntegral (R := k) (b : K)).map K.val,?_⟩
  intro i
  by_cases h : c i = 0
  · exact Or.inl h
  let a : K := ⟨c i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ha : a ≠ 0 := fun he => h (congrArg Subtype.val he)
  obtain ⟨n,hn⟩ := hb (Units.mk0 a ha)
  right
  refine ⟨n,?_⟩
  have he := congrArg (fun x : Kˣ => (x : K)) hn
  change ((b^n : Kˣ) : K) = a at he
  rw [Units.val_pow_eq_pow_val] at he
  exact congrArg Subtype.val he

end WL

end WLActParameter

section WLActFinite

/-! Rationalization of a finite local quotient, retaining all tame coordinates. -/
namespace WL

section Coordinates

open Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {p : ℕ} [Fact p.Prime]

private theorem special_power (k : Type) [Field k] [Algebra k L] {z x : L}
    (hx : SpecialRoot p z x) : ∃ d : ℕ, d ≠ 0 ∧ (IsIntegral k x ∨ x^d = z) := by
  obtain ⟨n,⟨hn,he⟩ | ⟨hn,he⟩⟩ := hx
  · have hp := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt hn.ne'
    refine ⟨1,one_ne_zero, Or.inl ⟨X^(p^n)-X, monic_X_pow_sub ?_,?_⟩⟩
    · rw [degree_X]
      exact_mod_cast hp
    · rw [eval₂_sub,eval₂_pow,eval₂_X,he,sub_self]
  · exact ⟨n,fun h => hn (by rw [h]; exact dvd_zero _),Or.inr he⟩

theorem tame_coordinates (k : Type) [Field k] [Algebra k L] {I : Type} [Finite I]
    {z : L} (hz : z ≠ 0) (x : I → L) (hx : ∀ i, SpecialRoot p z (x i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ u : L, u^n = z →
      ∃ (c : I → L) (a : I → ℕ), (∀ i, IsIntegral k (c i)) ∧ ∀ i, c i * u^(a i) = x i := by
  let := Fintype.ofFinite I
  choose d hd h using fun i => special_power k (hx i)
  let n := ∏ i, d i
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  refine ⟨n,hn,?_⟩
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hu
    exact hz hu.symm
  have aux (i : I) : ∃ b : L, ∃ a : ℕ, IsIntegral k b ∧ b * u^a = x i := by
    rcases h i with hi|hi
    · exact ⟨x i,0,hi,by rw [pow_zero,mul_one]⟩
    have hdiv : d i ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    obtain ⟨a,ha⟩ := hdiv
    have hpow : (x i/u^a)^(d i) = 1 := by
      rw [div_pow,hi,← pow_mul,mul_comm,← ha,hu,div_self hz]
    refine ⟨x i/u^a,a,?_,div_mul_cancel₀ _ (pow_ne_zero _ hu0)⟩
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero (hd i))
    rw [hpow]
    exact isIntegral_one
  choose b a hb he using aux
  exact ⟨b,a,hb,he⟩

theorem match_family [Finite k] [IsAlgClosed L]
    {E : Type} [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (j j' : L →+* AlgebraicClosure E)
    (hj : ∀ b : k, j (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    (hj' : ∀ b : k, j' (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    {z : L} (hz : z ≠ 0) (hjz : j z = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (hjz' : j' z = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    {I : Type} [Finite I] (x : I → L) (hx : ∀ i, SpecialRoot p z (x i)) :
    ∃ g : AG E, ∀ i, g (j (x i)) = j' (x i) := by
  obtain ⟨n,hn,h⟩ := tame_coordinates k hz x hx
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hn)
  obtain ⟨c,a,hc,ha⟩ := h u hu
  obtain ⟨b,hb,hgen⟩ := finite_constants k c hc
  have hju := (map_pow j u n).symm.trans ((congrArg j hu).trans hjz)
  have hju' := (map_pow j' u n).symm.trans ((congrArg j' hu).trans hjz')
  obtain ⟨g,hgu,hgb⟩ := match_pair j j' hj hj' hn hju hju' b hb
  refine ⟨g,fun i => ?_⟩
  have he : g (j (c i)) = j' (c i) := by
    rcases hgen i with hi|⟨m,hm⟩
    · rw [hi,map_zero,map_zero,map_zero]
    · rw [← hm,map_pow,map_pow,map_pow,hgb]
  rw [← ha i,map_mul,map_mul,map_mul,he,map_pow,map_pow,map_pow,hgu]

end Coordinates

section Realization

variable {p : ℕ} [Fact p.Prime] {k E : Type} [Field k] [Finite k] [Field E]
  [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]

theorem rational_tame (p : ℕ) [Fact p.Prime]
    (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (hjX : j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (h : AG (RatFunc k)) :
    ∃ g : AG E, ∀ x, SpecialRoot p (inc (RatFunc.X : RatFunc k)) x → g (j x) = j (h x) := by
  let L := AlgebraicClosure (RatFunc k)
  let A : Algebra k L := (inc.comp (RatFunc.C : k →+* RatFunc k)).toAlgebra
  let z := inc (RatFunc.X : RatFunc k)
  let j' := j.comp h.toRingEquiv.toRingHom
  have hjC' (b : k) :
      j' (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)) := by
    change j (h (inc (RatFunc.C b))) = _
    rw [h.commutes,hjC]
  have hjX' : j' z = inc (algebraMap (PowerSeries k) E PowerSeries.X) := by
    change j (h (inc (RatFunc.X : RatFunc k))) = _
    rw [h.commutes,hjX]
  have hz : z ≠ 0 := (map_ne_zero (inc (F := RatFunc k))).mpr RatFunc.X_ne_zero
  let T := {x : L // SpecialRoot p z x}
  let C (x : T) : Set (AG E) := {g | g (j x) = j' x}
  have hclosed (x : T) : IsClosed (C x) := by
    apply isOpen_compl_iff.mp
    exact (GaloisCohomology.isLocallyConstant_galois_apply (K := E) (j x)) {y | y ≠ j' x}
  have := compact_gal E (AlgebraicClosure E)
  have hfin (s : Finset T) : (⋂ x ∈ s, C x).Nonempty := by
    obtain ⟨g,hg⟩ := match_family j j' hjC hjC' hz hjX hjX'
      (fun x : s => x.val.val) (fun x => x.val.property)
    exact ⟨g,Set.mem_iInter₂.mpr (fun i hi => hg ⟨i,hi⟩)⟩
  obtain ⟨g,hg⟩ := CompactSpace.iInter_nonempty hclosed hfin
  exact ⟨g,fun x hx => Set.mem_iInter.mp hg (⟨x,hx⟩ : T)⟩

end Realization

section Lifting

theorem compatible_continuous {F E : Type} [Field F] [Field E]
    (j : AlgebraicClosure F →+* AlgebraicClosure E) (π : AG E →* AG F)
    (hπ : ∀ g x, g (j x) = j (π g x)) : Continuous π := by
  apply PL.continuous_gal_of_stabilizers
  intro x
  have he : {g : AG E | π g x = x} = {g : AG E | g (j x) = j x} := by
    ext g
    simp only [Set.mem_ofPred_eq, hπ, j.injective.eq_iff]
  rw [he]
  exact stabilizer_isOpen_of_isIntegral (K := E) (j x)

private theorem rational_surj (p : ℕ) [Fact p.Prime] (k E : Type)
    [Field k] [Finite k] [CharP k p] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {H : Type} [Group H] [Finite H]
    (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (hjX : j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (π : AG E →* AG (RatFunc k)) (hπ : ∀ g x, g (j x) = j (π g x))
    (θ : AG E →* H) (hθ : IsLocallyConstant θ) (honto : Function.Surjective θ) :
    ∃ τ : AG (RatFunc k) →* H, IsLocallyConstant τ ∧ (∀ g, τ (π g) = θ g) ∧
      ∀ h, ∃ g : AG E, θ g = τ h ∧
        ∀ x, SpecialRoot p (inc (RatFunc.X : RatFunc k)) x → g (j x) = j (h x) := by
  let w := algebraMap (PowerSeries k) E PowerSeries.X
  let P := (wild p w).map θ
  have hn : P.Normal := (wild_normal p w).map θ honto
  let q := QuotientGroup.mk' P
  have hq : IsPGroup p q.ker := by
    rw [QuotientGroup.ker_mk']
    exact wild_image p k E θ (finite_test θ hθ)
  have hk : wild p w ≤ (q.comp θ).ker := by
    intro g hg
    change q (θ g) = 1
    exact QuotientGroup.eq_one_iff _ |>.mpr ⟨g,hg,rfl⟩
  obtain ⟨f,hf,hc,hf'⟩ := tame_descend j hjX π hπ (rational_tame p j hjC hjX)
    (q.comp θ) (hθ.comp q) hk
  have hsol (U : Subgroup (AG (RatFunc k))) (ho : IsOpen (U : Set (AG (RatFunc k)))) :
      SolvableOn p π unchanged U := by
    have : CharP (RatFunc k) p := charP_of_injective_ringHom
      (RatFunc.C : k →+* RatFunc k).injective p
    exact char_solvable p π U ho (rational_h1 j hjC hjX p π hπ U ho)
  have := compact_gal (RatFunc k) (AlgebraicClosure (RatFunc k))
  obtain ⟨τ,hτ,hqτ,hθτ⟩ := lift_unchanged (compatible_continuous j π hπ) q
    (QuotientGroup.mk'_surjective P) hq f hf θ hθ honto hc hsol
  refine ⟨τ,hτ,hθτ,?_⟩
  intro h
  obtain ⟨g,hg⟩ := rational_tame p j hjC hjX h
  have he : q (θ g) = q (τ h) := (hf' h g hg).trans (hqτ h).symm
  have hm : (θ g)⁻¹ * τ h ∈ P := QuotientGroup.eq.mp he
  obtain ⟨u,hu,he'⟩ := hm
  refine ⟨g*u,by rw [map_mul,he',mul_inv_cancel_left],fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply,hu _ (special_image hjX x hx),hg _ hx]

theorem rational_lift (p : ℕ) [Fact p.Prime] (k E : Type)
    [Field k] [Finite k] [CharP k p] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {H : Type} [Group H] [Finite H]
    (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (hjX : j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (π : AG E →* AG (RatFunc k)) (hπ : ∀ g x, g (j x) = j (π g x))
    (θ : AG E →* H) (hθ : IsLocallyConstant θ) :
    ∃ τ : AG (RatFunc k) →* H, IsLocallyConstant τ ∧ (∀ g, τ (π g) = θ g) ∧
      ∀ h, ∃ g : AG E, θ g = τ h ∧
        ∀ x, SpecialRoot p (inc (RatFunc.X : RatFunc k)) x → g (j x) = j (h x) := by
  have hr : IsLocallyConstant θ.rangeRestrict := lc_subtype (f := θ.rangeRestrict) hθ
  obtain ⟨τ,hτ,hτθ,he⟩ := rational_surj p k E j hjC hjX π hπ
    θ.rangeRestrict hr θ.rangeRestrict_surjective
  refine ⟨θ.range.subtype.comp τ,hτ.comp θ.range.subtype,fun g => ?_,fun h => ?_⟩
  · exact congrArg Subtype.val (hτθ g)
  · obtain ⟨g,hg,hg'⟩ := he h
    exact ⟨g,congrArg Subtype.val hg,hg'⟩

end Lifting

theorem closure_pair {F E : Type} [Field F] [Field E] (b : F →+* E) :
    ∃ j : AlgebraicClosure F →+* AlgebraicClosure E, (∀ x : F, j (inc x) = inc (b x)) ∧
      ∃ π : AG E →* AG F, ∀ g x, g (j x) = j (π g x) := by
  let _ : Algebra F (AlgebraicClosure E) := (inc.comp b).toAlgebra
  let J : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  let j := J.toRingHom
  have hj (x : F) : j (inc x) = inc (b x) := J.commutes x
  obtain ⟨π,hπ⟩ := restrict_aut b j hj
  exact ⟨j,hj,π,fun g x => (hπ g x).symm⟩

open scoped RatFunc in
theorem rational_pair (k E : Type) [Field k] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E] :
    ∃ j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E,
      (∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a))) ∧
      j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X) ∧
      ∃ π : AG E →* AG (RatFunc k), ∀ g x, g (j x) = j (π g x) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors (PowerSeries k)) E (LaurentSeries k)
  let i := algebraMap (RatFunc k) (LaurentSeries k)
  let t := algebraMap (Polynomial k) (RatFunc k)
  let u := algebraMap (PowerSeries k) (LaurentSeries k)
  have he (a : Polynomial k) : i (t a) = u (a : PowerSeries k) := (RatFunc.coe_coe a).symm
  let b := e.symm.toRingEquiv.toRingHom.comp i
  obtain ⟨j,hj,hπ⟩ := closure_pair b
  refine ⟨j,?_,?_,hπ⟩
  · intro a
    rw [hj,← RatFunc.algebraMap_C]
    change inc (e.symm (i (t (Polynomial.C a)))) = _
    rw [he, Polynomial.coe_C, e.symm.commutes]
  · rw [hj,← RatFunc.algebraMap_X]
    change inc (e.symm (i (t (Polynomial.X : Polynomial k)))) = _
    rw [he, Polynomial.coe_X, e.symm.commutes]

end WL

end WLActFinite
