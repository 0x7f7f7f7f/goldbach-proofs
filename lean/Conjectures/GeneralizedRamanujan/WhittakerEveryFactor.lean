import Mathlib
import Conjectures.GeneralizedRamanujan.GenericPeriodEquivariance
/- EDGE IV C3, line 332. https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {U : GroupModel F n} {h : U.geom ≤ G.group.geom} {ψ : U.adelic →* ℂˣ}
  {L : V → ℂ}

theorem whittaker_range {A H : Type} [Group A] [Group H]
    (i : H →* A) (hi : Function.Injective i) (χ₀ : H →* ℂˣ)
    (ρ : A →* Module.End ℂ V) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (hw : ∀ u x, l (ρ (i u) x) = (χ₀ u : ℂ) * l x) :
    ∃ χ : i.range →* ℂˣ, HasWhittaker ρ i.range χ ∧
      ∀ u, χ (i.rangeRestrict u) = χ₀ u := by
  let j := MonoidHom.ofInjective hi
  let χ := χ₀.comp j.symm.toMonoidHom
  have eq (u) : χ (i.rangeRestrict u) = χ₀ u := congrArg χ₀ (j.symm_apply_apply u)
  refine ⟨χ,⟨l,hl,?_⟩,eq⟩
  intro u x
  obtain ⟨a,rfl⟩ := i.rangeRestrict_surjective u
  rw [eq]
  exact hw a x

theorem whittaker_image (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (hn : L ≠ 0) :
    ∃ χ : (adelicMap h).range →* ℂˣ, HasWhittaker π (adelicMap h).range χ ∧
      ∀ u, χ ((adelicMap h).rangeRestrict u) = ψ u := by
  obtain ⟨l,ev,hw⟩ := Conjectures.GeneralizedRamanujan.GenericPeriodEquivariance k F n G V π e U h ψ L he hp
  refine whittaker_range _ (adelicMap_injective h) ψ π l ?_ hw
  intro hz
  apply hn
  funext x
  rw [← ev,hz]
  rfl

open scoped Classical
theorem adelic_single_map {A B : GroupModel F n} (i : A.geom ≤ B.geom)
    (v : Ramanujan.Place F) (u : A.localPoints v) :
    adelicMap i (atPlace A.level v u) = atPlace B.level v (localMap i v u) := by
  apply RestrictedProduct.ext
  intro w
  change localMap i w (RestrictedProduct.mulSingle A.level v u w) =
    RestrictedProduct.mulSingle B.level v (localMap i v u) w
  by_cases e : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne A.level u e,
      RestrictedProduct.mulSingle_eq_of_ne B.level _ e,map_one]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Filter
open scoped RestrictedProduct
theorem single_place_continuous {ι : Type} [DecidableEq ι] {A : ι → Type}
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    (K : ∀ i, Subgroup (A i)) (v : ι) : Continuous (atPlace K v) := by
  let S : Set ι := {v}ᶜ
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr (by simp [S])
  let f : A v → Πʳ i, [A i, K i]_[𝓟 S] := fun a =>
    ⟨Pi.mulSingle v a,by
      rw [eventually_principal]
      intro i hi
      have h : i ≠ v := hi
      rw [Pi.mulSingle_eq_of_ne h]
      exact (K i).one_mem⟩
  have hc : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_mulSingle v)
  exact (RestrictedProduct.continuous_inclusion hS).comp hc


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {U : GroupModel F n} {h : U.geom ≤ G.group.geom} {ψ : U.adelic →* ℂˣ}
  {L : V → ℂ}
open scoped Classical
variable {v : Ramanujan.Place F} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}

theorem whittaker_local_restrict
    {χ : (adelicMap h).range →* ℂˣ}
    (hc : ∀ u, χ ((adelicMap h).rangeRestrict u) = ψ u)
    (hw : HasWhittaker τ ((adelicMap h).range.comap (atPlace G.group.level v))
      (χ.comp ((atPlace G.group.level v).subgroupComap (adelicMap h).range))) :
    ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x,
      l (τ (localMap h v u) x) = (ψ (atPlace U.level v u) : ℂ) * l x := by
  obtain ⟨l,hl,e⟩ := hw
  refine ⟨l,hl,fun u x => ?_⟩
  let b : (adelicMap h).range.comap (atPlace G.group.level v) :=
    ⟨localMap h v u,atPlace U.level v u,adelic_single_map h v u⟩
  have eq : (atPlace G.group.level v).subgroupComap (adelicMap h).range b =
      (adelicMap h).rangeRestrict (atPlace U.level v u) := Subtype.ext (adelic_single_map h v u).symm
  have a := e b x
  rw [MonoidHom.comp_apply,eq,hc] at a
  exact a

theorem period_every_factor (hi : SmoothIrreducible π) (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (hn : L ≠ 0) (ht : LocalFactor G π v τ) :
    ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x,
      l (τ (localMap h v u) x) = (ψ (atPlace U.level v u) : ℂ) * l x := by
  obtain ⟨χ,hw,hc⟩ := whittaker_image k he hp hn
  exact whittaker_local_restrict hc
    (whittakerAtPlace G.group.level v π τ _ χ hi ht.2 hw)


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {U : GroupModel F n} {h : U.geom ≤ G.group.geom} {ψ : U.adelic →* ℂˣ}
  {L : V → ℂ}
open scoped Classical
variable {v : Ramanujan.Place F} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}

def PlaceRegular (G : QuasiSplitModel F n) (U : GroupModel F n) (v : Ramanujan.Place F)
    (χ : U.localPoints v →* ℂˣ) : Prop :=
  Continuous χ ∧ (∀ u, ‖(χ u : ℂ)‖ = 1) ∧
    (∃ (D : GroupModel F n) (hd : AlgebraicDerived D U), ∀ d, χ (localMap hd.1 v d) = 1) ∧
    ∀ P, IsProperParabolic G P → G.borel.geom ≤ P.geom →
      ∃ (R : GroupModel F n) (j : R.geom ≤ U.geom), IsUnipotentRadicalOf R.geom P.geom ∧
        ∃ r, χ (localMap j v r) ≠ 1

theorem RegularCharacter.at_place (hr : RegularCharacter G U ψ) (v : Ramanujan.Place F) :
    PlaceRegular G U v (ψ.comp (atPlace U.level v)) := by
  obtain ⟨hc,hn,⟨D,hd,hD⟩,ha⟩ := hr
  refine ⟨hc.comp (single_place_continuous U.level v),fun u => hn _,⟨D,hd,?_⟩,?_⟩
  · intro d
    rw [MonoidHom.comp_apply,← adelic_single_map]
    exact hD _
  intro P hp hb
  obtain ⟨R,j,hR,h⟩ := ha P hp hb
  obtain ⟨r,hr⟩ := h v
  refine ⟨R,j,hR,r,?_⟩
  rw [MonoidHom.comp_apply,← adelic_single_map]
  exact hr


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {U : GroupModel F n} {h : U.geom ≤ G.group.geom} {ψ : U.adelic →* ℂˣ}
  {L : V → ℂ}
open scoped Classical
variable {v : Ramanujan.Place F} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}

theorem GenericUnitaryCusp.every_whittaker (hp : GenericUnitaryCusp G k π) :
    ∃ (U : GroupModel F n) (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ),
      IsUnipotentRadicalOf U.geom G.borel.geom ∧ RegularCharacter G U ψ ∧
      (U.diagonal k).range ≤ ψ.ker ∧
      ∀ w : Ramanujan.Place F, PlaceRegular G U w (ψ.comp (atPlace U.level w)) ∧
        ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
          (ρ : G.group.localPoints w →* Module.End ℂ X), LocalFactor G π w ρ →
          ∃ l : X →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x,
            l (ρ (localMap h w u) x) = (ψ (atPlace U.level w u) : ℂ) * l x := by
  obtain ⟨hs,e,_,he,_,_,U,h,ψ,L,hU,hr,hl,hn⟩ := hp
  refine ⟨U,h,ψ,hU,hr,hl.1,fun w => ⟨hr.at_place w,?_⟩⟩
  intro X hX iX ρ hρ
  exact period_every_factor k hs.1 he hl hn hρ


end
end ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.WhittakerEveryFactor :
  (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π →
    ∃ (U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ),
      ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf U.geom G.borel.geom ∧ ResearchSupport.Defs.Ramanujan.C3.RegularCharacter G U ψ ∧
      (U.diagonal k).range ≤ ψ.ker ∧
      ∀ w : ResearchSupport.Defs.Ramanujan.Place F,
        Continuous (ψ.comp (ResearchSupport.Defs.Ramanujan.atPlace U.level w)) ∧
        ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
          (ρ : G.group.localPoints w →* Module.End ℂ X), ResearchSupport.Defs.Ramanujan.C3.LocalFactor G π w ρ →
          ∃ l : X →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x,
            l (ρ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.localMap h w u) x) =
              (ψ (ResearchSupport.Defs.Ramanujan.atPlace U.level w u) : ℂ) * l x) := by
  intro k F _ _ _ _ _ n G V _ _ π hp
  obtain ⟨U,h,ψ,hU,hr,hd,hv⟩ := ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp.every_whittaker k hp
  exact ⟨U,h,ψ,hU,hr,hd,fun w => ⟨(hv w).1.1,(hv w).2⟩⟩
