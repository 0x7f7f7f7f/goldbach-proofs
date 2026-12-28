import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace TorExt

private theorem equivAux {A B:Type} [AddCommGroup A] [AddCommGroup B]
    (f:A →+ B) (s:Function.Surjective f) (U:AddSubgroup A) (h:f.ker=U) :
    ∃ e:(A⧸U) ≃+ B, ∀ x,e (QuotientAddGroup.mk x) = f x := by
  subst U
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f s, fun _ => rfl⟩

theorem splitMap {L₀ L:Type} [AddCommGroup L₀] [AddCommGroup L] (q:ℕ)
    (ι:L₀ →+ L) (π:L →+ (Fin q → ℤ))
    (hi:Function.Injective ι) (hp:Function.Surjective π) (hk:π.ker=ι.range) :
    (∃ f:(L⧸ι.range) ≃+ (Fin q → ℤ),∀ x,f (QuotientAddGroup.mk x)=π x) ∧
    ∀ A:AddSubgroup L₀,
    ∃ f:(L⧸A.map ι) ≃+ ((L₀⧸A)×(Fin q → ℤ)),
    (∀ x:L₀,f (QuotientAddGroup.mk (ι x))=(QuotientAddGroup.mk x,0)) ∧
    (∀ x:L,(f (QuotientAddGroup.mk x)).2=π x) := by
  refine ⟨equivAux π hp _ hk,fun A => ?_⟩
  let f := π.toIntLinearMap
  let σ := (f.splittingOfFunOnFintypeSurjective hp).toAddMonoidHom
  have hσ (x) : π (σ x) = x := f.leftInverse_splittingOfFunOnFintypeSurjective hp x
  have pi0 (x) : π (ι x) = 0 := by
    change ι x ∈ π.ker
    rw [hk]
    exact ⟨x,rfl⟩
  have hpre (x : L) : ∃ y, ι y = x - σ (π x) := by
    change x - σ (π x) ∈ ι.range
    rw [← hk, AddMonoidHom.mem_ker, map_sub,hσ,sub_self]
  choose r hr using hpre
  let R : L →+ L₀ := {
    toFun := r
    map_zero' := hi (by rw [hr];simp)
    map_add' := fun x y => hi (by rw [map_add ι,hr,hr,hr,map_add,map_add]; abel) }
  have hr' (x) : ι (R x) = x - σ (π x) := hr x
  have ri (x) : R (ι x) = x := hi (by rw [hr',pi0,map_zero,sub_zero])
  have rs (x) : R (σ x) = 0 := hi (by rw [hr',hσ,sub_self,map_zero])
  let P := ((QuotientAddGroup.mk' A).comp R).prod π
  have hP (x) : P x = (QuotientAddGroup.mk (R x), π x) := rfl
  have sur : Function.Surjective P := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨ι x + σ y,by rw [hP,map_add,ri,rs,add_zero,map_add,pi0,zero_add,hσ]⟩
  have ker : P.ker = A.map ι := by
    ext x
    simp only [AddMonoidHom.mem_ker, hP, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨R x,hx,by rw [hr',h,map_zero,sub_zero]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(ri y).symm ▸ hy,pi0 y⟩
  obtain ⟨e,he⟩ := equivAux _ sur _ ker
  exact ⟨e,fun x => by rw [he,hP,ri,pi0],fun x => by rw [he,hP]⟩
end TorExt
