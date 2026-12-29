import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylKernel

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
A commuting inverse on the range, extended to the full space.
The argument uses finite dimensionality of a space of endomorphisms.
-/

open Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : ι → L} {X : L → Matrix ι ι K} {T : Matrix ι ι K}

def Central (X : L → Matrix ι ι K) (T : Matrix ι ι K) : Prop :=
  ∀ a, Rt a → T * X a = X a * T

def factors (μ : ι → L) (X : L → Matrix ι ι K) : Submodule K (Matrix ι ι K) :=
  Submodule.ofLinearComb {P | ∃ T, Central X T ∧ cas μ X * T = P}
    ⟨0,0,fun _ _ => by rw [zero_mul,mul_zero],mul_zero _⟩ <| by
      rintro _ ⟨T,hT,rfl⟩ _ ⟨Z,hZ,rfl⟩ c d
      refine ⟨c • T + d • Z,?_,by rw [mul_add,mul_smul_comm,mul_smul_comm]⟩
      intro a ha
      rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,hT _ ha,hZ _ ha]

theorem RootRep.cas_factor (hr : RootRep μ X) (hT : T ∈ factors μ X) :
    cas μ X * T ∈ factors μ X := by
  obtain ⟨P,hP,rfl⟩ := hT
  refine ⟨cas μ X * P,?_,rfl⟩
  intro a ha
  rw [mul_assoc,hP _ ha,← mul_assoc,hr.cas_comm ha,mul_assoc]

variable [CharZero K]

theorem RootRep.inverse (hr : RootRep μ X) :
    ∃ T, Central X T ∧ cas μ X * (cas μ X * T) = cas μ X := by
  let F : Module.End K (factors μ X) :=
    (LinearMap.mulLeft K (cas μ X)).restrict fun _ h => hr.cas_factor h
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro P hP
    obtain ⟨S,hS,hs⟩ := P.property
    have h : cas μ X * P.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hP)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change P.val = 0
    apply Matrix.ext_of_mulVec_single
    intro i
    have ht : InSq μ X (S *ᵥ Pi.single i 1) := by
      rw [InSq, mulVec_mulVec _ _ S, hs, mulVec_mulVec, h, zero_mulVec]
    rw [zero_mulVec, ← hs, ← mulVec_mulVec]
    exact hr.killed_cas (hr.sq_killed ht)
  have hc : cas μ X ∈ factors μ X :=
    ⟨1,fun _ _ => by rw [one_mul,mul_one],mul_one _⟩
  obtain ⟨P,hp⟩ := LinearMap.injective_iff_surjective.mp hi ⟨_,hc⟩
  obtain ⟨T,hT,he⟩ := P.property
  exact ⟨T,hT,by rw [he]; exact congrArg Subtype.val hp⟩

theorem RootRep.proj (hr : RootRep μ X) (hT : Central X T)
    (he : cas μ X * (cas μ X * T) = cas μ X) :
    LinearMap.IsProj (killed X) (1 - cas μ X * T).toLin' where
  map_mem v := by
    apply hr.sq_killed
    have h : cas μ X * (1 - cas μ X * T) = 0 := by rw [mul_sub,mul_one,he,sub_self]
    rw [InSq, Matrix.toLin'_apply, mulVec_mulVec v, h, zero_mulVec, mulVec_zero]
  map_id v hv := by
    have h : T *ᵥ v ∈ killed X := by
      intro a ha
      rw [mulVec_mulVec, ← hT a ha, ← mulVec_mulVec, hv a ha, mulVec_zero]
    rw [Matrix.toLin'_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, hr.killed_cas h, sub_zero]

theorem RootRep.proj_trace (hr : RootRep μ X) (hT : Central X T)
    (he : cas μ X * (cas μ X * T) = cas μ X) :
    (1 - cas μ X * T).trace = (Module.finrank K (killed X) : K) := by
  rw [← Matrix.trace_toLin'_eq]
  exact (hr.proj hT he).trace

theorem RootRep.proj_weight (hr : RootRep μ X) (hT : Central X T)
    (he : cas μ X * (cas μ X * T) = cas μ X) (i : ι)
    (h : (1 - cas μ X * T) i i ≠ 0) : μ i = 0 := by
  have hi := (hr.proj hT he).map_mem (Pi.single i 1)
  exact hr.zero_weight hi i (by
    rw [Matrix.toLin'_apply, mulVec_single_one]
    exact h)

end AQ.Weyl
