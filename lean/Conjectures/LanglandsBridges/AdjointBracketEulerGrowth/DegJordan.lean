import Mathlib

/-! The Jordan semisimple part of a derivation is a derivation. In the
generalized weight decomposition, brackets add weights. This uses the
ordinary semisimple part, over the given algebraically closed field. -/

noncomputable section
open Module
namespace ABEG

variable {K V : Type} [Field K] [LieRing V] [LieAlgebra K V]

private theorem gen_lie (T : Module.End K V)
    (hder : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆)
    {a b : K} {x y : V} (hx : x ∈ T.maxGenEigenspace a)
    (hy : y ∈ T.maxGenEigenspace b) : ⁅x,y⁆ ∈ T.maxGenEigenspace (a+b) := by
  obtain ⟨m,hm⟩ := (T.mem_maxGenEigenspace a x).mp hx
  obtain ⟨n,hn⟩ := (T.mem_maxGenEigenspace b y).mp hy
  clear hx hy
  induction m generalizing x n y with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at hm
    rw [hm, zero_lie]
    exact Submodule.zero_mem _
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hn
      rw [hn, lie_zero]
      exact Submodule.zero_mem _
    | succ n ih' =>
      have hp : (T - (a+b) • 1) ⁅x,y⁆ =
          ⁅(T - a • 1) x,y⁆ + ⁅x,(T - b • 1) y⁆ := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hder,
          sub_lie, lie_sub, smul_lie, lie_smul, add_smul, LinearMap.add_apply]
        abel
      have hu : (T - (a+b) • 1) ⁅x,y⁆ ∈ T.maxGenEigenspace (a+b) := by
        rw [hp]
        apply Submodule.add_mem
        · exact ih (x := (T - a • 1) x) (by rw [pow_succ, mul_apply_eq_comp] at hm; exact hm) _ hn
        · exact ih' (y := (T - b • 1) y) (by rw [pow_succ, mul_apply_eq_comp] at hn; exact hn)
      obtain ⟨k,hk⟩ := (T.mem_maxGenEigenspace _ _).mp hu
      apply (T.mem_maxGenEigenspace _ _).mpr
      exact ⟨k+1,by rw [pow_succ,mul_apply_eq_comp]; exact hk⟩

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem semisimple_derivation (T S N : Module.End K V)
    (hder : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆)
    (ht : T = N + S) (hs : S.IsSemisimple) (hn : IsNilpotent N) (hc : Commute N S) :
    ∀ x y, S ⁅x,y⁆ = ⁅S x,y⁆ + ⁅x,S y⁆ := by
  have he {a : K} {x : V} (hx : x ∈ T.maxGenEigenspace a) : S x = a • x := by
    apply Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hx
    · rw [ht]
      exact hc.add_left (Commute.refl S)
    · exact hs.isFinitelySemisimple
    · rwa [ht,add_sub_cancel_right]
  have hall (x : V) : x ∈ ⨆ a, T.maxGenEigenspace a := by
    rw [T.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  intro x y
  refine Submodule.iSup_induction (motive := fun x => S ⁅x,y⁆ = ⁅S x,y⁆ + ⁅x,S y⁆)
    _ (hall x) ?_ (by simp) ?_
  · intro a u hu
    refine Submodule.iSup_induction (motive := fun y => S ⁅u,y⁆ = ⁅S u,y⁆ + ⁅u,S y⁆)
      _ (hall y) ?_ (by simp) ?_
    · intro b v hv
      rw [he (gen_lie T hder hu hv),he hu,he hv,add_smul,smul_lie,lie_smul]
    · intro v w hv hw
      rw [lie_add,map_add,hv,hw,map_add,lie_add,lie_add]
      abel
  · intro v w hv hw
    rw [add_lie,map_add,hv,hw,map_add,add_lie,add_lie]
    abel

end ABEG
