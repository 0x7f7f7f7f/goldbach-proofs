import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V215Part8DeterminantKillingTensor : (by
  classical
  exact
    ∀ (A J : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      [Fintype J] (wt : J → ℤ) (u : ℂ)
      (ad : A →ₗ[ℂ] Module.End ℂ A)
      (P : Module.End ℂ A →ₗ[ℂ] A)
      (D : A →ₗ[ℂ] Module.End ℂ A)
      (period : (A →ₗ[ℂ] Module.End ℂ A) →ₗ[ℂ] ℂ),
      let tr := LinearMap.trace ℂ A
      let kill := fun x y => tr (ad x * ad y)
      let C := P.comp D
      (∃ j, wt j ≠ 0) → u ≠ 0 →
      period D = u * ∑ j, (wt j : ℂ)^2 →
      (∀ x y, ad x y = -(ad y x)) →
      (∀ x y, ad (ad x y) = ad x * ad y - ad y * ad x) →
      (∀ x, (∀ y, kill x y = 0) → x = 0) →
      (∀ L : Submodule ℂ A, (∀ x y, y ∈ L → ad x y ∈ L) → L = ⊥ ∨ L = ⊤) →
      (∀ T : Module.End ℂ A, ∀ y, kill (P T) y = tr (T * ad y)) →
      (∀ x y, D x * ad y - ad y * D x = ad (D x y)) →
      (∀ x y, D (ad x y) = ad x * D y - D y * ad x) →
      (∀ x, D x = ad (C x)) ∧
      (∀ x y, C (ad x y) = ad x (C y)) ∧
      ∃ a : ℂ, a ≠ 0 ∧ C = a • (LinearMap.id : Module.End ℂ A) ∧
        ∀ (X Y Z : Type)
          [AddCommGroup X] [Module ℂ X]
          [AddCommGroup Y] [Module ℂ Y]
          [AddCommGroup Z] [Module ℂ Z]
          (b : A →ₗ[ℂ] X)
          (outer : Module.End ℂ A →ₗ[ℂ] Y)
          (act : (A →ₗ[ℂ] X) →ₗ[ℂ] Z)
          (post : Y →ₗ[ℂ] Z),
          (∀ M : Module.End ℂ A, (∀ x y, M (ad x y) = ad x (M y)) →
            act (b.comp M) = post (outer M)) →
          outer C = 0 → act b = 0) := by
  classical
  intro A J _ _ _ _ wt u ad P D period tr kill C hw hu hper _ hlie hk hirr hP hd he
  have hsum : (∑ j, (wt j : ℂ)^2) ≠ 0 := by
    obtain ⟨j,hj⟩ := hw
    have ht : 0 < ∑ j, (wt j)^2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
    exact_mod_cast ht.ne'
  have hn : D ≠ 0 := by
    intro heq
    rw [heq,map_zero] at hper
    exact mul_ne_zero hu hsum hper.symm
  have inj : Function.Injective ad := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hk
    intro z
    unfold kill
    rw [map_sub,hxy,sub_self,zero_mul,map_zero]
  have cycle (U V W : Module.End ℂ A) :
      tr ((U * V - V * U) * W) = tr (U * (V * W - W * V)) := by
    rw [sub_mul,mul_sub,map_sub,map_sub,mul_assoc,mul_assoc]
    exact congrArg (fun z => tr (U * (V * W)) - z)
      (by rw [← mul_assoc U W V]; exact LinearMap.trace_mul_comm ℂ V (U * W))
  have hD (x : A) : D x = ad (C x) := by
    apply LinearMap.ext
    intro y
    apply sub_eq_zero.mp
    apply hk
    intro z
    change tr (ad (D x y - ad (C x) y) * ad z) = 0
    rw [map_sub,sub_mul,map_sub,← hd,hlie,cycle,cycle]
    rw [← hlie]
    exact sub_eq_zero.mpr (hP (D x) (ad y z)).symm
  have hint (x y : A) : C (ad x y) = ad x (C y) := by
    apply inj
    rw [← hD,he,hD,hlie]
  have hc : C ≠ 0 := by
    intro hc
    apply hn
    apply LinearMap.ext
    intro x
    rw [hD,hc,LinearMap.zero_apply,map_zero]
    rfl
  haveI : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with h|h
    · exact (hc (LinearMap.ext (fun _ => Subsingleton.elim _ _))).elim
    · exact h
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue C
  have htop : Module.End.eigenspace C a = ⊤ := by
    apply (hirr _ ?_).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
    intro x y hy
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hint,Module.End.mem_eigenspace_iff.mp hy,map_smul]
  have heq : C = a • (LinearMap.id : Module.End ℂ A) := by
    apply LinearMap.ext
    intro x
    exact Module.End.mem_eigenspace_iff.mp (show x ∈ Module.End.eigenspace C a by rw [htop]; trivial)
  have ha0 : a ≠ 0 := by
    intro hz
    apply hc
    rw [heq,hz,zero_smul]
  refine ⟨hD,hint,a,ha0,heq,?_⟩
  intro X Y Z _ _ _ _ _ _ b outer act post hb ho
  have hh := hb C hint
  have hcomp : b.comp C = a • b := by
    apply LinearMap.ext
    intro x
    rw [heq,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply]
  rw [ho,map_zero,hcomp,map_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left ha0
