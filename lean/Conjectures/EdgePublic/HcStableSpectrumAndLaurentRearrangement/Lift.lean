import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Stable

theorem liftP {V:Type} [AddCommGroup V] [Module ℂ V]
    (B:Module.End ℂ V) (R:Submodule ℂ V) (N m : ℕ)
    (a:Fin (N+1) → ℂ) (ha : ∀ i, a i ≠ 0) (hr: ∀ x, (B^m) x ∈ R)
    (Q:Fin (N+1) → (R →ₗ[ℂ] V)) (he:∀ i x, Q i x ∈ R ∧ B (Q i x) = a i • Q i x)
    (hs:∀ x : R, ∑ i, Q i x = (x:V)) :
    ∃ P:Fin (N+1) → Module.End ℂ V,
      (∀ i x, P i x∈R ∧ B (P i x)=a i • P i x) ∧
      (∀ x, (B^m) (x-∑ i,P i x)=0) ∧
      ∀ n≥m, ∀ x, (B^n) x=∑ i,(a i)^n • P i x := by
  let U := (B^m).codRestrict R hr
  let P : Fin (N+1) → Module.End ℂ V := fun i => ((a i)^m)⁻¹ • (Q i).comp U
  have eig (i) (x) : P i x∈R ∧ B (P i x)=a i • P i x := by
    change ((a i)^m)⁻¹ • Q i (U x) ∈ R ∧ B (((a i)^m)⁻¹ • Q i (U x)) = a i • (((a i)^m)⁻¹ • Q i (U x))
    exact ⟨R.smul_mem _ (he i _).1, by rw [map_smul,(he i _).2,smul_comm]⟩
  have hp (i) (x) (n:ℕ) : (B^n) (P i x) = a i ^ n • P i x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, (eig i x).2, smul_smul, pow_succ]
  have hm (x : V) : (B^m) x = ∑ i, a i ^ m • P i x := by
    refine (hs (U x)).symm.trans (sum_congr rfl fun i _ => ?_)
    exact (smul_inv_smul₀ (pow_ne_zero m (ha i)) (Q i (U x))).symm
  refine ⟨P,eig,?_,?_⟩
  · intro x
    rw [map_sub, map_sum, hm]
    simp_rw [hp,sub_self]
  · intro n hn x
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,hp,smul_smul,mul_comm,pow_add]
end Stable
