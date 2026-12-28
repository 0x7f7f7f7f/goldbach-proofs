import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Pim

-- The adjugate torsion argument adapts allezgavin's TorExt.detFin.
theorem lattice : ∀ (l n r:ℕ) (s:(Fin l → ℤ) →ₗ[ℤ] (Fin n → ℤ))
 (t:(Fin l → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (α:Fin n → Fin l → ℤ),
 let A:=Submodule.span ℤ (Set.range α)
 let u:=s.prod t
 let H:=LinearMap.range u
 let res:=-(H.mkQ.comp (LinearMap.inr ℤ (Fin n → ℤ) (Fin r → ℤ)))
 Function.Surjective s → Function.Surjective t →
 (∀ x,t x=0 ↔ ∃ N:ℕ,0<N ∧ (N:ℤ) • x∈A) →
 Matrix.det (fun i j:Fin n => s (α j) i)≠0 →
 Function.Injective u ∧ Finite (((Fin n → ℤ)×(Fin r → ℤ))⧸H) ∧
 Function.Surjective res ∧ ∀ (k:ℕ)
 (σ:Fin k → ((Fin n → ℤ)×(Fin r → ℤ))⧸H),
 ∃ χ:Fin k → Fin r → ℤ,∀ i,res (χ i)=σ i := by
  intro l n r s t α A u H res hs ht hker hd
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => s (α j) i
  change M.det ≠ 0 at hd
  have mat (c : Fin n → ℤ) : s (∑ j, c j • α j) = M.mulVec c := by
    rw [map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M, mul_comm]
  have inj : Function.Injective u := by
    intro x y he
    have hz : u (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hs0 : s (x-y) = 0 := congrArg Prod.fst hz
    have ht0 : t (x-y) = 0 := congrArg Prod.snd hz
    obtain ⟨N,hN,hA⟩ := (hker _).mp ht0
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hA
    have hmc := mat c
    rw [hc, map_smul, hs0, smul_zero] at hmc
    have hadj := congrArg M.adjugate.mulVec hmc.symm
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    have hcz := (smul_eq_zero.mp hadj).resolve_left hd
    rw [hcz] at hc
    simp only [Pi.zero_apply, zero_smul, sum_const_zero] at hc
    exact sub_eq_zero.mp ((smul_eq_zero.mp hc.symm).resolve_left (by positivity))
  have fin : Finite (((Fin n → ℤ) × (Fin r → ℤ)) ⧸ H) := by
    apply Module.finite_of_fg_torsion
    intro y
    obtain ⟨⟨a,b⟩,rfl⟩ := H.mkQ_surjective y
    obtain ⟨x,hx⟩ := ht b
    refine ⟨⟨M.det, mem_nonZeroDivisors_of_ne_zero hd⟩, ?_⟩
    change M.det • H.mkQ (a,b) = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let c := M.adjugate.mulVec (a - s x)
    let z := ∑ j, c j • α j
    have hsz : s z = M.det • (a - s x) := by
      rw [show s z = M.mulVec c from mat c]
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have htz : t z = 0 := (hker z).mpr ⟨1, by decide, by
      rw [Nat.cast_one, one_smul]
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c,rfl⟩⟩
    refine ⟨z + M.det • x, Prod.ext ?_ ?_⟩
    · change s (z + M.det • x) = M.det • a
      rw [map_add, map_smul, hsz, smul_sub, sub_add_cancel]
    · change t (z + M.det • x) = M.det • b
      rw [map_add, map_smul, htz, hx, zero_add]
  have sur : Function.Surjective res := by
    intro y
    obtain ⟨⟨a,b⟩,rfl⟩ := H.mkQ_surjective y
    obtain ⟨x,hx⟩ := hs a
    refine ⟨t x - b, ?_⟩
    change -H.mkQ (0,t x - b) = H.mkQ (a,b)
    rw [← map_neg, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change s x = a - -0
      simp [hx]
    · change t x = b - -(t x - b)
      abel
  exact ⟨inj, fin, sur, fun _ σ => Classical.axiomOfChoice (fun i => sur (σ i))⟩

end Pim
