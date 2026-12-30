import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusTrialityInducedFaithfulness : (by
  classical
  exact
    ∀ (k G D V : Type) [Field k] [Group G] [Group D] [Fintype D]
      [AddCommGroup V] [Module k V] [Nontrivial V] [FiniteDimensional k V]
      (α : D →* MulAut G) (ρ : Representation k G V),
      Function.Injective ρ →
      ∃ σ : Representation k (SemidirectProduct G D α) (D → V),
        Function.Injective σ ∧
        (∀ g d (f : D → V) t, σ ⟨g,d⟩ f t = ρ (α t⁻¹ g) (f (d⁻¹ * t))) ∧
        Module.finrank k (D → V) = Fintype.card D * Module.finrank k V) := by
  classical
  intro k G D V _ _ _ _ _ _ _ _ α ρ hi
  let F (x : SemidirectProduct G D α) : Module.End k (D → V) := {
    toFun := fun f t => ρ (α t⁻¹ x.left) (f (x.right⁻¹ * t))
    map_add' := by intros;funext t;simp
    map_smul' := by intros;funext t;simp }
  let σ : Representation k (SemidirectProduct G D α) (D → V) := {
    toFun := F
    map_one' := by ext f t; simp [F]
    map_mul' := by
      intro x y
      apply LinearMap.ext
      intro f
      funext t
      change ρ (α t⁻¹ (x.left * α x.right y.left)) (f ((x.right*y.right)⁻¹*t)) = ρ (α t⁻¹ x.left) (ρ (α (x.right⁻¹*t)⁻¹ y.left) (f (y.right⁻¹*(x.right⁻¹*t))))
      rw [mul_inv_rev,mul_assoc,mul_inv_rev,inv_inv,map_mul α,map_mul,map_mul];rfl }
  refine ⟨σ,?_,fun g d f t => rfl,by rw [Module.finrank_pi_fintype];simp⟩
  intro x y e
  have val (f : D → V) : ρ x.left (f x.right⁻¹) = ρ y.left (f y.right⁻¹) := by
    have h : ρ (α (1:D)⁻¹ x.left) (f (x.right⁻¹*1)) = ρ (α (1:D)⁻¹ y.left) (f (y.right⁻¹*1)) :=
      congrFun (DFunLike.congr_fun e f) 1
    simpa using h
  have l : x.left = y.left := hi (LinearMap.ext fun v => val (fun _ => v))
  apply SemidirectProduct.ext l
  by_contra ne
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have a := val (fun d => if d = x.right⁻¹ then v else 0)
  have b : y.right⁻¹ ≠ x.right⁻¹ := fun h => ne (inv_injective h.symm)
  simp only [ite_true,ite_eq_right b,map_zero] at a
  apply hv
  have t := congrArg (ρ x.left⁻¹) a
  simpa [← Module.End.mul_apply,← map_mul] using t
