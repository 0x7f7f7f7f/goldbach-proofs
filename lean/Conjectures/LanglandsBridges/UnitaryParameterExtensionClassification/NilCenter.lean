import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Exponential

noncomputable section
open scoped Classical Matrix
namespace UPEC

open IsNilpotent

private theorem eq_zero_of_nil_exp_eq_one {R : Type} [Ring R] [Module ℚ R]
    {A : R} (hn : IsNilpotent A) (he : exp A = 1) : A = 0 := by
  suffices ∀ m : ℕ, A ^ (m + 1) = 0 → A = 0 from
    this _ (pow_eq_zero_of_le (Nat.le_succ _) (pow_nilpotencyClass hn))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have h2 : A ^ 2 • A ^ m = 0 := by
      rw [smul_eq_mul, ← pow_add, Nat.add_comm]
      exact hm
    have h := exp_smul_eq_sum h2 hn
    apply ih
    simpa [he, Finset.sum_range_succ, smul_eq_mul, pow_succ'] using h.symm

section

variable {k H : Type} [Field k] [CharZero k] [Group H] {n : ℕ}

private theorem exp_conjugate (ρ : Representation k H (Vec k n)) (g : H)
    {A : Module.End k (Vec k n)} (ha : IsNilpotent A) :
    exp (ρ g * A * ρ g⁻¹) = ρ g * exp A * ρ g⁻¹ :=
  exp_smul (ConjAct.toConjAct (ρ.asGroupHom g)) ha

omit [CharZero k] in
private theorem nil_end_pow {A : Module.End k (Vec k n)} (ha : IsNilpotent A) :
    A ^ n = 0 := by
  have h := LinearMap.aeval_self_charpoly A
  rw [ha.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at h
  simpa only [Vec, Module.finrank_pi, Fintype.card_fin] using h

end

theorem nilcenter_zero {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H] {n : ℕ}
    (r : H →* Mat k n) (hr : Red r) (W : Submodule k (Module.End k (Vec k n)))
    (hw : W ≤ tangSpace (matRep r))
    (hc : ∀ g : H, ∀ A ∈ W, matRep r g * A * matRep r g⁻¹ ∈ W)
    (hn : ∀ A ∈ W, IsNilpotent A) (hcomm : ∀ A ∈ W, ∀ B ∈ W, Commute A B) : W = ⊥ := by
  let e : Module.End k (Vec k n) ≃ₐ[k] Mat k n := LinearMap.toMatrixAlgEquiv'
  let N : Submonoid (Mat k n) :=
    { carrier := {x | ∃ A ∈ W, e (exp A) = x}
      one_mem' := ⟨0, W.zero_mem, by rw [exp_zero, map_one]⟩
      mul_mem' := by
        rintro _ _ ⟨A, ha, rfl⟩ ⟨B, hb, rfl⟩
        refine ⟨A + B, W.add_mem ha hb, ?_⟩
        rw [exp_add_of_commute (hcomm A ha B hb) (hn A ha) (hn B hb), map_mul] }
  have hN : ∀ x ∈ N, x⁻¹ ∈ N ∧ (x - 1) ^ n = 0 ∧
      (∀ p : MvPolynomial (Fin n × Fin n) k,
        (∀ h : H, MvPolynomial.eval (fun i => r h i.1 i.2) p = 0) →
        MvPolynomial.eval (fun i => x i.1 i.2) p = 0) := by
    rintro _ ⟨A, ha, rfl⟩
    refine ⟨⟨-A, W.neg_mem ha, ?_⟩, ?_, ?_⟩
    · exact (Matrix.inv_eq_left_inv
        (by rw [← map_mul, exp_neg_mul_exp_self (hn A ha), map_one])).symm
    · have hz := congrArg e (nil_end_pow (hn A ha).isNilpotent_exp_sub_one)
      rwa [map_pow, map_sub, map_one, map_zero] at hz
    · obtain ⟨X, rfl⟩ := mem_tangSpace.mp (hw ha)
      intro p hp
      exact X.exp_mem_closure r (hn _ ha) p hp
  have hconj : ∀ x ∈ N, ∀ g : H, r g * x * r g⁻¹ ∈ N := by
    rintro _ ⟨A, ha, rfl⟩ g
    refine ⟨_, hc g A ha, ?_⟩
    have he (h : H) : e (matRep r h) = r h :=
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' (r h)
    rw [exp_conjugate _ _ (hn A ha), map_mul, map_mul, he, he]
  rw [W.eq_bot_iff]
  intro A ha
  apply eq_zero_of_nil_exp_eq_one (hn A ha)
  apply e.injective
  rw [map_one]
  exact hr N hN hconj _ ⟨A, ha, rfl⟩

end UPEC
