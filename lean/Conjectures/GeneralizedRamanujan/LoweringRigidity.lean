import Mathlib

theorem Conjectures.GeneralizedRamanujan.LoweringRigidity : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L), IsSl2Triple h e f → (∀ b, IsSl2Triple h e b → b = f) ∧ ∀ (σ : L ≃ₗ⁅ℂ⁆ L) (z : ℂˣ), σ h = h → σ e = (z : ℂ) • e → σ f = (↑z⁻¹ : ℂ) • f) := by
  -- Weil compatibility in volume II V5, using Mathlib's primitive vector theorem.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336
  intro L _ _ _ h e f t
  have un : ∀ b, IsSl2Triple h e b → b = f := by
    intro b s
    by_contra hn
    have p : t.HasPrimitiveVectorWith (b-f) (-2 : ℂ) := by
      refine ⟨sub_ne_zero.mpr hn, ?_, ?_⟩
      · rw [lie_sub, s.lie_h_f_nsmul, t.lie_h_f_nsmul, neg_smul, smul_sub]
        simp only [two_smul]
        abel
      · rw [lie_sub, s.lie_e_f, t.lie_e_f, sub_self]
    obtain ⟨n, he⟩ := p.exists_nat
    have hr := congrArg Complex.re he
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨un, ?_⟩
  intro σ z hh he
  have eq : (z : ℂ) • σ f = f := by
    apply un
    refine ⟨t.h_ne_zero, ?_, t.lie_h_e_nsmul, ?_⟩
    · rw [lie_smul, ← smul_lie, ← he, ← σ.map_lie, t.lie_e_f, hh]
    · have w := congrArg σ t.lie_h_f_nsmul
      rw [σ.map_lie, hh, map_neg, map_nsmul] at w
      rw [lie_smul, w, smul_neg, smul_comm]
  calc
    σ f = (↑z⁻¹ : ℂ) • ((z : ℂ) • σ f) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [eq]
