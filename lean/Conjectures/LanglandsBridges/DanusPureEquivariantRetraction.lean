import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
/- Danus Langlands_function_fields_fact_graph, facts/22c509807493fe84.md L130. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Proof via the standard Maschke averaging argument. -/

theorem Conjectures.LanglandsBridges.DanusPureEquivariantRetraction : (by
  classical
  exact
    ∀ (k G A B C D : Type) [Field k] [CharZero k] [Group G] [Fintype G]
      [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
      (U : Representation k G A) (V : Representation k G B)
      (f : A →ₗ[k] B) (g : A ≃ₗ[k] C) (h : C →ₗ[k] D) (p : B →ₗ[k] D),
      (∀ a, p (f a) = h (g a)) → Function.Injective h →
      (∀ t x, f (U t x) = V t (f x)) →
      ∃ r : B →ₗ[k] A, (∀ a, r (f a) = a) ∧ ∀ t y, r (V t y) = U t (r y)) := by
  classical
  intro k G A B C D _ _ _ _ _ _ _ _ _ _ _ _ U V f g h p hp hh hf
  have inj : Function.Injective f := by
    intro a b e
    apply g.injective
    apply hh
    rw [← hp, ← hp, e]
  obtain ⟨s, hs⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hs' (a : A) : s (f a) = a := DFunLike.congr_fun hs a
  have hu (i j : G) (a : A) : U i (U j a) = U (i*j) a := by rw [map_mul]; rfl
  have hv (i j : G) (b : B) : V i (V j b) = V (i*j) b := by rw [map_mul]; rfl
  let r := (Fintype.card G : k)⁻¹ • ∑ i : G, (U i⁻¹).comp (s.comp (V i))
  refine ⟨r, ?_, ?_⟩
  · intro a
    have hn : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      ← hf, hs', hu, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]
  · intro t y
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ ?_
    intro i
    change U i⁻¹ (s (V i (V t y))) = U t (U (i*t)⁻¹ (s (V (i*t) y)))
    rw [hv,hu,mul_inv_rev,mul_inv_cancel_left]
