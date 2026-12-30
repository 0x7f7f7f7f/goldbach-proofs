import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.CharZero.Defs

theorem Conjectures.LanglandsBridges.DanusWhittakerAverageCorner : (by
  classical
  exact
    ∀ (k H A : Type) [Field k] [CharZero k] [Group H] [Fintype H]
      [Ring A] [Algebra k A] (a : H →* A) (μ : A →ₐ[k] k),
      Submodule.span k (Set.range a) = ⊤ → (∀ h, μ (a h) = 1) →
      let e := (Fintype.card H : k)⁻¹ • ∑ h, a h
      e ≠ 0 ∧ e * e = e ∧ (∀ x, e * x = μ x • e ∧ x * e = μ x • e) ∧
        Set.range (fun x : A => e * x * e) = Set.range (fun t : k => t • e)) := by
  classical
  intro k H A _ _ _ _ _ _ a μ hs ha e
  have he : μ e = 1 := by
    have hn : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [e,map_smul,ha,smul_eq_mul,hn]
  have act (x : A) : e * x = μ x • e ∧ x * e = μ x • e := by
    have hx : x ∈ Submodule.span k (Set.range a) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      rw [ha,one_smul]
      unfold e
      constructor
      · rw [smul_mul_assoc,Finset.sum_mul]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun i => (map_mul a i h).symm)
      · rw [mul_smul_comm,Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun i => (map_mul a h i).symm)
    | zero => simp
    | add x y _ _ h g => simp [mul_add,add_mul,h.1,h.2,g.1,g.2,add_smul]
    | smul t x _ h => simp [h.1,h.2,smul_smul]
  have ee := (act e).1
  rw [he,one_smul] at ee
  refine ⟨fun h => ?_,ee,act,Set.ext fun z => ⟨?_,?_⟩⟩
  · rw [h,map_zero] at he; exact zero_ne_one he
  · rintro ⟨x,rfl⟩
    exact ⟨μ x, by simp only; rw [(act x).1,smul_mul_assoc,ee]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t • e, by simp [ee]⟩
