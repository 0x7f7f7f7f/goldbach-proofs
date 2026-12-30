import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusTerminalNormSum : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
      (N : E → k) (ψ : k → ℂ),
      (∀ x, (N x = 0 ↔ x = 0)) →
      (∀ b : k, b ≠ 0 → Fintype.card {x // N x = b} = Fintype.card k + 1) →
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 → (∃ t, ψ t ≠ 1) →
      ∀ a : k, a ≠ 0 → ∑ x : E, ψ (a * N x) = -(Fintype.card k : ℂ)) := by
  classical
  intro k E _ _ _ _ N ψ hN0 hNcard hψadd hψ0 ⟨t, ht⟩ a ha
  have hsum_zero : (∑ b : k, ψ (a * b)) = 0 := by
    let u : k := a⁻¹ * t
    have hau : a * u = t := mul_inv_cancel_left₀ ha t
    have hmul : ψ (a * u) * (∑ b : k, ψ (a * b)) = ∑ b : k, ψ (a * b) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
      intro b
      simp [mul_add, hψadd]
    have hdiff : (ψ t - 1) * (∑ b : k, ψ (a * b)) = 0 := by
      rw [sub_mul, one_mul, ← hau, hmul, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht)
  have hsum_nz : (∑ b ∈ Finset.univ.erase (0 : k), ψ (a * b)) = -1 := by
    have h := Finset.add_sum_erase Finset.univ (fun b : k => ψ (a * b)) (Finset.mem_univ (0 : k))
    rw [mul_zero, hψ0, hsum_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hfib : (∑ x : E, ψ (a * N x)) =
      ∑ b : k, ∑ x ∈ Finset.univ.filter (fun x : E => N x = b), ψ (a * N x) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun x => ψ (a * N x))
  rw [hfib]
  have hterm : ∀ b : k,
      (∑ x ∈ Finset.univ.filter (fun x : E => N x = b), ψ (a * N x)) =
        ((Finset.univ.filter (fun x : E => N x = b)).card : ℂ) * ψ (a * b) := by
    intro b
    have hcongr : (∑ x ∈ Finset.univ.filter (fun x : E => N x = b), ψ (a * N x)) =
        ∑ _x ∈ Finset.univ.filter (fun x : E => N x = b), ψ (a * b) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : k))]
  have h0card : (Finset.univ.filter (fun x : E => N x = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun x : E => N x = 0) = {(0 : E)} := by
      ext x
      simp [hN0]
    rw [hset, Finset.card_singleton]
  have hnz_sum :
      (∑ b ∈ Finset.univ.erase (0 : k),
        ((Finset.univ.filter (fun x : E => N x = b)).card : ℂ) * ψ (a * b)) =
      ((Fintype.card k : ℂ) + 1) * (∑ b ∈ Finset.univ.erase (0 : k), ψ (a * b)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hbne : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hcard_b : (Finset.univ.filter (fun x : E => N x = b)).card = Fintype.card k + 1 := by
      rw [← Fintype.card_subtype]
      exact hNcard b hbne
    rw [hcard_b, Nat.cast_add, Nat.cast_one]
  rw [h0card, mul_zero, hψ0, Nat.cast_one, one_mul, hnz_sum, hsum_nz]
  ring
