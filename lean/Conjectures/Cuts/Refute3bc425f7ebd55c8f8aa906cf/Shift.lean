import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Finite translation equations. The top part of an equation annihilating
a finitely supported function also annihilates it. We use the adjoint of
the equation, which commutes with all the translations. -/

namespace TilingPlane
open Function Finset

variable {G I J : Type} [AddCommGroup G] [Fintype I] [Fintype J]

def spread (u : I → G) (c : I → ℤ) (f : G → ℤ) (x : G) : ℤ :=
  ∑ i, c i * f (x - u i)

lemma spread_finite (u : I → G) (c : I → ℤ) {f : G → ℤ}
    (hf : HasFiniteSupport f) : HasFiniteSupport (spread u c f) := by
  classical
  have hs : (⋃ i, {x | f (x - u i) ≠ 0}).Finite := by
    apply Set.finite_iUnion
    intro i
    exact HasFiniteSupport.comp_of_injective (Equiv.subRight (u i)).injective hf
  apply hs.subset
  intro x hx
  by_contra he
  apply hx
  apply sum_eq_zero
  intro i _
  have a : f (x - u i) = 0 := by
    by_contra h
    exact he (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [a, mul_zero]

lemma spread_swap (u : I → G) (c : I → ℤ) (v : J → G) (d : J → ℤ)
    (f : G → ℤ) (x : G) :
    spread u c (spread v d f) x = spread v d (spread u c f) x := by
  simp only [spread, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [sub_right_comm, mul_left_comm]

lemma spread_inner (u : I → G) (c : I → ℤ) (f : G → ℤ) {g : G → ℤ}
    (hg : HasFiniteSupport g) :
    (∑ᶠ x, spread u c f x * g x) =
      ∑ᶠ x, f x * spread (fun i => -u i) c g x := by
  simp only [spread, sum_mul, Finset.mul_sum, sub_neg_eq_add]
  rw [finsum_sum_comm, finsum_sum_comm]
  · apply sum_congr rfl
    intro i _
    rw [← finsum_comp_equiv (Equiv.addRight (u i))]
    apply finsum_congr
    intro x
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  · intro i _
    have hk : HasFiniteSupport (fun x => g (x + u i)) :=
      HasFiniteSupport.comp_of_injective (Equiv.addRight (u i)).injective hg
    exact (hk.mul_right (fun _ => c i)).mul_right f
  · intro i _
    exact hg.mul_right (fun x => c i * f (x - u i))

lemma spread_adjoint (u : I → G) (c : I → ℤ) {f : G → ℤ}
    (hf : HasFiniteSupport f) (h : ∀ x, spread u c f x = 0) :
    ∀ x, spread (fun i => -u i) c f x = 0 := by
  let g := spread (fun i => -u i) c f
  have hg := spread_finite (fun i => -u i) c hf
  have e : ∀ x, spread u c g x = 0 := by
    intro x
    unfold g
    rw [spread_swap]
    exact sum_eq_zero (fun i _ => by rw [h, mul_zero])
  have b := spread_inner u c g hf
  change _ = ∑ᶠ x, g x * g x at b
  simp only [e, zero_mul, finsum_zero] at b
  intro x
  change g x = 0
  by_contra hn
  have hp := finsum_pos (f := fun y => g y * g y) (fun y => mul_self_nonneg _)
    ⟨x, mul_self_pos.mpr hn⟩ (hg.mul_left g)
  exact hp.ne' b.symm

theorem spread_peak (u : I → G) (c : I → ℤ) {f : G → ℤ}
    (hf : HasFiniteSupport f) (h : ∀ x, spread u c f x = 0)
    (w : G →+ ℝ) (a : ℝ) (hb : ∀ i, w (u i) ≤ a) :
    ∀ x, (∑ i, if w (u i) = a then c i * f (x - u i) else 0) = 0 := by
  classical
  let d (i : I) : ℤ := if w (u i) = a then c i else 0
  let g := spread u d f
  have hg : (support g).Finite := spread_finite u d hf
  have e : ∀ x, spread u c g x = 0 := by
    intro x
    unfold g
    rw [spread_swap]
    exact sum_eq_zero (fun i _ => by rw [h, mul_zero])
  have he := spread_adjoint u c hg e
  intro x
  suffices g x = 0 by simpa only [g, spread, d, ite_mul, zero_mul] using this
  by_contra hx
  obtain ⟨z,hz,hm⟩ := hg.toFinset.exists_min_image w
    ⟨x, hg.mem_toFinset.mpr hx⟩
  have hz' : g z ≠ 0 := hg.mem_toFinset.mp hz
  let k (y : G) := if w y = w z then g y else 0
  have hk : HasFiniteSupport k := by
    apply hg.subset
    intro y hy
    by_contra hn
    have hv : g y = 0 := not_ne_iff.mp hn
    exact hy (by simp [k,hv])
  have r : ∀ y, spread (fun i => -u i) d k y = 0 := by
    intro y
    by_cases hy : w y + a = w z
    · rw [← he y]
      apply sum_congr rfl
      intro i _
      simp only [sub_neg_eq_add, k, d, map_add]
      by_cases hi : w (u i) = a
      · simp [hi,hy]
      have he' : g (y + u i) = 0 := by
        by_contra hw
        have hv := hm _ (hg.mem_toFinset.mpr hw)
        rw [map_add] at hv
        exact (not_lt_of_ge hv) (by rw [← hy]; exact add_lt_add_right (lt_of_le_of_ne (hb i) hi) _)
      simp [hi,he']
    · apply sum_eq_zero
      intro i _
      by_cases hi : w (u i) = a
      · simp [k,map_add,hi,hy]
      simp [d,hi]
  have b := spread_inner u d f hk
  change (∑ᶠ y, g y * k y) = _ at b
  simp only [r, mul_zero, finsum_zero] at b
  have hp := finsum_pos (f := fun y => g y * k y)
    (fun y => by unfold k; split <;> simp [mul_self_nonneg])
    ⟨z, by simpa [k] using (mul_self_pos.mpr hz')⟩ (hk.mul_right g)
  exact hp.ne' b

end TilingPlane
