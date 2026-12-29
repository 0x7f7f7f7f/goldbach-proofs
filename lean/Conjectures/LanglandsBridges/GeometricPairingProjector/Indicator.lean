import Mathlib

open scoped Classical

namespace GeoProj

theorem indicator (k Ω S : Type*) [Field k] [CharZero k] [Fintype Ω] [Fintype S]
    (o : Ω) (n : ℕ) (d : S → ℕ) (m : Ω → S → ℕ) (q t : Ω → k)
    (ht : ∀ w, t w = if w = o then 1 else 0)
    (hd : ∀ i, 0 < d i) (hm : ∀ w, ∑ i, d i * m w i = n)
    (hq : ∀ w, m w = m o → q w = t w) :
    ∃ (a : List (Ω → k)) (c : k), a.length ≤ n ∧
      (∀ f ∈ a, ∃ (i : S) (r : k), f = fun w => (m w i : k) - r) ∧
      t = c • (q * a.prod) := by
  let I := Σ i : S, Fin (m o i)
  let F : I → Ω → k := fun j w => (m w j.1 : k) - (j.2.val : k)
  let a := (Finset.univ : Finset I).toList.map F
  have ha (w : Ω) : a.prod w = ∏ j : I, F j w := by
    unfold a
    rw [Finset.prod_map_toList, Finset.prod_apply]
  have ho : a.prod o ≠ 0 := by
    rw [ha]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact sub_ne_zero.mpr (fun h => (ne_of_gt j.2.isLt) (Nat.cast_injective (R := k) h))
  refine ⟨a, (a.prod o)⁻¹, ?_, ?_, ?_⟩
  · simp only [a, List.length_map, Finset.length_toList, Finset.card_univ, I,
      Fintype.card_sigma, Fintype.card_fin]
    rw [← hm o]
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hd i)
  · intro f hf
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨j.1, (j.2.val : k), rfl⟩
  · funext w
    rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    by_cases hw : w = o
    · subst w
      rw [hq o rfl, ht, ite_eq_left rfl, one_mul, inv_mul_cancel₀ ho]
    rw [ht, ite_eq_right hw]
    by_cases he : m w = m o
    · rw [hq w he, ht, ite_eq_right hw, zero_mul, mul_zero]
    have hlt : ∃ i, m w i < m o i := by
      by_contra! h
      apply he
      funext i
      apply le_antisymm _ (h i)
      by_contra! h'
      have hh : (∑ j, d j * m o j) < ∑ j, d j * m w j :=
        Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (h j))
          ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left h' (hd i)⟩
      rw [hm, hm] at hh
      exact lt_irrefl n hh
    obtain ⟨i, hi⟩ := hlt
    have hz : a.prod w = 0 := by
      rw [ha]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, ⟨m w i, hi⟩⟩ : I)) (sub_self _)
    rw [hz, mul_zero, mul_zero]

end GeoProj
