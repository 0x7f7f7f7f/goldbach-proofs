import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.QuadraticPerfectFieldRootCard : ∀ (K : Type) [Field K] [PerfectField K] (a b c : K), a ≠ 0 → discrim a b c = 0 → (∃ x : K, a * (x * x) + b * x + c = 0) ∧ Nat.card {x : K // a * (x * x) + b * x + c = 0} = 1 := by
  intro K _ _ a b c ha hd
  have hexists : ∃ x : K, a * (x * x) + b * x + c = 0 := by
    by_cases h2 : (2 : K) = 0
    · have hchar : CharP K 2 :=
        (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h2)
      have h4 : (4 : K) = 0 := by
        rw [show (4 : K) = 2 * 2 by ring, h2, zero_mul]
      have hb : b = 0 := by simpa [discrim, h4] using hd
      obtain ⟨x, hx⟩ : ∃ x : K, x ^ 2 = -c / a := surjective_frobenius K 2 _
      exact ⟨x, by rw [← sq, hx, hb]; field_simp; ring⟩
    have hne : NeZero (2 : K) := ⟨h2⟩
    exact ((discrim_eq_zero_iff ha).mp hd).exists
  obtain ⟨r, hr⟩ := hexists
  refine ⟨⟨r, hr⟩, ?_⟩
  have hfac : ∀ x : K, a * (x * x) + b * x + c = a * (x - r) * (x - (-b / a - r)) := by
    intro x
    field_simp
    linear_combination hr
  have hpair : {x : K | a * (x * x) + b * x + c = 0} = {r, -b / a - r} := by
    ext x
    simp [hfac x, ha, sub_eq_zero]
  have hother : r = -b / a - r := by
    have e : 2 * a * r + b = a * (r - (-b / a - r)) := by
      field_simp
      ring
    have hiff : (r = -b / a - r ↔ discrim a b c = 0) := by
      rw [discrim_eq_sq_of_quadratic_eq_zero hr, e]
      simp [ha, sub_eq_zero]
    exact hiff.mpr hd
  change Set.ncard {x : K | a * (x * x) + b * x + c = 0} = 1
  rw [hpair, ← hother]
  simp
