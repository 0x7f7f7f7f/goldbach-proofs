import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Bounds

noncomputable section
open scoped Classical
namespace EFC

variable {a b : L}

-- Pairing with the highest root of the Levi bounds all six simple pairings at once.
private theorem lowest_linear (b : L)
    (h : ∀ i : Fin 6, ip (e i.castSucc) b ≤ 0)
    (hβ : -1 ≤ ip beta b) (hb : -1 ≤ b 6 ∧ b 6 ≤ 1) :
    b = 0 ∨ b = -theta ∨ b = e 6 := by
  have h₀ : ip (e 0) b ≤ 0 := h 0
  have h₁ : ip (e 1) b ≤ 0 := h 1
  have h₂ : ip (e 2) b ≤ 0 := h 2
  have h₃ : ip (e 3) b ≤ 0 := h 3
  have h₄ : ip (e 4) b ≤ 0 := h 4
  have h₅ : ip (e 5) b ≤ 0 := h 5
  have he : ip beta b = 3 * ip (e 0) b + 2 * ip (e 1) b + 2 * ip (e 2) b +
      ip (e 3) b + 2 * ip (e 4) b + ip (e 5) b := by
    simp [ip, D, beta, e, Fin.sum_univ_succ]
    ring
  have hzero : ip (e 0) b = 0 ∧ ip (e 1) b = 0 ∧ ip (e 2) b = 0 ∧ ip (e 4) b = 0 := by
    omega
  have halt : (ip (e 3) b = 0 ∧ ip (e 5) b = 0) ∨
      (ip (e 3) b = -1 ∧ ip (e 5) b = 0) ∨
      (ip (e 3) b = 0 ∧ ip (e 5) b = -1) := by omega
  have lin : ∀ z w : ℤ, ip (e 3) b = z → ip (e 5) b = w →
      -1 ≤ z - w → z - w ≤ 1 → b = z • theta + (-w) • e 6 := by
    intro z w hz hw hl hu
    clear h₀ h₁ h₂ h₃ h₄ h₅ he halt hβ h
    simp [ip, D, e] at hzero hz hw
    -- The degree and the difference of the two remaining pairings agree modulo three.
    have hcong : b 6 - (z - w) = 3 * (b 6 + z + w - b 3) := by omega
    have h6 : b 6 = z - w := by omega
    funext i
    fin_cases i <;> simp [theta, e] <;> omega
  rcases halt with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · left
    simpa using lin 0 0 hp hq (by decide) (by decide)
  · right; left
    simpa using lin (-1) 0 hp hq (by decide) (by decide)
  · right; right
    simpa using lin 0 (-1) hp hq (by decide) (by decide)

theorem lowest_iff (hb : Rt b) :
    (∀ i : Fin 6, ip (e i.castSucc) b ≤ 0) ↔ (b = -theta ∨ b = -beta ∨ b = e 6) := by
  constructor
  · intro h
    by_cases hm : b = -beta
    · exact Or.inr (Or.inl hm)
    have hn : b ≠ beta := by
      rintro rfl
      exact (show ¬ ip (e 1) beta ≤ 0 by decide +kernel) (h 1)
    have hβ := (ip_bound rt_beta hb hn hm).1
    rcases lowest_linear b h hβ (degree_bound hb) with he | he | he
    · exact (rt_ne_zero hb he).elim
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
  · rintro (rfl | rfl | rfl) <;> decide +kernel

theorem lowest_ip (hb : Rt b) (h : b = -theta ∨ b = -beta ∨ b = e 6)
    (ha : Rt a) (hz : a 6 = 0) (hn : ht a < 0) : 0 ≤ ip a b := by
  have hl := (lowest_iff hb).mpr h
  let f : L →+ ℤ := ⟨⟨fun x => ip x b, ip_zero_left b⟩, fun x y => ip_add_left x y b⟩
  have hs : ∑ i : I, a i • e i = a := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  change 0 ≤ f a
  conv_rhs => rw [← hs, map_sum, Fin.sum_univ_castSucc]
  rw [show Fin.last 6 = (6 : I) by rfl, hz, zero_smul, map_zero, add_zero]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  exact mul_nonneg_of_nonpos_of_nonpos (rt_neg_coord ha hn _) (hl i)

end EFC
