import Mathlib
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem raisingExpansion (E H X : Module.End ℂ V)
    (ex : ∀ v, E (X v) = X (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (k : ℕ) (v : V) :
    (E ^ (k+1)) (X v) = X ((E ^ (k+1)) v) +
      ((k : ℂ)+1) • (H ((E ^ k) v) - (k : ℂ) • (E ^ k) v) := by
  induction k with
  | zero => simp [ex]
  | succ k ih =>
    rw [pow_succ' E (k+1), mul_apply_eq_comp, ih, map_add, ex, map_smul,
      map_sub, eh, map_smul, mul_apply_eq_comp, pow_succ' E k,
      mul_apply_eq_comp, Nat.cast_succ]
    module

theorem noNegativeTwo (E H X : Module.End ℂ V)
    (ex : ∀ v, E (X v) = X (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hn : IsNilpotent E) (v : V) (hv : E v = 0)
    (h : H v = (-2 : ℂ) • v) : v = 0 := by
  have lift (k : ℕ) : ∃ w : V, (E ^ k) w = v := by
    induction k with
    | zero => exact ⟨v, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      have hh := raisingExpansion E H X ex eh k w
      have hz : (E ^ (k+1)) w = 0 := by rw [pow_succ', mul_apply_eq_comp, hw, hv]
      rw [hw, hz, map_zero, zero_add, h, ← sub_smul, smul_smul] at hh
      let c : ℂ := ((k : ℂ)+1) * (-2 - (k : ℂ))
      have hc : c ≠ 0 := by
        unfold c
        apply mul_ne_zero
        · exact_mod_cast (show k + 1 ≠ 0 by omega)
        · rw [sub_eq_add_neg, ← neg_add]; exact neg_ne_zero.mpr (by exact_mod_cast (show 2 + k ≠ 0 by omega))
      exact ⟨c⁻¹ • X w, by rw [map_smul, hh]; exact inv_smul_smul₀ hc v⟩
  obtain ⟨k,hk⟩ := hn
  obtain ⟨w,hw⟩ := lift k
  rw [← hw,hk]
  rfl

end
end ResearchSupport.Defs.Ramanujan
