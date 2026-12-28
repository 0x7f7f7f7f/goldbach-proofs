import Conjectures.TriangleLogSaving.Rv01.Layers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace TriangleRv01
open Filter

namespace EventuallyFor
variable {P R : Case → Prop}

theorem and (hp : EventuallyFor P) (hr : EventuallyFor R) : EventuallyFor fun c => P c ∧ R c := by
  intro Q hQ
  obtain ⟨N,hn⟩ := hp Q hQ
  obtain ⟨M,hm⟩ := hr Q hQ
  exact ⟨max N M, fun c hc he hk =>
    ⟨hn _ hc he (le_trans (le_max_left _ _) hk), hm _ hc he (le_trans (le_max_right _ _) hk)⟩⟩

theorem imp (hp : EventuallyFor P) (h : ∀ c, c.Legal → P c → R c) : EventuallyFor R := by
  intro Q hQ
  obtain ⟨N,hn⟩ := hp Q hQ
  exact ⟨N, fun c hc he hk => h _ hc (hn _ hc he hk)⟩

private theorem of_pow {x y : ℝ} {n : ℕ} (hy : 0 ≤ y) (hn : n ≠ 0) (h : x^n ≤ y^n) : x ≤ y :=
  le_of_not_gt (fun hx => (not_lt.mpr h) (pow_lt_pow_left₀ hx hy hn))

theorem base (A : ℝ) : EventuallyFor fun c => A ≤ c.b.x := by
  intro _ _
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hn⟩ := eventually_atTop.mp <| h.eventually (eventually_ge_atTop (A ^ (2400000:ℕ)))
  refine ⟨N, fun c hc _ hk => ?_⟩
  have hs : A ^ (2400000:ℕ) ≤ c.H := hn c.K hk
  rw [hc.scale, Osc.Base.w, show (2400000 : ℤ) = ↑(2400000:ℕ) from rfl, zpow_natCast] at hs
  exact of_pow (n:=2400000) (le_trans (by norm_num : (0:ℝ) ≤ 2) c.b.large) (by decide) hs

theorem log (A : ℝ) : EventuallyFor fun c => A ≤ c.H := by
  intro _ _
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hn⟩ := eventually_atTop.mp <| h.eventually (eventually_ge_atTop A)
  exact ⟨N, fun c _ _ hk => hn c.K hk⟩

end EventuallyFor

namespace Case
variable {c : Case}

theorem Legal.actual_pos (h : c.Legal) : 0 < c.actual :=
  inv_pos.mpr <| Real.sqrt_pos.mpr <| Nat.cast_pos.mpr h.prime.pos

theorem Legal.actual_sq (_h : c.Legal) : c.actual ^ 2 = (c.p:ℝ)⁻¹ := by
  rw [actual, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Legal.actual_le (h : c.Legal) : c.actual ≤ 3/5 := by
  have hp : 3 ≤ (c.p:ℝ) := by exact_mod_cast (show 3 ≤ c.p by have := h.lo; have := h.next; omega)
  have hs : c.actual ^ 2 ≤ (1:ℝ)/3 := by
    rw [h.actual_sq, one_div]
    exact (inv_anti₀ (by norm_num) hp)
  nlinarith
end Case
end TriangleRv01
