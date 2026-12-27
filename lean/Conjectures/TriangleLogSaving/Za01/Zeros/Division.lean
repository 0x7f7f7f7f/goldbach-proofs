import Conjectures.TriangleLogSaving.Za01.Basic

open Filter
open scoped Topology

namespace ZetaWindow

/- Cancel the same power in the local factorizations. The denominator of the
resulting quotient stays nonzero, even at the center of the neighborhood. -/
private theorem exists_local_quotient {F G : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z)
    (hfin : analyticOrderAt G z ≠ ⊤) (hle : analyticOrderAt G z ≤ analyticOrderAt F z) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧
      ∀ᶠ w in 𝓝 z, F w = q w * G w ∧ (w ≠ z → G w ≠ 0) := by
  obtain ⟨g, hg, hg0, hge⟩ := hG.analyticOrderAt_ne_top.mp hfin
  rw [← Nat.cast_analyticOrderNatAt hfin] at hle
  obtain ⟨f, hf, hfe⟩ := (natCast_le_analyticOrderAt hF).mp hle
  refine ⟨f / g, hf.div hg hg0, ?_⟩
  filter_upwards [hfe, hge, hg.continuousAt.eventually_ne hg0] with w hw gw hn
  rw [hw, gw, smul_eq_mul, smul_eq_mul, Pi.div_apply]
  constructor
  · rw [mul_left_comm, div_mul_cancel₀ _ hn]
  · exact fun h ↦ mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) hn

/-- Pointwise comparison of orders characterizes divisibility by an entire
function with finite orders. At each zero take the value of the local quotient.
Away from that zero it agrees with every other choice by cancellation. -/
theorem entire_quotient_iff_order {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hfin : ∀ z, analyticOrderAt G z ≠ ⊤) :
    (∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = Q z * G z) ↔
      ∀ z, analyticOrderAt G z ≤ analyticOrderAt F z := by
  constructor
  · rintro ⟨Q, hQ, h⟩ z
    have he : F = Q * G := funext h
    rw [he, analyticOrderAt_mul (hQ.analyticAt z) (hG.analyticAt z)]
    exact le_add_self
  · intro hle
    choose q hq hnear using fun z ↦
      exists_local_quotient (hF.analyticAt z) (hG.analyticAt z) (hfin z) (hle z)
    refine ⟨fun z ↦ q z z, fun z ↦ ?_, fun z ↦ (hnear z).self_of_nhds.1⟩
    apply (hq z).differentiableAt.congr_of_eventuallyEq
    filter_upwards [hnear z] with w hw
    change q w w = q z w
    by_cases h : w = z
    · rw [h]
    · exact mul_right_cancel₀ (hw.2 h) ((hnear w).self_of_nhds.1.symm.trans hw.1)

end ZetaWindow
