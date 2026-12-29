import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepRetraction
import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepFace

noncomputable section
open scoped Classical
namespace HRC
open EIC (L I Rt Op ip weyl ht)
open ERL (F)

variable {k : Type} [Field k] [NeZero (2 : F k)]

/-- One highest-root step in a chosen chamber. If its displacement maximizes
the designated functional, the positive factor can also be chosen in the
integral subsystem on the exposed face. -/
theorem retract_step (l : List I) {g : Op (F k)} (hg : g ∈ Kgrp k) :
    ∃ c ∈ Kgrp k, ∃ ρ, (Rt ρ ∨ ρ = 0) ∧ ∃ u ∈ up k l,
      scale k theta * g = c * scale k ρ * u ∧
      ∀ {n : ℕ}, (n = 2 ∨ n = 3) → ∀ i : Fin n,
        (∀ b, Rt b → ht (weyl l b) < 0 → ip (lam i) b ≤ 0) →
        ip (lam i) ρ = (n : ℤ) + 1 →
        ∃ c' ∈ Kgrp k, ∃ u' ∈ Agroup n k, u' ∈ up k l ∧
          scale k theta * g = c' * scale k ρ * u' := by
  obtain ⟨c, hc, ρ, hρ, u, hu, he, hx⟩ := Step.retract l hg
  refine ⟨c, hc, ρ, hρ, u, hu, he, ?_⟩
  intro n hn i hl hm
  obtain ⟨d, hd, v, hv, hv', hj⟩ := Step.extreme hn i hl hρ hm hx
  refine ⟨c*d, (Kgrp k).mul_mem hc hd, v, hv, hv', ?_⟩
  rw [he, mul_assoc, hj]
  simp only [mul_assoc]

end HRC
