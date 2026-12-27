import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.DrawLaw
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.EmpiricalPass

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from MainEstimate in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Fejer
open Edge Orders Supply

variable {t η κ d : ℝ} {z : Triple} {R T N E M : ℕ}

theorem Root.harvest_labels (r : Root t) (hη : regular η)
    (hsig : PrimarySignal r η (primary t η)) (E : ℕ) [NeZero E]
    (hM : 0 < M) (hz : z ≠ 0) {c : (Orders.Label E → ℂ) → ℝ}
    (hc : Marked.Cost (labelMap E) c) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
      ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε * logSize T) →
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
        Captured M ((T:ℝ)^(1-2*η)) H a κ d V
          (fun ξ => (1-5*η)*lift (min 1 (c (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)))) J := by
  let : TopologicalSpace (Orders.Label E) := ⊥
  let : DiscreteTopology (Orders.Label E) := ⟨rfl⟩
  let : MeasurableSpace (Orders.Label E) := borel _
  let : BorelSpace (Orders.Label E) := ⟨rfl⟩
  exact r.harvest_with_signal hη hsig (labelMap E) (labelMap_surjective E) hM hz hc hκ hd

theorem Root.polynomial_labels (r : Root t) (hη : regular η) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (E : ℕ) [NeZero E] (z : Triple),
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] {c : (Orders.Label E → ℂ) → ℝ}, Shape c →
      let b := Cell.adjusted (N := N) z (poolLabel (labelMap E)) (pool3 t η T)
      ∃ p : Freq N → ℝ, PolynomialInput (2*(T:ℝ)^(1-2*η)) B u
        (fun ξ => Approx.energy (b ξ)) p (fun ξ => discounted η (fun b => lift (min 1 (c b))) (b ξ)) := by
  obtain ⟨B,hB,h⟩ := r.polynomial_input hη hu hu'
  exact ⟨B,hB,fun E _ => h (labelMap E) (labelMap_surjective E)⟩

end Qrt2.Fejer
end
