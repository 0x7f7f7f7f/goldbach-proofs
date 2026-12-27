import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LiftRows
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.BoxAnchor

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LiftEstimate, revision 2e79e8c715 (Apache-2.0).

section

/-! The fixed modulus row estimate with constants uniform in the lift modulus. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Semi
open Edge Supply Orders Quartic3.Field Fejer

theorem profile_row {K ζ : ℝ} (hK : 0 < K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
      ∀ (D : Level) [Fintype (Residue.Ring D)], 0 < D → ∀ h : D ≤ mainModulus R,
      ∀ C η : ℝ, 0 < η → ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T<N →
      ∀ (x : Residue.Ring (mainModulus R)) (V : Finset Quad) (S : Grid N → ℂ),
      IsUnit x → V.Nonempty →
      (∀ v∈V, ∀ w∈V, ‖v-w‖ ≤ (T:ℝ)^(1-η)) →
      (∀ v∈V, ∀ w∈V, Residue.res (mainModulus R) v = Residue.res (mainModulus R) w) →
      (∀ I : Ideal O, Sieve.goodAt R ζ I → ∀ u : O ⧸ I,
        ((V.filter fun w => Ideal.Quotient.mk I (ofQuad w) = u).card:ℝ) ≤
          (K * (I.absNorm:ℝ)^(-(ζ/2)) + C / logSize T) * V.card) →
      Profile T h x S →
      share (mainModulus R) T * (𝔼 ξ : Freq N, ‖𝔼 v ∈ V, ξ (Edge.reduce N v)‖^2 *
        ‖Fejer.wave S ξ-(share (mainModulus R) T:ℂ)⁻¹ *
          Edge.wave (bulk (mainModulus R) T x) ξ‖^2) ≤ 0.72 := by
  filter_upwards [overlap_average hK hζ] with R hR
  intro hl D _ hd h C η hη
  let _ : NeZero (mainModulus R) := ⟨(mainModulus_pos R).ne'⟩
  filter_upwards [hR hl D hd h C, row_transfer (M:=mainModulus R) (1.65*(idx D:ℝ)) η hη,
    eventually_ge_atTop 1] with T ho ht hT
  intro N _ hN x V S hx hv hr hm hf hp
  apply ht hN x V S hv hr hm hp.support_bulk (hp.mass_total hN hd hx)
    (hp.moment_total hN hd)
  refine hp.row_mean hN hd hx V (fun v hv w hw => (hr v hv w hw).trans ?_) hm (ho V hv hf)
  simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (T:ℝ) by exact_mod_cast hT)
    (show 1-η ≤ 1 by linarith)

end Quartic3.Semi

end
end
