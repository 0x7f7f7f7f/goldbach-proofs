import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AgocHighdegZfourthTwoAllspaceEvenConstConjecture development.
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Norm identities with names distinct from the quartic form identities. -/

theorem Quartic7.metric_neg {A : Type*} [SeminormedAddCommGroup A] (x : A) :
    ‖-x‖ = ‖x‖ := norm_neg x

theorem Quartic7.metric_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := norm_prod s f

end
