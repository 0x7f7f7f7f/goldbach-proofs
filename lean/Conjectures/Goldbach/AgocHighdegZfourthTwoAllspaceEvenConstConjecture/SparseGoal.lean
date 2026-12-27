import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SparseOuter
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ChannelTest

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SparseOuter in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The contribution of all frequencies outside the bounded-denominator arcs. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Qrt2.Sparse
open Edge Fejer

def Saturated (t η τ : ℝ) (z : Triple) {m N T : ℕ} [NeZero m] [NeZero N]
    (j : Orders.Label m) (E : Finset (Freq N)) : Prop :=
  ∀ ξ ∈ E, 1-2*τ ≤ ‖Cell.adjusted z (poolLabel (Orders.labelMap m)) (pool3 t η T) ξ j‖

def Goal (t : ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η C δ : ℝ} {z : Triple} {m : ℕ} [NeZero m],
    0 < s → s ≤ 1/10^6 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 →
    0 < C → 0 < δ → z ≠ 0 →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ (j : Orders.Label m) (E : Finset (Freq N)),
        volume E ≤ (T:ℝ)^(-4+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Triple, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ

end Qrt2.Sparse

end
end
