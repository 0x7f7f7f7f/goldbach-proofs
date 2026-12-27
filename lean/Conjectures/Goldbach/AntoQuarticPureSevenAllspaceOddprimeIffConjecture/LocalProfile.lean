import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProfileScatter
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.CoupledVolume

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! Continuity on one lift of a small-denominator arc. -/
open scoped Classical
noncomputable section
namespace Quartic7.Semi
open Edge Sparse

theorem major_phase {T N Q : ℕ} {D : Level} [NeZero N] {b : ℝ} {ξ : Freq N} {x y : Quad}
    (hd : D ≤ Supply.level Q.factorial) (hξ : major T b Q ξ) (he : Residue.res D x = Residue.res D y) :
    ‖ξ (reduce N x) - ξ (reduce N y)‖ ≤ 4*((T:ℝ)^b/T)*‖x-y‖ := by
  obtain ⟨ρ,hq,hr⟩ := hξ
  have hh := period_same (ρ:=ρ) (Nat.dvd_factorial (addOrderOf_pos ρ) hq)
    ((Residue.reduce_eq Q.factorial x y).mpr (hd ((Residue.res_eq D x y).mp he)))
  have hz : ρ (reduce N (x-y)) = 1 := by
    rw [map_sub,AddChar.map_sub_eq_div,hh,div_self (ρ.val_isUnit _).ne_zero]
  rw [← diff_norm,← map_sub,mul_right_comm,← hz]
  exact near_eval (by positivity) hr _

end Quartic7.Semi

end
end

section

/-! The mesh-scale phase error on the union of the fixed major arcs. -/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.LogGrid
open Edge Supply

private lemma average_arcs {T N Q : ℕ} [NeZero N] {b e C : ℝ}
    (hcard : (#{ξ : Freq N | Sparse.major T b Q ξ}:ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^4)
    (f : Freq N → ℂ) (hf : ∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ e) :
    (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤
      C * ((N:ℝ)*(T:ℝ)^b/T)^4 * e^2 / (N:ℝ)^4 := by
  rw [expect_eq_sum_div_card,← sum_filter,card_univ,AddChar.card_eq,
    Residue.grid_card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (sq_nonneg e))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hf ξ (mem_filter.mp hξ).2) 2

private lemma share_le_cube {M : Level} {T : ℕ} (hm : 0 < M) (ht : 1 ≤ T) :
    share M T ≤ 81 * (T:ℝ)^4 := by
  refine le_trans (div_le_self (volume_pos T).le
    (by exact_mod_cast idx_pos hm : 1 ≤ (idx M:ℝ))) ?_
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  rw [volume,show 81*(T:ℝ)^4 = (3*(T:ℝ))^4 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4

theorem arc_error {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.0000001) (C r : ℝ)
    (Q : ℕ) (M : Level) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ f : Freq N → ℂ,
      (∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ C*((T:ℝ)^b * step T r)) →
      share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤ 0.0001 := by
  obtain ⟨A,hA,hcard⟩ := Sparse.major_card Q b hb
  filter_upwards [hcard,step_major hb' r (81*A*C^2) (by norm_num : (0:ℝ)<0.0001),
    eventually_ge_atTop 1] with T hc hs ht
  intro N _ hN hd f hf
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hu := average_arcs (hc N hN hd) f hf
  refine le_trans (mul_le_mul (share_le_cube hm ht) hu
    (expect_nonneg fun _ _ => by split <;> positivity) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) hs
  field_simp

end Quartic7.LogGrid

end
end
