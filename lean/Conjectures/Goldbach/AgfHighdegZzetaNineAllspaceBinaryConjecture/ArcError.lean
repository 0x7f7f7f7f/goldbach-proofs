import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RationalCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BallsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BucketCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Continuity on one lift of a small-denominator arc. -/
open scoped Classical
noncomputable section
namespace NineCM.Semi
open Edge Sparse

theorem major_phase {T N Q D : ℕ} [NeZero N] {b : ℝ} {ξ : Freq N} {x y : Triple}
    (hd : Q.factorial ∣ D) (hξ : major T b Q ξ) (he : Residue.res D x = Residue.res D y) :
    ‖ξ (reduce N x) - ξ (reduce N y)‖ ≤ 6*((T:ℝ)^b/T)*‖x-y‖ := by
  obtain ⟨ρ,hq,hr⟩ := hξ
  have hh := period_same (ρ:=ρ) ((Nat.dvd_factorial (addOrderOf_pos ρ) hq).trans hd)
    ((Residue.reduce_eq D x y).mpr ((Residue.res_eq D x y).mp he))
  have hz : ρ (reduce N (x-y)) = 1 := by
    rw [map_sub,AddChar.map_sub_eq_div,hh,div_self (ρ.val_isUnit _).ne_zero]
  rw [← diff_norm,← map_sub,mul_right_comm,← hz]
  exact near_eval (by positivity) hr _

end NineCM.Semi

end
end

section

/-! The mesh-scale phase error on the union of the fixed major arcs. -/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace NineCM.LogGrid
open Edge Supply

private lemma average_arcs {T N Q : ℕ} [NeZero N] {b e C : ℝ}
    (hcard : (#{ξ : Freq N | Sparse.major T b Q ξ}:ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^6)
    (f : Freq N → ℂ) (hf : ∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ e) :
    (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤
      C * ((N:ℝ)*(T:ℝ)^b/T)^6 * e^2 / (N:ℝ)^6 := by
  rw [expect_eq_sum_div_card,← sum_filter,card_univ,AddChar.card_eq,
    Residue.grid_card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (sq_nonneg e))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hf ξ (mem_filter.mp hξ).2) 2

private lemma share_le_cube {M T : ℕ} (hm : 0 < M) (ht : 1 ≤ T) :
    share M T ≤ 729 * (T:ℝ)^6 := by
  refine le_trans (div_le_self (volume_pos T).le
    (one_le_pow₀ (by exact_mod_cast hm : 1 ≤ (M:ℝ)))) ?_
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  rw [volume,show 729*(T:ℝ)^6 = (3*(T:ℝ))^6 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 6

theorem arc_error {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.0000001) (C r : ℝ)
    (Q M : ℕ) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ f : Freq N → ℂ,
      (∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ C*((T:ℝ)^b * step T r)) →
      share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤ 0.0001 := by
  obtain ⟨A,hA,hcard⟩ := Sparse.major_card Q b hb
  filter_upwards [hcard,step_major hb' r (729*A*C^2) (by norm_num : (0:ℝ)<0.0001),
    eventually_ge_atTop 1] with T hc hs ht
  intro N _ hN hd f hf
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hu := average_arcs (hc N hN hd) f hf
  refine le_trans (mul_le_mul (share_le_cube hm ht) hu
    (expect_nonneg fun _ _ => by split <;> positivity) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) hs
  field_simp

end NineCM.LogGrid

end
end
