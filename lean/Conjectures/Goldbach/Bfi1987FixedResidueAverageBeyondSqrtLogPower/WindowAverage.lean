import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowMultiplicity
-- SPDX-License-Identifier: Apache-2.0

/- The energy average is the s=1 calculation from
OGPLongProof.High.profile_top (Goldbach Proofs contributors,
Apache-2.0) without the extra prime mask. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

lemma energy_means {H q : ℕ} (hh : 0 < H) (hq : 0 < q) (hN : q*H ≤ N)
    (f : ZMod N → ℂ) :
    (𝔼 y, energy H q (delta y f)) ≤ ((N:ℝ)/H)*‖cube 2 f‖ := by
  have he : (𝔼 y, energy H q (delta y f)) =
      𝔼 h : Fin 1 → ZMod N, energy H q (fun x => full 1 f x h) := by
    let e : ZMod N ≃ (Fin 1 → ZMod N) :=
      ⟨fun y _ => y,fun h => h 0,fun _ => rfl,fun h => by funext i; fin_cases i; rfl⟩
    exact Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [he]
  have hh₀ : 0 ≤ 𝔼 h : Fin 1 → ZMod N, energy H q (fun x => full 1 f x h) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hh₀,expansion,cube_norm_delta (s:=1) le_rfl]
  refine (tri _ _).trans (expect_le (nonempty_range_iff.mpr hh.ne') (fun i _ => ?_))
  exact (tri _ _).trans (jump_extend hq hN i (fun y => ‖cube 1 (delta y f)‖)
    (fun y => norm_nonneg _))

lemma majorEnergy_mean {H Q : ℕ} (hh : 0 < H) (hN : Q*H ≤ N) (f : ZMod N → ℂ) :
    (𝔼 y, majorEnergy H Q f y) ≤ Q * (((N:ℝ)/H)*‖cube 2 f‖) := by
  have he : (𝔼 y, majorEnergy H Q f y) =
      ∑ q ∈ Icc 1 Q, 𝔼 y, energy H q (delta y f) := by
    simp only [majorEnergy,expect_eq_sum_div_card,← sum_div]
    rw [sum_comm]
  rw [he]
  have hb (q) (hq : q ∈ Icc 1 Q) := energy_means hh (mem_Icc.mp hq).1
    ((Nat.mul_le_mul_right _ (mem_Icc.mp hq).2).trans hN) f
  simpa [Nat.card_Icc] using sum_le_sum hb

def rowValue (A B : ℕ) (F : ZMod N → ℝ) (r : ℕ) : ℝ :=
  if r = B then 0 else meanA A (fun a => F (a • stepB N B r))

lemma rowValue_nonneg {A B r : ℕ} {F : ZMod N → ℝ} (hF : ∀ y, 0 ≤ F y) :
    0 ≤ rowValue A B F r := by
  unfold rowValue
  split
  · exact le_rfl
  · exact meanA_nonneg (fun _ => hF _)

lemma average_offsets {A B K : ℕ} (hA : 2 ≤ A) (hN : 4*A*B ≤ N)
    (hK : DivisorBound A B K) (F : ZMod N → ℝ) (hF : ∀ y, 0 ≤ F y) :
    (𝔼 r ∈ range (2*B), rowValue A B F r) ≤
      K * (N:ℝ) / (4*A*B:ℝ) * 𝔼 y, F y := by
  let S := range (2*A) ×ˢ range (2*B)
  let g := fun p : ℕ × ℕ => if mark A p.1 ∧ p.2 ≠ B then F (disp N B p) else 0
  have ha : (𝔼 r ∈ range (2*B), rowValue A B F r) = 𝔼 p ∈ S, g p := by
    rw [show S = _ from rfl,expect_product,expect_comm]
    refine expect_congr rfl fun r _ => ?_
    by_cases hr : r = B
    · simp [rowValue,hr,g]
    · simp only [rowValue,hr,ite_false,meanA]
      exact expect_congr rfl (fun a _ => by by_cases ha : mark A a <;> simp [g,ha,hr,disp])
  have hsum : (∑ p ∈ S, g p) ≤ K * ∑ y, F y := by
    simpa only [offsets,sum_filter,S,g] using offset_sum hA hN hK F hF
  rw [ha,expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,ZMod.card]
  have hs : (S.card:ℝ) = 4*A*B := by
    simp only [S,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hs]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [div_mul_div_comm,mul_right_comm (K:ℝ),mul_div_mul_right _ _ hn]

end Conjectures.Goldbach.Maynard11over21.Single
