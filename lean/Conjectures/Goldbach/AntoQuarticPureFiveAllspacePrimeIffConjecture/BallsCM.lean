import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SparseOuter
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from CoupledVolume in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Volume of the neighbourhoods used for major arcs and for resampling. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer Supply

variable {N : ℕ} [NeZero N]

def ball (ρ : Freq N) (r : ℝ) := univ.filter fun ξ => near ξ ρ r

lemma mem_ball {ξ ρ : Freq N} {r : ℝ} : ξ ∈ ball ρ r ↔ near ξ ρ r :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma ball_card_le (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) :
    ((ball ρ r).card : ℝ) ≤ ((N:ℝ)*r/2 + 1)^4 := by
  have hsub : ball ρ r ⊆ (box4 ((N:ℝ)*r/4)).image (fun y => gridDual N (reduce N y)+ρ) := by
    intro ξ hξ
    obtain ⟨y,hy,hs⟩ := near_repr (mem_ball.mp hξ)
    exact mem_image.mpr ⟨y,box_mem.mpr hs,hy⟩
  have hh := (card_le_card hsub).trans card_image_le
  have hc : ((ball ρ r).card:ℝ) ≤ ((box4 ((N:ℝ)*r/4)).card:ℝ) := by exact_mod_cast hh
  rw [box_card (by positivity)] at hc
  refine hc.trans ?_
  have hp : 0 ≤ (⌊(N:ℝ)*r/4⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr
    (by positivity : 0 ≤ (N:ℝ)*r/4))
  have hx : 2*(⌊(N:ℝ)*r/4⌋:ℝ)+1 ≤ (N:ℝ)*r/2 + 1 := by
    linarith [Int.floor_le ((N:ℝ)*r/4)]
  gcongr

omit [NeZero N] in
lemma grid_inj {R : ℝ} (hR : 2*R < N) : Set.InjOn (reduce N) (↑(box4 R) : Set Quad) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact small_eq_zero ((norm_sub_le _ _).trans_lt
    (by linarith [box_mem.mp hx,box_mem.mp hy])) (by rw [map_sub,he,sub_self])

lemma ball_card_ge (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ((N:ℝ)*r/8)^4 ≤ ((ball ρ r).card : ℝ) := by
  let d := (N:ℝ)*r/8
  have hp : 0 ≤ d := by unfold d; positivity
  have hs : 2*d < N := by
    have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    unfold d
    linarith [mul_le_mul_of_nonneg_left hr' hn.le]
  have hc : (box4 d).card ≤ (ball ρ r).card := by
    refine card_le_card_of_injOn (fun y => gridDual N (reduce N y) + ρ) ?_ ?_
    · intro y hy
      exact mem_ball.mpr (near_move (near_of_short (by
        have := box_mem.mp hy
        unfold d at this
        linarith)))
    · intro x hx y hy he
      exact grid_inj hs hx hy (dual_inj (add_right_cancel he))
  have hc' : ((box4 d).card:ℝ) ≤ (ball ρ r).card := by exact_mod_cast hc
  rw [box_card hp] at hc'
  have hf : 0 ≤ (⌊d⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hp
  have hx : d ≤ 2*(⌊d⌋:ℝ)+1 := by linarith [Int.lt_floor_add_one d]
  exact le_trans (pow_le_pow_left₀ hp hx 4) hc'

lemma major_card_bound {T Q : ℕ} {b : ℝ} (hT : 1 ≤ T) (hb : 0 < b)
    (hN : T ≤ N) :
    (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤
      (Q.factorial:ℝ)^4 * 16 * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  let S := univ.filter fun ρ : Freq N => addOrderOf ρ ≤ Q
  let r := (T:ℝ)^b/T
  have hS : S.card ≤ Q.factorial^4 := order_bound Q
  have hsub : (univ.filter fun ξ : Freq N => major T b Q ξ) ⊆ S.biUnion (fun ρ => ball ρ r) := by
    intro ξ hξ
    obtain ⟨ρ,hq,hr⟩ := (mem_filter.mp hξ).2
    exact mem_biUnion.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,hq⟩,mem_ball.mpr hr⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hh : (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ ∑ ρ ∈ S, ((ball ρ r).card : ℝ) :=
    by exact_mod_cast hcard
  have hs' : (S.card:ℝ) ≤ (Q.factorial:ℝ)^4 := by exact_mod_cast hS
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp := Real.one_le_rpow ht hb.le
  have hx : 1 ≤ (N:ℝ)*r := by
    unfold r
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ) < T)]
    have hn : (T:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ ∑ ρ ∈ S, ((N:ℝ)*r/2 + 1)^4 :=
      hh.trans (sum_le_sum fun ρ _ => ball_card_le ρ hr)
    _ = (S.card:ℝ) * ((N:ℝ)*r/2 + 1)^4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Q.factorial:ℝ)^4 * (2*((N:ℝ)*r))^4 := by gcongr; linarith
    _ = _ := by unfold r; ring

theorem major_card (Q : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      32*T < N → T.factorial ∣ N →
      (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  have hp := Nat.factorial_pos Q
  refine ⟨(Q.factorial:ℝ)^4 * 16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  intro N hn hN _
  exact major_card_bound hT hb (by omega)

end Quartic5.Sparse

end
end
