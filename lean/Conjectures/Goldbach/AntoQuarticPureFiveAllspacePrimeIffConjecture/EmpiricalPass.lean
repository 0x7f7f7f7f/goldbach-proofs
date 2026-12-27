import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ApproximateDraw
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank
namespace Tiles

/-! Assemble independently rounded blocks. Exact containment in microtiles
controls translates, while the fine-square lower bound survives coarsening. -/

structure Drawn (t η : ℝ) (T R S : ℕ) (δ : ℝ) (U : Finset Expo) : Prop where
  rpos : 0 < R
  spos : 0 < S
  plate : Plate t η T (R*S)
  tiles : ∃ I : Finset Bin, U = deck t R I
  sub : U ⊆ canvas t η T (R*S)
  rich : ∀ a ∈ fine t η T R S,
    density t η / 2 * ((tile t S a).card:ℝ) ≤ ((tile t S a ∩ U).card:ℝ)
  approx : ∀ ξ : Torus, ‖wave U ξ - expected t η T (R*S) ξ‖ ≤ δ * logSize T ^ 2

variable {t η δ : ℝ} {T R S M : ℕ} {U : Finset Expo}

theorem batch_assemble (hR : 0 < R) (hM : 0 < M) (hδ : 0 < δ)
    (h : Plate t η T (R*(M*R))) (A : Bin → Finset Bin)
    (hA : ∀ a ∈ fine t η T R (M*R), Batch t η T R M δ a (A a)) :
    ∃ U, Drawn t η T R (M*R) δ U := by
  let J := fine t η T R (M*R)
  let B (a : Bin) := deck t R (A a)
  have hS := Nat.mul_pos hM hR
  have hb (a : Bin) (ha : a ∈ J) : B a ⊆ tile t (M*R) a := (hA a ha).cover hR hM
  have hd : Set.PairwiseDisjoint (↑J : Set Bin) B := by
    intro a ha b hb' he
    exact Disjoint.mono (hb a ha) (hb b hb') (tile_disjoint t hS J ha hb' he)
  refine ⟨J.biUnion B,hR,hS,h,⟨J.biUnion A,?_⟩,?_,?_,?_⟩
  · rw [deck,biUnion_biUnion]
    rfl
  · intro u hu
    obtain ⟨a,ha,hu⟩ := mem_biUnion.mp hu
    exact fine_sub hR hS ha (hb a ha hu)
  · intro a ha
    apply ((hA a ha).dense hR h ha).trans
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => mem_inter.mpr ⟨hb a ha hx,mem_biUnion.mpr ⟨a,ha,hx⟩⟩
  · intro ξ
    rw [wave,sum_biUnion hd,expected,h.raw_sum hR hS rfl (fun u => chi ξ (unitVec u))]
    rw [show (coarse t η T (R*(M*R))).biUnion (children R) = J from rfl,← sum_sub_distrib]
    have he := sum_le_sum (s := J) fun a ha => (hA a ha).approx ξ
    apply (norm_sum_le _ _).trans
    apply he.trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_comm]
    have hp := localTol_pos h.root h.reg hR hδ
    apply (mul_le_mul_of_nonneg_left (h.fine_card hR) hp.le).trans
    exact (le_div_iff₀ (mul_pos (binBound_pos h.root h.reg)
      (pow_pos (Nat.cast_pos.mpr hR) 2))).mp (min_le_left _ _)

theorem draw_late (r : Root t) (hη : regular η) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∃ S U, Drawn t η T R S δ U := by
  filter_upwards [plate_late r hη hR,batch_late r hη hR hδ] with T hp hb
  obtain ⟨M,hM,h⟩ := hp
  choose! A hA using hb M hM h
  exact ⟨M*R,batch_assemble hR hM hδ h A hA⟩

theorem Drawn.symm (h : Drawn t η T R S δ U) (u : Expo) : flip * u ∈ U ↔ u ∈ U := by
  obtain ⟨I,rfl⟩ := h.tiles
  exact deck_flip

theorem Drawn.mass (h : Drawn t η T R S δ U) :
    |(U.card:ℝ) - capacity t η T (R*S)| ≤ δ * logSize T ^ 2 := by
  have e := h.approx 0
  rw [wave_zero,expected_zero] at e
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact e

theorem Drawn.size (h : Drawn t η T R S δ U) (hδ : 2*δ ≤ rate t η) :
    rate t η / 2 * logSize T ^ 2 ≤ (U.card:ℝ) := by
  linarith [(abs_le.mp h.mass).1,h.plate.rate_lower,mul_le_mul_of_nonneg_right hδ
    (sq_nonneg (logSize T))]

theorem Drawn.nonempty (h : Drawn t η T R S δ U) (hδ : 2*δ ≤ rate t η) : U.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp ((mul_pos (half_pos (rate_pos h.plate.root h.plate.reg))
    (pow_pos h.plate.log_pos 2)).trans_le (h.size hδ)))

def normalized (t η : ℝ) (T W : ℕ) (ξ : Torus) :=
  ∑ u ∈ gridSupport t η T, (law t η T W u : ℂ) * chi ξ (unitVec u)

theorem Plate.norm_eq {W : ℕ} (h : Plate t η T W) (ξ : Torus) :
    (capacity t η T W:ℂ) * normalized t η T W ξ = expected t η T W ξ := by
  have h₀ : (capacity t η T W:ℂ) ≠ 0 := by exact_mod_cast h.capacity_pos.ne'
  rw [normalized,expected,mul_sum]
  exact sum_congr rfl fun u _ => by rw [law,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ h₀]

theorem Drawn.distance (h : Drawn t η T R S δ U) (hδ : 2*δ ≤ rate t η)
    {ε : ℝ} (he : 0 ≤ ε) (hb : 2*δ ≤ ε * rate t η) (ξ : Torus) :
    ‖(𝔼 u ∈ U, chi ξ (unitVec u)) - normalized t η T (R*S) ξ‖ ≤ ε := by
  let w := 𝔼 u ∈ U, chi ξ (unitVec u)
  let c := capacity t η T (R*S)
  let z := normalized t η T (R*S) ξ
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le (h.nonempty hδ) fun u _ => (chi_norm _ _).le)
  have he₁ : (U.card:ℂ) * w = wave U ξ := by
    rw [wave]
    exact card_mul_expect _ _
  have he₂ : (c:ℂ) * z = expected t η T (R*S) ξ := h.plate.norm_eq ξ
  have he₃ : (c:ℂ) * (w-z) = ((c:ℂ)-U.card) * w + (wave U ξ - expected t η T (R*S) ξ) := by
    rw [← he₁,← he₂]
    ring
  have hc : ‖(c:ℂ)-U.card‖ ≤ δ * logSize T ^ 2 := by
    rw [norm_sub_rev,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h.mass
  have hc' : 0 < c := h.plate.capacity_pos
  change ‖w-z‖ ≤ ε
  apply le_of_mul_le_mul_left _ hc'
  calc
    c * ‖w-z‖ = ‖(c:ℂ)*(w-z)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc'.le]
    _ ≤ ‖((c:ℂ)-U.card) * w‖ + ‖wave U ξ - expected t η T (R*S) ξ‖ := by
      rw [he₃]
      exact norm_add_le _ _
    _ ≤ δ * logSize T ^ 2 + δ * logSize T ^ 2 := by
      rw [norm_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hc) (h.approx ξ)
    _ ≤ c * ε := by
      unfold c
      linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (logSize T)),
        mul_le_mul_of_nonneg_right h.plate.rate_lower he]

end Tiles

end
end Quartic5.Fejer

end

section

/-! Regrouping dense fine squares at a fixed relative resolution. -/

namespace Quartic5.Fejer.Tiles
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
noncomputable section

variable {t η β w : ℝ} {K d S W T : ℕ} {I : Finset Bin} {U : Finset Expo}

private lemma group_density (hd : 0 < d) (hS : 0 < S) {j : Bin}
    (h : ∀ b ∈ children d j,
      β * ((tile t S b).card:ℝ) ≤ (((tile t S b) ∩ U).card:ℝ)) :
    β * ((tile t (d*S) j).card:ℝ) ≤ (((tile t (d*S) j) ∩ U).card:ℝ) := by
  have hh : Set.PairwiseDisjoint (↑(children d j) : Set Bin) (fun b => tile t S b ∩ U) := by
    intro a ha b hb hab
    exact Finset.disjoint_of_subset_left inter_subset_left
      (Finset.disjoint_of_subset_right inter_subset_left (tile_disjoint t hS _ ha hb hab))
  rw [tile_mul _ hd hS,deck,biUnion_inter,card_biUnion (tile_disjoint t hS _),
    card_biUnion hh,Nat.cast_sum,Nat.cast_sum,mul_sum]
  exact sum_le_sum h

private lemma clipped_partition (hW : 0 < W) (hu : U ⊆ deck t W I) :
    let J := I.image (fun j => tile t W j ∩ U)
    J.biUnion id = U ∧ Set.PairwiseDisjoint (↑J : Set (Finset Expo)) id := by
  intro J
  constructor
  · ext u
    rw [mem_biUnion]
    constructor
    · rintro ⟨P,hP,h⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hP
      exact (mem_inter.mp h).2
    intro h
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp (hu h)
    exact ⟨_,mem_image_of_mem _ hj,mem_inter.mpr ⟨hv,h⟩⟩
  rw [Finset.pairwiseDisjoint_iff]
  rintro a ha b hb ⟨u,hu⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  obtain ⟨hj,hk⟩ := mem_inter.mp hu
  have he : j = k := ((mem_tile hW).mp (mem_inter.mp hj).1).symm.trans
    ((mem_tile hW).mp (mem_inter.mp hk).1)
  rw [he]

private lemma short_cells (h : Plate t η T (K*W)) (hK : 0 < K)
    (hk : 2*pitch t η*(step t+depth t) ≤ w*K)
    (hs : 4*slack t ≤ w*logSize T) {j : Bin} {u v : Expo}
    (hu : u ∈ tile t W j) (hv : v ∈ tile t W j) (i : Axis) :
    |logPlace t u i-logPlace t v i| ≤ w*logSize T := by
  refine (tile_diam h.root hu hv i).trans ?_
  have h₁ := h.upper
  rw [Nat.cast_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (add_pos h.root.step_pos h.root.depth_pos).le
  have h₃ := mul_le_mul_of_nonneg_right hk h.log_pos.le
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hK : (0:ℝ) < K)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) K)]

private lemma heavy_cells (h : Plate t η T (K*W)) (hK : 0 < K) (hβ : 0 < β)
    (j : Bin) :
    β * (pitch t η / (2*K))^2 * (logSize T)^2 ≤ β * ((tile t W j).card:ℝ) := by
  have h₀ : (0:ℝ) < K := by exact_mod_cast hK
  have h₁ := h.lower
  rw [Nat.cast_mul] at h₁
  have h₂ : pitch t η/(2*K) * logSize T ≤ W := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h₃ := pitch_pos h.root h.reg
  have h₄ := h.log_pos
  rw [tile_card,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) h₂ 2).trans (by nlinarith)) hβ.le

theorem cells_of_tiles {t η β : ℝ} (r : Root t) (hη : regular η) (hβ : 0 < β)
    (U : ℕ → Finset Expo) (hs : ∀ T u, flip*u ∈ U T ↔ u ∈ U T)
    (h : ∀ K : ℕ, 0 < K → ∀ᶠ T : ℕ in atTop, ∃ R S : ℕ, K ∣ R ∧ 0 < R ∧ 0 < S ∧
      Plate t η T (R*S) ∧ U T ⊆ canvas t η T (R*S) ∧
      ∀ b ∈ (coarse t η T (R*S)).biUnion (children R),
        β*((tile t S b).card:ℝ) ≤ (((tile t S b) ∩ U T).card:ℝ)) : PrimaryCells t U := by
  intro w hw
  have hp := pitch_pos r hη
  have hq := add_pos r.step_pos r.depth_pos
  obtain ⟨K,hK⟩ := exists_nat_gt (2*pitch t η*(step t+depth t)/w)
  have hK' : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  have hk := ((div_lt_iff₀' hw).mp hK).le
  have hc := binBound_pos r hη
  refine ⟨β*(pitch t η/(2*K))^2,binBound t η*((K:ℝ)*K),by positivity,by positivity,?_⟩
  filter_upwards [h K hK',(logSize_lim.const_mul_atTop hw).eventually_ge_atTop (4*slack t)]
    with T hT he
  obtain ⟨_,S,⟨d,rfl⟩,hR,hS,hp',hu,hdensity⟩ := hT
  have hd : 0 < d := Nat.pos_of_mul_pos_left hR
  rw [Nat.mul_assoc] at hp' hu hdensity
  let I := (coarse t η T (K*(d*S))).biUnion (children K)
  have hW := Nat.mul_pos hd hS
  have huid : U T ⊆ deck t (d*S) I := by
    rw [canvas,deck_mul t hK' hW] at hu
    exact hu
  obtain ⟨h₁,h₂⟩ := clipped_partition hW huid
  refine ⟨I.image (fun j => tile t (d*S) j ∩ U T),h₁,h₂,?_,?_⟩
  · refine le_trans (Nat.cast_le.mpr (card_image_le (s:=I))) ?_
    rw [show I.card = _ from refine_card hK' _,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hp'.count (by positivity)
  intro P hP
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
  refine ⟨fun u => by simp only [mem_inter,tile_flip,hs],?_,?_⟩
  · refine (heavy_cells hp' hK' hβ j).trans (group_density hd hS ?_)
    intro b hb
    obtain ⟨a,ha,hja⟩ := mem_biUnion.mp hj
    exact hdensity _ (mem_biUnion.mpr ⟨a,ha,by rw [children_mul hK' hd]; exact mem_biUnion.mpr ⟨j,hja,hb⟩⟩)
  intro u hu v hv i
  exact short_cells hp' hK' hk he (mem_inter.mp hu).1 (mem_inter.mp hv).1 i

end
end Quartic5.Fejer.Tiles

end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank

/-! Let the microtile side and the refinement index tend to infinity
along a common diagonal. The same finite pool works for all continuous
tests, all fixed translates, and all fixed target block diameters. -/

namespace Tiles

def tolerance (t η : ℝ) (n : ℕ) := 1 / ((n:ℝ)+1) * rate t η / 2

def Stage (t η : ℝ) (T n : ℕ) : Prop :=
  ∃ d : ℕ × Finset Expo, Drawn t η T n.factorial d.1 (tolerance t η n) d.2

def stageNo (t η : ℝ) (T : ℕ) := Nat.findGreatest (Stage t η T) T

def selected (t η : ℝ) (T : ℕ) : ℕ × Finset Expo :=
  if h : Stage t η T (stageNo t η T) then h.choose else (0,pool t η T)

def picked (t η : ℝ) (T : ℕ) := (selected t η T).2

def side (t η : ℝ) (T : ℕ) := (stageNo t η T).factorial

def width (t η : ℝ) (T : ℕ) := side t η T * (selected t η T).1

def targetLaw (t η : ℝ) (T : ℕ) := law t η T (width t η T)

variable {t η : ℝ} {T : ℕ}

theorem tolerance_pos (r : Root t) (hη : regular η) (n : ℕ) : 0 < tolerance t η n := by
  have h := rate_pos r hη
  unfold tolerance
  positivity

theorem tolerance_le (r : Root t) (hη : regular η) (n : ℕ) :
    2 * tolerance t η n ≤ rate t η := by
  rw [tolerance,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h₁ : 1 / ((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  exact mul_le_of_le_one_left (rate_pos r hη).le h₁

theorem stage_late (r : Root t) (hη : regular η) (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, Stage t η T n := by
  filter_upwards [draw_late r hη (Nat.factorial_pos n) (tolerance_pos r hη n)] with T ht
  obtain ⟨S,U,h⟩ := ht
  exact ⟨(S,U),h⟩

theorem stageNo_lim (r : Root t) (hη : regular η) :
    Tendsto (stageNo t η) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n,stage_late r hη n] with T hT ht
  exact Nat.le_findGreatest (P := Stage t η T) hT ht

theorem side_lim (r : Root t) (hη : regular η) :
    Tendsto (side t η) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.self_le_factorial (stageNo t η T)) (stageNo_lim r hη)

theorem picked_draw (h : Stage t η T (stageNo t η T)) :
    Drawn t η T (side t η T) (selected t η T).1 (tolerance t η (stageNo t η T)) (picked t η T) := by
  rw [picked,selected,dite_eq_left h]
  exact h.choose_spec

theorem picked_late (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop,
      Drawn t η T (side t η T) (selected t η T).1 (tolerance t η (stageNo t η T)) (picked t η T) := by
  filter_upwards [stage_late r hη 0] with T h
  exact picked_draw (Nat.findGreatest_spec (P := Stage t η T) (Nat.zero_le T) h)

theorem picked_symm (t η : ℝ) (T : ℕ) (u : Expo) :
    flip * u ∈ picked t η T ↔ u ∈ picked t η T := by
  by_cases h : Stage t η T (stageNo t η T)
  · exact (picked_draw h).symm u
  · rw [picked,selected,dite_eq_right h]
    exact pool_flip

theorem picked_pos (r : Root t) (hη : regular η) (T : ℕ) (hT : 2 ≤ T) :
    0 < (picked t η T).card := by
  by_cases h : Stage t η T (stageNo t η T)
  · exact card_pos.mpr ((picked_draw h).nonempty (tolerance_le r hη _))
  · rw [picked,selected,dite_eq_right h]
    exact r.pool_pos hη hT

theorem picked_folner (r : Root t) (hη : regular η) (x : Expo) :
    Tendsto (fun T : ℕ => ((escape x (picked t η T)).card : ℝ) / (picked t η T).card)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := deck_escape r x
  have hR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (side_lim r hη)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hR.const_div_atTop C)
  · exact Eventually.of_forall (fun T => by positivity)
  · filter_upwards [picked_late r hη,eventually_ge_atTop 2] with T h hT
    have hp : 0 < ((picked t η T).card:ℝ) := Nat.cast_pos.mpr (picked_pos r hη T hT)
    have hs : 0 < (side t η T:ℝ) := Nat.cast_pos.mpr h.rpos
    obtain ⟨I,he⟩ := h.tiles
    have hb := hC _ h.rpos I
    rw [← he] at hb
    rw [Function.comp_apply,div_le_div_iff₀ hp hs,mul_comm _ (side t η T:ℝ)]
    exact_mod_cast hb

theorem picked_cells (r : Root t) (hη : regular η) : PrimaryCells t (picked t η) := by
  apply cells_of_tiles r hη (half_pos (density_pos r hη)) _ (picked_symm t η)
  intro K hK
  filter_upwards [picked_late r hη,(stageNo_lim r hη).eventually (eventually_ge_atTop K)]
    with T h he
  exact ⟨_,_,Nat.dvd_factorial hK he,h.rpos,h.spos,h.plate,h.sub,h.rich⟩

theorem picked_signal (r : Root t) (hη : regular η) : PrimarySignal r η (picked t η) := by
  apply r.signal_of_waves hη (picked t η) (targetLaw t η)
  · filter_upwards [eventually_ge_atTop 2] with T hT
    exact card_pos.mp (picked_pos r hη T hT)
  · filter_upwards [picked_late r hη] with T h u _
    exact h.plate.law_nonneg u
  · filter_upwards [picked_late r hη] with T h
    exact h.plate.law_sum
  · filter_upwards [picked_late r hη] with T h u _
    exact h.plate.law_bound u
  · intro ε he
    have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (stageNo_lim r hη)
    filter_upwards [picked_late r hη,hl.eventually (gt_mem_nhds he)] with T h hε ξ
    refine h.distance (tolerance_le r hη _) he.le ?_ ξ
    rw [tolerance,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right hε.le (rate_pos r hη).le

theorem picked_law (r : Root t) (hη : regular η) : PrimaryLaw t η (picked t η) where
  symm := picked_symm t η
  pos := picked_pos r hη
  size := by
    refine ⟨rate t η / 2,half_pos (rate_pos r hη),?_⟩
    filter_upwards [picked_late r hη] with T h
    exact h.size (tolerance_le r hη _)
  small := by
    filter_upwards [picked_late r hη] with T h u hu
    exact h.plate.small u (h.plate.support (h.sub hu))
  folner := picked_folner r hη
  cells := picked_cells r hη
  signal := fun r' => picked_signal r' hη

end Tiles

variable {t η : ℝ}

theorem Root.primary_law (r : Root t) (hη : regular η) :
    PrimaryLaw t η (primary t η) :=
  Fejer.primary_law ⟨_,Tiles.picked_law r hη⟩

theorem Root.primary_signal (r : Root t) (hη : regular η) :
    PrimarySignal r η (primary t η) :=
  (r.primary_law hη).signal r

theorem Root.primary_cells (r : Root t) (hη : regular η) :
    PrimaryCells t (primary t η) :=
  (r.primary_law hη).cells

end
end Quartic5.Fejer

end
