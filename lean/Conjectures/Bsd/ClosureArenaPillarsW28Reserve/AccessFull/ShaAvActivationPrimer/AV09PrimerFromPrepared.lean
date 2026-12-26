import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR04DescentCharge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaPulseVerbatim.PV03Pair
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A06cMaskRegularFullFixed

/- Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness folded-square transport and ShaAV/SF Activation/Display, Mount and Primed.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAvActivationPrimer


open MeasureTheory Filter Set
open scoped Topology
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.ShowCurtain (sc_rat_proj sc_rat_lift)
open Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask

namespace Conjectures.Bsd.ShaAvActivationPrimer
namespace Display

variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D) (s : S.menu)

/-- A branch of a displayed flag agrees at every threshold with the
corresponding tape cut. The branches need not carry identical flags. -/
structure Transport (x : D.Br → F S.tape.Cut) (X : F (S.slot s).obj.Cut) : Prop where
  good (σ t) : S.Good (cut (x σ) t)
  split (t) : (S.slot s).Split (cut X t)
  branch (σ t) : (S.slot s).branch σ (cut X t) =
    (S.slot s).branch σ (S.view s (cut (x σ) t))

abbrev Exposes (x : F S.tape.Cut) := Transport S s (fun _ => x)

variable {S s} {x y : D.Br → F S.tape.Cut} {X Y : F (S.slot s).obj.Cut}

private lemma split_inf {U V : (S.slot s).obj.Cut}
    (a : (S.slot s).Split U) (b : (S.slot s).Split V) :
    (S.slot s).Split (U ⊓ V) := by
  intro σ
  exact le_inf (((S.slot s).pr {σ}).map_mono inf_le_left |>.trans (a σ))
    (((S.slot s).pr {σ}).map_mono inf_le_right |>.trans (b σ))

private lemma branch_inf {U V : (S.slot s).obj.Cut}
    (a : (S.slot s).Split U) (b : (S.slot s).Split V) (σ : D.Br) :
    (S.slot s).branch σ (U ⊓ V) = (S.slot s).branch σ U ⊓ (S.slot s).branch σ V := by
  have eq := branch_ker (S := S) (s := s) σ a b (scriptBopRat_one D)
  have hv : (S.slot s).vert ((1 : D.Bop) σ) = 1 := (S.slot s).act_one
  rw [(S.slot s).act_one, hv, Stage.Obj.Hom.one_comap] at eq
  exact eq

lemma exposes_of {z : F S.tape.Cut} (g : ∀ t, S.Good (cut z t))
    (h : ∀ t, cut X t = S.view s (cut z t)) : Exposes S s z X where
  good _ := g
  split t := by rw [h]; exact S.tie.split s (g t)
  branch σ t := congrArg ((S.slot s).branch σ) (h t)

namespace Transport

lemma unique (h : Transport S s x X) (k : Transport S s x Y) : X = Y :=
  cut_ext' fun t => branch_ext (S := S) (s := s) (h.split t) (k.split t) fun σ =>
    (h.branch σ t).trans (k.branch σ t).symm

lemma cut_gap (h : Transport S s x X) (k : Transport S s y Y) (r t : ℝ) :
    gap (cut X r) (cut Y t) =
      s.val.width / scriptGFixed D * ∑ σ, gap (cut (x σ) r) (cut (y σ) t) := by
  obtain ⟨ho,he⟩ := feeOrtho S.toSquareFull s
  rw [gap, ho.len_eq_sum he (h.split r), ho.len_eq_sum he (split_inf (S := S) (s := s)
    (h.split r) (k.split t)), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change len ((S.slot s).branch σ (cut X r)) -
    len ((S.slot s).branch σ (cut X r ⊓ cut Y t)) = _
  rw [branch_inf (S := S) (s := s) (h.split r) (k.split t), h.branch, k.branch,
    ← branch_inf (S := S) (s := s) (S.tie.split s (h.good σ r)) (S.tie.split s (k.good σ t)),
    ← core_view_inf S s (h.good σ r) (k.good σ t), S.tie.len_branch s σ (h.good σ r),
    S.tie.len_branch s σ (core_good_inf S (h.good σ r) (k.good σ t)), gap, mul_sub]

lemma gap_eq (h : Transport S s x X) (k : Transport S s y Y) :
    gap X Y = s.val.width / scriptGFixed D * ∑ σ, gap (x σ) (y σ) := by
  rw [← integral_gap_cut' X Y]
  simp_rw [h.cut_gap k, integral_const_mul]
  rw [integral_finsetSum _ (fun σ _ => integrable_gap_cut' (x σ) (y σ))]
  simp_rw [integral_gap_cut']

lemma shifted (h : Transport S s x X) (r : ℝ) :
    Transport S s (fun σ => shift (x σ) r) (shift X r) where
  good σ t := by rw [cut_shift]; exact h.good σ _
  split t := by rw [cut_shift]; exact h.split _
  branch σ t := by rw [cut_shift, cut_shift]; exact h.branch σ _

lemma call_eq (h : Transport S s x X) (k : Transport S s y Y) (r : ℝ) :
    call X Y r = s.val.width / scriptGFixed D * ∑ σ, call (x σ) (y σ) r :=
  k.gap_eq (h.shifted r)

lemma dist_sq_eq (h : Transport S s x X) (k : Transport S s y Y) :
    dist X Y ^ 2 = s.val.width / scriptGFixed D * ∑ σ, dist (x σ) (y σ) ^ 2 := by
  simp_rw [← area_bt', area, h.call_eq k, k.call_eq h, ← mul_add, ← Finset.sum_add_distrib]
  rw [integral_const_mul, integral_finsetSum _ (f := fun σ r => call (x σ) (y σ) r + call (y σ) (x σ) r) (fun σ _ =>
    (LawTheory.integrableOn_call (x σ) (y σ) 0).add
      (LawTheory.integrableOn_call (y σ) (x σ) 0)), ← Finset.mul_sum, mul_left_comm]

lemma zero (S : FoldedSqFull D) (s : S.menu) : Transport S s (fun _ => 0) 0 := by
  apply exposes_of
  · intro t
    rw [cut_zero]
    split
    · exact S.tie.top
    · exact S.tie.bot
  · intro t
    rw [cut_zero, cut_zero]
    split
    · exact (core_view_top S s).symm
    · exact (core_view_bot S s).symm

lemma pair_eq (h : Transport S s x X) (k : Transport S s y Y) :
    pair X Y = s.val.width / scriptGFixed D * ∑ σ, pair (x σ) (y σ) := by
  simp only [pair, size, h.dist_sq_eq (zero S s), k.dist_sq_eq (zero S s), h.dist_sq_eq k,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma warped (h : Transport S s x X) {b : D.Bop} (hb : scriptBopRat D b)
    (he : ∀ σ, Function.Bijective (S.tape.act (b σ)))
    (H : Function.Bijective ((S.slot s).act b)) :
    Transport S s (fun σ => warp (S.tape.act (b σ)) (x σ)) (warp ((S.slot s).act b) X) where
  good σ t := by
    rw [cut_warp_of_bijective _ _ (he σ)]
    exact core_map_good S (h.good σ t) (hb σ)
  split t := by
    rw [cut_warp_of_bijective _ _ H]
    simpa only [sup_bot_eq] using (split_grade (S := S) (s := s) (h.split t)
      (BAct.split_bot _) hb).2
  branch σ t := by
    rw [cut_warp_of_bijective _ _ H, cut_warp_of_bijective _ _ (he σ),
      BAct.branch_act _ _ (sc_rat_proj D _) hb (sc_rat_lift D (hb σ)), h.branch,
      core_view_map S s (h.good σ t) (hb σ)]
    exact (BAct.branch_act _ _ (sc_rat_proj D _) (sc_rat_lift D (hb σ))
      (sc_rat_lift D (hb σ)) _).symm

lemma unwarped (h : Transport S s x X) {b : D.Bop} (hb : scriptBopRat D b)
    (he : ∀ σ, Function.Bijective (S.tape.act (b σ)))
    (H : Function.Bijective ((S.slot s).act b)) :
    Transport S s (fun σ => unwarp (S.tape.act (b σ)) (x σ)) (unwarp ((S.slot s).act b) X) where
  good σ t := by
    rw [cut_unwarp_of_bijective _ _ (he σ)]
    exact core_comap_good S (h.good σ t) (hb σ)
  split t := by
    rw [cut_unwarp_of_bijective _ _ H]
    simpa only [top_inf_eq] using (split_grade (S := S) (s := s)
      (BAct.split_top _) (h.split t) hb).1
  branch σ t := by
    rw [cut_unwarp_of_bijective _ _ H, cut_unwarp_of_bijective _ _ (he σ),
      core_view_comap S s (h.good σ t) (hb σ)]
    have h₁ := branch_ker (S := S) (s := s) σ (BAct.split_top _) (h.split t) hb
    have h₂ := branch_ker (S := S) (s := s) σ (BAct.split_top _)
      (S.tie.split s (h.good σ t)) (sc_rat_lift D (hb σ))
    rw [top_inf_eq, h.branch] at h₁
    rw [top_inf_eq] at h₂
    exact h₁.trans h₂.symm

end Transport

namespace Exposes
variable {z z' : F S.tape.Cut}

lemma shows (h : Exposes S s z X) (t : ℝ) : cut X t = S.view s (cut z t) :=
  branch_ext (S := S) (s := s) (h.split t) (S.tie.split s (h.good 1 t)) fun σ => h.branch σ t

lemma clip (h : Exposes S s z X) (a b : ℝ) :
    Exposes S s (AR.clip z a b) (AR.clip X a b) := by
  apply exposes_of
  · intro t
    rw [CutTheory.cut_clip]
    split_ifs
    · exact S.tie.top
    · exact h.good 1 t
    · exact S.tie.bot
  · intro t
    rw [CutTheory.cut_clip, CutTheory.cut_clip]
    split_ifs
    · exact (core_view_top S s).symm
    · exact h.shows t
    · exact (core_view_bot S s).symm

lemma pairwise (h : Exposes S s z X) (k : Exposes S s z' Y) :
    pair X Y = s.val.width * pair z z' := by
  rw [Transport.pair_eq h k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_br_fixed D, ← mul_assoc, div_mul_cancel₀ _ (scriptGFixed_pos D).ne']

lemma simple (h : Exposes S s z X) (k : Simple z) : Simple X := by
  unfold Simple at *
  rw [show cut X = _ from funext (shows h)]
  exact (k.image (S.view s)).subset (by rintro _ ⟨r,rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩)


lemma cap (h : Exposes S s z X) {a b : ℝ} (hab : a ≤ b) (k : InCap a b z) :
    InCap a b X := by
  have e : X = AR.clip X a b := by
    have g := h.clip a b
    rw [show AR.clip z a b = z by
      rw [AR.clip, inf_eq_left.mpr k.2, sup_eq_left.mpr k.1]] at g
    exact Transport.unique h g
  rw [e]
  exact inCap_clip _ hab

end Exposes

lemma exists_exposes (s : S.menu) {z : F S.tape.Cut} (g : ∀ t, S.Good (cut z t)) :
    ∃ X, Exposes S s z X := by
  let v (t : ℝ) := S.view s (cut z t)
  have hg : IsFil v := by
    refine ⟨fun r t h => gap_eq_zero.mp ?_, fun t => ?_, ?_⟩
    · rw [show gap (v t) (v r) = _ from feeGapView S s (g t) (g r),
        gap_eq_zero.mpr ((isFil_cut z).anti h), mul_zero]
    · have hd (r : ℝ) : dist (v r) (v t) = s.val.width * dist (cut z r) (cut z t) := by
        rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
        simp only [v, d1, feeGapView S s (g r) (g t), feeGapView S s (g t) (g r), mul_add]
      exact tendsto_iff_dist_tendsto_zero.mpr (by
        simp_rw [hd]
        simpa only [mul_zero] using
          (tendsto_iff_dist_tendsto_zero.mp ((isFil_cut z).left t)).const_mul s.val.width)
    · have htop : total (S.slot s).obj.Cut = s.val.width * total (Obj (F S.tape.Cut)) := by
        have e := feeLenView S s S.tie.top
        rw [core_view_top] at e
        exact e
      refine ((isFil_cut z).tail.const_mul s.val.width).congr (Eventually.of_forall fun t => ?_)
      simp only [tailLen, v, htop, feeLenView S s (g t)]
      split <;> ring
  obtain ⟨X,hX⟩ := exists_cut (X := F (S.slot s).obj.Cut) v hg
  exact ⟨X, exposes_of g (congrFun hX)⟩

lemma exposed_dist {z w : F S.tape.Cut} (h : Exposes S s z X) (k : Exposes S s w Y) :
    dist X Y ^ 2 = s.val.width * dist z w ^ 2 := by
  rw [Transport.dist_sq_eq h k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_br_fixed D, ← mul_assoc, div_mul_cancel₀ _ (scriptGFixed_pos D).ne']

lemma Exposes.dil {z : F S.tape.Cut} (h : Exposes S s z X) {a : ℝ} (ha : 0 < a) :
    Exposes S s (AR.dil a z) (AR.dil a X) := by
  refine exposes_of (fun t => ?_) (fun t => ?_)
  · rw [cut_dil ha]
    exact h.good 1 _
  · rw [cut_dil ha, cut_dil ha, h.shows]

end Display
end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAvActivationPrimer
namespace Arch

lemma rare_budget (u : ParamV) (q : ℚ) :
    scale q * 0.1 * ((fogV u + 1 / u.P ^ (8*Param.A)) ^ 2 + 1 / u.X * 16) ≤
      scale q / u.L ^ (0.1 : ℝ) := by
  let z := u.L ^ (0.1 : ℝ)
  have hz : 1 ≤ z := scale_L_power u (by norm_num) (by norm_num)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hl : z ≤ u.L := by have he : 10 * z ≤ u.L := tenth_le_L u; linarith
  have hp : z ≤ u.P ^ (8 * Param.A) := hl.trans (L_le_power_P u (by decide))
  have hx : 10 * z ≤ u.X := (tenth_le_L u).trans (L_le_X u)
  have h1 := one_div_le_one_div_of_le hz0 hp
  have h2 := one_div_le_one_div_of_le (show 0 < 10 * z by positivity) hx
  rw [fog_formula, mul_assoc, div_eq_mul_one_div (scale q)]
  apply mul_le_mul_of_nonneg_left _ (scale_pos q).le
  have hm : 0 ≤ 1 / u.P ^ (8 * Param.A) := one_div_nonneg.mpr (hz0.le.trans hp)
  have h3 := pow_le_pow_left₀ (add_nonneg (one_div_nonneg.mpr hz0.le) hm)
    (add_le_add le_rfl h1) 2
  have h4 : (1/z + 1/z)^2 ≤ 4 * (1/z) := by
    field_simp
    linarith
  change 0.1 * ((1/z + _) ^ 2 + _ * 16) ≤ 1/z
  have h5 : 1 / (10 * z) = 1/10 * (1/z) := by ring
  linarith only [h3.trans h4, h2, h5, one_div_nonneg.mpr hz0.le]

lemma fog_budget (u : ParamV) (q : ℚ) :
    scale q * 0.1 * (fogV u)^2 ≤ scale q / u.L ^ (0.2 : ℝ) := by
  rw [fog_formula, div_pow, one_pow, ← Real.rpow_mul_natCast (pL_pos_V u).le,
    show (0.1 : ℝ) * ↑(2:ℕ) = 0.2 by norm_num, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (scale_pos q).le (by norm_num))
    (Real.rpow_pos_of_pos (pL_pos_V u) _).le

lemma pad_budget (u : ParamV) (q : ℚ) :
    scale q * 0.1 * (1/u.L + fogV u)^2 ≤ scale q / u.L ^ (0.1 : ℝ) := by
  have hl := pL_pos_V u
  have hz := Real.rpow_pos_of_pos hl (0.1 : ℝ)
  have hz1 := scale_L_power u (ε := 0.1) (c := 1) (by norm_num) (by norm_num)
  have hz2 : u.L ^ (0.1 : ℝ) ≤ u.L := by linarith only [tenth_le_L u, hz]
  rw [fog_formula]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (one_div_le_one_div_of_le hz hz2) le_rfl) 2)
    (by have := scale_pos q; positivity)).trans ?_
  rw [mul_assoc, div_eq_mul_one_div (scale q)]
  apply mul_le_mul_of_nonneg_left _ (scale_pos q).le
  field_simp
  linarith only [hz1]

end Arch
end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)
local instance DNF9 (a : ActDataV u) : NumberField a.K := a.nf
local instance DGal9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal

lemma slot_sum_le {f : d.script.Br → ℝ} {C : ℝ} (h : ∀ σ, f σ ≤ C) :
    c.slot.val.width / (scriptGFixed d.script) * ∑ σ, f σ ≤ scale c.q * 0.1 * C := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => h σ))
    (div_nonneg c.embed.nonneg (scriptGFixed_pos d.script).le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_fixed d.script,
    ← mul_assoc, div_mul_cancel₀ _ (scriptGFixed_pos d.script).ne']
  change (actSlot c.q).width * _ ≤ _
  rw [actSlot_width_eq]

lemma sum_rare {f : d.script.Br → ℝ} {I : Finset d.script.Br}
    (hI : (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ I.card)
    (lo : ∀ σ ∈ I, f σ ≤ (fogV u + 1 / u.P ^ (8*Param.A)) ^ 2)
    (hi : ∀ σ, f σ ≤ 16) :
    c.slot.val.width / (scriptGFixed d.script) * ∑ σ, f σ ≤ scale c.q / u.L ^ (0.1:ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, card_br_fixed d.script] at hI
  have e : (I.card : ℝ) + (Iᶜ.card : ℝ) = (scriptGFixed d.script) := by
    rw [← Nat.cast_add, Finset.card_add_card_compl, card_br_fixed d.script]
  have h : (I.card : ℝ) ≤ (scriptGFixed d.script) := e ▸ le_add_of_nonneg_right (by positivity)
  have k : (Iᶜ.card : ℝ) ≤ 1 / u.X * (scriptGFixed d.script) := by linarith
  rw [← Finset.sum_add_sum_compl I]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (Finset.sum_le_sum lo) (Finset.sum_le_sum (fun σ _ => hi σ)))
    (div_nonneg c.embed.nonneg (scriptGFixed_pos d.script).le)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (actSlot c.q).width / _ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      (mul_le_mul_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 16)))
    (div_nonneg c.embed.nonneg (scriptGFixed_pos d.script).le)).trans ?_
  rw [mul_comm (1 / u.X) _, mul_assoc (scriptGFixed d.script), ← mul_add, ← mul_assoc,
    div_mul_cancel₀ _ (scriptGFixed_pos d.script).ne', actSlot_width_eq]
  exact rare_budget u c.q


end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.Display
variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D) (s : S.menu)

def goodCuts : CompleteSublattice S.tape.Cut :=
  ofClosed' {U | S.Good U} S.tie.bot S.tie.top (fun _ _ h k => core_good_sup S h k)
    (fun _ _ h k => core_good_inf S h k) S.tie.closed

abbrev GoodFlag := F (goodCuts S)

def evalView (z : goodCuts S) := S.view s z.val

lemma embed_good : Embed 1 (Subtype.val : goodCuts S → S.tape.Cut) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ h := h
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

lemma embed_view : Embed s.val.width (evalView S s) where
  nonneg := (embed_realize S s).nonneg
  top := core_view_top S s
  mono x y h := by
    apply gap_eq_zero.mp
    rw [evalView, evalView, feeGapView S s x.property y.property,
      gap_eq_zero.mpr (show x.val ≤ y.val from h), mul_zero]
  len_eq x := feeLenView S s x.property
  inf x y := core_view_inf S s x.property y.property

def flatten (x : GoodFlag S) : F S.tape.Cut := push Subtype.val x
def display (x : GoodFlag S) : F (S.slot s).obj.Cut := push (evalView S s) x

lemma cut_flatten (x : GoodFlag S) (r : ℝ) :
    cut (flatten S x) r = (cut x r).val :=
  push_cut (embed_toPush (embed_good S)) x r

lemma cut_display (x : GoodFlag S) (r : ℝ) :
    cut (display S s x) r = S.view s (cut x r).val :=
  push_cut (embed_toPush (embed_view S s)) x r

lemma flatten_exposes (x : GoodFlag S) : Exposes S s (flatten S x) (display S s x) := by
  refine exposes_of (fun r => ?_) (fun r => ?_)
  · rw [cut_flatten]
    exact (cut x r).property
  · rw [cut_flatten, cut_display]

variable {S s}
lemma Exposes.lift {z : F S.tape.Cut} {X : F (S.slot s).obj.Cut}
    (h : Exposes S s z X) : ∃ x : GoodFlag S, flatten S x = z ∧ display S s x = X := by
  let v : ℝ → goodCuts S := fun t => ⟨cut z t, h.good 1 t⟩
  have hg : IsFil v := by
    refine ⟨fun _ _ e => (isFil_cut z).anti e, fun t => ?_, (isFil_cut z).tail⟩
    exact tendsto_subtype_rng.mpr ((isFil_cut z).left t)
  obtain ⟨x,hx⟩ := exists_cut (X := GoodFlag S) v hg
  have e : flatten S x = z := by
    apply cut_ext'
    intro r
    rw [cut_flatten, hx]
  exact ⟨x,e,Transport.unique (flatten_exposes S s x) (e.symm ▸ h)⟩

lemma Exposes.cadd {z w : F S.tape.Cut} {X Y : F (S.slot s).obj.Cut}
    (h : Exposes S s z X) (k : Exposes S s w Y) :
    Exposes S s (AR.cadd z w) (AR.cadd X Y) := by
  obtain ⟨x,rfl,rfl⟩ := h.lift
  obtain ⟨y,rfl,rfl⟩ := k.lift
  have e := flatten_exposes S s (AR.cadd x y)
  unfold flatten display at *
  rw [embed_push_cadd (embed_good S), embed_push_cadd (embed_view S s)] at e
  exact e

end Conjectures.Bsd.ShaAvActivationPrimer.Display

namespace Conjectures.Bsd.ShaInitialV2.Fixed.ModelFull
variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : ModelFull D)

abbrev rawFlag := Fsq.rawFlag' S.toFoldedSqFull

lemma cut_rawFlag (x : S.toFoldedSqFull.State) (t : ℝ) :
    cut (S.rawFlag x) t = (cut x t).val :=
  push_cut (embed_toPush (embed_states' S.toFoldedSqFull)) x t

lemma rawFlag_cadd (x y : S.toFoldedSqFull.State) :
    S.rawFlag (cadd x y) = cadd (S.rawFlag x) (S.rawFlag y) :=
  embed_push_cadd (X := S.toFoldedSqFull.State) (Y := F S.tape.Cut)
    (embed_states' S.toFoldedSqFull) x y

lemma rawFlag_act (k : Gate) (x : S.toFoldedSqFull.State) :
    S.rawFlag (S.meter.act k x) = gateAct S.tape.motion k (S.rawFlag x) := by
  rw [Meter.act, S.action, S.tape.motion_valid S.tape_valid]
  exact rawFlag_act' S.toFoldedSqFull k x

lemma raw_rate : rate (F S.tape.Cut) = rate S.toFoldedSqFull.State := by
  rw [rate_F', rate_F']
  rfl

lemma rawFlag_law (x : S.toFoldedSqFull.State) :
    displ 0 (S.rawFlag x) = displ 0 x := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := displ 0 x),
    tail_displ', tail_displ', S.cut_rawFlag]
  rfl

def raw : Meter (F S.tape.Cut) where
  action := S.tape.motion
  dial a := S.rawFlag (S.meter.dial a)
  dial_zero := by rw [S.meter.dial_zero]; exact rawFlag_zero' _
  dial_dist_sq a b := by
    rw [S.raw_rate, ← S.meter.dial_dist_sq]
    exact congrArg (fun r : ℝ => r ^ 2) ((isometry_rawFlag' S.toFoldedSqFull).dist_eq _ _)
  dial_law a := by rw [rawFlag_law, S.raw_rate, S.meter.dial_law]
  pos I J g hg := by rw [← S.rawFlag_act, Meter.act, S.meter.pos I J g hg]
  neg I J g hg := by rw [← S.rawFlag_act, Meter.act, S.meter.neg I J g hg]

lemma eval_raw (z : Chamber) : S.raw.eval z = S.rawFlag (S.meter.eval z) :=
  (S.rawFlag_act z.gate (S.meter.dial z.vec)).symm

lemma read_raw {α : Type*} (r : TapeBits → α) :
    S.raw.read r = S.rawFlag (S.meter.read r) := S.eval_raw _

lemma tensor_raw (T : S.meter.Tensor) : S.raw.Tensor := by
  intro A J h x x' y y' a b c d
  rw [S.eval_raw, S.eval_raw, S.eval_raw, S.eval_raw, ← S.rawFlag_cadd, ← S.rawFlag_cadd]
  unfold rawFlag
  simp only [(isometry_rawFlag' S.toFoldedSqFull).dist_eq]
  exact T h a b c d

lemma calibrated (T : S.meter.Tensor) : S.tape.Calibrated S.raw where
  action := rfl
  tensor := S.tensor_raw T
  cheap a r := by
    change S.tape.Cheap (cut (S.rawFlag (S.meter.dial a)) r)
    rw [cut_rawFlag]
    exact S.cheap_dial a r
  inv a r := by
    change S.tape.Sp (cut (S.rawFlag (S.meter.dial a)) r)
    rw [cut_rawFlag]
    exact state_inv' S.toFoldedSqFull _

end Conjectures.Bsd.ShaInitialV2.Fixed.ModelFull

open Conjectures.Bsd.ShaAvJetsComplete hiding pair
open Conjectures.Bsd.ShaAvActivationPrimer.Display

namespace Conjectures.Bsd.ShaInitialV2.Fixed.ModelFull
variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} {S : ModelFull D}

lemma recipe_fine {I : Set ℕ} {Z : S.tape.Cut} (h : S.tape.Recipe S.raw I Z) :
    S.toFoldedSqFull.Fine Z := by
  induction h with
  | top => exact fineTop _
  | bot => exact fineBot _
  | ray hz r =>
    rw [S.eval_raw, S.cut_rawFlag]
    exact ⟨state_good' _ _, (S.cheap_eval _ _).1⟩
  | proj hg _ _ =>
    rw [← Stage.Obj.Hom.map_top]
    exact (fineImage (fineTop S.toFoldedSqFull) (OpAlg.Good.rat hg)).1
  | map hf _ ih => exact (fineImage ih hf.rat).1
  | inf _ _ hx hy =>
    exact ⟨core_good_inf _ hx.good hy.good, (S.tape_valid.delay_good []).inf hx.small hy.small⟩
  | sup _ _ hx hy =>
    exact ⟨core_good_sup _ hx.good hy.good, (S.tape_valid.delay_good []).sup hx.small hy.small⟩

lemma raw_f (S : ModelFull D) (u : Param) {α : Type*} (r : TapeBits → α) :
    S.raw.f u r = S.rawFlag (S.meter.f u r) := by
  rw [Meter.f, S.read_raw]
  exact (push_dil' (X := S.toFoldedSqFull.State) (Y := F S.tape.Cut)
    (embed_toPush (embed_states' S.toFoldedSqFull)) _ _).symm

end Conjectures.Bsd.ShaInitialV2.Fixed.ModelFull

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)

local instance dnfr9 (a : ActDataV u) : NumberField a.K := a.nf
local instance dgalr9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance dixr9 (a : ActDataV u) : NSA.HIdx a.S := a.idx
local instance dixs9 (D : Script) : NSA.HIdx D.S := D.idx

lemma exposes_raw (x : c.State) :
    Exposes c.S.toFoldedSqFull c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]
    exact state_good' _ _
  · rw [c.S.cut_rawFlag]
    exact c.cut_show .. 

lemma exposes_f {α : Type} (r : TapeBits → α) :
    Exposes c.S.toFoldedSqFull c.slot (c.S.raw.f u.base r)
      (c.showFlag (c.S.meter.f u.base r)) := by
  rw [c.S.raw_f]
  exact c.exposes_raw _

lemma transported_route {x : d.script.Br → F c.S.tape.Cut} {X : c.Flag}
    (h : Transport c.S.toFoldedSqFull c.slot x X) (g : d.script.Br → Gate) :
    Transport c.S.toFoldedSqFull c.slot
      (fun σ => warp (c.S.tape.act (Op.gate (g σ))) (x σ))
      (routeFixed c.P.toBAction g X) := by
  rw [← warp_gates]
  exact h.warped (gatesFixed_rat _ g) (fun _ => c.S.tape.act_gate_bijective _)
    (act_gatesFixed_bijective c.P.toBAction g)

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {y z : F c.S.tape.Cut} {Y Z : c.Flag}

lemma seed_display_size (p : Arch.SeedV c.S.tape c.S.raw J w c.l y)
    (h : Exposes c.S.toFoldedSqFull c.slot y Y) :
    size Y ^ 2 ≤ scale c.q := by
  rw [← pair_self, h.pairwise h, pair_self]
  change (actSlot c.q).width * _ ≤ _
  rw [actSlot_width_eq]
  have H := pow_le_pow_left₀ (size_nonneg _) p.size_Y 2
  linarith only [mul_le_mul_of_nonneg_left H (scale_pos c.q).le, scale_pos c.q]

lemma seed_display_absorb (p : Arch.SeedV c.S.tape c.S.raw J w c.l y)
    (h : Exposes c.S.toFoldedSqFull c.slot y Y) (hm : c.S.tape.Calibrated c.S.raw)
    (v : VPlace d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (routeFixed c.P.toBAction (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
        scale c.q / u.L ^ (0.2 : ℝ) := by
  have k := h.cadd (c.exposes_f (c.tag v ∘ c.l.mark))
  let g (σ) := c.l.shift (a σ ∘ c.tag v)
  refine ((c.transported_route k g).dist_sq_eq k).trans_le ?_
  refine (c.slot_sum_le (C := (fogV u)^2) (fun σ => ?_)).trans (fog_budget u c.q)
  rw [← hm.act]
  exact pow_le_pow_left₀ dist_nonneg (p.absorb (c.tag v) (c.balanced v) (a σ)) _

lemma display_close (h : Exposes c.S.toFoldedSqFull c.slot y Y)
    (k : Exposes c.S.toFoldedSqFull c.slot z Z)
    (e : dist z (clip y (-C0) C0) ≤ 1 / u.L + fogV u) :
    dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1 : ℝ) := by
  rw [Transport.dist_sq_eq k (h.clip ..)]
  exact (c.slot_sum_le (fun _ => pow_le_pow_left₀ dist_nonneg e 2)).trans (pad_budget u c.q)

lemma display_seed_exists (p : Arch.SeedV c.S.tape c.S.raw J w c.l y) :
    ∃ Y : c.Flag, Exposes c.S.toFoldedSqFull c.slot y Y :=
  exists_exposes c.slot fun r => (ModelFull.recipe_fine (S := c.S) (p.recipe_Y r)).good

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.Display
open Stage.Obj
variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D) (s : S.menu)

lemma view_mono {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) (h : X ≤ Y) :
    S.view s X ≤ S.view s Y := by
  apply gap_eq_zero.mp
  rw [feeGapView S s hx hy, gap_eq_zero.mpr h, mul_zero]

lemma view_stable {T : D.R} (r : T.Rat D.n) {X : S.tape.Cut} (hx : S.Good X)
    (h : S.tape.Stable T X) : ((S.slot s).vert T).Stable (S.view s X) := by
  rw [Hom.Stable, ← core_view_map S s hx r]
  exact view_mono S s (core_map_good S hx r) hx h

lemma view_bop_stable {T : D.Bop} (r : scriptBopRat D T) {X : S.tape.Cut}
    (hx : S.Good X) (h : ∀ σ, S.tape.Stable (T σ) X) :
    ((S.slot s).act T).Stable (S.view s X) := by
  apply sup_eq_right.mp
  have k := S.tie.split s hx
  apply branch_ext (S := S) (s := s) (split_grade k k r).2 k
  intro σ
  rw [branch_img (S := S) (s := s) σ r]
  have e := BAct.branch_act (S.slot s).toBAction σ (sc_rat_proj D _)
    (sc_rat_lift D (r σ)) (sc_rat_lift D (r σ)) (S.view s X)
  exact sup_eq_right.mpr (e.symm.le.trans
    (((S.slot s).pr {σ}).map_mono (view_stable S s (r σ) hx (h σ))))

lemma act_bijective_of_tape {T : D.Bop} (r : scriptBopRat D T)
    (h : ∀ σ, Function.Bijective (S.tape.act (T σ))) :
    Function.Bijective ((S.slot s).act T) := by
  have he (σ : D.Br) : ((S.slot s).vert (T σ)).map ⊤ = ⊤ := by
    have e := core_view_map S s S.tie.top (r σ)
    rw [Hom.map_top, Hom.range_eq_top.mpr (h σ).2, core_view_top] at e
    exact e.symm
  have e : ((S.slot s).act T).map ⊤ = ⊤ := by
    have k : (S.slot s).Split ⊤ := BAct.split_top _
    have hb : (S.slot s).Split (((S.slot s).act T).map ⊤) := by
      simpa only [sup_bot_eq] using (split_grade (S := S) (s := s) k (BAct.split_bot _) r).2
    refine branch_ext (S := S) (s := s) hb k fun σ => ?_
    rw [BAct.branch_act _ _ (sc_rat_proj D _) r (sc_rat_lift D (r σ))]
    have hσ := BAct.branch_act (S.slot s).toBAction σ (sc_rat_proj D _)
      (sc_rat_lift D (r σ)) (sc_rat_lift D (r σ)) ⊤
    exact hσ.symm.trans (congrArg ((S.slot s).branch σ) (he σ))
  have k := ((S.slot s).act T).rank ⊤
  rw [e, top_inf_eq, add_eq_left] at k
  rw [Hom.map_top] at e
  exact ⟨Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [len_bot, k])).symm,
    Hom.range_eq_top.mp e⟩

end Conjectures.Bsd.ShaAvActivationPrimer.Display

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)
local instance dnfq9 (a : ActDataV u) : NumberField a.K := a.nf
local instance dgalq9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance dixq9 (a : ActDataV u) : NSA.HIdx a.S := a.idx
local instance dixw9 (D : Script) : NSA.HIdx D.S := D.idx

lemma transported_unwarp {x} {X : c.Flag} (h : Exposes c.S.toFoldedSqFull c.slot x X)
    {b : d.script.Bop} (hb : ∀ σ, Eligible d.n c.l.safe (b σ)) :
    Transport c.S.toFoldedSqFull c.slot (fun σ => unwarp (c.S.tape.act (b σ)) x)
      (unwarp (c.P.act b) X) := by
  have hr : scriptBopRat d.script b := fun σ => (hb σ).rat
  have he (σ) : Function.Bijective (c.S.tape.act (b σ)) := c.S.tape.act_eligible (hb σ)
  exact h.unwarped hr he (act_bijective_of_tape c.S.toFoldedSqFull c.slot hr he)

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {y z : F c.S.tape.Cut} {Y Z : c.Flag}

lemma display_fresh (k : Exposes c.S.toFoldedSqFull c.slot z Z)
    (h : ∀ r, c.S.tape.Fresh w.probe (cut z r)) (r) :
    c.Fresh w (cut Z r) := by
  rw [k.shows]
  intro T a b e
  exact view_bop_stable c.S.toFoldedSqFull c.slot a (k.good 1 r) fun σ =>
    h r (a σ) (b σ) (e σ)

lemma display_ends (p : Arch.SeedV c.S.tape c.S.raw J w c.l y)
    (h : Exposes c.S.toFoldedSqFull c.slot (clip y (-C0) C0) Y)
    (endpoint : ∀ (s : SwitchV d.arena c.M) σ X G, c.EndMove w J s σ X G →
      dist (unwarp (c.S.tape.act X) (clip y (-C0) C0))
        (warp (c.S.tape.act (Op.gate G)) (clip y (-C0) C0)) ≤
          fogV u + 1 / u.P ^ (8 * Param.A)) :
    c.AtEnds w J Y := by
  intro s b G I hI hb k
  rw [(c.transported_unwarp h hb).dist_sq_eq (c.transported_route h G)]
  refine sum_rare c hI (fun σ hσ => ?_) (fun σ => ?_)
  · exact pow_le_pow_left₀ dist_nonneg (endpoint s _ _ _ (k σ hσ)) _
  · rw [warp_clip, unwarp_clip, show (16:ℝ) = (2+2)^2 by norm_num]
    refine pow_le_pow_left₀ dist_nonneg ((dist_clip_le ..).trans ((dist_triangle _ 0 _).trans ?_)) _
    rw [dist_comm 0, ← size, ← size, size_unwarp, size_warp]
    exact add_le_add p.size_Y p.size_Y

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.Display
open ProbabilityTheory
variable [FlagTheory.{1}] {L : Type 1} [RankLat L] {X : Type 1} [Flags X]

lemma layered_eq {f g : X → ℝ} (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x fun t => (h t).le) (hg.le hf ht.symm x fun t => (h t).ge)

lemma block_pair (S : BlockSystem L) {A B : Set ℕ} {x y : F L}
    (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y := by
  have e (U : L) (hu : U ∈ S.lattice A) : pair (ind U : F L) y = len y * len (ind U : F L) := by
    rw [mul_comm]
    refine layered_eq (X := F L) (f := fun z => pair (ind U) z) (g := fun z => len (ind U : F L) * len z)
      (Layered.pair_right (ind U : F L)) (Layered.len.const_mul (len (ind U : F L)))
      ?_ y (fun r => ?_)
    · rw [pair_ind', len_ind', len_ind']
      exact S.indep h hu (⊤ : S.lattice B).property
    · rw [pair_ind', len_ind', len_ind']
      exact S.indep h hu (hy r)
  rw [mul_comm]
  exact layered_eq (X := F L) (f := fun z => pair z y) (g := fun z => len y * len z)
    (Layered.pair_left y) (Layered.len.const_mul (len y))
    (e _ (⊤ : S.lattice A).property) _ fun r => e _ (hx r)

lemma len_eval (m : Meter X) (z : Chamber) : len (m.eval z) = 0 := by
  have hd : len (m.dial z.vec) = 0 := by
    rw [← sub_zero (len _), ← len_zero_eq (X := X), ← LawTheory.displ_mean, m.dial_law,
      integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero_eq]
  exact (grade_len_push (X := X) (Y := X) (riso_embed (m.action z.gate)).toGrade
    (m.dial z.vec)).trans (by rw [hd, mul_zero])

variable [TapeTheoryFull]

lemma embed_sub (D : CompleteSublattice L) : Embed 1 (Subtype.val : D → L) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ h := h
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

lemma lift_lives {D : CompleteSublattice L} {x : F L} (h : Lives D x) :
    ∃ y : F D, push (Subtype.val : D → L) y = x := by
  let v : ℝ → D := fun t => ⟨cut x t,h t⟩
  have hv : IsFil v := by
    refine ⟨fun _ _ e => (isFil_cut x).anti e, fun t => ?_, (isFil_cut x).tail⟩
    exact tendsto_subtype_rng.mpr ((isFil_cut x).left t)
  obtain ⟨y,hy⟩ := exists_cut (X := F D) v hv
  refine ⟨y,cut_ext' fun t => ?_⟩
  rw [push_cut (embed_toPush (embed_sub D)), hy]

lemma lives_cadd {D : CompleteSublattice L} {x y : F L} (h : Lives D x) (k : Lives D y) :
    Lives D (cadd x y) := by
  obtain ⟨z,rfl⟩ := lift_lives h
  obtain ⟨w,rfl⟩ := lift_lives k
  rw [← embed_push_cadd (X := F D) (Y := F L) (embed_sub D)]
  intro r
  rw [push_cut (embed_toPush (embed_sub D))]
  exact (cut (cadd z w) r).property

lemma gate_size (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero' ρ g, (gateAct_isometry' ρ g).dist_eq, size]

end Conjectures.Bsd.ShaAvActivationPrimer.Display

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} {c : SceneVExact d}
local instance dnfm9 (a : ActDataV u) : NumberField a.K := a.nf
local instance dgalm9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance dixm9 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [ShaOpsExactSupportsFull.PriceTheoryExact] {I J : Finset ℕ} {x : c.State}

lemma Marker.len_zero (hx : c.Marker J x) : len x = 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine (c.site.law.trace y).trans ?_
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨z,_,hz⟩ := hy v
  change _ * len (y v) = 0
  rw [← hz, len_eval, mul_zero]

lemma Marker.on (h : c.Marker J x) (T : c.Tensor) : T.block.On J x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact T.price_on hy

namespace Uncolored

lemma factor_disjoint {X : c.Cut} (h : c.Still I X) (k : ℝ)
    (e : ∀ Z, len (realize c.S.toFoldedSqFull c.slot Z ⊓ X) =
      len (realize c.S.toFoldedSqFull c.slot Z) * k) :
    c.Uncolored I J X where
  still := h
  zero {x} hx := by
    have he (U : c.Cut) (hU : len (U ⊓ X) = len U * k) :
        pair (ind U : c.Flag) (ind X) = k * len (ind U : c.Flag) := by
      rw [pair_ind', len_ind', hU, mul_comm]
    have et := e ⊤
    rw [c.embed.top] at et
    have h' := layered_eq (Layered.pair_left (ind X : c.Flag)) (Layered.len.const_mul k)
      (he _ et) (c.showFlag x) (fun t => he _ (by rw [c.cut_show]; exact e _))
    rw [h', c.len_show, hx.len_zero, mul_zero, mul_zero]

lemma bot_disjoint : c.Uncolored I J ⊥ := by
  refine factor_disjoint (fun _ _ => Stage.Obj.Hom.Stable.bot) 0 ?_
  intro U
  rw [inf_bot_eq,len_bot,mul_zero]

lemma top_disjoint : c.Uncolored I J ⊤ := by
  refine factor_disjoint (fun _ _ => Stage.Obj.Hom.Stable.top) 1 ?_
  intro U
  rw [inf_top_eq,mul_one]

lemma flag {z : c.Flag} (h : ∀ t, c.Uncolored I J (cut z t))
    (hx : c.Marker J x) : pair z (c.showFlag x) = 0 := by
  rw [AR.pair_comm]
  exact layered_eq (Layered.pair_right (c.showFlag x)) Layered.zero
    ((top_disjoint (I := I)).zero hx) _ (fun t => (h t).zero hx)

end Uncolored

lemma show_gateAct (c : SceneVExact d) (g : Gate) (x : c.State) :
    c.showFlag (c.S.meter.act g x) = routeFixed c.P.toBAction (fun _ => g) (c.showFlag x) := by
  have h := c.transported_route (c.exposes_raw x) (fun _ => g)
  have k := c.exposes_raw (c.S.meter.act g x)
  rw [c.S.rawFlag_act] at k
  have e : gateAct c.S.tape.motion g (c.S.rawFlag x) =
      warp (c.S.tape.act (Op.gate g)) (c.S.rawFlag x) := by
    apply cut_ext'
    intro t
    rw [gateAct_cut', cut_warp_of_bijective _ _ (c.S.tape.act_gate_bijective _)]
    rfl
  rw [e] at k
  exact Transport.unique k h

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
section Warp
variable [FlagTheory.{1}] {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V)

lemma pair_warp (x y : F V.Cut) : pair (warp f x) (warp f y) = pair x y := by
  rw [pair, pair, dist_warp, size_warp, size_warp]

lemma warp_ind (h : Function.Bijective f) (U : V.Cut) :
    warp f (ind U) = ind (f.map U) := by
  unfold warp
  rw [warpIso_of_bijective _ h]
  exact push_ind' (X := F V.Cut) (Y := F V.Cut) (riso_toPush (homRIso h)) U

end Warp

open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} {c : SceneVExact d}
local instance dnft9 (a : ActDataV u) : NumberField a.K := a.nf
local instance dgalt9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance dixt9 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [ShaOpsExactSupportsFull.PriceTheoryExact] {I J : Finset ℕ} {x : c.State}

lemma Marker.fresh (h : c.Marker J x) (dI : Disjoint I J) (B : Finset ℕ) :
    ∃ g : Gate, Based g (I : Set ℕ)ᶜ ∧
      ∃ K : Finset ℕ, Disjoint B K ∧ c.Marker K (c.S.meter.act g x) := by
  obtain ⟨g,p,hg,hp,hd⟩ := fresh_address J I B dI
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨g,hg,_,hd,fun v => c.S.meter.act g (y v), fun v => ?_,c.site.law.act y g⟩
  rw [Finset.coe_map]
  exact ch_addr c.S.meter hp (hy v)

lemma Marker.replica (h : c.Marker J x) (T : c.Tensor) (dI : Disjoint I J)
    (f : c.State → ℝ) (h0 : f 0 = 0)
    (hs : ∀ y z, f y + f z ≤ f (cadd y z))
    (hi : ∀ g : Gate, Based g (I : Set ℕ)ᶜ → f (c.S.meter.act g x) = f x)
    (C : ℝ) (hb : ∀ y : c.State, f y ≤ C * size y) :
    f x ≤ 0 := by
  have aux (n : ℕ) : ∃ y : c.State,
      n * f x ≤ f y ∧ size y ^ 2 = n * size x ^ 2 ∧
        ∃ K : Finset ℕ, T.block.On K y := by
    induction n with
    | zero => exact ⟨0, by simp [h0], by simp [size], ∅, lives_zero' _⟩
    | succ n ih =>
      obtain ⟨y, hyf, hys, B, hy⟩ := ih
      obtain ⟨g, hg, K, hk, hx⟩ := h.fresh dI B
      have hu := hx.on T
      refine ⟨cadd y (c.S.meter.act g x), ?_, ?_, B ∪ K, ?_⟩
      · push_cast
        rw [add_mul, one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · have H : pair y (c.S.meter.act g x) = len y * len (c.S.meter.act g x) :=
          block_pair T.block (Finset.disjoint_coe.mpr hk) hy hu
        rw [size_sq_cadd, H, hx.len_zero, hys, Meter.act, gate_size]
        push_cast
        ring
      · rw [Finset.coe_union]
        exact lives_cadd (D := T.block.lattice ((B : Set ℕ) ∪ K))
          (fun t => T.block.mono Set.subset_union_left (hy t))
          (fun t => T.block.mono Set.subset_union_right (hu t))
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C * size x / f x))
  obtain ⟨hn, hc⟩ := max_lt_iff.mp hn
  obtain ⟨y, hy, hys, _⟩ := aux (n ^ 2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he := (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_left_comm _ C, ← he]
  exact hy.trans (hb y)

lemma Still.nonpos_disjoint {X : c.Cut} (h : c.Still I X) (T : c.Tensor) (dI : Disjoint I J)
    (hx : c.Marker J x) : pair (c.showFlag x) (ind X : c.Flag) ≤ 0 := by
  refine hx.replica T dI (fun y => pair (c.showFlag y) (ind X : c.Flag))
      ?_ ?_ ?_ (√((actSlot c.q).width) * size (ind X : c.Flag)) ?_
  · rw [c.show_zero, pair_zero_left]
  · intro y z
    rw [c.show_cadd]
    exact pair_cadd ..
  · intro g hg
    rw [c.show_gateAct, ← warp_gates]
    have he : warp (c.P.act (gatesFixed d.script (fun _ => g))) (ind X : c.Flag) = ind X := by
      rw [warp_ind _ (act_gatesFixed_bijective c.P.toBAction _), h.route hg]
    exact (congrArg (pair _) he.symm).trans (pair_warp ..)
  · intro y
    exact (pair_le ..).trans_eq (by rw [c.size_show]; exact mul_right_comm ..)

lemma Uncolored.inf_sup_disjoint {X Y : c.Cut} (T : c.Tensor) (dI : Disjoint I J)
    (h : c.Uncolored I J X) (k : c.Uncolored I J Y) :
    c.Uncolored I J (X ⊓ Y) ∧ c.Uncolored I J (X ⊔ Y) := by
  have hi := h.still.inf k.still
  have hs := h.still.sup k.still
  suffices z : ∀ {x : c.State}, c.Marker J x →
      pair (c.showFlag x) (ind (X ⊓ Y) : c.Flag) = 0 ∧
      pair (c.showFlag x) (ind (X ⊔ Y) : c.Flag) = 0 from
    ⟨⟨hi,fun hx => (z hx).1⟩,⟨hs,fun hx => (z hx).2⟩⟩
  intro x hx
  have a := pair_supermod (ind X : c.Flag) (ind Y) (c.showFlag x)
  rw [← CutTheory.ind_inf, ← CutTheory.ind_sup] at a
  simp_rw [← AR.pair_comm (c.showFlag x)] at a
  constructor <;> linarith only [hi.nonpos_disjoint T dI hx, hs.nonpos_disjoint T dI hx, a, h.zero hx, k.zero hx]


open Stage.Obj
local instance dfitt9 (a : ActDataV u) : Fits a.S a.n := a.fits
local instance dfitst9 (a : Script) : Fits a.S a.n := a.fits

lemma Marker.fixed (h : c.Marker J x) {g : Gate} (hg : Based g I) (dI : Disjoint I J) :
    c.S.meter.act g x = x := by
  obtain ⟨y,hy,rfl⟩ := h
  have he : (fun v => c.S.meter.act g (y v)) = y := by
    funext v
    obtain ⟨z,hz,ez⟩ := hy v
    rw [← ez]
    exact eval_disjoint _ hz hg (Finset.disjoint_coe.mpr dI.symm)
  exact (c.site.law.act y g).symm.trans (congrArg c.site.price he)

lemma still_recipe (T : c.Tensor) {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Still I (c.S.view c.slot Z) := by
  intro g hg
  exact view_stable c.S.toFoldedSqFull c.slot (op_rat_gate _)
    (ModelFull.recipe_fine (S := c.S) hz).good
    (hz.stable_gate (c.S.calibrated T.tensor) hg disjoint_compl_right)

lemma vert_mul_display (c : SceneVExact d) {f g : d.script.R}
    (hf : f.Rat d.n) (hg : g.Rat d.n) :
    c.P.vert (f*g) = c.P.vert f * c.P.vert g :=
  c.P.act_mul (sc_rat_lift d.script hf) (sc_rat_lift d.script hg)

/-- Each marker has zero pairing on a pure projector. Its kernel supplies
the complementary inequality because every state cut is invariant. -/
lemma uncolored_proj (T : c.Tensor) (dI : Disjoint I J)
    {f : d.script.R} (hf : f.Good d.n) (hp : f.Pure) (hi : f * f = f) :
    c.Uncolored I J (c.P.vert f).range := by
  let a := c.P.vert f
  have hr := OpAlg.Good.rat hf
  have ha : a*a = a := (c.vert_mul_display hr hr).symm.trans (congrArg c.P.vert hi)
  have hc (g : Gate) : c.P.vert (Op.gate g) * a = a * c.P.vert (Op.gate g) := by
    unfold a
    rw [← c.vert_mul_display (op_rat_gate _) hr, ← c.vert_mul_display hr (op_rat_gate _),
      (op_pure_commute_gate hp g).eq]
  have hR : c.Still I a.range := by
    intro g _
    rw [← Hom.map_top]
    exact Hom.Stable.top.map (hc g)
  have hK : c.Still I a.ker := fun g _ => Hom.Stable.bot.comap (hc g)
  refine ⟨hR,fun {x} hx => ?_⟩
  have he (U : c.Cut) (hU : a.Stable U) :
      pair (ind U : c.Flag) (ind a.range) + pair (ind U : c.Flag) (ind a.ker) =
      len (ind U : c.Flag) := by
    rw [pair_ind', pair_ind', len_ind', ← Hom.map_eq_inf ha hU]
    exact a.rank U
  have hz := layered_eq ((Layered.pair_left (ind a.range : c.Flag)).add
    (Layered.pair_left (ind a.ker : c.Flag))) Layered.len
    (he _ Hom.Stable.top) (c.showFlag x) fun r => he _ (by
      rw [c.cut_show]
      exact view_stable c.S.toFoldedSqFull c.slot hr (state_good' _ _)
        (state_inv' _ _ hf hp))
  rw [c.len_show, hx.len_zero, mul_zero] at hz
  exact le_antisymm (hR.nonpos_disjoint T dI hx) (by linarith only [hz, hK.nonpos_disjoint T dI hx])

open Conjectures.Bsd.FsRebuildFixed.OpExt

lemma Marker.warp_fixed (h : c.Marker J x) (T : c.Tensor) (dI : Disjoint I J)
    {f : d.script.R} (hf : c.S.tape.Auto I f) :
    warp (c.P.vert f) (c.showFlag x) = c.showFlag x := by
  classical
  have hb := act_bijective_of_tape c.S.toFoldedSqFull c.slot (sc_rat_lift d.script hf.rat)
    (fun _ => hf.bij)
  have h0 := (c.exposes_raw x).warped (sc_rat_lift d.script hf.rat) (fun _ => hf.bij) hb
  have hs : warp (c.S.tape.act f) (c.S.rawFlag x) = c.S.rawFlag x := by
    apply warp_eq
    intro r
    obtain ⟨R,hR,hfR⟩ := hf.good.supp
    let A := (hR.inter_of_left {g | Based g (I : Set ℕ)}).toFinset
    have ht : f.Supported (A : Set Gate) := by
      obtain ⟨j,av,ha⟩ := op_exists_pay f
      apply (supported_iff_pay ha).mpr
      exact Filter.Eventually.mono (((supported_iff_pay ha).mp hfR).and
        ((supported_iff_pay ha).mp hf.supp)) fun k b i j g hn =>
          (Set.Finite.mem_toFinset _).mpr ⟨b.1 i j g hn,b.2 i j g hn⟩
    rw [Supported.expand ht, c.S.tape.act_sum A
      (fun g => OpAlg.Rat.mul (OpAlg.Good.rat (Good.piece hf.good g)) (op_rat_gate g))]
    apply Hom.Stable.sum
    intro g hg
    rw [c.S.tape.act_mul (OpAlg.Good.rat (Good.piece hf.good g)) (op_rat_gate g)]
    apply Hom.Stable.mul
    · rw [c.S.cut_rawFlag]
      exact state_inv' _ _ (Good.piece hf.good g) (pure_piece f g)
    · have bg : g ∈ R ∩ {g | Based g (I : Set ℕ)} := (Set.Finite.mem_toFinset _).mp hg
      apply (c.S.calibrated T.tensor).stable_gate_of_act
      change gateAct c.S.tape.motion g (c.S.rawFlag x) = _
      rw [← c.S.rawFlag_act, h.fixed bg.2 dI]
  change Exposes c.S.toFoldedSqFull c.slot (warp (c.S.tape.act f) (c.S.rawFlag x))
    (warp (c.P.vert f) (c.showFlag x)) at h0
  rw [hs] at h0
  exact Transport.unique h0 (c.exposes_raw x)

lemma uncolored_recipe (T : c.Tensor) (dI : Disjoint I J)
    {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Uncolored I J (c.S.view c.slot Z) := by
  induction hz with
  | bot => rw [core_view_bot]; exact .bot_disjoint
  | top => rw [core_view_top]; exact .top_disjoint
  | @ray z hz r =>
    refine ⟨still_recipe T (.ray hz r), fun {x} hx => ?_⟩
    rw [c.S.eval_raw, c.S.cut_rawFlag]
    have hon := T.ch_on (show c.S.meter.Ch I (c.S.meter.eval z) from ⟨z,hz,rfl⟩)
    let U := cut (c.S.meter.eval z) r
    have hu : T.block.On I (ind U : c.State) := by
      intro a
      change cut (ind U : c.State) a ∈ T.block.lattice I
      rw [Flags.cut_ind]
      by_cases ha : a ≤ 0
      · rw [if_pos ha]
        exact (⊤ : T.block.lattice I).property
      · rw [if_neg ha]
        by_cases hb : a ≤ 1
        · rw [if_pos hb]
          exact hon r
        · rw [if_neg hb]
          exact (⊥ : T.block.lattice I).property
    have he := block_pair T.block (Finset.disjoint_coe.mpr dI.symm) (hx.on T) hu
    erw [hx.len_zero, zero_mul] at he
    change pair _ (ind (realize c.S.toFoldedSqFull c.slot U) : c.Flag) = _
    rw [← push_ind' (X := c.State) (Y := c.Flag) (embed_toPush c.embed)]
    exact (c.pair_show x (ind U)).trans (mul_eq_zero_of_right _ he)
  | proj hf hp hi =>
    rw [← Hom.map_top, core_view_map _ _ (fineTop c.S.toFoldedSqFull).good
      (OpAlg.Good.rat hf), core_view_top, Hom.map_top]
    exact uncolored_proj T dI hf hp hi
  | @map f hf Z hz ih =>
    refine ⟨still_recipe T (.map hf hz), fun {x} hx => ?_⟩
    rw [core_view_map _ _ (ModelFull.recipe_fine (S := c.S) hz).good hf.rat]
    have hb := act_bijective_of_tape c.S.toFoldedSqFull c.slot (sc_rat_lift d.script hf.rat)
      (fun _ => hf.bij)
    rw [← hx.warp_fixed T dI hf, ← warp_ind _ hb, pair_warp]
    exact ih.zero hx
  | inf h k ih ik =>
    rw [core_view_inf _ _ (ModelFull.recipe_fine (S := c.S) h).good
      (ModelFull.recipe_fine (S := c.S) k).good]
    exact (ih.inf_sup_disjoint T dI ik).1
  | sup h k ih ik =>
    rw [core_view_sup _ _ (ModelFull.recipe_fine (S := c.S) h).good
      (ModelFull.recipe_fine (S := c.S) k).good]
    exact (ih.inf_sup_disjoint T dI ik).2


open Pas
variable {w : WorkshopV d (scale c.q)} {K : ArchKitV d.arena}
    {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : SeedV c.S.tape c.S.raw K w c.l y) (h : Exposes c.S.toFoldedSqFull c.slot y Y)
include p h

lemma display_pair_dummy (T : c.Tensor) :
    pair (clip y (-C0) C0) (c.S.raw.f u.base c.l.dummy) = 0 := by
  apply (mul_eq_zero.mp (show c.slot.val.width * _ = 0 from ?_)).resolve_left
    (by change (actSlot c.q).width ≠ 0; rw [actSlot_width_eq]; exact (mul_pos (scale_pos c.q) (by norm_num)).ne')
  rw [← (h.clip ..).pairwise (c.exposes_f _)]
  refine Uncolored.flag (I := c.l.y.bits) (J := c.l.dummy.bits) (fun t => ?_)
    (.ch (c.S.meter.ch_f _ c.l.dummy.balanced c.l.dummy.dep))
  rw [CutTheory.cut_clip]
  split_ifs
  · exact .top_disjoint
  · rw [h.shows]
    exact uncolored_recipe T c.l.dummy_disjoint_y.symm (p.recipe_Y t)
  · exact .bot_disjoint

open Classical in
lemma display_pair_perm (T : c.Tensor) (σ : d.script.Br) :
    (if σ ∈ d.arena.active then (1 : ℝ) else 0) ≤
      pair (warp (c.S.tape.act (Op.gate (permV d c.l σ))) (clip y (-C0) C0))
        (c.S.raw.f u.base c.l.y) := by
  have eq (r : Conjectures.Bsd.ShaAvArenaV2.Reg (pΓ u)) (hk : ∀ x z, r x = r z ↔
      c.l.y (permV d c.l σ x) = c.l.y (permV d c.l σ z)) :
      warp (c.S.tape.act (Op.gate (permV d c.l σ))) (c.S.raw.f u.base r) =
      c.S.raw.f u.base c.l.y := by
    rw [← (c.S.calibrated T.tensor).act]
    exact c.S.raw.act_f _ _ r.balanced c.l.y.balanced hk
  split
  · rename_i ha
    rw [← eq c.l.y (by
      intro x z
      have e (b : TapeBits) : c.l.y (permV d c.l σ b) = (d.arena.action σ) (c.l.y b) := by
        simp only [permV, if_pos ha]
        exact c.l.y.put_apply _ _
      rw [e,e]
      exact (d.arena.action σ).injective.eq_iff.symm), pair_warp]
    exact p.correlation
  · rename_i ha
    rw [← eq c.l.dummy (by
      have e (b : TapeBits) : c.l.y (permV d c.l σ b) = c.l.dummy b := by
        simp only [permV, if_neg ha]
        let P := c.l.dummy.prod c.l.y c.l.dummy_disjoint_y
        exact congrArg Prod.snd (P.put_apply b ((P b).2,(P b).1))
      intro x z
      rw [e,e]), pair_warp, display_pair_dummy p h T]

lemma display_correlation (T : c.Tensor) :
    (actSlot c.q).width / u.Y ≤
      pair (routeFixed c.P.toBAction (permV d c.l) (clip Y (-C0) C0))
        (c.showFlag c.normalized) := by
  classical
  change _ ≤ pair _ (c.showFlag (c.S.meter.f u.base c.l.y))
  rw [(c.transported_route (h.clip ..) _).pair_eq (c.exposes_f _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _ => display_pair_perm p h T σ))
    (div_nonneg c.embed.nonneg (scriptGFixed_pos d.script).le))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have n : (Nat.card d.script.Br : ℝ) ≤ u.Y * (d.arena.active.card : ℝ) := d.arena.active_many
  rw [Nat.card_eq_fintype_card, card_br_fixed d.script] at n
  change c.slot.val.width / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (pY_pos u) (scriptGFixed_pos d.script), mul_assoc,
    mul_comm _ (u.Y : ℝ)]
  exact mul_le_mul_of_nonneg_left n c.embed.nonneg

lemma display_pulse (T : c.Tensor) : c.PulseV Y where
  size_sq := seed_display_size p h
  fixed g hg := by
    have e (σ) : warp (c.S.tape.act (Op.gate (g σ))) y = y :=
      warp_eq _ _ fun t => (p.recipe_Y t).stable_gate (c.S.calibrated T.tensor)
        (hg σ) (Finset.disjoint_coe.mpr c.l.disj)
    have hh := c.transported_route h g
    simp only [e] at hh
    exact Transport.unique hh h
  ortho hx := by
    refine Uncolored.flag (I := c.l.y.bits) (J := c.l.mark.bits) (fun t => ?_) (.ch hx)
    rw [h.shows]
    exact uncolored_recipe T c.l.disj (p.recipe_Y t)
  absorb := seed_display_absorb p h (c.S.calibrated T.tensor)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Conjectures.Bsd.ShaWearFixed

namespace Conjectures.Bsd.ShaAvActivationPrimer.Display

variable [TapeTheoryFull] {D : Script} (S : FoldedSqFull D) (s : S.menu)

lemma view_finset {ι : Type} (A : Finset ι) (x : ι → S.tape.Cut) (h : ∀ i, S.Good (x i)) :
    S.Good (⨆ i ∈ A, x i) ∧ S.view s (⨆ i ∈ A, x i) = ⨆ i ∈ A, S.view s (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using And.intro S.tie.bot (core_view_bot S s)
  | insert i A hi ih =>
    simp only [Finset.iSup_insert]
    exact ⟨core_good_sup S (h i) ih.1, (core_view_sup S s (h i) ih.1).trans
      (congrArg (S.view s (x i) ⊔ ·) ih.2)⟩

lemma view_mask {ι : Type} [Fintype ι] (p : ι → Prop) (x : ι → S.tape.Cut)
    (h : ∀ i, S.Good (x i)) :
    S.Good (⨆ i, ⨆ _ : p i, x i) ∧
      S.view s (⨆ i, ⨆ _ : p i, x i) = ⨆ i, ⨆ _ : p i, S.view s (x i) := by
  classical
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    view_finset S s (Finset.univ.filter p) x h

lemma cut_integrable [FlagTheory.{1}] {X : Type 1} [Flags X] {x : X}
    (hx : Simple x) (f : AR.Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

lemma cost_absorb (u : ParamV) (q : ℚ) :
    (C0 - -C0) * (scale q * u.L ^ 4) + scale q * u.L ^ 4 ≤ scale q * u.X := by
  have hL : u.L = Real.log u.X * 100 := rfl
  have h := Real.pow_div_factorial_le_exp (Real.log u.X)
    (Real.log_nonneg (param_one_lt_X u.base).le) 5
  rw [Real.exp_log (param_X_pos_V u)] at h
  have hl : 1e40 ≤ Real.log u.X := by
    have hb := param_exp_le_L u.base
    change Real.exp 1e100 ≤ u.L at hb
    linarith only [hL,hb,Real.add_one_le_exp (1e100:ℝ)]
  have hh : (C0 - -C0) * u.L ^ 4 + u.L ^ 4 ≤ u.X := by
    refine le_trans ?_ h
    rw [hL]
    norm_num [C0, Nat.factorial]
    nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.log u.X ^ 4 from by positivity),
      show 0 ≤ Real.log u.X ^ 4 from by positivity]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (scale_pos q).le)

end Conjectures.Bsd.ShaAvActivationPrimer.Display

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open Stage.Obj
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)
local instance dnfv9 (a : ActDataV u) : NumberField a.K := a.nf
local instance dgalv9 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance dixv9 (a : ActDataV u) : NSA.HIdx a.S := a.idx
local instance dfv9 (a : ActDataV u) : Fits a.S a.n := a.fits

lemma rail_eq_blocks (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] (r : ℝ) :
    c.rail w N r = ⨆ i : Fin N, ⨆ _ : r ≤ Mesh.tilt N i,
      (c.P.vert (opBlockExact (w.label N) i)).range := by
  unfold rail CabinetFull.web
  refine iSup_congr fun i => ?_
  change (c.P.vert (opBlockExact (w.label N) i)).map
    (c.S.suffix c.slot (if r ≤ Mesh.tilt N i then none else some c.slot.val)) = _
  by_cases hi : r ≤ Mesh.tilt N i
  · rw [if_pos hi]
    change (c.P.vert (opBlockExact (w.label N) i)).map ⊤ = _
    simp [hi, Hom.map_top]
  · rw [if_neg hi, suffix_self c.S.toSquareFull]
    simp [hi, Hom.map_bot]

lemma exposes_offset (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] :
    Exposes c.S.toFoldedSqFull c.slot (w.offset c.S.tape N) (c.offset w N) := by
  have h (r : ℝ) : c.S.Good (cut (w.offset c.S.tape N) r) ∧
      c.S.view c.slot (cut (w.offset c.S.tape N) r) = c.rail w N r := by
    rw [w.cut_offset, c.rail_eq_blocks]
    have e := view_mask c.S.toFoldedSqFull c.slot (fun i : Fin N => r ≤ Mesh.tilt N i)
      (fun i => (c.S.tape.act (opBlockExact (w.label N) i)).range)
      (fun i => by rw [← Hom.map_top]; exact core_map_good _ c.S.tie.top (rat_opBlockExact ..))
    refine ⟨e.1, e.2.trans (iSup_congr fun i => iSup_congr fun _ => ?_)⟩
    rw [← Hom.map_top, core_view_map _ _ c.S.tie.top (rat_opBlockExact ..), core_view_top, Hom.map_top]
  obtain ⟨X,hX⟩ := exists_exposes c.slot (fun r => (h r).1)
  have he : c.rail w N = cut X := funext fun r => (h r).2.symm.trans (hX.shows r).symm
  have ec : c.offset w N = X := by
    rw [offset,he]
    exact cut_ext' fun t => congrFun (cut_assemble' (isFil_cut X)) t
  rwa [ec]

variable {c} {z : F c.S.tape.Cut} {Z : c.Flag}

lemma tally_balance (h : Exposes c.S.toFoldedSqFull c.slot z Z)
    (k : Simple z) (b : InCap (-C0) C0 z)
    (hv : ∀ r, c.balance (c.S.view c.slot (cut z r)) ≤ c.critical.mass + c.S.tape.ht (cut z r)) :
    (∫ r in Ioc (-C0) C0, c.balance (cut Z r)) ≤ (C0 - -C0) * c.critical.mass +
      Arch.spread c.S.tape.ht z := by
  change _ ≤ _ + Conjectures.Bsd.PriceFixed.spread c.S.tape.ht z
  rw [k.spread_eq c.S.tape_valid.cheap_bot.2 b, c.S.tape_valid.cheap_top.2, mul_zero, zero_add]
  have e : (∫ _ : ℝ in Ioc (-C0) C0, c.critical.mass) = (C0 - -C0) * c.critical.mass := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num [C0]), smul_eq_mul]
  rw [← e, ← integral_add (cut_integrable k (fun _ => c.critical.mass)) (cut_integrable k _)]
  refine integral_mono (cut_integrable (h.simple k) c.balance)
    (cut_integrable k (fun U => c.critical.mass + c.S.tape.ht U)) ?_
  intro r
  dsimp only
  rw [h.shows]
  exact hv r


open Conjectures.Bsd.ShaAvActivationPrimer.Arch

private lemma path_length_cost (u : ParamV) :
    ((2 * u.dim * (pCap u + 1) : ℕ) : ℝ) * (1 / u.P ^ (7 * Param.A)) ≤
      1 / u.P ^ (2 * Param.A) := by
  have he : (pCap u : ℝ) = u.P ^ Param.A := by
    change ((2 ^ ((100 * Param.A) * u.big.t) : ℕ) : ℝ) =
      (((2 ^ u.big.t : ℕ) : ℝ) ^ (100:ℕ)) ^ Param.A
    rw [Nat.mul_comm, pow_mul, Nat.cast_pow, pow_mul]
  have hL : (u.dim : ℝ) ≤ u.P ^ Param.A :=
    (dim_le_LV u).trans (L_le_power_P u (by decide))
  have hl : (4:ℝ) ≤ u.P ^ Param.A := large_powerV u (by decide) (by norm_num)
  have bound : ((2 * u.dim * (pCap u + 1) : ℕ) : ℝ) ≤ u.P ^ (5 * Param.A) := by
    push_cast
    rw [he, Nat.mul_comm 5, pow_mul]
    generalize u.P ^ Param.A = x at *
    have h₀ : 0 ≤ x := by linarith
    calc
      _ ≤ 2 * x * (x + 1) := by gcongr
      _ ≤ 4 * x ^ 2 := by nlinarith
      _ ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x)]
      _ ≤ x ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [show 7 * Param.A = 5 * Param.A + 2 * Param.A by decide,pow_add]
  generalize 2 * Param.A = j
  generalize 5 * Param.A = k at *
  have hj := pow_P_posV u j
  have hk := pow_P_posV u k
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (mul_pos hk hj) hj,one_mul]
  exact mul_le_mul_of_nonneg_right bound hj.le

variable {w : WorkshopV d (scale c.q)} {K : ArchKitV d.arena}
    {y : F c.S.tape.Cut} {N : ℕ} [NeZero N]

lemma tape_path (s : SwitchV d.arena c.M)
    (step : ∀ X X', Eligible d.n c.l.safe X → Eligible d.n c.l.safe X' → TriV w X →
      StepV w K c.l s X X' →
      gap (unwarp (c.S.tape.act X) z) (unwarp (c.S.tape.act X') z) ≤
        1 / u.P ^ (7 * Param.A))
    {X X'} (h : CloseV w K c.l s X X') :
    gap (unwarp (c.S.tape.act X) z) (unwarp (c.S.tape.act X') z) ≤
      1 / u.P ^ (2 * Param.A) := by
  obtain ⟨f,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (c.S.tape.act (f i)) z
  have k (i : ℕ) (hi : i ≤ 2*u.dim*(pCap u+1)) :
      gap (g 0) (g i) ≤ i * (1 / u.P ^ (7 * Param.A)) := by
    induction i with
    | zero => rw [Nat.cast_zero, zero_mul]; exact (gap_eq_zero.mpr le_rfl).le
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (step _ _ (a _).1 (a _).1 (a _).2 (b i (by omega))))
  exact (k _ le_rfl).trans (path_length_cost u)

lemma display_paths (h : Exposes c.S.toFoldedSqFull c.slot z Z)
    (path : ∀ s X X', CloseV w K c.l s X X' →
      gap (unwarp (c.S.tape.act X) z) (unwarp (c.S.tape.act X') z) ≤
        1 / u.P ^ (2 * Param.A)) : c.AtPaths w K Z := by
  intro s b b' k
  have hb (σ) : Eligible d.n c.l.safe (b σ) := by
    obtain ⟨f,h₀,_,a,_⟩ := (k σ).via
    rw [← h₀]
    exact (a 0).1
  rw [(c.transported_unwarp h hb).gap_eq
    (c.transported_unwarp h fun σ => (k σ).finalEligible)]
  refine (c.slot_sum_le (fun σ => path s _ _ (k σ))).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (scale_pos c.q).le (by norm_num)) (pow_P_posV u _).le

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma balance_view {x : c.S.tape.Cut} (hx : c.S.Fine x) :
    c.balance (c.S.view c.slot x) ≤ c.critical.mass + c.S.tape.ht x := by
  have h : -c.S.tape.ht x ≤ c.critical.price (c.S.view c.slot x) :=
    feeViewHeight c.S.toFoldedSqFull c.slot (ShaAccessExact.actSlot_nu_le c.q) hx
  unfold balance
  linarith only [h]

lemma mount (p : SeedV c.S.tape c.S.raw K w c.l y)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (close : dist z (clip y (-C0) C0) ≤ 1 / u.L + fogV u)
    (simple : Simple z) (cap : InCap (-C0) C0 z)
    (recipe : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ r, c.S.tape.Recipe c.S.raw I (cut z r))
    (fresh : ∀ r, c.S.tape.Fresh w.probe (cut z r))
    (height : Arch.spread c.S.tape.ht z ≤ scale c.q * u.L ^ 4)
    (balance_bound : ∀ r, c.balance (c.S.view c.slot (cut z r)) ≤
      c.critical.mass + c.S.tape.ht (cut z r))
    (endpoint : ∀ (s : SwitchV d.arena c.M) σ X G, c.EndMove w K s σ X G →
      dist (unwarp (c.S.tape.act X) (clip y (-C0) C0))
        (warp (c.S.tape.act (Op.gate G)) (clip y (-C0) C0)) ≤
          fogV u + 1 / u.P ^ (8 * Param.A))
    (path : ∀ s X X', CloseV w K c.l s X X' →
      gap (unwarp (c.S.tape.act X) (cadd z (w.offset c.S.tape N)))
        (unwarp (c.S.tape.act X') (cadd z (w.offset c.S.tape N))) ≤
        1 / u.P ^ (2 * Param.A)) :
    ∃ Y Z, c.Primer w K N Y Z := by
  obtain ⟨Y,h⟩ := display_seed_exists p
  obtain ⟨I,dI,g⟩ := recipe
  obtain ⟨Z,k⟩ := exists_exposes c.slot
    (fun r => (ModelFull.recipe_fine (S := c.S) (g r)).good)
  refine ⟨Y,Z,display_pulse p h T,display_correlation p h T,display_ends p (h.clip ..) endpoint,
    display_close h k close,k.simple simple,k.cap (by norm_num [C0]) cap,
    ?_,display_fresh k fresh,⟨I,dI,?_⟩,?_,
    display_paths (k.cadd (c.exposes_offset w N)) path⟩
  · intro r
    rw [k.shows]
    exact .view (ModelFull.recipe_fine (S := c.S) (g r))
  · intro r
    rw [k.shows]
    exact uncolored_recipe T dI (g r)
  · exact (tally_balance k simple cap balance_bound).trans
      ((add_le_add (mul_le_mul_of_nonneg_left low (by norm_num [C0])) height).trans
        (cost_absorb u c.q))


lemma orthogonal_raw_clip (T : c.Tensor) {I J : Finset ℕ} {x y : F c.S.tape.Cut}
    (dI : Disjoint I J) (hx : c.S.raw.Ch I x) (hy : c.S.raw.Ch J y) :
    pair x (clip y (-C0) C0) = 0 := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have ax := T.ch_on (show c.S.meter.Ch I (c.S.meter.eval v) from ⟨v,hv,rfl⟩)
  have ay := T.ch_on (show c.S.meter.Ch J (c.S.meter.eval w) from ⟨w,hw,rfl⟩)
  have ky : T.block.On J (clip (c.S.meter.eval w) (-C0) C0) := by
    intro r
    erw [CutTheory.cut_clip]
    split_ifs
    · exact (⊤ : T.block.lattice J).property
    · exact ay r
    · exact (⊥ : T.block.lattice J).property
  have he := block_pair T.block (Finset.disjoint_coe.mpr dI) ax ky
  erw [len_eval,zero_mul] at he
  rw [c.S.eval_raw,c.S.eval_raw]
  let e := embed_states' c.S.toFoldedSqFull
  have k : c.S.rawFlag (clip (c.S.meter.eval w) (-C0) C0) =
      clip (c.S.rawFlag (c.S.meter.eval w)) (-C0) C0 :=
    push_clip_exact (X := c.State) (Y := F c.S.tape.Cut) (embed_toPush e) _ _ _
  rw [← k]
  exact (embed_pair_push (X := c.State) (Y := F c.S.tape.Cut) e _ _).trans
    (mul_eq_zero_of_right _ he)

private lemma canvas_existsV {D : Script} {S : SquareFull D} (t : TapeFull S)
    [Fact t.Valid] (v : ParamV) {s : ℝ} (hs : 0 < s) :
    Nonempty (Canvas t (cellsV v) (widthV v s)) := by
  apply Canvas.nonempty
  · have h := param_L_pos_V v
    unfold widthV
    positivity
  · exact Nat.lt_of_le_of_lt (Nat.zero_le (rowsV v)) (rows_ltV v)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
theorem seed_startV (c : SceneVExact d) (T : c.Tensor)
    (w : WorkshopV d (scale c.q)) (K : ArchKitV d.arena) :
    ∃ Y, SeedV c.S.tape c.S.raw K w c.l Y ∧
      StartV c.S.tape c.S.raw w Y ((ribbonV u).round Y) := by
  letI : Fact c.S.tape.Valid := ⟨c.S.tape_valid⟩
  have hm := c.S.calibrated T.tensor
  let a := Classical.choice (canvas_existsV c.S.tape u w.pos)
  obtain ⟨q,ho,hB⟩ := Spectator.seed_portV d w
  letI := seed_indexV u d.n (scale c.q)
  obtain ⟨Y,source,_,seed⟩ := a.make_seedV hm K c.l w q ho (c.orthogonal_raw_clip T)
  exact ⟨Y,seed,Canvas.start_roundV hm w ho source hB⟩

theorem seed_displayV (c : SceneVExact d) (T : c.Tensor)
    (w : WorkshopV d (scale c.q)) (K : ArchKitV d.arena) :
    ∃ Y, c.PulseV Y ∧ (actSlot c.q).width / u.Y ≤
      pair (routeFixed c.P.toBAction (permV d c.l) (clip Y (-C0) C0)) (c.showFlag c.normalized) := by
  obtain ⟨y,p,_⟩ := c.seed_startV T w K
  obtain ⟨Y,h⟩ := display_seed_exists p
  exact ⟨Y,display_pulse p h T,display_correlation p h T⟩

end Conjectures.Bsd.ShaAccessExact.SceneVExact
