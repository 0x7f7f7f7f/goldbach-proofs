import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM03
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM04
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM05: concatenation of OpsTurnAndSpin, OpsMeterAndWProd. -/

/-! ### Begin original module OpsTurnAndSpin -/
section

/-!
`OpsTurnAndSpin.lean`: `Ops/Support` tail, `Ops/Compose`, `Ops/Silent`,
`Ops/Turn`, and `Ops/Spin` over `ModelFull` + `sqExactPrice` (`p653`).
Zero `p647`. Zero `OpsFlags.lean`/`M20Edge` imports.
-/


noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology MeasureTheory ProbabilityTheory
open Set hiding pair_comm
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. `FoldedSqFull` State Helpers, `Ops/Support` Tail, & `Ops/Compose` -/

section SupportComposeSec

variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script}

private lemma idx_both_E {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (K L : T.Lat) (s : ℝ) :
    U.idx (K.down s) (L.down s) = U.idx K L := by
  have a := U.idx_add K (K.down s) (L.down s)
  have b := U.idx_add K L (L.down s)
  rw [U.idx_down] at a b
  linarith

variable (S : FoldedSqFull D)

lemma sq_nice_iff (X : FoldedSqFull.states S) : S.Nice X.val ↔ S.tape.Small X.val :=
  ⟨fun h => h.small, fun h => ⟨⟨sq_good_of_mem S X, h⟩, sq_inv_of_mem S X⟩⟩

lemma sq_nice_of_cheap {X : FoldedSqFull.states S} (h : S.tape.Cheap X.val) :
    S.Nice X.val :=
  (sq_nice_iff S X).mpr h.1

lemma sq_nice_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On S.Good)
    (hi : B.On S.tape.Sp) (s : ℝ) :
    S.Nice (S.tape.hn B s) := by
  have hsm : S.tape.Small (S.tape.hn B s) :=
    (delay_opt_leader (S.tape_valid.delay_good B) s).1
  exact ⟨⟨S.tie.good_hn ha hb s, hsm⟩, S.tape_valid.sp_hn hi s⟩

private lemma sq_defect_nonneg (X : S.tape.Cut) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w * len X - len (S.tape.sat X w) := by
  have h1 := S.tape_valid.len_le_generic (S.tape_valid.module_sat X) hw
  have h2 := mul_le_mul_of_nonneg_left (len_mono (S.tape_valid.generic_sat_le X)) hw
  linarith

private lemma sq_defect_le_ht {X : S.tape.Cut} (hX : S.tape.Small X) (w : ℝ) :
    w * len X - len (S.tape.sat X w) ≤ S.tape.ht X := by
  obtain ⟨r, hr⟩ := hX
  exact le_ciSup (f := fun v => v * len X - len (S.tape.sat X v))
    ⟨r, by rintro _ ⟨v, rfl⟩; linarith [hr v]⟩ w

private lemma sq_sat_mono {X Y : S.tape.Cut} (hXY : X ≤ Y) (hY : S.tape.Small Y) :
    S.tape.sat X ≤ S.tape.sat Y :=
  S.tape_valid.le_sat_of_small (S.tape_valid.module_sat X) hY
    ((S.tape_valid.generic_sat_le X).trans hXY)

private lemma sq_small_inf_sup {X Y : S.tape.Cut} (hX : S.tape.Small X) (hY : S.tape.Small Y) :
    S.tape.Small (X ⊓ Y) ∧ S.tape.Small (X ⊔ Y) := by
  have hbound : ∀ w : ℝ, 0 ≤ w →
      w * len (X ⊓ Y) - len (S.tape.sat (X ⊓ Y) w) ≤ S.tape.ht X + S.tape.ht Y ∧
      w * len (X ⊔ Y) - len (S.tape.sat (X ⊔ Y) w) ≤ S.tape.ht X + S.tape.ht Y := by
    intro w hw
    have hvalS := len_val (S.tape.sat X w) (S.tape.sat Y w)
    have hvalC := len_val X Y
    have hinf : S.tape.sat (X ⊓ Y) w = S.tape.sat X w ⊓ S.tape.sat Y w := by
      rw [S.tape_valid.sat_inf]; rfl
    have hsup_le : S.tape.sat X w ⊔ S.tape.sat Y w ≤ S.tape.sat (X ⊔ Y) w := by
      have h1 : S.tape.sat X ≤ S.tape.sat (X ⊔ Y) := by
        have e : X = X ⊓ (X ⊔ Y) := (inf_eq_left.mpr le_sup_left).symm
        conv_lhs => rw [e, S.tape_valid.sat_inf]
        exact inf_le_right
      have h2 : S.tape.sat Y ≤ S.tape.sat (X ⊔ Y) := by
        have e : Y = Y ⊓ (X ⊔ Y) := (inf_eq_left.mpr le_sup_right).symm
        conv_lhs => rw [e, S.tape_valid.sat_inf]
        exact inf_le_right
      exact sup_le (h1 w) (h2 w)
    have h1 := sq_defect_le_ht S hX w
    have h2 := sq_defect_le_ht S hY w
    have h3 : len (S.tape.sat X w ⊔ S.tape.sat Y w) ≤ w * len (X ⊔ Y) := by
      have hM : S.Module (S.tape.sat X ⊔ S.tape.sat Y) := by
        intro f hf hsc a b hab
        change (S.send f a b).map (S.tape.sat X a ⊔ S.tape.sat Y a) ≤
          S.tape.sat X b ⊔ S.tape.sat Y b
        rw [Stage.Obj.Hom.map_sup]
        exact sup_le_sup (S.tape_valid.module_sat X hf hsc hab) (S.tape_valid.module_sat Y hf hsc hab)
      have hG : S.tape.generic (S.tape.sat X ⊔ S.tape.sat Y) ≤ X ⊔ Y := by
        rw [S.tape_valid.generic_sup]
        exact sup_le_sup (S.tape_valid.generic_sat_le X) (S.tape_valid.generic_sat_le Y)
      exact (S.tape_valid.len_le_generic hM hw).trans (mul_le_mul_of_nonneg_left (len_mono hG) hw)
    have h4 : 0 ≤ w * len (X ⊓ Y) - len (S.tape.sat (X ⊓ Y) w) :=
      sq_defect_nonneg S (X ⊓ Y) hw
    have h5 : len (S.tape.sat X w ⊔ S.tape.sat Y w) ≤ len (S.tape.sat (X ⊔ Y) w) :=
      len_mono hsup_le
    have hinf_len : len (S.tape.sat (X ⊓ Y) w) = len (S.tape.sat X w ⊓ S.tape.sat Y w) := by
      rw [hinf]
    have h6 : 0 ≤ w * len (X ⊔ Y) - len (S.tape.sat (X ⊔ Y) w) :=
      sq_defect_nonneg S (X ⊔ Y) hw
    have h7 : w * len (X ⊓ Y) + w * len (X ⊔ Y) = w * len X + w * len Y := by
      linarith [congrArg (w * ·) hvalC]
    constructor <;> linarith
  exact ⟨⟨S.tape.ht X + S.tape.ht Y, fun w => by
      rcases le_total 0 w with hw | hw
      · linarith [(hbound w hw).1]
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hw (len_nonneg (X ⊓ Y))
        have h2 : 0 ≤ len (S.tape.sat (X ⊓ Y) w) := len_nonneg _
        have h3 : 0 ≤ S.tape.ht X := ht_nonneg_fixed S hX
        have h4 : 0 ≤ S.tape.ht Y := ht_nonneg_fixed S hY
        linarith⟩,
    ⟨S.tape.ht X + S.tape.ht Y, fun w => by
      rcases le_total 0 w with hw | hw
      · linarith [(hbound w hw).2]
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hw (len_nonneg (X ⊔ Y))
        have h2 : 0 ≤ len (S.tape.sat (X ⊔ Y) w) := len_nonneg _
        have h3 : 0 ≤ S.tape.ht X := ht_nonneg_fixed S hX
        have h4 : 0 ≤ S.tape.ht Y := ht_nonneg_fixed S hY
        linarith⟩⟩

lemma sq_basis_cheap : IsBasisLatE (FoldedSqFull.cheapSet S) where
  supClosed a b ha hb := by
    have hsm := (sq_small_inf_sup S ha.1 hb.1).2
    refine ⟨hsm, le_antisymm ?_ (ht_nonneg_fixed S hsm)⟩
    have := S.tape_valid.deg_grade (B := []) (op_good_gate (1 : Gate))
      (fun _ hm => nomatch hm) ha.1 hb.1
    rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one,
      Stage.Obj.Hom.one_map, Stage.Obj.Hom.one_comap] at this
    dsimp only at this
    simp only [show S.tape.deg [] = fun X => -S.tape.ht X from funext (deg_nil_fixed S),
      ha.2, hb.2] at this
    have hc : Op.cost D.n (1 : D.R) = 0 := by
      have h0 := op_cost_gate (D := D) (1 : Gate)
      rwa [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one] at h0
    rw [hc] at this
    change S.tape.ht (a.val ⊔ b.val) ≤ 0
    linarith [ht_nonneg_fixed S (sq_small_inf_sup S ha.1 hb.1).1]
  infClosed a b ha hb := by
    have hsm := (sq_small_inf_sup S ha.1 hb.1).1
    refine ⟨hsm, le_antisymm ?_ (ht_nonneg_fixed S hsm)⟩
    have := S.tape_valid.deg_grade (B := []) (op_good_gate (1 : Gate))
      (fun _ hm => nomatch hm) ha.1 hb.1
    rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one,
      Stage.Obj.Hom.one_map, Stage.Obj.Hom.one_comap] at this
    dsimp only at this
    simp only [show S.tape.deg [] = fun X => -S.tape.ht X from funext (deg_nil_fixed S),
      ha.2, hb.2] at this
    have hc : Op.cost D.n (1 : D.R) = 0 := by
      have h0 := op_cost_gate (D := D) (1 : Gate)
      rwa [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one] at h0
    rw [hc] at this
    change S.tape.ht (a.val ⊓ b.val) ≤ 0
    linarith [ht_nonneg_fixed S (sq_small_inf_sup S ha.1 hb.1).2]
  bot_mem := S.tape_valid.cheap_bot
  top_mem := S.tape_valid.cheap_top

lemma sq_nice_top : S.Nice ⊤ :=
  sq_nice_of_cheap S (X := ⊤) S.tape_valid.cheap_top

lemma sq_nice_bot : S.Nice ⊥ :=
  sq_nice_of_cheap S (X := ⊥) S.tape_valid.cheap_bot

lemma sq_nice_inf {X Y : S.tape.Cut} (hX : S.Nice X) (hY : S.Nice Y) :
    S.Nice (X ⊓ Y) := by
  have hgr := (S.tie.grade hX.good hY.good (op_good_gate (1 : Gate))).1
  rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one,
    Stage.Obj.Hom.one_comap] at hgr
  have hsm := (sq_small_inf_sup S hX.small hY.small).1
  have hsp : S.tape.Sp (X ⊓ Y) := fun f hf hp => by
    change (S.tape.act f).map (X ⊓ Y) ≤ X ⊓ Y
    exact le_inf ((S.tape.act f).map_mono inf_le_left |>.trans (hX.inv hf hp))
      ((S.tape.act f).map_mono inf_le_right |>.trans (hY.inv hf hp))
  exact ⟨⟨hgr, hsm⟩, hsp⟩

lemma sq_nice_sup {X Y : S.tape.Cut} (hX : S.Nice X) (hY : S.Nice Y) :
    S.Nice (X ⊔ Y) := by
  have hgr := (S.tie.grade hX.good hY.good (op_good_gate (1 : Gate))).2
  rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one,
    Stage.Obj.Hom.one_map] at hgr
  have hsm := (sq_small_inf_sup S hX.small hY.small).2
  have hsp : S.tape.Sp (X ⊔ Y) := fun f hf hp => by
    change (S.tape.act f).map (X ⊔ Y) ≤ X ⊔ Y
    rw [Stage.Obj.Hom.map_sup]
    exact sup_le_sup (hX.inv hf hp) (hY.inv hf hp)
  exact ⟨⟨hgr, hsm⟩, hsp⟩

private lemma op_good_rat' {T : D.R} (h : Op.Good D.n T) : Op.Rat D.n T := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · have h1 : Op.Good D.n (Op.gate (1 : Gate) : D.R) := op_good_gate 1
    rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one] at h1
    change Op.Good D.n (Op.scalar 1 : D.R)
    rwa [show (Op.scalar 1 : D.R) = 1 from
      (Conjectures.Bsd.FsRebuildFixed.OpExt.scalar_one (S := D.S) (K := D.K) (G := Gate))]
  · change Op.Good D.n ((Op.scalar 1 : D.R) * T)
    rwa [show (Op.scalar 1 : D.R) = 1 from
      (Conjectures.Bsd.FsRebuildFixed.OpExt.scalar_one (S := D.S) (K := D.K) (G := Gate)),
      one_mul]

lemma sq_nice_mem_states {X : S.tape.Cut} (hX : S.Nice X) :
    X ∈ FoldedSqFull.states S := by
  have hle : ∀ L : CompleteSublattice S.tape.Cut,
      ((∀ ⦃Y⦄, S.Nice Y → Y ∈ L) ∧ (∀ g ⦃Y⦄, Y ∈ L → (S.tape.act (Op.gate g)).map Y ∈ L)) →
      ({⊥, ⊤, X} : Set S.tape.Cut) ⊆ (L : Set S.tape.Cut) := by
    intro L hL y hy
    rcases hy with rfl | rfl | rfl
    · rw [← sSup_empty]; exact L.sSupClosed' (Set.empty_subset _)
    · rw [← sInf_empty]; exact L.sInfClosed' (Set.empty_subset _)
    · exact hL.1 hX
  let LX : CompleteSublattice S.tape.Cut :=
    subLatOfClosedE S.tape.Cut {⊥, ⊤, X} (Or.inl rfl) (Or.inr (Or.inl rfl))
      (fun a b ha hb => by
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp)
      (fun a b ha hb => by
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp)
      (((Set.finite_singleton X).insert ⊤).insert ⊥).isClosed
  have hsub : LX ≤ FoldedSqFull.states S := le_sInf fun L hL => hle L hL
  exact hsub (Or.inr (Or.inr rfl))

lemma sq_mem_states_iff {X : S.tape.Cut} :
    X ∈ FoldedSqFull.states S ↔ X ∈ closure {Y | S.Nice Y} := by
  constructor
  · intro h
    let L : CompleteSublattice S.tape.Cut := subLatOfClosedE S.tape.Cut (closure {Y | S.Nice Y})
      (subset_closure (sq_nice_bot S)) (subset_closure (sq_nice_top S))
      (fun _ _ ha hb => map_mem_closure₂ continuous_sup ha hb fun _ h1 _ h2 => sq_nice_sup S h1 h2)
      (fun _ _ ha hb => map_mem_closure₂ continuous_inf ha hb fun _ h1 _ h2 => sq_nice_inf S h1 h2)
      isClosed_closure
    have hmul : ∀ (g₁ g₂ : Gate),
        S.tape.act (Op.gate (g₁ * g₂)) = S.tape.act (Op.gate g₁) * S.tape.act (Op.gate g₂) :=
      fun g₁ g₂ => by
        rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_mul,
          S.tape_valid.act_mul (op_good_rat' (op_good_gate g₁)) (op_good_rat' (op_good_gate g₂))]
    have hone : S.tape.act (Op.gate (1 : Gate)) = 1 := by
      rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one]
    have hL : (∀ ⦃Y⦄, S.Nice Y → Y ∈ L) ∧
        (∀ g ⦃Y⦄, Y ∈ L → (S.tape.act (Op.gate g)).map Y ∈ L) := by
      refine ⟨fun _ hY => subset_closure hY, fun g Y hY => ?_⟩
      let hfun : S.tape.Cut → S.tape.Cut := (S.tape.act (Op.gate g)).map
      let hinv : S.tape.Cut → S.tape.Cut := (S.tape.act (Op.gate g⁻¹)).map
      have hleft : ∀ Z, hinv (hfun Z) = Z := fun Z => by
        change (S.tape.act (Op.gate g⁻¹)).map ((S.tape.act (Op.gate g)).map Z) = Z
        rw [← Stage.Obj.Hom.mul_map, ← hmul, inv_mul_cancel, hone, Stage.Obj.Hom.one_map]
      have hright : ∀ Z, hfun (hinv Z) = Z := fun Z => by
        change (S.tape.act (Op.gate g)).map ((S.tape.act (Op.gate g⁻¹)).map Z) = Z
        rw [← Stage.Obj.Hom.mul_map, ← hmul, mul_inv_cancel, hone, Stage.Obj.Hom.one_map]
      have hlen : ∀ Z, len (hfun Z) = len Z := fun Z =>
        le_antisymm ((S.tape.act (Op.gate g)).len_map_le Z) (by
          have h1 : len (hinv (hfun Z)) ≤ len (hfun Z) := (S.tape.act (Op.gate g⁻¹)).len_map_le _
          rwa [hleft] at h1)
      have hmap_inf : ∀ A B, hfun (A ⊓ B) = hfun A ⊓ hfun B := fun A B => by
        refine le_antisymm
          (le_inf ((S.tape.act (Op.gate g)).map_mono inf_le_left)
                  ((S.tape.act (Op.gate g)).map_mono inf_le_right)) ?_
        have hA : hinv (hfun A ⊓ hfun B) ≤ A := by
          have h1 : hinv (hfun A ⊓ hfun B) ≤ hinv (hfun A) :=
            (S.tape.act (Op.gate g⁻¹)).map_mono inf_le_left
          rwa [hleft] at h1
        have hB : hinv (hfun A ⊓ hfun B) ≤ B := by
          have h1 : hinv (hfun A ⊓ hfun B) ≤ hinv (hfun B) :=
            (S.tape.act (Op.gate g⁻¹)).map_mono inf_le_right
          rwa [hleft] at h1
        calc hfun A ⊓ hfun B
            = hfun (hinv (hfun A ⊓ hfun B)) := (hright _).symm
          _ ≤ hfun (A ⊓ B) := (S.tape.act (Op.gate g)).map_mono (le_inf hA hB)
      have hcont : Continuous hfun := by
        refine (Isometry.of_dist_eq fun A B => ?_).continuous
        rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
        simp only [d1, gap_eq, ← hmap_inf, hlen]
      refine map_mem_closure hcont hY fun Z hZ => ?_
      have hgood : S.Good (hfun Z) := by
        have hgr := (S.tie.grade hZ.good S.tie.bot (op_good_gate g)).2
        have hbot : hfun Z ⊔ ⊥ = hfun Z := sup_bot_eq _
        rwa [hbot] at hgr
      have hsp : S.tape.Sp (hfun Z) := by
        intro f hf hp
        have hcomm : f * Op.gate g = Op.gate g * f := by
          have hc := op_pure_conj_gate g hp
          have := (show Commute f (Op.gate g) from
            Conjectures.Bsd.FsRebuildFixed.OpExt.Pure.commute hp g)
          exact this.eq
        have h1 := hZ.inv hf hp
        change (S.tape.act f).map ((S.tape.act (Op.gate g)).map Z) ≤
          (S.tape.act (Op.gate g)).map Z
        calc (S.tape.act f).map ((S.tape.act (Op.gate g)).map Z)
            = (S.tape.act (f * Op.gate g)).map Z := by
              rw [S.tape_valid.act_mul (op_good_rat' hf) (op_good_rat' (op_good_gate g)),
                Stage.Obj.Hom.mul_map]
          _ = (S.tape.act (Op.gate g * f)).map Z := by rw [hcomm]
          _ = (S.tape.act (Op.gate g)).map ((S.tape.act f).map Z) := by
              rw [S.tape_valid.act_mul (op_good_rat' (op_good_gate g)) (op_good_rat' hf),
                Stage.Obj.Hom.mul_map]
          _ ≤ (S.tape.act (Op.gate g)).map Z := (S.tape.act (Op.gate g)).map_mono h1
      exact ⟨⟨hgood, S.tape_valid.small_map (op_good_gate g) hZ.small⟩, hsp⟩
    have hsub : FoldedSqFull.states S ≤ L := sInf_le hL
    exact hsub h
  · intro h
    have hc : IsClosed (FoldedSqFull.states S : Set S.tape.Cut) := by
      have hmem_of_lim : ∀ {a : ℕ → S.tape.Cut} {b : S.tape.Cut},
          (∀ n, a n ∈ FoldedSqFull.states S) → Tendsto a atTop (𝓝 b) →
          b ∈ FoldedSqFull.states S := by
        intro a b ha hlim
        have hsub : ∀ k : ℕ, ∃ n : ℕ, dist (a n) b < (1 / 2 : ℝ) ^ k := fun k => by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ k) (by positivity)
          exact ⟨N, hN N le_rfl⟩
        choose idx hidx using hsub
        let e (n : ℕ) : S.tape.Cut := a (idx n)
        have he_mem (n : ℕ) : e n ∈ FoldedSqFull.states S := ha (idx n)
        have hgap_inf (u v w : S.tape.Cut) : gap w (u ⊓ v) ≤ gap w u + gap w v := by
          have h1 : w ⊓ (u ⊓ v) = (w ⊓ u) ⊓ (w ⊓ v) := by ac_rfl
          have h2 := len_val (w ⊓ u) (w ⊓ v)
          have h4 := len_mono (sup_le inf_le_left inf_le_left : (w ⊓ u) ⊔ (w ⊓ v) ≤ w)
          rw [gap_eq, gap_eq, gap_eq, h1]; linarith
        have hgap_fin (k m : ℕ) :
            gap b ((Finset.range m).inf fun j => e (k + j)) ≤
              ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) := by
          induction m with
          | zero => simp [gap_eq]
          | succ m ih =>
            rw [Finset.range_add_one, Finset.inf_insert, Finset.sum_insert Finset.notMem_range_self]
            refine (hgap_inf (e (k + m)) _ b).trans (add_le_add ?_ ih)
            have hd : dist (e (k + m)) b = gap (e (k + m)) b + gap b (e (k + m)) :=
              RankLat.dist_eq_d1 (e (k + m)) b
            linarith [gap_nonneg (e (k + m)) b, hidx (k + m)]
        let c (k : ℕ) : S.tape.Cut := ⨅ j : ℕ, e (k + j)
        have hc_mem (k : ℕ) : c k ∈ FoldedSqFull.states S :=
          (FoldedSqFull.states S).sInfClosed' (by rintro u ⟨j, rfl⟩; exact he_mem (k + j))
        have hc_lim (k : ℕ) :
            Tendsto (fun m => (Finset.range m).inf fun j => e (k + j)) atTop (𝓝 (c k)) := by
          have hanti : Antitone fun m => (Finset.range m).inf fun j => e (k + j) :=
            fun _ _ h => Finset.inf_mono (Finset.range_mono h)
          have heq : c k = ⨅ m : ℕ, (Finset.range m).inf fun j => e (k + j) :=
            le_antisymm
              (le_iInf fun m => Finset.le_inf fun j _ => iInf_le _ j)
              (le_iInf fun j => iInf_le_of_le (j + 1)
                (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self j))))
          rw [heq]; exact tendsto_atTop_iInf hanti
        have hgeom (k m : ℕ) :
            ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) ≤ 2 * (1 / 2 : ℝ) ^ k := by
          have h1 : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) =
              (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
          rw [h1]
          have hsum : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
            have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by ring
            linarith
          exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _)
        have hcb (k : ℕ) : gap b (c k) ≤ 2 * (1 / 2 : ℝ) ^ k := by
          have hlen_lip : ∀ u v : S.tape.Cut, |len u - len v| ≤ dist u v := fun u v => by
            rw [RankLat.dist_eq_d1]
            have h1 : len u - len (u ⊓ v) = gap u v := (gap_eq u v).symm
            have h2 : len v - len (u ⊓ v) = gap v u := by rw [inf_comm]; exact (gap_eq v u).symm
            dsimp only [d1]; rw [abs_le]
            constructor <;> linarith [gap_nonneg u v, gap_nonneg v u]
          have hgl : Tendsto (fun m => gap b ((Finset.range m).inf fun j => e (k + j)))
              atTop (𝓝 (gap b (c k))) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hc_lim k) ε hε
            refine ⟨M, fun m hm => ?_⟩
            rw [Real.dist_eq, gap_eq, gap_eq]
            have hd_inf : dist (b ⊓ (Finset.range m).inf fun j => e (k + j)) (b ⊓ c k) ≤
                dist ((Finset.range m).inf fun j => e (k + j)) (c k) := by
              have hgap_l : ∀ p q : S.tape.Cut, gap (b ⊓ p) (b ⊓ q) ≤ gap p q := fun p q => by
                have h1 : (b ⊓ p) ⊓ (b ⊓ q) = b ⊓ (p ⊓ q) := by ac_rfl
                have h2 : (b ⊓ p) ⊓ (p ⊓ q) = b ⊓ (p ⊓ q) := by ac_rfl
                have h4 := len_mono (sup_le inf_le_right inf_le_left : (b ⊓ p) ⊔ (p ⊓ q) ≤ p)
                have h5 := len_val (b ⊓ p) (p ⊓ q); rw [h2] at h5
                rw [gap_eq, gap_eq, h1]; linarith
              rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]; dsimp only [d1]
              exact add_le_add (hgap_l _ _) (hgap_l _ _)
            calc |(len b - len (b ⊓ (Finset.range m).inf fun j => e (k + j))) -
                  (len b - len (b ⊓ c k))|
                = |len (b ⊓ c k) - len (b ⊓ (Finset.range m).inf fun j => e (k + j))| := by
                  congr 1; ring
              _ ≤ dist (b ⊓ c k) (b ⊓ (Finset.range m).inf fun j => e (k + j)) := hlen_lip _ _
              _ = dist (b ⊓ (Finset.range m).inf fun j => e (k + j)) (b ⊓ c k) := dist_comm ..
              _ ≤ dist ((Finset.range m).inf fun j => e (k + j)) (c k) := hd_inf
              _ < ε := hM m hm
          exact le_of_tendsto hgl (.of_forall fun m => (hgap_fin k m).trans (hgeom k m))
        have hbc (k : ℕ) : gap (c k) b ≤ (1 / 2 : ℝ) ^ k := by
          have hle : c k ≤ e k := by simpa only [add_zero] using iInf_le (fun j : ℕ => e (k + j)) 0
          have h2 : c k ⊓ b = c k ⊓ (b ⊓ e k) := by
            rw [inf_comm b (e k), ← inf_assoc, inf_eq_left.mpr hle]
          have h4 := len_mono (sup_le hle inf_le_right : c k ⊔ (b ⊓ e k) ≤ e k)
          have h5 := len_val (c k) (b ⊓ e k); rw [← h2] at h5
          have hgm : gap (c k) b ≤ gap (e k) b := by
            rw [gap_eq, gap_eq, inf_comm (e k) b]; linarith
          have hd : dist (e k) b = gap (e k) b + gap b (e k) := RankLat.dist_eq_d1 (e k) b
          linarith [gap_nonneg b (e k), hidx k]
        have hd_ck (k : ℕ) : dist (c k) b ≤ 3 * (1 / 2 : ℝ) ^ k := by
          rw [RankLat.dist_eq_d1]; dsimp only [d1]; linarith [hcb k, hbc k]
        have hmono : Monotone c := fun i j hij =>
          le_iInf fun m => by
            have := iInf_le (fun r : ℕ => e (i + r)) (j - i + m)
            rwa [show i + (j - i + m) = j + m by omega] at this
        have hsup_mem : (⨆ k : ℕ, c k) ∈ FoldedSqFull.states S :=
          (FoldedSqFull.states S).sSupClosed' (by rintro u ⟨k, rfl⟩; exact hc_mem k)
        have hlim1 : Tendsto c atTop (𝓝 (⨆ k : ℕ, c k)) := tendsto_atTop_iSup hmono
        have hlim2 : Tendsto c atTop (𝓝 b) := tendsto_iff_dist_tendsto_zero.mpr <|
          squeeze_zero (fun _ => dist_nonneg) hd_ck <| by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
        rwa [tendsto_nhds_unique hlim1 hlim2] at hsup_mem
      exact isSeqClosed_iff_isClosed.mp fun a b ha hlim => hmem_of_lim ha hlim
    exact closure_minimal (fun _ hY => sq_nice_mem_states S hY) hc h

private lemma heater_heat_cadd {X : Type 1} [Flags X] {H : Stage} [H.Strict] {M : H.Motion}
    {T : Tower M} (r : Heater X T) {L : T.Lat} {x y : X}
    {D : Set (Obj X)} (hx : SimpleOnE D x) (hy : SimpleOnE D y)
    (hD : IsSublatE D)
    (hs : ∀ a ∈ D, ∀ b ∈ D, L.sg ⊓ (r.red (a ⊔ b)).sg =
      (L.sg ⊓ (r.red a).sg) ⊔ (L.sg ⊓ (r.red b).sg)) :
    r.heat (cadd x y) L = r.heat y (r.heat x L) := by
  obtain ⟨gx, hgx⟩ := hx.simple
  obtain ⟨gy, hgy⟩ := hy.simple
  obtain ⟨gxy, hgxy⟩ := (hx.cadd hy hD).simple
  have hle : r.heat (cadd x y) L ≤ r.heat y (r.heat x L) := by
    apply (r.heat_le hgxy L _).mpr
    intro t
    have hstep : ∀ s : ℝ,
        cut x s ⊓ cut y (t - s) ∈ D ∧
          L.sg ⊓ (r.red (cut x s ⊓ cut y (t - s))).sg ≤ ((r.heat y (r.heat x L)).down t).sg := by
      intro s
      refine ⟨hD.infClosed (hx.mem s) (hy.mem (t - s)), ?_⟩
      have e := (r.heat_le hgy ((r.heat x L).down s) _).mp le_rfl (t - s)
      rw [r.heat_down hgy, Tower.Lat.down_down, add_sub_cancel] at e
      refine le_trans (le_inf ?_ ?_) e
      · exact le_trans (inf_le_inf le_rfl (Tower.Sub.sg_le_sg.mpr (r.mono inf_le_left)))
          ((r.heat_le hgx L _).mp le_rfl s)
      · exact le_trans inf_le_right (r.mono inf_le_right)
    rw [supportsExact_cut_cadd_eq hgx y t, ← Finset.sup_univ_eq_iSup]
    have hfin : ∀ F : Finset (Fin (gx.n + 1)), F.Nonempty →
        (F.sup fun i => cut x (gx.val i) ⊓ cut y (t - gx.val i)) ∈ D ∧
          L.sg ⊓ (r.red (F.sup fun i => cut x (gx.val i) ⊓ cut y (t - gx.val i))).sg ≤
            ((r.heat y (r.heat x L)).down t).sg := by
      intro F hF
      induction F using Finset.induction_on with
      | empty => exact absurd hF Finset.not_nonempty_empty
      | @insert i F _ ih =>
        by_cases hFe : F.Nonempty
        · rw [Finset.sup_insert]
          obtain ⟨ha, h1⟩ := hstep (gx.val i)
          obtain ⟨hb, h2⟩ := ih hFe
          rw [hs _ ha _ hb]
          exact ⟨hD.supClosed ha hb, sup_le h1 h2⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]
          simp only [Finset.sup_insert, Finset.sup_empty, sup_bot_eq]
          exact hstep (gx.val i)
    exact (hfin Finset.univ Finset.univ_nonempty).2
  refine AR.eq_of_len_eq hle ?_
  have h1 := r.idx_heat hgxy L
  have h2 := r.idx_heat hgy (r.heat x L)
  have h3 := r.idx_heat hgx L
  rw [Tower.Lat.idx_eq] at h1 h2 h3
  rw [len_cadd] at h1
  linarith

lemma sq_heat_cadd (u : AllVPlace D.K) {x y : FoldedSqFull.State S}
    (hx : SimpleOnE (FoldedSqFull.cheapSet S) x)
    (hy : SimpleOnE (FoldedSqFull.cheapSet S) y) :
    (sqHeater S u).heat (cadd x y) 0 =
      (sqHeater S u).heat y ((sqHeater S u).heat x 0) := by
  have hc : ∀ a ∈ FoldedSqFull.cheapSet S, ∀ b ∈ FoldedSqFull.cheapSet S,
      (0 : (S.tape.vert u).Lat).sg ⊓ ((sqHeater S u).red (a ⊔ b)).sg =
        (0 : (S.tape.vert u).Lat).sg ⊓ ((sqHeater S u).red a).sg ⊔
          (0 : (S.tape.vert u).Lat).sg ⊓ ((sqHeater S u).red b).sg :=
    fun _ ha _ hb => S.tape_valid.red_cheap u ha hb
  exact heater_heat_cadd (sqHeater S u) hx hy (sq_basis_cheap S).1 hc

lemma sq_continuous_price [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p) :
    Continuous (sqExactPrice S hp) := by
  refine continuous_iff_continuousAt.mpr fun Q => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hs : Tendsto (fun R : VPlace D.K p → FoldedSqFull.State S =>
      ∑ v : VPlace D.K p, VPlaceWeight v * dist (R v) (Q v)) (𝓝 Q) (𝓝 0) := by
    have k := tendsto_finsetSum Finset.univ fun v _ =>
      (tendsto_iff_dist_tendsto_zero.mp ((continuous_apply v).tendsto Q)).const_mul (VPlaceWeight v)
    simpa only [mul_zero, Finset.sum_const_zero] using k
  exact squeeze_zero (fun _ => dist_nonneg) (fun R => sqPrice_lip S hp R Q) hs

lemma sq_len_price [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    (Q : VPlace D.K p → FoldedSqFull.State S) :
    len (sqExactPrice S hp Q) = ∑ v : VPlace D.K p, VPlaceWeight v * len (Q v) :=
  (sqExactPrice_spec S hp).law.trace (fun _ => Set.mem_univ _)

lemma sq_size_price_const_le [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    (x : FoldedSqFull.State S) :
    size (sqExactPrice S hp (fun _ => x)) ≤ size x := by
  have h := sqPrice_lip S hp (fun _ => x) 0
  rw [sqPrice_zero, dist_origin] at h
  refine h.trans_eq ?_
  simp only [Pi.zero_apply, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight, one_mul]

lemma sq_nice_cut_price [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
    (hg : ∀ v, SupportsExact g (Q v)) (t : ℝ) :
    S.Nice (cut (sqExactPrice S hp Q) t : FoldedSqFull.states S).val := by
  rw [cut_sqPrice_grid S hp hg t]
  have hs := stored_charges_exact S hp g Q
  exact sq_nice_hn S hs.active (fun m hm => sq_good_of_mem S ⟨m.X, hs.on_states m hm⟩)
    (fun m hm => sq_inv_of_mem S ⟨m.X, hs.on_states m hm⟩) (LevelsC.hi g - t)

lemma sq_nice_cut_price_simple [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {Q : VPlace D.K p → FoldedSqFull.State S} (h : ∀ v, SimpleE (Q v)) (t : ℝ) :
    S.Nice (cut (sqExactPrice S hp Q) t : FoldedSqFull.states S).val :=
  let ⟨_, hg⟩ := exists_common_levelsE h
  sq_nice_cut_price S hp hg t

lemma sq_bid_cadd {p : Nat.Primes} {g : Levels}
    {Q R : VPlace D.K p → FoldedSqFull.State S}
    (h : ∀ v, SupportsExact g (Q v))
    (hQ : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (Q v))
    (hR : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (R v))
    (X : FoldedSqFull.states S) :
    sqBid S (fun v => cadd (Q v) (R v)) X.val =
      sqBid S Q X.val + sqGain S R (charges S g Q) X.val := by
  rw [sqBid, sqBid, add_assoc]
  congr 1
  rw [sqGain, sqGain, sqGain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add]
  congr 1
  rw [sqRise, sqRise, sqRise, ← List.append_nil (charges S g Q),
    lat_charges_eq S h [], show S.tape.lat [] ⟨p, v⟩ = 0 from rfl, sq_heat_cadd S _ (hQ _) (hR _),
    Heater.heat_down_simple (sqHeater S _) (hR _).simple, idx_both_E, add_comm,
    Tower.Sub.idx_add]

lemma sq_le_bid_cadd {p : Nat.Primes}
    {Q R : VPlace D.K p → FoldedSqFull.State S}
    (hQ : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (Q v))
    (hR : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (R v))
    (X : FoldedSqFull.states S) :
    sqBid S Q X.val + ∑ v : VPlace D.K p, VPlaceWeight v * pair (R v) (indic X) ≤
      sqBid S (fun v => cadd (Q v) (R v)) X.val := by
  obtain ⟨g, h⟩ := exists_common_levelsE fun v => (hQ v).simple
  rw [sq_bid_cadd S h hQ hR]
  exact add_le_add le_rfl (le_sqGain S (fun v => (hR v).simple) _ X)

lemma sq_gain_le_rev {p : Nat.Primes} {g : Levels}
    {Q R T : VPlace D.K p → FoldedSqFull.State S}
    (h : ∀ v, SupportsExact g (Q v))
    (hQ : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (Q v))
    (hR : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (R v))
    (hT : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (T v))
    (hr : ∀ v, cadd (cadd (Q v) (R v)) (T v) = Q v)
    (X : FoldedSqFull.states S) :
    sqGain S R (charges S g Q) X.val ≤
      -∑ v : VPlace D.K p, VPlaceWeight v * pair (T v) (indic X) := by
  have k := sq_le_bid_cadd S (fun v => (hQ v).cadd (hR v) (sq_basis_cheap S).1) hT X
  rw [sq_bid_cadd S h hQ hR, funext hr] at k
  linarith

lemma sq_gain_nil_le_rev {p : Nat.Primes}
    {Q R : VPlace D.K p → FoldedSqFull.State S}
    (hQ : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (Q v))
    (hR : ∀ v, SimpleOnE (FoldedSqFull.cheapSet S) (R v))
    (hr : ∀ v, cadd (Q v) (R v) = 0)
    (X : FoldedSqFull.states S) :
    sqGain S Q [] X.val ≤
      -∑ v : VPlace D.K p, VPlaceWeight v * pair (R v) (indic X) := by
  have k := sq_le_bid_cadd S hQ hR X
  have e : (fun v => cadd (Q v) (R v)) = 0 := funext hr
  rw [e, sqBid_zero, sqBid] at k
  linarith

lemma sq_support_price [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    (Q : VPlace D.K p → FoldedSqFull.State S)
    {X : FoldedSqFull.states S} (hX : S.Nice X.val) :
    ∑ v : VPlace D.K p, VPlaceWeight v * pair (Q v) (indic X) ≤
      pair (sqExactPrice S hp Q) (indic X) + S.tape.ht X.val := by
  have hcl : Q ∈ closure {R : VPlace D.K p → FoldedSqFull.State S | ∀ v, SimpleE (R v)} := by
    have heq := closure_forall_mem_E (fun _ : VPlace D.K p =>
      {x : FoldedSqFull.State S | SimpleE x})
    change Q ∈ closure {R | ∀ v, R v ∈ {x : FoldedSqFull.State S | SimpleE x}}
    rw [heq]
    exact fun v => dense_simpleE (Q v)
  have hc := sq_continuous_price S hp
  have hcl_le : IsClosed {R : VPlace D.K p → FoldedSqFull.State S |
      ∑ v : VPlace D.K p, VPlaceWeight v * pair (R v) (indic X) ≤
        pair (sqExactPrice S hp R) (indic X) + S.tape.ht X.val} :=
    isClosed_le
      (continuous_finsetSum _ fun v _ =>
        continuous_const.mul ((continuous_apply v).pair continuous_const))
      ((hc.pair continuous_const).add continuous_const)
  refine closure_induction_E Q hcl hcl_le fun R hR => ?_
  have b := sqBid_le S hp hR hX
  have hle := le_sqGain S hR [] X
  rw [sqBid, deg_nil_fixed] at b
  change -S.tape.ht X.val + sqGain S R [] X.val ≤ pair (sqExactPrice S hp R) (ind X) at b
  change ∑ v, VPlaceWeight v * pair (R v) (ind X) ≤ sqGain S R [] X.val at hle
  change ∑ v, VPlaceWeight v * pair (R v) (ind X) ≤ pair (sqExactPrice S hp R) (ind X) + S.tape.ht X.val
  linarith [b, hle]

lemma sq_support_cheap [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    (Q : VPlace D.K p → FoldedSqFull.State S)
    {X : FoldedSqFull.states S} (hX : S.tape.Cheap X.val) :
    ∑ v : VPlace D.K p, VPlaceWeight v * pair (Q v) (indic X) ≤
      pair (sqExactPrice S hp Q) (indic X) := by
  simpa only [hX.2, add_zero] using sq_support_price S hp Q (sq_nice_of_cheap S hX)

lemma sq_support_lives [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    (Q : VPlace D.K p → FoldedSqFull.State S)
    {x : FoldedSqFull.State S}
    (hx : ∀ t, (cut x t : FoldedSqFull.states S) ∈ FoldedSqFull.cheapSet S) :
    ∑ v : VPlace D.K p, VPlaceWeight v * pair (Q v) x ≤
      pair (sqExactPrice S hp Q) x := by
  have hw : LayeredE (fun y : FoldedSqFull.State S =>
      ∑ v : VPlace D.K p, VPlaceWeight v * pair (Q v) y) :=
    LayeredE.sum fun v _ => (LayeredE.pair_right (Q v)).const_mul _
  refine hw.le (LayeredE.pair_right _) ?_ x fun t => sq_support_cheap S hp Q (hx t)
  simp [ind_top_aux, pair_anchor, sq_len_price S hp]

lemma histCost_append (A B : S.tape.Hist) :
    histCost S.tape (A ++ B) = histCost S.tape A + histCost S.tape B := by
  induction A with
  | nil => simp [histCost]
  | cons m A ih => simp [histCost, ih, add_assoc]

lemma histCost_flatten (L : List S.tape.Hist) :
    histCost S.tape L.flatten = (L.map (histCost S.tape)).sum := by
  induction L with
  | nil => simp [histCost]
  | cons A L ih => simp [histCost_append, ih]

lemma histCost_map_eq {α : Type*} (l : List α) (f : α → Move D.K S.tape.Cut) :
    histCost S.tape (l.map f) = (l.map fun a => moveCost S.tape (f a)).sum := by
  induction l with
  | nil => simp [histCost]
  | cons a l ih => simp [histCost, ih]

lemma sq_cost_charges {p : Nat.Primes} (g : Levels)
    (Q : VPlace D.K p → FoldedSqFull.State S) :
    histCost S.tape (charges S g Q) = LevelsC.hi g - LevelsC.lo g := by
  unfold charges History.instCut levelsRounds levelsBurst
  rw [List.map_flatten, List.map_map, histCost_flatten, List.map_map]
  simp only [Function.comp_def, List.map_map]
  have hburst : ∀ i : Fin g.n,
      histCost S.tape ((Finset.univ : Finset (VPlace D.K p)).toList.map
        (fun v => Move.mk (levelsStep g (fun v => levelsSample g (Q v)) v i).v
          (levelsStep g (fun v => levelsSample g (Q v)) v i).d
          (levelsStep g (fun v => levelsSample g (Q v)) v i).nonneg
          (levelsStep g (fun v => levelsSample g (Q v)) v i).X.val)) =
        g.val i.succ - g.val i.castSucc := by
    intro i
    rw [histCost_map_eq]
    simp only [moveCost, levelsStep_v, levelsStep_d, LevelsC.jump]
    rw [Finset.sum_map_toList (s := (Finset.univ : Finset (VPlace D.K p)))
        (fun v => VPlaceWeight v * (g.val i.succ - g.val i.castSucc)),
      ← Finset.sum_mul, sum_VPlaceWeight, one_mul]
  change ((List.finRange g.n).reverse.map fun i =>
      histCost S.tape ((Finset.univ : Finset (VPlace D.K p)).toList.map
        (fun v => Move.mk (levelsStep g (fun v => levelsSample g (Q v)) v i).v
          (levelsStep g (fun v => levelsSample g (Q v)) v i).d
          (levelsStep g (fun v => levelsSample g (Q v)) v i).nonneg
          (levelsStep g (fun v => levelsSample g (Q v)) v i).X.val))).sum = _
  simp_rw [hburst]
  rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  unfold LevelsC.hi LevelsC.lo
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ g.val, Fin.sum_univ_castSucc g.val]

lemma sq_le_deg_charges [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
    (hg : ∀ v, SupportsExact g (Q v)) (X : FoldedSqFull.states S) :
    sqPay S Q (indic X) - S.tape.ht X.val ≤
      S.tape.deg (charges S g Q) X.val + LevelsC.hi g * len X.val := by
  have h := (sqExactPrice_spec S hp).gain hg [] X
  rw [tape_deg_nil, List.append_nil] at h
  have hlen : len X = len X.val := rfl
  change ∑ v, VPlaceWeight v * pair (Q v) (ind X) - S.tape.ht X.val ≤
    S.tape.deg (charges S g Q) X.val + g.hi * len X.val
  rw [← hlen]
  linarith

end SupportComposeSec

/-! ## 2. `Ops/Silent` (`Silent`, `basis_silent`, `silent_cut_price`, `term_lives_silent`) -/

section SilentSec

variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
variable (S : ModelFull D) (e : ℕ ↪ ℕ)

lemma sq_rate_state' : rate (FoldedSqFull.State S.toFoldedSqFull) = 1 :=
  sq_rate_state S.toFoldedSqFull

lemma sq_total_states' : total (FoldedSqFull.states S.toFoldedSqFull) = 1 :=
  FoldedSqFull.total_cut S.toFoldedSqFull

lemma sq_cheap_level {I : Set ℕ} {u : FoldedSqFull.states S.toFoldedSqFull}
    (hu : MeterLevel S.meter I u) : S.tape.Cheap u.val := by
  obtain ⟨_, ⟨c, _, rfl⟩, t, rfl⟩ := hu
  exact S.cheap_eval c t

structure SilentE (a : FoldedSqFull.states S.toFoldedSqFull) : Prop where
  nice : S.Nice a.val
  fixed (g : Gate) : GateOn g (Set.range e) → S.meter.action g a = a
  prod {u : FoldedSqFull.states S.toFoldedSqFull} :
    MeterLevel S.meter (Set.range e) u → len (a ⊓ u) = len a * len u

lemma silentE_level {a : FoldedSqFull.states S.toFoldedSqFull}
    (ha : MeterLevel S.meter (Set.range e)ᶜ a) : SilentE S e a where
  nice := sq_nice_of_cheap S.toFoldedSqFull (sq_cheap_level S ha)
  fixed g hg := by
    obtain ⟨_, hx, t, rfl⟩ := ha
    have h := congrArg (fun x => cut x t) (meter_ch_fixed S.meter hx hg disjoint_compl_right)
    rw [Meter.act, gateAct, cut_push_riso] at h
    exact h
  prod hu := meterLevel_len_inf ha hu (sq_rate_state' S) disjoint_compl_left

lemma silentE_top : SilentE S e ⊤ := silentE_level S e (meterLevel_top S.meter _)
lemma silentE_bot : SilentE S e ⊥ := silentE_level S e (meterLevel_bot S.meter _)

private lemma silentE_empirical {a : FoldedSqFull.states S.toFoldedSqFull}
    (ha : ∀ g : Gate, GateOn g (Set.range e) → S.meter.action g a = a)
    {u : FoldedSqFull.states S.toFoldedSqFull} (hu : MeterLevel S.meter (Set.range e) u) :
    len (a ⊓ u) ≤ len a * len u := by
  rw [inf_comm, mul_comm]
  exact meterLevel_len_inf_le hu (sq_rate_state' S) (Set.infinite_range_of_injective e.injective) ha

private lemma silentE_both {a b : FoldedSqFull.states S.toFoldedSqFull}
    (ha : SilentE S e a) (hb : SilentE S e b) :
    SilentE S e (a ⊓ b) ∧ SilentE S e (a ⊔ b) := by
  have f (g : Gate) (h : GateOn g (Set.range e)) :
      S.meter.action g (a ⊓ b) = a ⊓ b := by
    rw [map_inf (S.meter.action g).toOrderIso, ha.fixed g h, hb.fixed g h]
  have k (g : Gate) (h : GateOn g (Set.range e)) :
      S.meter.action g (a ⊔ b) = a ⊔ b := by
    rw [map_sup (S.meter.action g).toOrderIso, ha.fixed g h, hb.fixed g h]
  have both {u : FoldedSqFull.states S.toFoldedSqFull}
      (hu : MeterLevel S.meter (Set.range e) u) :
      len (a ⊓ b ⊓ u) = len (a ⊓ b) * len u ∧ len ((a ⊔ b) ⊓ u) = len (a ⊔ b) * len u := by
    have h := pair_supermod (indic a : FoldedSqFull.State S.toFoldedSqFull) (indic b) (indic u)
    unfold indic at h
    rw [← CutTheory.ind_inf, ← CutTheory.ind_sup, CutTheory.pair_ind, CutTheory.pair_ind,
      CutTheory.pair_ind, CutTheory.pair_ind, ha.prod hu, hb.prod hu,
      ← add_mul, ← len_val] at h
    constructor <;> linarith [silentE_empirical S e f hu, silentE_empirical S e k hu]
  exact ⟨⟨sq_nice_inf S.toFoldedSqFull ha.nice hb.nice, f, fun hu => (both hu).1⟩,
    ⟨sq_nice_sup S.toFoldedSqFull ha.nice hb.nice, k, fun hu => (both hu).2⟩⟩

def silentSetE : Set (FoldedSqFull.states S.toFoldedSqFull) := {a | SilentE S e a}

lemma basis_silentE : IsBasisLatE (silentSetE S e) where
  supClosed _ _ h k := (silentE_both S e h k).2
  infClosed _ _ h k := (silentE_both S e h k).1
  top_mem := silentE_top S e
  bot_mem := silentE_bot S e

lemma fixed_silentE {x : FoldedSqFull.State S.toFoldedSqFull}
    (hx : ∀ t, SilentE S e (cut x t)) {g : Gate} (hg : GateOn g (Set.range e)) :
    S.meter.act g x = x := by
  apply cut_ext_aux; intro t
  rw [Meter.act, gateAct, cut_push_riso, (hx t).fixed g hg]

lemma pair_silentE_level {x : FoldedSqFull.State S.toFoldedSqFull}
    (hx : ∀ t, SilentE S e (cut x t))
    {u : FoldedSqFull.states S.toFoldedSqFull} (hu : MeterLevel S.meter (Set.range e) u) :
    pair x (indic u) = len x * len u := by
  unfold indic; rw [← CutTheory.len_ind (X := FoldedSqFull.State S.toFoldedSqFull) u]
  exact pair_eq_prod_E (sq_rate_state' S) _ _ fun t => by
    rw [CutTheory.pair_ind, CutTheory.len_ind, (hx t).prod hu]

lemma pair_silentE_ind {a : FoldedSqFull.states S.toFoldedSqFull} (ha : SilentE S e a)
    {y : FoldedSqFull.State S.toFoldedSqFull}
    (hy : ∀ t, MeterLevel S.meter (Set.range e) (cut y t)) :
    pair y (indic a) = len y * len a := by
  unfold indic; rw [← CutTheory.len_ind (X := FoldedSqFull.State S.toFoldedSqFull) a]
  exact pair_eq_prod_E (sq_rate_state' S) _ _ fun t => by
    rw [CutTheory.pair_ind, CutTheory.len_ind, inf_comm, ha.prod (hy t), mul_comm]

lemma pair_silentE {x y : FoldedSqFull.State S.toFoldedSqFull}
    (hx : ∀ t, SilentE S e (cut x t))
    (hy : ∀ t, MeterLevel S.meter (Set.range e) (cut y t)) :
    pair x y = len x * len y :=
  pair_eq_prod₂_E (sq_rate_state' S) _ _ fun s t => (hx s).prod (hy t)

private lemma sq_len_top_states :
    len (⊤ : FoldedSqFull.states S.toFoldedSqFull) = 1 :=
  sq_total_states' S

private lemma silentE_htop (u : FoldedSqFull.states S.toFoldedSqFull) :
    pair (ind (⊤ : FoldedSqFull.states S.toFoldedSqFull) :
      FoldedSqFull.State S.toFoldedSqFull) (ind u) =
      len (ind (⊤ : FoldedSqFull.states S.toFoldedSqFull) :
        FoldedSqFull.State S.toFoldedSqFull) * len u := by
  rw [CutTheory.pair_ind, CutTheory.len_ind, top_inf_eq, sq_len_top_states S, one_mul]

private lemma silentE_hf (u : FoldedSqFull.states S.toFoldedSqFull) :
    LayeredE (fun y : FoldedSqFull.State S.toFoldedSqFull => pair y (ind u)) :=
  LayeredE.pair_left _

private lemma silentE_hg (u : FoldedSqFull.states S.toFoldedSqFull) :
    LayeredE (fun y : FoldedSqFull.State S.toFoldedSqFull => len y * len u) :=
  LayeredE.len.mul_const _

private lemma silentE_hcf (u : FoldedSqFull.states S.toFoldedSqFull) :
    Continuous (fun y : FoldedSqFull.State S.toFoldedSqFull => pair y (ind u)) :=
  AR.continuous_pair_comp (f := fun y : FoldedSqFull.State S.toFoldedSqFull => y)
    (g := fun _ => (ind u : FoldedSqFull.State S.toFoldedSqFull)) continuous_id continuous_const

private lemma silentE_hcg (u : FoldedSqFull.states S.toFoldedSqFull) :
    Continuous (fun y : FoldedSqFull.State S.toFoldedSqFull => len y * len u) :=
  (AR.continuous_len (L := FoldedSqFull.State S.toFoldedSqFull)).mul continuous_const

lemma silentE_cut_price [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull}
    (h : ∀ v, SimpleOnE (silentSetE S e) (Q v)) (t : ℝ) :
    SilentE S e (cut (sqExactPrice S.toFoldedSqFull hp Q) t :
      FoldedSqFull.states S.toFoldedSqFull) := by
  let z := sqExactPrice S.toFoldedSqFull hp Q
  have fix (r : ℝ) (g : Gate) (hg : GateOn g (Set.range e)) :
      S.meter.action g (cut z r) = cut z r := by
    have k : S.meter.act g z = z := by
      have ha := (sqExactPrice_spec S.toFoldedSqFull hp).act Q g
      have harg : (fun v => gateAct (FoldedSqFull.motion S.toFoldedSqFull) g (Q v)) = Q :=
        funext fun v => by rw [← S.action]; exact fixed_silentE S e (h v).mem hg
      rw [harg] at ha
      change gateAct S.meter.action g z = z
      rw [S.action]
      exact ha.symm
    have hc := congrArg (fun y => cut y r) k
    rw [Meter.act, gateAct, cut_push_riso] at hc
    exact hc
  refine ⟨sq_nice_cut_price_simple S.toFoldedSqFull hp (fun v => (h v).simple) t, fix t, ?_⟩
  intro u hu
  suffices pair (ind (cut z t) : FoldedSqFull.State S.toFoldedSqFull) (ind u) =
      len (ind (cut z t) : FoldedSqFull.State S.toFoldedSqFull) * len u by
    have h0 := CutTheory.pair_ind (X := FoldedSqFull.State S.toFoldedSqFull) (cut z t) u
    have h1 := CutTheory.len_ind (X := FoldedSqFull.State S.toFoldedSqFull) (cut z t)
    rw [← h0, ← h1]
    exact this
  have htop := silentE_htop S u
  let f : FoldedSqFull.State S.toFoldedSqFull → ℝ := fun y => pair y (ind u)
  let g : FoldedSqFull.State S.toFoldedSqFull → ℝ := fun y => len y * len u
  have hf : LayeredE f := silentE_hf S u
  have hg : LayeredE g := silentE_hg S u
  have hcf : Continuous f := silentE_hcf S u
  have hcg : Continuous g := silentE_hcg S u
  have hle_all : ∀ r, f (ind (cut z r)) ≤ g (ind (cut z r)) := fun r => by
    change pair (ind (cut z r)) (ind u) ≤ len (ind (cut z r)) * len u
    rw [CutTheory.pair_ind, CutTheory.len_ind]
    exact silentE_empirical S e (fix r) hu
  have hge_all : g z ≤ f z := by
    change len z * len u ≤ pair z (ind u)
    rw [sq_len_price S.toFoldedSqFull hp, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_)
      (sq_support_cheap S.toFoldedSqFull hp Q (sq_cheap_level S hu))
    intro v _
    rw [pair_silentE_level S e (h v).mem hu, mul_assoc]
  let w : ℝ → FoldedSqFull.State S.toFoldedSqFull := fun r => ind (cut z r)
  have he : (fun r => g (w r) - f (w r)) =
      layer (fun U : FoldedSqFull.states S.toFoldedSqFull => g (ind U) - f (ind U)) z := by
    ext r
    simp only [w, layer]
    split_ifs
    · rw [eq_comm, sub_eq_self]
      exact sub_eq_zero.mpr htop.symm
    · rw [sub_zero]
  have hp_sub := hg.sub hf z
  have hle_z : f z ≤ g z := hf.le hg htop z hle_all
  have hfz : f z = g z := le_antisymm hle_z hge_all
  have hint : Integrable (fun r => g (w r) - f (w r)) := by
    rw [he]
    exact hp_sub.1
  have hint0 : (∫ r, (g (w r) - f (w r))) = 0 := by
    rw [he]
    refine hp_sub.2.trans ?_
    show g z - f z = 0
    rw [hfz, sub_self]
  have hq := (MeasureTheory.integral_eq_zero_iff_of_nonneg
    (fun r => sub_nonneg.mpr (hle_all r)) hint).mp hint0
  have hc_w : Tendsto w (𝓝[≤] t) (𝓝 (w t)) :=
    (CutTheory.continuous_ind.tendsto' _ _ rfl).comp ((isFil_cut z).left t)
  exact tendsto_nhds_unique_of_frequently_eq ((hcf.tendsto _).comp hc_w) ((hcg.tendsto _).comp hc_w)
    (frequently_nhdsLE_of_ae (hq.mono fun _ eq => (sub_eq_zero.mp eq).symm) t)

lemma price_lives_silentE [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull}
    (h : ∀ v, Lives (basis_silentE S e).complete (Q v)) :
    Lives (basis_silentE S e).complete (sqExactPrice S.toFoldedSqFull hp Q) := by
  let d := {x : FoldedSqFull.State S.toFoldedSqFull | SimpleOnE (silentSetE S e) x}
  have cl : Q ∈ closure {R | ∀ v, R v ∈ d} := by
    rw [closure_forall_mem_E]
    exact fun v => (basis_silentE S e).mem_closure_simpleOnE_iff.mpr (h v)
  have hc := sq_continuous_price S.toFoldedSqFull hp
  refine closure_induction_E Q cl ((lives_closed_E _).preimage hc) ?_
  intro R k t
  exact (basis_silentE S e).subset_complete (silentE_cut_price S e hp k t)

lemma term_lives_silentE [PriceTheoryExact] {p : Nat.Primes} (hp : Unram D.K p)
    {M : Menu} {x : (ModelFullExact.exactSite S hp M).X}
    (hx : (ModelFullExact.exactSite S hp M).Term (Set.range e)ᶜ x) :
    Lives (basis_silentE S e).complete x := by
  induction hx with
  | zero => intro t; rw [cut_zero]; split_ifs <;>
      exact (basis_silentE S e).subset_complete (by first | exact silentE_top S e | exact silentE_bot S e)
  | shift _ t ih => intro s; rw [cut_shift]; exact ih _
  | dil _ t ih =>
    intro s
    rcases le_or_gt t 0 with ht | ht
    · rw [dil_nonpos ht, cut_zero]; split_ifs <;>
        exact (basis_silentE S e).subset_complete (by first | exact silentE_top S e | exact silentE_bot S e)
    · rw [cut_dil ht]; exact ih _
  | sup _ _ ih jh => intro s; rw [CutTheory.cut_sup]; exact (basis_silentE S e).complete.sup_mem (ih s) (jh s)
  | inf _ _ ih jh => intro s; rw [CutTheory.cut_inf]; exact (basis_silentE S e).complete.inf_mem (ih s) (jh s)
  | atom c hc =>
    exact price_lives_silentE S e hp (Q := S.meter.eval ∘ c) fun v t =>
      (basis_silentE S e).subset_complete
        (silentE_level S e (meterCh_level (meter_ch_eval S.meter (hc v)) t))

end SilentSec

/-! ## 3. `Ops/Turn` & `Ops/Spin` -/

section TurnSpinSec

variable [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact] {D : Script}
variable (S : ModelFull D) (e : ℕ ↪ ℕ) (p q : Nat.Primes)

structure TurnE where
  active : Unram D.K q
  Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull
  silent : ∀ v, SimpleOnE (silentSetE S e) (Q v)
  cheap : p = q → ∀ v, SimpleOnE (FoldedSqFull.cheapSet S.toFoldedSqFull) (Q v)
  g : Levels
  supports : ∀ v, SupportsExact g (Q v)
  P : PavingE (sqExactPrice S.toFoldedSqFull active Q)
  ends : LevelsC.hi P.grid = LevelsC.hi g

lemma exists_turnE [PriceTheoryExact] (hq : Unram D.K q)
    {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    (hs : ∀ v, SimpleOnE (silentSetE S e) (Q v))
    (hc : p = q → ∀ v, SimpleOnE (FoldedSqFull.cheapSet S.toFoldedSqFull) (Q v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : TurnE S e p q, T.Q = Q ∧ T.P.mesh ≤ ε := by
  obtain ⟨f, hf⟩ := exists_common_levelsE fun v => (hs v).simple
  obtain ⟨g, h⟩ := LevelsC.exists_range ((Set.finite_range f.val).insert (LevelsC.hi f + 1))
    (Set.insert_nonempty ..)
  have hg v : SupportsExact g (Q v) :=
    supportsExact_iff_strong.mpr ((supportsExact_iff_strong.mp (hf v)).mono (by
      rw [h]; exact Set.subset_insert ..))
  obtain ⟨i, hi⟩ : LevelsC.hi f + 1 ∈ Set.range g.val := by rw [h]; exact Set.mem_insert ..
  have lt : LevelsC.hi f < LevelsC.hi g := (lt_add_one _).trans_le (hi ▸ LevelsC.le_hi g i)
  have a : cut (sqExactPrice S.toFoldedSqFull hq Q) (LevelsC.lo g) = ⊤ :=
    Subtype.ext ((cut_sqPrice_grid S.toFoldedSqFull hq hg _).trans
      (tape_hn_top S.tape S.tape_valid _ ((sq_cost_charges S.toFoldedSqFull g Q).le)))
  have b : cut (sqExactPrice S.toFoldedSqFull hq Q) (LevelsC.hi g) = ⊥ :=
    Subtype.ext ((cut_sqPrice_grid S.toFoldedSqFull hq hf _).trans
      (tape_hn_bot S.tape S.tape_valid _ (sub_neg.mpr lt)))
  obtain ⟨P, -, ends, hP⟩ := PavingE.exists_fine (LevelsC.lo_le_hi g) a b hε
  exact ⟨⟨hq, Q, hs, hc, g, hg, P, ends⟩, rfl, hP⟩

namespace TurnE

variable {S e p q} (T : TurnE S e p q)

abbrev hist : S.tape.Hist := charges S.toFoldedSqFull T.g T.Q

def delay (i : T.P.Index) : ℝ := LevelsC.hi T.g - T.P.right i

lemma delay_nonneg (i : T.P.Index) : 0 ≤ T.delay i :=
  sub_nonneg.mpr ((LevelsC.le_hi T.P.grid _).trans_eq T.ends)

abbrev chain (j : T.P.Edge) : FoldedSqFull.states S.toFoldedSqFull := T.P.chain j
abbrev lo (i : T.P.Index) : FoldedSqFull.states S.toFoldedSqFull := T.P.lo i
abbrev hi (i : T.P.Index) : FoldedSqFull.states S.toFoldedSqFull := T.P.hi i
abbrev gr (i : T.P.Index) (W : FoldedSqFull.states S.toFoldedSqFull) :
    FoldedSqFull.states S.toFoldedSqFull := T.P.gr i W

def score (i : T.P.Index) (H : S.tape.Hist) (X : FoldedSqFull.states S.toFoldedSqFull) : ℝ :=
  S.tape.deg (H ++ T.hist) X.val - S.tape.deg (H ++ T.hist) (T.lo i).val +
    T.delay i * (len X - len (T.lo i))

lemma score_lo (i : T.P.Index) (H : S.tape.Hist) : T.score i H (T.lo i) = 0 := by simp [score]

lemma score_le (i : T.P.Index) (H : S.tape.Hist)
    {X : FoldedSqFull.states S.toFoldedSqFull} (h : T.lo i ≤ X) :
    T.score i H X ≤ T.score i [] X := by
  unfold score
  rw [List.nil_append]
  have hle : S.tape.deg (H ++ T.hist) X.val - S.tape.deg (H ++ T.hist) (T.lo i).val ≤
      S.tape.deg T.hist X.val - S.tape.deg T.hist (T.lo i).val := by
    induction H with
    | nil => simp
    | cons m H ih =>
      rw [List.cons_append]
      let B := H ++ T.hist
      let L := S.tape.lat B m.v
      let K := S.tape.lat (m :: B) m.v
      have hKL : K ≤ L := by
        dsimp only [K, L]
        simp only [TapeFull.lat, List.foldr_cons, TapeFull.step, ite_eq_left rfl]
        exact subMove_le _ m.nonneg _
      have hred : S.tape.red m.v (T.lo i).val ≤ S.tape.red m.v X.val :=
        S.tape_valid.red_mono m.v (S.tie.adm (sq_good_of_mem S.toFoldedSqFull (T.lo i)))
          (S.tie.adm (sq_good_of_mem S.toFoldedSqFull X)) h
      have hidx := Tower.Sub.idx_mono hred hKL
      have hX := tape_deg_cons S.tape S.tape_valid B m X.val
      have hlo := tape_deg_cons S.tape S.tape_valid B m (T.lo i).val
      have hw : 0 ≤ VPlaceWeight m.v.2 := (VPlaceWeight_pos m.v.2).le
      nlinarith [hX, hlo, hidx, hw, ih]
  linarith

lemma simple (v : VPlace D.K q) : SimpleE (T.Q v) := (T.silent v).simple

variable [PriceTheoryExact]

lemma silent_chain (j : T.P.Edge) : SilentE S e (T.chain j) :=
  silentE_cut_price S e T.active T.silent _

lemma silent_lo (i : T.P.Index) : SilentE S e (T.lo i) := T.silent_chain _
lemma silent_hi (i : T.P.Index) : SilentE S e (T.hi i) := T.silent_chain _

lemma nice_gr {W : FoldedSqFull.states S.toFoldedSqFull} (hW : S.Nice W.val) (i : T.P.Index) :
    S.Nice (T.gr i W).val :=
  sq_nice_sup S.toFoldedSqFull (sq_nice_inf S.toFoldedSqFull hW (T.silent_hi i).nice)
    (T.silent_lo i).nice

lemma opt_chain (j : T.P.Edge) :
    S.tape.Opt T.hist (LevelsC.hi T.g - T.P.grid.val j) (T.chain j).val := by
  have h := opt_cut_sqPrice S.toFoldedSqFull T.active T.supports (T.P.grid.val j)
  exact h

lemma opt_lo (i : T.P.Index) : S.tape.Opt T.hist (T.delay i) (T.lo i).val := T.opt_chain _

lemma opt_hi (i : T.P.Index) :
    S.tape.Opt T.hist (T.delay i + T.P.mesh) (T.hi i).val := by
  have heq : T.delay i + T.P.mesh = LevelsC.hi T.g - T.P.grid.val i.castSucc := by
    rw [delay, T.P.right_eq]; change LevelsC.hi T.g - (T.P.grid.val i.castSucc + T.P.mesh) + T.P.mesh = _; ring
  rw [heq]; exact T.opt_chain _

lemma score_nonpos (i : T.P.Index) {X : FoldedSqFull.states S.toFoldedSqFull}
    (hX : S.Nice X.val) : T.score i [] X ≤ 0 := by
  rw [score, List.nil_append]
  have h : S.tape.deg T.hist X.val + T.delay i * len X.val ≤
      len (S.tape.sol T.hist (T.delay i)) :=
    (S.tape_valid.delay_good T.hist).bound hX.small _
  have ho := (T.opt_lo i).2
  linear_combination h - ho

private lemma bin_high (i : T.P.Index) :
    -T.P.mesh * T.P.mass i ⊤ ≤ T.score i [] (T.hi i) := by
  rw [PavingE.mass, T.P.gr_top, score, List.nil_append]
  have h : S.tape.deg T.hist (T.lo i).val + (T.delay i + T.P.mesh) * len (T.lo i).val ≤
      len (S.tape.sol T.hist (T.delay i + T.P.mesh)) :=
    (S.tape_valid.delay_good T.hist).bound (T.opt_lo i).1 _
  have ho := (T.opt_hi i).2
  linear_combination h - ho

lemma mask_le_score (i : T.P.Index) (X : FoldedSqFull.states S.toFoldedSqFull)
    (h : X = T.lo i ∨ X = T.hi i) :
    -T.P.mesh * T.P.mass i ⊤ ≤ T.score i [] X := by
  rcases h with rfl | rfl
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (LevelsC.mesh_nonneg _))
      (T.P.mass_nonneg _ _)).trans_eq (T.score_lo ..).symm
  · exact T.bin_high i

private lemma improves (B : S.tape.Hist) {W : FoldedSqFull.states S.toFoldedSqFull}
    (hW : S.Nice W.val) :
    S.tape.deg B W.val ≤
      ∑ i, (S.tape.deg B (T.gr i W).val - S.tape.deg B (T.lo i).val) := by
  have c' (j : T.P.Edge) : S.tape.Small (T.chain j).val := (T.opt_chain j).1
  exact delay_le_sum_gr (S.tape_valid.delay_good B) (tape_deg_bot S.tape S.tape_valid B)
    (fun j => (T.chain j).val) (congrArg Subtype.val T.P.chain_zero)
    (congrArg Subtype.val T.P.chain_last) (fun _ _ h => T.P.antitone h) c' hW.small

lemma le_sum_score (H : S.tape.Hist) {W : FoldedSqFull.states S.toFoldedSqFull}
    (hW : S.Nice W.val) :
    S.tape.deg (H ++ T.hist) W.val + LevelsC.hi T.g * len W - pair T.P.upper (indic W) ≤
      ∑ i, T.score i H (T.gr i W) := by
  rw [indic, T.P.pair_upper, add_sub_assoc]
  unfold score
  rw [Finset.sum_add_distrib]
  refine add_le_add (T.improves _ hW) (le_of_eq ?_)
  change LevelsC.hi T.g * len W - _ = _
  rw [← T.P.sum_mass W, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm

lemma le_test {W : FoldedSqFull.states S.toFoldedSqFull} (hW : S.Nice W.val) :
    sqPay S.toFoldedSqFull T.Q (indic W) - S.tape.ht W.val - pair T.P.upper (indic W) ≤
      ∑ i, T.score i [] (T.gr i W) :=
  (sub_le_sub (sq_le_deg_charges S.toFoldedSqFull T.active T.supports W) le_rfl).trans
    (T.le_sum_score [] hW)

lemma mass_level (i : T.P.Index) {u : FoldedSqFull.states S.toFoldedSqFull}
    (hu : MeterLevel S.meter (Set.range e) u) :
    T.P.mass i u = T.P.mass i ⊤ * len u := by
  rw [T.P.mass_eq, PavingE.mass, T.P.gr_top, inf_comm, inf_comm u,
    (T.silent_hi i).prod hu, (T.silent_lo i).prod hu, sub_mul]

lemma silent_upper (s : ℝ) : SilentE S e (cut T.P.upper s) := by
  obtain ⟨j, h⟩ := T.P.cut_upper s
  rw [← h]
  exact T.silent_chain j

lemma score_level {u : FoldedSqFull.states S.toFoldedSqFull}
    (hu : MeterLevel S.meter (Set.range e) u) :
    (len (sqExactPrice S.toFoldedSqFull T.active T.Q) - len T.P.upper) * len u ≤
      ∑ i, T.score i [] (T.gr i u) := by
  have hc := sq_cheap_level S hu
  have h := T.le_test (W := u) (sq_nice_of_cheap S.toFoldedSqFull hc)
  rw [hc.2, sub_zero, pair_silentE_level S e T.silent_upper hu] at h
  rw [sub_mul, sq_len_price S.toFoldedSqFull T.active, Finset.sum_mul]
  refine le_trans (sub_le_sub (Finset.sum_le_sum ?_) le_rfl) h
  intro v _
  rw [pair_silentE_level S e (T.silent v).mem hu, mul_assoc]

end TurnE

structure SpinE (p : Nat.Primes) {q : Nat.Primes}
    (Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull)
    (H : FoldedSqFull.states S.toFoldedSqFull) where
  t : ℕ → TurnE S e p q
  approx : Tendsto (fun n => (t n).Q) atTop (𝓝 Q)
  mesh : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0)
  m : Bool → ℝ
  pos (i : Bool) : 0 < m i
  sel (i : Bool) (n : ℕ) : Finset (t n).P.Index
  mass (i : Bool) : Tendsto (fun n => ∑ j ∈ sel i n, (t n).P.mass j ⊤) atTop (𝓝 (m i))
  factor : ℝ
  factor_pos : 0 < factor
  add (n : ℕ) (f : (t n).P.Index → ℝ) :
    factor * ∑ i, ∑ j ∈ sel i n, f j = ∑ j, f j
  split (a : FoldedSqFull.states S.toFoldedSqFull) :
    Tendsto (fun n => len H * ∑ j ∈ sel true n, (t n).P.mass j a)
      atTop (𝓝 (m true * len (H ⊓ a)))

section SpinLemmas

variable {S e p} {q : Nat.Primes}
variable {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
variable {H : FoldedSqFull.states S.toFoldedSqFull}

private lemma mass_allE (t : TurnE S e p q) : ∑ j, t.P.mass j ⊤ = 1 :=
  (t.P.sum_mass _).trans (sq_total_states' S)

variable [PriceTheoryExact]

private lemma tends_upperE (t : ℕ → TurnE S e p q)
    (ha : Tendsto (fun n => (t n).Q) atTop (𝓝 Q))
    (hm : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0)) :
    Tendsto (fun n => (t n).P.upper) atTop (𝓝 (sqExactPrice S.toFoldedSqFull (t 0).active Q)) := by
  have d (n : ℕ) : dist (sqExactPrice S.toFoldedSqFull (t 0).active (t n).Q) (t n).P.upper ≤
      (t n).P.mesh := by
    simpa only [dist_comm (sqExactPrice _ _ _), sq_rate_state' S, Real.sqrt_one, one_mul]
      using (t n).P.dist_upper
  exact (((sq_continuous_price S.toFoldedSqFull (t 0).active).tendsto Q).comp ha).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) d hm)

private lemma groupE (hq : Unram D.K q) (t : ℕ → TurnE S e p q)
    (ha : Tendsto (fun n => (t n).Q) atTop (𝓝 Q))
    (hm : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0))
    (r : ℝ) (h : H = cut (sqExactPrice S.toFoldedSqFull hq Q) r) :
    Nonempty (SpinE S e p Q H) := by
  by_cases deg : H = ⊥ ∨ H = ⊤
  · refine ⟨⟨t, ha, hm, fun _ => 1, fun _ => one_pos, fun _ _ => Finset.univ,
      fun _ => by simp only [mass_allE]; exact tendsto_const_nhds,
      1 / 2, by norm_num, fun n f => ?_, fun a => ?_⟩⟩
    · rw [Fintype.sum_bool]; ring
    · simp_rw [PavingE.sum_mass]
      rcases deg with bot | top
      · rw [bot, bot_inf_eq, show len (⊥ : FoldedSqFull.states S.toFoldedSqFull) = 0 from len_bot,
          zero_mul, mul_zero]; exact tendsto_const_nhds
      · rw [top, top_inf_eq, show len (⊤ : FoldedSqFull.states S.toFoldedSqFull) = 1 from
          sq_total_states' S, one_mul]; exact tendsto_const_nhds
  obtain ⟨j, hj⟩ := PavingE.exists_boundary (fun n => (t n).P) (tends_upperE t ha hm) r
  let s n := (t n).P.tail (j n)
  have k (a : FoldedSqFull.states S.toFoldedSqFull) :
      Tendsto (fun n => ∑ i ∈ s n, (t n).P.mass i a) atTop (𝓝 (len (H ⊓ a))) := by
    rw [h, inf_comm]; simp only [s, PavingE.mass_tail]
    have hinf : Tendsto (fun n => a ⊓ (t n).P.chain (j n)) atTop
        (𝓝 (a ⊓ cut (sqExactPrice S.toFoldedSqFull hq Q) r)) :=
      (tendsto_const_nhds (x := a)).inf_nhds hj
    exact (AR.continuous_len (L := FoldedSqFull.states S.toFoldedSqFull).tendsto _).comp hinf
  refine ⟨⟨t, ha, hm, fun i => cond i (len H) (1 - len H), ?_,
    fun i n => cond i (s n) (s n)ᶜ, ?_, 1, one_pos,
    fun n f => ?_, fun a => (k a).const_mul (len H)⟩⟩
  · rintro (_ | _)
    · exact sub_pos.mpr ((strictMono_len (lt_top_iff_ne_top.mpr fun h => deg (.inr h))).trans_eq
        (sq_total_states' S))
    · exact len_bot.symm.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr fun h => deg (.inl h)))
  · have top := k ⊤
    rw [inf_top_eq] at top
    rintro (_ | _)
    · simp only [Bool.cond_false]
      refine (tendsto_const_nhds.sub top).congr fun n => ?_
      rw [sub_eq_iff_eq_add, add_comm, Finset.sum_add_sum_compl, mass_allE]
    · exact top
  · rw [one_mul, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Finset.sum_add_sum_compl]

private lemma of_approxE (hq : Unram D.K q)
    {x : ℕ → VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    (lim : Tendsto x atTop (𝓝 Q))
    (hs : ∀ n v, SimpleOnE (silentSetE S e) (x n v))
    (hc : ∀ n, p = q → ∀ v, SimpleOnE (FoldedSqFull.cheapSet S.toFoldedSqFull) (x n v))
    (r : ℝ) :
    Nonempty (SpinE S e p Q (cut (sqExactPrice S.toFoldedSqFull hq Q) r)) := by
  choose t a b using fun n =>
    exists_turnE S e p q hq (hs n) (hc n) (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  exact groupE hq t (by simpa only [a]) (squeeze_zero (fun n => LevelsC.mesh_nonneg _) b
    tendsto_one_div_add_atTop_nhds_zero_nat) r rfl

lemma spinE_main (S : ModelFull D) (e : ℕ ↪ ℕ) (p : Nat.Primes) (hp : Unram D.K p)
    (d : VPlace D.K p → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    Nonempty (SpinE S e p (S.meter.eval ∘ d)
      (cut (sqExactPrice S.toFoldedSqFull hp (S.meter.eval ∘ d)) r)) := by
  have h n v := meterCh_level_round (meter_ch_eval S.meter (hd v)) (LevelsC.approx n)
  exact of_approxE hp
    (x := fun n v => LevelsC.round (LevelsC.approx n) (S.meter.eval (d v)))
    (tendsto_pi_nhds.mpr fun _ => LevelsC.tendsto_round_approx _)
    (fun n v => (h n v).mono fun _ hu => silentE_level S e hu)
    (fun n _ v => (h n v).mono fun _ hu => sq_cheap_level S hu) r

lemma spinE_auxiliary (S : ModelFull D) (e : ℕ ↪ ℕ) (p : Nat.Primes) (hp : Unram D.K p)
    {M : Menu} {x : FoldedSqFull.State S.toFoldedSqFull}
    (hx : (ModelFullExact.exactSite S hp M).Term (Set.range e)ᶜ x) (r : ℝ) :
    Nonempty (SpinE S e p (q := Script.otherPrime D p) (fun _ => x)
      (cut ((ModelFullExact.exactSite S hp M).aux x) r)) := by
  have h := term_lives_silentE S e hp hx
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.mp
    ((basis_silentE S e).mem_closure_simpleOnE_iff.mpr h)
  exact of_approxE (Script.unram_otherPrime D p) (x := fun n _ => y n)
    (tendsto_pi_nhds.mpr fun _ => lim) (fun n _ => hy n)
    (fun _ h => ((Script.exists_active_ne D p).choose_spec.2 h.symm).elim) r

namespace SpinE

lemma active (s : SpinE S e p Q H) : Unram D.K q := (s.t 0).active

lemma tends_price (s : SpinE S e p Q H) :
    Tendsto (fun n => sqExactPrice S.toFoldedSqFull s.active (s.t n).Q)
      atTop (𝓝 (sqExactPrice S.toFoldedSqFull s.active Q)) :=
  ((sq_continuous_price S.toFoldedSqFull s.active).tendsto _).comp s.approx

lemma upper (s : SpinE S e p Q H) :
    Tendsto (fun n => (s.t n).P.upper)
      atTop (𝓝 (sqExactPrice S.toFoldedSqFull s.active Q)) :=
  tends_upperE s.t s.approx s.mesh

def wt (s : SpinE S e p Q H) (i : Bool) : ℝ := s.factor * s.m i

lemma wt_pos (s : SpinE S e p Q H) (i : Bool) : 0 < s.wt i := mul_pos s.factor_pos (s.pos i)

lemma combine (s : SpinE S e p Q H) {l : Filter ℕ} {f : (n : ℕ) → (s.t n).P.Index → ℝ} {z : Bool → ℝ}
    (h : ∀ i, Tendsto (fun n => ∑ j ∈ s.sel i n, f n j) l (𝓝 (s.m i * z i))) :
    Tendsto (fun n => ∑ j, f n j) l (𝓝 (∑ i, s.wt i * z i)) := by
  simp_rw [wt, mul_assoc, ← Finset.mul_sum]
  exact ((tendsto_finsetSum _ fun i _ => h i).const_mul s.factor).congr fun n => s.add n _

lemma sum_one (s : SpinE S e p Q H) : ∑ i, s.wt i = 1 := by
  have l := s.combine (f := fun n i => (s.t n).P.mass i ⊤) (z := fun _ => 1)
    (l := atTop) fun i => by rw [mul_one]; exact s.mass i
  simp only [mass_allE, mul_one] at l
  exact tendsto_nhds_unique l tendsto_const_nhds

end SpinE
end SpinLemmas
end TurnSpinSec

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsTurnAndSpin -/

/-! ### Begin original module OpsMeterAndWProd -/
section

/- SPDX-License-Identifier: Apache-2.0. Based on openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, Flags/MeterRename and Ops/Grading.
We work with the weighted pairing on the two outputs directly. -/
noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology MeasureTheory ProbabilityTheory
open Set hiding pair_comm
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. `Flags/MeterRename` & `Gate.rename` Helpers -/

section MeterRenameSec

lemma agree_image_E (e : ℕ ↪ ℕ) (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I) x y ↔ Agree I (x ∘ e) (y ∘ e) :=
  ⟨fun h _ hi => h _ ⟨_, hi, rfl⟩, fun h => by rintro _ ⟨i, hi, rfl⟩; exact h i hi⟩

lemma agree_compl_image_E (e : ℕ ↪ ℕ) (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I)ᶜ x y ↔
      Agree Iᶜ (x ∘ e) (y ∘ e) ∧ Agree (Set.range e)ᶜ x y := by
  constructor
  · exact fun h =>
      ⟨fun _ hi => h _ (by simpa using hi),
        fun _ hi => h _ (fun hm => hi (Set.image_subset_range _ _ hm))⟩
  · rintro ⟨a, b⟩ i hi
    by_cases him : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := him
      exact a j (fun hj => hi ⟨j, hj, rfl⟩)
    · exact b i him

lemma gate_comp_rename_E (e : ℕ ↪ ℕ) (g : Gate) (x : TapeBits) :
    Ops.gateRename e g x ∘ e = g (x ∘ e) :=
  funext fun _ => gateRename_eval ..

def spinRename (e : ℕ ↪ ℕ) : Gate →* Gate where
  toFun := Ops.gateRename e
  map_one' := by
    refine Gate.ext fun x => funext fun i => ?_
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [gateRename_eval]; rfl
    · exact gateRename_out _ _ _ hi
  map_mul' g h := by
    refine Gate.ext fun x => funext fun i => ?_
    rw [Gate.mul_apply]
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [gateRename_eval, gateRename_eval, Gate.mul_apply]
      have hcomp : Ops.gateRename e h x ∘ e = h (x ∘ e) := funext fun _ => gateRename_eval .. 
      rw [hcomp]
    · rw [gateRename_out _ _ _ hi, gateRename_out _ _ _ hi, gateRename_out _ _ _ hi]

def meterRename {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X) (e : ℕ ↪ ℕ) : Meter X where
  action := m.action.comp (spinRename e)
  dial a := m.dial (a.embDomain e)
  dial_zero := by rw [Finsupp.embDomain_zero, m.dial_zero]
  dial_dist_sq a b := by
    have sub : (a - b).embDomain e = a.embDomain e - b.embDomain e :=
      map_sub (Finsupp.embDomain.addMonoidHom e) a b
    rw [m.dial_dist_sq, ← sub, varianceBits_rename']
  dial_law a := by rw [m.dial_law, varianceBits_rename']
  pos S T g h := by
    rw [embDomain_ones', embDomain_ones']
    refine m.pos _ _ (Ops.gateRename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_image_E, agree_image_E,
      gate_comp_rename_E, gate_comp_rename_E, h]
  neg S T g h := by
    have neg (a : Vec) : (-a).embDomain e = -a.embDomain e :=
      map_neg (Finsupp.embDomain.addMonoidHom e) a
    rw [neg, neg, embDomain_ones', embDomain_ones']
    refine m.neg _ _ (Ops.gateRename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_compl_image_E, agree_compl_image_E,
      gate_comp_rename_E, gate_comp_rename_E, h]
    apply and_congr_right
    intro _
    unfold Agree
    exact forall₂_congr fun i hi => by
      rw [gateRename_out _ _ _ hi, gateRename_out _ _ _ hi]

lemma meter_eval_rename {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)
    (e : ℕ ↪ ℕ) (c : Chamber) :
    (meterRename m e).eval c = m.eval (Ops.Chamber.rename c e) := by rw [chamber_rename_eq_emb]; rfl

end MeterRenameSec

section PackLiftSec

variable [TapeTheoryFull] {D : Script} {P : PackFull D}

lemma pack_valid_rounds {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
    {a : VPlace D.K p → Fin g.n → P.Cuts} (h : ∀ v i, P.Bounded (a v i)) :
    P.Valid (levelsRounds g a) where
  active := fun m hm => by
    rcases List.mem_flatten.mp hm with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
    exact hp
  bounded := fun m hm => by
    rcases List.mem_flatten.mp hm with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
    exact h v i

lemma pack_lift_rounds [FlagTheory.{1}] {S : FoldedSqFull D} (r : P.Transfer S)
    {p : Nat.Primes} (g : Levels) {a : VPlace D.K p → Fin g.n → P.Cuts}
    (Q : VPlace D.K p → FoldedSqFull.State S)
    (h : ∀ v i, r.lift (a v i) = (cut (Q v) (g.val i.succ) : FoldedSqFull.states S).val) :
    (levelsRounds g a).instCut r.lift = charges S g Q := by
  unfold charges levelsRounds levelsBurst History.instCut
  simp only [List.map_flatten, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  apply List.map_congr_left
  intro v _
  simp only [levelsStep, levelsSample, h v i]

end PackLiftSec

/-! ## 4. `Ops/Grading` (`GradingE`) -/

section GradingSec

variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script}

structure GradingE (S : ModelFull D) (e : ℕ ↪ ℕ) where
  out : Bool → FoldedSqFull D
  wt : Bool → ℝ
  pos (i : Bool) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  g (i : Bool) : FoldedSqFull.states S.toFoldedSqFull → FoldedSqFull.states (out i)
  mono (i : Bool) : Monotone (g i)
  top (i : Bool) : g i ⊤ = ⊤
  len_eq (a) : ∑ i, wt i * len (g i a) = len a
  gate (i : Bool) (k : Gate) (a) :
    g i (S.toFoldedSqFull.motion (Ops.gateRename e k) a) = (out i).motion k (g i a)
  cheap (i : Bool) {a} (ha : MeterLevel S.meter (Set.range e) a) :
    (out i).tape.Cheap (g i a).val
  len_level (i : Bool) {a} (ha : MeterLevel S.meter (Set.range e) a) :
    len (g i a) = len a
  cover (i : Bool) {a b} (ha : MeterLevel S.meter (Set.range e) a)
      (hb : MeterLevel S.meter (Set.range e) b) (c : IsCompl a b) :
    g i a ⊔ g i b = ⊤

abbrev WProdE (A : Bool → Type 1) := ∀ i, A i

namespace GradingE

variable {S : ModelFull D} {e : ℕ ↪ ℕ} (f : GradingE S e)

abbrev X := WProdE (fun i => FoldedSqFull.State (f.out i))

def G (i : Bool) : FoldedSqFull.State S.toFoldedSqFull → FoldedSqFull.State (f.out i) :=
  pushF (f.g i)

def allG (x : FoldedSqFull.State S.toFoldedSqFull) : f.X := fun i => f.G i x

def wpair (x y : f.X) : ℝ := ∑ i, f.wt i * pair (x i) (y i)

lemma sum_gap (a b) : ∑ i, f.wt i * gap (f.g i a) (f.g i b) ≤ gap a b := by
  simp only [gap_eq, mul_sub, Finset.sum_sub_distrib, f.len_eq]
  refine sub_le_sub le_rfl ?_
  rw [← f.len_eq (a ⊓ b)]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (len_mono (le_inf (f.mono i inf_le_left) (f.mono i inf_le_right))) (f.pos i).le

lemma g_push (i : Bool) : Push (f.wt i)⁻¹ (f.g i) where
  nonneg := (inv_pos.mpr (f.pos i)).le
  bot := by
    apply len_eq_zero.mp
    have h := f.len_eq ⊥
    rw [len_bot] at h
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (f.pos j).le (len_nonneg (f.g j ⊥)))).mp h i
        (Finset.mem_univ _))).resolve_left (f.pos i).ne'
  top := f.top i
  gap_le a b := (le_inv_mul_iff₀ (f.pos i)).mpr
    ((Finset.single_le_sum (fun j _ => mul_nonneg (f.pos j).le
      (gap_nonneg (f.g j a) (f.g j b))) (Finset.mem_univ i)).trans (f.sum_gap a b))

lemma cut_G (i : Bool) (x) (t : ℝ) : cut (f.G i x) t = f.g i (cut x t) :=
  cut_push_of_push (f.g_push i) x t

lemma G_indic (i : Bool) (a) : f.G i (indic a) = indic (f.g i a) :=
  LayeredE.push_ind_of_push (X := FoldedSqFull.State (f.out i))
    (Y := FoldedSqFull.State S.toFoldedSqFull) (f.g_push i) a

lemma G_zero (i : Bool) : f.G i 0 = 0 :=
  Conjectures.Bsd.PriceFixed.push_zero' (f.g_push i)

lemma G_shift (i : Bool) (x) (a) : f.G i (shift x a) = shift (f.G i x) a :=
  Conjectures.Bsd.PriceFixed.push_shift' (f.g_push i) x a

lemma G_dil (i : Bool) (x) (a) : f.G i (dil a x) = dil a (f.G i x) :=
  Conjectures.Bsd.PriceFixed.push_dil' (f.g_push i) a x

lemma G_mono (i : Bool) : Monotone (f.G i) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [cut_G, cut_G]
  exact f.mono i (le_iff_cut.mp h t)

lemma continuous_G (i : Bool) : Continuous (f.G i) := by
  refine LipschitzWith.continuous (K := ⟨√(f.wt i)⁻¹, Real.sqrt_nonneg _⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  rw [mul_pow, Real.sq_sqrt (inv_pos.mpr (f.pos i)).le]
  exact Conjectures.Bsd.PriceFixed.push_dist_sq_le (f.g_push i) x y

private lemma tail_mass {X : Type 1} [Flags X] (x : X) (t : ℝ) :
    displ 0 x (Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← CutTheory.tail_displ, ofReal_measureReal]

lemma marginal (x) :
    displ 0 x = ∑ i, ENNReal.ofReal (f.wt i) • displ 0 (f.G i x) := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_mass, ← f.len_eq, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (f.pos i).le (len_nonneg _)), Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.smul_apply, tail_mass, cut_G, ENNReal.ofReal_mul (f.pos i).le, smul_eq_mul]

private lemma moment {X : Type 1} [Flags X] (x : X) :
    (∫ t, t ^ 2 ∂displ (0 : X) x) = size x ^ 2 := by
  rw [LawTheory.displ_area, (LawTheory.area_eq_iff (tight_zero (X := X))).mpr (bt_tight x), dist_comm]
  rfl

lemma size_G (x) : ∑ i, f.wt i * size (f.G i x) ^ 2 = size x ^ 2 := by
  rw [← moment x, f.marginal x, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (f.pos i).le, moment]
  · exact fun i _ => (LawTheory.displ_sq ..).smul_measure ENNReal.ofReal_ne_top

lemma len_G (x) : ∑ i, f.wt i * len (f.G i x) = len x := by
  have h : (∫ t, t ∂displ 0 x) = len x - len (0 : FoldedSqFull.State S.toFoldedSqFull) := LawTheory.displ_mean 0 x
  rw [len_zero, sub_zero, f.marginal x, integral_finsetSum_measure] at h
  · rw [← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (f.pos i).le,
        LawTheory.displ_mean, len_zero, sub_zero]
  · exact fun i _ => (LawTheory.displ_int ..).smul_measure ENNReal.ofReal_ne_top

lemma le_pair (x y) : pair x y ≤ ∑ i, f.wt i * pair (f.G i x) (f.G i y) := by
  have ly (z) : LayeredE (fun t => ∑ i, f.wt i * pair (f.G i z) (f.G i t)) :=
    LayeredE.sum fun i _ => ((LayeredE.pair_right _).comp_push (f.g_push i)).const_mul _
  have ht (z) : pair z (indic ⊤) = ∑ i, f.wt i * pair (f.G i z) (f.G i (indic ⊤)) := by
    simp_rw [G_indic, f.top]
    unfold indic
    have ht' {X : Type 1} [Flags X] (u : X) : pair u (ind (⊤ : Obj X)) = len u := by
      rw [ind_top_aux, pair_anchor, one_mul]
    rw [ht' z, ← f.len_G z]
    exact Finset.sum_congr rfl fun i _ => congrArg (f.wt i * ·) (ht' (f.G i z)).symm
  refine (LayeredE.pair_right x).le (ly x) (ht x) y fun t => ?_
  simp_rw [pair_comm x, pair_comm (f.G _ x)]
  refine (LayeredE.pair_right _).le (ly _) (ht _) x fun u => ?_
  change pair (indic (cut y t)) (indic (cut x u)) ≤
    ∑ i, f.wt i * pair (f.G i (indic (cut y t))) (f.G i (indic (cut x u)))
  simp_rw [G_indic]
  unfold indic
  simp_rw [CutTheory.pair_ind]
  rw [← f.len_eq (cut y t ⊓ cut x u)]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (len_mono (le_inf (f.mono i inf_le_left) (f.mono i inf_le_right))) (f.pos i).le

lemma law_level (i : Bool) {x} (hx : ∀ t, MeterLevel S.meter (Set.range e) (cut x t)) :
    displ 0 (f.G i x) = displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_mass, tail_mass, cut_G, f.len_level i (hx t)]

lemma G_act (i : Bool) (k : Gate) (x) :
    f.G i ((meterRename S.meter e).act k x) =
      gateAct (f.out i).motion k (f.G i x) := by
  apply cut_ext_aux
  intro t
  rw [cut_G, Meter.act, gateAct, gateAct, cut_push_riso, cut_push_riso, cut_G]
  change f.g i (S.meter.action (Ops.gateRename e k) _) = _
  rw [S.action, f.gate]

lemma preserves_opp (i : Bool) {x y} (hx : S.meter.Ch (Set.range e) x)
    (hy : S.meter.Ch (Set.range e) y) (h : cadd x y = 0) :
    cadd (f.G i x) (f.G i y) = 0 := by
  by_cases hx0 : x = 0
  · subst x
    rw [zero_cadd] at h
    rw [h, f.G_zero, zero_cadd]
  have l (z) (hz : S.meter.Ch (Set.range e) z) : len (f.G i z) = 0 := by
    have k : (∫ t, t ∂displ 0 (f.G i z)) = len (f.G i z) - len (0 : FoldedSqFull.State (f.out i)) :=
      LawTheory.displ_mean 0 (f.G i z)
    rw [f.law_level i (meterCh_level hz), LawTheory.displ_mean, len_zero, len_zero,
      sub_zero, sub_zero] at k
    obtain ⟨c, _, rfl⟩ := hz
    exact k.symm.trans (meter_len_eval _ _)
  refine AR.eq_of_len_eq ?_ (by rw [len_cadd, l x hx, l y hy, len_zero, add_zero])
  rw [le_iff_cut]
  intro t
  rw [cut_zero]
  split
  · exact le_top
  next ht =>
    refine (cut_cadd_le_E _ _ (not_le.mp ht)).trans (iSup_le fun r => ?_)
    rw [cut_G, cut_G, zero_sub]
    have c := isCompl_cut_E h (meterCh_displ_singleton hx hx0 r)
    have a := meterCh_level hx r
    have b := meterCh_level hy (-r)
    apply le_of_eq
    apply len_eq_zero.mp
    have k := len_val (f.g i (cut x r)) (f.g i (cut y (-r)))
    rw [f.cover i a b c, f.len_level i a, f.len_level i b, len_add_of_isCompl_E c,
      len_top, FoldedSqFull.total_cut (f.out i), CutTheory.total_obj, sq_rate_state' S] at k
    exact add_eq_right.mp k

variable (S e) in
lemma ch_renamed_dial (a : Vec) : S.meter.Ch (Set.range e) ((meterRename S.meter e).dial a) :=
  ⟨_, chamber_rename_range (Chamber.mk 1 a) e, (meter_eval_rename S.meter e _).symm.trans
    (meter_eval_one _ a)⟩

lemma pair_dial (a b : Vec) :
    ∑ i, f.wt i * pair (f.G i ((meterRename S.meter e).dial a))
      (f.G i ((meterRename S.meter e).dial b)) =
      pair ((meterRename S.meter e).dial a) ((meterRename S.meter e).dial b) := by
  let m := meterRename S.meter e
  refine le_antisymm ?_ (f.le_pair ..)
  have k : ∑ i, f.wt i * (pair (f.G i (m.dial a)) (f.G i (m.dial b)) +
      pair (f.G i (m.dial (-a))) (f.G i (m.dial b))) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (f.pos i).le ?_
    have h := f.preserves_opp i (ch_renamed_dial S e a) (ch_renamed_dial S e (-a))
      (by rw [← meter_dial_add, add_neg_cancel, (meterRename S.meter e).dial_zero])
    refine (pair_cadd ..).trans ?_
    rw [show cadd (f.G i (m.dial a)) (f.G i (m.dial (-a))) = 0 from h, pair_zero_left]
  simp only [mul_add, Finset.sum_add_distrib] at k
  have z := meter_pair_dial_add m a (-a) b
  rw [add_neg_cancel, m.dial_zero, pair_zero_left] at z
  exact le_of_add_le_add_right ((add_le_add le_rfl (f.le_pair (m.dial (-a)) (m.dial b))).trans
    (k.trans z.le))

private lemma defect_nonneg {X : Type 1} [Flags X] (x y z : X) :
    0 ≤ size z ^ 2 + size x ^ 2 + size y ^ 2 + 2 * pair x y - 2 * (pair x z + pair y z) := by
  have h := sq_nonneg (dist (cadd x y) z)
  rw [dist_sq_eq, size_sq_cadd] at h
  linarith only [h, pair_cadd x y z]

lemma add_dial (i : Bool) (a b : Vec) :
    f.G i ((meterRename S.meter e).dial (a + b)) =
      cadd (f.G i ((meterRename S.meter e).dial a)) (f.G i ((meterRename S.meter e).dial b)) := by
  let m := meterRename S.meter e
  let x := m.dial a
  let y := m.dial b
  let z := m.dial (a+b)
  let R j := size (f.G j z) ^ 2 + size (f.G j x) ^ 2 + size (f.G j y) ^ 2 +
    2 * pair (f.G j x) (f.G j y) - 2 * (pair (f.G j x) (f.G j z) + pair (f.G j y) (f.G j z))
  have hr : ∑ j, f.wt j * R j = 0 := by
    unfold R
    simp only [mul_sub, mul_add, mul_left_comm (f.wt _) (2 : ℝ), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, f.size_G]
    unfold x y z m
    rw [f.pair_dial, f.pair_dial, f.pair_dial, meter_dial_add, size_sq_cadd,
      pair_comm _ (cadd _ _), pair_cadd_left, pair_comm _ (cadd _ _), pair_cadd_right]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (f.pos j).le (show 0 ≤ R j from defect_nonneg ..))).mp hr i (Finset.mem_univ _)
  exact eq_cadd (sub_nonpos.mp ((mul_eq_zero.mp hz).resolve_left (f.pos i).ne').le)

lemma size_dial (i : Bool) (a : Vec) :
    size (f.G i ((meterRename S.meter e).dial a)) ^ 2 =
      size ((meterRename S.meter e).dial a) ^ 2 := by
  rw [← moment, ← moment ((meterRename S.meter e).dial a),
    f.law_level i (meterCh_level (ch_renamed_dial S e a))]

lemma dist_dial (i : Bool) (a b : Vec) :
    dist (f.G i ((meterRename S.meter e).dial a)) (f.G i ((meterRename S.meter e).dial b)) ^ 2 =
      rate (FoldedSqFull.State (f.out i)) * varianceBits (a - b) := by
  conv_lhs => rw [← sub_add_cancel a b]
  rw [add_dial, dist_cadd_right, size_dial, meter_size_dial_sq, sq_rate_state S.toFoldedSqFull,
    sq_rate_state (f.out i)]

lemma eval_action (i : Bool) (c : Chamber) :
    gateAct (f.out i).motion c.gate (f.G i ((meterRename S.meter e).dial c.vec)) =
      f.G i (S.meter.eval (Ops.Chamber.rename c e)) :=
  (f.G_act i c.gate ((meterRename S.meter e).dial c.vec)).symm.trans
    (congrArg (f.G i) (meter_eval_rename S.meter e c))

lemma cheap_action (i : Bool) (c : Chamber) (t : ℝ) :
    (f.out i).tape.Cheap (cut (gateAct (f.out i).motion c.gate
      (f.G i ((meterRename S.meter e).dial c.vec))) t).val := by
  rw [eval_action, cut_G]
  exact f.cheap i (meterCh_level (meter_ch_eval S.meter (chamber_rename_range c e)) t)

def model (i : Bool) : ModelFull D where
  toFoldedSqFull := f.out i
  meter := {
    action := (f.out i).motion
    dial a := f.G i ((meterRename S.meter e).dial a)
    dial_zero := by rw [(meterRename S.meter e).dial_zero]; exact f.G_zero i
    dial_dist_sq := f.dist_dial i
    dial_law a := by
      rw [f.law_level i (meterCh_level (ch_renamed_dial S e a)), (meterRename S.meter e).dial_law,
        sq_rate_state S.toFoldedSqFull, sq_rate_state (f.out i)]
    pos A B g h := by rw [← G_act, Meter.act, (meterRename S.meter e).pos A B g h]
    neg A B g h := by rw [← G_act, Meter.act, (meterRename S.meter e).neg A B g h]
  }
  action := rfl
  cheap_dial a t := by
    change (f.out i).tape.Cheap (cut (f.G i ((meterRename S.meter e).dial a)) t).val
    rw [cut_G]
    exact f.cheap i ((meterCh_level (ch_renamed_dial S e a)) t)

  cheap_eval := f.cheap_action i

lemma eval_model (i : Bool) (c : Chamber) :
    (f.model i).meter.eval c = f.G i (S.meter.eval (Ops.Chamber.rename c e)) :=
  f.eval_action i c

end GradingE
end GradingSec

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsMeterAndWProd -/
