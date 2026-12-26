import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF02LevelsCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section P05bHeater

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

`MaxFlat` lattice/patch lemmas, `cut_cadd`, `SimpleOn'.cadd`, and local `Heater`
composition over `ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`),
adapted from `OAI/NumberTheory/HeckeWeil/AR/Flat.lean` and
`OAI/NumberTheory/ShaFiniteness/{Flags/{CutAdd,LevelsAdd,Coalesce,Convex},Ops/Heat}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Set Filter MeasureTheory
open scoped unitInterval Topology

/-! ## `MaxFlat` lattice & patch lemmas -/

section MaxFlatLat
variable {X : Type 1} [Flags X] [FlagTheory.{1}] {S : Set X} {x y z : X}

lemma maxFlat_anchor_mem (h : MaxFlat S) (t : ℝ) : anchor t ∈ S :=
  maxFlat_mem h fun _ _ _ _ => by
    simp [Rotates, anchor, pair_shift_right, pair_zero_right, len_cadd, mul_add]

lemma maxFlat_shift_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) : shift x t ∈ S := by
  rw [← cadd_anchor]; exact h.1.cadd_mem hx (maxFlat_anchor_mem h t)

lemma coneFlat_pair_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  refine le_antisymm ?_ (pair_supermod ..)
  rw [← h.linear hx hy hz, ← cadd_sort]
  exact pair_cadd ..

lemma coneFlat_roll_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    Rotates a b (x ⊓ y) ∧ Rotates a b (x ⊔ y) := by
  have e {w} (hw : w ∈ S) :
      pair w (x ⊓ y) + pair w (x ⊔ y) = pair w x + pair w y := by
    rw [AR.pair_comm w, AR.pair_comm w, AR.pair_comm w x, AR.pair_comm w y]
    exact coneFlat_pair_sort h hx hy hw
  have k := e (h.cadd_mem ha hb)
  rw [h.linear ha hb hx, h.linear ha hb hy] at k
  unfold Rotates
  constructor <;> linarith [e ha, e hb, pair_cadd a b (x ⊓ y), pair_cadd a b (x ⊔ y)]

lemma maxFlat_inf_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  maxFlat_mem h fun _ ha _ hb => (coneFlat_roll_sort h.1 hx hy ha hb).1

lemma maxFlat_sup_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  maxFlat_mem h fun _ ha _ hb => (coneFlat_roll_sort h.1 hx hy ha hb).2

lemma maxFlat_cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) : ind (cut x t) ∈ S :=
  (maxFlat_closed h).mem_of_tendsto (CutTheory.tendsto_clip_cut x t) (.of_forall fun _ =>
    maxFlat_sup_mem h
      (maxFlat_inf_mem h (maxFlat_shift_mem h (h.1.dil_mem hx _) _) (maxFlat_anchor_mem h _))
      (maxFlat_anchor_mem h _))

private lemma seen_mono' {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw S μ c) {U V : Obj X} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  filter_upwards [e] with ω hw
  exact fun hU => (hw.mp hU).2

private lemma seen_le_iff' {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw S μ c) (hs : MaxFlat S) {U V : Obj X}
    (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, seen_mono' h hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  have hinf : ind (U ⊓ V) ∈ S := by
    rw [CutTheory.ind_inf]; exact maxFlat_inf_mem hs hu hv
  rw [← h.measure_seen hinf, ← h.measure_seen hu]
  apply measureReal_congr
  filter_upwards [h.seen_inf hu hv, le] with ω hw hle
  exact ⟨fun h1 => (hw.mp h1).1, fun h1 => hw.mpr ⟨h1, hle h1⟩⟩

lemma inf_le_cut_cadd' (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair' x y
  obtain ⟨μ, h⟩ := ScoreTheory.scores_scale hs zero_le_one
  have hz := hs.1.cadd_mem hx hy
  have hu := maxFlat_cut_mem hs hx a
  have hv := maxFlat_cut_mem hs hy b
  have hinf : ind (cut x a ⊓ cut y b) ∈ S := by
    rw [CutTheory.ind_inf]; exact maxFlat_inf_mem hs hu hv
  apply (seen_le_iff' h hs hinf (maxFlat_cut_mem hs hz _) one_ne_zero).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b,
    h.seen_cut hz (a + b), h.ae_cadd hx hy] with ω h1 h2 h3 h4 h5 hw
  exact h4.mpr (by rw [h5]; exact add_le_add (h2.mp (h1.mp hw).1) (h3.mp (h1.mp hw).2))

lemma cut_cadd_le' (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair' x y
  obtain ⟨μ, h⟩ := ScoreTheory.scores_scale hs zero_le_one
  have hz := hs.1.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := by
    rw [CutTheory.ind_inf]; exact maxFlat_inf_mem hs (maxFlat_cut_mem hs hx a) (maxFlat_cut_mem hs hy _)
  let L : CompleteSublattice (Obj X) :=
    ofClosed' {W | ind W ∈ S}
      (show ind (⊥ : Obj X) ∈ S from by
        have hbot : ind (⊥ : Obj X) = (0 : X) := by
          apply cut_ext'; intro r; rw [cut_ind, cut_zero]; split_ifs <;> first | rfl | linarith
        exact hbot ▸ hs.1.zero_mem)
      (show ind (⊤ : Obj X) ∈ S from by
        have htop : ind (⊤ : Obj X) = anchor (1 : ℝ) := by
          apply cut_ext'; intro r; rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith
        exact htop ▸ maxFlat_anchor_mem hs 1)
      (fun _ _ ha hb => by
        change ind (_ ⊔ _) ∈ S; rw [CutTheory.ind_sup]; exact maxFlat_sup_mem hs ha hb)
      (fun _ _ ha hb => by
        change ind (_ ⊓ _) ∈ S; rw [CutTheory.ind_inf]; exact maxFlat_inf_mem hs ha hb)
      ((maxFlat_closed hs).preimage CutTheory.continuous_ind)
  have hv : ind V ∈ S := L.sSupClosed (range_subset_iff.mpr hu)
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]; intro a
    filter_upwards [h.seen_inf (maxFlat_cut_mem hs hx (a : ℝ)) (maxFlat_cut_mem hs hy (s - a)),
      h.seen_cut hx (a : ℝ), h.seen_cut hy (s - a),
      seen_mono' h (hu a) hv (le_iSup U a)] with ω h1 h2 h3 hm ha hb
    exact hm (h1.mpr ⟨h2.mpr ha, h3.mpr hb⟩)
  apply (seen_le_iff' h hs (maxFlat_cut_mem hs hz t) hv one_ne_zero).mp
  filter_upwards [h.seen_cut hz t, hr, h.ae_cadd hx hy] with ω hzt hr e hw
  have ht : t ≤ ω (cadd x y) := hzt.mp hw
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

lemma lv_cut_cadd {g : Levels} (p : g.Supports' x) (y : X) (t : ℝ) :
    cut (cadd x y) t = ⨆ i, cut x (g.val i) ⊓ cut y (t - g.val i) := by
  refine le_antisymm ?_ (iSup_le fun i => by simpa using inf_le_cut_cadd' x y (g.val i) (t - g.val i))
  let f s i := cut x (g.val i) ⊓ cut y (s - g.val i)
  have h : Tendsto (fun s => ⨆ i, f s i) (𝓝[<] t) (𝓝 (⨆ i, f t i)) := by
    simp_rw [← Finset.sup_univ_eq_iSup]
    refine Tendsto.finset_sup_nhds_apply fun i _ => tendsto_const_nhds.inf_nhds ?_
    have e : Tendsto (fun s => s - g.val i) (𝓝[<] t) (𝓝[≤] (t - g.val i)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _),
         eventually_mem_nhdsWithin.mono fun s hs => sub_le_sub_right (show s < t from hs).le (g.val i)⟩
    exact Tendsto.comp ((isFil_cut y).left _) e
  apply ge_of_tendsto h
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  refine (cut_cadd_le' x y hs).trans (iSup_le fun a => ?_)
  rcases p.exists_eq a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_iSup_of_le i (inf_le_inf e.le (antitone_cut' y (sub_le_sub_left hi _)))

lemma simple_rec_cut_cadd (p : Simple x) (y : X) (t : ℝ) (P : Obj X → Prop)
    (term : ∀ a, P (cut x a ⊓ cut y (t - a))) (sup : ∀ a b, P a → P b → P (a ⊔ b)) :
    P (cut (cadd x y) t) := by
  obtain ⟨g, hp⟩ := simple_levels p
  rw [lv_cut_cadd hp, ← Finset.sup_univ_eq_iSup, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.sup'_induction _ _ (fun _ h _ => sup _ _ h) (fun _ _ => term _)

/-! ## `Coalesce` (`Simple.cadd` & `SimpleOn'.cadd`) -/

private def coalEffect : List ℝ → ℝ → ℝ
  | [], d => d
  | r :: l, d => |coalEffect l d - 2 * r|

private lemma coalEffect_append_singleton (l : List ℝ) (d r : ℝ) :
    coalEffect (l ++ [r]) d = coalEffect l |d - 2 * r| := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, coalEffect, ih]; rfl

private lemma exists_coal_schedule (S : Finset ℝ) :
    ∃ l, ∀ d ∈ S, coalEffect l d = 0 := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
    · obtain ⟨a, ha, b, hb, ne⟩ := h
      let r := (a + b) / 4
      let f := fun d => |d - 2 * r|
      have eq : f a = f b := by dsimp [f, r]; rw [abs_eq_abs]; right; ring
      have lt : (S.image f).card < S.card :=
        Finset.card_image_le.lt_of_ne (fun e => ne (Finset.card_image_iff.mp e ha hb eq))
      obtain ⟨l, hl⟩ := ih _ (by omega : (S.image f).card < _) _ rfl
      exact ⟨l ++ [r], fun d hd =>
        (coalEffect_append_singleton ..).trans (hl _ (Finset.mem_image_of_mem f hd))⟩
    · push Not at h
      rcases S.eq_empty_or_nonempty with e | ⟨a, ha⟩
      · exact ⟨[], by simp [e]⟩
      · refine ⟨[a / 2], fun b hb => ?_⟩
        rw [h b hb a ha, coalEffect, coalEffect, abs_eq_zero]; ring

private lemma run_coalEffect {μ : Measure (X → ℝ)} (hD : MaxFlat S)
    (h : ScoreLaw S μ) (xm : x ∈ S) (ym : y ∈ S) (l : List ℝ) :
    (Fold'.run l (x, y)).1 ∈ S ∧ (Fold'.run l (x, y)).2 ∈ S ∧
    (∀ᵐ ω ∂μ, ω (Fold'.run l (x, y)).2 - ω (Fold'.run l (x, y)).1 = coalEffect l (ω y - ω x)) := by
  induction l with
  | nil => exact ⟨xm, ym, .of_forall fun _ => rfl⟩
  | cons r l ih =>
    obtain ⟨a, b, e⟩ := ih
    have u := maxFlat_shift_mem hD a r
    have v := maxFlat_shift_mem hD b (-r)
    refine ⟨maxFlat_inf_mem hD u v, maxFlat_sup_mem hD u v, ?_⟩
    simp only [Fold'.run, Fold'.step, coalEffect]
    filter_upwards [h.ae_sup u v, h.ae_inf u v, h.ae_shift a r, h.ae_shift b (-r), e]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, max_sub_min_eq_abs, ← h5]; congr 1; ring

private lemma eq_of_score_ae' {μ : Measure (X → ℝ)} (h : ScoreLaw S μ)
    (xm : x ∈ S) (ym : y ∈ S) (e : ∀ᵐ ω ∂μ, ω x = ω y) : x = y := by
  have same (z : X) (zm : z ∈ S) : pair x z = pair y z := by
    have i : (∫ ω, ω x * ω z ∂μ) = ∫ ω, ω y * ω z ∂μ :=
      integral_congr_ae (e.mono fun _ hω => congrArg (· * _) hω)
    rwa [h.integral_mul xm zm, h.integral_mul ym zm, one_mul, one_mul] at i
  apply dist_eq_zero.mp
  rw [← sq_eq_zero_iff, dist_sq_eq, ← pair_self, ← pair_self,
    same _ xm, AR.pair_comm y x, ← same _ ym]
  ring

lemma exists_run_one' (hx : Simple x) (hy : Simple y) :
    ∃ l, Fold'.run l (x, y) = (halfChord x y, halfChord x y) := by
  obtain ⟨D, hD, xm, ym⟩ := exists_maxFlat_pair' x y
  obtain ⟨μ, h⟩ := ScoreTheory.scores_scale hD zero_le_one
  obtain ⟨S, hS⟩ := simple_finite_score hx h xm
  obtain ⟨T, hT⟩ := simple_finite_score hy h ym
  obtain ⟨l, hl⟩ := exists_coal_schedule (Finset.image₂ (· - ·) T S)
  obtain ⟨a, b, e⟩ := run_coalEffect hD h xm ym l
  have pab := eq_of_score_ae' h b a (by
    filter_upwards [e, hS, hT] with ω e' xs ys
    rw [← sub_eq_zero, e']
    exact hl _ (Finset.mem_image₂_of_mem ys xs))
  have m := Fold'.mid l (x, y)
  rw [pab] at m
  have m'' : (Fold'.run l (x, y)).1 = halfChord x y := by simpa [halfChord, chord_same] using m
  exact ⟨l, Prod.ext m'' (pab.trans m'')⟩

lemma SimpleOn'.cadd {D : Set (Obj X)} (hx : SimpleOn' D x) (hy : SimpleOn' D y)
    (hD : IsSublattice D) : SimpleOn' D (cadd x y) := by
  obtain ⟨l, e⟩ := exists_run_one' hx.simple hy.simple
  have hrun : ∀ l : List ℝ,
      SimpleOn' D (Fold'.run l (x, y)).1 ∧ SimpleOn' D (Fold'.run l (x, y)).2 := by
    intro l; induction l with
    | nil => exact ⟨hx, hy⟩
    | cons r l ih => exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD, (ih.1.shift r).sup (ih.2.shift (-r)) hD⟩
  have h := (hrun l).1; rw [e] at h
  exact h.dil 2

lemma Simple.cadd (hx : Simple x) (hy : Simple y) : Simple (cadd x y) :=
  (hx.on_univ'.cadd hy.on_univ' isSublattice_univ).simple

end MaxFlatLat

/-! ## Local `Heater` (`Ops/Heat.lean`) -/

structure Heater' {X : Type 1} [Flags X] {H : Stage} {M : H.Motion} (T : Tower M) where
  red : Obj X → T.Sub
  mono : Monotone red
  rank (a : Obj X) : (red a).rank = len a
  bot : red ⊥ = ⊥
  top : red ⊤ = ⊤

namespace Heater'
variable {X : Type 1} [Flags X] [FlagTheory.{1}] {H : Stage} {M : H.Motion}
  {T : Tower M} (r : Heater' (X := X) T)

private abbrev moveSub (U : T.Sub) (d : ℝ) (L : T.Lat) : T.Lat :=
  TapeFull.subPart U L (L.down d)

private lemma moveSub_le (U : T.Sub) {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    moveSub U d L ≤ L := by
  intro x hx
  obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact add_mem ha.1 (L.down_le hd hb)

private lemma down_le_moveSub (U : T.Sub) (d : ℝ) (L : T.Lat) :
    L.down d ≤ moveSub U d L :=
  fun _ hx => AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, _, hx, zero_add _⟩

private lemma mem_moveSub_of_mem {U : T.Sub} {d : ℝ} {L : T.Lat} {x : T}
    (hx : x ∈ L) (hu : x ∈ U) : x ∈ moveSub U d L :=
  AddSubgroup.mem_sup.mpr ⟨x, ⟨hx, hu⟩, 0, zero_mem _, add_zero _⟩

private lemma moveSub_down (U : T.Sub) (d : ℝ) (L : T.Lat) (s : ℝ) :
    moveSub U d (L.down s) = (moveSub U d L).down s := by
  have part_down : ∀ (K : T.Lat),
      TapeFull.subPart U (L.down s) (K.down s) = (TapeFull.subPart U L K).down s := fun K => by
    refine le_antisymm ?_ ?_ <;> intro x hx
    · obtain ⟨x, rfl⟩ := (T.roll s).surjective x
      rw [Lat.roll_mem_down]
      change x ∈ L.sg ⊓ U.sg ⊔ K.sg
      change T.roll s x ∈ (L.down s).sg ⊓ U.sg ⊔ (K.down s).sg at hx
      rw [AddSubgroup.mem_sup] at hx ⊢
      obtain ⟨y, ⟨hyL, hyU⟩, z, hzK, he⟩ := hx
      obtain ⟨y', rfl⟩ := (T.roll s).surjective y
      obtain ⟨z', rfl⟩ := (T.roll s).surjective z
      have hy' : y' ∈ L := Lat.roll_mem_down.mp hyL
      have hyU' : y' ∈ U := by
        have h1 := U.rolls (-s) hyU
        rwa [T.roll_roll, add_neg_cancel, T.roll_zero] at h1
      have hz' : z' ∈ K := Lat.roll_mem_down.mp hzK
      have he' : y' + z' = x := (T.roll s).injective (by rw [map_add, he])
      exact ⟨y', ⟨hy', hyU'⟩, z', hz', he'⟩
    · obtain ⟨x, rfl⟩ := (T.roll s).surjective x
      rw [Lat.roll_mem_down] at hx
      change x ∈ L.sg ⊓ U.sg ⊔ K.sg at hx
      change T.roll s x ∈ (L.down s).sg ⊓ U.sg ⊔ (K.down s).sg
      rw [AddSubgroup.mem_sup] at hx ⊢
      obtain ⟨y, ⟨hyL, hyU⟩, z, hzK, rfl⟩ := hx
      exact ⟨T.roll s y, ⟨Lat.roll_mem_down.mpr hyL, U.rolls s hyU⟩,
        T.roll s z, Lat.roll_mem_down.mpr hzK, (map_add _ y z).symm⟩
  simpa [moveSub, Lat.down_down, add_comm s d] using part_down (L.down d)

private lemma idx_moveSub_gen {U V : T.Sub} (hu : U ≤ V) {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (moveSub U d L) = (V.rank - U.rank) * d := by
  have hle : L.down d ≤ L := L.down_le hd
  have hpart_le : moveSub U d L ≤ L := moveSub_le U hd L
  have hzero : U.idx L (moveSub U d L) = 0 := by
    rw [← U.idx_subLat]
    have hsub : U.subLat (moveSub U d L) = U.subLat L :=
      le_antisymm (U.subLat_mono hpart_le)
        (fun x hl => mem_moveSub_of_mem hl x.property)
    rw [hsub, Lat.idx_self]
  have htop : ∀ {W : T.Sub}, U ≤ W → W.cut (moveSub U d L) (L.down d) = ⊤ := fun {W} hUW => by
    apply top_unique; intro x _
    obtain ⟨⟨x, hx⟩, rfl⟩ := (moveSub U d L).cls_surj (L.down d) x
    obtain ⟨y, ⟨hl, hy⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine Tower.Sub.mem_cut.mpr ⟨⟨y, mem_moveSub_of_mem hl hy⟩, hUW hy, ?_⟩
    rw [eq_comm, Lat.cls_eq_cls]
    simpa
  have hgain : V.idx (moveSub U d L) (L.down d) = U.idx (moveSub U d L) (L.down d) := by
    rw [Tower.Sub.idx_of_le _ (down_le_moveSub U d L),
      Tower.Sub.idx_of_le _ (down_le_moveSub U d L), htop hu, htop le_rfl]
  have haddV := V.idx_add L (moveSub U d L) (L.down d)
  have haddU := U.idx_add L (moveSub U d L) (L.down d)
  rw [hzero, zero_add] at haddU
  rw [V.idx_down] at haddV
  rw [U.idx_down] at haddU
  linarith

private lemma idx_moveSub_le {U V W : T.Sub} (hu : W ≤ U) (hv : W ≤ V)
    {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (moveSub U d L) ≤ (V.rank - W.rank) * d := by
  rw [← idx_moveSub_gen hv hd L]
  have hm : moveSub W d L ≤ moveSub U d L :=
    Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf le_rfl hu) le_rfl)
  exact V.idx_anti_right _ hm

private lemma idx_moveSub {U : T.Sub} (hU : U ≤ ⊤) {d : ℝ} (hd : 0 ≤ d) (L : T.Lat) :
    (⊤ : T.Sub).idx L (moveSub U d L) = ((⊤ : T.Sub).rank - U.rank) * d :=
  idx_moveSub_gen hU hd L

def heat (x : X) (L : T.Lat) : T.Lat :=
  Classical.epsilon fun N => ∀ K, N ≤ K ↔
    ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg

def run (g : Levels) (x : X) (L : T.Lat) : Fin (g.n + 1) → T.Lat :=
  Fin.induction L (fun i => moveSub (r.red (cut x (g.val i.succ))) (g.jump i))

lemma run_zero (g : Levels) (x : X) (L : T.Lat) : r.run g x L 0 = L := rfl

lemma run_succ (g : Levels) (x : X) (L : T.Lat) (i : Fin g.n) :
    r.run g x L i.succ =
      moveSub (r.red (cut x (g.val i.succ))) (g.jump i) (r.run g x L i.castSucc) := by
  rw [run, Fin.induction_succ, run]

lemma run_le (g : Levels) (x : X) (L : T.Lat) (i : Fin (g.n + 1)) : r.run g x L i ≤ L := by
  induction i using Fin.induction with
  | zero => rw [run_zero]
  | succ i ih => rw [run_succ]; exact (moveSub_le _ (g.jump_pos i).le _).trans ih

lemma kept (g : Levels) (x : X) (L : T.Lat) (i : Fin (g.n + 1)) :
    L.sg ⊓ (r.red (cut x (g.val i))).sg ≤ (r.run g x L i).sg := by
  induction i using Fin.induction with
  | zero => rw [run_zero]; exact inf_le_left
  | succ i ih =>
    rw [run_succ]; intro z hz
    exact mem_moveSub_of_mem (ih ⟨hz.1, r.mono (antitone_cut' x (g.lt_succ i).le) hz.2⟩) hz.2

private lemma down_le_down_iff' {P Q : T.Lat} {s t : ℝ} :
    P.down s ≤ Q.down t ↔ P ≤ Q.down (t - s) := by
  constructor
  · intro h; simpa [Lat.down_down, Lat.down_zero, sub_eq_add_neg, add_comm] using Lat.down_mono (-s) h
  · intro h; simpa [Lat.down_down, add_comm] using Lat.down_mono s h

lemma anti (g : Levels) (x : X) (L K : T.Lat) :
    Antitone fun i => r.run g x L i ≤ K.down (g.val i) := by
  apply Fin.antitone_iff_succ_le.mpr; intro i h
  rw [run_succ] at h
  simpa [down_le_down_iff', Levels.jump] using (down_le_moveSub ..).trans h

lemma run_last {g : Levels} {x : X} (L : T.Lat) (p : g.Supports' x) (K : T.Lat) :
    (r.run g x L (.last _)).down (-g.hi) ≤ K ↔
      ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg := by
  rw [← K.down_zero, down_le_down_iff', Lat.down_zero, zero_sub, neg_neg]
  constructor
  · intro h t
    rcases p.exists_eq t with e | ⟨i, le, e⟩
    · rw [e, r.bot]; exact le_trans inf_le_right bot_le
    rw [e]
    exact (r.kept ..).trans (Lat.sg_le_sg.mpr <|
      (r.anti g x L K (Fin.le_last i) h).trans (K.down_anti le))
  · intro h
    suffices ∀ i, r.run g x L i ≤ K.down (g.val i) from this _
    intro i; induction i using Fin.induction with
    | zero =>
      rw [run_zero]; specialize h g.lo; rw [p.lo le_rfl, r.top] at h
      exact fun _ hz => h ⟨hz, trivial⟩
    | succ i ih =>
      rw [run_succ]; apply Lat.sg_le_sg.mp
      refine sup_le (le_trans (inf_le_inf (Lat.sg_le_sg.mpr (r.run_le ..)) le_rfl) (h _)) ?_
      rw [Lat.sg_le_sg, down_le_down_iff']; simpa [Levels.jump]

lemma heat_le {x : X} (hx : Simple x) {L K : T.Lat} :
    r.heat x L ≤ K ↔ ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg := by
  obtain ⟨g, p⟩ := simple_levels hx
  exact Classical.epsilon_spec
    (p := fun N => ∀ K, N ≤ K ↔ ∀ t, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg)
    ⟨_, r.run_last L p⟩ K

lemma run_eq {g : Levels} {x : X} (p : g.Supports' x) (L : T.Lat) :
    r.run g x L (.last _) = (r.heat x L).down g.hi := by
  have h := eq_of_forall_ge_iff fun K => (r.run_last L p K).trans (r.heat_le p.simple).symm
  rw [← h, Lat.down_down, neg_add_cancel, Lat.down_zero]

lemma heat_mono {x y : X} (hx : Simple x) (hy : Simple y) (le : x ≤ y) {L K : T.Lat} (h : L ≤ K) :
    r.heat x L ≤ r.heat y K :=
  (r.heat_le hx).mpr fun t => le_trans
    (inf_le_inf (Lat.sg_le_sg.mpr h) (Tower.Sub.sg_le_sg.mpr (r.mono (cut_mono' le t))))
    ((r.heat_le hy).mp le_rfl t)

lemma heat_shift {x : X} (hx : Simple x) (s : ℝ) (L : T.Lat) :
    r.heat (shift x s) L = (r.heat x L).down (-s) := by
  refine eq_of_forall_ge_iff fun K => ?_
  have hd : ∀ {P Q : T.Lat} {u : ℝ}, P.down u ≤ Q ↔ P ≤ Q.down (-u) := fun {P Q u} => by
    rw [← Q.down_zero, down_le_down_iff', zero_sub, Lat.down_zero]
  rw [r.heat_le (hx.shift _), hd, neg_neg, r.heat_le hx]
  constructor
  · intro h t; simpa [cut_shift, Lat.down_down] using h (s + t)
  · intro h t; simpa [cut_shift, Lat.down_down] using h (t - s)

lemma heat_down {x : X} (hx : Simple x) (L : T.Lat) (s : ℝ) :
    r.heat x (L.down s) = (r.heat x L).down s := by
  obtain ⟨g, p⟩ := simple_levels hx
  have e (i : Fin (g.n + 1)) : r.run g x (L.down s) i = (r.run g x L i).down s := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [run_succ, run_succ, ih, moveSub_down]
  have e' := congrArg (fun K : T.Lat => K.down (-g.hi)) (e (.last _))
  simpa [r.run_eq p, Lat.down_down, Lat.down_zero] using e'

lemma heat_zero (L : T.Lat) : r.heat 0 L = L := by
  refine eq_of_forall_ge_iff fun K => (r.heat_le simple_zero).trans ⟨?_, ?_⟩
  · intro h; specialize h 0
    simp only [Lat.down_zero, cut_zero, ite_eq_left le_rfl, r.top] at h
    exact fun _ hz => h ⟨hz, trivial⟩
  · intro h t; rw [cut_zero]; split
    · rename_i ht; have h' := K.down_anti ht; rw [Lat.down_zero] at h'
      exact le_trans inf_le_left (Lat.sg_le_sg.mpr (h.trans h'))
    · rw [r.bot]; exact le_trans inf_le_right bot_le

private lemma idx_eq {g : Levels} {x : X} (p : g.Supports' x) (L : T.Lat) (a : Obj X) :
    (r.red a).idx (r.heat x L) L =
      g.lo * len a + ∑ i : Fin g.n, (g.jump i * len a -
        (r.red a).idx (r.run g x L i.castSucc) (r.run g x L i.succ)) := by
  let f i := (r.red a).idx (r.run g x L i) L
  have diff i j : (r.red a).idx (r.run g x L i) (r.run g x L j) = f i - f j :=
    eq_sub_iff_add_eq.mpr ((r.red a).idx_add ..)
  simp only [diff, Finset.sum_sub_distrib, ← Finset.sum_mul, g.sum_jump]
  have hf : f 0 = 0 := by simp [f, run_zero, Tower.Sub.idx_self]
  have e : len a * g.hi + f (.last _) = (r.red a).idx (r.heat x L) L := by
    simp only [f, r.run_eq p, ← r.rank a]
    rw [← Tower.Sub.idx_down _ (r.heat x L), Tower.Sub.idx_add]
  linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]

lemma le_idx {x : X} (hx : Simple x) (L : T.Lat) (a : Obj X) :
    pair x (ind a : X) ≤ (r.red a).idx (r.heat x L) L := by
  obtain ⟨g, p⟩ := simple_levels hx
  rw [r.idx_eq p, p.pair_ind_eq]
  gcongr with i
  rw [run_succ, le_sub_comm, ← mul_sub, mul_comm, ← r.rank a, ← r.rank (_ ⊓ a)]
  exact idx_moveSub_le (r.mono inf_le_left) (r.mono inf_le_right) (g.jump_pos i).le _

lemma idx_heat {x : X} (hx : Simple x) (L : T.Lat) : (r.heat x L).idx L = len x := by
  obtain ⟨g, p⟩ := simple_levels hx
  rw [← Tower.Sub.idx_top, ← r.top, r.idx_eq p, p.len_eq, ← CutTheory.total_obj (X := X)]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [run_succ, r.top, idx_moveSub le_top (g.jump_pos i).le, ← r.top, r.rank, r.rank]; ring

lemma len_heat {x : X} (hx : Simple x) (L : T.Lat) : len (r.heat x L) = len x + len L :=
  sub_eq_iff_eq_add.mp (by rw [← Lat.idx_eq, r.idx_heat hx])

lemma heat_cadd [H.Strict] {D : Set (Obj X)} {x y : X} {L : T.Lat}
    (hx : SimpleOn' D x) (hy : SimpleOn' D y) (hD : IsSublattice D)
    (hs : ∀ a ∈ D, ∀ b ∈ D, L.sg ⊓ (r.red (a ⊔ b)).sg =
      (L.sg ⊓ (r.red a).sg) ⊔ (L.sg ⊓ (r.red b).sg)) :
    r.heat (cadd x y) L = r.heat y (r.heat x L) := by
  apply eq_of_len_eq
  · apply (r.heat_le (hx.simple.cadd hy.simple)).mpr; intro t
    refine (simple_rec_cut_cadd hx.simple y t (fun a => a ∈ D ∧ L.sg ⊓ (r.red a).sg ≤ _) ?_ ?_).2
    · intro s
      refine ⟨hD.2 (hx.mem _) (hy.mem _), ?_⟩
      have e := (r.heat_le (L := (r.heat x L).down s) hy.simple).mp le_rfl (t - s)
      rw [r.heat_down hy.simple, Lat.down_down, add_sub_cancel] at e
      refine le_trans (le_inf ?_ ?_) e
      · exact le_trans (inf_le_inf le_rfl (Tower.Sub.sg_le_sg.mpr (r.mono inf_le_left)))
          ((r.heat_le hx.simple).mp le_rfl s)
      · exact le_trans inf_le_right (r.mono inf_le_right)
    · rintro a b ⟨ha, h⟩ ⟨hb, k⟩
      rw [hs a ha b hb]; exact ⟨hD.1 ha hb, sup_le h k⟩
  · rw [r.len_heat (hx.simple.cadd hy.simple), r.len_heat hy.simple, r.len_heat hx.simple,
      len_cadd, add_comm (len x), add_assoc]

end Heater'

end Conjectures.Bsd.PriceFixed

end
end P05bHeater

section P06aPavingAndHN

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Uniform `Paving` and Harder–Narasimhan `AtPrice` support/comparison calculus
over `ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`), adapted from
`OAI/NumberTheory/ShaFiniteness/Ops/{Paving,HN}.lean` and
`OAI/NumberTheory/ShaFiniteness/TapeFull/Delay.lean` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter Topology

/-! ## `Delay.Good` helper lemmas (`TapeFull/Delay.lean`) -/

section DelaySec
variable {L : Type*} [RankLat L] {D : Delay L} {X Y : L} {s t : ℝ}

lemma delay_le_leader (hX : D.Opt s X) : X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

lemma delay_gap_le (h : D.Good) (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤
      D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y)) := by
  rw [gap]
  linear_combination h.super hX hY + h.bound (h.inf hX hY) s + h.bound (h.sup hX hY) t
    - t * len_val X Y

lemma delay_opt_mono (h : D.Good) (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := delay_gap_le h hX.1 hY.1 s t
  rw [hX.2, hY.2, sub_self, sub_self, add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))

lemma delay_right_limit (h : D.Good) {f : ℝ → L} (hf : ∀ u, s < u → D.Opt u (f u)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let Z := ⨅ u : Ioi s, f u
  have hm : Monotone fun u : Ioi s => f u := fun a b hab => by
    rcases hab.eq_or_lt with rfl | hl
    · exact le_rfl
    · exact delay_opt_mono h (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 Z) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hZ : D.Opt s Z := by
    obtain ⟨W, hW⟩ := h.attain s
    have hr : Tendsto (fun u => u) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg W)).add (hr.mul_const (len W))).sub
          (hr.mul (continuous_len.continuousAt.tendsto.comp hlim))))
      (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact ⟨(hf _ hu).1, sub_le_iff_le_add.mpr ((h.bound hW.1 u).trans_eq (hf _ hu).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hW.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = Z :=
    le_antisymm
      (sSup_le fun _ hW => le_iInf fun u => delay_opt_mono h hW (hf _ u.property) u.property)
      (delay_le_leader hZ)
  rw [he]; exact ⟨hZ, hlim⟩

lemma delay_opt_leader (h : D.Good) (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (delay_right_limit h (s := s) fun u _ => hf u).1

lemma delay_mono (h : D.Good) : Monotone D.leader := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact delay_opt_mono h (delay_opt_leader h a) (delay_opt_leader h b) hl

lemma delay_right (h : D.Good) (s : ℝ) : Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (delay_right_limit h fun u _ => delay_opt_leader h u).2

end DelaySec

/-! ## Uniform `Paving` (`Ops/Paving.lean`) -/

structure Paving' {X : Type 1} [Flags X] (x : X) where
  grid : Levels
  top : cut x grid.lo = ⊤
  bot : cut x grid.hi = ⊥
  regular : ∀ i, grid.jump i = grid.mesh

namespace Paving'
variable {X : Type 1} [Flags X] {x : X} (p : Paving' x)

abbrev mesh := p.grid.mesh
def chain (i : Fin (p.grid.n + 1)) : Obj X := cut x (p.grid.val i)
def left (i : Fin p.grid.n) : ℝ := p.grid.val i.castSucc
def right (i : Fin p.grid.n) : ℝ := p.grid.val i.succ
def lo (i : Fin p.grid.n) : Obj X := p.chain i.succ
def hi (i : Fin p.grid.n) : Obj X := p.chain i.castSucc
def gr (i : Fin p.grid.n) (W : Obj X) : Obj X := (W ⊓ p.hi i) ⊔ p.lo i
def mass (i : Fin p.grid.n) (W : Obj X) : ℝ := len (p.gr i W) - len (p.lo i)

lemma exists_uniform' {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε ∧ ∀ i, g.jump i = g.mesh := by
  rcases h.eq_or_lt with rfl | hab
  · let g := Levels.uniform 0 a ε he
    exact ⟨g, by simp [g, Levels.lo, Levels.uniform], by simp [g, Levels.hi, Levels.uniform],
      g.mesh_le he.le (fun i => Fin.elim0 i), fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have ha : 0 < b - a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b - a) / n
  have hd : 0 < d := div_pos ha hn'
  let g := Levels.uniform n a d hd
  have hj : ∀ i, g.jump i = d := fun i => by
    change (a + (i.succ.val : ℝ) * d) - (a + (i.castSucc.val : ℝ) * d) = d
    have hsub : (i.succ.val : ℝ) = (i.castSucc.val : ℝ) + 1 := by simp
    rw [hsub]; ring
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun i => (hj i).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, by simp [g, Levels.lo, Levels.uniform], ?_, hm.trans hme.le, fun i =>
    le_antisymm (g.jump_le i) (hm.trans (hj i).ge)⟩
  change a + (n : ℝ) * ((b - a) / n) = b; field_simp; ring

lemma exists_of_capped' (hx : Capped x) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Paving' x, p.mesh ≤ ε := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨g, ha', hb', hmesh, hreg⟩ := exists_uniform' (le_max_left a (b + 1)) he
  refine ⟨⟨g, ?_, ?_, hreg⟩, hmesh⟩
  · rw [ha']; exact anchor_le_iff'.mp ha
  · rw [hb']; exact le_anchor_iff'.mp hb _ ((lt_add_one b).trans_le (le_max_right ..))

lemma right_eq (i : Fin p.grid.n) : p.right i = p.left i + p.mesh := by
  rw [add_comm]; exact sub_eq_iff_eq_add.mp (p.regular i)

lemma lo_le_hi (i : Fin p.grid.n) : p.lo i ≤ p.hi i :=
  (antitone_cut' x).comp_monotone p.grid.strictMono.monotone Fin.castSucc_lt_succ.le

lemma mass_nonneg (i : Fin p.grid.n) (W : Obj X) : 0 ≤ p.mass i W :=
  sub_nonneg.mpr (len_mono le_sup_right)

lemma slice (i : Fin p.grid.n) (W : Obj X) : W ⊓ p.hi i ⊓ p.lo i = W ⊓ p.lo i := by
  rw [inf_assoc, inf_eq_right.mpr (p.lo_le_hi i)]

lemma mass_eq (i : Fin p.grid.n) (W : Obj X) :
    p.mass i W = len (W ⊓ p.hi i) - len (W ⊓ p.lo i) := by
  rw [mass, gr, ← gap_eq_sup, gap, p.slice]

lemma sum_through (f : Obj X → ℝ) :
    ∑ i, (f (p.hi i) - f (p.lo i)) = f ⊤ - f ⊥ :=
  (sum_steps' (f ∘ p.chain)).trans (by
    change f (cut x p.grid.lo) - f (cut x p.grid.hi) = f ⊤ - f ⊥
    rw [p.top, p.bot])

lemma sum_mass (W : Obj X) : ∑ i, p.mass i W = len W := by
  simp_rw [mass_eq]
  have h := p.sum_through (fun U => len (W ⊓ U))
  simpa [inf_top_eq, inf_bot_eq, len_bot] using h

variable [FlagTheory.{1}]

def lower : X := p.grid.round x
def upper : X := shift p.lower p.mesh

lemma cap : InCap p.grid.lo p.grid.hi x :=
  ⟨anchor_le_iff'.mpr p.top, le_anchor_iff'.mpr fun _ h =>
    bot_unique ((antitone_cut' x h.le).trans_eq p.bot)⟩

lemma lower_le : p.lower ≤ x := p.grid.round_le p.cap.1
lemma le_upper : x ≤ p.upper := p.grid.le_shift_round p.cap.2

lemma pair_lower (W : Obj X) : pair p.lower (ind W : X) = ∑ i, p.left i * p.mass i W := by
  have h (i : Fin p.grid.n) :
      p.left i * p.mass i W =
        p.grid.val i.castSucc * len (W ⊓ p.chain i.castSucc) -
          p.grid.val i.succ * len (W ⊓ p.chain i.succ) +
          p.grid.jump i * len (cut x (p.grid.val i.succ) ⊓ W) := by
    rw [p.mass_eq, inf_comm (cut x _)]; unfold left Levels.jump lo hi chain; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_steps' (fun j => p.grid.val j * len (W ⊓ p.chain j)),
    lower, (p.grid.supports_round x).pair_ind_eq]
  simp only [Levels.cut_round, chain]
  change _ = p.grid.lo * len (W ⊓ cut x p.grid.lo) - p.grid.hi * len (W ⊓ cut x p.grid.hi) + _
  rw [p.top, p.bot, inf_top_eq, inf_bot_eq, len_bot, mul_zero, sub_zero]

lemma pair_upper (W : Obj X) : pair p.upper (ind W : X) = ∑ i, p.right i * p.mass i W := by
  simp_rw [right_eq, add_mul]
  rw [upper, pair_shift_left, len_ind', pair_lower, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_mass]

end Paving'

/-! ## `Delay.AtPrice'` (`Ops/HN.lean`) -/

structure AtPrice' {X : Type 1} [Flags X] (D : Delay (Obj X)) (x : X) : Prop extends D.Good where
  capped : Capped x
  cut_eq (t : ℝ) : cut x t = D.leader (-t)
  deg_bot : D.deg ⊥ = 0

namespace AtPrice'
variable {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Delay (Obj X)} {x : X} {W : Obj X}

lemma opt_cut (h : AtPrice' D x) (t : ℝ) : D.Opt (-t) (cut x t) := by
  rw [h.cut_eq]; exact delay_opt_leader h.toGood _

private lemma exists_tight (h : AtPrice' D x) (W : Obj X) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Paving' x, pair p.upper (ind W : X) ≤ pair p.lower (ind W : X) + ε := by
  have hw : 0 < len W + 1 := add_pos_of_nonneg_of_pos (len_nonneg _) one_pos
  obtain ⟨p, hp⟩ := Paving'.exists_of_capped' h.capped (div_pos he hw)
  refine ⟨p, ?_⟩
  rw [Paving'.upper, pair_shift_left, len_ind']
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    p.grid.mesh_nonneg).trans ((le_div_iff₀ hw).mp hp))

lemma support (h : AtPrice' D x) (hW : D.Small W) : D.deg W ≤ pair x (ind W : X) := by
  have hind_nn : (0 : X) ≤ ind W := by
    rw [show (0 : X) = anchor 0 from by simp [anchor, shift_zero_eq]]
    exact (inCap_ind' W).1
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p, hp⟩ := h.exists_tight W he
  have h1 : D.deg W ≤ pair p.upper (ind W : X) := by
    rw [p.pair_upper]
    have hg : D.deg W ≤ ∑ i, (D.deg (p.gr i W) - D.deg (p.lo i)) := by
      calc D.deg W = ∑ i, (D.deg (W ⊓ p.hi i) - D.deg (W ⊓ p.lo i)) := by
              simpa [h.deg_bot] using (p.sum_through (fun U => D.deg (W ⊓ U))).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
              have u := h.super (h.inf hW (h.opt_cut (p.left i)).1) (h.opt_cut (p.right i)).1
              have sl : W ⊓ cut x (p.left i) ⊓ cut x (p.right i) = W ⊓ cut x (p.right i) :=
                p.slice i W
              rw [sl] at u
              change D.deg (W ⊓ cut x (p.left i)) - D.deg (W ⊓ cut x (p.right i)) ≤
                D.deg (W ⊓ cut x (p.left i) ⊔ cut x (p.right i)) - D.deg (cut x (p.right i))
              linarith
    refine hg.trans (Finset.sum_le_sum fun i _ => ?_)
    have hs := h.sup (h.inf hW (h.opt_cut (p.left i)).1) (h.opt_cut (p.right i)).1
    have ho := (h.opt_cut (p.right i)).2
    have hb := h.bound hs (-(p.right i))
    change D.deg (W ⊓ cut x (p.left i) ⊔ cut x (p.right i)) - D.deg (cut x (p.right i)) ≤
      p.right i * (len (W ⊓ cut x (p.left i) ⊔ cut x (p.right i)) - len (cut x (p.right i)))
    linarith
  exact h1.trans (hp.trans (add_le_add (pair_mono_left p.lower_le hind_nn) le_rfl))

lemma eq_pair (h : AtPrice' D x) {s : ℝ} (hW : D.Opt s W) : D.deg W = pair x (ind W : X) := by
  have hind_nn : (0 : X) ≤ ind W := by
    rw [show (0 : X) = anchor 0 from by simp [anchor, shift_zero_eq]]
    exact (inCap_ind' W).1
  refine (h.support hW.1).antisymm (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨p, hp⟩ := h.exists_tight W he
  have h1 : pair p.lower (ind W : X) ≤ D.deg W := by
    rw [p.pair_lower]
    calc _ ≤ ∑ i, (D.deg (W ⊓ p.hi i) - D.deg (W ⊓ p.lo i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : D.Opt (-(p.left i)) (p.hi i) := h.opt_cut _
          have hu : D.Small (W ⊓ p.lo i) := h.inf hW.1 (h.opt_cut (p.right i)).1
          rcases lt_or_ge (-(p.left i)) s with ht | ht
          · rw [p.mass_eq, inf_eq_right.mpr (delay_opt_mono h.toGood hi hW ht)]
            linarith [hi.2, h.bound hu (-(p.left i))]
          · have hw : W ≤ p.hi i := by
              change W ≤ cut x (p.left i); rw [h.cut_eq]
              exact (delay_le_leader hW).trans (delay_mono h.toGood ht)
            refine (mul_le_mul_of_nonneg_right (le_neg.mpr ht) (p.mass_nonneg i W)).trans ?_
            rw [p.mass_eq, inf_eq_left.mpr hw]
            linarith [hW.2, h.bound hu s]
      _ = _ := by simpa [h.deg_bot] using p.sum_through (fun U => D.deg (W ⊓ U))
  exact (pair_mono_left p.le_upper hind_nn).trans (hp.trans (add_le_add h1 le_rfl))

lemma deg_top (h : AtPrice' D x) : D.deg ⊤ = len x := by
  obtain ⟨a, _, ha, _⟩ := h.capped
  have k := h.eq_pair (h.opt_cut a)
  have hind : (ind (⊤ : Obj X) : X) = anchor 1 :=
    cut_ext' fun t => by rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith
  rw [anchor_le_iff'.mp ha, hind, anchor, pair_shift_right, pair_zero_right, one_mul, zero_add] at k
  exact k

lemma compare (h : AtPrice' D x) {E : Delay (Obj X)} {y : X} (k : AtPrice' E y) (a b : ℝ)
    (small : ∀ U, D.Small U ↔ E.Small U)
    (inc : ∀ ⦃U V⦄, D.Small U → D.Small V → U ≤ V →
      D.deg V + a * len V - (D.deg U + a * len U) ≤
        E.deg V + b * len V - (E.deg U + b * len U)) :
    shift x a ≤ shift y b := by
  apply le_iff_cut.mpr; intro t
  rw [cut_shift, cut_shift]
  let U := cut x (t - a); let V := cut y (t - b)
  have hu : D.Opt (-(t - a)) U := h.opt_cut _
  have hv : E.Opt (-(t - b)) V := k.opt_cut _
  have hvs := (small V).mpr hv.1
  have hs := (small _).mp (h.sup hu.1 hvs)
  rw [k.cut_eq]
  refine (le_sup_left (a := U) (b := V)).trans (delay_le_leader
    ⟨hs, (k.bound hs _).antisymm ?_⟩)
  linear_combination
    h.super hu.1 hvs + h.bound (h.inf hu.1 hvs) (-(t - a)) - hu.2 -
    hv.2 + inc hvs (h.sup hu.1 hvs) le_sup_right + (t - a) * len_val U V

lemma congr (h : AtPrice' D x) {E : Delay (Obj X)} {y : X} (k : AtPrice' E y) (a b : ℝ)
    (small : ∀ U, D.Small U ↔ E.Small U)
    (eqn : ∀ ⦃U⦄, D.Small U → D.deg U + a * len U = E.deg U + b * len U) :
    shift x a = shift y b :=
  le_antisymm
    (h.compare k a b small fun U V hU hV _ => by rw [eqn hU, eqn hV])
    (k.compare h b a (fun U => (small U).symm) fun U V hU hV _ => by
      rw [eqn ((small U).mpr hU), eqn ((small V).mpr hV)])

end AtPrice'

lemma delay_good_atPrice {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Delay (Obj X)}
    (h : D.Good) (z : D.deg ⊥ = 0) {a b : ℝ} (ha : D.Opt a ⊥) (hb : D.Opt b ⊤) :
    AtPrice' D (assemble X fun t => D.leader (-t)) := by
  have low (t : ℝ) (ht : t ≤ -b) : D.leader (-t) = ⊤ :=
    top_unique ((delay_le_leader hb).trans (delay_mono h (le_neg.mpr ht)))
  have high (t : ℝ) (ht : -a < t) : D.leader (-t) = ⊥ :=
    bot_unique (delay_opt_mono h (delay_opt_leader h _) ha (neg_lt.mp ht))
  have H : IsFil (fun t => D.leader (-t)) := by
    refine CutTheory.isFil_bounded _ (fun _ _ e => delay_mono h (neg_le_neg e)) (fun t => ?_) _ _ low high
    have e : Set.Iic t = insert t (Set.Iio t) := by
      ext; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
    rw [e, continuousWithinAt_insert_self]
    exact (delay_right h _).comp tendsto_neg_nhdsLT
  refine ⟨h, ⟨-b, -a, ?_⟩, congrFun (cut_assemble' H), z⟩
  rw [anchor_le_iff', le_anchor_iff', cut_assemble' H]
  exact ⟨low _ le_rfl, high⟩

end Conjectures.Bsd.PriceFixed

end
end P06aPavingAndHN
