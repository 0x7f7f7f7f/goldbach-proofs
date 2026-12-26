import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section P04LevelsCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

`Simple`, `spread`, `Lives`, `Layered`, `Lv` (`Levels` geometry & exact OAI
`Supports` predicate), `cut_cadd`, `SimpleOn`, and `exists_common_levels` over
`ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`), adapted from
`OAI/NumberTheory/ShaFiniteness/Flags/{Simple,Spread,Lives,Layered,Levels,LevelsLaw,CutAdd,LevelsAdd,Coalesce,Convex}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter MeasureTheory
open scoped unitInterval Topology

/-! ## Telescoping sums -/

lemma sum_steps' {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma sum_rises' {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (.last _) - f 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_steps' f)

/-! ## `Simple` and `spread` -/

section SimpleSec
variable {X : Type 1} [Flags X] {x y : X} {f g : Obj X → ℝ} {a : ℝ}

def Simple (x : X) : Prop := (range (cut x)).Finite

def layer (f : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  f (cut x t) - if t ≤ 0 then f ⊤ else 0

def spread (f : Obj X → ℝ) (x : X) : ℝ := ∫ t, layer f x t

lemma simple_zero : Simple (0 : X) :=
  ((finite_singleton (⊤ : Obj X)).insert ⊥).subset (by
    rintro _ ⟨t, rfl⟩; rw [cut_zero]; split <;> simp)

lemma simple_ind (U : Obj X) : Simple (ind U : X) :=
  (((finite_singleton U).insert ⊤).insert ⊥).subset (by
    rintro _ ⟨t, rfl⟩; rw [cut_ind]; split_ifs <;> simp)

lemma Simple.shift (h : Simple x) (s : ℝ) : Simple (shift x s) :=
  h.subset (by rintro _ ⟨t, rfl⟩; rw [cut_shift]; exact mem_range_self _)

lemma simple_anchor (s : ℝ) : Simple (anchor s : X) := simple_zero.shift s

lemma Simple.dil (h : Simple x) (s : ℝ) : Simple (dil s x) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [dil_nonpos hs]; exact simple_zero
  · exact h.subset (by rintro _ ⟨t, rfl⟩; rw [cut_dil hs]; exact mem_range_self _)

lemma layer_eq (hb : f ⊥ = 0) (x : X) (t : ℝ) :
    layer f x t = f (cut x t) - f (cut 0 t) := by
  simp [layer, cut_zero, apply_ite f, hb]

lemma spread_zero (hb : f ⊥ = 0) : spread f (0 : X) = 0 := by
  simp [spread, layer_eq hb]

lemma spread_neg (f : Obj X → ℝ) (x : X) : spread (fun u => -f u) x = -spread f x := by
  rw [spread, spread, ← integral_neg]
  congr 1; funext t; simp only [layer]; split_ifs <;> ring

lemma spread_anchor (hb : f ⊥ = 0) (s : ℝ) : spread f (anchor s : X) = s * f ⊤ := by
  unfold spread
  rcases le_total 0 s with hs | hs
  · have e : layer f (anchor s : X) = (Ioc 0 s).indicator (fun _ => f ⊤) := by
      funext t; simp only [layer, cut_anchor', indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]; simp [hs]
  · have e : layer f (anchor s : X) = (Ioc s 0).indicator (fun _ => -f ⊤) := by
      funext t; simp only [layer, cut_anchor', indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]; simp [hs]

lemma spread_dil (hb : f ⊥ = 0) (hs : 0 ≤ a) (x : X) :
    spread f (dil a x) = a * spread f x := by
  rcases hs.eq_or_lt with rfl | h
  · rw [dil_nonpos le_rfl, spread_zero hb, zero_mul]
  have e : layer f (dil a x) = fun t => layer f x (t / a) := by
    funext t; simp [layer, cut_dil h, div_le_iff₀ h]
  rw [spread, e, Measure.integral_comp_div, abs_of_pos h, smul_eq_mul, spread]

variable [FlagTheory.{1}]

lemma Simple.inf (hx : Simple x) (hy : Simple y) : Simple (x ⊓ y) :=
  (hx.image2 (· ⊓ ·) hy).subset (by
    rintro _ ⟨t, rfl⟩; rw [cut_inf']; exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

lemma Simple.sup (hx : Simple x) (hy : Simple y) : Simple (x ⊔ y) :=
  (hx.image2 (· ⊔ ·) hy).subset (by
    rintro _ ⟨t, rfl⟩; rw [cut_sup']; exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

lemma Simple.top_mem (hx : Simple x) : ⊤ ∈ range (cut x) :=
  hx.isClosed.mem_of_tendsto (CutTheory.tendsto_cut_bot x) (.of_forall mem_range_self)

lemma Simple.bot_mem (hx : Simple x) : ⊥ ∈ range (cut x) :=
  hx.isClosed.mem_of_tendsto (CutTheory.tendsto_cut_top x) (.of_forall mem_range_self)

lemma Simple.capped (h : Simple x) : Capped x := by
  obtain ⟨u, hu⟩ := h.top_mem
  obtain ⟨v, hv⟩ := h.bot_mem
  exact ⟨u, v, anchor_le_iff'.mpr hu, le_anchor_iff'.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut' x ht.le).trans hv.le)⟩

def Simple.cutFunc (hx : Simple x) : SimpleFunc ℝ (Obj X) :=
  ⟨cut x, fun _ => (CutTheory.measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const, hx⟩

lemma Simple.integrable₂ (hx : Simple x) (hy : Simple y)
    {h : Obj X → Obj X → ℝ} (hb : h ⊥ ⊥ = 0) (ht : h ⊤ ⊤ = 0) :
    Integrable (fun t => h (cut x t) (cut y t)) := by
  obtain ⟨u, v, l, r⟩ := hx.capped
  obtain ⟨u', v', l', r'⟩ := hy.capped
  have i : IntegrableOn (fun t => h (cut x t) (cut y t)) (Ioc (min u u') (max v v')) volume :=
    ((hx.cutFunc.pair hy.cutFunc).map (Function.uncurry h)).integrable_of_isFiniteMeasure
  apply i.integrable_of_forall_notMem_eq_zero
  intro t ht'
  rcases not_and_or.mp ht' with lt | gt
  · obtain ⟨l1, l2⟩ := le_min_iff.mp (not_lt.mp lt)
    rw [anchor_le_iff'.mp ((anchor_mono l1).trans l),
      anchor_le_iff'.mp ((anchor_mono l2).trans l'), ht]
  · obtain ⟨g1, g2⟩ := max_lt_iff.mp (not_le.mp gt)
    rw [le_anchor_iff'.mp r _ g1, le_anchor_iff'.mp r' _ g2, hb]

lemma Simple.integrable_layer (hx : Simple x) (hb : f ⊥ = 0) : Integrable (layer f x) := by
  rw [funext (layer_eq hb x)]
  exact hx.integrable₂ simple_zero (h := fun u v => f u - f v) (sub_self _) (sub_self _)

lemma Simple.spread_sub_spread (hx : Simple x) (hy : Simple y) (hb : f ⊥ = 0) :
    spread f x - spread f y = ∫ t, f (cut x t) - f (cut y t) := by
  rw [spread, spread, ← integral_sub (hx.integrable_layer hb) (hy.integrable_layer hb)]
  simp [layer]

lemma Simple.spread_shift (hx : Simple x) (hb : f ⊥ = 0) (s : ℝ) :
    spread f (AR.shift x s) = spread f x + s * f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor hb, anchor,
    (hx.shift s).spread_sub_spread (simple_zero.shift s) hb]
  simp_rw [cut_shift, ← layer_eq hb]
  exact integral_sub_right_eq_self (layer f x) s

lemma Simple.spread_eq (hx : Simple x) (hb : f ⊥ = 0) {u v : ℝ} (h : InCap u v x) :
    spread f x = u * f ⊤ + ∫ t in Ioc u v, f (cut x t) := by
  rw [← sub_eq_iff_eq_add', ← spread_anchor hb,
    hx.spread_sub_spread (simple_anchor _) hb, ← integral_indicator measurableSet_Ioc]
  congr 1; funext t
  simp only [cut_anchor', indicator_apply, mem_Ioc]
  by_cases ht : t ≤ u
  · simp [ht, InCap.cut_top' h ht, ht.not_gt]
  by_cases ht' : t ≤ v
  · simp [ht, not_le.mp ht, ht', hb]
  simp [ht, ht', hb, InCap.cut_bot' h (not_le.mp ht')]

lemma spread_len' (x : X) : spread len x = len x := (len_eq_cut x).symm

lemma spread_pair' (x y : X) : spread (fun U => pair (ind U : X) y) x = pair x y :=
  ScoreTheory.integral_layer_pair x y

end SimpleSec

end Conjectures.Bsd.PriceFixed

/-! ## `Lv` — `Levels` geometry & exact OAI `Supports` -/

namespace Conjectures.Bsd.ShaAvImpossibleV1.Levels

open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter MeasureTheory
open scoped unitInterval Topology

def lo (g : Levels) : ℝ := g.val 0
def jump (g : Levels) (i : Fin g.n) : ℝ := g.val i.succ - g.val i.castSucc

lemma lo_le (g : Levels) (i : Fin (g.n + 1)) : g.lo ≤ g.val i :=
  g.strictMono.monotone (Fin.zero_le _)

lemma le_hi (g : Levels) (i : Fin (g.n + 1)) : g.val i ≤ g.hi :=
  g.strictMono.monotone (Fin.le_last _)

lemma lo_le_hi (g : Levels) : g.lo ≤ g.hi := g.lo_le _

lemma lt_succ (g : Levels) (i : Fin g.n) : g.val i.castSucc < g.val i.succ :=
  g.strictMono Fin.castSucc_lt_succ

lemma jump_pos (g : Levels) (i : Fin g.n) : 0 < g.jump i :=
  sub_pos.mpr (g.lt_succ i)

lemma sum_jump (g : Levels) : ∑ i, g.jump i = g.hi - g.lo := sum_rises' g.val

lemma succ_le (g : Levels) {i : Fin g.n} {j : Fin (g.n + 1)} (h : g.val i.castSucc < g.val j) :
    g.val i.succ ≤ g.val j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)

lemma exists_Ioc (g : Levels) {t : ℝ} (hl : g.lo < t) (hr : t ≤ g.hi) :
    ∃ i : Fin g.n, g.val i.castSucc < t ∧ t ≤ g.val i.succ := by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive := fun j => g.val j < t) hl h (.last _))

lemma cases (g : Levels) {P : ℝ → Prop} (t : ℝ)
    (lo : ∀ {t}, t ≤ g.lo → P t)
    (hi : ∀ {t}, g.hi < t → P t)
    (gap : ∀ {t} (i : Fin g.n), g.val i.castSucc < t → t ≤ g.val i.succ → P t) : P t := by
  rcases le_or_gt t g.lo with h | h
  · exact lo h
  rcases lt_or_ge g.hi t with k | k
  · exact hi k
  obtain ⟨i, u, v⟩ := g.exists_Ioc h k
  exact gap i u v

def Supports' {X : Type 1} [Flags X] (g : Levels) (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) → cut x s = cut x t

def extend (g : Levels) {L : Type*} [CompleteLattice L] (f : Fin g.n → L) (t : ℝ) : L :=
  ⨆ i, ⨆ (_ : t ≤ g.val i), Fin.cons (α := fun _ => L) ⊤ f i

lemma extend_anti (g : Levels) {L : Type*} [CompleteLattice L] (f : Fin g.n → L) :
    Antitone (g.extend f) :=
  fun _ _ h => iSup_mono fun _ => iSup_le fun k => le_iSup_of_le (h.trans k) le_rfl

lemma extend_eq (g : Levels) {L : Type*} [CompleteLattice L] (f : Fin g.n → L)
    {s t : ℝ} (h : ∀ i, s ≤ g.val i ↔ t ≤ g.val i) :
    g.extend f s = g.extend f t := by simp_rw [extend, h]

lemma extend_lo (g : Levels) {L : Type*} [CompleteLattice L] (f : Fin g.n → L)
    {t : ℝ} (ht : t ≤ g.lo) : g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp

lemma extend_hi (g : Levels) {L : Type*} [CompleteLattice L] (f : Fin g.n → L)
    {t : ℝ} (ht : g.hi < t) : g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i => iSup_le fun k => (ht.not_ge (k.trans (g.le_hi i))).elim

lemma extend_gap (g : Levels) {L : Type*} [CompleteLattice L] {f : Fin g.n → L}
    (h : Antitone f) (i : Fin g.n) {t : ℝ} (l : g.val i.castSucc < t) (r : t ≤ g.val i.succ) :
    g.extend f t = f i := by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le; intro j; apply iSup_le; intro k
  have ij : i.succ ≤ j := g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j => simpa using h (Fin.succ_le_succ_iff.mp ij)

lemma eventually_left (g : Levels) (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g.val i) with h | h
  · exact eventually_mem_nhdsWithin.mono fun _ k => iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge

lemma iUnion_Ioc (g : Levels) :
    (⋃ i : Fin g.n, Ioc (g.val i.castSucc) (g.val i.succ)) = Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _ => Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h => mem_iUnion.mpr (g.exists_Ioc h.1 h.2)

lemma integral_eq (g : Levels) {f : ℝ → ℝ} {a : Fin g.n → ℝ}
    (h : ∀ (i : Fin g.n), ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ), f t = a i) :
    (∫ t in Ioc g.lo g.hi, f t) = ∑ i, g.jump i * a i := by
  rw [← g.iUnion_Ioc, integral_iUnion_fintype (fun _ => measurableSet_Ioc)]
  · apply Finset.sum_congr rfl; intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _ => a i) _ from fun t ht => h i t ht),
      setIntegral_const, Real.volume_real_Ioc, ← jump, max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h => Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h i t ht).symm)

def flag [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (f : Fin g.n → Obj X) : X :=
  assemble X (g.extend f)

def sample [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) (i : Fin g.n) : Obj X :=
  cut x (g.val i.succ)

def round [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : X :=
  g.flag (g.sample x)

lemma sample_anti [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) :
    Antitone (g.sample x) :=
  fun _ _ h => antitone_cut' x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

lemma cut_flag_eq [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (f : Fin g.n → Obj X) :
    cut (g.flag f) = g.extend f :=
  cut_assemble' <| CutTheory.isFil_bounded (X := X) _ (g.extend_anti f)
    (fun t => tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h => (g.extend_eq f h).symm))
    _ _ (fun _ => g.extend_lo f) (fun _ => g.extend_hi f)

lemma supports_flag [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (f : Fin g.n → Obj X) :
    g.Supports' (g.flag f) := fun _ _ h => by rw [g.cut_flag_eq, g.extend_eq f h]

lemma cut_flag [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels)
    {f : Fin g.n → Obj X} (h : Antitone f) (i : Fin g.n) :
    cut (g.flag f) (g.val i.succ) = f i := by
  rw [g.cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl

lemma supports_round [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) :
    g.Supports' (g.round x) := g.supports_flag _

lemma cut_round [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) (i : Fin g.n) :
    cut (g.round x) (g.val i.succ) = cut x (g.val i.succ) :=
  g.cut_flag (g.sample_anti x) i

namespace Supports'
variable {X : Type 1} [Flags X] {g : Levels} {x y : X}

lemma mono (h : g.Supports' x) {g' : Levels} (h' : range g.val ⊆ range g'.val) :
    g'.Supports' x := by
  intro s t hst; apply h; intro i
  obtain ⟨j, he⟩ := h' (mem_range_self i); rw [← he]; exact hst j

lemma gap (h : g.Supports' x) (i : Fin g.n) {t : ℝ} (l : g.val i.castSucc < t) (r : t ≤ g.val i.succ) :
    cut x t = cut x (g.val i.succ) :=
  h fun _ => ⟨fun k => g.succ_le (l.trans_le k), r.trans⟩

lemma push [FlagTheory.{1}] {Y : Type 1} [Flags Y] {c : ℝ} {f : Obj X → Obj Y}
    (h : g.Supports' x) (p : Push c f) : g.Supports' (Conjectures.Bsd.ShaAvImpossibleV1.push f x : Y) := by
  intro s t hst; rw [push_cut p, push_cut p, h hst]

variable [FlagTheory.{1}]

lemma lo (h : g.Supports' x) {t : ℝ} (ht : t ≤ g.lo) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_le_atBot g.lo).mono fun _ hs =>
      h fun i => iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (CutTheory.tendsto_cut_bot x)

lemma hi (h : g.Supports' x) {t : ℝ} (ht : g.hi < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_gt_atTop g.hi).mono fun _ hs =>
      h fun i => iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
        (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (CutTheory.tendsto_cut_top x)

lemma cap (h : g.Supports' x) : InCap g.lo g.hi x :=
  ⟨anchor_le_iff'.mpr (h.lo le_rfl), le_anchor_iff'.mpr (fun _ => h.hi)⟩

lemma exists_eq (h : g.Supports' x) (t : ℝ) :
    cut x t = ⊥ ∨ ∃ i, t ≤ g.val i ∧ cut x t = cut x (g.val i) := by
  cases t using g.cases with
  | lo k => exact .inr ⟨0, k, (h.lo k).trans (h.lo le_rfl).symm⟩
  | gap i l r => exact .inr ⟨_, r, h.gap i l r⟩
  | hi k => exact .inl (h.hi k)

lemma cases_cut {P : Obj X → Prop} (h : g.Supports' x)
    (top : P ⊤) (bot : P ⊥) (sample : ∀ i : Fin g.n, P (cut x (g.val i.succ))) (t : ℝ) :
    P (cut x t) := by
  cases t using g.cases with
  | lo k => rwa [h.lo k]
  | hi k => rwa [h.hi k]
  | gap i l r => rw [h.gap i l r]; exact sample i

lemma simple (h : g.Supports' x) : Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i, rfl⟩)))

lemma le (hx : g.Supports' x) (hy : g.Supports' y)
    (h : ∀ i : Fin g.n, cut x (g.val i.succ) ≤ cut y (g.val i.succ)) : x ≤ y := by
  apply le_iff_cut.mpr; intro t
  cases t using g.cases with
  | lo k => rw [hx.lo k, hy.lo k]
  | hi k => rw [hx.hi k, hy.hi k]
  | gap i l r => rw [hx.gap i l r, hy.gap i l r]; exact h i

lemma ext (hx : g.Supports' x) (hy : g.Supports' y)
    (h : ∀ i : Fin g.n, cut x (g.val i.succ) = cut y (g.val i.succ)) : x = y :=
  le_antisymm (hx.le hy fun i => (h i).le) (hy.le hx fun i => (h i).ge)

lemma round (h : g.Supports' x) : g.round x = x :=
  (g.supports_round x).ext h (g.cut_round x)

lemma spread_eq (h : g.Supports' x) {f : Obj X → ℝ} (hb : f ⊥ = 0) :
    spread f x = g.lo * f ⊤ + ∑ i, g.jump i * f (cut x (g.val i.succ)) := by
  rw [h.simple.spread_eq hb h.cap]; congr 1
  apply g.integral_eq; intro i t ht; rw [h.gap i ht.1 ht.2]

lemma len_eq (h : g.Supports' x) :
    len x = g.lo * rate X + ∑ i, g.jump i * len (cut x (g.val i.succ)) := by
  rw [← spread_len', h.spread_eq len_bot, ← CutTheory.total_obj (X := X)]; rfl

lemma pair_eq (h : g.Supports' x) (z : X) :
    pair x z = g.lo * len z + ∑ i, g.jump i * pair (ind (cut x (g.val i.succ)) : X) z := by
  have hind : (ind (⊤ : Obj X) : X) = anchor 1 :=
    cut_ext' fun t => by rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith
  have hpa : pair (anchor 1 : X) z = len z := by
    rw [anchor, pair_shift_left, pair_zero_left, one_mul, zero_add]
  have hbot : pair (ind (⊥ : Obj X) : X) z = 0 := by
    have h0 : (ind (⊥ : Obj X) : X) = 0 :=
      cut_ext' fun t => by rw [cut_ind, cut_zero]; split_ifs <;> rfl
    rw [h0, pair_zero_left]
  rw [← spread_pair', h.spread_eq hbot, hind, hpa]

lemma pair_ind_eq (h : g.Supports' x) (a : Obj X) :
    pair x (ind a : X) = g.lo * len a + ∑ i, g.jump i * len (cut x (g.val i.succ) ⊓ a) := by
  simp only [h.pair_eq, len_ind', pair_ind']

lemma d1_eq (hx : g.Supports' x) (hy : g.Supports' y) :
    d1 x y = ∑ i, g.jump i * dist (cut x (g.val i.succ)) (cut y (g.val i.succ)) := by
  rw [← integral_dist_cut', ← g.integral_eq (f := fun t => dist (cut x t) (cut y t))]
  · symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero; intro t ht
    rcases not_and_or.mp ht with l | r
    · rw [hx.lo (not_lt.mp l), hy.lo (not_lt.mp l), dist_self]
    · rw [hx.hi (not_le.mp r), hy.hi (not_le.mp r), dist_self]
  · intro i t ht; rw [hx.gap i ht.1 ht.2, hy.gap i ht.1 ht.2]

end Supports'

lemma exists_range {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ g : Levels, range g.val = S := by
  letI := hs.fintype
  haveI := hn.coe_sort
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n, fun i => e i, e.strictMono⟩, subset_antisymm
    (range_subset_iff.mpr fun i => (e i).property)
    (fun x hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩)⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Levels

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter MeasureTheory
open scoped unitInterval Topology

/-! ## `Layered` and `Lives` -/

section LayeredSec
variable {X : Type 1} [Flags X] [FlagTheory.{1}]

def Layered (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

lemma Layered.le {f g : X → ℝ} (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) : f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1; intro t
  rw [layer, layer, ht]; exact sub_le_sub (h t) le_rfl

lemma Layered.zero : Layered (fun _ : X => (0 : ℝ)) := by
  intro x
  rw [show layer (fun _ => (0 : ℝ)) x = 0 from funext fun _ => by simp [layer]]
  simp

lemma Layered.add {f g : X → ℝ} (hf : Layered f) (hg : Layered g) :
    Layered (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t := by
    funext t; unfold layer; split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

lemma Layered.const_mul {f : X → ℝ} (hf : Layered f) (c : ℝ) :
    Layered (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      fun t => c * layer (fun U => f (ind U)) x t := by
    funext t; unfold layer; split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

lemma Layered.sum {ι : Type*} {s : Finset ι} {g : ι → X → ℝ}
    (h : ∀ i ∈ s, Layered (g i)) : Layered (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Layered.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Layered.pair_left (y : X) : Layered (fun x => pair x y) :=
  fun x => ⟨ScoreTheory.integrable_layer_pair x y, ScoreTheory.integral_layer_pair x y⟩

lemma Layered.pair_right (y : X) : Layered (fun x => pair y x) := by
  simpa only [AR.pair_comm _ y] using Layered.pair_left y

end LayeredSec

/-! ## `SimpleOn`, `Lives`, `Levels` density & approximation -/

lemma simple_finite_score {X : Type 1} [Flags X] [FlagTheory.{1}] {x : X} (hx : Simple x)
    {D : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (xm : x ∈ D) :
    ∃ S : Finset ℝ, ∀ᵐ ω ∂μ, ω x ∈ S := by
  let read (A : Set (Obj X)) :=
    sSup ((fun q : ℚ => (q : ℝ)) '' {q | cut x q ∈ A})
  have ae : ∀ᵐ ω ∂μ, ∀ q : ℚ, ω ∈ seen (cut x q) ↔ q ≤ ω x :=
    ae_all_iff.mpr fun q => (h.seen_cut xm q).mono fun _ hω => hω
  refine ⟨(hx.powerset.image read).toFinset, ?_⟩
  filter_upwards [ae] with ω hω
  rw [Finite.mem_toFinset]
  refine ⟨range (cut x) ∩ {U | ω ∈ seen U}, inter_subset_left, ?_⟩
  have hq (q : ℚ) :
      cut x q ∈ range (cut x) ∩ {U | ω ∈ seen U} ↔ q ≤ ω x :=
    (and_iff_right (mem_range_self _)).trans (hω q)
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨q, h', rfl⟩; exact (hq q).mp h'
    · intro b hb; by_contra! he; obtain ⟨q, h1, h2⟩ := exists_rat_btwn he
      exact h1.not_ge (hb ⟨q, (hq q).mpr h2.le, rfl⟩)
  · obtain ⟨q, h'⟩ := exists_rat_lt (ω x)
    exact ⟨_, q, (hq q).mpr h'.le, rfl⟩

lemma simple_finite_displ {X : Type 1} [Flags X] [FlagTheory.{1}] {x : X} (hx : Simple x) :
    ∃ S : Finset ℝ, ∀ᵐ a ∂displ 0 x, a ∈ S := by
  obtain ⟨D, hD, xm, -⟩ := exists_maxFlat_pair' x x
  obtain ⟨μ, h⟩ := ScoreTheory.scores_scale hD zero_le_one
  obtain ⟨S, hS⟩ := simple_finite_score hx h xm
  have e : μ.map (fun ω => ω x) = displ 0 x := by simpa using h.map_eval xm
  refine ⟨S, ?_⟩
  rw [← e]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable S.measurableSet).mpr hS

lemma supports_of_ae' {X : Type 1} [Flags X] [FlagTheory.{1}] {g : Levels} {x : X}
    (h : ∀ᵐ t ∂displ 0 x, t ∈ range g.val) : g.Supports' x := by
  intro s t hst
  have e : len (cut x s) = len (cut x t) := by
    simp only [← tail_displ']
    apply measureReal_congr
    filter_upwards [h] with r hr
    obtain ⟨i, rfl⟩ := hr
    exact hst i
  rcases le_total s t with k | k
  · exact (eq_of_len_eq (antitone_cut' x k) e.symm).symm
  · exact eq_of_len_eq (antitone_cut' x k) e

lemma simple_levels {X : Type 1} [Flags X] [FlagTheory.{1}] {x : X} (h : Simple x) :
    ∃ g : Levels, g.Supports' x := by
  obtain ⟨S, hs⟩ := simple_finite_displ h
  obtain ⟨g, hg⟩ := Levels.exists_range (S.finite_toSet.insert 0) (insert_nonempty ..)
  exact ⟨g, supports_of_ae' (by rw [hg]; exact hs.mono fun _ => Or.inr)⟩

lemma exists_common_levels' {X : Type 1} [Flags X] [FlagTheory.{1}]
    {ι : Type*} [Finite ι] {x : ι → X} (h : ∀ i, Simple (x i)) :
    ∃ g : Levels, ∀ i, g.Supports' (x i) := by
  choose f hf using fun i => simple_levels (h i)
  obtain ⟨g, hg⟩ := Levels.exists_range
    ((finite_iUnion fun i => finite_range (f i).val).insert 0) (insert_nonempty ..)
  exact ⟨g, fun i => (hf i).mono (by
    rw [hg]
    exact (subset_iUnion (fun j => range (f j).val) i).trans (subset_insert ..))⟩

end Conjectures.Bsd.PriceFixed

end
end P04LevelsCore

section P05cDensityAndMoves

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

`SimpleOn`, `Lives`, `Levels` density/approximation, and grid `Move`/`History`
builders over `ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`),
adapted from `OAI/NumberTheory/ShaFiniteness/{Flags/{Lives,LevelsApprox,LevelsTopology,Coalesce,Convex,SimpleDensity},Ops/Moves}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter MeasureTheory
open scoped unitInterval Topology

/-! ## `Lives` helpers -/

section LivesSec
variable {X : Type 1} [Flags X] [FlagTheory.{1}] {D : CompleteSublattice (Obj X)} {x y : X}

lemma lives_zero' (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t; rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma lives_shift' (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := fun t => by
  rw [cut_shift]; exact hx _

lemma lives_dil' (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero' D
  · intro t; rw [cut_dil h]; exact hx _

lemma lives_inf' (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := fun t => by
  rw [cut_inf']; exact D.infClosed' (hx t) (hy t)

lemma lives_sup' (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := fun t => by
  rw [cut_sup']; exact D.supClosed' (hx t) (hy t)

lemma lives_closed' (D : CompleteSublattice (Obj X)) (hD : IsClosed (D : Set (Obj X))) :
    IsClosed {x : X | Lives D x} := by
  apply isClosed_of_closure_subset
  intro x hx t
  let S : Set ℝ := {s | ContinuousAt (cut x) s}
  have hS_mem : ∀ s ∈ S, cut x s ∈ D := by
    intro s hs
    have hc : ContinuousAt (fun y : X => cut y s) x :=
      ContinuousAt.comp (g := fun p : X × ℝ => cut p.1 p.2) (f := fun y : X => (y, s))
        (CutTheory.continuousAt_cut hs) (continuousAt_id.prodMk continuousAt_const)
    exact closure_minimal (s := (fun y : X => cut y s) '' {y | Lives D y}) (t := (D : Set (Obj X)))
      (by rintro _ ⟨y, hy, rfl⟩; exact hy s) hD (mem_closure_image (f := fun y : X => cut y s) hc hx)
  have hne : ∀ s < t, ∃ u ∈ Ioo s t, u ∈ S := fun s hs => by
    have hcnt : (Ioo s t \ S).Countable :=
      (CutTheory.countable_cut x).mono (fun _ hu => hu.2)
    have hunc : ¬ (Ioo s t).Countable := fun h => by
      have hz : volume (Ioo s t) = 0 := h.measure_zero volume
      rw [Real.volume_Ioo] at hz
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne' hz
    by_contra! hall
    exact hunc (Set.Countable.mono (s₁ := Ioo s t) (s₂ := Ioo s t \ S)
      (fun u hu => ⟨hu, hall u hu⟩) hcnt)
  choose u hu hcu using fun n : ℕ =>
    hne (t - 1 / (n + 1 : ℝ)) (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
  have hut : Tendsto u atTop (𝓝[≤] t) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [one_div] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (fun n => (hu n).1.le) (fun n => (hu n).2.le),
     .of_forall fun n => (hu n).2.le⟩
  exact hD.mem_of_tendsto (((isFil_cut x).left t).tendsto.comp hut)
    (.of_forall fun n => hS_mem (u n) (hcu n))

end LivesSec

/-! ## `SimpleOn'` & `Levels` approximation / continuity -/

structure SimpleOn' {X : Type 1} [Flags X] (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

lemma Simple.on_univ' {X : Type 1} [Flags X] {x : X} (hx : Simple x) :
    SimpleOn' univ x := ⟨hx, fun _ => trivial⟩

lemma SimpleOn'.shift {X : Type 1} [Flags X] {D : Set (Obj X)} {x : X}
    (hx : SimpleOn' D x) (s : ℝ) : SimpleOn' D (shift x s) :=
  ⟨hx.simple.shift s, fun t => by rw [cut_shift]; exact hx.mem _⟩

lemma SimpleOn'.dil {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Set (Obj X)} {x : X}
    (hx : SimpleOn' D x) (s : ℝ) : SimpleOn' D (dil s x) := by
  refine ⟨hx.simple.dil s, fun t => ?_⟩
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, cut_zero]; split
    · obtain ⟨u, hu⟩ := hx.simple.top_mem; exact hu ▸ hx.mem u
    · obtain ⟨u, hu⟩ := hx.simple.bot_mem; exact hu ▸ hx.mem u
  · rw [cut_dil h]; exact hx.mem _

lemma SimpleOn'.inf {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Set (Obj X)} {x y : X}
    (hx : SimpleOn' D x) (hy : SimpleOn' D y) (hD : IsSublattice D) :
    SimpleOn' D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by rw [cut_inf']; exact hD.2 (hx.mem _) (hy.mem _)⟩

lemma SimpleOn'.sup {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Set (Obj X)} {x y : X}
    (hx : SimpleOn' D x) (hy : SimpleOn' D y) (hD : IsSublattice D) :
    SimpleOn' D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by rw [cut_sup']; exact hD.1 (hx.mem _) (hy.mem _)⟩

end Conjectures.Bsd.PriceFixed

namespace Conjectures.Bsd.ShaAvImpossibleV1.Levels

open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set Filter MeasureTheory
open scoped unitInterval Topology

def mesh (g : Levels) : ℝ := sSup (insert 0 (range g.jump))

lemma mesh_nonneg (g : Levels) : 0 ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)

lemma jump_le (g : Levels) (i : Fin g.n) : g.jump i ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))

lemma mesh_le (g : Levels) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, g.jump i ≤ r) : g.mesh ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact hr
  · exact h i

def uniform (n : ℕ) (a d : ℝ) (hd : 0 < d) : Levels where
  n := n
  val i := a + i.val * d
  strictMono := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a

lemma exists_fine {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε := by
  rcases h.eq_or_lt with rfl | hab
  · let g := uniform 0 a ε he
    refine ⟨g, by simp [g, lo, uniform], by simp [g, Levels.hi, uniform], ?_⟩
    exact g.mesh_le he.le (fun i => Fin.elim0 i)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have ha : 0 < b - a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b - a) / n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hj : ∀ i, g.jump i = d := fun i => by
    change (a + (i.succ.val : ℝ) * d) - (a + (i.castSucc.val : ℝ) * d) = d
    have hsub : (i.succ.val : ℝ) = (i.castSucc.val : ℝ) + 1 := by simp
    rw [hsub]; ring
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun i => (hj i).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, by simp [g, lo, uniform], ?_, hm.trans hme.le⟩
  change a + (n : ℝ) * ((b - a) / n) = b
  field_simp; ring

private def approxSpec (n : ℕ) :=
  exists_fine (a := -(n : ℝ)) (b := n) (ε := 1 / (n + 1 : ℝ))
    ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)

def approx (n : ℕ) : Levels := (approxSpec n).choose

lemma approx_lo (n : ℕ) : (approx n).lo = -n := (approxSpec n).choose_spec.1

lemma approx_hi (n : ℕ) : (approx n).hi = n := (approxSpec n).choose_spec.2.1

lemma approx_mesh (n : ℕ) : (approx n).mesh ≤ 1 / (n + 1 : ℝ) := (approxSpec n).choose_spec.2.2

lemma tendsto_approx_mesh : Tendsto (fun n => (approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

section RoundSec
variable {X : Type 1} [Flags X] [FlagTheory.{1}]

lemma round_clip (g : Levels) (x : X) : g.round (clip x g.lo g.hi) = g.round x := by
  apply (g.supports_round _).ext (g.supports_round _); intro i
  rw [g.cut_round, g.cut_round, CutTheory.cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))), ite_eq_left (g.le_hi _)]

lemma round_le (g : Levels) {x : X} (h : anchor g.lo ≤ x) : g.round x ≤ x := by
  apply le_iff_cut.mpr; intro t
  cases t using g.cases with
  | lo k => rw [anchor_le_iff'.mp ((anchor_mono k).trans h)]; exact le_top
  | hi k => rw [(g.supports_round x).hi k]; exact bot_le
  | gap i l r => rw [(g.supports_round x).gap i l r, g.cut_round]; exact antitone_cut' x r

lemma le_shift_round (g : Levels) {x : X} (h : x ≤ anchor g.hi) :
    x ≤ shift (g.round x) g.mesh := by
  apply le_iff_cut.mpr; intro t
  rw [cut_shift]
  obtain ⟨t, rfl⟩ := (Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  cases t using g.cases with
  | lo k => rw [(g.supports_round x).lo k]; exact le_top
  | hi k =>
    rw [le_anchor_iff'.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, g.cut_round]
    apply antitone_cut'
    have h1 := g.jump_le i; unfold jump at h1; linarith

lemma dist_round (g : Levels) {x : X} (h : InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X) * g.mesh := by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm, dist_to_shift, abs_of_nonneg g.mesh_nonneg]

lemma dist_round_clip (g : Levels) (x : X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X) * g.mesh := by
  have hc : InCap g.lo g.hi (clip x g.lo g.hi) :=
    ⟨anchor_le_iff'.mpr (by rw [CutTheory.cut_clip, ite_eq_left le_rfl]),
     le_anchor_iff'.mpr (fun t ht => by
       rw [CutTheory.cut_clip, ite_eq_right (not_le.mpr (g.lo_le_hi.trans_lt ht)),
         ite_eq_right (not_le.mpr ht)])⟩
  simpa only [g.round_clip] using g.dist_round hc

lemma tendsto_round_approx (x : X) : Tendsto (fun n => (approx n).round x) atTop (𝓝 x) := by
  have hclip : Tendsto (fun n => clip x (approx n).lo (approx n).hi) atTop (𝓝 x) := by
    simp only [approx_lo, approx_hi]
    exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop
  apply hclip.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using tendsto_approx_mesh.const_mul (√(rate X))

lemma tendsto_of_samples {ι : Type*} {l : Filter ι} (g : Levels) {x : X} {u : ι → X}
    (hx : g.Supports' x) (hu : ∀ᶠ i in l, g.Supports' (u i))
    (h : ∀ j : Fin g.n,
      Tendsto (fun i => cut (u i) (g.val j.succ)) l (𝓝 (cut x (g.val j.succ)))) :
    Tendsto u l (𝓝 x) := by
  have hd : Tendsto (fun i => d1 (u i) x) l (𝓝 0) := by
    have k := tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (g.jump j)
    simp only [mul_zero, Finset.sum_const_zero] at k
    exact k.congr' (hu.mono fun _ hi => (hi.d1_eq hx).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  have k := (hd.const_mul (g.hi - g.lo)).sqrt
  rw [mul_zero, Real.sqrt_zero] at k
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hu.mono fun _ hi => Real.le_sqrt_of_sq_le (dist_sq_cap hi.cap hx.cap)) k

lemma continuous_flag (g : Levels) : Continuous (g.flag : (Fin g.n → Obj X) → X) := by
  apply continuous_iff_continuousAt.mpr; intro a
  refine g.tendsto_of_samples (g.supports_flag a) (.of_forall g.supports_flag) fun j => ?_
  have hc : Continuous fun b : Fin g.n → Obj X => cut (g.flag b : X) (g.val j.succ) := by
    simp_rw [g.cut_flag_eq, extend, ← Finset.sup_univ_eq_iSup]
    apply Continuous.finset_sup_apply; intro i _
    by_cases h : g.val j.succ ≤ g.val i
    · simp only [h, iSup_pos]
      cases i using Fin.cases <;> simp [continuous_apply, continuous_const]
    · simp [h, continuous_const]
  exact hc.tendsto a

end RoundSec

/-! ## Grid moves (`Ops/Moves.lean`) -/

section MovesSec
open Conjectures.Bsd.ShaAvArenaV2
variable {K : Type} [Field K] (g : Levels) {p : Nat.Primes} {L M : Type*}
variable (f : VPlace K p → Fin g.n → L)

def step (v : VPlace K p) (i : Fin g.n) : Move K L where
  v := ⟨p, v⟩
  d := g.jump i
  nonneg := (g.jump_pos i).le
  X := f v i

lemma step_v (v i) : (g.step f v i).v = ⟨p, v⟩ := rfl
lemma step_d (v i) : (g.step f v i).d = g.jump i := rfl
lemma step_X (v i) : (g.step f v i).X = f v i := rfl

variable [NumberField K]

def burst (i : Fin g.n) : History K L :=
  Finset.univ.toList.map fun v => g.step f v i

lemma mem_burst {m i} : m ∈ g.burst f i ↔ ∃ v, m = g.step f v i := by
  simp [burst, eq_comm]

def rush (j : Fin (g.n + 1)) : History K L :=
  (((List.ofFn (g.burst f)).take j.val).reverse).flatten

lemma rush_zero : g.rush f 0 = [] := by simp [rush]

lemma rush_succ (i : Fin g.n) :
    g.rush f i.succ = g.burst f i ++ g.rush f i.castSucc := by
  simp [rush, List.take_succ_eq_append_getElem
    (show i.val < (List.ofFn (g.burst f)).length from by simp)]

def rounds : History K L := g.rush f (.last _)

lemma rounds_eq : g.rounds f = (List.ofFn (g.burst f)).reverse.flatten := by
  rw [rounds, rush, List.take_of_length_le (by simp)]

lemma mem_rounds {m} : m ∈ g.rounds f ↔ ∃ v i, m = g.step f v i := by
  rw [rounds_eq, exists_comm]; simp [mem_burst]

lemma on_rounds (P : L → Prop) : (g.rounds f).On P ↔ ∀ v i, P (f v i) := by
  constructor
  · intro h v i; exact h _ ((g.mem_rounds f).mpr ⟨v, i, rfl⟩)
  · intro h m hm; obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm; exact h v i

lemma rounds_at : (g.rounds f).At (fun w => w.1 = p) := by
  intro m hm; obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm; rfl

lemma instCut_rounds (a : L → M) :
    (g.rounds f).instCut a = g.rounds (fun v i => a (f v i)) := by
  rw [rounds_eq, rounds_eq]
  simp only [History.instCut, List.map_flatten, List.map_reverse, List.map_ofFn, burst,
    Function.comp_def, List.map_map]
  rfl

lemma burst_split (i : Fin g.n) (v : VPlace K p) :
    ∃ A B : History K L,
      g.burst f i = A ++ g.step f v i :: B ∧
      A.At (· ≠ ⟨p, v⟩) ∧ B.At (· ≠ ⟨p, v⟩) := by
  let h := fun w => g.step f w i
  have skips (l : List (VPlace K p)) (hl : v ∉ l) :
      History.At (· ≠ ⟨p, v⟩) (l.map h) := by
    intro m hm; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    intro e
    have hwv : w = v := by simpa [h, step_v] using e
    exact hl (hwv ▸ hw)
  obtain ⟨l, r, e⟩ := List.append_of_mem (show v ∈ Finset.univ.toList by simp)
  have nd := Finset.nodup_toList (Finset.univ : Finset (VPlace K p))
  rw [e, List.nodup_append, List.nodup_cons] at nd
  refine ⟨l.map h, r.map h, ?_,
    skips _ (fun hl => nd.2.2 v hl v List.mem_cons_self rfl), skips _ nd.2.1.1⟩
  rw [burst, e, List.map_append, List.map_cons]

def moves [FlagTheory.{1}] {X : Type 1} [Flags X] (Q : VPlace K p → X) : History K (Obj X) :=
  g.rounds (fun v => g.sample (Q v))

lemma on_moves [FlagTheory.{1}] {X : Type 1} [Flags X] (Q : VPlace K p → X) (P : Obj X → Prop) :
    (g.moves Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g.val i.succ)) :=
  g.on_rounds _ P

lemma moves_at [FlagTheory.{1}] {X : Type 1} [Flags X] (Q : VPlace K p → X) :
    (g.moves Q).At (fun w => w.1 = p) :=
  g.rounds_at _

lemma instCut_moves [FlagTheory.{1}] {X : Type 1} [Flags X] (Q : VPlace K p → X) (a : Obj X → M) :
    (g.moves Q).instCut a = g.rounds (fun v i => a (cut (Q v) (g.val i.succ))) :=
  g.instCut_rounds _ a

end MovesSec

end Conjectures.Bsd.ShaAvImpossibleV1.Levels

end
end P05cDensityAndMoves
