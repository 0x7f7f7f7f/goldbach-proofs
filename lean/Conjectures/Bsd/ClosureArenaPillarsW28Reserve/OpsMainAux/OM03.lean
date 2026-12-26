import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM02
import Conjectures.Bsd.ShaAvImpossibleV2Tensorization
import Conjectures.Bsd.ShaAvImpossibleV2Tensorization.Geometry

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM03: concatenation of OpsGainsAndClamp, OpsSupportAndPaving, TestsAndEnergy. -/

/-! ### Begin original module OpsGainsAndClamp -/
section

/-!
`ShaOpsV2MainAux.OpsGainsAndClamp`:
Ports `OAI/NumberTheory/ShaFiniteness/Ops/{Gains,Compose,Clamp}.lean`,
plus the minimal `SimpleOn` / `IsBasisLattice` / `Heater.{heat_zero,heat_shift,heat_mono,heat_cadd}`
lemmas needed for `OpsSupportAndPaving`, `OpsSilentAndTurn`, `OpsSpinAndGrading`, and `OpsRechargeAndMain`.
Uses verbatim `SupportsExact` (`LevelsC.StrongSupports`) from `p653`!

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. `Simple`, `SimpleOn`, and `IsBasisLattice` (over `ShaAvImpossibleV1.AR`) -/

section SimpleSec

variable [FlagTheory.{1}]

/-- Verbatim `Simple`: supported on some finite `Levels` grid under `SupportsExact`. -/
def SimpleE {X : Type 1} [Flags X] (x : X) : Prop :=
  ∃ g : Levels, SupportsExact g x

/-- Verbatim `SimpleOn`: `SimpleE` with all cuts in `D`. -/
structure SimpleOnE {X : Type 1} [Flags X] (D : Set (Obj X)) (x : X) : Prop where
  simple : SimpleE x
  mem : ∀ t : ℝ, cut x t ∈ D

structure IsSublatE {L : Type*} [Lattice L] (D : Set L) : Prop where
  supClosed : ∀ ⦃a b⦄, a ∈ D → b ∈ D → a ⊔ b ∈ D
  infClosed : ∀ ⦃a b⦄, a ∈ D → b ∈ D → a ⊓ b ∈ D

structure IsBasisLatE {L : Type*} [CompleteLattice L] (D : Set L) : Prop extends IsSublatE D where
  top_mem : (⊤ : L) ∈ D
  bot_mem : (⊥ : L) ∈ D

theorem supportsExact_iff_strong {X : Type 1} [Flags X] {g : Levels} {x : X} :
    SupportsExact g x ↔ LevelsC.StrongSupports g x := Iff.rfl

theorem exists_common_levelsE {ι : Type*} [Finite ι] {X : Type 1} [Flags X]
    {Q : ι → X} (h : ∀ i, SimpleE (Q i)) :
    ∃ g : Levels, ∀ i, SupportsExact g (Q i) := by
  classical
  cases nonempty_fintype ι
  let s : Finset ι := Finset.univ
  have hsub : ∀ t : Finset ι, ∃ g : Levels, ∀ i ∈ t, SupportsExact g (Q i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨LevelsC.uniform 0 0 1 one_pos, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | insert a t _ ih =>
      obtain ⟨g1, hg1⟩ := h a
      obtain ⟨g2, hg2⟩ := ih
      obtain ⟨g, h1, h2⟩ := LevelsC.exists_common_refinement g1 g2
      refine ⟨g, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | ht
      · exact LevelsC.StrongSupports.mono hg1 h1
      · exact LevelsC.StrongSupports.mono (hg2 i ht) h2
  obtain ⟨g, hg⟩ := hsub s
  exact ⟨g, fun i => hg i (Finset.mem_univ i)⟩

theorem supportsExact_le_iff {X : Type 1} [Flags X] {g : Levels} {x y : X}
    (hx : SupportsExact g x) (hy : SupportsExact g y) :
    x ≤ y ↔ ∀ i : Fin g.n, cut x (g.val i.succ) ≤ cut y (g.val i.succ) := by
  constructor
  · intro h i; exact (le_iff_cut.mp h) (g.val i.succ)
  · intro h
    apply le_iff_cut.mpr
    intro t
    cases t using LevelsC.cases_grid g with
    | hlo ht => rw [LevelsC.StrongSupports.lo_eq hx ht, LevelsC.StrongSupports.lo_eq hy ht]
    | hhi ht => rw [LevelsC.StrongSupports.hi_eq hx ht, LevelsC.StrongSupports.hi_eq hy ht]
    | hgap i hl hr =>
      rw [LevelsC.StrongSupports.gap hx i hl hr, LevelsC.StrongSupports.gap hy i hl hr]
      exact h i

theorem supportsExact_zero_E {X : Type 1} [Flags X] : SimpleE (0 : X) :=
  ⟨LevelsC.uniform 0 0 1 one_pos, LevelsC.strongSupports_zero ⟨0, by simp [LevelsC.uniform]⟩⟩

theorem supportsExact_shift_E {X : Type 1} [Flags X] {g : Levels} {x : X}
    (hx : SupportsExact g x) (a : ℝ) : SupportsExact (LevelsC.translated g a) (shift x a) :=
  LevelsC.StrongSupports.translated hx a

theorem simpleE_shift {X : Type 1} [Flags X] {x : X} (hx : SimpleE x) (a : ℝ) :
    SimpleE (shift x a) :=
  let ⟨g, hg⟩ := hx; ⟨LevelsC.translated g a, supportsExact_shift_E hg a⟩

theorem supportsExact_exists_eq {X : Type 1} [Flags X] {g : Levels} {x : X}
    (p : SupportsExact g x) (t : ℝ) :
    cut x t = ⊥ ∨ ∃ i : Fin (g.n + 1), t ≤ g.val i ∧ cut x t = cut x (g.val i) := by
  cases t using LevelsC.cases_grid g with
  | hlo ht =>
    exact .inr ⟨0, ht, (LevelsC.StrongSupports.lo_eq p ht).trans
      (LevelsC.StrongSupports.lo_eq p le_rfl).symm⟩
  | hhi ht => exact .inl (LevelsC.StrongSupports.hi_eq p ht)
  | hgap i hl hr => exact .inr ⟨i.succ, hr, LevelsC.StrongSupports.gap p i hl hr⟩

theorem supportsExact_rec_cut_cadd {X : Type 1} [Flags X] {g : Levels} {x : X}
    (p : SupportsExact g x) (y : X) (t : ℝ) (P : Obj X → Prop)
    (hbase : ∀ s : ℝ, P (cut x s ⊓ cut y (t - s)))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b))
    (hbot : P ⊥)
    (hcut : cut (cadd x y) t = ⨆ i : Fin g.n, cut x (g.val i.succ) ⊓ cut y (t - g.val i.succ)) :
    P (cut (cadd x y) t) := by
  rw [hcut]
  have hfin : ∀ F : Finset (Fin g.n),
      P (F.sup fun i => cut x (g.val i.succ) ⊓ cut y (t - g.val i.succ)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using hbot
    | insert i F _ ih =>
      rw [Finset.sup_insert]
      exact hsup _ _ (hbase (g.val i.succ)) ih
  simpa [Finset.sup_eq_iSup] using hfin Finset.univ

theorem supportsExact_pair_ind_eq {X : Type 1} [Flags X] {g : Levels} {x : X}
    (hx : SupportsExact g x) (U : Obj X) :
    pair x (ind U) = LevelsC.lo g * AR.len U +
      ∑ i : Fin g.n, LevelsC.jump g i * AR.len (cut x (g.val i.succ) ⊓ U) :=
  LevelsC.StrongSupports.pair_ind_eq hx U

theorem supportsExact_len_eq {X : Type 1} [Flags X] {g : Levels} {x : X}
    (hx : SupportsExact g x) :
    AR.len x = LevelsC.lo g * rate X +
      ∑ i : Fin g.n, LevelsC.jump g i * AR.len (cut x (g.val i.succ)) :=
  LevelsC.StrongSupports.len_eq hx

theorem push_mono {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {f : L → M}
    (hp : Push c f) : Monotone f := by
  intro U V h
  have hg : gap (f U) (f V) ≤ 0 :=
    (hp.gap_le U V).trans (by rw [gap_of_le h, mul_zero])
  exact le_of_gap hg

theorem push_dist_le {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {f : L → M}
    (hp : Push c f) (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (hp.gap_le U V) (hp.gap_le V U)

theorem push_len_le {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {f : L → M}
    (hp : Push c f) (U : L) : AR.len (f U) ≤ c * AR.len U := by
  have h := hp.gap_le U ⊥
  rw [hp.bot, gap_of_ge bot_le, gap_of_ge bot_le, len_bot, len_bot, sub_zero, sub_zero] at h
  exact h

theorem cut_push_of_push {X Y : Type 1} [Flags X] [Flags Y]
    {c : ℝ} {f : Obj X → Obj Y} (hp : Push c f) (x : X) (t : ℝ) :
    cut (push f x) t = f (cut x t) := by
  have hcont : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨c, hp.nonneg⟩) (push_dist_le hp)).continuous
  have hfil : IsFil (fun s => f (cut x s)) := by
    refine ⟨(push_mono hp).comp_antitone (isFil_cut x).anti,
      fun s => (hcont.tendsto _).comp ((isFil_cut x).left s), ?_⟩
    have hsm : StronglyMeasurable (fun s => (1 + |s|) * tailLen (fun u => f (cut x u)) s) := by
      refine (continuous_const.add continuous_abs).stronglyMeasurable.mul ?_
      have hmeas_cut : StronglyMeasurable (fun s => AR.len (f (cut x s))) :=
        AR.continuous_len.comp_stronglyMeasurable (hcont.comp_stronglyMeasurable (CutTheory.measurable_cut x))
      change StronglyMeasurable (fun s => AR.len (f (cut x s)) - if s ≤ 0 then total (Obj Y) else 0)
      exact hmeas_cut.sub (StronglyMeasurable.ite (measurableSet_Iic (a := (0 : ℝ)))
        stronglyMeasurable_const stronglyMeasurable_const)
    refine ((isFil_cut x).tail.norm.const_mul c).mono' hsm.aestronglyMeasurable (.of_forall fun s => ?_)
    have hnn_w : 0 ≤ 1 + |s| := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_w,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_w]
    have htail_le : |tailLen (fun u => f (cut x u)) s| ≤ c * |tailLen (cut x) s| := by
      unfold tailLen
      split_ifs
      · have hle1 : AR.len (f (cut x s)) ≤ total (Obj Y) := len_le_total _
        have hle2 : AR.len (cut x s) ≤ total (Obj X) := len_le_total _
        rw [abs_of_nonpos (sub_nonpos.mpr hle1), abs_of_nonpos (sub_nonpos.mpr hle2), neg_sub, neg_sub]
        have h1 := hp.gap_le ⊤ (cut x s)
        rw [hp.top, gap_of_ge le_top, gap_of_ge le_top] at h1
        exact h1
      · rw [sub_zero, sub_zero, abs_of_nonneg (len_nonneg _), abs_of_nonneg (len_nonneg _)]
        exact push_len_le hp (cut x s)
    calc (1 + |s|) * |tailLen (fun u => f (cut x u)) s|
        ≤ (1 + |s|) * (c * |tailLen (cut x) s|) := mul_le_mul_of_nonneg_left htail_le hnn_w
      _ = c * ((1 + |s|) * |tailLen (cut x) s|) := by ring
  exact congrFun (cut_assemble_aux hfil) t

theorem supportsExact_push {X Y : Type 1} [Flags X] [Flags Y]
    {g : Levels} {x : X} {c : ℝ} {f : Obj X → Obj Y}
    (h : SupportsExact g x) (hp : Push c f) :
    SupportsExact g (push f x) := by
  intro s t hst
  rw [cut_push_of_push hp, cut_push_of_push hp, h hst]

theorem supportsExact_inf {X : Type 1} [Flags X] {g : Levels} {x y : X}
    (hx : SupportsExact g x) (hy : SupportsExact g y) : SupportsExact g (x ⊓ y) :=
  LevelsC.StrongSupports.inf hx hy

theorem supportsExact_sup {X : Type 1} [Flags X] {g : Levels} {x y : X}
    (hx : SupportsExact g x) (hy : SupportsExact g y) : SupportsExact g (x ⊔ y) :=
  LevelsC.StrongSupports.sup hx hy

end SimpleSec

/-! ## 2. Extra `Heater` Lemmas (`heat_zero`, `heat_shift`, `heat_mono`, `heat_cadd`) -/

section HeaterExtra

variable [FlagTheory.{1}] {X : Type 1} [Flags X] {H : Stage} {M : H.Motion} {T : Tower M}
  (r : Heater X T)

theorem Heater.heat_shift {x : X} (hx : SimpleE x) (s : ℝ) (L : T.Lat) :
    r.heat (shift x s) L = (r.heat x L).down (-s) := by
  obtain ⟨g, hg⟩ := hx
  have hg' : SupportsExact (LevelsC.translated g s) (shift x s) :=
    supportsExact_shift_E hg s
  have hrun : ∀ i : Fin (g.n + 1),
      r.run (LevelsC.translated g s) (shift x s) L i = r.run g x L i := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h1 : r.run (LevelsC.translated g s) (shift x s) L i.succ =
          subMove (r.red (cut (shift x s) ((LevelsC.translated g s).val i.succ)))
            (LevelsC.jump (LevelsC.translated g s) i)
            (r.run (LevelsC.translated g s) (shift x s) L i.castSucc) :=
        Heater.run_succ r (LevelsC.translated g s) (shift x s) L i
      rw [h1, Heater.run_succ, ih]
      have hcut : cut (shift x s) ((LevelsC.translated g s).val i.succ) = cut x (g.val i.succ) := by
        simp [cut_shift, LevelsC.translated]
      have hjump : LevelsC.jump (LevelsC.translated g s) i = LevelsC.jump g i := by
        simp [LevelsC.jump, LevelsC.translated]
      rw [hcut, hjump]
  have he1 := r.run_eq hg L
  have he2 := r.run_eq hg' L
  have hlast : r.run (LevelsC.translated g s) (shift x s) L (Fin.last (LevelsC.translated g s).n) =
      r.run g x L (Fin.last g.n) := hrun (Fin.last g.n)
  rw [hlast] at he2
  have heq : (r.heat (shift x s) L).down (LevelsC.hi (LevelsC.translated g s)) =
      (r.heat x L).down (LevelsC.hi g) := he2.symm.trans he1
  have hhi : LevelsC.hi (LevelsC.translated g s) = LevelsC.hi g + s := rfl
  rw [hhi] at heq
  have hfin := congrArg (fun K : T.Lat => K.down (-(LevelsC.hi g + s))) heq
  rw [Tower.Lat.down_down, Tower.Lat.down_down, add_neg_cancel, Tower.Lat.down_zero] at hfin
  rw [hfin]
  congr 1; ring

theorem Heater.heat_zero (L : T.Lat) : r.heat 0 L = L := by
  let g := LevelsC.uniform 0 0 1 one_pos
  have hg : SupportsExact g (0 : X) := LevelsC.strongSupports_zero ⟨0, by simp [g, LevelsC.uniform]⟩
  have he := r.run_eq hg L
  simp only [g, LevelsC.uniform, LevelsC.hi, Nat.cast_zero, Fin.val_zero, zero_mul, add_zero,
    Fin.last_zero, Heater.run_zero, Tower.Lat.down_zero] at he
  exact he.symm

theorem Heater.heat_mono {x y : X} (hx : SimpleE x) (hy : SimpleE y)
    (hxy : x ≤ y) {L K : T.Lat} (hlk : L ≤ K) :
    r.heat x L ≤ r.heat y K := by
  obtain ⟨gx, hgx⟩ := hx
  obtain ⟨gy, hgy⟩ := hy
  have h1 := (r.heat_le hgy K (r.heat y K)).mp le_rfl
  exact (r.heat_le hgx L (r.heat y K)).mpr fun t =>
    le_trans (inf_le_inf (Tower.Lat.sg_le_sg.mpr hlk)
      (Tower.Sub.sg_le_sg.mpr (r.mono (le_iff_cut.mp hxy t)))) (h1 t)

theorem Heater.heat_down_simple {x : X} (hx : SimpleE x) (L : T.Lat) (s : ℝ) :
    r.heat x (L.down s) = (r.heat x L).down s :=
  let ⟨_, hg⟩ := hx; r.heat_down hg L s

theorem Heater.le_idx_simple {x : X} (hx : SimpleE x) (L : T.Lat) (a : Obj X) :
    pair x (ind a) ≤ (r.red a).idx (r.heat x L) L :=
  let ⟨_, hg⟩ := hx; r.le_idx hg L a

theorem Heater.idx_heat_simple {x : X} (hx : SimpleE x) (L : T.Lat) :
    (r.heat x L).idx L = AR.len x :=
  let ⟨_, hg⟩ := hx; r.idx_heat hg L

end HeaterExtra

/-! ## 3. `Gains`, `Compose`, `Clamp` over `FoldedSqFull` & `p653` -/

section GainsClamp

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : FoldedSqFull D)

def sqHeater (v : AllVPlace D.K) : Heater (FoldedSqFull.State S) (S.tape.vert v) where
  red X := S.tape.red v (X : FoldedSqFull.states S).val
  mono X Y h := S.tape_valid.red_mono v (S.tie.adm (sq_good_of_mem S X)) (S.tie.adm (sq_good_of_mem S Y)) h
  rank X := S.tape_valid.rank_red v (S.tie.adm (sq_good_of_mem S X))
  top := tape_red_top S.tape S.tape_valid v
  bot := tape_red_bot S.tape S.tape_valid v

variable {p : Nat.Primes} {g : Levels}
variable {Q R : VPlace D.K p → FoldedSqFull.State S}

theorem lat_charges_eq (h : ∀ v, SupportsExact g (Q v)) (B : S.tape.Hist) (v : VPlace D.K p) :
    S.tape.lat (charges S g Q ++ B) ⟨p, v⟩ =
      ((sqHeater S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)).down g.hi := by
  unfold charges
  rw [instCut_levelsRounds_eq]
  change S.tape.lat (levelsRounds g (fun v i => (cut (Q v) (g.val i.succ)).val) ++ B) ⟨p, v⟩ =
    ((sqHeater S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)).down (LevelsC.hi g)
  rw [← (sqHeater S ⟨p, v⟩).run_eq (h v),
    ← levelsRush_last g (fun v i => (cut (Q v) (g.val i.succ)).val)]
  generalize Fin.last g.n = i
  induction i using Fin.induction with
  | zero => rw [levelsRush_zero, List.nil_append, Heater.run_zero]
  | succ i ih =>
    rw [levelsRush_succ, List.append_assoc, tape_lat_burst, ih, Heater.run_succ]
    rfl

theorem lat_charges_else (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S)
    (B : S.tape.Hist) {v : AllVPlace D.K} (hv : v.1 ≠ p) :
    S.tape.lat (charges S g Q ++ B) v = S.tape.lat B v :=
  tape_lat_append S.tape (charges S g Q) B v fun m hm he => by
    unfold charges History.instCut levelsRounds levelsBurst at hm
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    rcases List.mem_flatten.mp hm' with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hml with ⟨w, _, rfl⟩
    exact hv (he ▸ rfl)

def sqRise (Q : VPlace D.K p → FoldedSqFull.State S) (B : S.tape.Hist) (X : S.tape.Cut)
    (v : VPlace D.K p) : ℝ :=
  (S.tape.red ⟨p, v⟩ X).idx
    ((sqHeater S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)) (S.tape.lat B ⟨p, v⟩)

def sqGain (Q : VPlace D.K p → FoldedSqFull.State S) (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  ∑ v, VPlaceWeight v * sqRise S Q B X v

def sqBid (Q : VPlace D.K p → FoldedSqFull.State S) (X : S.tape.Cut) : ℝ :=
  S.tape.deg [] X + sqGain S Q [] X

def sqPay (Q : VPlace D.K p → FoldedSqFull.State S) (x : FoldedSqFull.State S) : ℝ :=
  ∑ v, VPlaceWeight v * pair (Q v) x

theorem continuous_sqPay :
    Continuous (fun x : (VPlace D.K p → FoldedSqFull.State S) × FoldedSqFull.State S =>
      sqPay S x.1 x.2) := by
  unfold sqPay pair size
  fun_prop

private theorem idx_dip {X : S.tape.Cut} (hX : S.tape.Adm X) (v : AllVPlace D.K)
    (K L : (S.tape.vert v).Lat) (s : ℝ) :
    (S.tape.red v X).idx (K.down s) L =
      (S.tape.red v X).idx K L - s * AR.len X := by
  have hadd := (S.tape.red v X).idx_add K (K.down s) L
  rw [Tower.Sub.idx_down, S.tape_valid.rank_red v hX, mul_comm] at hadd
  linarith

private theorem idx_both {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (K L : T.Lat) (s : ℝ) :
    U.idx (K.down s) (L.down s) = U.idx K L := by
  have a := U.idx_add K (K.down s) (L.down s)
  have b := U.idx_add K L (L.down s)
  rw [U.idx_down] at a b
  linarith

theorem tape_deg_sub (A B : S.tape.Hist) (X : S.tape.Cut) :
    S.tape.deg B X - S.tape.deg A X =
      -∑ᶠ v, VPlaceWeight v.2 * (S.tape.red v X).idx (S.tape.lat A v) (S.tape.lat B v) := by
  unfold TapeFull.deg TapeFull.loss
  have hsub : ∀ v, VPlaceWeight v.2 * (S.tape.red v X).idx 0 (S.tape.lat A v) -
      VPlaceWeight v.2 * (S.tape.red v X).idx 0 (S.tape.lat B v) =
      -(VPlaceWeight v.2 * (S.tape.red v X).idx (S.tape.lat A v) (S.tape.lat B v)) := by
    intro v
    have hadd := (S.tape.red v X).idx_add 0 (S.tape.lat B v) (S.tape.lat A v)
    have hanti := (S.tape.red v X).idx_add (S.tape.lat A v) (S.tape.lat B v) (S.tape.lat A v)
    rw [Tower.Sub.idx_self] at hanti
    have hi : (S.tape.red v X).idx 0 (S.tape.lat A v) - (S.tape.red v X).idx 0 (S.tape.lat B v) =
        -(S.tape.red v X).idx (S.tape.lat A v) (S.tape.lat B v) := by linarith [hadd, hanti]
    rw [← mul_sub, hi, mul_neg]
  have hfin : ∀ C : S.tape.Hist,
      (Function.support fun v : AllVPlace D.K => VPlaceWeight v.2 * (S.tape.red v X).idx 0 (S.tape.lat C v)).Finite := by
    intro C
    classical
    refine (C.map Move.v).toFinset.finite_toSet.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnv
    have hz : ∀ D_hist : S.tape.Hist, (∀ m ∈ D_hist, m.v ≠ v) → S.tape.lat D_hist v = 0 := by
      intro D_hist hnot
      induction D_hist with
      | nil => rfl
      | cons m D_hist ih =>
        simp only [TapeFull.lat, List.foldr_cons, ite_eq_right (hnot m List.mem_cons_self)]
        exact ih fun m' hm' => hnot m' (List.mem_cons_of_mem m hm')
    exact hv (by simp [hz C (fun m hm he =>
      hnv (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, he⟩))), Tower.Sub.idx_self])
  have h := finsum_sub_distrib (hfin A) (hfin B)
  have h' : -(∑ᶠ v, VPlaceWeight v.2 * (S.tape.red v X).idx (S.tape.lat A v) (S.tape.lat B v)) =
      (∑ᶠ v, VPlaceWeight v.2 * (S.tape.red v X).idx 0 (S.tape.lat A v)) -
      ∑ᶠ v, VPlaceWeight v.2 * (S.tape.red v X).idx 0 (S.tape.lat B v) := by
    rw [← finsum_neg_distrib]
    simpa only [hsub] using h
  linarith [h']

theorem sqGain_eq (h : ∀ v, SupportsExact g (Q v)) (B : S.tape.Hist)
    {X : S.tape.Cut} (hX : S.tape.Adm X) :
    S.tape.deg B X + sqGain S Q B X =
      S.tape.deg (charges S g Q ++ B) X + g.hi * AR.len X := by
  have hh := tape_deg_sub S (charges S g Q ++ B) B X
  rw [AllVPlace.sum_above p (fun v hv => by
    rw [lat_charges_else S g Q B hv, Tower.Sub.idx_self, mul_zero])] at hh
  have hsum : (∑ v : VPlace D.K p,
      VPlaceWeight v * (S.tape.red ⟨p, v⟩ X).idx (S.tape.lat (charges S g Q ++ B) ⟨p, v⟩) (S.tape.lat B ⟨p, v⟩)) =
      sqGain S Q B X - g.hi * AR.len X := by
    unfold sqGain sqRise
    simp only [lat_charges_eq S h, idx_dip S hX, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_VPlaceWeight, one_mul]
  rw [hsum] at hh
  have hhi : LevelsC.hi g = g.hi := rfl
  linarith [hh, hhi]

theorem sqBid_eq (h : ∀ v, SupportsExact g (Q v)) {X : S.tape.Cut} (hX : S.tape.Adm X) :
    sqBid S Q X = S.tape.deg (charges S g Q) X + g.hi * AR.len X := by
  rw [sqBid, sqGain_eq S h [] hX, List.append_nil]

theorem le_sqGain (h : ∀ v, SimpleE (Q v)) (B : S.tape.Hist) (X : FoldedSqFull.states S) :
    sqPay S Q (indic X) ≤ sqGain S Q B X.val :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((sqHeater S ⟨p, v⟩).le_idx_simple (h v) _ X) (VPlaceWeight_pos v).le

theorem sqGain_top (h : ∀ v, SimpleE (Q v)) (B : S.tape.Hist) :
    sqGain S Q B ⊤ = ∑ v, VPlaceWeight v * AR.len (Q v) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sqRise, tape_red_top S.tape S.tape_valid, Tower.Sub.idx_top,
    (sqHeater S ⟨p, v⟩).idx_heat_simple (h v)]

theorem sqBid_top (h : ∀ v, SimpleE (Q v)) :
    sqBid S Q ⊤ = ∑ v, VPlaceWeight v * AR.len (Q v) := by
  rw [sqBid, tape_deg_nil, S.tape_valid.cheap_top.2, neg_zero, zero_add, sqGain_top S h]

theorem sqBid_zero (X : S.tape.Cut) : sqBid S (p := p) 0 X = S.tape.deg [] X := by
  simp [sqBid, sqGain, sqRise, Heater.heat_zero, Tower.Sub.idx_self]

theorem sqGain_shift (h : ∀ v, SimpleE (Q v)) (r : VPlace D.K p → ℝ)
    (B : S.tape.Hist) {X : S.tape.Cut} (hX : S.tape.Adm X) :
    sqGain S (fun v => shift (Q v) (r v)) B X =
      sqGain S Q B X + (∑ v, VPlaceWeight v * r v) * AR.len X := by
  rw [sqGain, sqGain, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sqRise, sqRise, Heater.heat_shift _ (h v), idx_dip S hX]
  ring

theorem rel_sqGain_le (h : ∀ v, SimpleE (Q v)) (k : ∀ v, SimpleE (R v)) (hle : Q ≤ R)
    (B : S.tape.Hist) {X Y : S.tape.Cut}
    (hX : S.tape.Adm X) (hY : S.tape.Adm Y) (hxy : X ≤ Y) :
    sqGain S Q B Y - sqGain S Q B X ≤ sqGain S R B Y - sqGain S R B X := by
  suffices sqGain S R B X - sqGain S Q B X ≤ sqGain S R B Y - sqGain S Q B Y by linarith
  unfold sqGain
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (VPlaceWeight_pos v).le
  have hsub : ∀ Z : S.tape.Cut,
      sqRise S R B Z v - sqRise S Q B Z v =
        (S.tape.red ⟨p, v⟩ Z).idx
          ((sqHeater S ⟨p, v⟩).heat (R v) (S.tape.lat B ⟨p, v⟩))
          ((sqHeater S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)) := fun Z =>
    (sub_eq_iff_eq_add).mpr ((S.tape.red ⟨p, v⟩ Z).idx_add ..).symm
  rw [hsub X, hsub Y]
  exact Tower.Sub.idx_mono (S.tape_valid.red_mono ⟨p, v⟩ hX hY hxy)
    (Heater.heat_mono (sqHeater S ⟨p, v⟩) (h v) (k v) (hle v) le_rfl)

theorem sqGain_far {q : Nat.Primes} (hpq : p ≠ q)
    (R : VPlace D.K p → FoldedSqFull.State S) (g : Levels)
    (T : VPlace D.K q → FoldedSqFull.State S) (X : S.tape.Cut) :
    sqGain S R (charges S g T) X = sqGain S R [] X := by
  unfold sqGain
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sqRise, sqRise, ← List.append_nil (charges S g T),
    lat_charges_else S g T [] (v := ⟨p, v⟩) hpq]

theorem rel_charge_le (h : ∀ v, SupportsExact g (Q v)) (k : ∀ v, SupportsExact g (R v))
    (hle : Q ≤ R) (H : S.tape.Hist) {A B : FoldedSqFull.states S} (hAB : A ≤ B) :
    S.tape.deg (charges S g Q ++ H) B.val - S.tape.deg (charges S g Q ++ H) A.val ≤
      S.tape.deg (charges S g R ++ H) B.val - S.tape.deg (charges S g R ++ H) A.val := by
  have hi := rel_sqGain_le S (fun v => ⟨g, h v⟩) (fun v => ⟨g, k v⟩) hle H
    (S.tie.adm (sq_good_of_mem S A)) (S.tie.adm (sq_good_of_mem S B)) hAB
  linarith [sqGain_eq S h H (S.tie.adm (sq_good_of_mem S A)),
    sqGain_eq S h H (S.tie.adm (sq_good_of_mem S B)),
    sqGain_eq S k H (S.tie.adm (sq_good_of_mem S A)),
    sqGain_eq S k H (S.tie.adm (sq_good_of_mem S B))]

theorem rel_clamp (h : ∀ v, SupportsExact g (Q v)) {H : S.tape.Hist}
    {A B X : FoldedSqFull.states S}
    (sat : sqGain S Q H B.val ≤ sqPay S Q (indic B))
    (ha : A ≤ X) (hb : X ≤ B) :
    let H' := (levelsRounds g (fun v i => cut (Q v) (g.val i.succ))).instCut
      (fun W : FoldedSqFull.states S => ((W ⊓ B) ⊔ A).val) ++ H
    S.tape.deg (charges S g Q ++ H) X.val - S.tape.deg (charges S g Q ++ H) A.val ≤
      S.tape.deg H' X.val - S.tape.deg H' A.val := by
  let l : VPlace D.K p → Fin g.n → FoldedSqFull.states S := fun v i => cut (Q v) (g.val i.succ)
  have anti : ∀ v, Antitone (l v) := fun v _ _ le =>
    (isFil_cut (Q v)).anti (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr le))
  let q : VPlace D.K p → FoldedSqFull.State S := fun v => LevelsC.flag g (fun i => l v i ⊓ B)
  let r : VPlace D.K p → FoldedSqFull.State S := fun v => LevelsC.flag g (fun i => (l v i ⊓ B) ⊔ A)
  have cq : ∀ v (i : Fin g.n), cut (q v) (g.val i.succ) = l v i ⊓ B := fun v i => by
    have hq := congrFun (LevelsC.cut_flag_eq (X := FoldedSqFull.State S) g (fun j => l v j ⊓ B)) (g.val i.succ)
    rw [hq, LevelsC.extend_gap g _ (fun _ _ e => inf_le_inf (anti v e) le_rfl) i (LevelsC.lt_succ g i) le_rfl]
  have cr : ∀ v (i : Fin g.n), cut (r v) (g.val i.succ) = (l v i ⊓ B) ⊔ A := fun v i => by
    have hr := congrFun (LevelsC.cut_flag_eq (X := FoldedSqFull.State S) g (fun j => (l v j ⊓ B) ⊔ A)) (g.val i.succ)
    rw [hr, LevelsC.extend_gap g _ (fun _ _ e => sup_le_sup (inf_le_inf (anti v e) le_rfl) le_rfl) i (LevelsC.lt_succ g i) le_rfl]
  have sq : ∀ v, SupportsExact g (q v) := fun v => LevelsC.strongSupports_flag g _
  have sr : ∀ v, SupportsExact g (r v) := fun v => LevelsC.strongSupports_flag g _
  have qQ : q ≤ Q := fun v => (supportsExact_le_iff (sq v) (h v)).mpr fun i => by
    rw [cq]; exact inf_le_left
  have qr : q ≤ r := fun v => (supportsExact_le_iff (sq v) (sr v)).mpr fun i => by
    rw [cq, cr]; exact le_sup_left
  have e : sqPay S Q (indic B) = sqPay S q (indic B) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold indic
    rw [supportsExact_pair_ind_eq (h v), supportsExact_pair_ind_eq (sq v)]
    simp only [cq, l, inf_assoc, inf_idem]
  have b : sqGain S Q H B.val ≤ sqGain S q H B.val :=
    sat.trans (e.trans_le (le_sqGain S (fun v => ⟨g, sq v⟩) H B))
  intro H'
  have he : H' = charges S g r ++ H := by
    unfold H' charges
    rw [instCut_levelsRounds_eq, instCut_levelsRounds_eq]
    congr 2; funext v i
    exact (congrArg Subtype.val (cr v i)).symm
  rw [he]
  refine le_trans ?_ (rel_charge_le S sq sr qr H ha)
  have k := rel_charge_le S sq h qQ H (show (⊥ : FoldedSqFull.states S) ≤ A from bot_le)
  have hbot1 : S.tape.deg (charges S g q ++ H) (⊥ : FoldedSqFull.states S).val = 0 :=
    tape_deg_bot S.tape S.tape_valid _
  have hbot2 : S.tape.deg (charges S g Q ++ H) (⊥ : FoldedSqFull.states S).val = 0 :=
    tape_deg_bot S.tape S.tape_valid _
  rw [hbot1, hbot2] at k
  linarith [sqGain_eq S h H (S.tie.adm (sq_good_of_mem S B)),
    sqGain_eq S sq H (S.tie.adm (sq_good_of_mem S B)),
    rel_charge_le S sq h qQ H hb]

end GainsClamp

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsGainsAndClamp -/

/-! ### Begin original module OpsSupportAndPaving -/
section

/-!
`ShaOpsV2MainAux.OpsSupportAndPaving`:
Ports `Flags/{Layered,LayeredEq}.lean` and `Ops/{Support,Paving,Pavetail}.lean`
(plus `delay_le_sum_gr` and `sum_steps`), all over `p653` (`SupportsExact` & `sqExactPrice`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. `Layered` / `LayeredEq` -/

section LayeredSec

variable [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y]

def LayeredE (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

namespace LayeredE

variable {f g : X → ℝ}

theorem le (hf : LayeredE f) (hg : LayeredE g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) :
    f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

theorem eq (hf : LayeredE f) (hg : LayeredE g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x fun t => (h t).le) (hg.le hf ht.symm x fun t => (h t).ge)

theorem zero : LayeredE (fun _ : X => 0) := by
  intro x
  rw [show layer (fun _ => 0) x = 0 from funext fun _ => by simp [layer]]
  simp

theorem add (hf : LayeredE f) (hg : LayeredE g) : LayeredE (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      (fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t) := by
    funext t; unfold layer; split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

theorem const_mul (hf : LayeredE f) (c : ℝ) : LayeredE (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      (fun t => c * layer (fun U => f (ind U)) x t) := by
    funext t; unfold layer; split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

theorem mul_const (hf : LayeredE f) (c : ℝ) : LayeredE (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

theorem sub (hf : LayeredE f) (hg : LayeredE g) : LayeredE (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {h : ι → X → ℝ}
    (hs : ∀ i ∈ s, LayeredE (h i)) : LayeredE (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hs i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

theorem pair_left (y : X) : LayeredE (fun x => pair x y) :=
  fun x => ⟨ScoreTheory.integrable_layer_pair x y, ScoreTheory.integral_layer_pair x y⟩

theorem pair_right (y : X) : LayeredE (fun x => pair y x) := by
  simpa only [AR.pair_comm _ y] using pair_left y

theorem len : LayeredE (fun x : X => AR.len x) := by
  have he : (fun x : X => AR.len x) = fun x : X => pair x (anchor 1 : X) :=
    funext fun x => by
      rw [AR.pair_comm, show (anchor 1 : X) = shift 0 1 from rfl,
        pair_shift_left, pair_zero_left, zero_add, one_mul]
  simpa only [he] using pair_left (anchor 1 : X)

theorem push_ind_of_push {c : ℝ} {p : Obj Y → Obj X} (hp : Push c p) (U : Obj Y) :
    push p (ind U) = ind (p U) :=
  cut_ext_aux fun t => by
    rw [cut_push_of_push hp, cut_ind, cut_ind]
    split_ifs <;> simp [hp.top, hp.bot]

theorem ind_nonneg_aux {Z : Type 1} [Flags Z] (U : Obj Z) : (0 : Z) ≤ ind U := by
  apply le_iff_cut.mpr; intro t
  rw [cut_zero, cut_ind]
  split_ifs
  · exact le_rfl
  · exact bot_le
  · exact bot_le

theorem comp_push {c : ℝ} {p : Obj Y → Obj X} (hf : LayeredE f) (hp : Push c p) :
    LayeredE (fun y => f (push p y)) := by
  intro y
  have e : layer (fun U => f (push p (ind U))) y =
      layer (fun U => f (ind U)) (push p y) := by
    funext t
    rw [layer, layer, cut_push_of_push hp, push_ind_of_push hp, push_ind_of_push hp, hp.top]
  rw [e]
  exact hf _

end LayeredE

theorem frequently_nhdsLE_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a : ℝ) :
    ∃ᶠ t in 𝓝[≤] a, P t := by
  intro hn
  obtain ⟨l, hl, hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h

theorem pair_eq_prod_E (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = AR.len (cut x t) * AR.len y) :
    pair x y = AR.len x * AR.len y :=
  (LayeredE.pair_left y).eq (LayeredE.len.mul_const (AR.len y))
    (by
      rw [ind_top_aux, show (anchor 1 : X) = shift 0 1 from rfl,
        pair_shift_left, pair_zero_left, zero_add, one_mul,
        len_shift, len_zero, zero_add, hr, one_mul, one_mul])
    x (by simpa only [CutTheory.len_ind])

theorem pair_eq_prod₂_E (hr : rate X = 1) (x y : X)
    (h : ∀ s t, AR.len (cut x s ⊓ cut y t) = AR.len (cut x s) * AR.len (cut y t)) :
    pair x y = AR.len x * AR.len y := by
  refine pair_eq_prod_E hr x y fun s => ?_
  rw [AR.pair_comm, mul_comm, ← CutTheory.len_ind]
  exact pair_eq_prod_E hr _ _ fun t => by
    rw [CutTheory.pair_ind, CutTheory.len_ind, inf_comm, h, mul_comm]

theorem exists_tendsto_cut_E {A : ℕ → X} {x : X} (h : Tendsto A atTop (𝓝 x)) (t : ℝ) :
    ∃ u : ℕ → ℝ, Tendsto (fun n => cut (A n) (u n)) atTop (𝓝 (cut x t)) := by
  have c : ∃ᶠ s in 𝓝[≤] t, ContinuousAt (cut x) s :=
    frequently_nhdsLE_of_ae ((CutTheory.countable_cut x).measure_zero _) t
  let d := fun n s => dist (cut (A n) s) (cut x t)
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have l : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu using fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (d n)) (show 0 < δ n by unfold δ; positivity))
  refine ⟨u, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨s, cs, k⟩ := (c.and_eventually
    (Metric.tendsto_nhds.mp ((isFil_cut x).left t) ε he)).exists
  have a : Tendsto (fun n => d n s + δ n) atTop (𝓝 (dist (cut x s) (cut x t) + 0)) :=
    (((CutTheory.continuousAt_cut cs).tendsto.comp (h.prodMk_nhds tendsto_const_nhds)).dist
      tendsto_const_nhds).add l
  rw [add_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds k)] with n hn
  have b : BddBelow (Set.range (d n)) := ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  exact (hu n).trans (lt_of_le_of_lt (add_le_add (ciInf_le b s) le_rfl) hn)

end LayeredSec

/-! ## 2. `sum_steps`, `delay_le_sum_gr`, and `Paving` -/

section PavingSec

theorem sum_steps_E {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j => f j.castSucc)
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at h ⊢
    rw [hlast]
    linarith [h]

theorem delay_le_sum_gr {L : Type*} [RankLat L] {D : Delay L} (h : D.Good)
    (hbot : D.deg ⊥ = 0) {n : ℕ} (c : Fin (n + 1) → L)
    (hc0 : c 0 = ⊤) (hcl : c (.last n) = ⊥) (hanti : Antitone c)
    (hs : ∀ j, D.Small (c j)) {W : L} (hW : D.Small W) :
    D.deg W ≤ ∑ i : Fin n, (D.deg ((W ⊓ c i.castSucc) ⊔ c i.succ) - D.deg (c i.succ)) := by
  calc
    D.deg W = ∑ i : Fin n, (D.deg (W ⊓ c i.castSucc) - D.deg (W ⊓ c i.succ)) := by
      rw [sum_steps_E (fun j => D.deg (W ⊓ c j)), hc0, hcl, inf_top_eq, inf_bot_eq, hbot, sub_zero]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have u := h.super (h.inf hW (hs i.castSucc)) (hs i.succ)
      have hslice : (W ⊓ c i.castSucc) ⊓ c i.succ = W ⊓ c i.succ := by
        rw [inf_assoc, inf_eq_right.mpr (hanti Fin.castSucc_lt_succ.le)]
      rw [hslice] at u
      linarith

variable [FlagTheory.{1}] {X : Type 1} [Flags X]

structure PavingE (x : X) where
  grid : Levels
  top : cut x (LevelsC.lo grid) = ⊤
  bot : cut x (LevelsC.hi grid) = ⊥
  regular : ∀ i, LevelsC.jump grid i = LevelsC.mesh grid

namespace PavingE

variable {x : X} (p : PavingE x)

abbrev mesh := LevelsC.mesh p.grid
abbrev Index := Fin p.grid.n
abbrev Edge := Fin (p.grid.n + 1)

def chain (i : p.Edge) : Obj X := cut x (p.grid.val i)
def left (i : p.Index) : ℝ := p.grid.val i.castSucc
def right (i : p.Index) : ℝ := p.grid.val i.succ
def lo (i : p.Index) : Obj X := p.chain i.succ
def hi (i : p.Index) : Obj X := p.chain i.castSucc
def gr (i : p.Index) (W : Obj X) : Obj X := (W ⊓ p.hi i) ⊔ p.lo i
def mass (i : p.Index) (W : Obj X) : ℝ := AR.len (p.gr i W) - AR.len (p.lo i)
def lower : X := LevelsC.round p.grid x
def upper : X := shift p.lower p.mesh

theorem exists_fine {a b ε : ℝ} (hab : a ≤ b) (ha : cut x a = ⊤) (hb : cut x b = ⊥)
    (he : 0 < ε) :
    ∃ p : PavingE x, LevelsC.lo p.grid = a ∧ LevelsC.hi p.grid = b ∧ p.mesh ≤ ε := by
  rcases hab.eq_or_lt with rfl | hab'
  · let g := LevelsC.uniform 0 a ε he
    refine ⟨⟨g, by rw [LevelsC.uniform_lo 0 a ε he]; exact ha,
        by simp [g, LevelsC.hi, LevelsC.uniform, hb], fun i => Fin.elim0 i⟩,
      LevelsC.uniform_lo 0 a ε he, by simp [g, LevelsC.hi, LevelsC.uniform],
      LevelsC.mesh_le g he.le fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have hba : 0 < b - a := sub_pos.mpr hab'
  have hn' : (0 : ℝ) < n := (div_pos hba he).trans hn
  let d := (b - a) / n
  have hd : 0 < d := div_pos hba hn'
  let g := LevelsC.uniform n a d hd
  have hhi : LevelsC.hi g = b := by
    change a + (n : ℝ) * ((b - a) / n) = b; field_simp; ring
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  have hmesh_eq : LevelsC.mesh g = d :=
    le_antisymm (LevelsC.mesh_le g hd.le fun i => (LevelsC.uniform_jump ..).le)
      (by
        have hpos : 0 < n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn'
        exact (LevelsC.uniform_jump n a d hd ⟨0, hpos⟩).symm.trans_le (LevelsC.jump_le_mesh g ⟨0, hpos⟩))
  refine ⟨⟨g, by rw [LevelsC.uniform_lo n a d hd]; exact ha, by rw [hhi]; exact hb,
    fun i => (LevelsC.uniform_jump n a d hd i).trans hmesh_eq.symm⟩,
    LevelsC.uniform_lo n a d hd, hhi, hmesh_eq.le.trans hme.le⟩

theorem cap : anchor (LevelsC.lo p.grid) ≤ x ∧ x ≤ anchor (LevelsC.hi p.grid) :=
  ⟨(anchor_le_iff_aux ..).mpr p.top,
    (le_anchor_iff_aux ..).mpr fun _ h =>
      bot_unique (((isFil_cut x).anti h.le).trans_eq p.bot)⟩

theorem lower_le : p.lower ≤ x := LevelsC.round_le p.grid p.cap.1
theorem le_upper : x ≤ p.upper := LevelsC.le_shift_round p.grid p.cap.2

theorem dist_upper : dist p.upper x ≤ √(rate X) * p.mesh := by
  refine (dist_comm ..).trans_le ((dist_mono_right p.lower_le p.le_upper).trans_eq ?_)
  rw [upper, dist_comm, dist_to_shift, abs_of_nonneg (LevelsC.mesh_nonneg _)]

theorem chain_zero : p.chain 0 = ⊤ := p.top
theorem chain_last : p.chain (.last _) = ⊥ := p.bot

theorem antitone : Antitone p.chain :=
  (isFil_cut x).anti.comp_monotone p.grid.strictMono.monotone

theorem right_eq (i : p.Index) : p.right i = p.left i + p.mesh := by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (p.regular i)

theorem lo_le_hi (i : p.Index) : p.lo i ≤ p.hi i := p.antitone Fin.castSucc_lt_succ.le

theorem gr_mono (i : p.Index) : Monotone (p.gr i) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

theorem lo_le_gr (i : p.Index) (W : Obj X) : p.lo i ≤ p.gr i W := le_sup_right
theorem gr_le_hi (i : p.Index) (W : Obj X) : p.gr i W ≤ p.hi i := sup_le inf_le_right (p.lo_le_hi i)
theorem mass_nonneg (i : p.Index) (W : Obj X) : 0 ≤ p.mass i W :=
  sub_nonneg.mpr (AR.len_mono (p.lo_le_gr i W))

theorem gr_top (i : p.Index) : p.gr i ⊤ = p.hi i := by simp [gr, p.lo_le_hi]
theorem gr_bot (i : p.Index) : p.gr i ⊥ = p.lo i := by simp [gr]

theorem slice (i : p.Index) (W : Obj X) : W ⊓ p.hi i ⊓ p.lo i = W ⊓ p.lo i := by
  rw [inf_assoc, inf_eq_right.mpr (p.lo_le_hi i)]

theorem mass_eq (i : p.Index) (W : Obj X) :
    p.mass i W = AR.len (W ⊓ p.hi i) - AR.len (W ⊓ p.lo i) := by
  rw [mass, gr, ← gap_eq_sup, gap, p.slice]

theorem sum_through (f : Obj X → ℝ) :
    ∑ i : p.Index, (f (p.hi i) - f (p.lo i)) = f ⊤ - f ⊥ :=
  (sum_steps_E (f ∘ p.chain)).trans (by simp [p.chain_zero, p.chain_last])

theorem sum_mass (W : Obj X) : ∑ i : p.Index, p.mass i W = AR.len W := by
  simp_rw [mass_eq]
  simpa [len_bot] using p.sum_through (fun U => AR.len (W ⊓ U))

theorem pair_lower (W : Obj X) :
    pair p.lower (ind W) = ∑ i : p.Index, p.left i * p.mass i W := by
  have h : ∀ i : p.Index,
      p.left i * p.mass i W =
        p.grid.val i.castSucc * AR.len (W ⊓ p.chain i.castSucc) -
          p.grid.val i.succ * AR.len (W ⊓ p.chain i.succ) +
          LevelsC.jump p.grid i * AR.len (cut x (p.grid.val i.succ) ⊓ W) := fun i => by
    rw [p.mass_eq, inf_comm (cut x _)]
    unfold left LevelsC.jump lo hi chain
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,
    sum_steps_E (fun j => p.grid.val j * AR.len (W ⊓ p.chain j)), lower,
    (LevelsC.strongSupports_round p.grid x).pair_ind_eq]
  simp only [LevelsC.cut_round_eq, chain_zero, inf_top_eq, chain_last, inf_bot_eq,
    len_bot, mul_zero, sub_zero]
  rfl

theorem pair_upper (W : Obj X) :
    pair p.upper (ind W) = ∑ i : p.Index, p.right i * p.mass i W := by
  simp_rw [right_eq, add_mul]
  rw [upper, pair_shift_left, CutTheory.len_ind, pair_lower, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_mass]

theorem cut_upper (t : ℝ) : ∃ j : p.Edge, p.chain j = cut p.upper t := by
  rw [upper, lower, cut_shift]
  cases (t - p.mesh) using LevelsC.cases_grid p.grid with
  | hlo h =>
    exact ⟨0, by rw [chain_zero, (LevelsC.strongSupports_round p.grid x).lo_eq h]⟩
  | hhi h =>
    exact ⟨.last _, by rw [chain_last, (LevelsC.strongSupports_round p.grid x).hi_eq h]⟩
  | hgap i hl hr =>
    exact ⟨i.succ, by rw [(LevelsC.strongSupports_round p.grid x).gap i hl hr, LevelsC.cut_round_eq]; rfl⟩

theorem exists_boundary {A : ℕ → X} (P : ∀ n, PavingE (A n))
    (h : Tendsto (fun n => (P n).upper) atTop (𝓝 x)) (t : ℝ) :
    ∃ j : ∀ n, (P n).Edge, Tendsto (fun n => (P n).chain (j n)) atTop (𝓝 (cut x t)) := by
  obtain ⟨u, k⟩ := exists_tendsto_cut_E h t
  choose j e using fun n => (P n).cut_upper (u n)
  exact ⟨j, by simp_rw [e]; exact k⟩

def tail (j : p.Edge) : Finset p.Index := Finset.univ.filter (fun i => j ≤ i.castSucc)

theorem gr_inf_chain (i : p.Index) (W : Obj X) (j : p.Edge) :
    p.gr i (W ⊓ p.chain j) = if i ∈ p.tail j then p.gr i W else p.lo i := by
  simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, gr]
  split_ifs with h
  · rw [inf_assoc, inf_eq_right.mpr (show p.hi i ≤ p.chain j from p.antitone h)]
  · have e : p.chain j ≤ p.lo i := p.antitone (show i.castSucc < j from lt_of_not_ge h)
    exact sup_eq_right.mpr (inf_le_of_left_le (inf_le_of_right_le e))

theorem gr_chain (i : p.Index) (j : p.Edge) :
    p.gr i (p.chain j) = if i ∈ p.tail j then p.hi i else p.lo i := by
  simpa only [top_inf_eq, gr_top] using p.gr_inf_chain i ⊤ j

theorem mass_tail (W : Obj X) (j : p.Edge) :
    ∑ i ∈ p.tail j, p.mass i W = AR.len (W ⊓ p.chain j) := by
  rw [← p.sum_mass, ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ p.tail j)]
  · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [mass, mass, gr_inf_chain, ite_eq_left hi]
  · intro i _ ne
    by_contra h
    exact ne (by rw [mass, gr_inf_chain, ite_eq_right h, sub_self])

theorem sum_gap_gr (s : Finset p.Index) (W U : Obj X) :
    ∑ i ∈ s, gap (p.gr i W) (p.gr i U) ≤ gap W U := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => gap_nonneg ..)) ?_
  rw [gap_eq W U, ← p.sum_mass, ← p.sum_mass, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [mass, mass, sub_sub_sub_cancel_right, gap_eq]
    exact sub_le_sub_left (AR.len_mono (le_inf (p.gr_mono i inf_le_left)
      (p.gr_mono i inf_le_right))) _

end PavingE

end PavingSec

/-! ## 3. `Support` Inequalities over `p653` (`sqExactPrice`) -/

section SupportSec

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]
  (S : FoldedSqFull D)

private theorem tape_opt_cut (B : S.tape.Hist) (t : ℝ) :
    S.tape.Opt B (-t) (cut (tapePrice S.tape B) t) := by
  rw [cut_tapePrice_eq S.tape S.tape_valid B t]
  exact delay_opt_leader (S.tape_valid.delay_good B) (-t)

private theorem tape_exists_tight (B : S.tape.Hist) (W : S.tape.Cut) {ε : ℝ} (he : 0 < ε) :
    ∃ p : PavingE (tapePrice S.tape B),
      pair p.upper (ind W) ≤ pair p.lower (ind W) + ε := by
  have hw : 0 < AR.len W + 1 := add_pos_of_nonneg_of_pos (len_nonneg _) one_pos
  have ha : cut (tapePrice S.tape B) (-histCost S.tape B) = ⊤ := by
    rw [cut_tapePrice_eq S.tape S.tape_valid B, neg_neg]
    exact tape_hn_top S.tape S.tape_valid B le_rfl
  have hb : cut (tapePrice S.tape B) 1 = ⊥ := by
    rw [cut_tapePrice_eq S.tape S.tape_valid B]
    exact tape_hn_bot S.tape S.tape_valid B (by norm_num)
  obtain ⟨p, _, _, hp⟩ := PavingE.exists_fine
    (show -histCost S.tape B ≤ 1 by linarith [histCost_nonneg S.tape B]) ha hb (div_pos he hw)
  refine ⟨p, ?_⟩
  rw [PavingE.upper, pair_shift_left, CutTheory.len_ind]
  exact add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (LevelsC.mesh_nonneg _)).trans ((le_div_iff₀ hw).mp hp))

theorem tape_deg_le_pair (B : S.tape.Hist) {X : S.tape.Cut} (hX : S.tape.Small X) :
    S.tape.deg B X ≤ pair (tapePrice S.tape B) (indic X) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p, hp⟩ := tape_exists_tight S B X he
  have hgood := S.tape_valid.delay_good B
  have hle_up : S.tape.deg B X ≤ pair p.upper (ind X) := by
    rw [p.pair_upper]
    refine (delay_le_sum_gr hgood (tape_deg_bot S.tape S.tape_valid B)
      p.chain p.chain_zero p.chain_last p.antitone (fun i => (tape_opt_cut S B _).1) hX).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : S.tape.Opt B (-p.right i) (p.lo i) := tape_opt_cut S B (p.right i)
    have hsm := hgood.sup (hgood.inf hX (tape_opt_cut S B (p.left i)).1)
      (tape_opt_cut S B (p.right i)).1
    have hb := hgood.bound hsm (-p.right i)
    change S.tape.deg B (p.gr i X) + (-p.right i) * AR.len (p.gr i X) ≤ len (S.tape.sol B (-p.right i)) at hb
    have hopt_i : S.tape.deg B (p.lo i) + (-p.right i) * AR.len (p.lo i) =
        len (S.tape.sol B (-p.right i)) := hi.2
    have hmass_i : p.mass i X = AR.len (p.gr i X) - AR.len (p.lo i) := rfl
    rw [hmass_i]
    change S.tape.deg B (p.gr i X) - S.tape.deg B (p.lo i) ≤ p.right i * (AR.len (p.gr i X) - AR.len (p.lo i))
    linarith [hopt_i, hb]
  exact hle_up.trans (hp.trans (add_le_add
    (pair_mono_left p.lower_le (LayeredE.ind_nonneg_aux (Z := F S.tape.Cut) X)) le_rfl))

theorem tape_deg_eq_pair (B : S.tape.Hist) {s : ℝ} {X : S.tape.Cut} (hX : S.tape.Opt B s X) :
    S.tape.deg B X = pair (tapePrice S.tape B) (indic X) := by
  refine (tape_deg_le_pair S B hX.1).antisymm (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨p, hp⟩ := tape_exists_tight S B X he
  have hgood := S.tape_valid.delay_good B
  have hlo : pair p.lower (ind X) ≤ S.tape.deg B X := by
    rw [p.pair_lower]
    calc
      ∑ i : p.Index, p.left i * p.mass i X
          ≤ ∑ i : p.Index, (S.tape.deg B (X ⊓ p.hi i) - S.tape.deg B (X ⊓ p.lo i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : S.tape.Opt B (-p.left i) (p.hi i) := tape_opt_cut S B (p.left i)
            have hu : S.tape.Small (X ⊓ p.lo i) := hgood.inf hX.1 (tape_opt_cut S B (p.right i)).1
            rcases lt_or_ge (-p.left i) s with ht | ht
            · rw [p.mass_eq, inf_eq_right.mpr (delay_opt_mono hgood hi hX ht)]
              have hb := hgood.bound hu (-p.left i)
              change S.tape.deg B (X ⊓ p.lo i) + (-p.left i) * AR.len (X ⊓ p.lo i) ≤
                len (S.tape.sol B (-p.left i)) at hb
              have hopt_i : S.tape.deg B (p.hi i) + (-p.left i) * AR.len (p.hi i) =
                len (S.tape.sol B (-p.left i)) := hi.2
              linarith [hopt_i, hb]
            · have hw : X ≤ p.hi i := by
                change X ≤ cut (tapePrice S.tape B) (p.left i)
                rw [cut_tapePrice_eq S.tape S.tape_valid B]
                exact (delay_le_leader (D := S.tape.delay B) hX).trans (delay_leader_mono hgood ht)
              refine (mul_le_mul_of_nonneg_right (le_neg.mpr ht) (p.mass_nonneg i X)).trans ?_
              rw [p.mass_eq, inf_eq_left.mpr hw]
              have hb := hgood.bound hu s
              change S.tape.deg B (X ⊓ p.lo i) + s * AR.len (X ⊓ p.lo i) ≤
                len (S.tape.sol B s) at hb
              have hopt_x : S.tape.deg B X + s * AR.len X = len (S.tape.sol B s) := hX.2
              linarith [hopt_x, hb]
      _ = S.tape.deg B X := by
            simpa [tape_deg_bot S.tape S.tape_valid B] using
              p.sum_through (fun U => S.tape.deg B (X ⊓ U))
  exact (pair_mono_left p.le_upper (LayeredE.ind_nonneg_aux (Z := F S.tape.Cut) X)).trans
    (hp.trans (add_le_add hlo le_rfl))

private theorem pair_quoteFlag_eq_tapePrice (B : S.tape.Hist) (hB : Stored S B)
    (X : FoldedSqFull.states S) :
    pair (quoteFlag S B) (indic X) = pair (tapePrice S.tape B) (indic X.val) := by
  rw [← ScoreTheory.integral_layer_pair, ← ScoreTheory.integral_layer_pair]
  refine integral_congr_ae (.of_forall fun t => ?_)
  unfold layer indic
  dsimp only
  rw [CutTheory.pair_ind, CutTheory.pair_ind, CutTheory.pair_ind, CutTheory.pair_ind]
  have h1 : AR.len (cut (quoteFlag S B) t ⊓ X) = AR.len (cut (tapePrice S.tape B) t ⊓ X.val) := by
    change AR.len ((cut (quoteFlag S B) t).val ⊓ X.val) = _
    rw [raw_quoteFlag_exact S B hB t]
  have h2 : AR.len ((⊤ : FoldedSqFull.states S) ⊓ X) = AR.len ((⊤ : S.tape.Cut) ⊓ X.val) := rfl
  rw [h1, h2]

variable {p : Nat.Primes} (hp : Unram D.K p)
  {Q R : VPlace D.K p → FoldedSqFull.State S}
include hp

theorem sqBid_le (h : ∀ v, SimpleE (Q v)) {X : FoldedSqFull.states S} (hX : S.Nice X.val) :
    sqBid S Q X.val ≤ pair (sqExactPrice S hp Q) (indic X) := by
  obtain ⟨g, hg⟩ := exists_common_levelsE h
  rw [sqBid_eq S hg (S.tie.adm (sq_good_of_mem S X)),
    (sqExactPrice_spec S hp).grid hg, gridPrice, pair_shift_left,
    show AR.len (indic X) = AR.len X.val from CutTheory.len_ind _,
    pair_quoteFlag_eq_tapePrice S _ (stored_charges_exact S hp g Q) X]
  exact add_le_add (tape_deg_le_pair S _ hX.small) le_rfl

theorem sqBid_cut_price (h : ∀ v, SimpleE (Q v)) (t : ℝ) :
    sqBid S Q (cut (sqExactPrice S hp Q) t).val =
      pair (sqExactPrice S hp Q) (ind (cut (sqExactPrice S hp Q) t)) := by
  obtain ⟨g, hg⟩ := exists_common_levelsE h
  let X : FoldedSqFull.states S := cut (sqExactPrice S hp Q) t
  have hk := opt_cut_sqPrice S hp hg t
  have hp_eq : sqExactPrice S hp Q = shift (quoteFlag S (charges S g Q)) g.hi :=
    (sqExactPrice_spec S hp).grid hg
  change sqBid S Q X.val = pair (sqExactPrice S hp Q) (indic X)
  rw [sqBid_eq S hg (S.tie.adm (sq_good_of_mem S X)), hp_eq, pair_shift_left,
    show AR.len (indic X) = AR.len X.val from CutTheory.len_ind _,
    pair_quoteFlag_eq_tapePrice S _ (stored_charges_exact S hp g Q) X,
    tape_deg_eq_pair S _ hk]

end SupportSec

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsSupportAndPaving -/

/-! ### Begin original module TestsAndEnergy -/
section

noncomputable section



/-!
A support inequality for every selection of the merged price predicate.
Apply squared contraction to increasingly distant points of a diagonal ray.
The linear term in the distance formula gives the pairing inequality.
No formula for the chosen price on a grid is needed for this step.
-/

namespace Conjectures.Bsd.ShaV2Ops

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter Topology
open Conjectures.Bsd.ShaInitialV2.Fixed

section Cash
variable {V : Type} [Fintype V] {X : Type 1} [Flags X]
variable {w : V → ℝ} {f : (V → X) → X}

private theorem mean_sq_le (h : Ops.CashLaw w Set.univ f) (d : V → ℝ) :
    (∑ i, w i * d i) ^ 2 ≤ ∑ i, w i * d i ^ 2 := by
  let a := ∑ i, w i * d i
  have hv : 0 ≤ ∑ i, w i * (d i - a) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (sq_nonneg _)
  have eq (i : V) : w i * (d i - a) ^ 2 =
      w i * d i ^ 2 - 2 * a * (w i * d i) + w i * a ^ 2 := by ring
  simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h.sum_one] at hv
  change a ^ 2 ≤ _
  change 0 ≤ _ - 2 * a * a + 1 * a ^ 2 at hv
  linarith only [hv]

theorem dist_sq_le (h : Ops.CashLaw w Set.univ f) (Q R : V → X) :
    dist (f Q) (f R) ^ 2 ≤ ∑ i, w i * dist (Q i) (R i) ^ 2 :=
  (pow_le_pow_left₀ dist_nonneg
    (h.dist_le (x := Q) (y := R) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)) 2).trans
      (mean_sq_le h _)

theorem support_ray (h : Ops.CashLaw w Set.univ f) (Q : V → X) (x : X)
    (fix : ∀ t : ℝ, 0 < t → f (fun _ => dil t x) = dil t x) :
    (∑ i, w i * pair (Q i) x) ≤ pair (f Q) x := by
  have bound (t : ℝ) (ht : 0 < t) :
      2 * t * ((∑ i, w i * pair (Q i) x) - pair (f Q) x) ≤
        (∑ i, w i * size (Q i) ^ 2) - size (f Q) ^ 2 := by
    have hd := dist_sq_le h Q (fun _ => dil t x)
    rw [fix t ht, dist_sq_eq, pair_dil_right ht.le] at hd
    have pol (i : V) : w i * dist (Q i) (dil t x) ^ 2 =
        w i * size (Q i) ^ 2 + w i * size (dil t x) ^ 2 - 2 * t * (w i * pair (Q i) x) := by
      rw [dist_sq_eq, pair_dil_right ht.le]
      ring
    simp only [pol, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, h.sum_one] at hd
    linarith only [hd]
  by_contra! hlt
  let b := (∑ i, w i * size (Q i) ^ 2) - size (f Q) ^ 2
  let d := (∑ i, w i * pair (Q i) x) - pair (f Q) x
  have hd : 0 < d := sub_pos.mpr hlt
  obtain ⟨t, ht⟩ := exists_gt (max 0 (b / d))
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
  have hb : b < t * d := (div_lt_iff₀ hd).mp ht₁
  have hk : 2 * t * d ≤ b := bound t ht₀
  linarith only [hb, hk, mul_pos ht₀ hd]

end Cash

variable [TapeTheoryFull] [FlagTheory.{1}] {D : Script} {p : Nat.Primes}
    {S : ModelFull D}
    {f : (VPlace D.K p → S.toFoldedSqFull.State) → S.toFoldedSqFull.State}

theorem support_eval (law : Ops.CashLaw VPlaceWeight Set.univ f)
    (diag : ∀ z, f (fun _ => S.meter.eval z) = S.meter.eval z)
    (Q : VPlace D.K p → S.toFoldedSqFull.State) (z : Chamber) :
    (∑ i, VPlaceWeight i * pair (Q i) (S.meter.eval z)) ≤ pair (f Q) (S.meter.eval z) := by
  refine support_ray law Q _ fun t ht => ?_
  rw [S.meter.dil_eval ht.le]
  exact diag _

theorem support_disjoint (law : Ops.CashLaw VPlaceWeight Set.univ f)
    (diag : ∀ z, f (fun _ => S.meter.eval z) = S.meter.eval z)
    {I J : Set ℕ} (h : Disjoint I J) (c : VPlace D.K p → Chamber) (z : Chamber)
    (hc : ∀ i, (c i).On I) (hz : z.On J) :
    0 ≤ pair (S.meter.eval z) (f (S.meter.eval ∘ c)) := by
  rw [pair_comm]
  refine (Finset.sum_nonneg ?_).trans (support_eval (S := S) law diag _ z)
  intro i _
  exact mul_nonneg (VPlaceWeight_pos i).le (S.meter.pair_eval_disjoint (hc i) hz h).ge

/-- Full increment estimate when the initial chamber does not depend on the place. -/
theorem inc_constant (law : Ops.CashLaw VPlaceWeight Set.univ f)
    (diag : ∀ z, f (fun _ => S.meter.eval z) = S.meter.eval z)
    {I J : Set ℕ} (h : Disjoint I J) (c : Chamber) (d : VPlace D.K p → Chamber)
    (hc : c.On I) (hd : ∀ v, (d v).On J) :
    size (f (fun _ => S.meter.eval c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval c) (S.meter.eval (d v))))
        (f (fun _ => S.meter.eval c)) := by
  rw [diag]
  refine le_trans ?_ (support_eval (S := S) law diag _ c)
  simp only [pair_cadd_left, S.meter.pair_eval_disjoint hc (hd _) h, add_zero,
    ← Finset.sum_mul, sum_VPlaceWeight, one_mul, le_refl]

end Conjectures.Bsd.ShaV2Ops


/-!
Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/ShaFiniteness/Ops/{Space,Tests,Proof}.lean.

The upper comparison inequality already controls the cross term needed
for the joint test. Polarizing at the joint price avoids a separate
construction of a weighted product of flag spaces.
-/

namespace Conjectures.Bsd.ShaAvImpossibleV1.Ops.Comparison

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H)

/-- Pairing of the two output atoms with the graded test flag. -/
def testPair (c : V → Chamber) (z : s.X) : ℝ :=
  ∑ i, f.wt i * pair ((t i).atom c) (f.g i z)

/-- Energy control for any flag passing the joint pairing test. -/
theorem energy_of_test (c : V → Chamber) (z : s.X)
    (h : size z ^ 2 ≤ f.testPair c z + pair l z) :
    size z ^ 2 ≤ (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2 := by
  let r := √(∑ i, f.wt i * dist (f.g i z) ((t i).atom c) ^ 2)
  have up : pair l z ≤ size l * r := f.upper z c
  have pol (i) :
      f.wt i * dist (f.g i z) ((t i).atom c) ^ 2 =
        f.wt i * size (f.g i z) ^ 2 + f.wt i * size ((t i).atom c) ^ 2 -
          2 * (f.wt i * pair ((t i).atom c) (f.g i z)) := by
    rw [dist_comm, dist_sq_eq]
    ring
  have identity : r ^ 2 = size z ^ 2 +
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) - 2 * f.testPair c z := by
    unfold r
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (f.pos i).le (sq_nonneg _))]
    simp only [pol, Finset.sum_sub_distrib, Finset.sum_add_distrib, f.g_size,
      ← Finset.mul_sum, testPair]
  linarith only [up, h, identity, sq_nonneg (size l - r)]

/-- The test is phrased at the original price, before taking the surplus. -/
def mixedTest (e : ℕ ↪ ℕ) (pay : s.X → ℝ) : Prop :=
  ∀ c : V → Chamber,
    let z := s.atom (readdr e c)
    size z ^ 2 + pay z ≤ f.testPair c z + pair l z

def jointTest (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop :=
  ∀ c : V → Chamber,
    let z := s.price (fun v =>
      cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))
    size z ^ 2 ≤ f.testPair c z + pair l z

theorem surplus_of_mixed {e : ℕ ↪ ℕ} {pay : s.X → ℝ} (h : f.mixedTest e pay)
    (c : V → Chamber) :
    pay (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c := by
  change _ ≤ f.testPair c (s.atom (readdr e c)) - size (s.atom (readdr e c)) ^ 2
  have hc := h c
  dsimp only at hc
  linarith only [hc]

theorem main_of_tests {e : ℕ ↪ ℕ} {d : V → Chamber} {pay : s.X → ℝ}
    (mixed : f.mixedTest e pay) (nn : ∀ c, 0 ≤ pay (s.atom (readdr e c)))
    (joint : f.jointTest e d) : f.Main e d where
  lower c := by
    simpa only [zero_sub] using
      (sub_le_sub (nn c) (le_refl (pair l (s.atom (readdr e c))))).trans
        (f.surplus_of_mixed mixed c)
  energy c := f.energy_of_test c _ (joint c)

theorem auxiliary_of_test {e : ℕ ↪ ℕ} {x : s.X}
    (h : f.mixedTest e (pair x)) : f.Auxiliary e x where
  lower := f.surplus_of_mixed h

end Conjectures.Bsd.ShaAvImpossibleV1.Ops.Comparison


/-!
Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/ShaFiniteness/Ops/{Tests,Proof}.lean.
The mixed and joint estimates use a common comparison. Its two output
sites and the map on flags are kept unchanged when passing to the space.
-/

noncomputable section
namespace Conjectures.Bsd.ShaV2Ops

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1.Ops

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

theorem site_cash (s : Site w B) : CashLaw w Set.univ s.price where
  pos := s.w_pos
  sum_one := s.w_sum
  sup_mem := fun _ _ _ _ => Set.mem_univ _
  shift_mem := fun _ _ _ => Set.mem_univ _
  mono := fun _ _ _ _ h => s.law.mono h
  cash := fun x _ r => s.law.cash x r
  trace := fun x _ => s.law.trace x
  dist_le := fun x y _ _ => s.law.lip x y

def payment (s : Site w B) (d : V → Chamber) (x : s.X) : ℝ :=
  ∑ v, w v * pair (s.meter.eval (d v)) x

theorem payment_nonneg (s : Site w B) (e : ℕ ↪ ℕ) (d : V → Chamber)
    (hd : ∀ v, (d v).On (Set.range e)ᶜ) (c : V → Chamber) :
    0 ≤ payment s d (s.atom (readdr e c)) := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (s.w_pos i).le ?_
  rw [pair_comm]
  refine le_trans ?_ (support_ray (site_cash s) (s.meter.eval ∘ readdr e c)
    (s.meter.eval (d i)) ?_)
  · refine Finset.sum_nonneg fun j _ => mul_nonneg (s.w_pos j).le ?_
    exact (s.meter.pair_eval_disjoint ((c j).rename_range e) (hd i) disjoint_compl_right).ge
  · intro a ha
    rw [s.meter.dil_eval ha.le]
    exact s.law.diag _

variable {M : Type*} (s : M → Site w B)

def CompactInput : Prop :=
  ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
    (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (s (m n)).budget b ≤ C) →
    ∃ t : M, Nonempty (Transfer (hyperfilter ℕ : Filter ℕ) (s ∘ m) (s t))

structure ComparisonTests : Prop where
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ t : Bool → M, ∃ f : Comparison (s m) (s ∘ t) l (cut l r),
      f.mixedTest e (payment (s m) d) ∧ f.jointTest e d
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ t : Bool → M, ∃ f : Comparison (s m) (s ∘ t) l (cut l r),
      f.mixedTest e (pair x)

theorem space_of_tests (hc : CompactInput s) (h : ComparisonTests s) :
    Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2 s where
  compact := hc
  main m e d hd r := by
    obtain ⟨t, f, mixed, joint⟩ := h.main m e d hd r
    have result := f.main_of_tests mixed (payment_nonneg _ e d hd) joint
    exact ⟨t, f, result.lower, result.energy⟩
  auxiliary m e x hx r := by
    obtain ⟨t, f, mixed⟩ := h.auxiliary m e x hx r
    exact ⟨t, f, (f.auxiliary_of_test mixed).lower⟩

end Conjectures.Bsd.ShaV2Ops

namespace Conjectures.Bsd.ShaV2Ops

theorem blockOpsMainAuxV2Fixed_of_tests
    (h : [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] →
         [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}] →
         [Conjectures.Bsd.ShaInitialV2.Fixed.PriceTheoryFull] →
         [Conjectures.Bsd.ShaOpsSweetspotV2.RebuildTheoryFull] →
         ∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} {p : Nat.Primes}
           (hp : Conjectures.Bsd.ShaAvCoarseV1.Unram D.K p)
           {M : Conjectures.Bsd.ShaAvImpossibleV1.Menu} (_hc : Countable M),
           ComparisonTests (fun w : Conjectures.Bsd.ShaInitialV2.Fixed.RequestedModelFull D M =>
             w.val.site hp M)) :
    Conjectures.Bsd.ShaOpsSweetspotV2.BlockOpsMainAuxV2Full := by
  intro hTape hFlag hPrice hReb D p hp M hc
  let _ := hTape; let _ := hFlag; let _ := hPrice; let _ := hReb
  let s := fun w : Conjectures.Bsd.ShaInitialV2.Fixed.RequestedModelFull D M => w.val.site hp M
  have ht := h hp hc
  constructor
  · intro m e d hd r
    obtain ⟨t, f, mixed, joint⟩ := ht.main m e d hd r
    have result := f.main_of_tests mixed (payment_nonneg (s m) e d hd) joint
    exact ⟨t, f, result.lower, result.energy⟩
  · intro m e x hx r
    obtain ⟨t, f, mixed⟩ := ht.auxiliary m e x hx r
    exact ⟨t, f, (f.auxiliary_of_test mixed).lower⟩

end Conjectures.Bsd.ShaV2Ops

end
end

end
/-! ### End original module TestsAndEnergy -/
