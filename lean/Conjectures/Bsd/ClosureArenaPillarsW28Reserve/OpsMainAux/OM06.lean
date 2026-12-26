import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM05
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM06: concatenation of OpsSpinAndGrading, OpsFeeFull, OpsFeeWidth, OpsFeeCredit, OpsFeeProbe. -/

/-! ### Begin original module OpsSpinAndGrading -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Exact and Fee/Ends and Fee/Monotone,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain

variable {D : Script} [TapeTheoryFull]

variable (S : FoldedSqFull D) (B : S.tape.Hist)

theorem phiFixed_bot (f : Fee D) : phiFull S B f ⊥ = 0 := by
  unfold phiFull
  split
  · rename_i h
    cases f.probe with
    | none =>
      rw [potFull, view_bot, tape_deg_bot _ S.tape_valid, mul_zero, sub_zero]
      exact bundle_price_bot _
    | some p =>
      rw [potFull, prongFull, view_bot, tape_deg_bot _ S.tape_valid, mul_zero, sub_zero,
        sub_eq_zero]
      have hb : S.probe ⟨f.slot, h.mem⟩ p ⊓ (⊥ : (S.slot ⟨f.slot, h.mem⟩).obj.Cut) = ⊥ :=
        inf_bot_eq _
      exact (bundle_price_bot _).trans
        ((congrArg (clippedFull S B ⟨f.slot, h.mem⟩ p f.slot.width).price hb).trans
          (bundle_price_bot _)).symm
  · rfl

theorem feeCurrent (h : FoldedValidFull S B) : ScCurrent S.toSquareFull S.Good S.view B where
  core := {
    adm := S.tie.adm
    bot := S.tie.bot
    top := S.tie.top
    grade := S.tie.grade
    show_grade := S.tie.show_grade
    split := S.tie.split
    len_branch := S.tie.len_branch
    cal_branch := S.tie.cal_branch }
  active := h.active
  good m hm := (h.fine m hm).good

private theorem feeShift_eq (s : S.menu) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) (L : ((S.slot s).loc u).Lat) :
    Conjectures.Bsd.ShaOpsSweetspotV2.boardShift (S.slot s).toBoard u d L =
      Conjectures.Bsd.ShowCurtain.boardShift (S.slot s).toBoard u d L := by
  let P := (S.slot s).toBoard
  let e := (boardFlow P u).iso d
  have he : ∃ z : Tower.Iso (P.loc u) (P.loc u),
      z.hom = P.power u d ∧ z.inv = P.power u (-d) := ⟨e, rfl, rfl⟩
  unfold Conjectures.Bsd.ShaOpsSweetspotV2.boardShift
  rw [dite_eq_left he]
  apply Tower.Lat.ext
  intro x
  change he.choose.inv x ∈ L ↔ P.power u (-d) x ∈ L
  rw [he.choose_spec.2]

private theorem feeGuard_eq (s : S.menu) (m : Move D.K S.tape.Cut)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) :
    guardFull S s m u = scGuard S.toSquareFull S.view s m u := by
  have e : scriptHere D u = scHere D u := by
    funext σ
    rcases u with ⟨p, v⟩
    induction v using Quot.inductionOn
    rfl
  unfold guardFull scGuard
  rw [e]

theorem chargedFixed_eq (s : S.menu) (w : ℝ) :
    chargedWithFull S B s w = scCharged S.toSquareFull S.view B s w := by
  have hb : basesWithFull S B s = scBases S.toSquareFull S.view B s := by
    funext u
    unfold basesWithFull scBases
    induction B with
    | nil => rfl
    | cons m B ih =>
      rw [adjustFull_cons, scAdjust_cons, ih, feeGuard_eq, feeShift_eq]
      rfl
  unfold chargedWithFull scCharged
  congr 1

theorem chargedFixed_mass (h : FoldedValidFull S B) (s : S.menu) (w : ℝ) :
    (chargedWithFull S B s w).mass =
      ((S.slot s).can w).mass + s.val.nu * S.tape.deg B ⊤ := by
  rw [chargedFixed_eq]
  exact scCurrent_mass_charged (feeCurrent S B h) s w

theorem potFixed_top_ordinary (h : FoldedValidFull S B) (s : S.menu) :
    potFull S B s none ⊤ = S.ordinary s := by
  rw [potFull, view_top]
  exact sub_eq_iff_eq_add.mpr (chargedFixed_mass S B h s s.val.width)

theorem phiFixed_top_ordinary (h : FoldedValidFull S B) (s : Stamp) :
    phiFull S B (.ordinary s) ⊤ = S.fee (.ordinary s) := by
  unfold phiFull CabinetFull.fee
  split
  · rename_i hmem
    exact potFixed_top_ordinary S B h ⟨s, hmem.mem⟩
  · rfl

theorem potFixed_top_probe_iff (h : FoldedValidFull S B) (s : S.menu) (p : FeeProbe D) :
    potFull S B s (some p) ⊤ ≤ S.extra s p ↔
      (S.shrunk s p s.val.width).price (S.probe s p) +
        probeKeepExact p S.menu s.val * s.val.nu * S.tape.deg B ⊤ ≤
        (clippedFull S B s p s.val.width).price (S.probe s p) := by
  rw [potFull, prongFull, view_top, CabinetFull.extra]
  have hi : S.probe s p ⊓ (⊤ : (S.slot s).obj.Cut) = S.probe s p := inf_top_eq _
  erw [hi]
  change (chargedWithFull S B s s.val.width).mass - _ - _ ≤
    ((S.slot s).can s.val.width).mass - _ ↔ _
  rw [chargedFixed_mass S B h]
  constructor <;> intro H <;> linarith only [H]

theorem fee_telescope (P : S.tape.Cut → Prop) (hP : ∀ a, P (S.tape.hn B a))
    (f : S.tape.Cut → ℝ) (c : ℝ)
    (h : ∀ a b x y, S.tape.Opt B a x → S.tape.Opt B b y → P x → P y → x ≤ y → a ≤ b →
      f x - f y ≤ c * (b-a) * (len y - len x))
    {a b x y} (ox : S.tape.Opt B a x) (oy : S.tape.Opt B b y)
    (px : P x) (py : P y) (le : x ≤ y) (ab : a ≤ b) : f x ≤ f y := by
  have aux (n : ℕ) : f x - f y ≤ c * (b-a) * (len y - len x) / 2^n := by
    induction n generalizing a b x y with
    | zero => simpa using h a b x y ox oy px py le ab
    | succ n ih =>
      rcases ab.eq_or_lt with rfl|lt
      · simpa using h a a x y ox oy px py le ab
      have hz : S.tape.Opt B ((a+b)/2) (S.tape.hn B ((a+b)/2)) :=
        delay_opt_leader (S.tape_valid.delay_good B) _
      have l : a < (a+b)/2 := by linarith
      have r : (a+b)/2 < b := by linarith
      have lg := delay_opt_mono (S.tape_valid.delay_good B) ox hz l
      have rg := delay_opt_mono (S.tape_valid.delay_good B) hz oy r
      rw [pow_succ]
      linear_combination ih ox hz px (hP _) lg l.le + ih hz oy (hP _) py rg r.le
  exact sub_nonpos.mp (ge_of_tendsto'
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) aux)

end Conjectures.Bsd.ShaOpsV2MainAux

/- Copyright OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaFiniteness/Ops/{SpinPack,SpinLift,SpinGrading}. -/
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


open Conjectures.Bsd.ShowCurtain (PlateFullFixed)

abbrev RequestedFullFixed (D : Script) [TapeTheoryFull] [FlagTheory.{1}] (M : Menu) :=
  {S : ModelFull D // M ≤ S.menu ∧ ∀ s : S.menu, PlateFullFixed D (S.slot s)}

lemma ultra_le : PackFull.ultra ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

lemma spinRename_inj (e : ℕ ↪ ℕ) : Function.Injective (spinRename e) := by
  intro g h eqn
  change Ops.gateRename e g = Ops.gateRename e h at eqn
  refine Gate.ext fun x => funext fun i => ?_
  obtain ⟨w, rfl⟩ := e.injective.surjective_comp_right x
  rw [← gateRename_eval, ← gateRename_eval, eqn]

section SpinTransport
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]
    {S : ModelFull D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}

lemma SilentE.motion {a} (ha : SilentE S e a) (g : Gate) :
    S.toFoldedSqFull.motion (Ops.gateRename e g) a = a := by
  rw [← S.action]
  exact ha.fixed _ ((gateRename_on e (g := g) g.finite.choose_spec).mono (image_subset_range ..))

lemma SilentE.stable {a} (ha : SilentE S e a) (g : Gate) :
    S.tape.Stable (Op.gate (Ops.gateRename e g)) a.val := by
  change (S.tape.act _).map a.val ≤ a.val
  rw [← sq_motion_val, ha.motion]

namespace TurnE
variable (T : TurnE S e p q)

lemma stores : Stored S.toFoldedSqFull T.hist :=
  stored_charges_exact S.toFoldedSqFull T.active T.g T.Q

lemma hist_silent (P : S.tape.Cut → Prop)
    (h : ∀ a, SilentE S e a → P a.val) : T.hist.On P := by
  intro m hm
  unfold hist charges History.instCut levelsRounds levelsBurst levelsSample at hm
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  rcases List.mem_flatten.mp hm' with ⟨l, hl, hml⟩
  rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
  exact h _ ((T.silent v).mem (T.g.val i.succ))

lemma valid : FoldedValidFull S.toFoldedSqFull T.hist :=
  ⟨T.stores.active, T.hist_silent _ fun _ h => h.nice.toFine⟩

def bin (j : T.P.Index) : BinFull S.toFoldedSqFull where
  H := T.hist
  lo := (T.lo j).val
  hi := (T.hi j).val
  a := T.delay j
  δ := T.P.mesh
  valid := T.valid
  fine_lo := (T.silent_lo j).nice.toFine
  fine_hi := (T.silent_hi j).nice.toFine
  le := T.P.lo_le_hi j
  a_nonneg := T.delay_nonneg j
  δ_nonneg := LevelsC.mesh_nonneg T.P.grid
  opt_lo := T.opt_lo j
  opt_hi := T.opt_hi j
  sp := T.hist_silent _ fun _ h => h.nice.inv
  sp_lo := sq_inv_of_mem _ (T.lo j)
  sp_hi := sq_inv_of_mem _ (T.hi j)

lemma respects (j) : (T.bin j).Respects (spinRename e) where
  inj := spinRename_inj e
  stable g := T.hist_silent _ fun _ h => h.stable g
  stable_lo g := (T.silent_lo j).stable g
  stable_hi g := (T.silent_hi j).stable g

lemma bin_mass (j) : (T.bin j).mass = T.P.mass j ⊤ := by
  rw [PavingE.mass, T.P.gr_top]; rfl

lemma credits_le (f : Fee D)
    (htop : phiFull S.toFoldedSqFull T.hist f ⊤ ≤ S.fee f) :
    ∑ j, (T.bin j).credit f ≤ S.fee f := by
  have h := T.P.sum_through (fun a => phiFull S.toFoldedSqFull T.hist f a.val)
  refine h.trans_le ?_
  change phiFull S.toFoldedSqFull T.hist f ⊤ - phiFull S.toFoldedSqFull T.hist f ⊥ ≤ _
  rw [phiFixed_bot, sub_zero]
  exact htop

end TurnE

namespace SpinE
variable
    {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull} {H : FoldedSqFull.states S.toFoldedSqFull}
    (s : SpinE S e p Q H) (i : Bool)

def pack : PackFull D where
  S _ := S.toFoldedSqFull
  J n := s.sel i n
  finite _ := inferInstance
  bin n j := (s.t n).bin j
  e := spinRename e
  respects n j := (s.t n).respects j
  m := s.m i
  pos := s.pos i
  mass := ((s.mass i).mono_left ultra_le).congr fun n => by
    simp_rw [TurnE.bin_mass]; exact ((s.sel i n).sum_coe_sort _).symm
  mesh ε he := ((s.mesh.mono_left ultra_le).eventually (ge_mem_nhds he)).mono fun _ h _ => h

lemma sum_pack (n) (f : (s.t n).P.Index → ℝ) :
    ∑ j : ↥(s.sel i n), f j.val = ∑ j ∈ s.sel i n, f j :=
  (s.sel i n).sum_coe_sort f

lemma credits_pack (f n) : (s.pack i).credits f n =
    ∑ j ∈ s.sel i n, ((s.t n).bin j).credit f :=
  s.sum_pack i n (fun j => ((s.t n).bin j).credit f)

lemma fits_of_credits {M : Menu} (h : M ≤ S.menu)
    (nn : ∀ n j (b : M), 0 ≤ ((s.t n).bin j).credit (.ordinary b.val)) :
    (s.pack i).Fits M where
  sub _ := h
  bound b := ⟨S.fee (.ordinary b.val), .of_forall fun n => by
    rw [credits_pack]
    refine le_trans ?_ ((s.t n).credits_le _ (phiFixed_top_ordinary _ _ (s.t n).valid b.val).le)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => nn n j b⟩

structure Duo (M : Menu) where
  out : Bool → FoldedSqFull D
  menu (i : Bool) : (out i).menu = M
  r (i : Bool) : (s.pack i).Transfer (out i)

lemma duo_of_fits [RebuildTheoryFull] {M : Menu} (h : ∀ i, (s.pack i).Fits M) : Nonempty (s.Duo M) := by
  choose out menu r using fun i => RebuildTheoryFull.rebuild _ (h i)
  exact ⟨⟨out, menu, fun i => (r i).some⟩⟩

namespace Duo
variable {s} {M : Menu} (d : s.Duo M)

lemma fees_of_top (f : Fee D) (h : f.Valid M)
    (top : ∀ n, phiFull S.toFoldedSqFull (s.t n).hist f ⊤ ≤ S.fee f) :
    ∑ i, s.wt i * (d.out i).fee f ≤ S.fee f := by
  have k (ε : ℝ) (he : 0 < ε) :
      ∑ i, s.wt i * (d.out i).fee f ≤ S.fee f + s.factor * (ε + ε) := by
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun i =>
      (d.r i).fee (f := f) (by rwa [d.menu]) ε he).exists
    simp_rw [wt, mul_assoc, ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hn i) s.factor_pos.le) ?_
    simp_rw [credits_pack]
    rw [Finset.sum_add_distrib, mul_add, s.add, Fintype.sum_bool]
    exact add_le_add ((s.t n).credits_le f (top n)) le_rfl
  have h0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ge_of_tendsto (tendsto_const_nhds.add ((h0.add h0).const_mul _))
    (eventually_nhdsWithin_of_forall k)

end Duo
end SpinE
namespace SpinE
variable {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    {H : FoldedSqFull.states S.toFoldedSqFull}
    (s : SpinE S e p Q H)

section
variable (i : Bool)

abbrev Family := ∀ n, (s.t n).P.Index → FoldedSqFull.states S.toFoldedSqFull

def restrict (X : s.Family) : (s.pack i).Cuts :=
  fun k => (X k.1 k.2.val).val

structure Inside (X : s.Family) : Prop where
  lo (n j) : (s.t n).lo j ≤ X n j
  hi (n j) : X n j ≤ (s.t n).hi j

lemma Inside.good {s : SpinE S e p Q H} {X} (h : s.Inside X) : (s.pack i).Good (s.restrict i X) :=
  fun k => ⟨h.lo k.1 k.2.val, h.hi k.1 k.2.val, sq_good_of_mem S.toFoldedSqFull (X k.1 k.2.val)⟩


lemma Inside.inf {s : SpinE S e p Q H} {X Y} (h : s.Inside X) (k : s.Inside Y) :
    s.Inside (X ⊓ Y) where
  lo _ _ := le_inf (h.lo ..) (k.lo ..)
  hi _ _ := inf_le_of_left_le (h.hi ..)

/-- Whole degree with no further histories. -/
def value (X : s.Family) (n) := ∑ j, (s.t n).score j [] (X n j)

structure Lower (X : s.Family) (b : ℝ) : Prop extends s.Inside X where
  nice (n j) : S.Nice (X n j).val
  bound : ∃ A, Tendsto A atTop (𝓝 b) ∧ ∀ n, A n ≤ s.value X n

end

namespace Lower
variable {s} {X : s.Family} {b : ℝ} (h : s.Lower X b) (i : Bool)

include h

private lemma compare (n) :
    (s.pack i).score [] (s.restrict i X) n ∈ Set.Icc (s.value X n) 0 := by
  have np j := (s.t n).score_nonpos j (h.nice n j)
  have eqn : (s.pack i).score [] (s.restrict i X) n =
      ∑ j ∈ s.sel i n, (s.t n).score j [] (X n j) :=
    s.sum_pack i n (fun j => (s.t n).score j [] (X n j))
  rw [eqn]
  refine ⟨?_, Finset.sum_nonpos (fun j _ => np j)⟩
  unfold value
  rw [← Finset.sum_add_sum_compl (s.sel i n)]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun j _ => np j)

lemma bounded : (s.pack i).Bounded (s.restrict i X) where
  fine _ := ⟨h.lo .., h.hi .., (h.nice ..).toFine⟩
  bound := by
    obtain ⟨A,t,le⟩ := h.bound
    obtain ⟨c,hc⟩ := exists_lt b
    exact ⟨c, ((t.mono_left ultra_le).eventually (le_mem_nhds hc)).mono
      fun n hn => (show c ≤ A n from hn).trans ((le n).trans (h.compare i n).1)⟩

end Lower

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)
variable {X Y : s.Family}

def lift (X : s.Family) := (d.r i).lift (s.restrict i X)

lemma lift_lo : d.lift i (fun n => (s.t n).lo) = ⊥ := (d.r i).lift_lo

lemma lift_hi : d.lift i (fun n => (s.t n).hi) = ⊤ := (d.r i).lift_hi

lemma lift_inf (h : s.Inside X) (k : s.Inside Y) :
    d.lift i (X ⊓ Y) = d.lift i X ⊓ d.lift i Y :=
  (d.r i).lift_inf (h.good i) (k.good i)

lemma lift_sup (h : s.Inside X) (k : s.Inside Y) :
    d.lift i (X ⊔ Y) = d.lift i X ⊔ d.lift i Y :=
  (d.r i).lift_sup (h.good i) (k.good i)

lemma lift_motion (h : s.Inside X) (g : Gate) :
    d.lift i (fun n j => S.toFoldedSqFull.motion (Ops.gateRename e g) (X n j)) =
      ((d.out i).tape.act (Op.gate g)).map (d.lift i X) := by
  unfold lift restrict
  simp_rw [sq_motion_val]
  exact (d.r i).lift_gate (h.good i) g

lemma nice_lift {b} (h : s.Lower X b) : (d.out i).Nice (d.lift i X) :=
  ⟨(d.r i).fine (h.bounded i), (d.r i).sp (h.toInside.good i) (fun k => sq_inv_of_mem S.toFoldedSqFull (X k.1 k.2.val))⟩

lemma cheap_lift (h : s.Lower X 0) : (d.out i).tape.Cheap (d.lift i X) := by
  obtain ⟨A,t,le⟩ := h.bound
  exact cheap_lift_fixed (d.r i) (h.bounded i)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (t.mono_left ultra_le)
      tendsto_const_nhds (fun n => (le n).trans (h.compare i n).1)
      (fun n => (h.compare i n).2))

lemma len_lift (h : s.Inside X) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, (len (X n j) - len ((s.t n).lo j)))
      PackFull.ultra (𝓝 (s.m i * len (d.lift i X))) :=
  ((d.r i).len_lift (h.good i)).congr fun n =>
    s.sum_pack i n (fun j => len (X n j) - len ((s.t n).lo j))

lemma gap_lift (h : s.Inside X) (k : s.Inside Y) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, gap (X n j) (Y n j))
      PackFull.ultra (𝓝 (s.m i * gap (d.lift i X) (d.lift i Y))) := by
  rw [gap_eq, ← d.lift_inf i h k, mul_sub]
  refine ((d.len_lift i h).sub (d.len_lift i (h.inf k))).congr fun n => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sub_sub_sub_cancel_right, gap_eq]; rfl

end Duo
/-- Grade a varying input. -/
def seq (x : ℕ → FoldedSqFull.states S.toFoldedSqFull) : s.Family := fun n j => (s.t n).gr j (x n)

/-- Grade a fixed input. -/
abbrev flat (a : FoldedSqFull.states S.toFoldedSqFull) := s.seq (fun _ => a)

lemma inside (x) : s.Inside (s.seq x) :=
  ⟨fun n _ => (s.t n).P.lo_le_gr .., fun n _ => (s.t n).P.gr_le_hi ..⟩

lemma tends_pay (x) :
    Tendsto (fun n => sqPay S.toFoldedSqFull (s.t n).Q x) atTop (𝓝 (sqPay S.toFoldedSqFull Q x)) :=
  tendsto_finsetSum _ (fun v _ =>
    ((tendsto_pi_nhds.mp s.approx v).pair tendsto_const_nhds).const_mul _)

lemma lower_nice {a : FoldedSqFull.states S.toFoldedSqFull} (h : S.Nice a.val) :
    s.Lower (s.flat a)
      (sqPay S.toFoldedSqFull Q (indic a) - S.tape.ht a.val - pair (sqExactPrice S.toFoldedSqFull s.active Q) (indic a)) where
  toInside := s.inside _
  nice n _ := (s.t n).nice_gr h _
  bound := ⟨_, ((s.tends_pay _).sub tendsto_const_nhds).sub (s.upper.pair tendsto_const_nhds),
    fun n => (s.t n).le_test h⟩

lemma lower_level {a} (h : MeterLevel S.meter (Set.range e) a) :
    s.Lower (s.flat a) 0 where
  toInside := s.inside _
  nice n _ := (s.t n).nice_gr (sq_nice_of_cheap S.toFoldedSqFull (sq_cheap_level S h)) _
  bound := by
    have t := ((AR.tendsto_len s.tends_price).sub (AR.tendsto_len s.upper)).mul_const (len a)
    rw [sub_self, zero_mul] at t
    exact ⟨_, t, fun n => (s.t n).score_level h⟩

private lemma split_levels {a b X} (ha : MeterLevel S.meter (Set.range e) a)
    (hb : MeterLevel S.meter (Set.range e) b) (c : IsCompl a b) (h : SilentE S e X) :
    (a ⊓ X) ⊔ (b ⊓ X) = X := by
  refine eq_of_len_eq (sup_le inf_le_right inf_le_right) ?_
  have k := len_val (a ⊓ X) (b ⊓ X)
  rw [(c.disjoint.mono inf_le_left inf_le_left).eq_bot, len_bot, zero_add] at k
  rw [k, inf_comm, inf_comm b, h.prod ha, h.prod hb, ← mul_add, ← len_val,
    c.inf_eq_bot, c.sup_eq_top, len_bot, zero_add, len_top, sq_total_states' S, mul_one]

lemma cover {a b} (ha : MeterLevel S.meter (Set.range e) a)
    (hb : MeterLevel S.meter (Set.range e) b) (c : IsCompl a b) :
    s.flat a ⊔ s.flat b = fun n => (s.t n).hi := by
  funext n j
  change (_ ⊔ _) ⊔ (_ ⊔ _) = _
  rw [sup_sup_sup_comm, split_levels ha hb c ((s.t n).silent_hi j), sup_idem,
    sup_eq_left.mpr ((s.t n).P.lo_le_hi j)]

lemma motion (g a) :
    s.flat (S.toFoldedSqFull.motion (Ops.gateRename e g) a) =
      fun n j => S.toFoldedSqFull.motion (Ops.gateRename e g) (s.flat a n j) := by
  funext n j
  change _ = S.toFoldedSqFull.motion _ ((_ ⊓ _) ⊔ _)
  rw [OrderIso.map_sup, OrderIso.map_inf, ((s.t n).silent_hi j).motion, ((s.t n).silent_lo j).motion]
  rfl

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)

lemma gap_seq {x y : ℕ → FoldedSqFull.states S.toFoldedSqFull} {a b} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    gap (d.lift i (s.seq x)) (d.lift i (s.seq y)) ≤ (s.m i)⁻¹ * gap a b :=
  (le_inv_mul_iff₀ (s.pos i)).mpr (le_of_tendsto_of_tendsto' (d.gap_lift i
    (s.inside x) (s.inside y)) ((AR.tendsto_gap hx hy).mono_left ultra_le)
    fun n => (s.t n).P.sum_gap_gr ..)

lemma push : Push (s.m i)⁻¹ (fun a => d.lift i (s.flat a)) where
  nonneg := (inv_pos.mpr (s.pos i)).le
  bot := (congrArg _ (funext fun n => funext fun j => (s.t n).P.gr_bot j)).trans (d.lift_lo i)
  top := (congrArg _ (funext fun n => funext fun j => (s.t n).P.gr_top j)).trans (d.lift_hi i)
  gap_le _ _ := d.gap_seq i tendsto_const_nhds tendsto_const_nhds

lemma mem_states (a) : d.lift i (s.flat a) ∈ FoldedSqFull.states (d.out i) :=
  by
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
      ((sq_mem_states_iff S.toFoldedSqFull).mp a.property)
    let v : ℕ → FoldedSqFull.states S.toFoldedSqFull :=
      fun n => ⟨u n, sq_nice_mem_states _ (hu n)⟩
    have tv : Tendsto v atTop (𝓝 a) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ht
    have hc : Continuous (fun a => d.lift i (s.flat a)) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨_, (d.push i).nonneg⟩) (push_dist_le (d.push i))).continuous
    apply (sq_mem_states_iff _).mpr
    exact mem_closure_of_tendsto ((hc.tendsto _).comp tv)
      (.of_forall fun n => d.nice_lift i (s.lower_nice (a := v n) (hu n)))

def g (a : FoldedSqFull.states S.toFoldedSqFull) : FoldedSqFull.states (d.out i) := ⟨_, d.mem_states i a⟩

lemma lift_seq {x : ℕ → FoldedSqFull.states S.toFoldedSqFull} {a} (hx : Tendsto x atTop (𝓝 a)) :
    d.lift i (s.seq x) = (d.g i a).val := by
  have p := d.gap_seq i hx (tendsto_const_nhds (x := a))
  have q' := d.gap_seq i (tendsto_const_nhds (x := a)) hx
  rw [gap_self, mul_zero] at p q'
  exact le_antisymm (gap_eq_zero.mp (le_antisymm p (gap_nonneg ..)))
    (gap_eq_zero.mp (le_antisymm q' (gap_nonneg ..)))

lemma rank (a) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, (s.t n).P.mass j a)
      PackFull.ultra (𝓝 (s.m i * len (d.g i a))) :=
  d.len_lift i (s.inside (fun _ => a))

lemma len_level {a} (ha : MeterLevel S.meter (Set.range e) a) :
    len (d.g i a) = len a := by
  apply mul_left_cancel₀ (s.pos i).ne'
  refine tendsto_nhds_unique (d.rank i a) ?_
  simp_rw [TurnE.mass_level _ _ ha, ← Finset.sum_mul]
  exact ((s.mass i).mono_left ultra_le).mul_const _

lemma split (a) : len (H ⊓ a) = len H * len (d.g true a) := by
  apply mul_left_cancel₀ (s.pos true).ne'
  rw [mul_left_comm _ (len H)]
  exact tendsto_nhds_unique ((s.split a).mono_left ultra_le)
    ((d.rank true a).const_mul (len H))

def grading : GradingE S e where
  out := d.out
  wt := s.wt
  pos := s.wt_pos
  sum_one := s.sum_one
  g := d.g
  mono i := fun _ _ h => push_mono (d.push i) h
  top i := Subtype.ext (d.push i).top
  len_eq a := by
    refine tendsto_nhds_unique
      (s.combine (f := fun n j => (s.t n).P.mass j a) (fun i => d.rank i a)) ?_
    simp_rw [PavingE.sum_mass]
    exact tendsto_const_nhds
  gate i k a := Subtype.ext (by
    rw [sq_motion_val]
    exact (congrArg (d.lift i) (s.motion k a)).trans (d.lift_motion i (s.inside (fun _ => a)) k))
  cheap i {_} ha := d.cheap_lift i (s.lower_level ha)
  len_level i := d.len_level i
  cover i {a b} ha hb c := Subtype.ext (by
    change d.lift i (s.flat a) ⊔ d.lift i (s.flat b) = ⊤
    rw [← d.lift_sup i (s.inside _) (s.inside _), s.cover ha hb c, d.lift_hi])

end Duo
end SpinE
end SpinTransport
end Conjectures.Bsd.ShaOpsV2MainAux

end
end

end
/-! ### End original module OpsSpinAndGrading -/

/-! ### Begin original module OpsFeeFull -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Exact and Fee/Monotone,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux
open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain

variable {D : Script} [TapeTheoryFull]

open Conjectures.Bsd.ShaAvCoarseV1 (Unram)
open Stage Stage.Obj Tower WC
theorem feeOrtho (S : SquareFull D) (s : S.menu) :
    Ortho (fun σ : D.Br => (S.slot s).pr {σ}) ∧
      ∑ σ : D.Br, (S.slot s).pr {σ} = (S.slot s).obj.id := by
  constructor
  · refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ}),
        sc_proj_mul_singleton,
        ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  · classical
    have a : ∀ F : Finset D.Br, scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ F, scriptProj D {σ}) = ∑ σ ∈ F, (S.slot s).pr {σ} := fun F => by
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          simp; have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a F ha ihF =>
        have hr : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ F, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ihF.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hr, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (sc_rat_proj D {a}) ihF.1, ihF.2]
    have h := (a Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h; exact h.symm



variable (S : FoldedSqFull D)

theorem feeLenView (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) :
    len (S.view s X) = s.val.width * len X := by
  obtain ⟨h, he⟩ := feeOrtho S.toSquareFull s
  rw [h.len_eq_sum he (S.tie.split s hx),
      show (∑ σ : D.Br, len (((S.slot s).pr {σ}).map (S.view s X))) =
        ∑ _ : D.Br, s.val.width / Conjectures.Bsd.ShowCurtain.scriptGFixed D * len X from
        Finset.sum_congr rfl fun σ _ => S.tie.len_branch s σ hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_eq_scriptGFixed]
  field_simp [(Conjectures.Bsd.ShowCurtain.scriptGFixed_pos D).ne']

theorem feeGapView (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    gap (S.view s X) (S.view s Y) = s.val.width * gap X Y := by
  have hg := (S.tie.grade hx hy (op_is_good_one D)).1
  have h := (S.tie.show_grade s hx hy (op_is_good_one D)).1
  have hv : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, show Hom.comap (1 : Hom S.tape.Reg S.tape.Reg) Y = Y from
    Cut.ext fun _ => Iff.rfl] at hg h
  rw [hv, show Hom.comap (1 : Hom (S.slot s).obj (S.slot s).obj) (S.view s Y) = S.view s Y from
    Cut.ext fun _ => Iff.rfl] at h
  rw [gap, gap, ← h, feeLenView S s hx, feeLenView S s hg, mul_sub]

theorem feeMove (X : S.tape.Cut) (c : ℝ) :
    ∃ m : Move D.K S.tape.Cut, m.X = X ∧ Unram D.K m.v.1 ∧ c < moveCost S.tape m := by
  let q := Script.otherPrime D ⟨2, Nat.prime_two⟩
  have hne : (Finset.univ : Finset (VPlace D.K q)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have := sum_VPlaceWeight (K := D.K) (p := q)
    rw [he, Finset.sum_empty] at this
    norm_num at this
  obtain ⟨v, _⟩ := hne
  have hp := VPlaceWeight_pos v
  refine ⟨⟨⟨q,v⟩,(|c|+1) / VPlaceWeight v, div_nonneg (by positivity) hp.le, X⟩,
    rfl, Script.unram_otherPrime D _, ?_⟩
  change c < VPlaceWeight v * ((|c|+1) / VPlaceWeight v)
  rw [mul_div_cancel₀ _ hp.ne']
  linarith [le_abs_self c]

theorem feeLeak (B : S.tape.Hist) (m : Move D.K S.tape.Cut) (hm : S.tape.Small m.X)
    {w : ℝ} {Y : S.tape.Cut} (oy : S.tape.Opt (m :: B) w Y) :
    (moveCost S.tape m - w) * gap Y m.X ≤ S.tape.deg B (m.X ⊔ Y) - S.tape.deg B m.X := by
  have hg := S.tape_valid.delay_good (m :: B)
  have hs : S.tape.deg (m :: B) m.X + S.tape.deg (m :: B) Y ≤
      S.tape.deg (m :: B) (m.X ⊓ Y) + S.tape.deg (m :: B) (m.X ⊔ Y) := hg.super hm oy.1
  have hi : S.tape.deg (m :: B) (m.X ⊓ Y) + w * len (m.X ⊓ Y) ≤
      S.tape.deg (m :: B) Y + w * len Y := (hg.bound (hg.inf hm oy.1) w).trans_eq oy.2.symm
  have ha : S.tape.Adm m.X := subset_closure hm
  rw [tape_deg_cons_of_ge S.tape S.tape_valid ha ha le_rfl,
      tape_deg_cons_of_ge S.tape S.tape_valid (subset_closure (hg.sup hm oy.1)) ha le_sup_left] at hs
  rw [gap, inf_comm]
  unfold moveCost
  linear_combination hs + hi - (VPlaceWeight m.v.2 * m.d) * len_val m.X Y

theorem feeEvSat {X : S.tape.Cut} (hx : S.Fine X) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (S.tape.sat X w) ≤ S.view s X := by
  let A := (S.ev s w).map (S.tape.sat X w)
  by_contra h
  have hp : 0 < gap A (S.view s X) :=
    lt_of_le_of_ne (gap_nonneg ..) (Ne.symm fun e => h (gap_eq_zero.mp e))
  let c := -S.tape.deg [] X
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (max w (w + s.val.width * c / gap A (S.view s X)))
  have hw := (le_max_left _ _).trans_lt hc
  have hd := (le_max_right _ _).trans_lt hc
  have hms : S.tape.Small m.X := hm.symm ▸ hx.small
  let Y := S.tape.hn [m] w
  have hy : S.tape.Opt [m] w Y := delay_opt_leader (S.tape_valid.delay_good _) _
  have ha : History.Active [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hu
  have hg : History.On S.Good [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; rw [hm]; exact hx.good
  have le : A ≤ S.view s Y := by
    have hs := S.tape_valid.sol_cons (m := m) hms [] w
    rw [hm, TapeFull.sec, S.tape_valid.sol_nil, Pi.top_apply, top_inf_eq] at hs
    exact ((S.ev s w).map_mono hs).trans (S.tie.ev_le ha hg s w)
  have lk := feeLeak S [] m hms hy
  rw [hm] at lk
  have hn := tape_ht_nonneg S.tape S.tape_valid ((S.tape_valid.delay_good []).sup hx.small hy.1)
  have hb : (moveCost S.tape m - w) * gap Y X ≤ c :=
    lk.trans (by
      rw [deg_nil_fixed S (X ⊔ Y)]
      unfold c
      linarith only [hn])
  have hk := gap_mono_left le (S.view s X)
  rw [feeGapView S s (S.tie.good_hn ha hg w) hx.good] at hk
  have hpos : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hf := (mul_le_mul_of_nonneg_left hk (sub_pos.mpr hw).le).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hb hpos.le))
  exact (not_lt_of_ge hf) ((div_lt_iff₀ hp).mp (by linarith))


/-- An extra move of cost greater than w - a forces all sections at w
    into the original optimizer. -/
theorem feeSolEq (B : S.tape.Hist) {a w : ℝ} (m : Move D.K S.tape.Cut)
    (ox : S.tape.Opt B a m.X) (hc : w - a < moveCost S.tape m) :
    S.tape.sol (m :: B) w = S.tape.sec B m.X w := by
  let Y := S.tape.hn (m :: B) w
  have oy : S.tape.Opt (m :: B) w Y := delay_opt_leader (S.tape_valid.delay_good _) _
  have hl := feeLeak S B m ox.1 oy
  have hu : S.tape.deg B (m.X ⊔ Y) + a * len (m.X ⊔ Y) ≤ S.tape.deg B m.X + a * len m.X :=
    ((S.tape_valid.delay_good B).bound ((S.tape_valid.delay_good B).sup ox.1 oy.1) a).trans_eq ox.2.symm
  have hgap : gap Y m.X = len (m.X ⊔ Y) - len m.X := by
    rw [gap, inf_comm]; linarith only [len_val m.X Y]
  have hh : (moveCost S.tape m - (w - a)) * gap Y m.X ≤ 0 := by
    rw [hgap] at hl ⊢
    linarith only [hl, hu]
  have hle := gap_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hc)) (gap_nonneg ..))
  have hs : S.tape.sat Y ≤ S.tape.sat m.X :=
    S.tape_valid.le_sat (S.tape_valid.module_sat Y) (S.tape_valid.deg_sat Y)
      ((S.tape_valid.generic_sat_le Y).trans hle)
  exact le_antisymm (le_inf (S.tape_valid.sol_anti m B w)
    ((tape_opt_sol_le_sat S.tape S.tape_valid oy le_rfl).trans (hs w)))
    (S.tape_valid.sol_cons ox.1 B w)

theorem feeEvOpt {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a w : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (s : S.menu) (hw : a + s.val.width ≤ w) :
    (S.ev s w).map (S.tape.sec B X w) = S.view s X := by
  have hw0 : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (w - a)
  subst X
  have ha : History.Active (m :: B) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hu
    · exact h.active i hi
  have hg : History.On S.Good (m :: B) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hx.good
    · exact (h.fine i hi).good
  have hk := S.tie.ev_kernel ha hg s w
  rw [feeSolEq S B m ox hc, feeSolEq S B m ox (show w - s.val.width - a < _ by linarith)] at hk
  apply eq_of_len_eq (((S.ev s w).map_mono (tape_sec_le_sat S.tape B _ w)).trans (feeEvSat S hx s w))
  have hr := (S.ev s w).rank (S.tape.sec B m.X w)
  rw [hk, tape_len_sec_opt S.tape S.tape_valid B ox (show a ≤ w by linarith),
    tape_len_sec_opt S.tape S.tape_valid B ox (le_sub_iff_add_le.mpr hw)] at hr
  rw [feeLenView S s hx.good]
  linarith only [hr]


theorem feeReady {B : S.tape.Hist} (h : FoldedValidFull S B) :
    ScReady S.toSquareFull S.Good S.view B where
  toScCurrent := feeCurrent S B h
  small m hm := (h.fine m hm).small
  cover m hm := feeEvSat S (h.fine m hm)

theorem feeQuoteOpt (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a w : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (s : S.menu) (hw : a + s.val.width ≤ w) :
    Quote (scCharged S.toSquareFull S.view B s w) (S.view s X) 0 0 := by
  have H := feeReady S h
  erw [← feeEvOpt S h hx ox s hw]
  have hneut : (S.V w).deg (S.tape.sec B X w) = 0 := by
    obtain ⟨m, hm, -, hc⟩ := feeMove S X (w - a)
    subst X
    rw [← feeSolEq S B m ox hc]
    exact S.tape_valid.deg_sol _ _
  have hsol_good : (S.V w).Good (S.tape.sec B X w) := by
    change (S.V w).deg (S.tape.sec B X w) ≠ ⊥
    rw [hneut]; exact WithBot.coe_ne_bot
  let incl : Obj.Hom ((S.V w).sub (S.tape.sec B X w) hsol_good).obj (S.V w).obj :=
    (S.tape.sec B X w).incl
  let compEv : Obj.Hom ((S.V w).sub (S.tape.sec B X w) hsol_good).obj ((S.slot s).can w).obj :=
    (S.ev s w).comp incl
  have hInt0 : ((S.V w).sub (S.tape.sec B X w) hsol_good).Integral ((S.slot s).can w) compEv := by
    show ((S.V w).sub (S.tape.sec B X w) hsol_good).Fee ((S.slot s).can w) compEv 0
    have h1 := Bundle.Fee.comp (S.ev_integral s w) ((S.V w).integral_incl (S.tape.sec B X w) hsol_good)
    rwa [add_zero] at h1
  have hInt : ((S.V w).sub (S.tape.sec B X w) hsol_good).Integral (scCharged S.toSquareFull S.view B s w) compEv :=
    wc_integral_modify_right hInt0 fun u => by
      have hs : ((S.V w).sub (S.tape.sec B X w) hsol_good).Sync ((S.slot s).can w) compEv u _ :=
        ((WC.Bundle.Fee.specialize (S.ev_integral s w) u).sync).comp
          (((S.V w).spec_incl (S.tape.sec B X w) hsol_good u).sync)
      rw [hs.hot]
      exact fun x hx => scReady_pass_ev hfull H s u w hx ((S.V w).red_mono u (tape_sec_le_sol S.tape B X w) x.property)
  have hsub_top : ((S.V w).sub (S.tape.sec B X w) hsol_good).Neutral ⊤ :=
    (Sound.deg_sub (S.V w) (S.tape.sec B X w) hsol_good ⊤).trans
      (by rw [Hom.map_top, Cut.range_incl]; exact hneut)
  have hsub_neut : ((S.V w).sub (S.tape.sec B X w) hsol_good).Semistable :=
    ⟨hsub_top, fun Z =>
      (Sound.deg_sub (S.V w) (S.tape.sec B X w) hsol_good Z).trans_le
        ((S.neutral w).le (incl.map Z))⟩
  have hq := (wc_semistable_quote hsub_neut hsub_top).map hInt
  have hmap_eq : compEv.map ⊤ = (S.ev s w).map (S.tape.sec B X w) := by
    change ((S.ev s w).comp incl).map ⊤ = _
    rw [Hom.comp_map, Hom.map_top]
    congr 1
    exact Cut.range_incl _
  exact hmap_eq ▸ hq



end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeFull -/

/-! ### Begin original module OpsFeeWidth -/
section

/- Copyright (c) 2026 Contributors. SPDX-License-Identifier: Apache-2.0
Adapted from ShowCurtain/FsCharged.lean and openai/math ShaFiniteness/Fs
at 25d68c071b4859f800ddbe07a3d51f37830104d2. Specialize the index
decomposition to views to track degree at arbitrary width. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux.FeeWidth
open Conjectures.Bsd.ShowCurtain
open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj Tower WC
private theorem lat_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem cut_ext_fg {C : Stage} {X : C.Obj} {U V : X.Cut}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem sub_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {U V : T.Sub}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem linear_of_monotone_add (f : ℝ →+ ℝ) (hf : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hrat : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := fun q => by
    have h1 : (q.den : ℝ) * f (q : ℝ) = (q.num : ℝ) * f 1 := by
      have hden : (q.den : ℕ) • f (q : ℝ) = f ((q.den : ℕ) • (q : ℝ)) := (map_nsmul f _ _).symm
      have hnum : (q.num : ℤ) • f 1 = f ((q.num : ℤ) • (1 : ℝ)) := (map_zsmul f _ _).symm
      rw [nsmul_eq_mul] at hden
      rw [zsmul_eq_mul] at hnum
      rw [hden, hnum]
      congr 1
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_def]
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      field_simp [hd]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have h2 : f (q : ℝ) = f 1 * ((q.num : ℝ) / (q.den : ℝ)) := by
      field_simp [hd]; linarith
    rwa [← Rat.cast_def] at h2
  have hpos : 0 ≤ f 1 := by simpa using hf (zero_le_one : (0 : ℝ) ≤ 1)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (show x < x + ε / (f 1 + 1) by
      exact lt_add_of_pos_right _ (div_pos hε (by linarith)))
    have h1 : f x ≤ f 1 * (q : ℝ) := (hf hxq.le).trans_eq (hrat q)
    have h2 : f 1 * (q : ℝ) ≤ f 1 * x + ε := by
      have hlt : f 1 * ((q : ℝ) - x) ≤ f 1 * (ε / (f 1 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      have hle : f 1 * (ε / (f 1 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < f 1 + 1)]; nlinarith
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hqgt, hqx⟩ := exists_rat_btwn (show x - ε / (f 1 + 1) < x by
      exact sub_lt_self _ (div_pos hε (by linarith)))
    have h1 : f 1 * (q : ℝ) ≤ f x := (hrat q).symm.trans_le (hf hqx.le)
    have h2 : f 1 * x ≤ f 1 * (q : ℝ) + ε := by
      have hlt : f 1 * (x - (q : ℝ)) ≤ f 1 * (ε / (f 1 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      have hle : f 1 * (ε / (f 1 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < f 1 + 1)]; nlinarith
      linarith
    linarith

private theorem flow_shift_add {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x y : ℝ) (L : T.Lat) :
    F.shift (x + y) L = F.shift x (F.shift y L) :=
  lat_ext_fg fun z => by
    change F.act (-(x + y)) z ∈ L ↔ F.act (-y) (F.act (-x) z) ∈ L
    have he : F.act (-(x + y)) = (F.act (-y)).comp (F.act (-x)) := by
      rw [← F.add]; congr 1; ring
    rw [he]; rfl

private theorem flow_shift_zero {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (L : T.Lat) :
    F.shift 0 L = L :=
  lat_ext_fg fun z => by
    change F.act (-0) z ∈ L ↔ z ∈ L
    rw [neg_zero, F.zero]; rfl

private theorem flow_shift_down {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x t : ℝ) (L : T.Lat) :
    F.shift x (L.down t) = (F.shift x L).down t :=
  lat_ext_fg fun z => by
    obtain ⟨y, rfl⟩ := (T.roll t).surjective z
    change F.act (-x) (T.roll t y) ∈ L.down t ↔ T.roll t y ∈ (F.shift x L).down t
    rw [(F.act (-x)).map_roll, Lat.roll_mem_down, Lat.roll_mem_down]
    rfl

private theorem flow_shift_le {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {x : ℝ} {L K : T.Lat} :
    F.shift x L ≤ K ↔ (F.act x).Sends L K := by
  constructor
  · intro h z hz
    exact h (by
      change F.act (-x) (F.act x z) ∈ L
      have : (F.act (-x)).comp (F.act x) = T.id := by
        rw [← F.add, neg_add_cancel, F.zero]
      rwa [show F.act (-x) (F.act x z) = ((F.act (-x)).comp (F.act x)) z from rfl, this])
  · intro h z hz
    have : (F.act x).comp (F.act (-x)) = T.id := by
      rw [← F.add, add_neg_cancel, F.zero]
    have hy : F.act x (F.act (-x) z) ∈ K := h hz
    change ((F.act x).comp (F.act (-x))) z ∈ K at hy
    rwa [this] at hy

private theorem flow_idx_shift_self {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L K : T.Lat) :
    U.idx (F.shift x L) (F.shift x K) = U.idx L K := by
  have h1 := (F.iso x).idx_sub U L K
  have hs : (F.iso x).sub U = U := sub_ext_fg fun z => by
    constructor
    · intro hz
      have := h x _ hz
      change ((F.act x).comp (F.act (-x))) z ∈ U at this
      rwa [← F.add, add_neg_cancel, F.zero] at this
    · exact fun hz => h (-x) z hz
  rw [hs] at h1
  exact h1

theorem flow_idx_shift {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L : T.Lat) :
    U.idx L (F.shift x L) = F.response U * x := by
  have hlat : ∀ y L' K', U.idx L' (F.shift y L') = U.idx K' (F.shift y K') := fun y L' K' => by
    have a := U.idx_add L' K' (F.shift y L')
    have b := U.idx_add K' (F.shift y K') (F.shift y L')
    rw [flow_idx_shift_self F h y K' L', U.idx_comm K' L'] at b
    linarith
  let f : ℝ →+ ℝ :=
    { toFun := fun y => U.idx 0 (F.shift y 0)
      map_zero' := by rw [flow_shift_zero, Sub.idx_self]
      map_add' := fun a b => by
        rw [← U.idx_add 0 (F.shift a 0), flow_shift_add, flow_idx_shift_self F h] }
  have mono : Monotone f := by
    obtain ⟨K, hK⟩ := F.pos
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ U.idx 0 (F.shift (b - a) 0)
    rw [hlat (b - a) 0 K]
    exact U.idx_nonneg ((flow_shift_le F).mpr (hK _ (sub_nonneg.mpr hab)))
  rw [hlat x L 0]
  exact linear_of_monotone_add f mono x

section
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
theorem board_cal_idx_shift (P : Board D W s) {X : P.obj.Cut}
    (hc : P.Cal X) (u : FinPlace D.K) (x : ℝ) (L : (P.loc u).Lat) :
    (P.red u X).idx L (boardShift P u x L) = s.rate * len X * x := by
  obtain ⟨Fu, hFu_act, hFu_resp⟩ := hc.eq u
  have hFu_eq : Fu = boardFlow P u := by
    have hact : Fu.act = (boardFlow P u).act := funext hFu_act
    cases Fu
    dsimp only [boardFlow] at hact
    subst hact
    rfl
  rw [hFu_eq] at hFu_resp
  have hidx := flow_idx_shift (boardFlow P u)
    (fun d _ hx => (P.sync (sc_rat_lift D (sc_rat_pow D u.1 d)) 0 0 u).carries (hc.stable u.1 d) hx)
    x L
  rw [show (boardFlow P u).response (P.red u X) =
    (P.red u X).idx 0 ((boardFlow P u).shift 1 0) from rfl] at hFu_resp
  exact hidx.trans (congrArg (· * x) hFu_resp)

private theorem vert_pow_comp (P : Board D W s) (q : Nat.Primes) (x y : ℝ) :
    (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q y)) =
      P.vert (scriptPow D q (x + y)) := by
  change (P.act _).comp (P.act _) = _
  rw [← P.act_mul (sc_rat_lift D (sc_rat_pow D q x)) (sc_rat_lift D (sc_rat_pow D q y)),
    show scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q y) =
      scriptLift D (scriptPow D q x * scriptPow D q y) from rfl,
    ← sc_pow_add]

private theorem vert_pow_inv_left (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q (-x)) (P.vert (scriptPow D q x) y) = y := by
  have h : (P.vert (scriptPow D q (-x))).comp (P.vert (scriptPow D q x)) = P.obj.id := by
    rw [vert_pow_comp, neg_add_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

private theorem vert_pow_inv_right (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q x) (P.vert (scriptPow D q (-x)) y) = y := by
  have h : (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q (-x))) = P.obj.id := by
    rw [vert_pow_comp, add_neg_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

end
variable {D : Script} [TapeTheoryFull]
private theorem sc_ortho_pr (S : SquareFull D) (s : S.menu) :
    Ortho (fun σ : D.Br => (S.slot s).pr {σ}) ∧
      ∑ σ : D.Br, (S.slot s).pr {σ} = (S.slot s).obj.id := by
  constructor
  · refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ}),
        sc_proj_mul_singleton,
        ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  · classical
    have a : ∀ F : Finset D.Br, scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ F, scriptProj D {σ}) = ∑ σ ∈ F, (S.slot s).pr {σ} := fun F => by
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          simp; have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a F ha ihF =>
        have hr : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ F, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ihF.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hr, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (sc_rat_proj D {a}) ihF.1, ihF.2]
    have h := (a Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h; exact h.symm

private theorem sc_view_eq_iSup_branch {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X) :
    view s X = ⨆ σ : D.Br, (S.slot s).branch σ (view s X) := by
  classical
  obtain ⟨hortho, hsum⟩ := sc_ortho_pr S s
  have hle : (⨆ σ : D.Br, (S.slot s).branch σ (view s X)) ≤ view s X :=
    iSup_le (H.split s hx)
  refine (eq_of_len_eq hle ?_).symm
  have hsum_len := hortho.len_eq_sum hsum (H.split s hx)
  have hge : ∑ σ : D.Br, len ((S.slot s).branch σ (view s X)) ≤
      len (⨆ σ : D.Br, (S.slot s).branch σ (view s X)) := by
    let F := (Finset.univ : Finset D.Br)
    suffices ∀ (A : Finset D.Br),
        ∑ σ ∈ A, len ((S.slot s).branch σ (view s X)) ≤
          len (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) by
      have h := this F
      have hsup : (⨆ σ ∈ F, (S.slot s).branch σ (view s X)) = ⨆ σ : D.Br, (S.slot s).branch σ (view s X) :=
        le_antisymm (iSup₂_le fun σ _ => le_iSup (fun τ => (S.slot s).branch τ (view s X)) σ)
          (iSup_le fun σ => le_iSup₂ (f := fun τ _ => (S.slot s).branch τ (view s X)) σ (Finset.mem_univ σ))
      rwa [hsup] at h
    intro A
    induction A using Finset.induction_on with
    | empty => simp [Cut.len_bot]
    | @insert a A ha ihA =>
      rw [Finset.sum_insert ha, Finset.iSup_insert]
      have hdisj : (S.slot s).branch a (view s X) ⊓
          (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) = ⊥ := by
        refine le_bot_iff.mp fun z hz => ?_
        have h1 : z ∈ ((S.slot s).pr {a}).range := ((S.slot s).pr {a}).map_le_range _ hz.1
        obtain ⟨x, _, hx⟩ := h1
        have hpa : (S.slot s).pr {a} z = z := by
          rw [← hx]; exact DFunLike.congr_fun (hortho.sq a) x
        have h2 : (S.slot s).pr {a} z = 0 := by
          have hsub : (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) ≤ ((S.slot s).pr {a}).ker :=
            iSup₂_le fun σ hσ => fun w hw => by
              obtain ⟨y, _, hy⟩ := ((S.slot s).pr {σ}).map_le_range _ hw
              have hne : a ≠ σ := fun e => ha (e ▸ hσ)
              exact Hom.mem_ker.mpr (by rw [← hy]; exact DFunLike.congr_fun (hortho.mul hne) y)
          exact Hom.mem_ker.mp (hsub hz.2)
        rw [← hpa, h2]; rfl
      have hmod := len_val ((S.slot s).branch a (view s X))
        (⨆ σ ∈ A, (S.slot s).branch σ (view s X))
      rw [hdisj, Cut.len_bot, zero_add] at hmod
      linarith
  exact le_antisymm (len_mono hle) (hsum_len.le.trans hge)

theorem sc_view_stable_pow {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (q : Nat.Primes) (d : ℝ) :
    ((S.slot s).vert (scriptPow D q d)).Stable (view s X) := by
  change ((S.slot s).vert (scriptPow D q d)).map (view s X) ≤ view s X
  rw [sc_view_eq_iSup_branch H s hx, Hom.map_iSup]
  refine iSup_le fun σ => ?_
  have hst := (H.cal_branch s σ hx).stable q d
  exact hst.trans (le_iSup (fun τ => (S.slot s).branch τ (view s X)) σ)

set_option maxHeartbeats 1200000 in
theorem view_idx_shift_general {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut}
    (hx : Good X) (u : FinPlace D.K)
    {L : ((S.slot s).loc u).Lat}
    (hL : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends L L) (d : ℝ) :
    ((S.slot s).red u (view s X)).idx L (boardShift (S.slot s).toBoard u d L) =
      s.val.rate * len (view s X) * d := by
  classical
  let K := boardShift (S.slot s).toBoard u d L
  have hK : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends K K := fun σ x hx => by
    change (S.slot s).power u (-d) ((S.slot s).hot u (scriptProj D {σ}) x) ∈ L
    have hc : ((S.slot s).power u (-d)).comp ((S.slot s).hot u (scriptProj D {σ})) =
        ((S.slot s).hot u (scriptProj D {σ})).comp ((S.slot s).power u (-d)) := by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 (-d))) (sc_rat_proj D {σ}),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_lift D (sc_rat_pow D u.1 (-d)))]
      congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D u.1 (-d)) _).eq
    rw [show ((S.slot s).power u (-d)) (((S.slot s).hot u (scriptProj D {σ})) x) =
      ((S.slot s).hot u (scriptProj D {σ})) (((S.slot s).power u (-d)) x) from DFunLike.congr_fun hc x]
    exact hL σ hx
  obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
  have hsplit_g := H.split s hx
  have hbr_cal := fun σ => H.cal_branch s σ hx
  have hlen_split : ∀ (A B : ((S.slot s).loc u).Lat)
      (hA : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends A A)
      (hB : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends B B),
      len (((S.slot s).red u (view s X)).cut A B) =
        ∑ σ : D.Br, len (((S.slot s).red u ((S.slot s).branch σ (view s X))).cut A B) := by
    intro A B hA hB
    let p : D.Br → Obj.Hom (A.window B) (A.window B) := fun σ =>
      ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
    have hmul_p : ∀ σ τ, ((S.slot s).hot u (scriptProj D {σ})).comp
        ((S.slot s).hot u (scriptProj D {τ})) =
        (S.slot s).hot u (scriptProj D {σ} * scriptProj D {τ}) := fun σ τ =>
      (board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_proj D {τ})).symm
    have hsum_hot : ∀ (F : Finset D.Br) (z : ((S.slot s).loc u).α),
        (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z =
          ∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ}) z := fun F z => by
      induction F using Finset.induction_on with
      | empty =>
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        rw [Finset.sum_empty, Finset.sum_empty]
        exact DFunLike.congr_fun (left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])) z
      | @insert a F ha ihF =>
        have hrat_F : scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        have hrat_ins : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          have heq_ins : scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ} =
              ∑ σ ∈ insert a F, scriptProj D {σ} := (Finset.sum_insert ha).symm
          rw [heq_ins]
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ insert a F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          board_hot_add (S.slot s).toBoard u (sc_rat_proj D {a}) hrat_F hrat_ins]
        change (S.slot s).hot u (scriptProj D {a}) z + (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z = _
        rw [ihF]
    have hsum_hot_apply : ∀ z : ((S.slot s).loc u).α,
        ∑ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})) z = z := fun z => by
      have h1 := hsum_hot Finset.univ z
      rw [sc_sum_proj] at h1
      have hhot_one : (S.slot s).hot u 1 = ((S.slot s).loc u).id := by
        have hsync := (S.slot s).sync (fun _ => op_rat_one) 0 0 u
        rw [show (S.slot s).act (fun _ => 1) = (S.slot s).obj.id from (S.slot s).act_one] at hsync
        exact DFunLike.ext _ _ fun a =>
          ((board_sync_id (S.slot s).toBoard u 0 0 a ((S.slot s).hot u 1 a)).mp
            ((hsync a ((S.slot s).hot u 1 a)).mpr rfl)).symm
      rw [hhot_one] at h1
      exact h1.symm
    have hpo : Ortho p :=
      ⟨fun σ => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x)) = _
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have hsq : scriptProj D {σ} * scriptProj D {σ} = scriptProj D {σ} := by
          funext ρ; simp only [Pi.mul_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ <;> simp [hρ]
        exact DFunLike.congr_fun ((hmul_p σ σ).trans (congrArg ((S.slot s).hot u) hsq)) x.1,
       fun {σ τ} hne => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {τ})).win (hA τ) (hB τ) (A.cls B x)) = 0
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls, ← map_zero (A.cls B)]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        have hz : (S.slot s).hot u 0 = 0 :=
          left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])
        have hmul0 : scriptProj D {σ} * scriptProj D {τ} = 0 := by
          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ
          · subst ρ; simp [hne]
          · simp [hρ]
        have heq := DFunLike.congr_fun ((hmul_p σ τ).trans (congrArg ((S.slot s).hot u) hmul0)) x.1
        rw [hz] at heq; exact heq⟩
    have hps : ∑ σ : D.Br, p σ = (A.window B).id := DFunLike.ext _ _ fun y => by
      obtain ⟨x, rfl⟩ := A.cls_surj B y
      have hsum_apply : ∀ (F : Finset D.Br) (z : A.window B),
          (∑ σ ∈ F, p σ) z = ∑ σ ∈ F, p σ z := fun F z => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihF]; rfl
      rw [hsum_apply]
      have hwin_eq : ∀ σ, p σ (A.cls B x) = A.cls B ⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ :=
        fun σ => Tower.Hom.win_cls ..
      simp only [hwin_eq, ← map_sum]
      refine congrArg (A.cls B) (Subtype.ext ?_)
      have hcoe_sum : ∀ (F : Finset D.Br),
          (∑ σ ∈ F, (⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ : A.sg)).val =
            ∑ σ ∈ F, ((S.slot s).hot u (scriptProj D {σ})) x.1 := fun F => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ihF]
      exact (hcoe_sum Finset.univ).trans (hsum_hot_apply x.1)
    have hpmap : ∀ σ : D.Br, (p σ).map (((S.slot s).red u (view s X)).cut A B) =
        ((S.slot s).red u ((S.slot s).branch σ (view s X))).cut A B := fun σ =>
      cut_ext_fg fun z => by
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hw
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) ∈ _
          rw [Tower.Hom.win_cls]
          exact Sub.mem_cut.mpr ⟨⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩,
            ((S.slot s).sync (sc_rat_proj D {σ}) 0 0 u).carries le_rfl hx, rfl⟩
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hz
          refine ⟨A.cls B ⟨x.1, x.2⟩,
            Sub.mem_cut.mpr ⟨x, ((S.slot s).can 0).red_mono u (hsplit_g σ) hx, rfl⟩, ?_⟩
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) = A.cls B x
          rw [Tower.Hom.win_cls]
          refine congrArg (A.cls B) (Subtype.ext ?_)
          have hself : ((S.slot s).hot u (scriptProj D {σ})) x.1 = x.1 := by
            calc ((S.slot s).hot u (scriptProj D {σ})) x.1
                = ∑ τ : D.Br, ((S.slot s).hot u (scriptProj D {τ})) x.1 :=
                  (Finset.sum_eq_single (f := fun τ => ((S.slot s).hot u (scriptProj D {τ})) x.1)
                    σ (fun τ _ hne => by
                      have hcar : ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈
                          (S.slot s).red u ((S.slot s).branch τ ((S.slot s).branch σ (view s X))) :=
                        ((S.slot s).sync (sc_rat_proj D {τ}) 0 0 u).carries le_rfl hx
                      have hzero_br : (S.slot s).branch τ ((S.slot s).branch σ (view s X)) = ⊥ := by
                        rw [BAction.branch, BAction.branch, ← Hom.comp_map]
                        have hm' := (S.slot s).act_mul (sc_rat_proj D {τ}) (sc_rat_proj D {σ})
                        have hpr0 : scriptProj D {τ} * scriptProj D {σ} = 0 := by
                          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
                          by_cases hρ : ρ = τ
                          · subst ρ; simp [hne]
                          · simp [hρ]
                        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
                        have hz : (S.slot s).act 0 = 0 :=
                          left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
                        rw [← hm', hpr0, hz, Hom.zero_map]
                      rw [hzero_br] at hcar
                      change ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈ ((S.slot s).can 0).red u ⊥ at hcar
                      rw [((S.slot s).can 0).red_bot] at hcar
                      exact hcar) (fun h => (h (Finset.mem_univ σ)).elim)).symm
              _ = x.1 := hsum_hot_apply x.1
          exact hself
    rw [hpo.len_eq_sum hps fun σ => by
      change (p σ).map (((S.slot s).red u (view s X)).cut A B) ≤ _
      rw [hpmap σ]; exact Sub.cut_mono (((S.slot s).can 0).red_mono u (hsplit_g σ)) ..]
    exact Finset.sum_congr rfl fun σ _ => congrArg len (hpmap σ)
  have hidx_split : ((S.slot s).red u (view s X)).idx L K =
      ∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (view s X))).idx L K := by
    simp only [Tower.Sub.idx, ← Finset.sum_div]
    rw [hlen_split L K hL hK, hlen_split K L hK hL, ← Finset.sum_sub_distrib]
  rw [hidx_split,
    show (∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (view s X))).idx L K) =
      ∑ σ : D.Br, s.val.rate * len ((S.slot s).branch σ (view s X)) * d from
      Finset.sum_congr rfl fun σ _ => board_cal_idx_shift (S.slot s).toBoard (hbr_cal σ) u d L,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [BAction.branch]
  rw [← hortho.len_eq_sum hsum_pr hsplit_g]

theorem view_idx_shift {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut}
    (hx : Good X) (u : FinPlace D.K) (hu : Unram D.K u.1)
    {L : ((S.slot s).loc u).Lat}
    (hL : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends L L) (d : ℝ) :
    ((S.slot s).red u (view s X)).idx L (boardShift (S.slot s).toBoard u d L) =
      s.val.rate * len (view s X) * d := by
  exact view_idx_shift_general H s hx u hL d

private theorem viewTilt {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (q : Nat.Primes) (hq : Unram D.K q) (x w : ℝ) :
    (boardTilt (S.slot s).toBoard w (sc_fiber D q) x).deg (view s X) =
      ((S.slot s).can w).deg (view s X) + ↑(-x * (s.val.rate * len (view s X))) := by
  let P := S.slot s
  have hdm := wc_deg_modify_sum (P.can w) (tiltBases P.toBoard (sc_fiber D q) x)
    (tiltBases_fin P.toBoard (sc_fiber D q) x) (sc_fiber D q)
    (fun u hu => ite_eq_right hu) (view s X)
  have hsum : ∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
      -x * (s.val.rate * len (view s X)) := by
    have hterm : ∀ u ∈ sc_fiber D q,
        (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
        -x * (s.val.rate * len (view s X)) := fun u hu => by
      rw [tiltBases, ite_eq_left hu, Sub.idx_comm,
        view_idx_shift H s hx u (by rw [(mem_sc_fiber D q u).mp hu]; exact hq)
          (L := P.base u) (fun σ => plate_sends_proj (S.full s) {σ} (by
            rw [(mem_sc_fiber D q u).mp hu]; exact hq)) x]
      ring
    calc ∑ u ∈ sc_fiber D q, scriptWt D u * _
        = ∑ u ∈ sc_fiber D q, scriptWt D u * (-x * (s.val.rate * len (view s X))) :=
          Finset.sum_congr rfl fun u hu => by rw [hterm u hu]
      _ = (∑ u ∈ sc_fiber D q, scriptWt D u) * (-x * (s.val.rate * len (view s X))) :=
          (Finset.sum_mul ..).symm
      _ = -x * (s.val.rate * len (view s X)) := by rw [sum_sc_fiber_wt, one_mul]
  exact hdm.trans (by
    change (P.can w).deg (view s X) + ↑(∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u)) = _
    rw [hsum])

private theorem integral_le_inj {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (hi : Function.Injective f) (X : A.obj.Cut) :
    A.deg X ≤ B.deg (f.map X) := by
  have h := wc_fee_grade hf X ⊥
  have hker : X ⊓ f.comap ⊥ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Obj.Cut.mem_bot.mpr (hi ((Obj.Cut.mem_bot.mp (Obj.Hom.mem_comap.mp hx.2)).trans (map_zero f).symm))
  rw [hker, Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add, sup_bot_eq,
    WithBot.coe_zero, add_zero] at h
  exact h

theorem viewDeg {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (w x : ℝ) :
    ((S.slot s).can (w + x)).deg (view s X) =
      ((S.slot s).can w).deg (view s X) + ↑(x * (s.val.rate * len (view s X))) := by
  let q := Script.otherPrime D ⟨2, Nat.prime_two⟩
  have hq : Unram D.K q := Script.unram_otherPrime D _
  let P := S.slot s
  have aux (a d : ℝ) : (P.can a).deg (view s X) ≤
      (P.can (a+d)).deg (view s X) + ↑(-d * (s.val.rate * len (view s X))) := by
    have he : (P.vert (scriptPow D q d)).map (view s X) = view s X := by
      refine le_antisymm (sc_view_stable_pow H s hx q d) ?_
      intro y hy
      exact ⟨P.vert (scriptPow D q (-d)) y, sc_view_stable_pow H s hx q (-d)
        ⟨y, hy, rfl⟩, vert_pow_inv_right P.toBoard q d y⟩
    have hh := integral_le_inj (plate_integral_twist P q d a)
      (Function.LeftInverse.injective (vert_pow_inv_left P.toBoard q d)) (view s X)
    erw [he, viewTilt H s hx q hq d (a+d)] at hh
    exact hh
  apply le_antisymm
  · refine (aux (w+x) (-x)).trans_eq ?_
    exact congrArg₂ (· + ·) (congrArg (fun z : ℝ => (P.can z).deg (view s X))
      (show w+x + -x = w by ring))
      (congrArg (fun z : ℝ => (↑(z * (s.val.rate * len (view s X))) : WithBot ℝ)) (neg_neg x))
  · refine (add_le_add_left (aux w x) _).trans_eq ?_
    rw [add_assoc, ← WithBot.coe_add, neg_mul, neg_add_cancel, WithBot.coe_zero, add_zero]

theorem modifiedDeg {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (w x : ℝ) (L : (S.slot s).Bases) (hL : ∀ᶠ u in cofinite, L u = (S.slot s).base u) :
    (((S.slot s).can (w+x)).modify L hL).deg (view s X) =
      (((S.slot s).can w).modify L hL).deg (view s X) +
        ↑(x * (s.val.rate * len (view s X))) := by
  erw [bundle_deg_modify ((S.slot s).can (w+x)) L hL (view s X),
    bundle_deg_modify ((S.slot s).can w) L hL (view s X), viewDeg H s hx w x, add_right_comm]
  <;> rfl

private theorem subPart_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K : T.Lat} (h : K ≤ L) :
    TapeFull.subPart U L K ≤ L :=
  fun _ hx => by
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact add_mem hy.1 (h hz)

private theorem subPart_mem_of_mem {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hx : x ∈ L) (hU : x ∈ U) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨x, ⟨hx, hU⟩, 0, zero_mem _, add_zero x⟩

private theorem subPart_mem_of_right {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hx : x ∈ K) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, x, hx, zero_add x⟩
private theorem sub_cut_eq_bot_of_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K : T.Lat} (h : L ≤ K) : U.cut L K = ⊥ :=
  le_bot_iff.mp fun _ hz => by
    obtain ⟨x, _, rfl⟩ := Sub.mem_cut.mp hz
    exact (Lat.cls_eq_zero ..).mpr (h x.2)
private theorem idx_part_bound {H : Stage} {M : H.Motion} {T : Tower M}
    {U V W : T.Sub} {L K : T.Lat} (hu : W ≤ U) (hv : W ≤ V) (h : K ≤ L) :
    V.idx L (TapeFull.subPart U L K) ≤ V.idx L K - W.idx L K := by
  let P := TapeFull.subPart U L K
  have hPL : P ≤ L := subPart_le U h
  have hKP : K ≤ P := fun _ hx => subPart_mem_of_right hx
  have hw : W.idx L P = 0 := by
    have he : W.cut L P = ⊥ := le_bot_iff.mp fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hz
      exact (Lat.cls_eq_zero ..).mpr (subPart_mem_of_mem x.2 (hu hx))
    rw [Sub.idx, he, sub_cut_eq_bot_of_le _ hPL, Cut.len_bot, Cut.len_bot, sub_self, zero_div]
  have hm : W.idx P K ≤ V.idx P K := by
    rw [Sub.idx, Sub.idx, sub_cut_eq_bot_of_le _ hKP, sub_cut_eq_bot_of_le _ hKP]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (len_mono (Sub.cut_mono hv P K)) le_rfl) M.pos.le
  change V.idx L P ≤ _
  linarith only [hw, hm, V.idx_add L P K, W.idx_add L P K]

private theorem core_sum_gap_guard {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {m : Move D.K S.tape.Cut}
    (hm : Good m.X) {X : (S.slot s).obj.Cut} (hx : (S.slot s).Split X) (c : ℝ) :
    ∑ u ∈ sc_fiber D m.v.1, scriptWt D u * (c * gap X (scGuard S view s m u)) =
      VPlaceWeight m.v.2 * (c * gap X (view s m.X)) := by
  classical
  obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
  have hbr_guard : ∀ u σ, (S.slot s).branch σ (scGuard S view s m u) =
      if scHere D u σ = m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := fun u σ => by
    rw [scGuard, BAction.branch, Hom.map_sup, Hom.range,
      ← Hom.comp_map ((S.slot s).pr {σ}) ((S.slot s).pr {τ | scHere D u τ ≠ m.v})]
    have hm' := (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
    have hcomm_p : scriptProj D {σ} * scriptProj D {τ | scHere D u τ ≠ m.v} =
        scriptProj D {τ | scHere D u τ ≠ m.v} * scriptProj D {σ} := by
      funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
    rw [← hm', hcomm_p, sc_proj_mul_singleton]
    by_cases h : scHere D u σ = m.v
    · rw [ite_eq_right (show σ ∉ {τ | scHere D u τ ≠ m.v} from not_not.mpr h)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have hz : (S.slot s).act 0 = 0 :=
        left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
      rw [hz, Hom.zero_map, sup_bot_eq, ite_eq_left h]; rfl
    · rw [ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h), ite_eq_right h]
      exact sup_eq_right.mpr (((S.slot s).pr {σ}).map_mono le_top)
  have hgap_v : gap X (view s m.X) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)) :=
    hortho.gap_eq_sum hsum_pr hx (H.split s hm)
  have hgap_g : ∀ u, gap X (scGuard S view s m u) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (scGuard S view s m u)) :=
    fun u => hortho.gap_eq_sum hsum_pr hx fun σ => by
      change (S.slot s).branch σ (scGuard S view s m u) ≤ scGuard S view s m u
      rw [hbr_guard]; split_ifs with h
      · exact (H.split s hm σ).trans le_sup_left
      · have hle : ((S.slot s).pr {σ}).range ≤
            ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range := by
          rw [Hom.range, Hom.range,
            show ((S.slot s).pr {σ}).map ⊤ =
              (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).comp ((S.slot s).pr {σ})).map ⊤ by
              have hm' := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
                (sc_rat_proj D {σ})
              rw [← hm', sc_proj_mul_singleton,
                ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h)]]
          exact (Hom.comp_map _ _ _).le.trans (((S.slot s).pr _).map_mono le_top)
        exact (((S.slot s).pr {σ}).map_mono le_top).trans (hle.trans le_sup_right)
  rw [hgap_v]
  simp only [hgap_g, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← sum_sc_here D σ m.v (c * gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)))]
  refine Finset.sum_congr rfl fun u _ => congrArg (scriptWt D u * ·) ?_
  rw [hbr_guard]
  split_ifs
  · rfl
  · rw [BAction.branch, BAction.branch,
      gap_eq_zero.mpr (((S.slot s).pr {σ}).map_mono le_top), mul_zero]

theorem bite_le_of_cal {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) {m : Move D.K S.tape.Cut}
    (hm : Good m.X) {X : (S.slot s).obj.Cut} (hx : (S.slot s).Split X)
    (hc : (S.slot s).Cal X) (hi : ∀ u, (S.slot s).Cal (X ⊓ scGuard S view s m u)) :
    (∑ u ∈ sc_fiber D m.v.1, scriptWt D u * ((S.slot s).red u X).idx
      (scBases S view B s u) (scBases S view (m :: B) s u)) ≤
      VPlaceWeight m.v.2 * (m.d * s.val.rate * gap X (view s m.X)) := by
  rw [← core_sum_gap_guard H.core s hm hx (m.d * s.val.rate)]
  refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (S.W.pos u).le
  rw [scBases_cons, if_pos ((mem_sc_fiber D m.v.1 u).mp hu)]
  have hsh : boardShift (S.slot s).toBoard u m.d (scBases S view B s u) ≤ scBases S view B s u :=
    (board_shift_le (S.slot s).toBoard u).mpr ((scCurrent_plate H s).pow_pos u m.nonneg)
  refine (idx_part_bound (((S.slot s).can 0).red_mono u
    (show X ⊓ scGuard S view s m u ≤ scGuard S view s m u from inf_le_right))
    (((S.slot s).can 0).red_mono u inf_le_left) hsh).trans_eq ?_
  erw [board_cal_idx_shift (S.slot s).toBoard hc u m.d,
    board_cal_idx_shift (S.slot s).toBoard (hi u) u m.d, gap]
  ring

end Conjectures.Bsd.ShaOpsV2MainAux.FeeWidth

end

end
/-! ### End original module OpsFeeWidth -/

/-! ### Begin original module OpsFeeCredit -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Exact, Rebuild/CreditNonneg,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

theorem feePriceShift {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) (b : ℝ)
    (hg : (scCharged S.toSquareFull S.view B s (b + s.val.width)).Good (S.view s X)) :
    (scCharged S.toSquareFull S.view B s (b + s.val.width)).price (S.view s X) =
      (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s X) +
        b * (s.val.nu * len X) := by
  have h0 := (sc_good_charged _ _ _ _ _).mp hg
  have h1 : (scCharged S.toSquareFull S.view B s s.val.width).Good (S.view s X) :=
    (sc_good_charged _ _ _ _ _).mpr h0
  have ht : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hr : s.val.rate * len (S.view s X) = s.val.nu * len X := by
    rw [feeLenView S s hx, ← mul_assoc, Stamp.rate, div_mul_cancel₀ _ ht.ne']
  apply Bundle.price_eq
  rw [WithBot.coe_add, ← h1.price, ← hr, add_comm b s.val.width]
  exact FeeWidth.modifiedDeg (feeCurrent S B h).core s hx s.val.width b
    (scBases S.toSquareFull S.view B s) (scBases_fin S.toSquareFull S.view B s)

private theorem modifiedPriceEq {V : Type} {wt : V → ℝ} {W : WC wt}
    {A B : W.Bundle} (he : A = B) {X : A.obj.Cut} {Y : B.obj.Cut} (h : HEq X Y) :
    A.price X = B.price Y := by
  subst B
  cases eq_of_heq h
  rfl

theorem feePriceEq (B : S.tape.Hist) (s : S.menu) (X : S.tape.Cut) :
    (chargedWithFull S B s s.val.width).price (S.view s X) =
      (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s X) := by
  exact modifiedPriceEq (chargedFixed_eq S B s _) HEq.rfl

theorem feeMonoOrdinary (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a b : ℝ} {X Y : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b) (s : S.menu) :
    potFull S B s none X ≤ potFull S B s none Y := by
  have hP : ∀ t, S.Fine (S.tape.hn B t) := fun t =>
    ⟨S.tie.good_hn h.active (fun m hm => (h.fine m hm).good) t,
      (delay_opt_leader (S.tape_valid.delay_good B) t).1⟩
  simp only [potFull, feePriceEq]
  refine fee_telescope S B S.Fine hP
    (fun Z => (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s Z) -
      s.val.nu * S.tape.deg B Z) s.val.nu ?_ ox oy hx hy le ab
  intro a b x y ox oy px py le ab
  have qx := feeQuoteOpt S hfull h px ox s (add_le_add_left ab s.val.width)
  have qy := feeQuoteOpt S hfull h py oy s le_rfl
  have hv : S.view s x ≤ S.view s y := gap_eq_zero.mp (by
    rw [feeGapView S s px.good py.good, gap_eq_zero.mpr le, mul_zero])
  have q := qy.le hv qx.good
  rw [feePriceShift S h s px.good b qx.good, feePriceShift S h s py.good b qy.good,
    zero_mul, sub_zero] at q
  have ho : S.tape.deg B y + a * len y ≤ S.tape.deg B x + a * len x :=
    ((S.tape_valid.delay_good B).bound py.small a).trans_eq ox.2.symm
  have hn : 0 < s.val.nu := mul_pos s.val.t_pos s.val.toBand.mu_pos
  linear_combination q + mul_le_mul_of_nonneg_left ho hn.le

theorem phiFixed_mono_ordinary (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a b : ℝ} {X Y : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b) (s : Stamp) :
    phiFull S B (.ordinary s) X ≤ phiFull S B (.ordinary s) Y := by
  unfold phiFull
  split
  · rename_i hs
    exact feeMonoOrdinary S hfull h hx ox hy oy le ab ⟨s, hs.mem⟩
  · exact le_rfl

theorem credit_nonneg_ordinary (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    (b : BinFull S) (s : Stamp) : 0 ≤ b.credit (.ordinary s) :=
  sub_nonneg.mpr (phiFixed_mono_ordinary S hfull b.valid b.fine_lo b.opt_lo b.fine_hi b.opt_hi
    b.le (le_add_of_nonneg_right b.δ_nonneg) s)

section
variable [FlagTheory.{1}] [PriceTheoryExact] {T : ModelFull D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}
    {Q : VPlace D.K q → FoldedSqFull.State T.toFoldedSqFull}
    {H : FoldedSqFull.states T.toFoldedSqFull} (s : SpinE T e p Q H)

theorem SpinE.fits (i : Bool) {M : Menu} (h : M ≤ T.menu)
    (hfull : ∀ t : T.menu, PlateFullFixed D (T.slot t)) : (s.pack i).Fits M :=
  s.fits_of_credits i h fun n j b => credit_nonneg_ordinary T.toFoldedSqFull hfull
    ((s.t n).bin j) b.val

theorem SpinE.duo [RebuildTheoryFull] {M : Menu} (h : M ≤ T.menu)
    (hfull : ∀ t : T.menu, PlateFullFixed D (T.slot t)) : Nonempty (s.Duo M) :=
  s.duo_of_fits fun i => s.fits i h hfull

end
end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeCredit -/

/-! ### Begin original module OpsFeeProbe -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fee/Ends, Fs/Bite and ShowCurtain/FsCharged,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.ShaAvCoarseV1 (Unram)

private theorem bases_heq {V : Type} {wt : V → ℝ} {W : WC wt}
    {A B : W.Bundle} (he : A = B) : HEq A.base B.base := by
  subst B
  rfl

theorem feeBases_eq (B : S.tape.Hist) (s : S.menu) :
    basesWithFull S B s = scBases S.toSquareFull S.view B s :=
  eq_of_heq (bases_heq (chargedFixed_eq S B s 0))

theorem feeClips_le {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) (p : FeeProbe D) (u : FinPlace D.K) :
    clipsFull S B s p u ≤ S.shrink s p u := by
  unfold clipsFull
  split
  · rename_i hu
    rw [feeBases_eq, CabinetFull.shrink, if_pos (plate_enf_eq (S.slot s) hu)]
    exact scCurrent_bases_le (feeCurrent S B h) s u
  · exact le_rfl

private theorem priceDrop {V : Type} {wt : V → ℝ} {W : WC wt}
    (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hle : ∀ v, L v ≤ A.base v) (X : A.obj.Cut) :
    A.price X - (A.modify L h).price X ≤
      ∑ᶠ v, wt v * (A.red v X).idx (A.base v) (L v) := by
  by_cases ha : A.Good X
  · have hb : (A.modify L h).Good X := A.good_modify.mpr ha
    have he := bundle_deg_modify A L h X
    rw [ha.price, hb.price, ← WithBot.coe_add, WithBot.coe_eq_coe] at he
    rw [he, show (∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v)) =
      -(∑ᶠ v, wt v * (A.red v X).idx (A.base v) (L v)) from by
        rw [← finsum_neg_distrib]
        exact finsum_congr fun v => by rw [Tower.Sub.idx_comm, mul_neg]]
    linarith
  · have he := bundle_deg_modify_le A L h hle X
    have hz := not_ne_iff.mp (show ¬ A.deg X ≠ ⊥ from ha)
    unfold WC.Bundle.price
    rw [le_bot_iff.mp (he.trans_eq hz), hz, sub_self]
    exact finsum_nonneg fun v => mul_nonneg (W.pos v).le ((A.red v X).idx_nonneg (hle v))

def feeLoss (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) : ℝ :=
  ∑ᶠ u, scriptWt D u * ((S.slot s).red u (S.probe s p)).idx (S.shrink s p u) (clipsFull S B s p u)

def feeBite (B : S.tape.Hist) (m : Move D.K S.tape.Cut) (s : S.menu) (p : FeeProbe D) : ℝ :=
  ∑ u ∈ sc_fiber D m.v.1, scriptWt D u * ((S.slot s).red u (S.probe s p)).idx
    (scBases S.toSquareFull S.view B s u) (scBases S.toSquareFull S.view (m :: B) s u)

theorem feeLoss_price {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) (p : FeeProbe D) (w : ℝ) :
    (S.shrunk s p w).price (S.probe s p) - (clippedFull S B s p w).price (S.probe s p) ≤
      feeLoss S B s p :=
  priceDrop (S.shrunk s p w) (clipsFull S B s p)
    (((clipsFull_fin S B s p).and (S.shrink_fin s p)).mono fun _ e => e.1.trans e.2.symm)
    (feeClips_le S h s p) (S.probe s p)

theorem feeLoss_nil (s : S.menu) (p : FeeProbe D) : feeLoss S [] s p = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro u
  have hc : clipsFull S [] s p u = S.shrink s p u := by
    unfold clipsFull
    split
    · rename_i hu
      rw [CabinetFull.shrink, if_pos (plate_enf_eq (S.slot s) hu)]
      rfl
    · rfl
  rw [hc, Tower.Sub.idx_self, mul_zero]

theorem feeLoss_cons (B : S.tape.Hist) (m : Move D.K S.tape.Cut) (hu : Unram D.K m.v.1)
    (s : S.menu) (p : FeeProbe D) :
    feeLoss S (m :: B) s p = feeLoss S B s p + feeBite S B m s p := by
  classical
  let f (C : S.tape.Hist) (u : FinPlace D.K) :=
    scriptWt D u * ((S.slot s).red u (S.probe s p)).idx (S.shrink s p u) (clipsFull S C s p u)
  have fin (C : S.tape.Hist) : Function.HasFiniteSupport (f C) :=
    show ∀ᶠ u in cofinite, f C u = 0 from
    ((clipsFull_fin S C s p).and (S.shrink_fin s p)).mono fun u he => by
      dsimp only [f]
      rw [he.1, he.2, Tower.Sub.idx_self, mul_zero]
  apply sub_eq_iff_eq_add'.mp
  change (∑ᶠ u, f (m :: B) u) - (∑ᶠ u, f B u) = _
  rw [← finsum_sub_distrib (fin _) (fin _)]
  have hoff : Function.support (fun u => f (m :: B) u - f B u) ⊆ ↑(sc_fiber D m.v.1) := by
    intro u hn
    by_contra hh
    have ne := (mem_sc_fiber D m.v.1 u).not.mp hh
    have hc : clipsFull S (m :: B) s p u = clipsFull S B s p u := by
      unfold clipsFull
      rw [feeBases_eq, feeBases_eq, scBases_cons, if_neg ne]
    apply hn
    dsimp only [f]
    rw [hc, sub_self]
  rw [finsum_eq_sum_of_support_subset _ hoff]
  refine Finset.sum_congr rfl fun u hmem => ?_
  have hu' : Unram D.K u.1 := ((mem_sc_fiber D m.v.1 u).mp hmem).symm ▸ hu
  dsimp only [f, clipsFull]
  rw [if_pos hu', if_pos hu', feeBases_eq, feeBases_eq, ← mul_sub]
  congr 1
  exact sub_eq_iff_eq_add'.mpr (Tower.Sub.idx_add ..).symm

def ProbeBiteBound (s : S.menu) (p : FeeProbe D) : Prop :=
  ∀ (B : S.tape.Hist) (m : Move D.K S.tape.Cut), FoldedValidFull S B →
    B.On S.tape.Sp → Unram D.K m.v.1 → S.Fine m.X → S.tape.Sp m.X →
    feeBite S B m s p ≤ probeKeepExact p S.menu s.val * s.val.nu *
      (VPlaceWeight m.v.2 * m.d * (1 - len m.X))

theorem feeLoss_bound {B : S.tape.Hist} (h : FoldedValidFull S B) (k : B.On S.tape.Sp)
    (s : S.menu) (p : FeeProbe D) (hb : ProbeBiteBound S s p) :
    feeLoss S B s p ≤ -(probeKeepExact p S.menu s.val * s.val.nu * S.tape.deg B ⊤) := by
  induction B with
  | nil =>
    rw [feeLoss_nil, tape_deg_nil, show S.tape.ht ⊤ = 0 from
      (ciSup_le fun v => by
        rw [tape_len_top S.tape S.tape_valid, mul_one, tape_sat_top S.tape S.tape_valid,
          Obj.len_top, S.V_vol v]; linarith [le_max_left v 0]).antisymm
        (tape_ht_nonneg S.tape S.tape_valid (tape_small_top S.tape S.tape_valid))]
    simp
  | cons m B ih =>
    have ht : FoldedValidFull S B :=
      ⟨fun a ha => h.active a (List.mem_cons_of_mem m ha),
       fun a ha => h.fine a (List.mem_cons_of_mem m ha)⟩
    have kt : History.On S.tape.Sp B := fun a ha => k a (List.mem_cons_of_mem m ha)
    have hu := h.active m (List.mem_cons_self ..)
    have hm := h.fine m (List.mem_cons_self ..)
    rw [feeLoss_cons S B m hu, tape_deg_cons_top S.tape S.tape_valid (S.tie.adm hm.good)]
    linear_combination ih ht kt + hb B m ht kt hu hm (k m (List.mem_cons_self ..))

theorem phiFixed_top_of_bite {B : S.tape.Hist} (h : FoldedValidFull S B) (k : B.On S.tape.Sp)
    (f : Fee D) (hb : ∀ (s : S.menu) (p : FeeProbe D), f.slot = s.val →
        f.probe = some p → ProbeBiteBound S s p) : phiFull S B f ⊤ ≤ S.fee f := by
  unfold phiFull CabinetFull.fee
  split
  · rename_i hf
    cases e : f.probe with
    | none => exact (potFixed_top_ordinary S B h ⟨f.slot, hf.mem⟩).le
    | some p =>
      let s : S.menu := ⟨f.slot, hf.mem⟩
      apply (potFixed_top_probe_iff S B h s p).mpr
      linarith only [feeLoss_price S h s p s.val.width, feeLoss_bound S h k s p (hb s p rfl e)]
  · exact le_rfl

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeProbe -/
