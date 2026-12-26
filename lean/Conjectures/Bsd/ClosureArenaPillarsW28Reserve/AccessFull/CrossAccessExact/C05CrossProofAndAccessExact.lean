import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C04TransportAndEstimates
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A03AccessWinExact

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
Assembly on exact sites. Event probes, switch families and simultaneous trials.
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaOpsExactSupportsFull

open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Filter Topology MeasureTheory
open Conjectures.Bsd.ShaAccessExact (Near)
open Stage Stage.Obj

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

open Conjectures.Bsd.ShaAccessExact (Probe sortLoss bundle_loss_rebate bundle_lattice_good)

variable {u : ParamV} {D : Script} {p : Nat.Primes}

lemma period_pos (u : ParamV) : 0 < u.P := by
  have p : 0 < u.big.r := by
    rw [Param.r, (Param.pow2Aux u.big.t).property]
    exact pow_pos (by decide) _
  exact pow_pos (Nat.cast_pos.mpr p) 100

lemma nat_card_finEmb (D : Script) (p : Nat.Primes) :
    (Nat.card (FinEmb D.K p) : ℝ) = Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D := by
  have h := NumberField.Embeddings.card D.K (Cp p)
  have e := (@Nat.card_eq_fintype_card (D.K →+* Cp p)
    (NumberField.Embeddings.instFintypeRingHom D.K (Cp p))).trans h
  exact congrArg Nat.cast e

/-- Group the full sum over embeddings by the finite places of the tape. -/
lemma sum_legs (D : Script) (p : Nat.Primes) (f : VPlace D.K p → ℝ) :
    (∑ i : FinEmb D.K p, f (VPlace.mk i)) / Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D =
      ∑ v, VPlaceWeight v * f v := by
  classical
  rw [← Fintype.sum_fiberwise VPlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hf : ∀ i : {w : FinEmb D.K p // VPlace.mk w = v}, f (VPlace.mk i.val) = f v :=
    fun i => congrArg f i.property
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, VPlaceWeight,
    nat_card_finEmb, Nat.card_eq_fintype_card (α := {w : FinEmb D.K p // VPlace.mk w = v})]
  ring

structure EventV (u : ParamV) (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D ≤ ev.card * (2 * u.P / u.X ^ 60)

namespace EventV
variable (E : EventV u D p) [TapeTheoryFull] (S : FoldedSqFull D) (d : ℝ)

set_option maxRecDepth 4096 in
lemma card_pos : 0 < (E.ev.card : ℝ) :=
  pos_of_mul_pos_left ((Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos D).trans_le E.mass)
    (div_nonneg (mul_nonneg zero_le_two (period_pos u).le) (by positivity))

lemma ne : E.ev.Nonempty := Finset.card_pos.mp (by exact_mod_cast E.card_pos)

lemma rebate {x y} (hx : (S.V d).Good x) (hy : (S.V d).Good y) :
    let ht := fun z => -(S.V d).price z
    ∑ i ∈ E.ev, sortLoss ((S.V d).trace ⟨p,VPlace.mk i⟩ u.P) x y ≤
      Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y))) := by
  let f := fun v : VPlace D.K p => sortLoss ((S.V d).trace ⟨p,v⟩ u.P) x y
  have hn : ∀ v, 0 ≤ f v := by
    intro v
    have k := (S.V d).trace_mono ⟨p,v⟩ u.P
    exact sub_nonneg.mpr (len_mono (sup_le (k le_sup_left) (k le_sup_right)))
  refine (Finset.sum_le_univ_sum_of_nonneg fun i => hn (VPlace.mk i)).trans ?_
  have h := bundle_loss_rebate hx hy (Conjectures.Bsd.FsRebuildFixed.FSBase.scriptFiber D p) u.P
  rw [Conjectures.Bsd.FsRebuildFixed.FSBase.sum_scriptFiber] at h
  change (S.V d).price x + (S.V d).price y + (∑ v, VPlaceWeight v * f v) ≤ _ at h
  dsimp only
  rw [mul_comm, ← div_le_iff₀ (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos D)]
  change (∑ i : FinEmb D.K p, f (VPlace.mk i)) / Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D ≤ _
  rw [sum_legs]
  linarith only [h]

set_option maxRecDepth 4096 in
def probe [FlagTheory.{1}] : Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice := Conjectures.Bsd.ShaAccessExact.bundle_lattice_good (S.V d)
  bot_mem := (S.V d).good_bot'
  top_mem := (S.V d).good_top
  ne := E.ne
  g := Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D
  hn := (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos D).le
  ht x := -(S.V d).price x
  nn {x} hx := by
    have h := (S.neutral d).le x
    rw [WC.Bundle.Good.price hx, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
    exact neg_nonneg.mpr h
  ht_bot := neg_eq_zero.mpr (S.V d).price_bot'
  ht_top := neg_eq_zero.mpr (S.neutral d).mass_zero
  M i := ((S.V d).bar ⟨p,VPlace.mk i⟩ u.P).Cut
  q i := (S.V d).trace ⟨p,VPlace.mk i⟩ u.P ∘ sendMotion S d (E.gate i)
  r i := (S.V d).trace ⟨p,VPlace.mk i⟩ u.P
  p := u.P
  pos := period_pos u
  gradeR i := grade_trace _ _ (period_pos u).le
  gradeQ i := by
    let v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K := ⟨p,VPlace.mk i⟩
    have f := grade_trace (S.V d) v (period_pos u).le
    have g := (riso_embed (sendMotion S d (E.gate i))).toGrade
    exact ⟨f.nonneg, (congrArg _ g.top).trans f.top, f.mono.comp g.mono,
      fun X => (f.len_eq _).trans (by rw [g.len_eq, one_mul])⟩
  inv i {x y} _ _ := by
    let v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K := ⟨p,VPlace.mk i⟩
    have h := send_integral S d (E.gate i)
    have hi := send_inj S d (E.gate i)
    obtain ⟨hb, hm⟩ := h.barArrow_endo hi v (period_pos u).le
    change dist ((S.V d).trace v u.P ((S.send (Op.gate (E.gate i)) d d).map x))
      ((S.V d).trace v u.P ((S.send (Op.gate (E.gate i)) d d).map y)) = _
    rw [← hm, ← hm, dist_eq_d1, dist_eq_d1, d1_eq, d1_eq,
      Hom.gap_map_eq hb.1, Hom.gap_map_eq hb.1]
  rebate := E.rebate S d

lemma free [FlagTheory.{1}] {x y} (hx : (S.V d).Neutral x) (hy : (S.V d).Neutral y)
    (h : ∀ i ∈ E.ev, sendMotion S d (E.gate i) x = y) :
    (E.probe S d).link.Free x y :=
  (E.probe S d).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price)
    (fun i hi => congrArg ((S.V d).trace _ _) (h i hi))

end EventV
end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.ShaAvCoarseV1.SAV

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

local instance fieldOfAct (a : ActDataV u) : NumberField a.K := a.nf
local instance galOfAct (a : ActDataV u) : IsGalois ℚ a.K := a.gal

structure ExperimentV (a : ActDataV u) (n k : ℕ) where
  dim : DimensionsV u n k
  l : LayoutV u (WordV u n k)
  q : a.arena.Offsets
  τ : Fin k → pΓ u
  e : Fin u.d → ℤ
  balanced (v) : Balanced (tagsV (q v) e ∘ l.mark)
  switch (i : Step n k) : SwitchV a.arena (WordV u n k)
  ev (i : Step n k) (b : Bool) : Finset (FinEmb a.K a.arena.p)
  sh (i : Step n k) (b : Bool) : FinEmb a.K a.arena.p → WordV u n k → pΓ u
  realizes (i b) :
    (switch i).Realizes (ev i b) (sh i b) (fun v => tagsV (q v) e)
  allowed (i b w) : l.shift (sh i b w) ∈ movesV l τ i b

namespace ExperimentV
variable (x : ExperimentV a n k)

def moves : Moves n k := movesV x.l x.τ

def event (i : Step n k) (b : Bool) : EventV u a.script a.arena.p where
  ev := x.ev i b
  gate w := x.l.shift (x.sh i b w)
  mass := by
    rw [← nat_card_finEmb a.script a.arena.p]
    exact (x.realizes i b).mass

variable [FlagTheory.{1}] {B : Type} {w : VPlace a.K a.arena.p → ℝ}

def test (s : Ops.Site w B) := testRV s x.q x.l x.e

lemma of_prepared {q : a.arena.Offsets} (prep : a.arena.Prepared q)
    (dim : DimensionsV u n k) (l : LayoutV u (WordV u n k)) (τ : Fin k → pΓ u)
    (e : Fin u.d → ℤ) (he : IsEdgeV e)
    (bal : ∀ v, Balanced (tagsV (q v) e ∘ l.mark)) :
    ∃ z : ExperimentV a n k, z.l = l ∧ z.τ = τ ∧ z.q = q ∧ z.e = e := by
  let X (i : Step n k) (w : WordV u n k) := (w i).1.1
  let Z (i : Step n k) (w : WordV u n k) := (w i).1.2
  let b (i : Step n k) (w : WordV u n k) := (w i).2
  choose f hf using fun i => prep e he (τ i.2) _ (X i) (Z i) (b i)
  choose ev hg using hf
  refine ⟨{
    dim := dim
    l := l
    q := q
    τ := τ
    e := e
    balanced := bal
    switch := f
    ev := ev
    sh := fun i c => a.arena.target q (X i) (b i) (τ i.2) c
    realizes := ?_
    allowed := fun i c w => ⟨horizV (q (VPlace.mk w)),rfl⟩
  },rfl,rfl,rfl,rfl⟩
  intro i c
  refine ⟨(hg i c).mass, fun z hz => ?_⟩
  obtain ⟨A,hA,hs⟩ := (hg i c).branches z hz
  refine ⟨A,hA,fun σ hσ hact => ?_⟩
  obtain ⟨t,ht,χ,hχ⟩ := hs σ hσ hact
  exact ⟨t,ht,fun y => χ (y i), hχ⟩

lemma ready {s : Ops.Site w B} {q : a.arena.Offsets} (prep : a.arena.Prepared q)
    {bill : ℚ → (B → ℝ) → ℝ}
    (h : ∀ {n k} (x : ExperimentV a n k),
      Winnable s.meter x.moves (signalV s x.l)
        (s.leaf (x.test s)) (fun z => bill z s.budget ≤ 21) (targetV u)) :
    ReadyV s q bill := by
  intro n k dim l τ e he bal
  obtain ⟨z,rfl,rfl,rfl,rfl⟩ := of_prepared prep dim l τ e he bal
  exact h z

variable [TapeTheoryFull] (S : ModelFull a.script) {d : ℝ}

local instance modelSound (T : ModelFull a.script) : T.W.Sound := T.sound

lemma cheap {A y} (h : S.meter.Ch A y) (t) : S.tape.Cheap (cut y t).val := by
  obtain ⟨z,_,rfl⟩ := h
  exact S.cheap_eval z t

def projection (hd : 0 < d) (q : Nat.Primes) :
    Projection S.meter x.moves (S.V d).obj.Cut d where
  read := readout S.toFoldedSqFull q d
  grade := grade_readout S.toFoldedSqFull q hd.le
  add h h' := readout_cadd S.toFoldedSqFull hd.le q (cheap S h) (cheap S h')
  gate g y z := by
    rw [Meter.act, S.action, push_readout_motion S.toFoldedSqFull q hd.le,
      push_readout_motion S.toFoldedSqFull q hd.le, gateAct_pair']
  dom := {z | (S.V d).Good z}
  lattice := Conjectures.Bsd.ShaAccessExact.bundle_lattice_good (S.V d)
  top_mem := (S.V d).good_top
  bot_mem := (S.V d).good_bot'
  mem _ := (neutral_readout S.toFoldedSqFull ..).good
  link i b := ((x.event i b).probe S.toFoldedSqFull d).link
  free i b y z h := by
    apply (x.event i b).free S.toFoldedSqFull d
      (neutral_readout S.toFoldedSqFull ..) (neutral_readout S.toFoldedSqFull ..)
    intro w _
    rw [← readout_motion S.toFoldedSqFull q hd.le, ← S.action]
    exact congrArg (readout S.toFoldedSqFull q d) (h ((x.event i b).gate w) (x.allowed i b w))

def family (hd : 0 < d) : Family S.meter x.moves where
  d := d
  pos := hd
  M := (S.V d).obj.Cut
  proj := x.projection S hd
  limit := dist_push_readout_tendsto S.toFoldedSqFull hd.le

end ExperimentV

variable [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]

abbrev hereV (S : ModelFull a.script) :=
  ModelFullExact.exactSite S a.arena.unram targetMenu

lemma bill_hereV (ac : AccountV a) (S : ModelFull a.script) (q : ℚ) :
    ac.bill q (hereV (a := a) S).budget = ac.bill q S.fee := by
  apply ac.congr
  intro b hb
  change S.budget targetMenu b = S.fee b
  simp only [ModelFull.budget, ite_eq_left hb]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

open ProbabilityTheory

variable [FlagTheory.{1}] {L : Type 1} [RankLat L]

/-- Keep exact determination by the grid, even when adding a sample for every
cut to construct the terminal interface. -/
lemma exact_samples {x : F L} (hx : Simple x) :
    ∃ g : Levels, SupportsExact g x ∧ ∀ t, ∃ i, cut x t = cut x (g.val i) := by
  classical
  letI : Finite (Set.range (cut x)) := hx.to_subtype
  let rep (u : Set.range (cut x)) := u.property.choose
  obtain ⟨a, ha⟩ := simple_levels hx
  obtain ⟨g,hg⟩ := Levels.exists_range ((Set.finite_range a.val).union (Set.finite_range rep))
    ⟨a.val 0, Or.inl ⟨0,rfl⟩⟩
  refine ⟨g, ha.mono (by rw [hg]; exact Set.subset_union_left), fun t => ?_⟩
  let u : Set.range (cut x) := ⟨cut x t, t,rfl⟩
  have hm : rep u ∈ Set.range g.val := by rw [hg]; exact Or.inr ⟨u,rfl⟩
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,by rw [hi]; exact u.property.choose_spec.symm⟩

lemma terminal_scaled {D : Set L} {x : F L} (hx : Simple x) (h : ∀ t, cut x t ∈ D)
    {r : ℝ} (hr : 0 < r) (b : ℝ) : Terminal.SimpleOn D (dil r (shift x b)) := by
  obtain ⟨g, _, hs⟩ := exact_samples ((hx.shift b).dil r)
  refine ⟨g, hs, fun t => ?_⟩
  rw [cut_dil hr, cut_shift]
  exact h _

lemma read_len (m : Meter (F L)) {α : Type} (f : TapeBits → α) : len (m.read f) = 0 := by
  rw [Meter.read, Meter.eval, Meter.act, gateAct]
  rw [grade_len_push (riso_embed _).toGrade, one_mul]
  have h := (DisplAPI.laws (F L)).displ_mean (0 : F L) (m.dial (reading f).vec)
  rw [m.dial_law, integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero,
    sub_zero] at h
  exact h.symm

variable {u : ParamV} {n k : ℕ}

lemma normer_nonneg (u : ParamV) : 0 ≤ normerV u := by
  unfold normerV shrinkV
  positivity

lemma len_signalV {V B : Type} [Fintype V] {w : V → ℝ} (s : Ops.Site w B) {M : Type} (l : LayoutV u M) :
    len (signalV s l) = 0 := by
  rw [signalV, len_dil (normer_nonneg u), read_len, mul_zero]

def AheadV (v s z : ℝ) (c : Step n k → Bool → ℝ) :=
  v * s ≤ n * z - Terminal.width * ∑ i, ∑ b, c i b

theorem AheadV.won {v s z : ℝ} {c : Step n k → Bool → ℝ}
    (h : AheadV v s z c) (hs : 0 < s) {M : Type 1} [RankLat M]
    {moves : Moves n k} {m : Meter (F L)} {d : ℝ}
    (p : Projection m moves M d)
    {S H : F L} (tr : len S = 0)
    {x : F M} {y : Step n k → F M} {b : ℝ}
    (hx : Simple x) (gx : ∀ t, cut x t ∈ p.dom)
    (hy : ∀ i, Simple (y i)) (gy : ∀ i t, cut (y i) t ∈ p.dom)
    (close : dist (shift x b) (dil s (p.showFlag H)) ≤ √d * s)
    (sig : z * d ≤ pair x (p.showFlag S))
    (cost : ∀ i t, (p.link i t).cost x (y i) ≤ c i t * d) :
    p.Won S H v := by
  have pos := inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift x b), fun i => dil s⁻¹ (shift (y i) b),
    terminal_scaled hx gx pos _, fun i => terminal_scaled (hy i) (gy i) pos _, ?_, ?_⟩
  · rw [← inv_dil_dil hs (p.showFlag H), dist_dil pos.le, inv_mul_le_iff₀ hs, mul_comm]
    exact close
  have ht : len (p.showFlag S) = 0 := by
    rw [Projection.showFlag, grade_len_push p.grade, tr, mul_zero]
  simp only [Projection.merit, pair_dil_left pos.le, pair_shift_left, ht, mul_zero, add_zero,
    Conjectures.Bsd.ShaAccessExact.link_cost_dil _ pos, Conjectures.Bsd.ShaAccessExact.link_cost_shift, ← Finset.mul_sum]
  have sum_le : ∑ i, ∑ t, (p.link i t).cost x (y i) ≤ (∑ i, ∑ t, c i t) * d := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => cost i t
  rw [mul_left_comm _ s⁻¹, mul_left_comm Terminal.width, ← mul_sub, le_inv_mul_iff₀ hs]
  unfold AheadV at h
  have hw : 0 ≤ Terminal.width := by unfold Terminal.width; norm_num
  linarith only [mul_le_mul_of_nonneg_right h p.grade.nonneg,
    mul_le_mul_of_nonneg_left sum_le hw,
    mul_le_mul_of_nonneg_left sig (Nat.cast_nonneg (α := ℝ) n)]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

local instance fieldAtHarvest {u : ParamV} (a : ActDataV u) : NumberField a.K := fieldOfAct a
local instance galAtHarvest {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := galOfAct a

/-- Construct the operator before specializing the script of an activation datum. -/
def gateOn (D : Script) (k : Gate) : D.R := Op.gate k

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}
variable [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]

namespace ExperimentV

variable (x : ExperimentV a n k) (S : ModelFull a.script)
    (s : S.menu) (R : Dose S.toFoldedSqFull a.arena.p) (t : ℚ)

def legGap (i : Step n k) (b : Bool) (M N : (S.slot s).obj.Cut) : ℝ :=
  ∑ w ∈ (x.event i b).ev,
    dist (R.bar s w u.P (((S.slot s).vert (gateOn a.script ((x.event i b).gate w))).map M))
      (R.bar s w u.P N)

def toll (i : Step n k) (b : Bool) (M N : (S.slot s).obj.Cut) : ℝ :=
  Conjectures.Bsd.ShaAccessExact.proxyV u (scale t) (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed a.script) (x.event i b).ev.card
    (R.cost s M) (R.cost s N) (x.legGap S s R i b M N)

abbrev signal : FoldedSqFull.State S.toFoldedSqFull := signalV (hereV (a := a) S) x.l

lemma cheap_signal : Lives (cheapLattice' S.toFoldedSqFull) (x.signal S) := by
  intro r
  change cut (dil (normerV u) (S.meter.read x.l.y)) r ∈ cheapLattice' S.toFoldedSqFull
  rcases (normer_nonneg u).eq_or_lt with h | h
  · rw [← h, dil_zero_left, cut_zero]
    split
    · exact cheap_top' S.toFoldedSqFull
    · exact cheap_bot' S.toFoldedSqFull
  rw [cut_dil h]
  exact S.cheap_eval (reading x.l.y) _

set_option maxRecDepth 4096 in
lemma cost_le {d : ℝ} (hd : 0 < d) (thin : d ≤ scale t / 10) {q : Nat.Primes}
    (r : R.Report s q d u.P) (hν : s.val.nu ≤ 10)
    {M N} (hm : Mask S.toFoldedSqFull s M) (hn : Mask S.toFoldedSqFull s N)
    (i : Step n k) (b : Bool) (hfix : ∀ w, R.Fixed ((x.event i b).gate w)) :
    ((x.projection S hd q).link i b).cost (r.flag M) (r.flag N) ≤
      x.toll S s R t i b M N * d := by
  obtain ⟨_,_,hx⟩ := (r.simple hm).capped
  obtain ⟨_,_,hy⟩ := (r.simple hn).capped
  refine le_of_eq_of_le
    (((x.event i b).probe S.toFoldedSqFull d).cost_eq (r.simple hm) (r.simple hn) hx hy) ?_
  refine Conjectures.Bsd.ShaAccessExact.financeV (u := u) (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos a.script) hd (x.event i b).card_pos ?_
    (r.nonneg hm) (r.nonneg hn) (r.budget hm) (r.budget hn)
      (fun w => r.comparison hm hn (hfix w) w)
  exact (mul_le_mul_of_nonneg_right hν hd.le).trans (by linarith only [thin])

def credit (M : (S.slot s).obj.Cut) :=
  pair (ind M : F (S.slot s).obj.Cut) (pushF (realize S.toFoldedSqFull s) (x.signal S))

/-- The data from a cut of the activation flags, before passage to any auxiliary
prime or choice of thickness. The two masks and their credit are independent of both. -/
def HasHarvest (t : ℚ) : Prop :=
  ∃ (s : S.menu) (R : Dose S.toFoldedSqFull a.arena.p) (cash : ℝ)
      (M : (S.slot s).obj.Cut) (N : Step n k → (S.slot s).obj.Cut),
    Near (hereV (a := a) S) t (x.test (hereV (a := a) S)) R.Q cash ∧
    s.val.nu ≤ 10 ∧ s.val.width + scale t / 10 ≤ scale t / 2 ∧
    (∀ i b w, R.Fixed ((x.event i b).gate w)) ∧
    (∑ v, VPlaceWeight v * pair (R.Q v) (x.signal S)) = 0 ∧
    Mask S.toFoldedSqFull s M ∧ (∀ i, Mask S.toFoldedSqFull s (N i)) ∧
    AheadV (targetV u) (scale t) (x.credit S s M)
      (fun i b => x.toll S s R t i b M (N i))

set_option maxRecDepth 4096 in
lemma won [CrossTheoryExact] {d : ℝ} (hd : 0 < d) (thin : d ≤ scale t / 10)
    {q : Nat.Primes} (h : x.HasHarvest S t) (hq : q ≠ a.arena.p) :
    (x.projection S hd q).Won (x.signal S)
      ((hereV (a := a) S).leaf (x.test (hereV (a := a) S)) t) (targetV u) := by
  obtain ⟨s,R,cash,M,N,near,hν,hw,fixed,fee,hm,hn,ahead⟩ := h
  obtain ⟨r⟩ := CrossTheoryExact.report R s hq hd (period_pos u)
  refine ahead.won (scale_pos t) _ (len_signalV _ x.l)
    (r.simple hm) (r.good hm) (fun i => r.simple (hn i)) (fun i => r.good (hn i))
    (near.close _ ((r.near hm).trans ?_) ?_) ?_
    (fun i b => x.cost_le S s R t hd thin r hν hm (hn i) i b (fixed i b))
  · exact mul_le_mul_of_nonneg_left ((add_le_add_right thin s.val.width).trans hw)
      (Real.sqrt_nonneg d)
  · intro y z
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt hd.le]
    exact push_dist_sq_le (grade_toPush (x.projection S hd q).grade) y z
  · rw [mul_comm]
    refine le_trans ?_ (r.signal hm (x.cheap_signal S) (len_signalV _ x.l))
    rw [fee, zero_add]
    exact le_rfl

end ExperimentV

/-- The remaining uniform input to the experiment, prior to the trial quantifiers. -/
def Harvests : Prop :=
  ∀ {u : ParamV} (a : ActDataV u) (_kit : Jets.MatrixKitV a),
    ∃ ac : AccountV a, ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
      TensorModel (hereV (a := a) S) →
      ∀ {n k : ℕ} (x : ExperimentV a n k) (t : ℚ),
        ac.bill t S.fee ≤ 21 → x.HasHarvest S t

/-- Build the family at the specified width before the choice of any leaf.
The width can be supplied by the common selection theorem of the assembly. -/
theorem accessVExact_of_harvest [CrossTheoryExact] (h : Harvests) : AccessVExact := by
  apply Conjectures.Bsd.ShaAccessExact.accessVExact_of_uniform
  intro u a kit
  obtain ⟨ac, ha⟩ := h a kit
  refine ⟨ac, ?_⟩
  intro S menu T q prep n k dim l τ e he bal req d hd thin
  obtain ⟨z,rfl,rfl,rfl,rfl⟩ := ExperimentV.of_prepared prep dim l τ e he bal
  refine ⟨z.family S hd, ?_⟩
  intro t ht low
  rw [bill_hereV] at low
  filter_upwards [eventually_cofinite_ne a.arena.p] with r hr
  exact z.won S t hd (thin t ht) (ha S menu T z t low) hr

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

/-- Conditional composition. Uniform crossing and the harvest inequalities are
separate input propositions. Neither is obtained from the other one. -/
theorem blockAccessVExact_of_harvest
    (hc : [TapeTheoryFull] → [FlagTheory.{1}] → [BasicPriceTheoryExact] → CrossTheoryExact)
    (hh : [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → Harvests) :
    BlockAccessVExact := by
  intro _ _ _
  letI : CrossTheoryExact := hc
  exact accessVExact_of_harvest hh

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

open Conjectures.Bsd.ShaAccessExact (SmallIntegral proxy_smallV aheadV discrepancyV)
open scoped BigOperators
local instance fieldAtTrial {u : ParamV} (a : ActDataV u) : NumberField a.K := fieldOfAct a
local instance galAtTrial {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := galOfAct a

/-- The integration interval in the activation argument. -/
abbrev windowV : Set ℝ := Set.Ioc (-(2 * 1e20)) (2 * 1e20)

lemma windowV_size : volume.real windowV ≤ 1e21 := by
  norm_num [windowV, Real.volume_real_Ioc]

section
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact] (S : FoldedSqFull D) (s : S.menu)

lemma gate_grade (k : Gate) : Grade 1 (((S.slot s).vert (gateOn D k)).map) := by
  have hi := Run.slot_gate_inj (S := S) s k
  refine ⟨zero_le_one, ?_, Hom.map_mono _, fun X => ?_⟩
  · exact eq_of_len_eq le_top (Hom.len_map_of_injective hi _)
  · rw [one_mul]
    exact Hom.len_map_of_injective hi _

end

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}
variable [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]

namespace ExperimentV

variable (x : ExperimentV a n k) (S : ModelFull a.script)
    (s : S.menu) (R : Dose S.toFoldedSqFull a.arena.p) (t : ℚ)

local instance soundScreen (T : ModelFull a.script) : T.W.Sound := T.sound

abbrev ScreenV (w : FinEmb a.K a.arena.p) :=
  F ((R.can s s.val.width).bar ⟨a.arena.p, VPlace.mk w⟩ u.P).Cut

def screen (w : FinEmb a.K a.arena.p) (J : F (S.slot s).obj.Cut) :
    ScreenV S s R w := pushF (R.bar s w u.P) J

def routed (k : Gate) (J : F (S.slot s).obj.Cut) : F (S.slot s).obj.Cut :=
  pushF (((S.slot s).vert (gateOn a.script k)).map) J

set_option maxRecDepth 4096 in
lemma cut_screen (w : FinEmb a.K a.arena.p) (J : F (S.slot s).obj.Cut) (r : ℝ) :
    cut (screen S s R w J) r = R.bar s w u.P (cut J r) :=
  push_cut (grade_toPush (grade_trace (R.can s s.val.width)
    ⟨a.arena.p, VPlace.mk w⟩ (period_pos u).le)) J r

lemma cut_routed (g : Gate) (J : F (S.slot s).obj.Cut) (r : ℝ) :
    cut (routed S s g J) r = ((S.slot s).vert (gateOn a.script g)).map (cut J r) :=
  push_cut (grade_toPush (gate_grade S.toFoldedSqFull s g)) J r

set_option maxRecDepth 4096 in
lemma rate_screen (hw : s.val.width ≤ scale t) (w : FinEmb a.K a.arena.p) :
    rate (ScreenV S s R w) ≤ scale t * u.P := by
  unfold ScreenV
  rw [rate_F']
  have h := (grade_trace (R.can s s.val.width) ⟨a.arena.p, VPlace.mk w⟩
    (period_pos u).le).len_eq ⊤
  rw [WC.Bundle.trace_top, Stage.Obj.len_top, Stage.Obj.len_top] at h
  change _ = u.P * (S.slot s).obj.vol at h
  rw [S.slot_vol, mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right hw (period_pos u).le)

structure Test (J : F (S.slot s).obj.Cut) : Prop where
  simple : Simple J
  cap : InCap (-(2*1e20)) (2*1e20) J
  mask (v : ℝ) : Mask S.toFoldedSqFull s (cut J v)
  cost : (∫ r in windowV, R.cost s (cut J r)) ≤ scale t * u.X ^ 51

def Tracks (J : F (S.slot s).obj.Cut) (z : SwitchV a.arena (WordV u n k))
    (K : F (S.slot s).obj.Cut) : Prop :=
  ∀ ev sh, z.Realizes ev sh (fun v => tagsV (x.q v) x.e) →
    (𝔼 w ∈ ev, dist (screen S s R w K)
      (screen S s R w (routed S s (x.l.shift (sh w)) J)) ^ 2) ≤
        scale t * u.P / u.L ^ (0.01 : ℝ)

lemma credit_integral {J : F (S.slot s).obj.Cut} (h : Test S s R t J) :
    (∫ r in windowV, x.credit S s (cut J r)) =
      pair J (pushF (realize S.toFoldedSqFull s) (x.signal S)) := by
  have hb : (ind (⊥ : (S.slot s).obj.Cut) : F (S.slot s).obj.Cut) = 0 :=
    cut_ext' fun r => by rw [cut_ind, cut_zero]; split_ifs <;> rfl
  have hz : len (pushF (realize S.toFoldedSqFull s) (x.signal S)) = 0 := by
    have e := grade_len_push (X := FoldedSqFull.State S.toFoldedSqFull)
      (Y := F (S.slot s).obj.Cut) (embed_realize S.toFoldedSqFull s).toGrade (x.signal S)
    exact e.trans (by rw [show len (x.signal S) = 0 from len_signalV _ x.l, mul_zero])
  rw [← spread_pair', h.simple.spread_eq (by rw [hb, pair_zero_left]) h.cap,
    Dose.ind_top_anchor, pair_anchor_left, hz, mul_zero, mul_zero, zero_add]
  rfl

lemma cost_small {J : F (S.slot s).obj.Cut} (h : Test S s R t J) :
    SmallIntegral windowV (fun r => R.cost s (cut J r)) (u.X ^ 52 * scale t) := by
  refine ⟨(h.simple.cutFunc.map (R.cost s)).integrable_of_isFiniteMeasure, h.cost.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (Conjectures.Bsd.ShaAccessExact.param_const_le_X (by norm_num))
      (by decide : 51 ≤ 52)) (scale_pos t).le

set_option maxRecDepth 4096 in
lemma toll_small (hw : s.val.width ≤ scale t)
    {J K : F (S.slot s).obj.Cut} (hj : Test S s R t J) (hk : Test S s R t K)
    (i : Step n k) (b : Bool) (h : x.Tracks S s R t J (x.switch i) K) :
    SmallIntegral windowV (fun r => x.toll S s R t i b (cut J r) (cut K r))
      (scale t / (u.Y : ℝ) ^ 15) := by
  refine proxy_smallV windowV_size (scale_pos t) (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos a.script)
    (x.event i b).card_pos (x.event i b).mass (cost_small S s R t hj) (cost_small S s R t hk)
    (D := fun r => x.legGap S s R i b (cut J r) (cut K r)) ?_
  have j := discrepancyV (u := u) (x.event i b).ne (scale_pos t) windowV
    (X := ScreenV S s R) (rate_screen S s R t hw)
    (x := fun w => screen S s R w K)
    (y := fun w => screen S s R w (routed S s ((x.event i b).gate w) J))
    (h _ _ (x.realizes i b))
  convert j using 1
  funext r
  apply Finset.sum_congr rfl
  intro w _
  rw [cut_screen, cut_screen, cut_routed, dist_comm]

def baseSignal : FoldedSqFull.State S.toFoldedSqFull :=
  dil (√(pG u))⁻¹ (S.meter.read x.l.y)

def Active : Prop :=
  ∃ J, Test S s R t J ∧
    scale t / (u.Y : ℝ) ^ 3 ≤
      pair J (pushF (realize S.toFoldedSqFull s) (x.baseSignal S)) ∧
    ∀ z, ∃ K, Test S s R t K ∧ x.Tracks S s R t J z K

lemma signal_push :
    pushF (realize S.toFoldedSqFull s) (x.signal S) =
      dil (shrinkV u) (pushF (realize S.toFoldedSqFull s) (x.baseSignal S)) := by
  have nn : 0 ≤ shrinkV u := by unfold shrinkV; positivity
  have e : x.signal S = dil (shrinkV u) (x.baseSignal S) :=
    (dil_dil nn (by positivity : 0 ≤ (√(pG u))⁻¹) (S.meter.read x.l.y)).symm
  rw [e]
  exact push_dil' (embed_toPush (embed_realize S.toFoldedSqFull s)) _ _

/-- A single threshold meets all costs and signal constraints simultaneously. -/
theorem harvest (hw : s.val.width ≤ scale t) (act : x.Active S s R t) :
    ∃ (M : (S.slot s).obj.Cut) (N : Step n k → (S.slot s).obj.Cut),
      Mask S.toFoldedSqFull s M ∧ (∀ i, Mask S.toFoldedSqFull s (N i)) ∧
      AheadV (targetV u) (scale t) (x.credit S s M)
        (fun i b => x.toll S s R t i b M (N i)) := by
  obtain ⟨J, hj, sig, tr⟩ := act
  choose K hk track using (fun i => tr (x.switch i))
  have iz : IntegrableOn (fun r => x.credit S s (cut J r)) windowV volume :=
    (hj.simple.cutFunc.map (x.credit S s)).integrable_of_isFiniteMeasure
  have hz : scale t / (u.Y : ℝ) ^ 7 ≤ ∫ r in windowV, x.credit S s (cut J r) := by
    have nn : 0 ≤ shrinkV u := by unfold shrinkV; positivity
    rw [x.credit_integral S s R t hj, x.signal_push S s, pair_dil_right nn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sig nn)
    rw [shrinkV, div_mul_div_comm, one_mul, ← pow_add]
  obtain ⟨r, _, good⟩ := aheadV (I := windowV) measurableSet_Ioc windowV_size x.dim
    (scale_pos t) iz hz
    (c := fun i b w => x.toll S s R t i b (cut J w) (cut (K i) w))
    (fun i b => x.toll_small S s R t hw hj (hk i) i b (track i))
  exact ⟨_, _, hj.mask r, fun i => (hk i).mask r, good⟩

def HasActivation (t : ℚ) : Prop :=
  ∃ (s : S.menu) (R : Dose S.toFoldedSqFull a.arena.p) (cash : ℝ),
    (∀ v, dist (shift (R.Q v) cash) (dil (scale t) (x.test (hereV (a := a) S) v)) ≤
        scale t / 1e50) ∧
    s.val.nu ≤ 10 ∧ s.val.width = scale t * 0.1 ∧
    (∀ i b w, R.Fixed ((x.event i b).gate w)) ∧
    (∑ v, VPlaceWeight v * pair (R.Q v) (x.signal S)) = 0 ∧
    x.Active S s R t

theorem hasHarvest_of_activation (h : x.HasActivation S t) : x.HasHarvest S t := by
  obtain ⟨s,R,cash,near,hν,hw,hf,hz,act⟩ := h
  have le : s.val.width ≤ scale t := by linarith only [hw, scale_pos t]
  obtain ⟨M,N,hm,hn,ha⟩ := x.harvest S s R t le act
  exact ⟨s,R,cash,M,N,Conjectures.Bsd.ShaAccessExact.Near.of_forall near,hν,by linarith only [hw, scale_pos t],hf,hz,hm,hn,ha⟩

end ExperimentV

/-- Uniform activation at an exact-price site. The account must be chosen before
the model. Each base test must track every switch in the active scene. -/
def Activates : Prop :=
  ∀ {u : ParamV} (a : ActDataV u) (_kit : Jets.MatrixKitV a),
    ∃ ac : AccountV a, ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
      TensorModel (hereV (a := a) S) →
      ∀ {n k : ℕ} (x : ExperimentV a n k) (t : ℚ),
        ac.bill t S.fee ≤ 21 → x.HasActivation S t

theorem harvests_of_activation (h : Activates) : Harvests := by
  intro u a kit
  obtain ⟨ac,hac⟩ := h a kit
  exact ⟨ac, fun S hm T _ _ x t low => x.hasHarvest_of_activation S t (hac S hm T x t low)⟩

theorem accessVExact_of_activation [CrossTheoryExact] (h : Activates) : AccessVExact :=
  accessVExact_of_harvest (harvests_of_activation h)

namespace ExperimentV
variable (x : ExperimentV a n k) (S : ModelFull a.script) (t : ℚ)

def marker (v : VPlace a.K a.arena.p) := tagsV (n := n) (k := k) (x.q v) x.e ∘ x.l.mark

def ideal (v : VPlace a.K a.arena.p) : FoldedSqFull.State S.toFoldedSqFull :=
  dil (scale t) (dil (multiplierV u) (S.meter.read (x.marker v)))

def doseAt (g : Levels) : Dose S.toFoldedSqFull a.arena.p where
  active := a.arena.unram
  g := centeredGrid g
  Q v := shift (g.round (x.ideal S t v)) (-g.hi)
  supports v := center_supports g _
  hi := center_hi g
  cheap v := lives_shift' (lives_round (lives_dil' (lives_dil'
    (show Lives (cheapLattice' S.toFoldedSqFull) (S.meter.read (x.marker v))
      from fun r => S.cheap_eval (reading (x.marker v)) r) _) _) g) _

lemma dose_available :
    ∀ᶠ j : ℕ in atTop, ∀ v, dist (shift ((x.doseAt S t (Levels.approx j)).Q v)
      (Levels.approx j).hi) (x.ideal S t v) ≤ scale t / 1e50 := by
  refine eventually_all.mpr fun v => ?_
  have e := (Metric.tendsto_nhds.mp (Levels.tendsto_round_approx (x.ideal S t v)))
    (scale t / 1e50) (div_pos (scale_pos _) (by norm_num))
  filter_upwards [e] with j hj
  change dist (shift (shift _ (-(Levels.approx j).hi)) (Levels.approx j).hi) _ ≤ _
  rw [shift_shift, neg_add_cancel, shift_zero_eq]
  exact hj.le

lemma event_fixed (g : Levels) (i : Step n k) (b : Bool) (w) :
    (x.doseAt S t g).Fixed ((x.event i b).gate w) := by
  intro v
  let k := (x.event i b).gate w
  have e : gateAct S.motion k (x.ideal S t v) = x.ideal S t v := by
    unfold ideal
    rw [gateAct_dil', gateAct_dil', ← S.action]
    have he (z : TapeBits) : x.marker v (k z) = x.marker v z :=
      congrArg (tagsV (n := n) (k := _) (x.q v) x.e) (keeps_mark x.l (x.sh i b w) z)
    rw [show gateAct S.meter.action k (S.meter.read (x.marker v)) =
      S.meter.read (x.marker v) from read_fixed S.meter _ k he]
  change gateAct S.motion k (shift (g.round (x.ideal S t v)) (-g.hi)) = _
  rw [gateAct_shift']
  exact congrArg (fun z => shift z (-g.hi)) (round_fixed (X := FoldedSqFull.State S.toFoldedSqFull) S.motion k e g)

lemma marker_on (v) : S.meter.Ch x.l.mark.bits (S.meter.read (x.marker v)) := by
  refine ⟨reading (x.marker v), ?_, rfl⟩
  have hd : DependsOn (x.marker v) (x.l.mark.bits : Set ℕ) :=
    fun _ _ h => congrArg (tagsV (n := n) (k := k) (x.q v) x.e) (x.l.mark.dep h)
  unfold reading
  split
  · next h => exact h.choose_spec.choose_spec.2 _ hd
  · exact ⟨⟨fun _ _ _ => rfl, fun _ _ h => h⟩, by simp⟩

lemma signal_fee (T : TensorModel (hereV (a := a) S)) (g : Levels) :
    (∑ v, VPlaceWeight v * pair ((x.doseAt S t g).Q v) (x.signal S)) = 0 := by
  refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
  have hm : T.block.On x.l.mark.bits ((x.doseAt S t g).Q v) :=
    lives_shift' (lives_round (lives_dil' (lives_dil'
      (T.ch_on (x.marker_on S v)) (multiplierV u)) (scale t)) g) _
  have hs : T.block.On x.l.y.bits (x.signal S) :=
    lives_dil' (T.ch_on (read_on S.meter x.l.y)) (normerV u)
  exact (block_pair T.block (Finset.disjoint_coe.mpr x.l.disj.symm) hm hs).trans
    (mul_eq_zero_of_right _ (len_signalV _ x.l))

def slotAt (menu : targetMenu ≤ S.menu) : S.menu := ⟨actSlot t, menu (slot_target t)⟩

/-- The charge, common grid, signals and exact activation slot no longer need
to be supplied by the account proof. Only the simultaneous tests are needed. -/
def Tested (menu : targetMenu ≤ S.menu) : Prop :=
  ∀ᶠ j : ℕ in atTop, x.Active S (slotAt S t menu) (x.doseAt S t (Levels.approx j)) t

theorem activation_of_tested (menu : targetMenu ≤ S.menu)
    (T : TensorModel (hereV (a := a) S)) (h : x.Tested S t menu) : x.HasActivation S t := by
  obtain ⟨j,hj,act⟩ := ((x.dose_available S t).and h).exists
  exact ⟨slotAt S t menu, x.doseAt S t (Levels.approx j), (Levels.approx j).hi,
    hj, slot_nu t, slot_width t, x.event_fixed S t _, x.signal_fee S t T _, act⟩

end ExperimentV

/-- Simultaneous tests at the activation stamp, on the canonical sequence of
rounded markers. The account is fixed before the model and experiment. -/
def TrialTests : Prop :=
  ∀ {u : ParamV} (a : ActDataV u) (_kit : Jets.MatrixKitV a),
    ∃ ac : AccountV a, ∀ (S : ModelFull a.script) (menu : targetMenu ≤ S.menu),
      TensorModel (hereV (a := a) S) →
      ∀ {n k : ℕ} (x : ExperimentV a n k) (t : ℚ),
        ac.bill t S.fee ≤ 21 → x.Tested S t menu

theorem accessVExact_of_tests [CrossTheoryExact] (h : TrialTests) : AccessVExact := by
  apply accessVExact_of_activation
  intro u a kit
  obtain ⟨ac,ha⟩ := h a kit
  exact ⟨ac, fun S menu T _ _ x t low => x.activation_of_tested S t menu T (ha S menu T x t low)⟩

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaOpsExactSupportsFull

/-- Conditional composition of the three remaining inputs. -/
theorem blockAccessVExact_of_tests
    (hp : [TapeTheoryFull] → [FlagTheory.{1}] →
      ∀ {D : Script} {S : FoldedSqFull D} {p} (R : Dose S p) (s : S.menu) (w), R.Passes s w)
    (hm : [TapeTheoryFull] → ∀ {D : Script} (S : FoldedSqFull D) (s : S.menu), MaskRegular S s)
    (ht : [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → Assembly.TrialTests) :
    BlockAccessVExact := by
  intro _ _ _
  letI : CrossTheoryExact := crossTheoryExact_of_pass (fun R s w => hp R s w) (fun S s => hm S s)
  exact Assembly.accessVExact_of_tests ht

end Conjectures.Bsd.ShaOpsExactSupportsFull
