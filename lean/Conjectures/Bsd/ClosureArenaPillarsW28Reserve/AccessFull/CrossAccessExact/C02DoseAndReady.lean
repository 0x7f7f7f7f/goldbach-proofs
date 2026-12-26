import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C01MeshAndPath

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaFiniteness/Cross/Dose, Cost, Readout and MaskDef, SendMotion, TapeFull/Read, Flags/Asymptotic. Exact grid comparison.
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaOpsExactSupportsFull

open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.PriceFixed.Fsq

namespace Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## A common interpretation of the two grid representations -/

section Grid
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : FoldedSqFull D) {p : Nat.Primes}

theorem support_iff {X : Type 1} [Flags X] (g : Levels) (x : X) :
    SupportsExact g x ↔ g.Supports' x := Iff.rfl

theorem rounds_eq {K : Type} [Field K] [NumberField K] {L : Type*}
    (g : Levels) (f : VPlace K p → Fin g.n → L) :
    levelsRounds g f = g.rounds f := by
  rw [levelsRounds, Levels.rounds_eq, List.ofFn_eq_map, List.map_reverse]
  rfl

theorem charges_eq (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    charges S g Q = charges' S g Q := by
  rw [charges, rounds_eq]
  rfl

theorem quoteFlag_eq {B : S.tape.Hist} (h : Stored' S B) :
    quoteFlag S B = quoteFlag' S B := by
  have hc (t : ℝ) : (cut (quoteFlag' S B) t).val = cut (tapePrice S.tape B) t := by
    change _ = cut (Tp.price' S.tape B) t
    rw [← h.raw_quoteFlag]
    exact (push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut)
      (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S))
      (quoteFlag' S B) t).symm
  have ex : ∃ y : FoldedSqFull.State S, ∀ t : ℝ,
      (cut y t).val = cut (tapePrice S.tape B) t := ⟨_,hc⟩
  rw [quoteFlag, dif_pos ex]
  exact cut_ext' fun t => Subtype.ext ((ex.choose_spec t).trans (hc t).symm)

theorem gridPrice_eq (hp : Unram D.K p) (g : Levels)
    (Q : VPlace D.K p → FoldedSqFull.State S) :
    gridPrice S g Q = gridPrice' S g Q := by
  rw [gridPrice, charges_eq, quoteFlag_eq S (stored_charges' S g Q hp)]
  rfl

theorem pricing_iff (hp : Unram D.K p)
    (f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S) :
    PricingExact S p f ↔ Conjectures.Bsd.PriceFixed.PricingExact S p f := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.law, h.act, h.zero⟩
    · intro g Q hg
      exact (h.grid hg).trans (gridPrice_eq S hp g Q)
    · intro g Q hg B X
      rw [← charges_eq]
      exact h.gain hg B X
  · intro h
    refine ⟨?_, ?_, h.law, h.act, h.zero⟩
    · intro g Q hg
      exact (h.grid hg).trans (gridPrice_eq S hp g Q).symm
    · intro g Q hg B X
      rw [charges_eq]
      exact h.gain hg B X

theorem canonicalPrice_spec (hp : Unram D.K p) : PricingExact S p (price' S (p := p)) :=
  (pricing_iff S hp _).mpr (pricingExact_proof' S hp)

theorem pin_price (hp : Unram D.K p)
    {f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S}
    (h : PricingExact S p f) : f = price' S (p := p) :=
  eq_price'_of_pricingExact S hp ((pricing_iff S hp f).mp h)

theorem selected_price [BasicPriceTheoryExact] (hp : Unram D.K p) :
    (BasicPriceTheoryExact.has S hp).choose = price' S (p := p) :=
  pin_price S hp (BasicPriceTheoryExact.has S hp).choose_spec

theorem basicExact : BasicPriceTheoryExact where
  has S _ hp := ⟨price' S, canonicalPrice_spec S hp⟩

theorem priceExact : PriceTheoryExact where
  toBasicPriceTheoryExact := basicExact
  diag S _ hp _ hx := by
    have : BasicPriceTheoryExact := basicExact
    rw [selected_price S hp]
    exact price_const' S hp hx
  asymptote S _ hp x := by
    have : BasicPriceTheoryExact := basicExact
    rw [selected_price S hp]
    exact asymptote_price' S hp x
  inc S _ hp _ _ h c e hc he := by
    have : BasicPriceTheoryExact := basicExact
    rw [selected_price S.toFoldedSqFull hp]
    exact inc_price' S hp h c e hc he

theorem site_price [PriceTheoryExact] (M : ModelFull D) (hp : Unram D.K p) (menu : Menu) :
    (ModelFullExact.exactSite M hp menu).price = price' M.toFoldedSqFull (p := p) :=
  selected_price M.toFoldedSqFull hp

end Grid

theorem blockPriceExact : [TapeTheoryFull] → [FlagTheory.{1}] → PriceTheoryExact := by
  intro _ _
  exact priceExact

/-! ## Slot realization and vertical readout -/

namespace Cross

variable {D : Script}

theorem goodOne (D : Script) : Op.Good D.n (1 : D.R) :=
  (op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))).1

theorem ratProj (D : Script) (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
  intro σ
  rw [scriptProj_apply]
  split
  · exact scriptBopRat_one D σ
  · exact scriptBopRat_zero D σ

section Projection
variable {C : Stage} {X : C.Obj} (P : BAction D X)

theorem proj_ortho : StageOrtho (fun σ => P.pr {σ}) where
  sq i := BAct.pr_sq P {i} (ratProj D _)
  mul {i j} h := by
    change (P.act (scriptProj D {i})).comp (P.act (scriptProj D {j})) = 0
    rw [← P.act_mul (ratProj D _) (ratProj D _), scriptProj_mul_singleton,
      if_neg (show j ∉ ({i} : Set D.Br) from Ne.symm h), BAct.act_zero]

theorem sum_proj : ∑ σ : D.Br, P.pr {σ} = 1 := by
  classical
  have aux (s : Finset D.Br) :
      ∑ σ ∈ s, P.pr {σ} = P.act (∑ σ ∈ s, scriptProj D {σ}) := by
    induction s using Finset.induction_on with
    | empty => simp [BAct.act_zero]
    | @insert a s ha ih =>
      have hr : scriptBopRat D (∑ σ ∈ s, scriptProj D {σ}) := by
        intro τ
        rw [Finset.sum_apply]
        exact rat_sum s (fun σ _ => ratProj D {σ} τ)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, P.act_add (ratProj D _) hr, ih]
  rw [aux, sum_scriptProj, P.act_one]
  rfl

end Projection

variable [TapeTheoryFull] (S : FoldedSqFull D)

def realize (s : S.menu) (X : S.states) := S.view s X.val

theorem len_view (s : S.menu) {X : S.tape.Cut} (hX : S.Good X) :
    len (S.view s X) = s.val.width * len X :=
  coreFixed_len_view S.tie.toCoreFixed (fun t => proj_ortho (S.slot t).toBAction)
    (fun t => sum_proj (S.slot t).toBAction) s hX

theorem embed_realize (s : S.menu) : Embed s.val.width (realize S s) where
  nonneg := (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos _).le
  top := coreFixed_view_top S.tie.toCoreFixed (fun t _ h => len_view S t h) s
  mono := by
    intro X Y h
    apply inf_eq_left.mp
    change S.view s X.val ⊓ S.view s Y.val = S.view s X.val
    rw [← coreFixed_view_inf S.tie.toCoreFixed (goodOne D) s (state_good' S X)
      (state_good' S Y), inf_eq_left.mpr (show X.val ≤ Y.val from h)]
  len_eq X := len_view S s (state_good' S X)
  inf X Y := coreFixed_view_inf S.tie.toCoreFixed (goodOne D) s
    (state_good' S X) (state_good' S Y)

def readout (q : Nat.Primes) (d : ℝ) (X : S.states) := S.tape.read q d X.val

theorem grade_readout (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Grade d (readout S q d) where
  nonneg := hd
  top := by
    apply eq_of_len_eq le_top
    change len (S.tape.read q d (⊤ : S.states).val) = (S.V d).obj.vol
    rw [S.tape_valid.len_read q hd (state_adm' S ⊤), S.V_vol, max_eq_left hd,
      show len (⊤ : S.states).val = 1 from S.tape_valid.total_cut, mul_one]
  mono X Y h := S.tape_valid.read_mono q d (state_adm' S X) (state_adm' S Y) h
  len_eq X := S.tape_valid.len_read q hd (state_adm' S X)

theorem neutral_readout (q : Nat.Primes) (d : ℝ) (X : S.states) :
    (S.V d).Neutral (readout S q d X) :=
  S.tape_valid.deg_read q d (state_adm' S X)

theorem readout_inf (q : Nat.Primes) (d : ℝ) {X Y : S.states}
    (h : S.tape.Cheap X.val) (k : S.tape.Cheap Y.val) :
    readout S q d (X ⊓ Y) = readout S q d X ⊓ readout S q d Y := by
  change S.tape.read q d (X.val ⊓ Y.val) = S.tape.read q d X.val ⊓ S.tape.read q d Y.val
  rw [S.tape_valid.read_cheap q d (Tp.cheap_inf' S.tape S.tape_valid h k),
    S.tape_valid.read_cheap q d h, S.tape_valid.read_cheap q d k, S.tape_valid.sat_inf]
  rfl

theorem gap_readout (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) {X Y : S.states}
    (h : S.tape.Cheap X.val) (k : S.tape.Cheap Y.val) :
    gap (readout S q d X) (readout S q d Y) = d * gap X Y := by
  rw [gap, ← readout_inf S q d h k, (grade_readout S q hd).len_eq,
    (grade_readout S q hd).len_eq, gap, mul_sub]

theorem readout_cut [FlagTheory.{1}] (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d)
    (x : FoldedSqFull.State S) (t) :
    cut (pushF (readout S q d) x) t = readout S q d (cut x t) :=
  push_cut (grade_toPush (grade_readout S q hd)) x t

inductive Mask (s : S.menu) : (S.slot s).obj.Cut → Prop
  | bot : Mask s ⊥
  | top : Mask s ⊤
  | view {X} (h : S.Fine X) : Mask s (S.view s X)
  | ker (t : S.menu) (h : t.val.Thin s.val) : Mask s (S.res s t).ker
  | inf {X Y} (hx : Mask s X) (hy : Mask s Y) : Mask s (X ⊓ Y)
  | sup {X Y} (hx : Mask s X) (hy : Mask s Y) : Mask s (X ⊔ Y)
  | map {X} {T : D.Bop} (h : Mask s X) (r : scriptBopRat D T) :
      Mask s (((S.slot s).act T).map X)
  | comap {X} {T : D.Bop} (h : Mask s X) (r : scriptBopRat D T) :
      Mask s (((S.slot s).act T).comap X)

variable [FlagTheory.{1}]

structure Dose (p : Nat.Primes) where
  active : Unram D.K p
  g : Levels
  Q : VPlace D.K p → FoldedSqFull.State S
  supports (v) : SupportsExact g (Q v)
  hi : g.hi = 0
  cheap (v) : Lives (cheapLattice' S) (Q v)

namespace Dose

open Conjectures.Bsd.ShaOpsSweetspotV2

variable {S} {p : Nat.Primes} (R : Dose S p)

def hist : S.tape.Hist := charges S R.g R.Q

def price [BasicPriceTheoryExact] : FoldedSqFull.State S :=
  (BasicPriceTheoryExact.has S R.active).choose R.Q

def quoteOn [BasicPriceTheoryExact] (s : S.menu) : F (S.slot s).obj.Cut :=
  pushF (realize S s) R.price

def Fixed (k : Gate) : Prop := ∀ v, gateAct S.motion k (R.Q v) = R.Q v

lemma hist_eq : R.hist = charges' S R.g R.Q := charges_eq S _ _

lemma stored : Stored' S R.hist := by
  rw [R.hist_eq]
  exact stored_charges' S _ _ R.active

lemma hist_at : R.hist.At (fun v => v.1 = p) := by
  rw [R.hist_eq]
  exact charges_at' S _ _

lemma hist_fine : R.hist.On S.Fine := by
  rw [R.hist_eq, on_charges']
  exact fun v i => (cheap_nice' S ((mem_cheapLattice' S).mp (R.cheap v _))).toFine

lemma hist_gate {k : Gate} (h : R.Fixed k) :
    R.hist.instCut (S.tape.act (Op.gate k)).map = R.hist := by
  change R.hist.instCut (Tp.motion S.tape S.tape_valid k) = R.hist
  rw [R.hist_eq, ← charges_act' S _ _ k, show (fun v => gateAct S.motion k (R.Q v)) = R.Q
    from funext h]

abbrev can (s : S.menu) (w : ℝ) := chargedWithFull S R.hist s w

abbrev bar (s : S.menu) (u : FinEmb D.K p) (P : ℝ) :=
  (R.can s s.val.width).trace ⟨p, VPlace.mk u⟩ P

variable [BasicPriceTheoryExact]

lemma price_eq : R.price = price' S R.Q := by rw [price, selected_price S R.active]

lemma cut_price (t : ℝ) : (cut R.price t).val = S.tape.hn R.hist (-t) := by
  rw [R.price_eq, cut_price_val' S R.active R.supports, R.hi, zero_sub, R.hist_eq]

lemma nice_cut_price (t : ℝ) : S.Nice (cut R.price t).val := by
  rw [R.cut_price]
  exact R.stored.nice_hn _

lemma cut_quoteOn (s : S.menu) (t : ℝ) :
    cut (R.quoteOn s) t = S.view s (S.tape.hn R.hist (-t)) := by
  rw [← R.cut_price]
  exact push_cut (X := FoldedSqFull.State S) (Y := F (S.slot s).obj.Cut)
    (embed_toPush (embed_realize S s)) R.price t

lemma len_price : len R.price = ∑ v, VPlaceWeight v * len (R.Q v) :=
  (BasicPriceTheoryExact.has S R.active).choose_spec.law.trace (fun _ => trivial)

lemma deg_top : S.tape.deg R.hist ⊤ = len R.price := by
  have hr : rawFlag' S R.price = Tp.price' S.tape R.hist := by
    rw [R.price_eq, raw_price' S R.active R.supports, R.hi, shift_zero, R.hist_eq]
  rw [← Tp.len_price' S.tape S.tape_valid, ← hr, len_rawFlag']

lemma pair_le_deg (X : S.states) (hX : S.tape.Cheap X.val) :
    (∑ v, VPlaceWeight v * pair (R.Q v) (ind X : FoldedSqFull.State S)) ≤
      S.tape.deg R.hist X.val := by
  have h := (BasicPriceTheoryExact.has S R.active).choose_spec.gain R.supports [] X
  rw [tape_deg_nil, hX.2, neg_zero, zero_add, List.append_nil, R.hi, zero_mul, add_zero] at h
  exact h

def cost (s : S.menu) (M : (S.slot s).obj.Cut) : ℝ :=
  ((S.slot s).can s.val.width).mass - (R.can s s.val.width).price M +
    s.val.rate * pair (R.quoteOn s) (ind M : F (S.slot s).obj.Cut)

end Dose
end Cross
end Conjectures.Bsd.ShaOpsExactSupportsFull

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

open Filter Topology MeasureTheory
open Stage.Obj
open scoped unitInterval

/-! ## Motion on sections -/

section Motion
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

lemma send_inv (w : ℝ) (g : Gate) :
    (S.send (Op.gate g⁻¹) w w).comp (S.send (Op.gate g) w w) = Stage.Obj.id (S.V w).obj := by
  rw [← Tp.send_gate_mul, inv_mul_cancel, Tp.send_gate_one]

lemma send_inj (w : ℝ) (g : Gate) : Function.Injective (S.send (Op.gate g) w w) :=
  (show Function.LeftInverse (S.send (Op.gate g⁻¹) w w) (S.send (Op.gate g) w w)
    from fun x => DFunLike.congr_fun (send_inv S w g) x).injective

lemma send_integral (w : ℝ) (g : Gate) :
    (S.V w).Integral (S.V w) (S.send (Op.gate g) w w) := by
  have h := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g
  exact S.send_integral h.1 (by rw [h.2, add_zero])

def sendMotion (w : ℝ) : GateAction (S.V w).obj.Cut where
  toFun g :=
    { toOrderIso :=
        { toFun := (S.send (Op.gate g) w w).map
          invFun := (S.send (Op.gate g⁻¹) w w).map
          left_inv := fun U => by rw [← Hom.comp_map, send_inv S, Hom.id_map]
          right_inv := fun U => by
            rw [← Hom.comp_map, ← Tp.send_gate_mul, mul_inv_cancel, Tp.send_gate_one, Hom.id_map]
          map_rel_iff' := by
            intro U V
            change (S.send (Op.gate g) w w).map U ≤ (S.send (Op.gate g) w w).map V ↔ U ≤ V
            rw [Hom.gc, Hom.comap_map_of_injective (send_inj S w g)] }
      len_eq := Hom.len_map_of_injective (send_inj S w g) }
  map_one' := RIso.ext fun U => by
    change (S.send (Op.gate 1) w w).map U = U
    rw [Tp.send_gate_one, Hom.id_map]
  map_mul' g h := RIso.ext fun U => by
    change (S.send (Op.gate (g * h)) w w).map U =
      (S.send (Op.gate g) w w).map ((S.send (Op.gate h) w w).map U)
    rw [Tp.send_gate_mul, Hom.comp_map]

lemma digAct_send (q : Nat.Primes) (d : ℝ) {f : D.R}
    (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ 0) :
    S.tape.digAct q d f = S.send f d d := by
  have h := S.tape_valid.digit_act q d hf (show d + Op.cost D.n f ≤ d by linarith)
  rw [S.tape_valid.digit_self] at h
  exact h.symm

lemma digAct_one (q : Nat.Primes) (d : ℝ) : S.tape.digAct q d 1 = 1 := by
  have h := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  rw [digAct_send S q d h.1 h.2.le, ← op_gate_one, Tp.send_gate_one]
  rfl

lemma readout_motion (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (g : Gate) (X : S.states) :
    readout S q d (S.motion g X) = sendMotion S d g (readout S q d X) := by
  have h := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g
  have k := S.tape_valid.read_map q d h.1 (state_adm' S X) (state_adm' S (S.motion g X))
    (coe_motion' S g X).ge
  rw [digAct_send S q d h.1 h.2.le] at k
  symm
  refine eq_of_len_eq (show sendMotion S d g _ ≤ _ from k) ?_
  rw [(sendMotion S d g).len_eq, (grade_readout S q hd).len_eq,
    (grade_readout S q hd).len_eq, (S.motion g).len_eq]

lemma push_readout_motion [FlagTheory.{1}] (q : Nat.Primes) {d : ℝ}
    (hd : 0 ≤ d) (g : Gate) (x : FoldedSqFull.State S) :
    pushF (readout S q d) (gateAct S.motion g x) =
      gateAct (sendMotion S d) g (pushF (readout S q d) x) := by
  refine cut_ext' fun t => ?_
  rw [readout_cut S q hd, gateAct_cut', gateAct_cut', readout_cut S q hd, readout_motion S q hd]

end Motion

/-! ## Loss of rank on the vertical readout -/

section Limits
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D) {d : ℝ} {X Y : S.tape.Cut}

lemma adm_inf (h : S.tape.Adm X) (k : S.tape.Adm Y) : S.tape.Adm (X ⊓ Y) := by
  let f : S.tape.Cut × S.tape.Cut → S.tape.Cut := fun p => p.1 ⊓ p.2
  have H : (X,Y) ∈ closure ({X | S.tape.Small X} ×ˢ {Y | S.tape.Small Y}) := by
    rw [closure_prod_eq]; exact ⟨h,k⟩
  exact (closure_minimal (s := {X | S.tape.Small X} ×ˢ {Y | S.tape.Small Y}) (t := f ⁻¹' closure {Z | S.tape.Small Z})
    (fun _ h => subset_closure (Tp.small_inf' S.tape S.tape_valid h.1 h.2))
    (isClosed_closure.preimage (show Continuous f from continuous_inf))) H

lemma gap_read_le (q : Nat.Primes) (hd : 0 ≤ d) (h : S.tape.Adm X) (k : S.tape.Adm Y) :
    gap (S.tape.read q d X) (S.tape.read q d Y) ≤ d * gap X Y := by
  have a := adm_inf S h k
  rw [gap, gap, mul_sub, S.tape_valid.len_read q hd h, ← S.tape_valid.len_read q hd a]
  exact sub_le_sub le_rfl (len_mono (le_inf
    (S.tape_valid.read_mono q d a h inf_le_left)
    (S.tape_valid.read_mono q d a k inf_le_right)))

lemma sum_gap_loss (s : Finset Nat.Primes) (hd : 0 ≤ d)
    (h : S.tape.Small X) (k : S.tape.Small Y) :
    ∑ q ∈ s, (d * gap X Y - gap (S.tape.read q d X) (S.tape.read q d Y)) ≤
      S.tape.ht X + S.tape.ht Y := by
  have ho := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  have H := S.tape_valid.read_rebate s ho.1 h k (fun _ => d)
  simp only [S.tape_valid.act_one, Hom.one_map, digAct_one, ho.2, add_zero] at H
  refine Eq.trans_le (Finset.sum_congr rfl fun q _ => ?_) H
  have a : S.tape.Adm (X ⊔ Y) := subset_closure (Tp.small_sup' S.tape S.tape_valid h k)
  have hx : S.tape.Adm X := subset_closure h
  have hy : S.tape.Adm Y := subset_closure k
  rw [gap_eq_sup X Y, gap_eq_sup (S.tape.read q d X), gap,
    inf_eq_right.mpr (sup_le (S.tape_valid.read_mono q _ hx a le_sup_left)
      (S.tape_valid.read_mono q _ hy a le_sup_right)),
    S.tape_valid.len_read q hd hy, S.tape_valid.len_read q hd a]
  ring

lemma gap_read_small_tendsto (hd : 0 ≤ d) (h : S.tape.Small X) (k : S.tape.Small Y) :
    Tendsto (fun q => gap (S.tape.read q d X) (S.tape.read q d Y)) cofinite (𝓝 (d * gap X Y)) := by
  have H : Summable (fun q => d * gap X Y - gap (S.tape.read q d X) (S.tape.read q d Y)) :=
    summable_of_sum_le (fun q => sub_nonneg.mpr (gap_read_le S q hd (subset_closure h) (subset_closure k)))
      (fun s => sum_gap_loss S s hd h k)
  simpa only [sub_sub_cancel, sub_zero] using H.tendsto_cofinite_zero.const_sub (d * gap X Y)

lemma gap_read_tendsto (hd : 0 ≤ d) (h : S.tape.Adm X) (k : S.tape.Adm Y) :
    Tendsto (fun q => gap (S.tape.read q d X) (S.tape.read q d Y)) cofinite (𝓝 (d * gap X Y)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr =>
    Eventually.of_forall fun q => (gap_read_le S q hd h k).trans_lt hr⟩
  have H : (X,Y) ∈ closure ({X | S.tape.Small X} ×ˢ {Y | S.tape.Small Y}) := by
    rw [closure_prod_eq]; exact ⟨h,k⟩
  have hopen : IsOpen {p : S.tape.Cut × S.tape.Cut |
      d * gap p.1 X + r + d * gap Y p.2 < d * gap p.1 p.2} :=
    isOpen_lt (((continuous_const.mul (continuous_gap_comp continuous_fst continuous_const)).add
      continuous_const).add (continuous_const.mul (continuous_gap_comp continuous_const continuous_snd)))
      (continuous_const.mul continuous_gap)
  obtain ⟨⟨U,V⟩, huv, hu, hv⟩ := mem_closure_iff.mp H _ hopen
    (by simpa only [Set.mem_setOf, gap_self, mul_zero, zero_add, add_zero] using hr)
  change S.tape.Small U at hu
  change S.tape.Small V at hv
  filter_upwards [(gap_read_small_tendsto S hd hu hv).eventually_const_lt huv] with q hq
  change d * gap U X + r + d * gap Y V < gap (S.tape.read q d U) (S.tape.read q d V) at hq
  linarith only [hq, gap_read_le S q hd (subset_closure hu) h,
    gap_read_le S q hd k (subset_closure hv),
    gap_triangle (S.tape.read q d U) (S.tape.read q d X) (S.tape.read q d V),
    gap_triangle (S.tape.read q d X) (S.tape.read q d Y) (S.tape.read q d V)]

lemma gap_readout_tendsto (hd : 0 ≤ d) (X Y : S.states) :
    Tendsto (fun q => gap (readout S q d X) (readout S q d Y)) cofinite (𝓝 (d * gap X Y)) :=
  gap_read_tendsto S hd (state_adm' S X) (state_adm' S Y)

end Limits

section PushLimits
variable [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {f : ι → Obj X → Obj Y} {c : ℝ}
variable (hf : ∀ i, Push c (f i))
variable (h : ∀ U V, Tendsto (fun i => gap (f i U) (f i V)) l (𝓝 (c * gap U V)))
include hf h

theorem gap_push_tendsto (x y : X) :
    Tendsto (fun i => gap (push (f i) x : Y) (push (f i) y)) l (𝓝 (c * gap x y)) := by
  simp_rw [← integral_gap_cut']
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => c * gap (cut x t) (cut y t)) ?_ ?_
    ((integrable_gap_cut' x y).const_mul c) ?_
  · exact Eventually.of_forall fun _ => (integrable_gap_cut' ..).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..), push_cut (hf i), push_cut (hf i)]
    exact (hf i).gap_le ..
  · apply Eventually.of_forall
    intro t
    simpa only [push_cut (hf _)] using h (cut x t) (cut y t)

theorem call_push_tendsto (x y : X) (s : ℝ) :
    Tendsto (fun i => call (push (f i) x : Y) (push (f i) y) s)
      l (𝓝 (c * call x y s)) := by
  simpa only [call, push_shift' (hf _)] using gap_push_tendsto hf h y (shift x s)

theorem dist_push_sq_tendsto (x y : X) :
    Tendsto (fun i => dist (push (f i) x : Y) (push (f i) y) ^ 2)
      l (𝓝 (c * dist x y ^ 2)) := by
  simp_rw [← area_bt', area]
  rw [mul_left_comm c, ← integral_const_mul]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => c * (call x y t + call y x t)) ?_ ?_
    ((Integrable.add (LawTheory.integrableOn_call x y 0) (LawTheory.integrableOn_call y x 0)).const_mul c) ?_
  · exact Eventually.of_forall fun _ =>
      (Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (add_nonneg (call_nonneg ..) (call_nonneg ..)), mul_add]
    exact add_le_add (push_call_le (hf i) ..) (push_call_le (hf i) ..)
  · refine Eventually.of_forall fun s => ?_
    rw [mul_add]
    exact (call_push_tendsto hf h ..).add (call_push_tendsto hf h ..)

end PushLimits

section Readout
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : FoldedSqFull D)
    {d : ℝ} (hd : 0 ≤ d)

include hd in
theorem dist_push_readout_tendsto (x y : FoldedSqFull.State S) :
    Tendsto (fun q => dist (pushF (readout S q d) x) (pushF (readout S q d) y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2)) := by
  have : IsCountablyGenerated (cofinite : Filter Nat.Primes) := by
    rw [← (show Function.Injective (fun q : Nat.Primes => q.val) from Subtype.val_injective).comap_cofinite_eq,
      Nat.cofinite_eq_atTop]
    infer_instance
  exact dist_push_sq_tendsto (fun q => grade_toPush (grade_readout S q hd))
    (gap_readout_tendsto S hd) x y

include hd in
theorem call_readout_cheap (q : Nat.Primes) {x y : FoldedSqFull.State S}
    (hx : ∀ t, S.tape.Cheap (cut x t).val) (hy : ∀ t, S.tape.Cheap (cut y t).val) (s : ℝ) :
    call (pushF (readout S q d) x) (pushF (readout S q d) y) s = d * call x y s := by
  rw [call, call, ← integral_gap_cut', ← integral_gap_cut' y, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cut_shift, readout_cut S q hd]
  exact gap_readout S q hd (hy _) (hx _)

include hd in
theorem dist_readout_cheap (q : Nat.Primes) {x y : FoldedSqFull.State S}
    (hx : ∀ t, S.tape.Cheap (cut x t).val) (hy : ∀ t, S.tape.Cheap (cut y t).val) :
    dist (pushF (readout S q d) x) (pushF (readout S q d) y) ^ 2 = d * dist x y ^ 2 := by
  rw [← area_bt', ← area_bt', area, area, mul_left_comm d, ← integral_const_mul d]
  simp_rw [call_readout_cheap S hd q hx hy, call_readout_cheap S hd q hy hx, mul_add]

include hd in
theorem readout_cadd (q : Nat.Primes) {x y : FoldedSqFull.State S}
    (hx : ∀ t, S.tape.Cheap (cut x t).val) (hy : ∀ t, S.tape.Cheap (cut y t).val) :
    pushF (readout S q d) (cadd x y) =
      cadd (pushF (readout S q d) x) (pushF (readout S q d) y) := by
  have p := grade_toPush (grade_readout S q hd)
  have h := dist_readout_cheap S hd q hx hy
  have e (t : I) : pushF (readout S q d) (chord x y t) =
      chord (pushF (readout S q d) x) (pushF (readout S q d) y) t := by
    apply eq_chord
    · refine le_of_sq_le_sq ?_ (mul_nonneg t.property.1 dist_nonneg)
      refine (push_dist_sq_le p (chord x y t) x (Y := F (S.V d).obj.Cut)).trans_eq ?_
      rw [dist_chord_left, mul_pow, mul_pow, h]
      ring
    · refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg)
      refine (push_dist_sq_le p (chord x y t) y (Y := F (S.V d).obj.Cut)).trans_eq ?_
      rw [dist_chord_right, mul_pow, mul_pow, h]
      ring
  rw [cadd_eq, cadd_eq, ← e]
  exact push_dil' p _ _

end Readout
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull

open Cross

lemma stampNuPos (s : Stamp) : 0 < s.nu := mul_pos s.t_pos s.toBand.mu_pos

lemma stampRateMul (s : Stamp) : s.rate * s.width = s.nu :=
  div_mul_cancel₀ _ (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s).ne'

lemma stampRatePos (s : Stamp) : 0 < s.rate := div_pos (stampNuPos _) (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos _)

section Report
variable [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]

namespace Cross.Dose
variable {D : Script} {S : FoldedSqFull D} {p : Nat.Primes} (R : Dose S p) (s : S.menu)

/-- Propagation data for all masks at given digit width `d`, auxiliary prime `q`, and bar
duration `P`. We use a **single-digit** tape, comparing to states by vertical readout.
Consequently there are no limit terms in the signal bound, and only a simple rounding error
in the budget bound. -/
structure Report (q : Nat.Primes) (d P : ℝ) where
  flag : (S.slot s).obj.Cut → F (S.V d).obj.Cut
  penalty : (S.slot s).obj.Cut → FinEmb D.K p → ℝ
  simple {M} : Mask S s M → Simple (flag M)
  good {M} : Mask S s M → ∀ t, (S.V d).Good (cut (flag M) t)
  near {M} : Mask S s M →
    dist (flag M) (pushF (readout S q d) R.price) ≤ √d * (s.val.width + d)
  mean {M} : Mask S s M → len (flag M) = d * (len R.price - (s.val.width - len M))
  signal {M} : Mask S s M → ∀ {A : FoldedSqFull.State S}, Lives (cheapLattice' S) A → len A = 0 →
    d * ((∑ v, VPlaceWeight v * pair (R.Q v) A) + pair (ind M : F (S.slot s).obj.Cut) (pushF (realize S s) A)) ≤
      pair (flag M) (pushF (readout S q d) A)
  nonneg {M} : Mask S s M → ∀ u, 0 ≤ penalty M u
  budget {M} : Mask S s M →
    (∫ t, -(S.V d).price (cut (flag M) t)) / d + (∑ u, penalty M u) / (2 * Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D) ≤
      R.cost s M + s.val.nu * d
  comparison {M N} : Mask S s M → Mask S s N →
    ∀ {k}, R.Fixed k → ∀ u : FinEmb D.K p,
      (∫ t, dist ((S.V d).trace ⟨p,VPlace.mk u⟩ P (sendMotion S d k (cut (flag M) t)))
                 ((S.V d).trace ⟨p,VPlace.mk u⟩ P (cut (flag N) t))) ≤
        d * (dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
          penalty M u + penalty N u)

end Cross.Dose

class CrossTheoryExact : Prop where
  report {D : Script} {S : FoldedSqFull D} {p} (R : Dose S p) (s : S.menu)
      {q} (hne : q ≠ p) {d P} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P)

namespace Cross.Dose
variable [CrossTheoryExact] {D : Script} {S : FoldedSqFull D} {p : Nat.Primes} (R : Dose S p)

theorem cost_nonneg {s} {M} (hM : Mask S s M) : 0 ≤ R.cost s M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq⟩ := exists_ne p
  let d := ε / s.val.nu
  have hd : 0 < d := div_pos hε (stampNuPos s.val)
  obtain ⟨P⟩ := CrossTheoryExact.report R s hq hd zero_lt_one
  rw [← show s.val.nu * d = ε from mul_div_cancel₀ _ (stampNuPos s.val).ne']
  refine le_trans (add_nonneg (div_nonneg (MeasureTheory.integral_nonneg ?_) hd.le)
    (div_nonneg (Finset.sum_nonneg fun u _ => P.nonneg hM u)
      (mul_nonneg (by norm_num) (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos D).le))) (P.budget hM)
  refine fun t => neg_nonneg.mpr ?_
  have h := (S.neutral d).le (cut (P.flag M) t)
  rwa [(P.good hM t).price, ← WithBot.coe_zero, WithBot.coe_le_coe] at h

end Cross.Dose
end Report
end Conjectures.Bsd.ShaOpsExactSupportsFull

namespace Conjectures.Bsd.PriceFixed.Layered
variable [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y] {f g : X → ℝ}

theorem sub (hf : Layered f) (hg : Layered g) : Layered (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem len : Layered (fun x : X => len x) := by
  simpa only [pair_anchor, one_mul] using (pair_left (anchor 1 : X))

theorem comp_push {c : ℝ} {p : Obj Y → Obj X} (hf : Layered f) (hp : Push c p) :
    Layered (fun y => f (push p y)) := by
  intro y
  have e : layer (fun U => f (push p (ind U))) y =
      layer (fun U => f (ind U)) (push p y) := by
    funext t
    rw [layer, layer, push_cut hp, push_ind' hp, push_ind' hp, hp.top]
  rw [e]
  exact hf _

end Conjectures.Bsd.PriceFixed.Layered

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Dose
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] {S : FoldedSqFull D} [BasicPriceTheoryExact]
    {p q : Nat.Primes} (R : Dose S p) (s : S.menu) {d : ℝ}

lemma ind_top_anchor {X : Type 1} [Flags X] : (ind (⊤ : Obj X) : X) = anchor 1 :=
  cut_ext' fun t => by rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith

theorem signal_of_indic (hd : 0 ≤ d) (M : (S.slot s).obj.Cut) (x : F (S.V d).obj.Cut)
    (ht : len x = d * (len R.price - (s.val.width - len M)))
    (h : ∀ Z, S.tape.Cheap Z.val →
      d * (S.tape.deg R.hist Z.val - gap (realize S s Z) M) ≤ pair x (ind (readout S q d Z) : F (S.V d).obj.Cut))
    {A : FoldedSqFull.State S} (hA : Lives (cheapLattice' S) A) (ha : len A = 0) :
    d * ((∑ v, (VPlaceWeight v) * pair (R.Q v) A) + pair (ind M : F (S.slot s).obj.Cut) (pushF (realize S s) A)) ≤
      pair x (pushF (readout S q d) A) := by
  have hl : Layered (fun A : FoldedSqFull.State S =>
      d * ((∑ v, (VPlaceWeight v) * pair (R.Q v) A) + pair (ind M : F (S.slot s).obj.Cut) (push (realize S s) A) -
        s.val.width * len A)) :=
    (((Layered.sum fun v _ => (Layered.pair_right (R.Q v)).const_mul (VPlaceWeight v)).add
      ((Layered.pair_right _).comp_push (embed_toPush (embed_realize S s)))).sub
        (Layered.len.const_mul _)).const_mul d
  have hr : Layered (fun A : FoldedSqFull.State S => pair x (push (readout S q d) A)) :=
    (Layered.pair_right _).comp_push (grade_toPush (grade_readout S q hd))
  rw [← sub_zero ((∑ v, _) + _), ← mul_zero s.val.width, ← ha]
  refine hl.le hr ?_ A ?_
  · rw [push_ind' (embed_toPush (embed_realize S s)),
      push_ind' (grade_toPush (grade_readout S q hd)), (embed_realize S s).top,
      (grade_readout S q hd).top, ind_top_anchor, ind_top_anchor, ind_top_anchor]
    have hr₁ : rate (FoldedSqFull.State S) = 1 := by
      exact (rate_F' S.states).trans (FoldedSqFull.total_cut S)
    simp only [pair_anchor, one_mul, len_anchor, hr₁, len_ind', ht, R.len_price]
    ring
  · intro t
    rw [push_ind' (embed_toPush (embed_realize S s)),
      push_ind' (grade_toPush (grade_readout S q hd)), len_ind', pair_ind']
    have hc := (mem_cheapLattice' S).mp (hA t)
    refine (mul_le_mul_of_nonneg_left ?_ hd).trans (h _ hc)
    rw [inf_comm M, gap, (embed_realize S s).len_eq, sub_sub_eq_add_sub]
    exact sub_le_sub (add_le_add (R.pair_le_deg _ hc) le_rfl) le_rfl

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Dose

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

section Grid
variable {X : Type 1} [Flags X] [FlagTheory.{1}]

def centeredGrid (g : Levels) : Levels where
  n := g.n
  val i := g.val i - g.hi
  strictMono _ _ e := sub_lt_sub_right (g.strictMono e) _

theorem center_hi (g : Levels) : (centeredGrid g).hi = 0 := sub_self _

theorem center_supports (g : Levels) (x : X) :
    SupportsExact (centeredGrid g) (shift (g.round x) (-g.hi)) := by
  intro v w eq
  rw [cut_shift, cut_shift]
  apply g.supports_round
  intro i
  have eq_i := eq i
  change v ≤ g.val i - g.hi ↔ w ≤ g.val i - g.hi at eq_i
  simpa only [sub_neg_eq_add, le_sub_iff_add_le] using eq_i

theorem lives_round {D : CompleteSublattice (Conjectures.Bsd.ShaAvImpossibleV1.AR.Obj X)} {x : X}
    (hx : Lives D x) (g : Levels) : Lives D (g.round x) := by
  intro t
  induction t using g.cases with
  | lo h => rw [(g.supports_round x).lo h]; exact D.top_mem
  | hi h => rw [(g.supports_round x).hi h]; exact D.bot_mem
  | gap i l r => rw [(g.supports_round x).gap i l r, g.cut_round]; exact hx _

theorem round_fixed (ρ : GateAction (Conjectures.Bsd.ShaAvImpossibleV1.AR.Obj X)) (k : Gate) {x : X}
    (h : gateAct ρ k x = x) (g : Levels) :
    gateAct ρ k (g.round x) = g.round x := by
  apply cut_ext'
  intro t
  rw [gateAct_cut']
  induction t using g.cases with
  | lo e => rw [(g.supports_round x).lo e, (riso_embed _).top]
  | hi e => rw [(g.supports_round x).hi e, grade_bot (riso_embed _).toGrade]
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, g.cut_round, ← gateAct_cut', h]

lemma read_on {α : Type*} (m : Meter X) (r : Reg α) : m.Ch r.bits (m.read r) := by
  refine ⟨reading r, ?_, rfl⟩
  unfold reading
  split
  · next h => exact h.choose_spec.choose_spec.2 _ r.dep
  · exact ⟨⟨fun _ _ _ => rfl, fun _ _ h => h⟩, by simp⟩

lemma read_fixed {α : Type*} (m : Meter X) (f : TapeBits → α) (g : Gate)
    (h : ∀ w, f (g w) = f w) : m.act g (m.read f) = m.read f := by
  unfold Meter.read Meter.eval reading
  split
  · next he =>
      let k := he.choose
      let I := he.choose_spec.choose
      have p : Presents f k I := he.choose_spec.choose_spec.1
      have a : m.act (k⁻¹ * (g * k)) (m.dial (ones I)) = m.dial (ones I) := by
        apply m.pos
        intro x y
        rw [p, p]
        have aux (w : TapeBits) : k ((k⁻¹ * (g * k)) w) = g (k w) := by
          rw [← Gate.mul_apply, mul_inv_cancel_left, Gate.mul_apply]
        rw [aux, aux, h, h]
      change gateAct m.action g (gateAct m.action k (m.dial (ones I))) = _
      rw [← gateAct_mul', ← mul_inv_cancel_left k (g * k), gateAct_mul']
      exact congrArg (m.act k) a
  · change m.act g (m.act 1 (m.dial 0)) = m.act 1 (m.dial 0)
    rw [m.dial_zero, Meter.act, gateAct_zero', gateAct_zero']

end Grid
end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
