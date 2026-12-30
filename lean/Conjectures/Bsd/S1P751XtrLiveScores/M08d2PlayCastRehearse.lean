import Conjectures.Bsd.S1P751XtrLiveScores.M08d1LaunchPackSeat

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Accent (core), Play/Connect, Play/Cast, Play/Tower (Wed.expense_sums),
   and Launch/Rehearse (aligned with Reserve XP23SeatedSample.Performs)
   for S1P751XtrLiveScores. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit Temp accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore LaunchWind PlayTaylor LaunchPack
open scoped Classical

namespace PlayCast

/-! ## 1. `Play/Accent` Core (`blink`, `shelf`, `shelf_at`, `Rest`, `Accent`) -/

section AccentCore

def blink {I : Obj.{0}} (s : HFinset I) : IV I := by
  let st := obj_single_tok I
  let j := st.choose
  let α := st.choose_spec.choose
  have hI : I.token = g j α := st.choose_spec.choose_spec
  let ts := exists_pay ((tok_payload s).trans (finsetTok hI))
  exact pack (arrTok (atStage hI ts.choose) (fixedTok ℤ ts.choose.stage))
    (fun k x => if x ∈ ts.choose_spec.choose k then (1 : ℤ) else 0)

theorem blink_apply {I : Obj.{0}} (s : HFinset I) (i : I) :
    ieval (blink s) i = if HFinset.mem i s then 1 else 0 := by
  unfold blink; dsimp only
  set st := obj_single_tok I
  set j := st.choose
  set α := st.choose_spec.choose
  have hI : I.token = g j α := st.choose_spec.choose_spec
  set ts := exists_pay ((tok_payload s).trans (finsetTok hI))
  have hb_pay : payload (pack (arrTok (atStage hI ts.choose) (fixedTok ℤ ts.choose.stage))
      (fun k x => if x ∈ ts.choose_spec.choose k then (1 : ℤ) else 0)) =
      pay ts.choose.stage (fun k x => if x ∈ ts.choose_spec.choose k then (1 : ℤ) else 0) := payPack _ _
  obtain ⟨q, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage hI ts.choose))
  have hev := evalPay (fixedTok ℤ q.stage) (payAt hb_pay q) his'.symm
  by_cases hm : HFinset.mem i s
  · rw [ite_eq_left hm]
    have hmem_ev := (memPay his'.symm (payAt ts.choose_spec.choose_spec.symm q)).mp hm
    have h1 : payload (1 : fixed ℤ) = pay q.stage (fun _ => (1 : ℤ)) :=
      payFixed (1 : fixed ℤ) (germ_const q.stage (1 : ℤ)).symm
    exact payload_inj (hev.trans ((pay_eq.mpr (hmem_ev.mono fun k hk => ite_eq_left hk)).trans h1.symm))
  · rw [ite_eq_right hm]
    have hnot_ev : ∀ᶠ k in base q.stage, is' k ∉ ts.choose_spec.choose (q k) := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (is' k ∈ ts.choose_spec.choose (q k)))
      exact hor.resolve_left fun hmem => hm ((memPay his'.symm (payAt ts.choose_spec.choose_spec.symm q)).mpr hmem)
    have h0 : payload (0 : fixed ℤ) = pay q.stage (fun _ => (0 : ℤ)) :=
      payFixed (0 : fixed ℤ) (germ_const q.stage (0 : ℤ)).symm
    exact payload_inj (hev.trans ((pay_eq.mpr (hnot_ev.mono fun k hk => ite_eq_right hk)).trans h0.symm))

theorem blink_binary {I : Obj.{0}} (seat : Seating I) (s : HFinset I) :
    Binary (stamp seat (blink s)) := by
  intro b
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, isnd_ipair, blink_apply]
    by_cases hm : HFinset.mem i s
    · right; rw [ite_eq_left hm]
    · left; rw [ite_eq_right hm]
  · left; exact stamp_miss seat _ _ k

theorem blink_valid {I : Obj.{0}} (seat : Seating I) (s : HFinset I) :
    Valid (stamp seat (blink s)) := by
  intro i
  have h1 : (1 : Hy ℝ) ≤ hnatToReal cap := le_trans (by norm_num) (q_ge_two 503600000)
  rcases blink_binary seat s i with h | h
  · rw [h, show hintToReal 0 = 0 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero], abs_zero]
    exact real_nat_nn cap
  · rw [h, show hintToReal 1 = 1 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 1) = std 1; rw [hyMap_std, Int.cast_one], abs_one]
    exact h1

def shelf {I : Obj.{0}} (seat : Seating I) (s : HFinset I) : Reads :=
  marks live (stamp seat (blink s)) N

theorem shelf_at {I : Obj.{0}} (seat : Seating I) (s : HFinset I) (j : HFin copies) (i : I) :
    HFinset.mem (ipair live (ieval seat.map (ipair j i))) (shelf seat s) ↔ HFinset.mem i s := by
  unfold shelf
  rw [marks_mem]
  have hlt : hval (ieval seat.map (ipair j i)) < N := hFin_val_lt _
  simp only [hlt, stamp_hit, isnd_ipair, blink_apply]
  by_cases hm : HFinset.mem i s
  · rw [ite_eq_left hm]; simp [hm]
  · rw [ite_eq_right hm]
    simp only [hm, iff_false]
    intro h01
    have h0 : hintToReal 0 = 0 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]
    have h1 : hintToReal 1 = 1 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 1) = std 1; rw [hyMap_std, Int.cast_one]
    have hR := congrArg hintToReal h01.2.1
    rw [h0, h1] at hR
    exact zero_ne_one hR

end AccentCore
end PlayCast

namespace PlayDeck.Deck
open PlayCast

section AccentConnect
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {B : HXSysGlobal H μ} [EngineHxLaws B]
variable {Ω' : Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W : B.Obj} {pos' : 0 < W.dim}

def Rest (d : Deck (room Ω pos)) (g : HPerm Ω) : Prop :=
  ∀ i : Bank, d.Spot g (ipair spare i) (ipair spare i)

structure Accent {I : Obj.{0}} [HFinite I] (d : Deck (room Ω pos)) (seat : Seating I) (menu : Menu I)
    (act : HPerm (Packet I) → HPerm Ω) : Prop where
  rotate (p : HPerm I) (i : Bank) :
    d.Spot (act (sew p)) (ipair live (hpermApply (bankSpin seat p) i)) (ipair live i)
  plus (p : HPerm (Packet I)) (in_menu : HFinset.mem p menu) (s : HFinset I) (k : Preserves p s) :
    Ray.Near (peak G) ((d.base (shelf seat s) plus).pull (act p)) (d.base (shelf seat s) plus)
  minus (p : HPerm (Packet I)) (in_menu : HFinset.mem p menu) (s : HFinset I) (k : Preserves p (oppSet s)) :
    Ray.Near (peak G) ((d.base (shelf seat s) minus).pull (act p)) (d.base (shelf seat s) minus)
  rotate_rest (p : HPerm I) : d.Rest (act (sew p))
  menu_rest (p : HPerm (Packet I)) (in_menu : HFinset.mem p menu) : d.Rest (act p)

def Shadow (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (a : HPerm Ω) (b : HPerm Ω') : Prop :=
  ∀ r r' s, Ray.Near (peak G) ((d.base r s).pull a) (d.base r' s) →
    Ray.Near (peak H) ((e.base r s).pull b) (e.base r' s)

variable {d : Deck (room Ω pos)} {e : Deck (room Ω' pos')}

theorem Mirror.shadow {a : HPerm Ω} {b : HPerm Ω'} (h : d.Mirror e a b) : d.Shadow e a b :=
  fun r r' s hr => h (ipair (readName r) s) (ipair (readName r') s) hr

theorem Shadow.spot {a : HPerm Ω} {b : HPerm Ω'} (h : d.Shadow e a b) {u v : Pairing}
    (x : d.Spot a u v) : e.Spot b u v :=
  fun s => h (oneSet u) (oneSet v) s (x s)

theorem Even.send (ev : d.Even) (sh : ∀ a, ∃ b, d.Shadow e a b) : e.Even := by
  intro p
  obtain ⟨a, x⟩ := ev p
  obtain ⟨b, h⟩ := sh a
  exact ⟨b, fun u => h.spot (x u)⟩

theorem Even.release (ev : d.Even) (sh : ∀ a, d.Rest a → ∃ b, d.Shadow e a b) : e.Free := by
  intro p
  obtain ⟨a, x⟩ := ev (engage p)
  have r : d.Rest a := by intro i; simpa only [engage_spare] using x (ipair spare i)
  obtain ⟨b, h⟩ := sh a r
  refine ⟨b, fun i => h.spot ?_⟩
  simpa only [engage_live] using x (ipair live i)

theorem Accent.send {I : Obj.{0}} [HFinite I] {m : Menu I} {seat : Seating I}
    {a : HPerm (Packet I) → HPerm Ω} {b : HPerm (Packet I) → HPerm Ω'}
    (ac : d.Accent seat m a)
    (sh : ∀ p, d.Rest (a p) → d.Shadow e (a p) (b p)) :
    e.Accent seat m b where
  rotate p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate p i)
  plus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.plus p h s k)
  minus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.minus p h s k)
  rotate_rest p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate_rest p i)
  menu_rest p h i := (sh _ (ac.menu_rest p h)).spot (ac.menu_rest p h i)

theorem Rest.raw {a : HPerm Ω} (r : d.Rest a) (p : d.Plays) :
    Ray.Near (peak G) ((d.raw plus).pull a) (d.raw plus) :=
  p.hold spare spread plus le_rfl (fun i _ => r i)

end AccentConnect

/-! ## 2. `Play/Cast`: Transporting `First` & `Marked` Across First Dither -/

section CastSection
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {E D : Lab C} {d : Deck E} {e : Deck D}

theorem Gain_pair (g : Gain) (X Y : E.Ray) :
    (g.on X).pair (g.on Y) = g.cash G ^ 2 * X.pair Y := by
  rw [Gain.pair, X.pair_comm, Gain.pair, Y.pair_comm]; ring

omit [PlayerDials.Deep G] in
private theorem mixed {p : G.R} {F : Bay E p} {X Y Z : E.Ray}
    (x : F.Cal X) (y : F.Cal Y) (z : F.Span Z) :
    W1.AlmostEq p.val (X.d2 (Y + Z)).val
      (X.energy + (Y.energy + Z.energy + 2 * Y.pair Z) - 2 * (Y.pair X + Z.pair X)).val := by
  rw [Ray.d2_formula, Ray.energy_add, X.pair_comm]
  have h1 := z.add_pair y x
  have h2 : W1.Much p.val ((Y + Z).pair X - (Y.pair X + Z.pair X)).val 1 := res_sub_of_almostEq_L h1
  have hmul : W1.Much p.val (2 * ((Y + Z).pair X - (Y.pair X + Z.pair X))).val 1 := by
    rw [two_mul]; exact much_add_res_L h2 h2
  have hdiff : (X.energy + (Y.energy + Z.energy + 2 * Y.pair Z) - 2 * (Y + Z).pair X) -
      (X.energy + (Y.energy + Z.energy + 2 * Y.pair Z) - 2 * (Y.pair X + Z.pair X)) =
      0 - 2 * ((Y + Z).pair X - (Y.pair X + Z.pair X)) := by ring
  have hneg : W1.Much p.val (0 - 2 * ((Y + Z).pair X - (Y.pair X + Z.pair X))).val 1 :=
    much_sub_res_L (by rw [show (0 : G.R).val = 0 from rfl]; exact much_zero _) hmul
  rw [← hdiff] at hneg
  exact almostEq_of_res_sub_L hneg

omit [PlayerDials.Deep G] in
private theorem res_sub_add_much {p : G.R} {a b : G.R}
    (ha : W1.Much p.val a.val 1) (hb : W1.Much p.val b.val 1) :
    W1.Much p.val (a + b).val 1 :=
  much_add_res_L ha hb

omit [PlayerDials.Deep G] in
private theorem res_sub_sub_much {p : G.R} {a b : G.R}
    (ha : W1.Much p.val a.val 1) (hb : W1.Much p.val b.val 1) :
    W1.Much p.val (a - b).val 1 :=
  much_sub_res_L ha hb

private theorem cast_pair (g : Glass E D (peak G)) (w : d.Wed (glassCable g) e) (r t : Reads) :
    W1.AlmostEq (peak G).val ((e.Y r plus).pair (e.Y t plus)).val
      ((d.Y r plus).pair (d.Y t plus)).val := by
  unfold Deck.Y Deck.base
  rw [Gain_pair, Gain_pair]
  have hp := glass_pair g (w (ipair (readName r) plus)) (w (ipair (readName t) plus))
  have hc_gr : W1.Grow (peak G).val (cool.cash G ^ 2).val 1 := by
    have h1 : cool.cash G ^ 2 = res G (K⁻¹ ^ 2) := by
      unfold Gain.cash
      change res G K⁻¹ ^ 2 = res G (K⁻¹ ^ 2)
      exact (res_pow2_of_mod (q_inv_mod_deep G 507000000)).symm
    rw [h1]
    exact grow_res_of_mod_L (mod_pow2 (q_inv_mod_deep G 507000000))
      (grow_of_abs_le_L (grow_one _) (by
        rw [abs_of_nonneg (sq_nonneg _), abs_one]
        have hle1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))
        nlinarith only [hle1, inv_nonneg.mpr K_pos.le]))
  have hdiff : cool.cash G ^ 2 * (e.tok (ipair (readName r) plus)).pair (e.tok (ipair (readName t) plus)) -
      cool.cash G ^ 2 * (d.tok (ipair (readName r) plus)).pair (d.tok (ipair (readName t) plus)) =
      ((e.tok (ipair (readName r) plus)).pair (e.tok (ipair (readName t) plus)) -
        (d.tok (ipair (readName r) plus)).pair (d.tok (ipair (readName t) plus))) * cool.cash G ^ 2 := by ring
  have h2 : W1.Much (peak G).val (cool.cash G ^ 2 * (e.tok (ipair (readName r) plus)).pair (e.tok (ipair (readName t) plus)) -
      cool.cash G ^ 2 * (d.tok (ipair (readName r) plus)).pair (d.tok (ipair (readName t) plus))).val 1 := by
    rw [hdiff]
    exact much_mul_res_grow_L (res_sub_of_almostEq_L hp) hc_gr
  exact almostEq_of_res_sub_L h2

private theorem cast_burn_le (cost : d.Expense e 1) (u : Pairing) (b : Hy ℝ) :
    W1.AlmostLE polish.v (burn (e.X u plus) b).val (burn (d.X u plus) b).val := by
  let cr : Curve G := {
    run := fun x => (peeling G b).run ((cool.curve G).run x)
    mono := (peeling G b).mono.comp (cool.curve G).mono
    mod := fun _ hm => (peeling G b).mod ((cool.curve G).mod hm)
    internal := fun P u hu => (peeling G b).internal P _ ((cool.curve G).internal P u hu) }
  have hcr_eq (D0 : Lab C) (X0 : D0.Ray) : burn (cool.on X0) b = (X0.bend cr).energy := by
    unfold burn
    have hray : (cool.on X0).bend (peeling G b) = X0.bend cr := by
      apply Ray.ext; intro x
      unfold Gain.on Ray.bend; dsimp only
      exact flagRescore_comp (X0 x) (cool.curve G).mono (peeling G b).mono
        (fun hm => (cool.curve G).mod hm) (fun hm => (peeling G b).mod hm)
        (cool.curve G).internal (peeling G b).internal
    rw [hray]
  have htame : cr.Tame (peak G) := fun x hx => by
    have hc := cool.tame hx
    have hle : |(peeling G b).run ((cool.curve G).run x)| ≤ |(cool.curve G).run x| := by
      change |peel b (cool.val * x)| ≤ |cool.val * x|
      unfold peel
      rcases le_total (|b| / 2) (cool.val * x) with h1 | h1
      · rw [max_eq_right (show 0 ≤ cool.val * x - |b| / 2 by linarith only [h1]),
          min_eq_left (show 0 ≤ cool.val * x + |b| / 2 by linarith only [h1, abs_nonneg b]), add_zero,
          abs_of_nonneg (show 0 ≤ cool.val * x - |b| / 2 by linarith only [h1]),
          abs_of_nonneg (show 0 ≤ cool.val * x by linarith only [h1, abs_nonneg b])]
        linarith only [abs_nonneg b]
      · rcases le_total (cool.val * x) (-(|b| / 2)) with h2 | h2
        · rw [max_eq_left (show cool.val * x - |b| / 2 ≤ 0 by linarith only [h2, abs_nonneg b]),
            min_eq_right (show cool.val * x + |b| / 2 ≤ 0 by linarith only [h2]), zero_add,
            abs_of_nonpos (show cool.val * x + |b| / 2 ≤ 0 by linarith only [h2]),
            abs_of_nonpos (show cool.val * x ≤ 0 by linarith only [h2, abs_nonneg b])]
          linarith only [abs_nonneg b]
        · rw [max_eq_left (by linarith only [h1]), min_eq_left (by linarith only [h2]), add_zero, abs_zero]
          exact abs_nonneg _
    exact grow_of_abs_le_L hc hle
  have hcost := cost.energy (ipair (readName (oneSet u)) plus) (f := cr) (g := cr) rfl htame
  rw [one_mul] at hcost
  change W1.AlmostLE polish.v (burn (cool.on (e.tok (ipair (readName (oneSet u)) plus))) b).val
    (burn (cool.on (d.tok (ipair (readName (oneSet u)) plus))) b).val
  rw [hcr_eq D, hcr_eq E]
  exact hcost

theorem First.cast (h : d.First) (g : Glass E D (peak G))
    (w : d.Wed (glassCable g) e) (cost : d.Expense e 1) : e.First := by
  have pair (r t : Reads) := cast_pair g w r t
  have py (r : Reads) : W1.AlmostEq (peak G).val (e.Y r plus).energy.val (d.Y r plus).energy.val := pair r r
  have px (u : Pairing) : W1.AlmostEq (peak G).val (e.X u plus).energy.val (d.X u plus).energy.val := py (oneSet u)
  have burn_le (u : Pairing) (b : Hy ℝ) := cast_burn_le cost u b
  have xy (r s t : Reads) :
      W1.AlmostEq (peak G).val ((e.Y r plus).d2 (e.Y s plus + e.Y t plus)).val
        ((d.Y r plus).d2 (d.Y s plus + d.Y t plus)).val := by
    have md := mixed (d.Y_beam r plus).fst (d.Y_beam s plus).fst (d.Y_beam t plus).span
    have me := mixed (e.Y_beam r plus).fst (e.Y_beam s plus).fst (e.Y_beam t plus).span
    have hr := res_sub_of_almostEq_L (py r)
    have hs := res_sub_of_almostEq_L (py s)
    have ht := res_sub_of_almostEq_L (py t)
    have hst := res_sub_of_almostEq_L (pair s t)
    have hsr := res_sub_of_almostEq_L (pair s r)
    have htr := res_sub_of_almostEq_L (pair t r)
    have h2 (a : G.R) (ha : W1.Much (peak G).val a.val 1) : W1.Much (peak G).val (2 * a).val 1 := by
      rw [two_mul]; exact res_sub_add_much ha ha
    have hmid : W1.AlmostEq (peak G).val
        ((e.Y r plus).energy + ((e.Y s plus).energy + (e.Y t plus).energy + 2 * (e.Y s plus).pair (e.Y t plus)) -
          2 * ((e.Y s plus).pair (e.Y r plus) + (e.Y t plus).pair (e.Y r plus))).val
        ((d.Y r plus).energy + ((d.Y s plus).energy + (d.Y t plus).energy + 2 * (d.Y s plus).pair (d.Y t plus)) -
          2 * ((d.Y s plus).pair (d.Y r plus) + (d.Y t plus).pair (d.Y r plus))).val := by
      have hring :
          ((e.Y r plus).energy + ((e.Y s plus).energy + (e.Y t plus).energy + 2 * (e.Y s plus).pair (e.Y t plus)) -
            2 * ((e.Y s plus).pair (e.Y r plus) + (e.Y t plus).pair (e.Y r plus))) -
          ((d.Y r plus).energy + ((d.Y s plus).energy + (d.Y t plus).energy + 2 * (d.Y s plus).pair (d.Y t plus)) -
            2 * ((d.Y s plus).pair (d.Y r plus) + (d.Y t plus).pair (d.Y r plus))) =
          ((e.Y r plus).energy - (d.Y r plus).energy) +
          (((e.Y s plus).energy - (d.Y s plus).energy) + ((e.Y t plus).energy - (d.Y t plus).energy) +
            2 * ((e.Y s plus).pair (e.Y t plus) - (d.Y s plus).pair (d.Y t plus))) -
          2 * (((e.Y s plus).pair (e.Y r plus) - (d.Y s plus).pair (d.Y r plus)) +
            ((e.Y t plus).pair (e.Y r plus) - (d.Y t plus).pair (d.Y r plus))) := by ring
      apply almostEq_of_res_sub_L; rw [hring]
      exact res_sub_sub_much (res_sub_add_much hr (res_sub_add_much (res_sub_add_much hs ht) (h2 _ hst)))
        (h2 _ (res_sub_add_much hsr htr))
    exact almostEq_trans_L me (almostEq_trans_L hmid (almostEq_symm_L md))
  have hpk_n : W1.Grow (peak G).val (nGoal G).val 1 :=
    grow_of_mod_grow (q_mod_deep (i := 506000000) (by omega)) (q_grow_peak (i := 506000000) (by omega))
  have hpk_j : W1.Grow (peak G).val (jGoal G).val 1 :=
    grow_of_mod_grow (q_mod_deep (i := 505000000) (by omega)) (q_grow_peak (i := 505000000) (by omega))
  have hpk_pr : W1.Grow (peak G).val (price G).val 1 := by
    have hmod_pr : G.Mod locPrice.v :=
      mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le
        (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by omega))
        (ErXtrClean.XTR.Lab.scale_moderate locPrice))
    have hpol : W1.Grow polish.v locPrice.v 1 :=
      mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 509000000) (by omega))
        (ErXtrClean.XTR.Lab.scale_moderate locPrice)
    have hpk : W1.Grow (peak G).val polish.v 1 :=
      (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).2
    exact grow_of_mod_grow hmod_pr (grow_changeBase hpk hpol)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r u k
    have hxy := much_change hpk_n (xy (markMore r u) r (oneSet u))
    have h1 := much_add hxy (h.add r u k)
    change W1.Much (nGoal G).val
      (((e.Y (markMore r u) plus).d2 (e.Y r plus + e.Y (oneSet u) plus)).val -
        ((d.Y (markMore r u) plus).d2 (d.Y r plus + d.Y (oneSet u) plus)).val +
        ((d.Y (markMore r u) plus).d2 (d.Y r plus + d.Y (oneSet u) plus)).val) 1 at h1
    rwa [sub_add_cancel] at h1
  · rw [Ray.near_zero]
    have h1 := much_change hpk_n (py (emptySet Pairing))
    have h2 := much_add h1 (Ray.near_zero.mp h.zero)
    rwa [sub_add_cancel] at h2
  · intro u hm
    have h1 := much_change hpk_pr (almostEq_symm_L (px u))
    have h2 := much_add h1 hm
    rw [sub_add_cancel] at h2
    exact h.low u h2
  · intro u
    have h1 := much_change hpk_pr (px u)
    have hlt1 : |(e.X u plus).energy.val - (d.X u plus).energy.val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact h1 ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
    have hle : |(e.X u plus).energy.val| ≤ |(d.X u plus).energy.val| + 1 := by
      have := abs_sub_abs_le_abs_sub (e.X u plus).energy.val (d.X u plus).energy.val
      linarith only [this, hlt1]
    exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L (h.high u) (by rw [abs_abs])) (grow_one _))
      (by rw [abs_of_nonneg (add_nonneg (abs_nonneg (d.X u plus).energy.val) zero_le_one)]; exact hle)
  · intro r
    rw [Ray.near_zero, Gain.energy]
    have hs := h.short r
    rw [Ray.near_zero, Gain.energy] at hs
    have hpy := much_change hpk_j (py r)
    have hp_gr : W1.Grow (jGoal G).val (PlayDeck.pool.cash G ^ 2).val 1 := by
      have h1 : PlayDeck.pool.cash G ^ 2 = res G ((Q 506000000)⁻¹ ^ 2) := by
        unfold Gain.cash; rw [pool_val, show (hnatToReal N)⁻¹ = (Q 506000000)⁻¹ from rfl,
          ← res_pow2_of_mod (q_inv_mod_deep G 506000000)]
      rw [h1]
      exact grow_res_of_mod_L (mod_pow2 (q_inv_mod_deep G 506000000))
        (grow_of_abs_le_L (grow_one _) (by
          rw [abs_of_nonneg (sq_nonneg _), abs_one]
          have hle1 : (Q 506000000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 506000000))
          nlinarith only [hle1, inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)).le]))
    have hsub_m : W1.Much (jGoal G).val (PlayDeck.pool.cash G ^ 2 * (e.Y r plus).energy - PlayDeck.pool.cash G ^ 2 * (d.Y r plus).energy).val 1 := by
      have hring : PlayDeck.pool.cash G ^ 2 * (e.Y r plus).energy - PlayDeck.pool.cash G ^ 2 * (d.Y r plus).energy =
          ((e.Y r plus).energy - (d.Y r plus).energy) * PlayDeck.pool.cash G ^ 2 := by ring
      rw [hring]
      exact much_mul_res_grow_L (res_sub_of_almostEq_L hpy) hp_gr
    have hfinal := much_add (almostEq_of_res_sub_L hsub_m) hs
    rwa [sub_add_cancel] at hfinal
  · intro u
    have hgr_d : W1.Grow polish.v (dGoal G).val 1 :=
      grow_changeBase
        (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).1
        (grow_of_mod_grow (q_mod_deep (i := 503500000) (by omega)) (q_grow_peak (i := 503500000) (by omega)))
    have hle : W1.Much (dGoal G).val (max ((burn (e.X u plus) clip).val - (burn (d.X u plus) clip).val) 0) 1 :=
      much_change hgr_d (burn_le u clip)
    have hnn : (0 : Hy ℝ) ≤ (burn (e.X u plus) clip).val := Ray.energy_nonneg _
    have hbound : (burn (e.X u plus) clip).val ≤
        max ((burn (e.X u plus) clip).val - (burn (d.X u plus) clip).val) 0 + (burn (d.X u plus) clip).val := by
      linarith only [le_max_left ((burn (e.X u plus) clip).val - (burn (d.X u plus) clip).val) 0]
    exact much_of_abs_le (much_add hle (h.tail u)) (by rw [abs_of_nonneg hnn]; exact hbound.trans (le_abs_self _))
  · intro u
    have hgr_w : W1.Grow polish.v (wGoal G).val 1 :=
      grow_changeBase
        (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).1
        (grow_of_mod_grow (q_mod_deep (i := 500000000) (by omega)) (q_grow_peak (i := 500000000) (by omega)))
    have hle : W1.Much (wGoal G).val (max ((burn (e.X u plus) warm).val - (burn (d.X u plus) warm).val) 0) 1 :=
      much_change hgr_w (burn_le u warm)
    have hnn : (0 : Hy ℝ) ≤ (burn (e.X u plus) warm).val := Ray.energy_nonneg _
    have hbound : (burn (e.X u plus) warm).val ≤
        max ((burn (e.X u plus) warm).val - (burn (d.X u plus) warm).val) 0 + (burn (d.X u plus) warm).val := by
      linarith only [le_max_left ((burn (e.X u plus) warm).val - (burn (d.X u plus) warm).val) 0]
    exact much_of_abs_le (much_add hle (h.warm_tail u)) (by rw [abs_of_nonneg hnn]; exact hbound.trans (le_abs_self _))

end CastSection
end PlayDeck.Deck

namespace PlayCast

section MarkedSection
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {I : Obj.{0}} [HFinite I]
variable {s : Tray (room Ω pos)} {d : Deck s.lab}
variable {seat : Seating I} {m : Menu I} {act : HPerm (Packet I) → HPerm Ω}

def Matches (seat : Seating I) (r : Reads) (l : HFinset I) : Prop :=
  ∀ (j : HFin copies) (i : I), HFinset.mem (ipair live (ieval seat.map (ipair j i))) r ↔ HFinset.mem i l

structure Marked (seat : Seating I) (m : Menu I) (act : HPerm (Packet I) → HPerm Ω)
    (d : Deck s.lab) : Prop where
  spin (p : HPerm Pairing) : ∃ g : HPerm Ω, ∀ u b,
    trayFollows s (peak G) g (d.x (hpermApply p u) b) (d.x u b)
  rotate (p : HPerm I) (u : Pairing) (b : Bit) :
    trayFollows s (peak G) (act (sew p)) (d.x (hpermApply (engage (bankSpin seat p)) u) b) (d.x u b)
  pos (p : HPerm (Packet I)) (want : HFinset.mem p m) (l : HFinset I) (ok : Preserves p l)
      (r : Reads) (hit : Matches seat r l) :
    trayFollows s (peak G) (act p) (d.base r plus) (d.base r plus)
  neg (p : HPerm (Packet I)) (want : HFinset.mem p m) (l : HFinset I) (ok : Preserves p (oppSet l))
      (r : Reads) (hit : Matches seat r l) :
    trayFollows s (peak G) (act p) (d.base r minus) (d.base r minus)

omit [HFinite I] in
theorem preserves_empty (p : HPerm (Packet I)) : Preserves p (emptySet I) := by
  intro x y
  constructor <;> intro _ i hi <;> exact (mem_emptySet i hi).elim

private theorem hpermApply_inj_P {A : Obj.{0}} (p : HPerm A) {x y : A}
    (h : hpermApply p x = hpermApply p y) : x = y := by
  have h1 := congrArg (hpermApply (hpermInv p)) h
  simpa only [← hpermApply_mul, hperm_inv_mul, hpermApply_one] using h1

theorem preserves_all (p : HPerm (Packet I)) : Preserves p (oppSet (emptySet I)) := by
  intro x y
  have hall (i : I) : HFinset.mem i (oppSet (emptySet I)) :=
    (mem_oppSet_iff (emptySet I) i).mpr (mem_emptySet i)
  constructor
  · intro h i _
    have hxy : x = y := hpermApply_inj_P p (arr_ext fun j => h j (hall j))
    subst hxy; rfl
  · intro h i _
    have hxy : x = y := arr_ext fun j => h j (hall j)
    subst hxy; rfl

theorem Marked.transfer [Testable ((tilt G).Hand Ω)]
    (marked : Marked seat m act d)
    (A : Projector (peak G) s (tilt G)) {e : Deck A.lab}
    (w : d.Wed (glassCable A.glass.toGlass) e) :
    e.Even ∧ e.Accent seat m (fun p => everyPerm (tilt G).Col (act p)) := by
  have turn (g : HPerm Ω) (r r' : Reads) (b : Bit)
      (a : trayFollows s (peak G) g (d.base r b) (d.base r' b)) :
      Ray.Near (peak G) ((e.base r b).pull (everyPerm (tilt G).Col g)) (e.base r' b) :=
    A.follow (w (ipair (readName r) b)) (w (ipair (readName r') b)) a
  have spin (p : HPerm I) (u : Pairing) :
      e.Spot (everyPerm (tilt G).Col (act (sew p))) (hpermApply (engage (bankSpin seat p)) u) u :=
    fun b => turn _ _ _ _ (marked.rotate p u b)
  constructor
  · intro p
    obtain ⟨g, y⟩ := marked.spin p
    exact ⟨everyPerm (tilt G).Col g, fun u b => turn _ _ _ _ (y u b)⟩
  constructor
  · intro p i; rw [← engage_live]; exact spin p (ipair live i)
  · intro p hw l ok
    exact turn _ _ _ _ (marked.pos p hw l ok _ (shelf_at seat l))
  · intro p hw l ok
    exact turn _ _ _ _ (marked.neg p hw l ok _ (shelf_at seat l))
  · intro p i; simpa only [engage_spare] using spin p (ipair spare i)
  · intro p hw i b
    have hit : Matches seat (oneSet (ipair spare i)) (emptySet I) := by
      intro j i0
      rw [mem_oneSet_iff, iff_false_intro (mem_emptySet i0), iff_false]
      intro h; have hf := congrArg ifst h
      rw [ifst_ipair, ifst_ipair] at hf
      exact sides_ne hf
    rcases signs b with rfl | rfl
    · exact turn _ _ _ _ (marked.pos p hw _ (preserves_empty p) _ hit)
    · exact turn _ _ _ _ (marked.neg p hw _ (preserves_all p) _ hit)

end MarkedSection

/-! ## 3. `Play/Tower`: `Wed.expense_sums` -/

section TowerSection
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {B : HXSysGlobal H μ} [EngineHxLaws B] {D : Lab B}

private def identCurve (G : Scale) : Curve G where
  run t := t
  mono _ _ h := h
  mod _ h := h
  internal _ _ hu := hu

omit [PlayerDials.Deep G] in
private theorem bend_identCurve (X : E.Ray) : X.bend (identCurve G) = X := by
  apply Ray.ext; intro w
  exact flagRescore_id (X w)

theorem wed_expense_sums {L : Hy ℝ} {c : Cable E (peak G) D (peak H) L}
    {d : Deck E} {e : Deck D} (w : d.Wed c e)
    (h : ∀ t u : Tok, ∃ U : D.Ray, c.Wire (d.tok t + d.tok u) U) :
    d.Expense e L := by
  refine w.expense fun t u => ?_
  obtain ⟨U, x⟩ := h t (twin u)
  obtain ⟨U', x'⟩ := h (twin t) u
  have z : c.Twin d.bay (d.tok t + d.tok (twin u)) (d.tok (twin t) + d.tok u) U U' :=
    ⟨(d.duo t).add (d.duo u).symm, x, x'⟩
  have hcost := z.energy (f := identCurve G) (g := identCurve H) rfl (fun _ hm => hm)
  rw [bend_identCurve, bend_identCurve] at hcost
  have hnear := (w.duo t).add (w.duo u).symm z (Ray.Near.refl _)
  have hval := much_change c.aligned.1 (almostEq_symm_L (hnear.symm.energy (ray_whole_mild x.dst)))
  have hd_eq := (d.duo u).beam.d2 (d.duo t).beam.fst
  have he_eq := much_change c.aligned.1 ((e.duo u).beam.d2 (e.duo t).beam.fst)
  have h_e_U : W1.AlmostEq (peak G).val ((e.tok t).d2 (e.tok u)).val U.energy.val :=
    almostEq_trans_L he_eq hval
  have h_L_d : W1.AlmostEq (peak G).val (L * (d.tok t + d.tok (twin u)).energy.val) (L * ((d.tok t).d2 (d.tok u)).val) := by
    have h1 := much_mul_grow (almostEq_symm_L hd_eq) c.budget.2
    rw [mul_comm] at h1
    have hring : L * ((d.tok t + d.tok (twin u)).energy.val - ((d.tok t).d2 (d.tok u)).val) =
        L * (d.tok t + d.tok (twin u)).energy.val - L * ((d.tok t).d2 (d.tok u)).val := by ring
    rwa [hring] at h1
  have hle : ((e.tok t).d2 (e.tok u)).val - L * ((d.tok t).d2 (d.tok u)).val ≤
      (((e.tok t).d2 (e.tok u)).val - U.energy.val) +
      max (U.energy.val - L * (d.tok t + d.tok (twin u)).energy.val) 0 +
      (L * (d.tok t + d.tok (twin u)).energy.val - L * ((d.tok t).d2 (d.tok u)).val) := by
    linarith only [le_max_left (U.energy.val - L * (d.tok t + d.tok (twin u)).energy.val) 0]
  have hm := much_add (much_add h_e_U hcost) h_L_d
  change W1.Much (peak G).val (max (((e.tok t).d2 (e.tok u)).val - L * ((d.tok t).d2 (d.tok u)).val) 0) 1
  rcases le_total 0 (((e.tok t).d2 (e.tok u)).val - L * ((d.tok t).d2 (d.tok u)).val) with h0 | h0
  · rw [max_eq_left h0]
    exact much_of_abs_le hm (by rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _))
  · rw [max_eq_right h0]; exact much_zero _

end TowerSection

/-! ## 4. `Launch/Rehearse`: Symmetries at Launch Tray from Reserve `Performs` -/

section RehearseSection

private theorem hperm_ext_P {A : Obj.{0}} {p q : HPerm A}
    (h : ∀ x : A, hpermApply p x = hpermApply q x) : p = q := by
  obtain ⟨j, α, hA⟩ := obj_single_tok A
  obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p).trans (permTok hA))
  obtain ⟨r2, qs, hqs⟩ := exists_pay ((tok_payload q).trans (permTok (atStage hA r1)))
  let r := r1.comp r2
  have hAr := atStage hA r
  have hp : payload p = pay r.stage (fun k => ps (r2 k)) := payAt hps.symm r2
  have hq : payload q = pay r.stage qs := hqs.symm
  have hev : ∀ᶠ k in base r.stage, ps (r2 k) = qs k := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
      (Eventually.of_forall fun k => Classical.em (ps (r2 k) = qs k))
    apply hor.resolve_right
    intro hne
    obtain ⟨t, _, ht⟩ := reindex_of_eventually hne
    have hex (k : Sample) : ∃ x : α (r (t k)), ps (r2 (t k)) x ≠ qs (t k) x := by
      by_contra hall; push Not at hall
      exact ht k (Equiv.ext hall)
    choose xs hxs using hex
    let x0 : A := pack (atStage hAr t) xs
    have hx0 : payload x0 = pay t.stage xs := payPack _ _
    have h1 := PlayBand.permPay (payAt hp t) hx0
    have h2 := PlayBand.permPay (payAt hq t) hx0
    have hsame := pay_eq.mp (h1.symm.trans ((congrArg payload (h x0)).trans h2))
    obtain ⟨k, hk⟩ := hsame.exists
    exact hxs k hk
  exact payload_inj (hp.trans ((pay_eq.mpr hev).trans hq.symm))

private theorem first_pay_at {j : Stage} {u : Sample → ℕ}
    (hu : repeats = germ j u) (r : ∀ a, 0 < u a) :
    payload first = pay j (fun a => (⟨0, r a⟩ : Fin (u a))) := by
  have hlt : (0 : Hy ℕ) < repeats := qn_pos 509700000
  have hval0 : hval first = 0 := (hFin_of_lt hlt).choose_spec
  obtain ⟨q, fs, hfs⟩ := exists_pay ((tok_payload first).trans (fin_token hu))
  have hv := valPay (reindexNat hu q) hfs.symm
  rw [hval0, show (0 : Hy ℕ) = germ q.stage (fun _ => (0 : ℕ)) from (germ_const _ _).symm] at hv
  have hev := germ_eq.mp hv
  have hev' : ∀ᶠ a in base q.stage, fs a = ⟨0, r (q a)⟩ :=
    hev.mono fun a ha => Fin.ext ha.symm
  have h1 : payload first = pay q.stage (fun a => (⟨0, r (q a)⟩ : Fin (u (q a)))) :=
    hfs.symm.trans (pay_eq.mpr hev')
  exact h1.trans (pay_reidx q (fun a => (⟨0, r a⟩ : Fin (u a))))

private theorem live_pay_at (j : Stage) :
    payload live = pay j (fun _ => false) :=
  payFixed live (germ_const j false).symm

end RehearseSection
end PlayCast

namespace LaunchCore.Stock
open LaunchPack PlayCast

theorem marked_of_performs {G : Scale} [PlayerDials.Deep G]
    {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {I R : Obj.{0}} [HFinite I] [HFinite R]
    [HFinite (Tape Dot R)] [Testable (Tape Dot R)] [Nonempty (Tape Dot R)]
    [HFinite (Samples (Tape Dot R))] [Testable (Samples (Tape Dot R))] [Nonempty (Samples (Tape Dot R))]
    {V : C.Obj} {pos : 0 < V.dim}
    (z : Stock (Tape Dot R) pos)
    {source : Menu I} {menu : Menu Dot} {d : Deck z.tray.lab}
    (hbase : d.base = z.call) (key : Keyed (rich G) menu z.pool)
    (script : RepresentativeScripts source menu tracks)
    (seat : Seating I)
    {act : HPerm (Packet I) → HPerm (RollSpace R)} (hperf : Performs seat act) :
    ∃ act0 : HPerm (Packet I) → HPerm (Samples (Tape Dot R)),
      (∀ p, act p = everyPerm TiltCol (everyPerm TiltCol (act0 p))) ∧
      Marked seat source act0 d := by
  have : HFinite Dot := dot_finite
  obtain ⟨j, X, Y, K, n, u, v, d0, k, r, hx, hy, hk, hn, hu, hv, hd, hmap, hact⟩ := hperf
  have hDot : Dot.token = g j (fun a => StageDot (u a) (v a)) :=
    prodTok (fin_token hu) (prodTok (fixedTok Bool j) (fin_token hv))
  have hPktI : (Packet I).token = g j (fun a => Local.Bits (X a)) :=
    arrTok hx (fixedTok Bool j)
  have hPktD : (Packet Dot).token = g j (fun a => Local.Bits (StageDot (u a) (v a))) :=
    arrTok hDot (fixedTok Bool j)
  have hTape : (Tape Dot R).token = g j (fun a => Y a → Local.Bits (StageDot (u a) (v a))) :=
    arrTok hy hPktD
  have hSamp : (Samples (Tape Dot R)).token =
      g j (fun a => (Y a → Local.Bits (StageDot (u a) (v a))) × K a) :=
    prodTok hTape hk
  let echoStage (p : HPerm (Packet I)) : HPerm (Packet Dot) :=
    Reel.liftAct hPktI hPktD (fun a g => Local.echo (placeAt (r a) (k a)) g) p
  let act0 (p : HPerm (Packet I)) : HPerm (Samples (Tape Dot R)) :=
    Stock.repeatOn (align (echoStage p))
  -- 1. Show `act p = everyPerm TiltCol (everyPerm TiltCol (act0 p))`
  have hact_eq (p : HPerm (Packet I)) :
      act p = everyPerm TiltCol (everyPerm TiltCol (act0 p)) := by
    apply hperm_ext_P; intro roll
    apply arr_ext; intro c1
    apply arr_ext; intro c2
    rw [everyPerm_apply, everyPerm_apply]
    let t := exists_pay ((tok_payload p).trans (permTok hPktI))
    let qP := t.choose
    let ps := t.choose_spec.choose
    have hp_pay : payload p = pay qP.stage ps := t.choose_spec.choose_spec.symm
    have hecho_pay : payload (echoStage p) =
        pay qP.stage (fun a => Local.echo (placeAt (r (qP a)) (k (qP a))) (ps a)) := by
      unfold echoStage Reel.liftAct; exact payPack _ _
    have hact_pay : payload (act p) =
        pay qP.stage (fun a => performAt (Fin (d0 (qP a))) (Y (qP a)) (K (qP a))
          (r (qP a)) (k (qP a)) (ps a)) := by
      rw [hact]; unfold Reel.liftAct; exact payPack _ _
    have hRollTok := arrTok (fin_token hd) (arrTok (fin_token hd) hSamp)
    obtain ⟨q1, rs, hrs⟩ := exists_pay ((tok_payload roll).trans (atStage hRollTok qP))
    obtain ⟨q2, c1s, hc1s⟩ := exists_pay ((tok_payload c1).trans (atStage (atStage (fin_token hd) qP) q1))
    obtain ⟨q3, c2s, hc2s⟩ := exists_pay ((tok_payload c2).trans (atStage (atStage (atStage (fin_token hd) qP) q1) q2))
    let q123 := (q1.comp q2).comp q3
    let qAll := qP.comp q123
    have hL1 := PlayBand.permPay (payAt hact_pay q123) (payAt (payAt hrs.symm q2) q3)
    have hL2 := evalPay (arrTok (atStage (fin_token hd) qAll) (atStage hSamp qAll)) hL1 (payAt hc1s.symm q3)
    have hL3 := evalPay (atStage hSamp qAll) hL2 hc2s.symm
    have hR0 := evalPay (arrTok (atStage (fin_token hd) qAll) (atStage hSamp qAll)) (payAt (payAt hrs.symm q2) q3) (payAt hc1s.symm q3)
    have hR1 := evalPay (atStage hSamp qAll) hR0 hc2s.symm
    rw [← ipair_eta (ieval (ieval (hpermApply (act p) roll) c1) c2),
      ← ipair_eta (hpermApply (act0 p) (ieval (ieval roll c1) c2))]
    apply congrArg₂ ipair
    · -- Tape component
      rw [Stock.repeatOn_fst]
      apply arr_ext; intro y0
      rw [align_apply]
      obtain ⟨q4, ys, hys⟩ := exists_pay ((tok_payload y0).trans (atStage hy qAll))
      let qF := qAll.comp q4
      have hLfst := fstPay (atStage hTape qF) (atStage hk qF) (payAt hL3 q4)
      have hLy := evalPay (atStage hPktD qF) hLfst hys.symm
      have hRfst := fstPay (atStage hTape qF) (atStage hk qF) (payAt hR1 q4)
      have hRy := evalPay (atStage hPktD qF) hRfst hys.symm
      have hRecho := PlayBand.permPay (payAt (payAt hecho_pay q123) q4) hRy
      exact payload_inj (hLy.trans hRecho.symm)
    · -- Rain component
      rw [Stock.repeatOn_snd]
      have hLsnd := sndPay (atStage hTape qAll) (atStage hk qAll) hL3
      have hRsnd := sndPay (atStage hTape qAll) (atStage hk qAll) hR1
      exact payload_inj (hLsnd.trans hRsnd.symm)
  -- 2. Show `X_spin` and `d_spin`
  have hX_spin (p : HPerm Pairing) (r0 : Reads) :
      Ray.Near (rich G) ((z.X (himage p r0)).pull (align (sew (raise pointPatch pointPatch_inj p)))) (z.X r0) := by
    have t := key.perm (ink r0) (raise pointPatch pointPatch_inj p)
    rwa [point_image] at t
  have hd_spin (p : HPerm Pairing) (u0 : Pairing) (b : Bit) :
      trayFollows z.tray (peak G) (Stock.repeatOn (align (sew (raise pointPatch pointPatch_inj p))))
        (d.x (hpermApply p u0) b) (d.x u0 b) := by
    simp only [Deck.x, hbase, Stock.call]
    apply z.follows
    · simpa only [image_full] using hX_spin p full
    · rcases signs b with rfl | rfl
      · simpa only [readSign_plus, image_one] using hX_spin p (oneSet u0)
      · simpa only [readSign_minus, image_compl, image_one] using hX_spin p (oppSet (oneSet u0))
  -- 3. Show `echoStage (sew p) = sew (raise pointPatch pointPatch_inj (engage (bankSpin seat p)))`
  have hsew_eq (p : HPerm I) :
      echoStage (sew p) = sew (raise pointPatch pointPatch_inj (engage (bankSpin seat p))) := by
    apply hperm_ext_P; intro x0
    apply arr_ext; intro d1
    -- Check both sides at `d1 : Dot` via `sew_apply`!
    let σ := raise pointPatch pointPatch_inj (engage (bankSpin seat p))
    have hσ_hit (j0 : HFin copies) (i0 : I) :
        hpermApply σ (dot (ipair live (ieval seat.map (ipair j0 i0)))) =
        dot (ipair live (ieval seat.map (ipair j0 (hpermApply p i0)))) := by
      unfold σ
      rw [← pointPatch_apply, raise_hit, pointPatch_apply, engage_live]
      congr 1; congr 1
      unfold bankSpin
      rw [raise_hit, reindex_apply]
    have hσ_miss (d2 : Dot) (h : ∀ (j0 : HFin copies) (i0 : I), d2 ≠ dot (ipair live (ieval seat.map (ipair j0 i0)))) :
        hpermApply σ d2 = d2 := by
      unfold σ
      by_cases h1 : ∃ u0 : Pairing, d2 = dot u0
      · obtain ⟨u0, rfl⟩ := h1
        conv_lhs => rw [← pointPatch_apply u0]
        rw [raise_hit, pointPatch_apply]
        congr 1
        by_cases h2 : ∃ b0 : Bank, u0 = ipair live b0
        · obtain ⟨b0, rfl⟩ := h2
          rw [engage_live]; congr 1
          refine raise_miss _ fun t ht => ?_
          rw [← ipair_eta t] at ht
          exact h (ifst t) (isnd t) (by rw [ht])
        · have hsp : u0 = ipair spare (isnd u0) := by
            rcases sides (ifst u0) with hf | hf
            · exfalso; exact h2 ⟨isnd u0, by rw [← hf, ipair_eta]⟩
            · rw [← hf, ipair_eta]
          rw [hsp, engage_spare]
      · refine raise_miss _ fun u0 hu => h1 ⟨u0, by rwa [pointPatch_apply] at hu⟩
    -- Compute `echoStage (sew p)` directly at stage `j`!
    let t := exists_pay ((tok_payload (sew p)).trans (permTok hPktI))
    let qP := t.choose
    let ps := t.choose_spec.choose
    have hsew_pay : payload (sew p) = pay qP.stage ps := t.choose_spec.choose_spec.symm
    have hecho_pay : payload (echoStage (sew p)) =
        pay qP.stage (fun a => Local.echo (placeAt (r (qP a)) (k (qP a))) (ps a)) := by
      unfold echoStage Reel.liftAct; exact payPack _ _
    obtain ⟨q1, p0s, hp0s⟩ := exists_pay ((tok_payload p).trans (permTok (atStage hx qP)))
    have hps_eq : ∀ᶠ a in base q1.stage, ps (q1 a) = Local.move (p0s a) := by
      have hmove : payload (sew p) = pay q1.stage (fun a => Local.move (p0s a)) := by
        let qM : HPerm (Packet I) := pack (permTok (atStage hPktI (qP.comp q1))) (fun a => Local.move (p0s a))
        have hqM_pay : payload qM = pay q1.stage (fun a => Local.move (p0s a)) := payPack _ _
        have hEq : sew p = qM := by
          apply hperm_ext_P; intro y
          apply arr_ext; intro i0
          have hi0 : i0 = hpermApply p (hpermApply (hpermInv p) i0) := by
            rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]
          rw [hi0, sew_apply]
          obtain ⟨qY, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hPktI (qP.comp q1)))
          obtain ⟨qI, is', his'⟩ := exists_pay ((tok_payload (hpermApply (hpermInv p) i0)).trans (atStage (atStage hx (qP.comp q1)) qY))
          let qYI := qY.comp qI
          have hpi := PlayBand.permPay (payAt hp0s.symm qYI) his'.symm
          have hL := evalPay (fixedTok Bool qYI.stage) (payAt hys.symm qI) his'.symm
          have hR := evalPay (fixedTok Bool qYI.stage) (PlayBand.permPay (payAt hqM_pay qYI) (payAt hys.symm qI)) hpi
          exact payload_inj (hL.trans ((pay_eq.mpr (Eventually.of_forall fun a => (Local.here (p0s (qYI a)) (ys (qI a)) (is' a)).symm)).trans hR.symm))
        rw [hEq]; exact hqM_pay
      exact pay_eq.mp ((payAt hsew_pay q1).symm.trans hmove)
    -- Compare at `d1`: either `d1 = dot (ipair live (ieval seat.map (ipair j0 i0)))` or miss!
    by_cases hhit : ∃ (j0 : HFin copies) (i0 : I), d1 = dot (ipair live (ieval seat.map (ipair j0 i0)))
    · obtain ⟨j0, i0, rfl⟩ := hhit
      have hpinv : i0 = hpermApply p (hpermApply (hpermInv p) i0) := by
        rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]
      have hd1_eq : dot (ipair live (ieval seat.map (ipair j0 i0))) =
          hpermApply σ (dot (ipair live (ieval seat.map (ipair j0 (hpermApply (hpermInv p) i0))))) := by
        rw [hσ_hit, ← hpinv]
      rw [hd1_eq, sew_apply, ← hd1_eq]
      obtain ⟨qX, xs, hxs⟩ := exists_pay ((tok_payload x0).trans (atStage (atStage hPktD qP) q1))
      obtain ⟨qJ, js, hjs⟩ := exists_pay ((tok_payload j0).trans (atStage (atStage (atStage (fin_token hn) qP) q1) qX))
      obtain ⟨qI, is', his'⟩ := exists_pay ((tok_payload (hpermApply (hpermInv p) i0)).trans (atStage (atStage (atStage (atStage hx qP) q1) qX) qJ))
      have hpi := PlayBand.permPay (payAt (payAt (payAt hp0s.symm qX) qJ) qI) his'.symm
      have hpair_ji := ipair_pay (payAt hjs.symm qI) hpi
      have hpair_jpi := ipair_pay (payAt hjs.symm qI) his'.symm
      have hmap_ji := evalPay (atStage (atStage (atStage (atStage (atStage (fin_token hv) qP) q1) qX) qJ) qI)
        (payAt (payAt (payAt (payAt (payAt hmap qP) q1) qX) qJ) qI) hpair_ji
      have hmap_jpi := evalPay (atStage (atStage (atStage (atStage (atStage (fin_token hv) qP) q1) qX) qJ) qI)
        (payAt (payAt (payAt (payAt (payAt hmap qP) q1) qX) qJ) qI) hpair_jpi
      have hd_ji : payload (dot (ipair live (ieval seat.map (ipair j0 i0)))) =
          pay qI.stage (fun a => placeAt (r (qP (q1 (qX (qJ (qI a)))))) (k (qP (q1 (qX (qJ (qI a)))))) (js (qI a), p0s (qX (qJ (qI a))) (is' a))) := by
        rw [hpinv]; unfold dot
        exact ipair_pay (first_pay_at (reindexNat (reindexNat (reindexNat (reindexNat (reindexNat hu qP) q1) qX) qJ) qI) (fun a => r (qP (q1 (qX (qJ (qI a)))))))
          (ipair_pay (live_pay_at qI.stage) hmap_ji)
      have hd_jpi : payload (dot (ipair live (ieval seat.map (ipair j0 (hpermApply (hpermInv p) i0))))) =
          pay qI.stage (fun a => placeAt (r (qP (q1 (qX (qJ (qI a)))))) (k (qP (q1 (qX (qJ (qI a)))))) (js (qI a), is' a)) := by
        unfold dot
        exact ipair_pay (first_pay_at (reindexNat (reindexNat (reindexNat (reindexNat (reindexNat hu qP) q1) qX) qJ) qI) (fun a => r (qP (q1 (qX (qJ (qI a)))))))
          (ipair_pay (live_pay_at qI.stage) hmap_jpi)
      have hL := evalPay (fixedTok Bool qI.stage)
        (PlayBand.permPay (payAt (payAt (payAt (payAt hecho_pay q1) qX) qJ) qI) (payAt (payAt hxs.symm qJ) qI)) hd_ji
      have hR := evalPay (fixedTok Bool qI.stage) (payAt (payAt hxs.symm qJ) qI) hd_jpi
      have hps_C := (reidx_ev qI).mpr ((reidx_ev qJ).mpr ((reidx_ev qX).mpr hps_eq))
      apply payload_inj
      refine hL.trans ((pay_eq.mpr (hps_C.mono fun a ha => ?_)).trans hR.symm)
      rw [ha, Local.echo_at, Local.here, Local.peek, Local.row]; rfl
    · have hmiss : ∀ (j0 : HFin copies) (i0 : I), d1 ≠ dot (ipair live (ieval seat.map (ipair j0 i0))) :=
        fun j0 i0 h => hhit ⟨j0, i0, h⟩
      have hd1_fix : d1 = hpermApply σ d1 := (hσ_miss d1 hmiss).symm
      rw [hd1_fix, sew_apply, ← hd1_fix]
      obtain ⟨qX, xs, hxs⟩ := exists_pay ((tok_payload x0).trans (atStage hPktD (qP.comp q1)))
      obtain ⟨qD, ds, hds⟩ := exists_pay ((tok_payload d1).trans (atStage (atStage hDot (qP.comp q1)) qX))
      let qC := qX.comp qD
      let qT := (qP.comp q1).comp qC
      have hnot : ∀ᶠ a in base qT.stage,
          ∀ (j0 : Fin (n (qT a))) (i0 : X (qT a)), placeAt (r (qT a)) (k (qT a)) (j0, i0) ≠ ds a := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim qT.stage))).mp
          (Eventually.of_forall fun a => Classical.em
            (∀ (j0 : Fin (n (qT a))) (i0 : X (qT a)), placeAt (r (qT a)) (k (qT a)) (j0, i0) ≠ ds a))
        apply hor.resolve_right; intro hbad
        obtain ⟨qB, _, hqB⟩ := reindex_of_eventually hbad
        have hex (a : Sample) : ∃ (j0 : Fin (n (qT (qB a)))) (i0 : X (qT (qB a))),
            placeAt (r (qT (qB a))) (k (qT (qB a))) (j0, i0) = ds (qB a) := by
          have := hqB a; push Not at this; exact this
        choose j0s i0s hej using hex
        let j0 : HFin copies := pack (fin_token (reindexNat hn (qT.comp qB))) j0s
        let i0 : I := pack (atStage hx (qT.comp qB)) i0s
        have hpair := ipair_pay (payPack (fin_token (reindexNat hn (qT.comp qB))) j0s) (payPack (atStage hx (qT.comp qB)) i0s)
        have hmap_e := evalPay (atStage (fin_token hv) (qT.comp qB)) (payAt hmap (qT.comp qB)) hpair
        have hd_e : payload (dot (ipair live (ieval seat.map (ipair j0 i0)))) =
            pay qB.stage (fun a => placeAt (r (qT (qB a))) (k (qT (qB a))) (j0s a, i0s a)) := by
          unfold dot
          exact ipair_pay (first_pay_at (reindexNat hu (qT.comp qB)) (fun a => r (qT (qB a))))
            (ipair_pay (live_pay_at qB.stage) hmap_e)
        exact hmiss j0 i0 (payload_inj ((payAt hds.symm qB).trans
          ((pay_eq.mpr (Eventually.of_forall fun a => (hej a).symm)).trans hd_e.symm)))
      have hL := evalPay (fixedTok Bool qT.stage)
        (PlayBand.permPay (payAt (payAt hecho_pay q1) qC) (payAt hxs.symm qD)) hds.symm
      have hR := evalPay (fixedTok Bool qT.stage) (payAt hxs.symm qD) hds.symm
      exact payload_inj (hL.trans ((pay_eq.mpr (hnot.mono fun a ha =>
        Local.echo_off _ _ _ _ (fun j0 i0 h => ha j0 i0 h.symm))).trans hR.symm))
  -- 4. Build `slot : Arr (Tags I) Dot` matching `placeAt (r a) (k a)` for `key.echo_at_stage`!
  let slot : Arr (Tags I) Dot := icomp pointPatch (icomp active seat.map)
  have hslot_apply (j0 : HFin copies) (i0 : I) :
      ieval slot (ipair j0 i0) = dot (ipair live (ieval seat.map (ipair j0 i0))) := by
    unfold slot; rw [compEval, compEval, active_apply, pointPatch_apply]
  have hslot_pay : payload slot = pay j (fun a p => placeAt (r a) (k a) p) := by
    let sl2 : Arr (Tags I) Dot :=
      pack (arrTok (prodTok (fin_token hn) hx) hDot) (fun a p => placeAt (r a) (k a) p)
    have hsl2_pay : payload sl2 = pay j (fun a p => placeAt (r a) (k a) p) := payPack _ _
    have hEq : slot = sl2 := by
      apply arr_ext; intro t0
      rw [← ipair_eta t0, hslot_apply]
      obtain ⟨q1, js, hjs⟩ := exists_pay ((tok_payload (ifst t0)).trans (fin_token hn))
      obtain ⟨q2, is', his'⟩ := exists_pay ((tok_payload (isnd t0)).trans (atStage hx q1))
      let q := q1.comp q2
      have hpair := ipair_pay (payAt hjs.symm q2) his'.symm
      have hmap_e := evalPay (atStage (fin_token hv) q) (payAt hmap q) hpair
      have hL : payload (dot (ipair live (ieval seat.map (ipair (ifst t0) (isnd t0))))) =
          pay q.stage (fun a => placeAt (r (q a)) (k (q a)) (js (q2 a), is' a)) := by
        unfold dot
        exact ipair_pay (first_pay_at (reindexNat hu q) (fun a => r (q a)))
          (ipair_pay (live_pay_at q.stage) hmap_e)
      have hR := evalPay (atStage hDot q) (payAt hsl2_pay q) hpair
      exact payload_inj (hL.trans hR.symm)
    rw [hEq]; exact hsl2_pay
  -- 5. Invariance via `key.echo_at_stage`!
  have hshort : W1.Grow (rich G).val (hnatToReal (hlength tracks (hcard I))) 1 := by
    have hmod_len : locTier.Mod (hnatToReal (hlength tracks (hcard I))) := by
      have h1 := ErXtrClean.XTR.length_cost (G := W3.XTR.qScale 504000000 (by omega))
        (m := tracks) (a := hcard I)
        (q_mod_of_le (i := 504000000) (j := 504000000) (hj := by omega) (by omega))
        (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 504000000) (hj := by omega) (by omega)) seat.size)
      have h1' : (W3.XTR.qScale 504000000 (by omega)).Mod (hnatToReal (hlength tracks (hcard I))) :=
        mod_of_abs_le h1 (by
          rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _), real_add_nat, real_one_nat]
          linarith only)
      exact mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 504000000) (j := 509999900) (hj := by omega) (by omega)) h1'
    have hlocTier_mod : G.Mod locTier.v :=
      mod_of_scale_le PlayerDials.Deep.high
        (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509999900) (j := 510000000) (by omega))
          (ErXtrClean.XTR.Lab.scale_moderate locTier))
    exact grow_changeBase (grow_res_base_PB hlocTier_mod) hmod_len
  have hmany : tracks * (tracks + 1) + hcard I ≤ copies := by
    rw [← real_le_iff, real_add_nat, real_mul_nat, real_add_nat, real_one_nat]
    have hmod : (W3.XTR.qScale 504000001 (by omega)).Mod (Q 504000000 * (Q 504000000 + 1) + hnatToReal (hcard I)) :=
      mod_add (mod_mul (q_mod (i := 504000000) (j := 504000001) (hj := by omega) (by omega))
        (mod_add (q_mod (i := 504000000) (j := 504000001) (hj := by omega) (by omega)) (mod_one _)))
        (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 504000001) (hj := by omega) (by omega)) seat.size)
    exact (le_abs_self _).trans (q_bound (i := 504000001) (j := 505000000) (hi := by omega) (by omega) hmod)
  have hsmall : W1.Grow (rich G).val (hnatToReal copies) 1 := by
    have hlocTier_mod : G.Mod locTier.v :=
      mod_of_scale_le PlayerDials.Deep.high
        (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509999900) (j := 510000000) (by omega))
          (ErXtrClean.XTR.Lab.scale_moderate locTier))
    exact grow_changeBase (grow_res_base_PB hlocTier_mod)
      (q_mod_of_le (i := 505000000) (j := 509999900) (hj := by omega) (by omega))
  have hinv (p : HPerm (Packet I)) (req : HFinset.mem p source) (l : HFinset I)
      (ok : Preserves p l) (r0 : Reads) (hit : Matches seat r0 l) :
      Ray.Near (rich G) ((z.X r0).pull (align (echoStage p))) (z.X r0) := by
    let t := exists_pay ((tok_payload p).trans (permTok hPktI))
    let qP := t.choose
    let ps := t.choose_spec.choose
    have hp_pay : payload p = pay qP.stage ps := t.choose_spec.choose_spec.symm
    have hhit' (j0 : HFin copies) (i0 : I) :
        HFinset.mem (ieval slot (ipair j0 i0)) (ink r0) ↔ HFinset.mem i0 l := by
      rw [hslot_apply, mem_ink_iff]
      constructor
      · rintro ⟨u0, hu0, heq⟩
        have hu' : u0 = ipair live (ieval seat.map (ipair j0 i0)) := by
          unfold dot at heq; simpa only [isnd_ipair] using congrArg isnd heq
        exact (hit j0 i0).mp (hu' ▸ hu0)
      · intro hi0; exact ⟨ipair live (ieval seat.map (ipair j0 i0)), (hit j0 i0).mpr hi0, rfl⟩
    exact key.echo_at_stage script hshort (atStage hx qP) (atStage hDot qP) (reindexNat hn qP)
      (fun a => placeAt (r (qP a)) (k (qP a))) slot (payAt hslot_pay qP) hmany hsmall
      hp_pay req (ink r0) l hhit' ok
  have hfull (p : HPerm (Packet I)) (req : HFinset.mem p source) :
      Ray.Near (rich G) ((z.X LaunchCore.full).pull (align (echoStage p))) (z.X LaunchCore.full) := by
    have : HFinite Pairing := finite_prod
    refine hinv p req (oppSet (emptySet I)) (preserves_all p) LaunchCore.full fun j0 i0 => ?_
    rw [iff_true_intro (mem_full _), mem_oppSet_iff, iff_false_intro (mem_emptySet i0)]; simp
  -- 6. Assemble `Marked seat source act0 d`!
  refine ⟨act0, hact_eq, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨Stock.repeatOn (align (sew (raise pointPatch pointPatch_inj p))), hd_spin p⟩
  · intro p u0 b
    change trayFollows z.tray (peak G) (Stock.repeatOn (align (echoStage (sew p)))) _ _
    rw [hsew_eq p]
    exact hd_spin (engage (bankSpin seat p)) u0 b
  · intro p hw l ok r0 hit
    rw [hbase, Stock.call, readSign_plus]
    exact z.follows _ _ _ _ (hfull p hw) (hinv p hw l ok r0 hit)
  · intro p hw l ok r0 hit
    rw [hbase, Stock.call, readSign_minus]
    have : HFinite Pairing := finite_prod
    exact z.follows _ _ _ _ (hfull p hw) (hinv p hw (oppSet l) ok (oppSet r0) fun j0 i0 => by
      rw [mem_oppSet_iff, mem_oppSet_iff, hit j0 i0])

end LaunchCore.Stock
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
