import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C03AccountingAndSignal
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
Width accounting, symmetry and horizontal comparison.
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
open Conjectures.Bsd.PriceFixed.Fsq
open Stage Stage.Obj Function

open Conjectures.Bsd.ShaOpsSweetspotV2
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

lemma ev_insert (i : Fin r.grid.n) :
    (r.path.ev i.castSucc).comp (r.path.insert i) =
      ((S.slot s).vert (scriptPow D q d)).comp (r.path.ev i.succ) :=
  Hom.ext fun x => DFunLike.congr_fun
    (S.ev_send s ((op_good_qpow q r.pos.le).1) (script_wc_pow _ r.pos.le (r.step_eq i).le))
    (r.includeMap i.succ x)

lemma stable_trace {M : (S.slot s).obj.Cut} (h : (S.slot s).Stable M)
    (u : FinEmb D.K p) {P : ℝ} (hP : 0 ≤ P) :
    (r.path.bar ⟨p,VPlace.mk u⟩ hP).Stable (R.bar s u P M) := by
  refine r.path.stable_trace r.ev_insert (h q d) _ (fun i => ?_) hP
  obtain ⟨t,ht⟩ := r.facts.unit r.ne d (r.time i.succ) (r.time i.castSucc) u
  obtain ⟨g,hg⟩ := r.facts.unit r.ne (-d) (r.time i.castSucc) (r.time i.succ) u
  exact ⟨_,t,g,ht,hg,vert_pow_left (S.slot s) q d⟩

structure Ready (M : (S.slot s).obj.Cut) : Prop where
  cal (j) : (S.slot s).Cal (r.slide M j)
  good (j) : ((S.slot s).can 0).Good (r.slide M j)

namespace Ready
variable  {r} {M : (S.slot s).obj.Cut}

lemma ok (h : r.Ready M) : r.Ok M where
  anti := r.anti_slide M
  zero := r.slide_zero M
  last := r.slide_last M
  stable j := r.path.stable_of r.ev_insert ((h.cal j).stable q d)
    (baction_vert_pow_bijective (S.slot s).toBAction q d).1
  good j k := (WC.Bundle.good_modify ((S.slot s).can (r.time j))
    (h := basesWithFull_fin S R.hist s)).mpr (width_good (S.slot s) (h.good k) _)
  hit i := r.hit M i

lemma stable (h : r.Ready M) : (S.slot s).Stable M :=
  (r.slide_last M) ▸ (h.cal _).stable

end Ready
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {k : Gate}
    {s : S.menu} {d : ℝ} (r : Run R s q d)

lemma slot_gate_inj (s : S.menu) (k : Gate) : Injective ((S.slot s).vert (Op.gate k)) := by
  have e : ((S.slot s).vert (Op.gate k⁻¹)).comp ((S.slot s).vert (Op.gate k)) =
      (S.slot s).obj.id := by
    rw [← baction_vert_mul (S.slot s).toBAction (op_rat_gate k⁻¹) (op_rat_gate k),
      ← op_gate_mul, inv_mul_cancel, op_gate_one, baction_vert_one]
  exact (show LeftInverse ((S.slot s).vert (Op.gate k⁻¹)) ((S.slot s).vert (Op.gate k))
    from fun x => DFunLike.congr_fun e x).injective

lemma slot_gate_stable {M : (S.slot s).obj.Cut} (h : (S.slot s).Stable M) (k : Gate) :
    (S.slot s).Stable (((S.slot s).vert (Op.gate k)).map M) := by
  intro l x
  have c := script_scalar_commute (script_scalar_pow D l x) (Op.gate k)
  unfold Hom.Stable
  rw [← Hom.comp_map, ← baction_vert_mul (S.slot s).toBAction (script_rat_pow D l x)
    (op_rat_gate k), c.eq, baction_vert_mul (S.slot s).toBAction (op_rat_gate k)
    (script_rat_pow D l x), Hom.comp_map]
  exact Hom.map_mono _ (h l x)

lemma sol_map_gate (h : R.Fixed k) (w : ℝ) :
    (S.send (Op.gate k) w w).map (R.cutSec w) = R.cutSec w := by
  rw [Dose.cutSec, ← S.tape_valid.sol_gate, R.hist_gate h]

def turn (h : R.Fixed k) (j : r.Time) : Hom (r.B j).obj (r.B j).obj :=
  (S.send (Op.gate k) _ _).subMap _ _ (sol_map_gate h _).le

theorem symmetry (h : R.Fixed k) :
    r.path.Symmetry ((S.slot s).vert (Op.gate k)) (S.send (Op.gate k) d d) (r.turn h) where
  inj_s := slot_gate_inj s k
  inj_p := send_inj S d k
  inj_b j _ _ e := (r.X j).incl_injective
    (send_inj S (r.time j) k (congrArg (r.includeMap j) e))
  slot j := r.facts.gate (r.time j) h
  digit := send_integral S d k
  sections j := (send_integral S (r.time j) k).crossSubMap _ _ _ _ _
  ev_comm j := by
    have hg := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) k
    exact Hom.ext fun x => DFunLike.congr_fun
      (S.ev_send s (w := r.time j) (w' := r.time j) hg.1 (by rw [hg.2, add_zero])) (r.includeMap j x)
  digit_comm i := by
    have hg := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) k
    have w := S.tape_valid.digit_act q d hg.1 (w := r.time i.castSucc) (w' := r.time i.castSucc)
      (by rw [hg.2, add_zero])
    rw [digAct_send S q d hg.1 hg.2.le] at w
    exact Hom.ext fun x => DFunLike.congr_fun w (r.includeMap i.castSucc x)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

theorem grade_trace {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] (A : W.Bundle)
    (v : V) {d : ℝ} (hd : 0 ≤ d) : Grade d (A.trace v d) where
  nonneg := hd
  mono := A.trace_mono v d
  top := A.trace_top v d
  len_eq X := (A.len_trace v hd X).trans (mul_comm ..)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)


private theorem via {X Y : Type 1} [Flags X] [Flags Y] {m : Mesh d}
    {x y : X} {f g} (hx : m.Data x f) (hy : m.Data y g)
    {σ : Obj X → Obj X} {t : Obj X → Obj Y}
    {a b} (hs : Push a σ) (ht : Push b t) :
    (∫ w, dist (t (σ (cut x w))) (t (cut y w))) =
      d * ∑ i, dist (t (σ (f i))) (t (g i)) := by
  have hx' : m.Data (push σ x : X) _ := hx.via hs
  have hx'' : m.Data (push t (push σ x : X) : Y) _ := hx'.via ht
  have hy'' : m.Data (push t y : Y) _ := hy.via ht
  rw [← hx''.d1_eq hy'', ← integral_dist_cut']
  simp_rw [push_cut ht, push_cut hs]

variable  {M N : (S.slot s).obj.Cut}

theorem comparison (hM : r.Ready M) (hN : r.Ready N)
    {k} (hk : R.Fixed k) (u : FinEmb D.K p) {P} (hP : 0 ≤ P) :
    (∫ t, dist ((S.V d).trace ⟨p,VPlace.mk u⟩ P (sendMotion S d k (cut (r.flag M) t)))
               ((S.V d).trace ⟨p,VPlace.mk u⟩ P (cut (r.flag N) t))) ≤
      d * (dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
        r.path.charge M (r.slide M) ⟨p,VPlace.mk u⟩ hP + r.path.charge N (r.slide N) ⟨p,VPlace.mk u⟩ hP) := by
  rw [via (Y := F ((S.V d).bar ⟨p,VPlace.mk u⟩ P).Cut) (r.data M) (r.data N)
      (riso_toPush (sendMotion S d k)) (grade_toPush (grade_trace (S.V d) ⟨p,VPlace.mk u⟩ hP))]
  refine mul_le_mul_of_nonneg_left ?_ r.pos.le
  have h : (S.slot s).Stable (((S.slot s).vert (Op.gate k)).map M) :=
    slot_gate_stable hM.stable k
  exact (r.symmetry hk).comparison _ hP hM.ok hN.ok
    (r.stable_trace h u hP) (r.stable_trace hN.stable u hP)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable {M : (S.slot s).obj.Cut}

private theorem split_price (h : r.Ready M) (j k) :
    (r.path.slot j).price (r.slide M k) =
      (R.can s s.val.width).price (r.slide M k) +
      (r.time j - s.val.width) * (s.val.rate * len (r.slide M k)) :=
  price_width_modify (S.slot s) (h.cal k) (h.good k) _ _ _ (basesWithFull_fin S R.hist s)

private theorem split_balance (h : r.Ready M) :
    r.path.balance (r.slide M) =
      ((R.can s s.val.width).price (r.slide M 0) -
        (R.can s s.val.width).price (r.slide M (.last _))) +
      s.val.rate * ∑ i : Fin r.grid.n, (r.time i.castSucc - s.val.width) *
        (len (r.slide M i.castSucc) - len (r.slide M i.succ)) := by
  change (∑ i : Fin r.grid.n, ((r.path.slot i.castSucc).price (r.slide M i.castSucc) -
    (r.path.slot i.castSucc).price (r.slide M i.succ))) = _
  rw [← sum_steps' (fun j => (R.can s s.val.width).price (r.slide M j)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.split_price h, r.split_price h]
  ring

theorem balance_le (h : r.Ready M) :
    r.path.balance (r.slide M) ≤ R.cost s M + s.val.nu * d := by
  have len_q : len (R.quoteOn s) = s.val.width * len R.price :=
    grade_len_push (embed_realize S s).toGrade _
  have rate_slot : rate (F (S.slot s).obj.Cut) = s.val.width :=
    (rate_F' _).trans (S.slot_vol _)
  have moment := r.mask_moment (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val) r.cap_quote M
  rw [len_q, rate_slot] at moment
  erw [r.split_balance h, r.slide_zero, r.slide_last,
    wc_price_top (R.can s _), r.facts.top, ← stampRateMul s.val]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left moment (stampRatePos s.val).le)).trans_eq ?_
  rw [Dose.cost]
  ring

theorem height :
    (∫ t, -(S.V d).price (cut (r.flag M) t)) / d = ∑ i, -(S.V d).price (r.output M i) := by
  let f := fun X => -(S.V d).price X
  have fb : f ⊥ = 0 := neg_eq_zero.mpr (S.V d).price_bot'
  have ft : f ⊤ = 0 := neg_eq_zero.mpr (S.neutral d).mass_zero
  have e : spread f (r.flag M) = ∫ t, f (cut (r.flag M) t) := by
    simp only [spread, Conjectures.Bsd.PriceFixed.layer, ft, ite_self, sub_zero]
  rw [← e, (r.data M).spread_eq fb ft,
    mul_div_cancel_left₀ _ r.pos.ne']

theorem budget (h : r.Ready M) {P} (hP : 0 ≤ P) :
    (∫ t, -(S.V d).price (cut (r.flag M) t)) / d +
      (∑ u : FinEmb D.K p, r.path.charge M (r.slide M) ⟨p,VPlace.mk u⟩ hP) / (2 * Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D) ≤
      R.cost s M + s.val.nu * d := by
  classical
  have b := (h.ok.budget (scriptFiber D p) hP (by
    rintro ⟨l, u⟩ hul j
    have e : l = p := (mem_scriptFiber D p _).mp hul
    subst l
    obtain ⟨v, hv⟩ : ∃ v : FinEmb D.K p, VPlace.mk v = u := ⟨_, Quotient.out_eq u⟩
    subst u
    exact r.stable_trace (h.cal j).stable v hP)).trans (r.balance_le h)
  rw [sum_scriptFiber] at b
  rw [r.height]
  refine le_trans (add_le_add le_rfl (le_of_eq ?_)) b
  let g := fun v : VPlace D.K p => r.path.charge M (r.slide M) ⟨p,v⟩ hP
  change (∑ u : FinEmb D.K p, g (VPlace.mk u)) / (2 * Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D) =
    ∑ v, VPlaceWeight v * (g v / 2)
  have card : Fintype.card (FinEmb D.K p) = Module.finrank ℚ D.K :=
    by
      have e := NumberField.Embeddings.card D.K (Cp p)
      rw [← Nat.card_eq_fintype_card]
      exact (@Nat.card_eq_fintype_card (D.K →+* Cp p)
        (NumberField.Embeddings.instFintypeRingHom D.K (Cp p))).trans e
  rw [← Fintype.sum_fiberwise VPlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hg : ∀ i : {w : FinEmb D.K p // VPlace.mk w = v}, g (VPlace.mk i.val) = g v :=
    fun i => congrArg g i.property
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, VPlaceWeight,
    Nat.card_eq_fintype_card, card, Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed]
  ring

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShowCurtain

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

theorem showCore : CoreFixed S.toSquareFull S.Good S.view :=
  ⟨S.tie.adm, S.tie.bot, S.tie.top, S.tie.grade, S.tie.show_grade, S.tie.split,
    S.tie.len_branch, S.tie.cal_branch⟩

theorem boardShift_eq (s : S.menu) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) (L : ((S.slot s).loc u).Lat) :
    Conjectures.Bsd.ShaOpsSweetspotV2.boardShift (S.slot s).toBoard u d L =
      Conjectures.Bsd.ShowCurtain.boardShift (S.slot s).toBoard u d L := by
  let P := (S.slot s).toBoard
  have e : ∃ i : Tower.Iso (P.loc u) (P.loc u), i.hom = P.power u d ∧ i.inv = P.power u (-d) :=
    ⟨(boardFlow P u).iso d, rfl, rfl⟩
  rw [Conjectures.Bsd.ShaOpsSweetspotV2.boardShift, dite_eq_left e]
  have he : e.choose = (boardFlow P u).iso d := by
    have h := e.choose_spec
    generalize e.choose = i at h ⊢
    rcases i with ⟨f, g, hfg, hgf⟩
    obtain ⟨rfl,rfl⟩ := h
    rfl
  rw [he]
  rfl

theorem adjust_eq (B : S.tape.Hist) (s : S.menu)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) (L : ((S.slot s).loc u).Lat) :
    adjustFull S B s u L = scAdjust S.toSquareFull S.view B s u L := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [adjustFull_cons, scAdjust_cons, ih, boardShift_eq]
    rfl

theorem charged_eq (B : S.tape.Hist) (s : S.menu) (w : ℝ) :
    chargedWithFull S B s w = scCharged S.toSquareFull S.view B s w := by
  have e : basesWithFull S B s = scBases S.toSquareFull S.view B s :=
    funext fun u => adjust_eq S B s u _
  unfold chargedWithFull scCharged
  congr 1

namespace Dose

variable {S} [FlagTheory.{1}] {p : Nat.Primes} (R : Dose S p) (s : S.menu)

lemma current : ScCurrent S.toSquareFull S.Good S.view R.hist :=
  ⟨showCore S, R.stored.active, R.stored.good⟩

theorem mass_charged [BasicPriceTheoryExact] (w : ℝ) :
    (R.can s w).mass = ((S.slot s).can w).mass + s.val.nu * len R.price := by
  rw [can, charged_eq, ← R.deg_top]
  exact scCurrent_mass_charged R.current s w

theorem unit {q} (hne : q ≠ p) (d w w' : ℝ) (v : FinEmb D.K p) :
    ∃ g, (R.can s w).Spec (R.can s w') ((S.slot s).vert (scriptPow D q d)) ⟨p,VPlace.mk v⟩ g := by
  let A := scCurrent_plate R.current s
  let u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K := ⟨p,VPlace.mk v⟩
  refine ⟨A.hot u (scriptLift D (scriptPow D q d)), ?_, ?_⟩
  · exact A.sync (scriptBopRat_lift (script_rat_pow D q d)) w w' u
  · have e : basesWithFull S R.hist s u = A.base u := adjust_eq S R.hist s u _
    change (A.hot u (scriptLift D (scriptPow D q d))).Sends
      (basesWithFull S R.hist s u) (basesWithFull S R.hist s u)
    rw [e]
    exact A.pow_other u hne d

end Dose
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

theorem move_at (p : Nat.Primes) (X : S.tape.Cut) {c : ℝ} (h : 0 ≤ c) :
    ∃ m : Move D.K S.tape.Cut, m.X = X ∧ m.v.1 = p ∧ VPlaceWeight m.v.2 * m.d = c := by
  obtain ⟨v⟩ := (Nonempty.map VPlace.mk (inferInstance : Nonempty (FinEmb D.K p)))
  exact ⟨⟨⟨p,v⟩, c / VPlaceWeight v, div_nonneg h (VPlaceWeight_pos v).le, X⟩, rfl, rfl,
    mul_div_cancel₀ _ (VPlaceWeight_pos v).ne'⟩

theorem heavy_leak {m : Move D.K S.tape.Cut} {w : ℝ} {Y : S.tape.Cut}
    (hm : S.tape.Small m.X) (h : S.tape.Opt [m] w Y) :
    (VPlaceWeight m.v.2 * m.d - w) * gap Y m.X ≤ -S.tape.deg [] m.X := by
  have hd := S.tape_valid.delay_good [m]
  have k : S.tape.deg [m] m.X + S.tape.deg [m] Y ≤
      S.tape.deg [m] (m.X ⊓ Y) + S.tape.deg [m] (m.X ⊔ Y) := hd.super hm h.1
  have i := tape_opt_bound S.tape S.tape_valid h (hd.inf hm h.1)
  rw [Conjectures.Bsd.FsRebuildFixed.TapeExtra.tape_deg_cons_of_le S.tape S.tape_valid (subset_closure hm) (subset_closure hm) le_rfl,
    Conjectures.Bsd.FsRebuildFixed.TapeExtra.tape_deg_cons_of_ge S.tape S.tape_valid (subset_closure (hd.sup hm h.1))
      (subset_closure hm) le_sup_left] at k
  have e : gap Y m.X = len (m.X ⊔ Y) - len m.X := by
    rw [gap,inf_comm]
    linarith only [len_val m.X Y]
  rw [e]
  have hn := tape_deg_nonpos S.tape S.tape_valid (hd.sup hm h.1) []
  linear_combination k + i + hn - w * len_val m.X Y

/-- Saturated sections lie in the view. A one-sided gap estimate is enough. -/
theorem ev_sat {p : Nat.Primes} (hp : Unram D.K p) {X : S.tape.Cut} (hx : S.Fine X)
    (s : S.menu) (w : ℝ) : (S.ev s w).map (S.tape.sat X w) ≤ S.view s X := by
  let U := (S.ev s w).map (S.tape.sat X w)
  apply gap_eq_zero.mp
  refine le_antisymm ?_ (gap_nonneg ..)
  by_contra! he
  change 0 < gap U (S.view s X) at he
  let z := s.val.width * (-S.tape.deg [] X) / gap U (S.view s X)
  let c := max 0 (w + z + 1)
  obtain ⟨m, hm, hu, hc⟩ := move_at S p X (show 0 ≤ c from le_max_left ..)
  have ha : History.Active [m] := by
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact hu.symm ▸ hp
  have hg : History.On S.Good [m] := by
    intro a h
    obtain rfl := List.mem_singleton.mp h
    rw [hm]; exact hx.good
  let Y := S.tape.hn [m] w
  have hy : S.Good Y := S.tie.good_hn ha hg w
  have hmX : S.tape.Small m.X := hm.symm ▸ hx.small
  have hle : U ≤ S.view s Y := by
    refine le_trans ((S.ev s w).map_mono ?_) (S.tie.ev_le ha hg s w)
    have h := S.tape_valid.sol_cons hmX [] w
    simpa only [TapeFull.sec, S.tape_valid.sol_nil, Pi.top_apply, top_inf_eq, hm] using h
  have hgap : gap (S.view s Y) (S.view s X) = s.val.width * gap Y X := by
    have infgood : S.Good (Y ⊓ X) := by
      have h := (S.tie.grade hy hx.good (goodOne D)).1
      erw [S.tape_valid.act_one, Hom.id_comap] at h
      exact h
    rw [gap, ← coreFixed_view_inf S.tie.toCoreFixed (goodOne D) s hy hx.good,
      len_view S s hy, len_view S s infgood, gap, mul_sub]
  have hh := heavy_leak S hmX (tape_opt_hn S.tape S.tape_valid [m] w)
  rw [hm, hc] at hh
  have hcz : z < c - w := by linarith only [show w + z + 1 ≤ c from le_max_right ..]
  have hs := (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val).le
  have hnon : 0 ≤ z := div_nonneg (mul_nonneg hs
    (neg_nonneg.mpr (tape_deg_nonpos S.tape S.tape_valid hx.small []))) he.le
  have hlim := (div_lt_iff₀ he).mp hcz
  apply hlim.not_ge
  calc
    _ ≤ (c-w) * (s.val.width * gap Y X) :=
      mul_le_mul_of_nonneg_left ((gap_mono_left hle _).trans_eq hgap) (hnon.trans hcz.le)
    _ = s.val.width * ((c-w) * gap Y X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hs

namespace Dose
variable [FlagTheory.{1}] {S} {p : Nat.Primes} (R : Dose S p)

/-- A single large shift freezes the optimum on both sections needed in the rank formula. -/
lemma section_kernel {a : ℝ} {X : S.tape.Cut} (hx : S.Good X) (h : S.tape.Opt R.hist a X)
    (s : S.menu) (w : ℝ) :
    len (S.tape.sec R.hist X w ⊓ (S.ev s w).ker) =
      len (S.tape.sec R.hist X (w - s.val.width)) := by
  obtain ⟨m, hm, hu, hc⟩ := move_at S p X (show 0 ≤ max 0 (w-a) from le_max_left ..)
  have ha : History.Active (m :: R.hist) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hu.symm ▸ R.active
    · exact R.stored.active b hb
  have hg : History.On S.Good (m :: R.hist) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hm.symm ▸ hx
    · exact R.stored.good b hb
  have hsmall : S.tape.Small m.X := hm.symm ▸ h.1
  have opt := tape_opt_cons_ge S.tape S.tape_valid (m := m) h (subset_closure hsmall) hm.le
  rw [hc] at opt
  have e (v : ℝ) (hv : v ≤ w) : S.tape.sec R.hist X v = S.tape.sol (m :: R.hist) v := by
    apply le_antisymm
    · simpa only [hm] using S.tape_valid.sol_cons hsmall R.hist v
    · have he := Conjectures.Bsd.FsRebuildFixed.TapeExtra.tape_opt_sec_eq S.tape S.tape_valid opt
        (show v ≤ a + max 0 (w-a) by linarith only [hv, le_max_right 0 (w-a)])
      exact le_inf (S.tape_valid.sol_anti m R.hist v) (he.ge.trans inf_le_right)
  rw [e w le_rfl, e _ (sub_le_self _ (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val).le)]
  exact S.tie.ev_kernel ha hg s w

lemma reaches (s : S.menu) {r w : ℝ} (hw : r + s.val.width ≤ w) :
    let X := S.tape.hn R.hist r
    S.view s X ≤ (S.ev s w).map (S.tape.sec R.hist X w) := by
  let X := S.tape.hn R.hist r
  have opt := tape_opt_hn S.tape S.tape_valid R.hist r
  have hx : S.Fine X := (R.stored.nice_hn r).toFine
  have h : (S.ev s w).map (S.tape.sec R.hist X w) ≤ S.view s X :=
    ((S.ev s w).map_mono (tape_sec_le_sat ..)).trans (ev_sat S R.active hx s w)
  refine (eq_of_len_eq h ?_).ge
  have he := R.section_kernel hx.good opt s w
  change len (S.tape.sec R.hist X w ⊓ (S.ev s w).ker) =
    len (S.tape.sec R.hist X (w - s.val.width)) at he
  rw [Hom.len_map, gap, he, len_view S s hx.good,
    tape_len_sec_opt S.tape S.tape_valid R.hist opt
      ((le_add_of_nonneg_right (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val).le).trans hw),
    tape_len_sec_opt S.tape S.tape_valid R.hist opt (le_sub_iff_add_le.mpr hw)]
  ring

lemma showReady : ScReady S.toSquareFull S.Good S.view R.hist :=
  ⟨R.current, fun m h => (R.hist_fine m h).small,
    fun m h => ev_sat S R.active (R.hist_fine m h)⟩

end Dose
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross


namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

/- The specialization argument below follows ShowCurtain.FsCharged.
   The change of bases is identified with the exact carrier by adjust_eq. -/

variable {D : Script} [TapeTheoryFull]

private theorem scCurrent_hot_adjust_bop {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) {T : D.Bop}
    (ht : scriptBopRat D T)
    (hcomm_pow : ∀ d : ℝ, ((S.slot s).hot u T).comp ((S.slot s).power u d) =
      ((S.slot s).power u d).comp ((S.slot s).hot u T))
    (hstab_view : ∀ m ∈ B, ((S.slot s).act T).map (view s m.X) ≤ view s m.X)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (scAdjust S view B s u L) (scAdjust S view B s u K) := by
  induction B with
  | nil => exact hL
  | cons m B ih =>
    have ih' := ih ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
      (fun a ha => hstab_view a (List.mem_cons_of_mem _ ha))
    rw [scAdjust_cons, scAdjust_cons]
    split_ifs
    · intro x hx
      have hstab : ((S.slot s).act T).map (scGuard S view s m u) ≤ scGuard S view s m u := by
        rw [scGuard, Hom.map_sup]
        refine sup_le ((hstab_view m (List.mem_cons_self ..)).trans le_sup_left) ?_
        change ((S.slot s).act T).map (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range) ≤ _
        rw [Hom.range, ← Hom.comp_map]
        have hm1 := (S.slot s).act_mul ht (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
        have hm2 := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v}) ht
        have hce : T * scriptProj D {τ | scHere D u τ ≠ m.v} =
            scriptProj D {τ | scHere D u τ ≠ m.v} * T := by
          funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
        rw [← hm1, hce, hm2, Hom.comp_map]
        exact (((S.slot s).pr _).map_mono le_top).trans le_sup_right
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine AddSubgroup.mem_sup.mpr ⟨_, ⟨ih' ha.1,
        ((S.slot s).sync ht 0 0 u).carries hstab ha.2⟩, _, ?_, by rw [map_add]⟩
      change (S.slot s).power u (-m.d) ((S.slot s).hot u T b) ∈ scAdjust S view B s u K
      have hc := DFunLike.congr_fun (hcomm_pow (-m.d)) b
      dsimp only [Tower.Hom.comp_apply] at hc
      rw [← hc]
      exact ih' hb
    · exact ih'


namespace Dose
variable [FlagTheory.{1}] {S : FoldedSqFull D} {p : Nat.Primes} (R : Dose S p) (s : S.menu)

lemma gate_on_hist {k : Gate} (h : R.Fixed k) :
    R.hist.On (S.tape.Stable (Op.gate k)) := by
  rw [R.hist_eq, on_charges']
  intro v i
  have e : S.motion k (cut (R.Q v) (R.g.val i.succ)) = cut (R.Q v) (R.g.val i.succ) := by
    rw [← gateAct_cut' S.motion k (R.Q v), h v]
  have e' := congrArg (Subtype.val : S.states → _) e
  exact ((coe_motion' S k _).symm.trans e').le

theorem integral_gate (w : ℝ) {k : Gate} (h : R.Fixed k) :
    (R.can s w).Integral (R.can s w) ((S.slot s).vert (Op.gate k)) := by
  have hg := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) k
  have i := (S.full s).integral hg.1 w w (by rw [hg.2, add_zero])
  have ht := scriptBopRat_lift (D := D) (op_rat_gate k)
  refine WC.Bundle.Integral.modify _ _ _ _ i fun u => ?_
  have hs := (S.slot s).sync ht w w u
  have hb := (WC.Bundle.Fee.specialize i u).sends
  change (((S.slot s).can w).hot ((S.slot s).can w) ((S.slot s).act _) u).Sends _ _ at hb ⊢
  rw [hs.hot] at hb ⊢
  change ((S.slot s).hot u _).Sends (basesWithFull S R.hist s u) (basesWithFull S R.hist s u)
  rw [show basesWithFull S R.hist s u = scAdjust S.toSquareFull S.view R.hist s u ((S.slot s).base u)
        from adjust_eq S R.hist s u _]
  refine scCurrent_hot_adjust_bop R.current s u ht ?_ ?_ hb
  · intro z
    have hm := scriptBopRat_lift (script_rat_pow D u.1 z)
    rw [Board.power, ← board_hot_mul (S.slot s).toBoard u ht hm,
      ← board_hot_mul (S.slot s).toBoard u hm ht]
    congr 1
    funext σ
    exact (script_scalar_commute (script_scalar_pow D u.1 z) _).eq.symm
  · intro m hm
    have hv := (S.tie.show_grade s (R.stored.good m hm) (R.stored.good m hm) hg.1).2
    rw [sup_eq_right.mpr (R.gate_on_hist h m hm)] at hv
    exact sup_eq_right.mp hv.symm

def Passes (w : ℝ) : Prop :=
  ∀ u, wcPass (S.V w) u (cabHotEv S.toCabinetFull s w u)
    (scBases S.toSquareFull S.view R.hist s u) (S.tape.sol R.hist w)

theorem integral_sections_of_pass (w : ℝ) (hp : R.Passes s w) :
    (R.sections w).Integral (R.can s w) ((S.ev s w).comp (R.cutSec w).incl) := by
  have h0 : (R.sections w).Integral ((S.slot s).can w) ((S.ev s w).comp (R.cutSec w).incl) :=
    WC.Bundle.Integral.comp' (S.ev_integral s w)
      ((S.V w).integral_incl (R.cutSec w) (neutral_sol S R.hist w).good)
  refine WC.Bundle.Integral.modify_right _ _ h0 fun u => ?_
  have hs := ((WC.Bundle.Fee.specialize (S.ev_integral s w) u).sync).comp
    (((S.V w).spec_incl (R.cutSec w) (neutral_sol S R.hist w).good u).sync)
  erw [hs.hot]
  rw [show basesWithFull S R.hist s u = scBases S.toSquareFull S.view R.hist s u
    from adjust_eq S R.hist s u _]
  exact fun x hx => hp u hx x.property

theorem passes_of_full (hfull : ∀ t, PlateFullFixed D (S.slot t)) (w : ℝ) :
    R.Passes s w := fun u => scReady_pass_ev hfull R.showReady s u w

theorem integral_sections (hfull : ∀ t, PlateFullFixed D (S.slot t)) (w : ℝ) :
    (R.sections w).Integral (R.can s w) ((S.ev s w).comp (R.cutSec w).incl) :=
  R.integral_sections_of_pass s w (R.passes_of_full s hfull w)

theorem facts_of_pass [BasicPriceTheoryExact] (hpass : ∀ w, R.Passes s w) :
    R.Facts s where
  ev_le hx w := ev_sat S R.active hx s w
  reaches := R.reaches s
  eval w := R.integral_sections_of_pass s w (hpass w)
  gate := R.integral_gate s
  unit := R.unit s
  top := R.mass_charged s

theorem facts_of_full [BasicPriceTheoryExact] (hfull : ∀ t, PlateFullFixed D (S.slot t)) :
    R.Facts s where
  ev_le hx w := ev_sat S R.active hx s w
  reaches := R.reaches s
  eval := R.integral_sections s hfull
  gate := R.integral_gate s
  unit := R.unit s
  top := R.mass_charged s

end Dose
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

variable [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
variable {D : Script} {S : FoldedSqFull D} {p : Nat.Primes}

structure MaskRegular (S : FoldedSqFull D) (s : S.menu) : Prop where
  cal {M} : Mask S s M → (S.slot s).Cal M
  good {M} : Mask S s M → ((S.slot s).can 0).Good M

namespace Run
variable {R : Dose S p} {s : S.menu} {q : Nat.Primes} {d P : ℝ} (r : Run R s q d)

theorem slide_mask {M} (h : Mask S s M) (j : r.Time) : Mask S s (r.slide M j) := by
  rw [r.slide_eq]
  exact h.sup (.view (r.fine_refCut j))

theorem ready (hm : MaskRegular S s) {M} (h : Mask S s M) : r.Ready M :=
  ⟨fun j => hm.cal (r.slide_mask h j), fun j => hm.good (r.slide_mask h j)⟩

def report (hm : MaskRegular S s) (hP : 0 < P) : R.Report s q d P where
  flag := r.flag
  penalty M u := r.path.charge M (r.slide M) ⟨p,VPlace.mk u⟩ hP.le
  simple _ := r.simple _
  good h := r.good _ (r.ready hm h).ok
  near _ := r.near _
  mean h := r.mean _ (r.ready hm h).ok
  signal h := r.signal _ (r.ready hm h).ok
  nonneg _ _ := r.path.charge_nonneg ..
  budget h := r.budget (r.ready hm h) hP.le
  comparison h h' _ hk u := r.comparison (r.ready hm h) (r.ready hm h') hk u hP.le

end Run

theorem report_of_facts (R : Dose S p) (s : S.menu) (hf : R.Facts s) (hm : MaskRegular S s)
    {q} (hne : q ≠ p) {d P : ℝ} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P) := by
  obtain ⟨m, h⟩ := Mesh.exists_long hd (scHistCost S.tape R.hist + s.val.width)
  let r : Run R s q d := ⟨m,hne,h,hf⟩
  exact ⟨r.report hm hP⟩

theorem report_of_full (R : Dose S p) (s : S.menu)
    (hfull : ∀ t, PlateFullFixed D (S.slot t)) (hm : MaskRegular S s)
    {q} (hne : q ≠ p) {d P : ℝ} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P) :=
  report_of_facts R s (R.facts_of_full s hfull) hm hne hd hP

theorem report_of_pass (R : Dose S p) (s : S.menu)
    (hp : ∀ w, R.Passes s w) (hm : MaskRegular S s)
    {q} (hne : q ≠ p) {d P : ℝ} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P) :=
  report_of_facts R s (R.facts_of_pass s hp) hm hne hd hP

theorem crossTheoryExact_of_pass
    (hp : ∀ {E : Script} {T : FoldedSqFull E} {l} (A : Dose T l) (t : T.menu) (w), A.Passes t w)
    (hm : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu), MaskRegular T s) :
    CrossTheoryExact where
  report R s _ hne _ _ hd hP := report_of_pass R s (hp R s) (hm _ s) hne hd hP

theorem crossTheoryExact_of_full
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu), PlateFullFixed E (T.slot s))
    (hm : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu), MaskRegular T s) :
    CrossTheoryExact where
  report R s _ hne _ _ hd hP := report_of_full R s (hfull _) (hm _ s) hne hd hP

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} {s : S.menu}
    {X : (S.slot s).obj.Cut}

/-- A central action preserving the original views also preserves every mask.
For inverse images the inclusion is transported along the map/comap adjunction. -/
theorem Mask.preserved (h : Mask S s X) {A : D.Bop} (ha : scriptBopRat D A)
    (hc : ∀ B : D.Bop, A * B = B * A)
    (hv : ∀ {Y}, S.Fine Y → ((S.slot s).act A).Stable (S.view s Y)) :
    ((S.slot s).act A).Stable X := by
  have commute {T : D.Bop} (hr : scriptBopRat D T) :
      ((S.slot s).act A).comp ((S.slot s).act T) =
      ((S.slot s).act T).comp ((S.slot s).act A) := by
    rw [← (S.slot s).act_mul ha hr, hc, (S.slot s).act_mul hr ha]
  unfold Hom.Stable at *
  induction h with
  | bot => exact (Hom.map_bot _).le
  | top => exact le_top
  | view hy => exact hv hy
  | ker t ht =>
    refine Hom.map_le.mpr fun x hx => Hom.mem_ker.mpr ?_
    have e := DFunLike.congr_fun (S.res_act ht ha) x
    change (S.res s t) _ = _
    exact e.trans (by rw [Hom.comp_apply, Hom.mem_ker.mp hx, map_zero])
  | inf _ _ ih ik =>
    exact le_inf ((Hom.map_mono _ inf_le_left).trans ih) ((Hom.map_mono _ inf_le_right).trans ik)
  | sup _ _ ih ik => rw [Hom.map_sup]; exact sup_le_sup ih ik
  | map _ r ih =>
    rw [← Hom.comp_map, commute r, Hom.comp_map]
    exact Hom.map_mono _ ih
  | @comap Y T _ r ih =>
    refine (((S.slot s).act T).gc _ _).mp ?_
    rw [← Hom.comp_map, ← commute r, Hom.comp_map]
    exact (Hom.map_mono _ (((S.slot s).act T).gc.l_u_le Y)).trans ih

theorem Mask.split (h : Mask S s X) : (S.slot s).Split X := by
  intro σ
  refine h.preserved (sc_rat_proj D {σ}) ?_ (fun hy => S.tie.split s hy.good σ)
  intro T
  ext1 τ
  simp only [Pi.mul_apply, sc_proj_apply]
  split <;> simp

lemma stable_view_pow {Y} (hy : S.Fine Y) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    ((S.slot s).vert (scriptPow D q d)).Stable (S.view s Y) := by
  have hf := sc_good_pow D q hd
  have hst := S.tape_valid.stable_scalar (op_good_rat hf) (sc_scalar_pow D q d)
    (S.tie.adm hy.good)
  have hsg := (S.tie.show_grade s hy.good hy.good hf).2
  rw [sup_eq_right.mpr hst] at hsg
  exact le_sup_left.trans_eq hsg.symm

theorem Mask.stable (h : Mask S s X) : (S.slot s).Stable X := by
  intro q d
  have hp (x : ℝ) (hx : 0 ≤ x) :
      ((S.slot s).vert (scriptPow D q x)).map X ≤ X := by
    refine h.preserved (sc_rat_lift D (sc_rat_pow D q x)) ?_ (fun hy => stable_view_pow hy q hx)
    intro T
    exact funext fun τ => (sc_scalar_commute D (sc_scalar_pow D q x) (T τ)).eq
  rcases le_total 0 d with hd | hd
  · exact hp d hd
  have e := eq_of_len_eq (hp (-d) (neg_nonneg.mpr hd))
    (Hom.len_map_of_injective (vert_pow_left (S.slot s) q (-d)).injective _)
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := Hom.mem_map.mp (e.ge hx)
  have inv := vert_pow_left (S.slot s) q (-d) y
  rw [neg_neg] at inv
  rwa [inv]

namespace Dose
variable [FlagTheory.{1}] {p : Nat.Primes} (R : Dose S p)

/-- Empty histories require only the original evaluation fee. -/
theorem passes_nil (h : R.hist = []) (s : S.menu) (w : ℝ) : R.Passes s w := by
  rw [Passes, h]
  exact fun u _ hx _ => (cab_ev_spec S.toCabinetFull s w u).sends hx

/-- The unmodified full-plate certificate suffices whenever the branch group is
trivial. This is a specialization, with no change to the general hypotheses. -/
theorem passes_of_trivial [Subsingleton D.Br] (s : S.menu) (w : ℝ) : R.Passes s w := by
  exact R.passes_of_full s S.full w

end Dose
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.ShaAvCoarseV1.SAV

lemma keeps_mark {u : ParamV} {M : Type} (l : LayoutV u M) (f : M → pΓ u) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by
  have e := (l.y.prod l.mark l.disj).put_apply w (l.y w - f (l.mark w), l.mark w)
  exact congrArg Prod.snd e

lemma slot_target (t : ℚ) : actSlot t ∈ targetMenu := by
  refine Or.inl ⟨⟨t,⟨1,one_pos⟩⟩, ?_⟩
  refine Stamp.ext ?_ ?_ ?_
  · rfl
  · rfl
  change scale t * (↑(1 : ℚ) : ℝ) = scale t
  rw [Rat.cast_one, mul_one]

lemma slot_width (t : ℚ) : (actSlot t).width = scale t * 0.1 := by
  change scale t * Real.log (scale t * Real.exp 0.1 / scale t) = scale t * 0.1
  rw [mul_div_cancel_left₀ _ (scale_pos t).ne', Real.log_exp]

lemma slot_nu (t : ℚ) : (actSlot t).nu ≤ 10 := by
  refine le_trans (b := (1 : ℝ)) ?_ (by norm_num)
  change scale t * ((scale t)⁻¹ - (scale t * Real.exp 0.1)⁻¹) ≤ 1
  rw [mul_sub, mul_inv_cancel₀ (scale_pos t).ne']
  exact sub_le_self _ (by have := scale_pos t; positivity)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
