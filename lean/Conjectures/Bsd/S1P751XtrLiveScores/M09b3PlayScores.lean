import Conjectures.Bsd.S1P751XtrLiveScores.M09b2PlayClt

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Field, Play/Accent (part 2), and final assembly `live_scores_proof`
   (ZERO `Writes O`) for S1P751XtrLiveScores. -/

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
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit Temp htail accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore LaunchWind PlayTaylor LaunchPack PlayCast PlayLate
open scoped Classical

namespace PlayCltScores

section ScoresHelpers

private theorem acc_mod_deep_S (G : Scale) [PlayerDials.Deep G] : G.Mod accuracy.v :=
  mod_of_scale_le PlayerDials.Deep.high
    (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide))
      (ErXtrClean.XTR.Lab.scale_moderate accuracy))

private theorem q503_grow_acc_S : W1.Grow (Q 503000000) accuracy.v 1 :=
  (scaleOf_mod (W3.XTR.qBelow 503000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate accuracy)

private theorem grow_aim_acc_S (G : Scale) [PlayerDials.Deep G] : W1.Grow (aim G).val accuracy.v 1 :=
  (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep_S G)).2

private theorem grow_peak_aim_S (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val (aim G).val 1 :=
  grow_changeBase
    (grow_changeBase (q_grow_peak (G := G) (i := 503000000) (by decide)) q503_grow_acc_S)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep_S G)).1

private theorem grow_nGoal_aim_S (G : Scale) [PlayerDials.Deep G] : W1.Grow (nGoal G).val (aim G).val 1 :=
  grow_changeBase
    (grow_changeBase (q_grow_res_L (G := G) (i := 503000000) (j := 506000000) (by decide) (by decide))
      q503_grow_acc_S)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep_S G)).1

private theorem grow_peak_dGoal_S (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val (dGoal G).val 1 :=
  grow_of_mod_grow (q_mod_deep (G := G) (i := 503500000) (by decide)) (q_grow_peak (G := G) (i := 503500000) (by decide))

private theorem grow_peak_q508_S (G : Scale) [PlayerDials.Deep G] :
    W1.Grow (peak G).val (Q 508000000) 1 :=
  q_grow_peak (G := G) (i := 508000000) (by decide)

private theorem abs_le_one_of_much_S {p x : Hy ℝ} (h : W1.Much p x 1) : |x| ≤ 1 := by
  by_contra hgt; push Not at hgt
  exact h ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩

private theorem res_mul_R_S {G : Scale} (a b : G.R) : a * b = res G (a.val * b.val) := by
  have h := res_mul_of_mod (mod_mem a.property) (mod_mem b.property)
  change res G (a.val * b.val) = res G a.val * res G b.val at h
  rw [res_val a, res_val b] at h
  exact h.symm

private theorem reindexReal_S {x : Hy ℝ} {j : Stage} {f : Sample → ℝ}
    (hx : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  hx.trans (congrArg (germEquiv ℝ).symm (g_reidx r f).symm)

private theorem much_mul_R_S {G : Scale} {p : G.R} {a b : G.R} (h : W1.Much p.val (a.val * b.val) 1) :
    W1.Much p.val (a * b).val 1 := by
  rw [res_mul_R_S a b]
  exact much_res_val_L (mod_mul (mod_mem a.property) (mod_mem b.property)) h

end ScoresHelpers

/-! ## 4. `Play/Field` & `Play/Accent` (Part 2): Temperature Field and Invariance -/

section PlayFieldAccent
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

/-- Temperature flag family (ray per temperature): run quantized program, literal zero at zero. -/
def field {I : Obj.{0}} (d : Deck E) (e : Seating I) (f : Fuel) (v : Temp I) : E.Ray :=
  if v = tempZero I then 0 else d.line (jump f) (stamp e (quant v)) plus N

theorem plays_field {I : Obj.{0}} {d : Deck E} (p : d.Plays) (e : Seating I) (f : Fuel) (v : Temp I) :
    Ray.Near (peak G) (field d e f v) (d.line (jump f) (stamp e (quant v)) plus N) := by
  unfold field; split_ifs with h
  · subst h; exact (p.line_zero (jump f) plus (stamp_zero e)).symm
  · exact Ray.Near.refl _

variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

/-- Displacement squared-tail law (`Play/Field.lean`). -/
theorem late_field {I : Obj.{0}} [HFinite I] {e : Seating I} {f : Fuel} {d : Deck (room Ω pos)}
    (l : d.Late f) (free : d.Free)
    {v w : Temp I} {a : Hy ℝ}
    (mv : ∀ i : I, accuracy.Mod (ieval v i)) (mw : ∀ i : I, accuracy.Mod (ieval w i)) (ma : accuracy.Mod a) :
    W1.AlmostEq accuracy.v ((field d e f v).tail2 (field d e f w) (res G a)).val
      (htail (sigma v w) a ^ 2) := by
  have hadd := l.plays.line_add (jump f) (stamp_valid e v) (stamp_valid e w)
    (stamp_change_valid e v w) (stamp_change e (quant v) (quant w))
  set X := d.line (jump f) (stamp e (changeBy (quant v) (quant w))) plus N
  have hnear : Ray.Near (aim G) (field d e f v) (field d e f w + X) :=
    (((plays_field l.plays e f v).trans hadd).trans
      ((plays_field l.plays e f w).symm.add (Ray.Near.refl X))).mono (grow_peak_aim_S G)
  have hclt0 := late_clt l free (seating_walk e f mv mw) ma plus
  have hstab := sigma_stable e.size (point_near mv) (point_near mw)
  have hsm := sigma_mild e.size mv mw
  have hsm' := sigma_mild e.size
    (fun i => by
      have hlt1 := abs_le_one_of_much_S (point_near mv i)
      have hdiff : accuracy.Mod (ieval (point (quant v)) i - ieval v i) :=
        mod_of_abs_le (mod_one _) (by rw [abs_one, abs_sub_comm]; exact hlt1)
      have hadd' := mod_add hdiff (mv i)
      rwa [sub_add_cancel] at hadd')
    (fun i => by
      have hlt1 := abs_le_one_of_much_S (point_near mw i)
      have hdiff : accuracy.Mod (ieval (point (quant w)) i - ieval w i) :=
        mod_of_abs_le (mod_one _) (by rw [abs_one, abs_sub_comm]; exact hlt1)
      have hadd' := mod_add hdiff (mw i)
      rwa [sub_add_cancel] at hadd')
  have hlip_sq : W1.AlmostEq accuracy.v (htail (sigma (point (quant v)) (point (quant w))) a ^ 2) (htail (sigma v w) a ^ 2) := by
    have hl := htail_lip (sigma (point (quant v)) (point (quant w))) a (sigma v w) a
    rw [sub_self, abs_zero, add_zero] at hl
    have hm1 : W1.Much accuracy.v (htail (sigma (point (quant v)) (point (quant w))) a - htail (sigma v w) a) 1 :=
      much_of_abs_le hstab hl
    have hsum_m : accuracy.Mod (htail (sigma (point (quant v)) (point (quant w))) a + htail (sigma v w) a) :=
      mod_add (Heat.htail_mod hsm' ma) (Heat.htail_mod hsm ma)
    have hprod := much_mul_grow hm1 hsum_m
    have heq : (htail (sigma (point (quant v)) (point (quant w))) a - htail (sigma v w) a) *
        (htail (sigma (point (quant v)) (point (quant w))) a + htail (sigma v w) a) =
        htail (sigma (point (quant v)) (point (quant w))) a ^ 2 - htail (sigma v w) a ^ 2 := by ring
    rwa [heq] at hprod
  have hclt : W1.AlmostEq accuracy.v (X.tail2 0 (res G a)).val (htail (sigma v w) a ^ 2) :=
    almostEq_trans_L hclt0 hlip_sq
  have hacc_a : W1.Grow (aim G).val accuracy.v 1 := grow_aim_acc_S G
  have hm_X : W1.Grow (aim G).val (X.tail2 0 (res G a)).val 1 := by
    have hlt1 := abs_le_one_of_much_S hclt
    have hdiff_gr : W1.Grow (aim G).val ((X.tail2 0 (res G a)).val - htail (sigma v w) a ^ 2) 1 :=
      grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact hlt1)
    have hadd' := grow_add hdiff_gr (grow_changeBase hacc_a (mod_pow2 (Heat.htail_mod hsm ma)))
    rwa [sub_add_cancel] at hadd'
  have hdisp := Ray.displacement hnear (res G a) hm_X
  exact almostEq_trans_L (much_change hacc_a hdisp) hclt

theorem indicator_apply {I : Obj.{0}} (s : HFinset I) (c : Hy ℝ) (i : I) :
    ieval (indicator s c) i = if HFinset.mem i s then c else 0 := by
  unfold indicator; dsimp only
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload s).trans (finsetTok h))
  let u := exists_pay ((tok_payload (I := fixed ℝ) c).trans (fixedTok ℝ t.choose.stage))
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage (atStage h t.choose) u.choose))
  have hpack := payPack (arrTok (atStage (atStage h t.choose) u.choose) (fixedTok ℝ u.choose.stage))
    (fun k x => if x ∈ t.choose_spec.choose (u.choose k) then u.choose_spec.choose k else 0)
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hpack q) his.symm)
  have hmem := memPay his.symm (payAt (payAt t.choose_spec.choose_spec.symm u.choose) q)
  have hc_eq := reindexReal_S (fixedPay (x := (c : fixed ℝ)) u.choose_spec.choose_spec.symm) q
  rw [hev]
  by_cases hm : HFinset.mem i s
  · rw [ite_eq_left hm]
    have hmev := hmem.mp hm
    exact (germ_eq.mpr (hmev.mono fun k hk => ite_eq_left hk)).trans hc_eq.symm
  · rw [ite_eq_right hm, show (0 : Hy ℝ) = germ q.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    have hnmev : ∀ᶠ k in base q.stage, is k ∉ t.choose_spec.choose (u.choose (q k)) := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (is k ∈ t.choose_spec.choose (u.choose (q k))))
      exact hor.resolve_left fun hin => hm (hmem.mpr hin)
    exact germ_eq.mpr (hnmev.mono fun k hk => ite_eq_right hk)

theorem blink_price {I : Obj.{0}} (e : Seating I) (s : HFinset I) (b : Bit) (f : Fuel) (i : Bank) :
    sign plus * ((jump f).val * hintToReal (ieval (stamp e (quant (indicator s (sign b)))) i)) =
      sign b * ((launch f).val * hintToReal (ieval (stamp e (blink s)) i)) := by
  rcases bank_cases e i with ⟨j, k, rfl⟩ | h
  · simp only [sign_plus, one_mul, stamp_hit, isnd_ipair]
    rw [quant_apply, indicator_apply, blink_apply]
    by_cases hm : HFinset.mem k s
    · rw [ite_eq_left hm, ite_eq_left hm]
      rcases signs b with rfl | rfl
      · rw [sign_plus, one_mul, jump_gain, bucket_one, δz_real, hintToReal_one, mul_one, div_mul_cancel₀ _ δ_pos.ne']
      · rw [sign_minus, jump_gain, bucket_neg, int_neg, δz_real, hintToReal_one, mul_one, mul_neg,
          div_mul_cancel₀ _ δ_pos.ne']
        ring
    · rw [ite_eq_right hm, ite_eq_right hm, bucket_zero, hintToReal_zero, mul_zero, mul_zero, mul_zero]
  · rw [stamp_miss _ _ _ h, stamp_miss _ _ _ h, hintToReal_zero, mul_zero, mul_zero, mul_zero, mul_zero]

/-- Signed indicator field agrees with scaled base read (`Play/Accent.lean`). -/
theorem late_indicator_field {I : Obj.{0}} {d : Deck E} {f : Fuel}
    (l : d.Late f) (e : Seating I) (s : HFinset I) (b : Bit) :
    Ray.Near (aim G) (field d e f (indicator s (sign b))) ((launch f).on (d.Y (shelf e s) b)) := by
  have heq := l.plays.line_eq (stamp_valid e _) (blink_valid e s) (blink_price e s b f)
  refine (((plays_field l.plays e f _).trans heq).mono (grow_peak_aim_S G)).trans ?_
  rw [d.line_run, Ray.Near, Gain.d2, shelf]
  have hm := (l.melt.eq live (stamp e (blink s)) b (blink_binary e s)).mono (grow_nGoal_aim_S G)
  have hlg : W1.Grow (aim G).val ((launch f).cash G ^ 2).val 1 := by
    unfold Gain.cash
    rw [← res_pow2_of_mod ((launch f).mod G)]
    exact grow_res_of_mod_L (mod_pow2 ((launch f).mod G))
      (grow_changeBase (grow_aim_acc_S G) (mod_pow2 (launch_gain f).2.2))
  have hprod := much_mul_grow hm hlg; rw [mul_comm] at hprod
  exact much_mul_R_S hprod

theorem late_keeps {I : Obj.{0}} {d : Deck (room Ω pos)} {f : Fuel}
    (l : d.Late f) (e : Seating I) (g : HPerm Ω) (s : HFinset I) (b : Bit)
    (h : Ray.Near (peak G) ((d.base (shelf e s) b).pull g) (d.base (shelf e s) b)) :
    Ray.Near (aim G) ((field d e f (indicator s (sign b))).pull g)
      (field d e f (indicator s (sign b))) := by
  have heq := late_indicator_field l e s b
  refine (heq.pull g).trans (Ray.Near.trans ?_ heq.symm)
  rw [Deck.Y, Gain.pull, Gain.pull]
  exact ((launch f).near ((launch f).grow_peak G) (cool.near (cool.grow_peak G) h)).mono (grow_peak_aim_S G)

theorem late_rotates {I : Obj.{0}} {d : Deck (room Ω pos)} {f : Fuel}
    (l : d.Late f) (e : Seating I) (p : HPerm I) (g : HPerm Ω)
    (x : ∀ i : Bank, d.Spot g (ipair live (hpermApply (bankSpin e p) i)) (ipair live i)) (v : Temp I) :
    Ray.Near (peak G) ((field d e f (spin p v)).pull g) (field d e f v) := by
  refine ((plays_field l.plays e f _).pull g).trans (Ray.Near.trans ?_ (plays_field l.plays e f _).symm)
  rw [Deck.line, Deck.line, Gain.pull]
  apply Gain.near _ ((jump f * cool).grow_peak G)
  apply l.plays.spin live live (linear (stamp e (quant (spin p v)))) (linear (stamp e (quant v))) plus (bankSpin e p) x
  intro i; simp only [linear_apply, stamp_moves]

end PlayFieldAccent

/-! ## 5. Final Assembly: `live_scores_proof` (**ZERO `Writes O`!**) -/

section FinalAssembly

private theorem flagAdds_unique {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {X Y Z : Flag V} (h : Flag.Adds X Y Z) : Z = flagAdd X Y := by
  apply R12EngineLift.Flag.ext; intro t
  have hA := flagAdd_adds X Y
  exact le_antisymm ((h t _).mpr ((hA t _).mp le_rfl)) ((hA t _).mpr ((h t _).mp le_rfl))

private theorem flagAdd_step_ray {G H : Scale} {κ : Sig G} {μ : Sig H}
    {C : HXSysGlobal G κ} {E : HXSysGlobal H μ} [EngineHxLaws C] [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {W : C.Obj} {posW : 0 < W.dim} {V : E.Obj} {posV : 0 < V.dim}
    {p : G.R} {q : H.R} {L : Hy ℝ}
    {k : R12EngineLift.XTR.Lab.Ladder W p V q L}
    {X Y : (room Ω posW).Ray} {U : (room Ω posV).Ray}
    {w : Ω} {S : Flag W}
    (hadds : Flag.Adds (X w) (Y w) S)
    (hstepS : ∀ a, k.step (S.cut a) ((U w).cut a)) (a : Hy ℝ) :
    k.step (((X + Y).cut a) w) ((U.cut a) w) := by
  have hS : S = flagAdd (X w) (Y w) := flagAdds_unique hadds
  change k.step ((flagAdd (X w) (Y w)).cut a) ((U w).cut a)
  rw [← hS]; exact hstepS a

private theorem ladder_wire_pull {G H : Scale} {κ : Sig G} {μ : Sig H}
    {C : HXSysGlobal G κ} {E : HXSysGlobal H μ} [EngineHxLaws C] [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {W : C.Obj} {posW : 0 < W.dim} {V : E.Obj} {posV : 0 < V.dim}
    {p : G.R} {q : H.R} {L : Hy ℝ}
    {k : R12EngineLift.XTR.Lab.Ladder W p V q L}
    {X : (room Ω posW).Ray} {Y : (room Ω posV).Ray}
    (hw : (Cable.ofLadder (Ω := Ω) (posW := posW) (posV := posV) k).Wire X Y) (g : HPerm Ω) :
    (Cable.ofLadder (Ω := Ω) (posW := posW) (posV := posV) k).Wire (X.pull g) (Y.pull g) := by
  refine ⟨?_, ?_, fun i w => hw.cut i (hpermApply g w)⟩
  · obtain ⟨r, hr0, hr_gr, hbox⟩ := hw.src
    exact ⟨r, hr0, hr_gr, fun w => hbox (hpermApply g w)⟩
  · obtain ⟨r, hr0, hr_gr, hbox⟩ := hw.dst
    exact ⟨r, hr0, hr_gr, fun w => hbox (hpermApply g w)⟩

private theorem legalField_of_deck {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {W : C.Obj} {posW : 0 < W.dim}
    (d : Deck (room Ω posW)) :
    Flag.LegalField (fun t (i : Ω) => d.tok t i) := fun Q u w hu hw => d.legal Q u w hu hw

private theorem deck_of_legalField {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {E : HXSysGlobal H μ} [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : E.Obj} {posV : 0 < V.dim}
    {Y : Tok → Ω → Flag V} (ly : Flag.LegalField Y) :
    LegalRayFam (E := room Ω posV) (fun t : Tok => ⟨fun w => Y t w, fun Q u => ly Q (fun _ => t) (ieval u) (internalConst Q.obj t) (internal_eval u)⟩) :=
  fun Q u w hu hw => ly Q u w hu hw

private theorem fieldCut_eq {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {E : HXSysGlobal H μ} [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : E.Obj} {posV : 0 < V.dim}
    {I : Obj.{0}} (e : Deck (room Ω posV)) (seat : Seating I) (f : Fuel)
    {Y : Tok → Ω → Flag V} (he_tok : ∀ t w, e.tok t w = Y t w)
    (a : Arr (Temp I) Tok)
    (ha : ∀ v : Temp I, ieval a v = ipair (pathName live (linear (stamp seat (quant v))) N) plus)
    (v : Temp I) (w : Ω) (t : Hy ℝ) :
    (field e seat f v w).cut t = R12EngineLift.XTR.Player.fieldCut Y a (jump f * cool).val v w t := by
  unfold field R12EngineLift.XTR.Player.fieldCut
  by_cases hv : v = tempZero I
  · rw [ite_eq_left hv, ite_eq_left hv]; rfl
  · rw [ite_eq_right hv, ite_eq_right hv]
    unfold Deck.line Gain.on Ray.bend Deck.path
    let cv := (jump f * cool).curve H
    have htok : (e.tok (ipair (pathName live (linear (stamp seat (quant v))) N) plus)).val w =
        Y (ipair (pathName live (linear (stamp seat (quant v))) N) plus) w := he_tok _ w
    rw [ha v]
    change (flagRescore ((e.tok (ipair (pathName live (linear (stamp seat (quant v))) N) plus)).val w)
      (fun x => (jump f * cool).val * x) cv.mono (fun hx => cv.mod hx) cv.internal).cut t =
      (Y (ipair (pathName live (linear (stamp seat (quant v))) N) plus) w).cut (t / (jump f * cool).val)
    rw [← htok]
    exact flagRescore_cut_scale _ (jump_cool_pos f) ((jump f * cool).mod H) cv.mono (fun hx => cv.mod hx) cv.internal t

private theorem screen_of_bits {G : Scale} [PlayerDials.Deep G] {κ : Sig G}
    {C : HXSysGlobal G κ} [EngineHxLaws C]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {V : C.Obj} {pos : 0 < V.dim} {s : Tray (room Ω pos)}
    {R : Obj.{0}} (row : hnatToReal (hcard R) ≤ rowCap)
    {b : Hy ℕ} (hb : hcard Ω = SAM.powTwo b)
    {x y : Hy ℝ} (mx : locTier.Mod x) (nx : 0 ≤ x) (my : locTier.Mod y)
    (hlin : hnatToReal b = x * hnatToReal (hcard R) + y)
    (pack : s.Packed (peak G)) (big : W1.Much (peak G).val (tilt G).B⁻¹.val s.share.val) :
    Nonempty (Projector (peak G) s (tilt G)) := by
  let _ : HFinite (tilt G).Col := finite_fin _
  let _ : HFinite (tilt G).Row := finite_fin _
  let _ : HFinite Coin := ⟨(smallFixed Bool).finite⟩
  let _ : HFinite (ProdObj Coin Ω) := finite_prod
  let _ : HFinite (DitherCodec.Draw Ω) := finite_prod
  let _ : HFinite ((tilt G).Hand Ω) := finite_arr
  let _ : HFinite ((tilt G).Key Ω) := finite_arr
  let _ : HFinite ((tilt G).Hand (DitherCodec.Draw Ω)) := finite_arr
  have hmCol : locTier.Mod (hnatToReal (hcard (tilt G).Col)) := tilt_col_mod G
  have hCol0 : 0 ≤ hnatToReal (hcard (tilt G).Col) := real_nat_nn _
  have _ : Testable ((tilt G).Hand Ω) := by
    refine test_of_bits (bits_arr hb) ?_
    rw [← real_le_iff, real_mul_nat, hlin]
    have z := scale_row (mod_mul mx hmCol) (mod_mul my hmCol) (real_nat_nn _) row (mul_nonneg nx hCol0)
    exact le_trans (le_of_eq (by ring)) z
  have _ : Testable ((tilt G).Key Ω) := by
    refine test_of_bits (bits_arr (bits_prod bits_bit hb)) ?_
    rw [← real_le_iff, real_mul_nat, real_add_nat, real_one_nat, hlin]
    have z := scale_row (mod_mul mx hmCol) (mod_mul (mod_add (mod_one _) my) hmCol) (real_nat_nn _) row (mul_nonneg nx hCol0)
    exact le_trans (le_of_eq (by ring)) z
  have _ : Testable ((tilt G).Hand (DitherCodec.Draw Ω)) := by
    refine test_of_bits (bits_arr (bits_prod (bits_prod bits_bit hb) hb)) ?_
    rw [← real_le_iff, real_mul_nat, real_add_nat, real_add_nat, real_one_nat, hlin]
    have m2 : locTier.Mod (1 + 1) := mod_add (mod_one locTier) (mod_one locTier)
    have z := scale_row (mod_mul (mod_mul m2 mx) hmCol)
      (mod_mul (mod_add (mod_one _) (mod_mul m2 my)) hmCol) (real_nat_nn _) row
      (mul_nonneg (mul_nonneg (by norm_num) nx) hCol0)
    exact le_trans (le_of_eq (by ring)) z
  have cMat : Cloudy (tilt G).Mat :=
    @cloudy_arr _ _ _ (tilt_col_mod G) (@cloudy_arr _ _ _ (tilt_row_mod G) cloudy_bit)
  have _ : Testable (tilt G).Mat := cMat.code.test
  exact pack.project (tilt G) big

private theorem hnat_le_mul_of_one_le (a : Hy ℕ) {b : Hy ℕ} (hb : 1 ≤ b) : a ≤ a * b := by
  rw [← real_le_iff, real_mul_nat]
  have h1 := real_le_iff.mpr hb; rw [real_one_nat] at h1
  exact le_mul_of_one_le_right (real_nat_nn a) h1

set_option maxHeartbeats 1600000 in
theorem live_scores_proof
    {G H : Scale} {κ : Sig G} {μ : Sig H}
    {C : HXSysGlobal G κ} {E : HXSysGlobal H μ}
    [EngineHxLaws C] [EngineHxLaws E]
    (hG : ledgerD ≤ G) (hGH : G ≤ H)
    {O : C.Obj}
    {I : Obj.{0}} [HFinite I] [Nonempty I]
    {m : Menu I}
    (p : R12EngineLift.XTR.Player.Prepared O m)
    {act : HPerm (Packet I) → HPerm (RollSpace p.R)}
    (hperf : Performs p.seats act) :
    ∃ (W : C.Obj) (X : Tok → RollSpace p.R → Flag W),
      R12EngineLift.XTR.Stack O W ∧ ¬ ledgerD.Tiny W.dim.val ∧
      Flag.LegalField X ∧ (∀ t i, (X t i).ZOn (-pathRad) pathRad) ∧
      R12EngineLift.XTR.Player.ScoredTokens E act m X := by
  have : PlayerDials.Deep G := ⟨hG⟩
  have : PlayerDials.Deep H := ⟨grow_changeBase hGH hG⟩
  have : HFinite p.R := p.finite
  have : HFinite Dot := dot_finite
  have : HFinite (Tape Dot p.R) := tape_finite
  have : Nonempty (Tape Dot p.R) := Reef.tape_inhabited Dot p.R
  have : HFinite Rain := rain_finite
  have : HFinite (Samples (Tape Dot p.R)) := finite_prod
  have : Nonempty (Samples (Tape Dot p.R)) := ⟨ipair (Classical.choice inferInstance) (Classical.choice instNonemptyRain)⟩
  have : HFinite TiltCol := finite_fin tiltCols
  have htc_ge1 : (1 : Hy ℕ) ≤ tiltCols := by
    have hb := qn_pos 509800000
    unfold tiltCols
    obtain ⟨s, fb, hfb⟩ := hy_single_germ (QN 509800000)
    rw [← hfb] at hb ⊢
    have hbp : ∀ᶠ k in base s, 0 < fb k := by
      rw [show (0 : Hy ℕ) = germ s (fun _ => (0 : ℕ)) from (germ_const _ _).symm] at hb
      exact (hyPred₂_iff (· < ·)).mp hb
    rw [show (1 : Hy ℕ) = germ s (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) (hyMap₂ (· + ·) _ _) (hyMap₂ (· + ·) _ (hyMap₂ (· * ·) _ _)))
    simp only [hyMap₂_germ, hyPred₂_iff]
    exact hbp.mono fun k hk => by nlinarith
  have : Nonempty TiltCol := by
    have h01 : (0 : Hy ℕ) < 1 := by
      rw [show (0 : Hy ℕ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm,
        show (1 : Hy ℕ) = germ Stage.first (fun _ => 1) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.zero_lt_one)
    obtain ⟨c0, _⟩ := hFin_of_lt (lt_of_lt_of_le h01 htc_ge1)
    exact ⟨c0⟩
  have : HFinite (Arr TiltCol (Samples (Tape Dot p.R))) := finite_arr
  have : Nonempty (Arr TiltCol (Samples (Tape Dot p.R))) :=
    ⟨iconst TiltCol (Classical.choice inferInstance)⟩
  have : HFinite (RollSpace p.R) := (weather p.row).1
  have : Testable (RollSpace p.R) := (weather p.row).2.1
  have : Nonempty (RollSpace p.R) :=
    ⟨iconst TiltCol (Classical.choice inferInstance)⟩
  have hbud := sample_budget p.row
  have hlt1 : hcard Dot * hcard p.R ≤ hcard Dot * hcard p.R + rainBits := by
    rw [← real_le_iff, real_add_nat]; exact le_add_of_nonneg_right (real_nat_nn _)
  have hlt2 : hcard Dot * hcard p.R + rainBits ≤ (hcard Dot * hcard p.R + rainBits) * tiltCols :=
    hnat_le_mul_of_one_le _ htc_ge1
  have hlt3 : (hcard Dot * hcard p.R + rainBits) * tiltCols ≤ (hcard Dot * hcard p.R + rainBits) * tiltCols * tiltCols :=
    hnat_le_mul_of_one_le _ htc_ge1
  have htest_tape : Testable (Tape Dot p.R) :=
    test_of_bits (tape_bits (I := Dot) (J := p.R)) (hlt1.trans (hlt2.trans (hlt3.trans hbud.2)))
  have : Testable (Tape Dot p.R) := htest_tape
  have hb_samp : hcard (Samples (Tape Dot p.R)) = SAM.powTwo (hcard Dot * hcard p.R + rainBits) :=
    bits_prod (tape_bits (I := Dot) (J := p.R)) rain_card
  have htest_samp : Testable (Samples (Tape Dot p.R)) :=
    test_of_bits hb_samp (hlt2.trans (hlt3.trans hbud.2))
  have : Testable (Samples (Tape Dot p.R)) := htest_samp
  have htest_mid : Testable (Arr TiltCol (Samples (Tape Dot p.R))) :=
    test_of_bits (by
      have h := bits_arr (I := TiltCol) hb_samp
      rwa [TiltCol, card_fin] at h) (hlt3.trans hbud.2)
  have : Testable (Arr TiltCol (Samples (Tape Dot p.R))) := htest_mid
  -- Stage 1: Farm located stock, seed raw deck, prove `Primed` & `Marked`:
  obtain ⟨z, hkey⟩ := LaunchCore.farm (pos := p.positive) p.located
  obtain ⟨d0, hd0_base, hd0_box⟩ := z.seed
  have hfirst0 : d0.First := z.primed hd0_base
  obtain ⟨act0, hact_eq, hmarked0⟩ := z.marked_of_performs hd0_base hkey p.scripts p.seats hperf
  -- Stage 1 Dither: `P1 : Projector (peak G) z.tray (tilt G)`
  have hbig1 : W1.Much (peak G).val (tilt G).B⁻¹.val z.tray.share.val := by
    rw [z.share, tilt_B]
    have hB_inv : (res G (Q 509800000))⁻¹ = res G (Q 509800000)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [← res_mul_of_mod (q_mod_deep (i := 509800000) (by omega)) (q_inv_mod_deep G 509800000),
        mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509800000)).ne', res_one G]
    have hS_inv : (countR G)⁻¹ = res G (Q 509400000)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      change res G (Q 509400000) * res G (Q 509400000)⁻¹ = 1
      rw [← res_mul_of_mod (q_mod_deep (i := 509400000) (by omega)) (q_inv_mod_deep G 509400000),
        mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000)).ne', res_one G]
    rw [hB_inv, hS_inv]
    -- `(Q 509800000)⁻¹ ≺[peak G] (Q 509400000)⁻¹` since `Q 509400000 * (Q 509800000)⁻¹ ≺[Q 509000000] 1`!
    have hratio : W1.Much (peak G).val (Q 509400000 * (Q 509800000)⁻¹) 1 := by
      have hm1 : W1.Much (Q 509400001) (Q 509400000 * (Q 509800000)⁻¹) 1 := by
        rw [mul_comm]
        exact much_mul_grow (q_inv_much_of_lt (i := 509400001) (j := 509800000) (by omega))
          (q_grow_of_le_PB (i := 509400000) (j := 509400001) (by omega))
      have hq509_peak : W1.Grow (Q 509000000) (peak G).val 1 :=
        grow_changeBase
          ((scaleOf_mod (W3.XTR.qBelow 509000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate _))
          (ErXtrClean.XTR.Lab.res_growth (polish_mod_deep G)).1
      exact much_change
        (grow_changeBase (q_grow_of_le_PB (i := 509000000) (j := 509400001) (by omega)) hq509_peak) hm1
    -- Directly compare `|(res (Q 509800000)⁻¹).val|` with `|(res (Q 509400000)⁻¹).val|`:
    have hS_ge : (2 * Q 509400000)⁻¹ ≤ (res G (Q 509400000)⁻¹).val := by
      have ht := res_approx (q_inv_mod_deep G 509400000)
      have hm := tiny_mul_mod ht (mod_mul (mod_two G) (q_mod_deep (i := 509400000) (by omega)))
      have hlt := ScaleExt.tiny_iff.mp hm 0; rw [pow_zero, inv_one] at hlt
      have hqp : (0 : Hy ℝ) < 2 * Q 509400000 := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000))
      rw [abs_mul, abs_of_pos hqp] at hlt
      have hsub : |(Q 509400000)⁻¹ - (res G (Q 509400000)⁻¹).val| ≤ (2 * Q 509400000)⁻¹ := by
        rw [← mul_le_mul_iff_right₀ hqp, mul_inv_cancel₀ hqp.ne', mul_comm]; exact hlt.le
      have hhalf : (Q 509400000 : Hy ℝ)⁻¹ - (2 * Q 509400000)⁻¹ = (2 * Q 509400000)⁻¹ := by
        rw [mul_inv]; ring
      linarith only [(abs_le.mp hsub).2, hhalf]
    have hB_le : |(res G (Q 509800000)⁻¹).val| ≤ 2 * (Q 509800000)⁻¹ := by
      have ht := res_approx (q_inv_mod_deep G 509800000)
      have hm := tiny_mul_mod ht (q_mod_deep (i := 509800000) (by omega))
      have hlt := ScaleExt.tiny_iff.mp hm 0; rw [pow_zero, inv_one] at hlt
      have hqp : (0 : Hy ℝ) < Q 509800000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509800000)
      rw [abs_mul, abs_of_pos hqp] at hlt
      have hsub : |(Q 509800000)⁻¹ - (res G (Q 509800000)⁻¹).val| ≤ (Q 509800000)⁻¹ := by
        rw [← mul_le_mul_iff_right₀ hqp, mul_inv_cancel₀ hqp.ne', mul_comm]; exact hlt.le
      have h2 := abs_sub_abs_le_abs_sub (res G (Q 509800000)⁻¹).val (Q 509800000)⁻¹
      rw [abs_sub_comm, abs_of_pos (inv_pos.mpr hqp)] at h2
      linarith only [h2, hsub]
    have hprod_m : W1.Much (peak G).val (4 * Q 509400000 * (Q 509800000)⁻¹) 1 := by
      have h4 : W1.Grow (peak G).val 4 1 := by
        rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num]
        exact grow_add (grow_add (grow_one _) (grow_one _)) (grow_add (grow_one _) (grow_one _))
      rw [mul_assoc]; rw [mul_comm 4]; exact much_mul_grow hratio h4
    intro ⟨k, hk⟩
    apply hprod_m; refine ⟨k, ?_⟩
    rw [abs_one]
    have hqp1 : (0 : Hy ℝ) < 2 * Q 509400000 := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000))
    have hqp2 : (0 : Hy ℝ) < Q 509800000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509800000)
    have hS_pos : 0 < (res G (Q 509400000)⁻¹).val := lt_of_lt_of_le (inv_pos.mpr hqp1) hS_ge
    rw [abs_of_pos hS_pos] at hk
    have hle1 : (2 * Q 509400000)⁻¹ ≤ max 2 |(peak G).val| ^ k * (2 * (Q 509800000)⁻¹) :=
      hS_ge.trans (hk.trans (mul_le_mul_of_nonneg_left hB_le (pow_nonneg (by positivity) k)))
    have hmul := mul_le_mul_of_nonneg_left hle1 hqp1.le
    rw [mul_inv_cancel₀ hqp1.ne'] at hmul
    rw [abs_of_pos (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000))) (inv_pos.mpr hqp2))]
    linarith only [hmul]
  obtain ⟨P1⟩ := screen_of_bits p.row hb_samp dot_mod (real_nat_nn _) rain_mod
    (by rw [real_add_nat, real_mul_nat]) z.packed hbig1
  have hsolid0 : Solid O p.W := ⟨p.stack, p.located.large⟩
  have hsolid1 : Solid O P1.screen.obj := hsolid0.project P1 hbig1
  -- Rewrite `(tilt G).Col = TiltCol` cleanly on `P1.lab`:
  have hCol_eq : (tilt G).Col = TiltCol := PlayerDials.tilt_col_eq G
  have htest_hand1 : Testable ((tilt G).Hand (Samples (Tape Dot p.R))) := by
    change Testable (Arr (tilt G).Col (Samples (Tape Dot p.R)))
    rw [hCol_eq]; exact htest_mid
  have : Testable ((tilt G).Hand (Samples (Tape Dot p.R))) := htest_hand1
  have hraw_nn : 0 ≤ rawRad := nat_z_nn _
  have hraw_mod : polish.Mod (hintToReal rawRad) := by
    unfold rawRad; rw [nat_z_real]; exact q_mod_of_le (hj := by omega) (by omega)
  obtain ⟨d1, hw1, hd1_box, hexp1⟩ := Deck.flash hd0_box hraw_nn hraw_mod P1.glass
  have hfirst1 : d1.First := hfirst0.cast P1.glass.toGlass hw1 hexp1
  obtain ⟨hev1, hac1⟩ := hmarked0.transfer P1 hw1
  -- Stage 2 (OUR ORIGINAL DP ENGINE — ZERO `Writes O`!!): `Deck.write`
  obtain ⟨d2, hd2_base, hd2_box, hd2_plays⟩ := Deck.write hd1_box
  have hfirst2 : d2.First := hfirst1.copy hd2_base
  have hsh12 (g : HPerm ((tilt G).Hand (Samples (Tape Dot p.R)))) : d1.Shadow d2 g g := by
    intro r r' s hr; rwa [hd2_base]
  have hev2 : d2.Even := hev1.send fun g => ⟨g, hsh12 g⟩
  have hac2 : d2.Accent p.seats m (fun q => everyPerm (tilt G).Col (act0 q)) :=
    hac1.send fun q _ => hsh12 _
  -- Stage 3: Variance band + 2nd Dither (`Play/Band` + `screen` + `Deck.dance`)
  obtain ⟨b⟩ := hfirst2.band hd2_plays
  have hbig2 : W1.Much (peak G).val (tilt G).B⁻¹.val b.slice.tray.share.val := by
    -- `b.thick : W1.Grow (dGoal G) b.slice.tray.share⁻¹ 1` while `(tilt G).B = Q 509800000 >> peak G = Q 509000000 >> dGoal G = Q 503500000`!
    have hsh_pos : (0 : Hy ℝ) < b.slice.tray.share.val := b.slice.tray.share_pos
    have hsh_inv_gr : W1.Grow (peak G).val b.slice.tray.share.val⁻¹ 1 := by
      have h1 := grow_changeBase (grow_peak_dGoal_S G) b.thick
      -- `b.slice.tray.share⁻¹.val` differs from `b.slice.tray.share.val⁻¹` by `G.Tiny`? Wait: check `b.slice.tray.share * b.slice.tray.share⁻¹ = 1`!
      have hprod1 : b.slice.tray.share * b.slice.tray.share⁻¹ = 1 := mul_inv_cancel₀ b.slice.tray.share_pos.ne'
      have hmod_inv : G.Mod b.slice.tray.share⁻¹.val := mod_mem b.slice.tray.share⁻¹.property
      have hmod_sh : G.Mod b.slice.tray.share.val := mod_mem b.slice.tray.share.property
      have h1_eq : res G (b.slice.tray.share.val * b.slice.tray.share⁻¹.val) = 1 := by
        rw [res_mul_of_mod hmod_sh hmod_inv, res_val, res_val, hprod1]
      have hht : G.Tiny (b.slice.tray.share.val * b.slice.tray.share⁻¹.val - (1 : G.R).val) := by
        have h := res_approx (mod_mul hmod_sh hmod_inv)
        rwa [h1_eq] at h
      have h1v := res_approx (mod_one G); rw [res_one G] at h1v
      have hdiff1 := tiny_add hht (tiny_neg h1v)
      have hring : (b.slice.tray.share.val * b.slice.tray.share⁻¹.val - (1 : G.R).val) + -(1 - (1 : G.R).val) =
          b.slice.tray.share.val * b.slice.tray.share⁻¹.val - 1 := by ring
      rw [hring] at hdiff1
      have hlt_half : |b.slice.tray.share.val * b.slice.tray.share⁻¹.val - 1| ≤ 1 / 2 := by
        have hlt := ScaleExt.tiny_iff.mp (tiny_mul_mod hdiff1 (mod_two G)) 0
        rw [pow_zero, inv_one, abs_mul, abs_of_pos (by norm_num : (0 : Hy ℝ) < 2)] at hlt
        linarith only [hlt]
      have hge_half : 1 / 2 ≤ b.slice.tray.share.val * b.slice.tray.share⁻¹.val := by
        linarith only [(abs_le.mp hlt_half).1]
      have hle_2 : b.slice.tray.share.val⁻¹ ≤ 2 * b.slice.tray.share⁻¹.val := by
        rw [inv_le_iff_one_le_mul₀' hsh_pos]; linarith only [hge_half]
      have h2_gr : W1.Grow (peak G).val 2 1 := by
        rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
      have h2 := grow_mul_one_L h2_gr h1
      exact grow_of_abs_le_L h2 (by
        have hinv_nn : 0 ≤ b.slice.tray.share⁻¹.val := inv_nonneg.mpr b.slice.tray.share_pos.le
        rw [abs_of_pos (inv_pos.mpr hsh_pos), abs_of_nonneg (mul_nonneg zero_le_two hinv_nn)]; exact hle_2)
    have hB_m : W1.Much (peak G).val (tilt G).B⁻¹.val 1 := by
      rw [tilt_B]
      have hB_inv : (res G (Q 509800000))⁻¹ = res G (Q 509800000)⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [← res_mul_of_mod (q_mod_deep (i := 509800000) (by omega)) (q_inv_mod_deep G 509800000),
          mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509800000)).ne', res_one G]
      rw [hB_inv]
      exact much_res_val_L (q_inv_mod_deep G 509800000)
        (much_peak_of_lt (G := G) (j := 509800000) (by decide))
    have hmul := much_mul_grow hB_m hsh_inv_gr
    intro ⟨k, hk⟩
    apply hmul; refine ⟨k, ?_⟩
    rw [abs_one, abs_mul, abs_of_pos (inv_pos.mpr hsh_pos)]
    rw [← mul_le_mul_iff_left₀ hsh_pos, one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hsh_pos.ne', mul_one]
    rwa [abs_of_pos hsh_pos] at hk
  have : HFinite (tilt G).Col := finite_fin _
  have hb_mid : hcard ((tilt G).Hand (Samples (Tape Dot p.R))) =
      SAM.powTwo ((hcard Dot * hcard p.R + rainBits) * hcard (tilt G).Col) :=
    bits_arr hb_samp
  obtain ⟨P2⟩ := screen_of_bits p.row hb_mid (mod_mul dot_mod (tilt_col_mod G))
    (mul_nonneg (real_nat_nn _) (real_nat_nn _)) (mod_mul rain_mod (tilt_col_mod G))
    (by rw [real_mul_nat, real_add_nat, real_mul_nat]; ring) b.slice.packed hbig2
  have hsolid2 : Solid O P2.screen.obj := hsolid1.project P2 hbig2
  have htest_hand2 : Testable ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R)))) := by
    change Testable (Arr (tilt G).Col (Arr (tilt G).Col (Samples (Tape Dot p.R))))
    rw [hCol_eq]; exact (weather p.row).2.1
  have : Testable ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R)))) := htest_hand2
  obtain ⟨d3, hd3_exp, hd3_box, hd3_plays, hd3_mir⟩ := Deck.dance hd2_plays hd2_box b.slice P2
  -- Identify `P2.lab` with `room (RollSpace p.R) P2.pos` via `hCol_eq : (tilt G).Col = TiltCol`!
  -- Generalize `(tilt G).Col`? Even cleaner: `P2.lab` is `room (Arr (tilt G).Col (Arr (tilt G).Col (Samples (Tape Dot p.R)))) P2.pos`!
  have hΩ_eq : (tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R))) = RollSpace p.R := by
    change Arr (tilt G).Col (Arr (tilt G).Col (Samples (Tape Dot p.R))) = Arr TiltCol (Arr TiltCol (Samples (Tape Dot p.R)))
    rw [hCol_eq]
  -- Transport `d3`, `hd3_*`, `P2.pos` along `hΩ_eq` using `Eq.rec` (or a single helper lemma)!
  -- Even simpler: prove `ScoredTokens` BEFORE rewriting `hΩ_eq`, then `subst`!
  have hres_at_hand :
      ∃ (X : Tok → (tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R))) → Flag P2.screen.obj),
        Flag.LegalField X ∧ (∀ t i, (X t i).ZOn (-pathRad) pathRad) ∧
        R12EngineLift.XTR.Player.ScoredTokens E
          (fun q => everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 q))) m X := by
    refine ⟨fun t i => d3.tok t i, legalField_of_deck d3, fun t i => hd3_box t i, ?_⟩
    intro V Y U posV ly by' lu bu k hsteps hsums
    let c := Cable.ofLadder (Ω := (tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R))))
      (posW := P2.positive) (posV := posV) k
    let Yray : Tok → (room ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R)))) posV).Ray :=
      fun t => ⟨fun w => Y t w, fun Q u => ly Q (fun _ => t) (ieval u) (internalConst Q.obj t) (internal_eval u)⟩
    have hY_wire (t : Tok) : c.Wire (d3.tok t) (Yray t) :=
      ⟨⟨pathRad, nat_z_nn _,
          by unfold pathRad; rw [nat_z_real]; exact q_grow_peak (G := G) (i := 507300000) (by decide),
          fun w => hd3_box t w⟩,
        ⟨maxRad, nat_z_nn _,
          by unfold maxRad; rw [nat_z_real]; exact q_grow_peak (G := H) (i := 507400000) (by decide),
          fun w => by' t w⟩,
        fun i w => hsteps t w (hintToReal i)⟩
    obtain ⟨e, he_tok, hwed⟩ := Deck.send (c := c) (deck_of_legalField ly) hY_wire
    have he_exp : d3.Expense e (Q 0) := wed_expense_sums hwed fun t u => by
      let Uray : (room ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R)))) posV).Ray :=
        ⟨fun w => U (zip t u) w, fun Q v => lu Q (fun _ => zip t u) (ieval v) (internalConst Q.obj (zip t u)) (internal_eval v)⟩
      refine ⟨Uray, (d3.duo t).fst.add (d3.duo u).fst, ?_, fun i w => ?_⟩
      · exact ⟨maxRad, nat_z_nn _,
          by unfold maxRad; rw [nat_z_real]; exact q_grow_peak (G := H) (i := 507400000) (by decide),
          fun w => bu (zip t u) w⟩
      · obtain ⟨S, hadds, hstepS⟩ := hsums t u w
        exact flagAdd_step_ray (X := d3.tok t) (Y := d3.tok u) (U := Uray) hadds hstepS (hintToReal i)
    have he_plays : e.Plays := hwed.plays hd3_plays
    have hslice_exp : (Deck.slice b.slice).Expense e (Q 0 * 1) := hd3_exp.trans he_exp
    have hlate : e.Late b.fuel :=
      hfirst2.late hd2_plays hev2 b hslice_exp
        (by rw [mul_one]; exact q_mod_of_le (i := 0) (j := 503000000) (hj := by decide) (by decide)) he_plays
    -- Transfer `Even` → `Free` and `Accent` from `d2` → `d3` → `e`:
    have hsh3e (g : HPerm ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R))))) : d3.Shadow e g g :=
      fun r r' s hr =>
        ((hwed.duo (ipair (readName r') s)).eq (ladder_wire_pull (hwed (ipair (readName r) s)) g) hr.symm).symm
    have hsh2e (g : HPerm ((tilt G).Hand (Samples (Tape Dot p.R)))) (hg : d2.Rest g) :
        d2.Shadow e g (everyPerm (tilt G).Col g) :=
      fun r r' s hr => hsh3e _ r r' s (hd3_mir g (hg.raw hd2_plays) _ _ hr)
    have he_free : e.Free := hev2.release fun g hg => ⟨everyPerm (tilt G).Col g, hsh2e g hg⟩
    have he_acc : e.Accent p.seats m (fun q => everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 q))) :=
      hac2.send fun q hq => hsh2e _ hq
    -- Construct internal `a : Arr (Temp I) Tok` and `c0 = (jump b.fuel * cool).val`:
    have ha_int : IsInternal (A := Temp I) (B := Tok)
        (fun v => ipair (pathName live (linear (stamp p.seats (quant v))) N) plus) :=
      StackOps.internal_ipair
        (internal_pathName_arg (internalConst (Temp I) live)
          (internalComp internal_linear (internalComp (internal_stamp p.seats) (internal_quant I)))
          (internalConst (Temp I) (B := fixed ℕ) N))
        (internalConst (Temp I) plus)
    obtain ⟨a, ha⟩ := ha_int
    refine ⟨a, (jump b.fuel * cool).val, jump_cool_pos b.fuel, jump_cool_le_one b.fuel, ?_⟩
    have hcut_eq (v : Temp I) (w : (tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R)))) (t : Hy ℝ) :
        (field e p.seats b.fuel v w).cut t = R12EngineLift.XTR.Player.fieldCut Y a (jump b.fuel * cool).val v w t :=
      fieldCut_eq e p.seats b.fuel (fun t w => by rw [he_tok]) a (fun v => (congrFun ha v).symm) v w t
    have hD_eq : R12EngineLift.XTR.Player.fieldCut Y a (jump b.fuel * cool).val = fun v w => (field e p.seats b.fuel v w).cut :=
      funext fun v => funext fun w => funext fun t => (hcut_eq v w t).symm
    rw [hD_eq]
    have hacc_H : W1.Grow (aim H).val accuracy.v 1 := grow_aim_acc_S H
    have htail_eq (u1 u2 : Temp I) (a0 : Hy ℝ) :
        (field e p.seats b.fuel u1).tail2 (field e p.seats b.fuel u2) (res H a0) =
        ErXtrClean.ravg (R12EngineLift.XTR.Player.cutTail (fun v w => ((field e p.seats b.fuel v).val w).cut) u1 u2 a0) / V.dim := by
      unfold Ray.tail2 Lab.mean; rw [room_mass posV]; rfl
    have hmove_eq (p' : HPerm ((tilt G).Hand ((tilt G).Hand (Samples (Tape Dot p.R))))) (u1 u2 : Temp I) :
        ((field e p.seats b.fuel u1).pull p').d2 (field e p.seats b.fuel u2) =
        ErXtrClean.ravg (R12EngineLift.XTR.Player.cutMove (fun v w => ((field e p.seats b.fuel v).val w).cut) p' u1 u2) / V.dim := by
      unfold Ray.d2 Lab.mean; rw [room_mass posV]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v w a0 mv mw ma
      refine ⟨ray_tail2_cutTail_legal (field e p.seats b.fuel) v w a0, ?_⟩
      have hlf := late_field (e := p.seats) hlate he_free mv mw ma
      rw [htail_eq] at hlf
      exact hlf
    · intro v _ g
      have hrot : W1.Much (aim H).val
          (ErXtrClean.ravg (R12EngineLift.XTR.Player.cutMove (fun v0 w0 => ((field e p.seats b.fuel v0).val w0).cut)
            (everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 (sew g)))) (spin g v) v) / V.dim).val 1 := by
        rw [← hmove_eq]
        exact (late_rotates hlate p.seats g _ (he_acc.rotate g) v).mono (grow_peak_aim_S H)
      refine ⟨ray_move_approx_legal (field e p.seats b.fuel) _ (spin g v) v, ?_⟩
      exact much_change hacc_H hrot
    · intro s g hm hpres
      have hkp : W1.Much (aim H).val
          (ErXtrClean.ravg (R12EngineLift.XTR.Player.cutMove (fun v0 w0 => ((field e p.seats b.fuel v0).val w0).cut)
            (everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 g))) (indicator s 1) (indicator s 1)) / V.dim).val 1 := by
        rw [← hmove_eq]
        have h1 := late_keeps hlate p.seats _ s plus (he_acc.plus g hm s hpres)
        rwa [sign_plus] at h1
      refine ⟨ray_move_approx_legal (field e p.seats b.fuel) _ (indicator s 1) (indicator s 1), ?_⟩
      exact much_change hacc_H hkp
    · intro s g hm hpres
      have hkp : W1.Much (aim H).val
          (ErXtrClean.ravg (R12EngineLift.XTR.Player.cutMove (fun v0 w0 => ((field e p.seats b.fuel v0).val w0).cut)
            (everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 g))) (indicator s (-1)) (indicator s (-1))) / V.dim).val 1 := by
        rw [← hmove_eq]
        have h1 := late_keeps hlate p.seats _ s minus (he_acc.minus g hm s hpres)
        rwa [sign_minus] at h1
      refine ⟨ray_move_approx_legal (field e p.seats b.fuel) _ (indicator s (-1)) (indicator s (-1)), ?_⟩
      exact much_change hacc_H hkp
  -- Cast `hres_at_hand` along `hCol_eq : (tilt G).Col = TiltCol` using `hact_eq`!
  have hact_subst : ∀ q, act q = everyPerm TiltCol (everyPerm TiltCol (act0 q)) := hact_eq
  -- Use `Eq.ndrec` cleanly by generalizing `TiltCol` to `Col`:
  have htransfer :
      ∀ (Col : Obj.{0}) (hC : (tilt G).Col = Col)
        (act' : HPerm (Packet I) → HPerm (Arr Col (Arr Col (Samples (Tape Dot p.R)))))
        (hact' : ∀ q, act' q = everyPerm Col (everyPerm Col (act0 q))),
        ∃ (X : Tok → Arr Col (Arr Col (Samples (Tape Dot p.R))) → Flag P2.screen.obj),
          Flag.LegalField X ∧ (∀ t i, (X t i).ZOn (-pathRad) pathRad) ∧
          R12EngineLift.XTR.Player.ScoredTokens E act' m X := by
    intro Col hC act' hact'
    subst hC
    have heq_act : act' = fun q => everyPerm (tilt G).Col (everyPerm (tilt G).Col (act0 q)) := funext hact'
    rw [heq_act]
    exact hres_at_hand
  obtain ⟨X, hX_leg, hX_box, hX_sc⟩ := htransfer TiltCol hCol_eq act hact_subst
  exact ⟨P2.screen.obj, X, hsolid2.stack, hsolid2.mass, hX_leg, hX_box, hX_sc⟩

end FinalAssembly

end PlayCltScores
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
