import Conjectures.Bsd.S1P751XtrLiveScores.M07dPlayBand
import Conjectures.Bsd.S1P751XtrLiveScores.M08c2LaunchTrack
import Conjectures.Bsd.S1P751XtrLiveScores.M09aPlayTaylor

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Launch/Pack, Play/Seat + Launch/Keys, Play/Round, Play/Line, and Play/Linear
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
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore LaunchWind PlayTaylor
open scoped Classical

namespace LaunchPack

/-! ## 1. `Launch/Pack`: `readSign`, `call`, `seed`, `horn_near`, `primed` -/

section PackHelpers

private theorem oppSet_oppSet {U : Obj.{0}} [HFinite U] [Nonempty U] (r : HFinset U) :
    oppSet (oppSet r) = r := by
  apply hfinset_ext (Classical.choice ‹Nonempty U›); intro u
  rw [mem_oppSet_iff, mem_oppSet_iff, not_not]

private theorem internal_oppSet_reads :
    IsInternal (A := Reads) (B := Reads) oppSet := by
  have : HFinite Pairing := finite_prod
  obtain ⟨j, α, hU⟩ := obj_single_tok Pairing
  let u : Arr Reads Reads :=
    pack (arrTok (finsetTok hU) (finsetTok hU))
      (fun k (s : Finset (α k)) =>
        if h : Finite (α k) then (letI := h; ((s : Set (α k))ᶜ).toFinite.toFinset) else ∅)
  have hu_pay : payload u = pay j (fun k (s : Finset (α k)) =>
      if h : Finite (α k) then (letI := h; ((s : Set (α k))ᶜ).toFinite.toFinset) else ∅) :=
    payPack _ _
  refine ⟨u, funext fun s => ?_⟩
  apply hfinset_ext (ipair live (Classical.choice nonempty_bank)); intro x
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload s).trans (finsetTok hU))
  obtain ⟨q, x0s, hx0s⟩ := exists_pay ((tok_payload x).trans (atStage hU r))
  have hev := evalPay (finsetTok (atStage hU r)) (payAt hu_pay r) hxs.symm
  rw [mem_oppSet_iff, memPay hx0s.symm (payAt hev q), memPay hx0s.symm (payAt hxs.symm q)]
  have hfin := (finiteAt (atStage (atStage hU r) q)).mp (finite_prod (I := Bit) (J := Bank)).out
  constructor
  · intro hnot
    have hnot_ev : ∀ᶠ k in base q.stage, x0s k ∉ xs (q k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (x0s k ∈ xs (q k)))).resolve_left hnot
    filter_upwards [hfin, hnot_ev] with k hfk hnk
    rw [dite_eq_left hfk, Set.Finite.mem_toFinset]
    exact hnk
  · intro hm1 hm2
    obtain ⟨k, hfk, hk1, hk2⟩ := (hfin.and (hm1.and hm2)).exists
    rw [dite_eq_left hfk, Set.Finite.mem_toFinset] at hk1
    exact hk1 hk2

def readSign (s : Bit) (r : Reads) : Reads :=
  if s = plus then r else oppSet r

theorem internal_readSign :
    IsInternal (A := ProdObj Bit Reads) (B := Reads) (fun p => readSign (ifst p) (isnd p)) := by
  have : HFinite Pairing := finite_prod
  have hpred := internal_pred_eq (StackOps.internal_ifst Bit Reads) (internalConst (ProdObj Bit Reads) plus)
  have h1 : IsInternal (A := ProdObj Bit Reads) (B := Reads) (fun p => isnd p) :=
    StackOps.internal_isnd Bit Reads
  have h2 : IsInternal (A := ProdObj Bit Reads) (B := Reads) (fun p => oppSet (isnd p)) :=
    internalComp internal_oppSet_reads h1
  obtain ⟨u, hu⟩ := internal_ite_pred (J := Reads) hpred h1 h2
  refine ⟨u, funext fun p => ?_⟩
  rw [← congrFun hu p]
  unfold readSign
  by_cases h : ifst p = plus <;> simp [h]

@[simp] theorem readSign_plus (r : Reads) : readSign plus r = r := by
  unfold readSign; exact ite_eq_left rfl

@[simp] theorem readSign_minus (r : Reads) : readSign minus r = oppSet r := by
  unfold readSign; exact ite_eq_right signs_ne

theorem readSign_rev (s : Bit) (r : Reads) : readSign (rev s) r = oppSet (readSign s r) := by
  have : HFinite Pairing := finite_prod
  have : Nonempty Pairing := ⟨ipair live (Classical.choice nonempty_bank)⟩
  rcases signs s with rfl | rfl
  · rw [rev_plus, readSign_minus, readSign_plus]
  · rw [rev_minus, readSign_plus, readSign_minus, oppSet_oppSet]

abbrev fade : Hy ℝ := Q 506000002

private theorem shadow_real (x u b k c : Hy ℝ) (hb : 0 ≤ b) (g : b ≤ c) (m : |x - u| ≤ k) :
    (x - min c (max u (-c))) ^ 2 ≤ max (x - b) 0 ^ 2 + max (-b - x) 0 ^ 2 + k ^ 2 := by
  have hk : 0 ≤ k := (abs_nonneg (x - u)).trans m
  have hm := abs_le.mp m
  rcases le_total x c with hxc | hxc
  · rcases le_total (-c) x with hcx | hcx
    · have hclamp : |x - min c (max u (-c))| ≤ k := by
        rw [abs_le]
        constructor
        · have hle : min c (max u (-c)) ≤ x + k := by
            rcases le_total u (-c) with hu1 | hu1
            · rw [max_eq_right hu1]; exact (min_le_right _ _).trans (by linarith only [hcx, hk])
            · rw [max_eq_left hu1]; exact (min_le_right _ _).trans (by linarith only [hm.1])
          linarith only [hle]
        · have hge : x - k ≤ min c (max u (-c)) :=
            le_min (by linarith only [hxc, hk]) (le_trans (by linarith only [hm.2]) (le_max_left _ _))
          linarith only [hge]
      have hsq : (x - min c (max u (-c))) ^ 2 ≤ k ^ 2 := by
        rw [← sq_abs (x - min c (max u (-c)))]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hk]; exact hclamp)
      nlinarith only [hsq, sq_nonneg (max (x - b) 0), sq_nonneg (max (-b - x) 0)]
    · have h_lo : -c ≤ min c (max u (-c)) :=
        le_min (by linarith only [hb, g]) (le_max_right _ _)
      have h_hi : min c (max u (-c)) ≤ max (-c) (x + k) :=
        (min_le_right _ _).trans (max_le (le_trans (by linarith only [hm.1]) (le_max_right _ _)) (le_max_left _ _))
      rcases le_total (x + k) (-c) with hxk | hxk
      · rw [max_eq_left hxk] at h_hi
        rw [le_antisymm h_hi h_lo]
        have h1 : 0 ≤ -c - x := by linarith only [hcx]
        have h2 : -c - x ≤ max (-b - x) 0 := (by linarith only [g] : -c - x ≤ -b - x).trans (le_max_left _ _)
        have hsq : (x - -c) ^ 2 ≤ max (-b - x) 0 ^ 2 := by
          have : (x - -c) ^ 2 = (-c - x) ^ 2 := by ring
          rw [this]; nlinarith only [h1, h2]
        nlinarith only [hsq, sq_nonneg (max (x - b) 0), sq_nonneg k]
      · rw [max_eq_right hxk] at h_hi
        have h1 : -k ≤ x - min c (max u (-c)) := by linarith only [h_hi]
        have h2 : x - min c (max u (-c)) ≤ 0 := by linarith only [h_lo, hcx]
        have hsq : (x - min c (max u (-c))) ^ 2 ≤ k ^ 2 := by nlinarith only [h1, h2, hk]
        nlinarith only [hsq, sq_nonneg (max (x - b) 0), sq_nonneg (max (-b - x) 0)]
  · have h_hi : min c (max u (-c)) ≤ c := min_le_left _ _
    have h_lo : min c (x - k) ≤ min c (max u (-c)) :=
      min_le_min le_rfl (le_trans (by linarith only [hm.2]) (le_max_left _ _))
    rcases le_total c (x - k) with hxk | hxk
    · rw [min_eq_left hxk] at h_lo
      rw [le_antisymm h_hi h_lo]
      have h1 : 0 ≤ x - c := by linarith only [hxc]
      have h2 : x - c ≤ max (x - b) 0 := (by linarith only [g] : x - c ≤ x - b).trans (le_max_left _ _)
      have hsq : (x - c) ^ 2 ≤ max (x - b) 0 ^ 2 := by nlinarith only [h1, h2]
      nlinarith only [hsq, sq_nonneg (max (-b - x) 0), sq_nonneg k]
    · rw [min_eq_right hxk] at h_lo
      have h1 : 0 ≤ x - min c (max u (-c)) := by linarith only [h_hi, hxc]
      have h2 : x - min c (max u (-c)) ≤ k := by linarith only [h_lo]
      have hsq : (x - min c (max u (-c))) ^ 2 ≤ k ^ 2 := by nlinarith only [h1, h2, hk]
      nlinarith only [hsq, sq_nonneg (max (x - b) 0), sq_nonneg (max (-b - x) 0)]

private theorem shadow (x : Hy ℝ) (j : Hy ℕ) :
    (x - K⁻¹ * Notch.chop (hintToReal (Notch.hfloor (K * (x + jog j))))) ^ 2 ≤
      max (x - fade) 0 ^ 2 + max (-fade - x) 0 ^ 2 + K⁻¹ ^ 2 := by
  let u := K⁻¹ * hintToReal (Notch.hfloor (K * (x + jog j)))
  have d := Notch.pos (K * (x + jog j))
  have k : 0 < K := K_pos
  have p : u ≤ x + jog j := by unfold u; rw [inv_mul_le_iff₀ k]; exact d.1
  have q : x + jog j ≤ u + K⁻¹ := by
    rw [show K⁻¹ = K⁻¹ * 1 by ring]; unfold u
    rw [← mul_add, le_inv_mul_iff₀ k]; exact d.2.le
  unfold Notch.chop
  rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr k.le), mul_max_of_nonneg _ _ (inv_nonneg.mpr k.le), mul_neg]
  have g : fade ≤ K⁻¹ * hintToReal rawRad := by
    rw [rawRad, nat_z_real, le_inv_mul_iff₀ k]
    have hm : (W3.XTR.qScale 507000001 (by omega)).Mod (K * fade) :=
      mod_mul (q_mod (by omega)) (q_mod (by omega))
    exact (le_abs_self _).trans (q_bound (i := 507000001) (j := 507100000) (hi := by omega) (by omega) hm)
  have m : |x - u| ≤ K⁻¹ := by
    have hj := jog_range j
    rw [abs_le]; constructor <;> linarith only [p, q, hj.1, hj.2]
  have hfade_nn : 0 ≤ fade := le_trans (by norm_num) (q_ge_two 506000002)
  exact shadow_real x u fade K⁻¹ (K⁻¹ * hintToReal rawRad) hfade_nn g m

theorem reads_one (u : Pairing) : hnatToReal (HFinset.card (oneSet u)) = 1 := by
  unfold oneSet; dsimp only
  let a := obj_single_tok Pairing
  let t := exists_pay ((tok_payload u).trans a.choose_spec.choose_spec)
  have htok := atStage a.choose_spec.choose_spec t.choose
  have hp := payPack (finsetTok htok) (fun k => ({t.choose_spec.choose k} : Finset _))
  rw [cardPay htok hp]
  simp only [Finset.card_singleton, hnatToReal, hyMap_germ, Nat.cast_one]
  exact germ_const _ _

theorem rect_markMore (r : Reads) (u : Pairing) (h : ¬ HFinset.mem u r) :
    Rect r (markMore r u) (oneSet u) (emptySet Pairing) := by
  intro i
  rw [mem_markMore, mem_oneSet_iff]
  have hem : ¬ HFinset.mem i (emptySet Pairing) := mem_emptySet i
  by_cases hi : i = u
  · subst hi; right; exact ⟨by simp [h, hem], by simp⟩
  · left; exact ⟨by simp [hi], by simp [hi, hem]⟩

private theorem peel_le_excess {x a b : Hy ℝ} (hab : a ≤ b / 2) :
    peel b x ^ 2 ≤ max (x - a) 0 ^ 2 + max (-a - x) 0 ^ 2 := by
  unfold peel
  have hba : a ≤ |b| / 2 := hab.trans (div_le_div_of_nonneg_right (le_abs_self b) zero_le_two)
  rcases le_total (|b| / 2) x with h1 | h1
  · have hpos : 0 ≤ x - |b| / 2 := by linarith only [h1]
    have hneg : 0 ≤ x + |b| / 2 := by linarith only [h1, abs_nonneg b]
    rw [max_eq_right hpos, min_eq_left hneg, add_zero]
    have hle : x - |b| / 2 ≤ max (x - a) 0 := (by linarith only [hba] : x - |b| / 2 ≤ x - a).trans (le_max_left _ _)
    nlinarith only [hpos, hle, sq_nonneg (max (-a - x) 0)]
  · rcases le_total x (-(|b| / 2)) with h2 | h2
    · have hpos : x - |b| / 2 ≤ 0 := by linarith only [h2, abs_nonneg b]
      have hneg : x + |b| / 2 ≤ 0 := by linarith only [h2]
      rw [max_eq_left hpos, min_eq_right hneg, zero_add]
      have hnn : 0 ≤ -(x + |b| / 2) := by linarith only [hneg]
      have hle : -(x + |b| / 2) ≤ max (-a - x) 0 := (by linarith only [hba] : -(x + |b| / 2) ≤ -a - x).trans (le_max_left _ _)
      have hsq : (x + |b| / 2) ^ 2 = (-(x + |b| / 2)) ^ 2 := by ring
      rw [hsq]; nlinarith only [hnn, hle, sq_nonneg (max (x - a) 0)]
    · rw [max_eq_left (by linarith only [h1]), min_eq_left (by linarith only [h2]), add_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem mod_max_zero {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    G.Mod (max x 0) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]; exact mod_zero G
  · rw [max_eq_left h]; exact mx

private theorem res_max_zero {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    res G (max x 0) = max (res G x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, res_zero, max_eq_right (by rw [← res_zero G]; exact res_mono mx (mod_zero G) h)]
  · rw [max_eq_left h, max_eq_left (by rw [← res_zero G]; exact res_mono (mod_zero G) mx h)]

private theorem flagTail_sq_approx_LP {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) (a : G.R) :
    ∃ u, Approx (I := F.index) (fun i => max (x.res i + a - y.res i) 0 ^ 2 * F.mass i) u := by
  let hsh := GradeOps.codeSup (x.shift a.val (mod_mem a.property)) y
  obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx y y))
    (approx_mul 2 (frame_code_pair_approx hsh y))
  refine ⟨u, fun i => ?_⟩
  have h1 : hsh.res i - y.res i = max (x.res i + a - y.res i) 0 := by
    change res G (max (x.val i + a.val) (y.val i)) - res G (y.val i) = max (res G (x.val i) + a - res G (y.val i)) 0
    have ha : res G (x.val i + a.val) = res G (x.val i) + a :=
      (res_add_of_mod (x.mod i) (mod_mem a.property)).trans (congrArg (res G (x.val i) + ·) (res_val a))
    rcases le_total (x.val i + a.val) (y.val i) with h | h
    · rw [max_eq_right h, sub_self, max_eq_right]
      have h2 : res G (x.val i + a.val) ≤ res G (y.val i) := res_mono (mod_add (x.mod i) (mod_mem a.property)) (y.mod i) h
      rw [ha] at h2; linarith
    · rw [max_eq_left h, ha, max_eq_left]
      have h2 : res G (y.val i) ≤ res G (x.val i + a.val) := res_mono (y.mod i) (mod_add (x.mod i) (mod_mem a.property)) h
      rw [ha] at h2; linarith
  have heq : max (x.res i + a - y.res i) 0 ^ 2 * F.mass i =
      hsh.res i * hsh.res i * F.mass i + y.res i * y.res i * F.mass i - 2 * (hsh.res i * y.res i * F.mass i) := by
    rw [← h1]; ring
  dsimp only; rw [heq]; exact hu i

end PackHelpers
end LaunchPack

namespace LaunchCore.Stock
open LaunchPack
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

def call (r : Reads) (s : Bit) : z.tray.lab.Ray := z.horn (readSign s r) s

theorem legal_call :
    LegalRayFam (E := z.tray.lab) (I := ProdObj Reads Bit) (fun p => z.call (ifst p) (isnd p)) := by
  have heq : (fun p : ProdObj Reads Bit => z.call (ifst p) (isnd p)) =
      fun p => z.horn (ifst (ipair (readSign (isnd p) (ifst p)) (isnd p)))
        (isnd (ipair (readSign (isnd p) (ifst p)) (isnd p))) :=
    funext fun p => by unfold call; rw [ifst_ipair, isnd_ipair]
  rw [heq]
  have hread : IsInternal (A := ProdObj Reads Bit) (B := Reads) (fun p => readSign (isnd p) (ifst p)) := by
    have h0 := internalComp internal_readSign
      (StackOps.internal_ipair (StackOps.internal_isnd Reads Bit) (StackOps.internal_ifst Reads Bit))
    have hfun : (fun p : ProdObj Reads Bit => readSign (ifst (ipair (isnd p) (ifst p))) (isnd (ipair (isnd p) (ifst p)))) =
        fun p => readSign (isnd p) (ifst p) :=
      funext fun p => by rw [ifst_ipair, isnd_ipair]
    rwa [hfun] at h0
  exact z.legal_horn.comp (StackOps.internal_ipair hread (StackOps.internal_isnd Reads Bit))

theorem seed : ∃ d : Deck z.tray.lab, d.base = z.call ∧ d.Box rawRad := by
  refine Deck.seed z.hornBay z.call z.legal_call (fun r s => z.tune_box _ _) fun r s => ?_
  unfold call; rw [readSign_rev]
  exact ⟨z.horn_beam _ _, z.tune_whole _ _, z.tune_whole _ _⟩

private theorem res_shadow {G : Scale} [PlayerDials.Deep G]
    (x y : Hy ℝ) (mx : G.Mod x) (my : G.Mod y) (j : Hy ℕ)
    (hy : y = K⁻¹ * Notch.chop (hintToReal (Notch.hfloor (K * (x + jog j))))) :
    (res G x - res G y) ^ 2 ≤
      max (res G x + -res G fade) 0 ^ 2 + max (-res G fade - res G x) 0 ^ 2 + res G K⁻¹ ^ 2 := by
  have hmf : G.Mod fade := q_mod_deep (by omega)
  have hmk : G.Mod K⁻¹ := q_inv_mod_deep G 507000000
  have hpt : (x - y) ^ 2 ≤ max (x - fade) 0 ^ 2 + max (-fade - x) 0 ^ 2 + K⁻¹ ^ 2 := by
    rw [hy]; exact shadow x j
  have hm_lhs : G.Mod ((x - y) ^ 2) := mod_pow2 (mod_sub mx my)
  have hm_rhs1 : G.Mod (max (x - fade) 0 ^ 2) := mod_pow2 (mod_max_zero (mod_sub mx hmf))
  have hm_rhs2 : G.Mod (max (-fade - x) 0 ^ 2) := mod_pow2 (mod_max_zero (mod_sub (mod_neg hmf) mx))
  have hm_rhs : G.Mod (max (x - fade) 0 ^ 2 + max (-fade - x) 0 ^ 2 + K⁻¹ ^ 2) :=
    mod_add (mod_add hm_rhs1 hm_rhs2) (mod_pow2 hmk)
  have hres := res_mono hm_lhs hm_rhs hpt
  rw [res_pow2_of_mod (mod_sub mx my), res_sub_of_mod mx my] at hres
  rw [res_add_of_mod (mod_add hm_rhs1 hm_rhs2) (mod_pow2 hmk),
    res_add_of_mod hm_rhs1 hm_rhs2, res_pow2_of_mod hmk] at hres
  have hr1 : res G (max (x - fade) 0 ^ 2) = max (res G x + -res G fade) 0 ^ 2 := by
    rw [res_pow2_of_mod (mod_max_zero (mod_sub mx hmf)), res_max_zero (mod_sub mx hmf),
      res_sub_of_mod mx hmf, sub_eq_add_neg]
  have hr2 : res G (max (-fade - x) 0 ^ 2) = max (-res G fade - res G x) 0 ^ 2 := by
    rw [res_pow2_of_mod (mod_max_zero (mod_sub (mod_neg hmf) mx)),
      res_max_zero (mod_sub (mod_neg hmf) mx), res_sub_of_mod (mod_neg hmf) mx, res_neg_of_mod hmf]
  rwa [hr1, hr2] at hres

private theorem horn_near_le (r : Reads) :
    (z.cast r).d2 (cool.on (z.horn r plus)) ≤ smoke (z.cast r) fade + (res G K⁻¹) ^ 2 := by
  unfold Ray.d2 smoke
  have hconst : (res G K⁻¹) ^ 2 = z.tray.lab.mean (fun w => (res G K⁻¹) ^ 2 * (z.tray.lab.V w).dim) :=
    (z.tray.lab.mean_const_dim _).symm
  rw [hconst, ← z.tray.lab.mean_add (ray_excess_approx (z.cast r) (res G fade))
    (approx_mul _ z.tray.lab.dim_approx)]
  refine z.tray.lab.mean_mono (z.tray.lab.ray_d2_approx _ _)
    (approx_add (ray_excess_approx _ _) (approx_mul _ z.tray.lab.dim_approx)) fun w => ?_
  let L := (z.cast r) w
  obtain ⟨Fr, cL⟩ := FrameMetric.frame_one L
  let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
  have heq_step : ((z.cast r + z.stepRay plus) w) = flagShift L (offset G plus (level w) (notch w)) (offset_m G _ _ _) := by
    change flagAdd L (flagShift (flagZero _) (offset G plus (level w) (notch w)) (offset_m G _ _ _)) = _
    exact flag_add_shift L _ _
  have heq_horn : (z.horn r plus) w =
      flagRescore (flagShift L (offset G plus (level w) (notch w)) (offset_m G _ _ _))
        (Notch.dial G plus).run (Notch.dial G plus).mono
        (fun hm => (Notch.dial G plus).mod hm) (Notch.dial G plus).internal := by
    unfold Stock.horn Stock.tune Ray.bend; dsimp only
    change flagRescore ((z.cast r + z.stepRay plus) w) (Notch.dial G plus).run (Notch.dial G plus).mono
      (fun hm => (Notch.dial G plus).mod hm) (Notch.dial G plus).internal = _
    rw [heq_step]
  have heq_cool : (cool.on (z.horn r plus)) w =
      flagRescore (flagRescore (flagShift L (offset G plus (level w) (notch w)) (offset_m G _ _ _))
        (Notch.dial G plus).run (Notch.dial G plus).mono
        (fun hm => (Notch.dial G plus).mod hm) (Notch.dial G plus).internal)
        (cool.curve G).run (cool.curve G).mono
        (fun hm => (cool.curve G).mod hm) (cool.curve G).internal := by
    unfold Gain.on Ray.bend; dsimp only; rw [heq_horn]
  let cS := FrameMetric.codeShift cL (offset G plus (level w) (notch w)) (offset_m G _ _ _)
  let cH := FrameMetric.codeRescore cS (Notch.dial G plus).run (Notch.dial G plus).mono
      (fun hm => (Notch.dial G plus).mod hm) (Notch.dial G plus).internal
  let cC := FrameMetric.codeRescore cH (cool.curve G).run (cool.curve G).mono
      (fun hm => (cool.curve G).mod hm) (cool.curve G).internal
  have hR1_app := flagTail_sq_approx_LP cL c0 (-res G fade)
  have hR2_app := flagTail_sq_approx_LP c0 cL (-res G fade)
  have h0z (i : Fr.index) : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
  change L.d ((cool.on (z.horn r plus)) w) ^ 2 ≤
    L.excess (flagZero (z.tray.lab.V w)) (res G fade) + res G K⁻¹ ^ 2 * (z.tray.lab.V w).dim
  rw [heq_cool, flag_d_sq_pair, FrameMetric.flag_d_sq_code cL cC]
  unfold R12EngineLift.Flag.excess
  rw [GradeOps.flagTail_sq_code cL c0 (-res G fade), GradeOps.flagTail_sq_code c0 cL (-res G fade),
    ← Fr.sum_mass, ← hsum_mul_left Fr.small ((res G K⁻¹) ^ 2) (frame_mass_approx Fr),
    ← hsum_add Fr.small hR1_app hR2_app,
    ← hsum_add Fr.small (approx_add hR1_app hR2_app) (approx_mul _ (frame_mass_approx Fr))]
  refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr cL cC)
    (approx_add (approx_add hR1_app hR2_app) (approx_mul _ (frame_mass_approx Fr))) fun i => ?_
  have hC_val : cC.val i = K⁻¹ * Notch.chop (hintToReal (Notch.hfloor (K * (cL.val i + jog (notch w))))) := by
    change cool.val * ((Notch.dial G plus).run (cL.val i + offset G plus (level w) (notch w))) = _
    unfold Notch.dial Notch.pose Notch.hard offset
    rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  have hres := res_shadow (cL.val i) (cC.val i) (cL.mod i) (cC.mod i) (notch w) hC_val
  change (cL.res i - cC.res i) ^ 2 ≤
    max (cL.res i + -res G fade) 0 ^ 2 + max (-res G fade - cL.res i) 0 ^ 2 + res G K⁻¹ ^ 2 at hres
  have hm := mul_le_mul_of_nonneg_right hres (Fr.mass_nonneg i)
  rw [h0z i, sub_zero, zero_add]
  exact hm.trans_eq (by ring)

omit [PlayerDials.Deep G] in
private theorem horn_near_ht (r : Reads) :
    W1.Much (nGoal G).val (smoke (z.X r) fade).val 1 := by
  refine z.soot (ink r) (i := 506000000) (by omega) (by omega) ?_
  rw [ink_card]
  have hle := reads_bound r
  have hmod : (W3.XTR.qScale 506000000 (by omega)).Mod (2 * hnatToReal N) :=
    mod_mul (mod_two _) (q_mod_of_le (i := 506000000) (j := 506000000) (by omega))
  exact mod_of_abs_le hmod (by
    rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (mul_nonneg (by norm_num) (real_nat_nn _))]
    exact hle)

private theorem horn_near_hK2 :
    W1.Much (nGoal G).val ((res G K⁻¹) ^ 2).val 1 := by
  have hqinv : W1.Much (Q 506000000) K⁻¹ 1 := q_inv_much_of_lt (by omega)
  have hgr : W1.Grow (Q 506000000) (nGoal G).val 1 := grow_val_res_L (q_mod_deep (by omega))
  have hm1 : W1.Much (nGoal G).val (K⁻¹ ^ 2) 1 := by
    have hm := much_change hgr hqinv
    rw [sq]
    exact much_mul_grow hm (grow_of_abs_le_L (grow_one _) (by
      rw [abs_of_pos (inv_pos.mpr K_pos), abs_one]
      exact inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))
  have heq : (res G K⁻¹) ^ 2 = res G (K⁻¹ ^ 2) := (res_pow2_of_mod (q_inv_mod_deep G 507000000)).symm
  rw [heq]
  exact much_res_val_L (mod_pow2 (q_inv_mod_deep G 507000000)) hm1

theorem horn_near (r : Reads) : Ray.Near (nGoal G) (z.cast r) (cool.on (z.horn r plus)) := by
  have ht := z.horn_near_ht r
  have hle := z.horn_near_le r
  have hg : smoke (z.cast r) fade ≤ smoke (z.X r) fade := z.bounce_smoke (z.X r) fade
  have hK2 : W1.Much (nGoal G).val ((res G K⁻¹) ^ 2).val 1 := horn_near_hK2
  have hsum : W1.Much (nGoal G).val (smoke (z.X r) fade + (res G K⁻¹) ^ 2).val 1 :=
    much_add_res_L ht hK2
  have hle2 : (z.cast r).d2 (cool.on (z.horn r plus)) ≤ smoke (z.X r) fade + (res G K⁻¹) ^ 2 := by
    linarith only [hle, hg]
  exact much_of_res_le_L (Ray.d2_nonneg (z.cast r) (cool.on (z.horn r plus))) hle2 hsum

section WithBase
variable {d : Deck z.tray.lab}

theorem near (hbase : d.base = z.call) (r : Reads) : Ray.Near (nGoal G) (z.cast r) (d.Y r plus) := by
  rw [Deck.Y, hbase, call, readSign_plus]
  exact z.horn_near r

theorem energy (hbase : d.base = z.call) (r : Reads) :
    W1.AlmostEq (nGoal G).val (z.X r).energy.val (d.Y r plus).energy.val := by
  have h1 := much_change_q_L (G := G) (i := 506000000) (j := 509300000) (by omega) (by omega) (z.cast_energy r)
  have h2 := (z.near hbase r).energy (z.cast_mild r)
  exact almostEq_trans_L (almostEq_symm_L h1) h2

theorem soot_bound (hbase : d.base = z.call) (u : Pairing) (b a : Hy ℝ) (m : G.Mod a) (l : a ≤ b / 2) :
    W1.AlmostLE (nGoal G).val (burn (d.X u plus) b).val (smoke (z.X (oneSet u)) a).val := by
  change W1.AlmostLE (nGoal G).val (burn (d.Y (oneSet u) plus) b).val _
  have hle : burn (z.cast (oneSet u)) b ≤ smoke (z.cast (oneSet u)) a := by
    unfold burn smoke
    rw [← Ray.d2_zero]
    unfold Ray.d2
    refine z.tray.lab.mean_mono (z.tray.lab.ray_d2_approx ((z.cast (oneSet u)).bend (peeling G b)) 0)
      (ray_excess_approx (z.cast (oneSet u)) (res G a)) fun w => ?_
    let L := (z.cast (oneSet u)) w
    obtain ⟨Fr, cL⟩ := FrameMetric.frame_one L
    let cP : Fr.Code (((z.cast (oneSet u)).bend (peeling G b)) w) :=
      FrameMetric.codeRescore cL (peeling G b).run (peeling G b).mono
        (fun hm => (peeling G b).mod hm) (peeling G b).internal
    let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
    have hR1_app := flagTail_sq_approx_LP cL c0 (-res G a)
    have hR2_app := flagTail_sq_approx_LP c0 cL (-res G a)
    have h0z (i : Fr.index) : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
    change (((z.cast (oneSet u)).bend (peeling G b)) w).d (flagZero (z.tray.lab.V w)) ^ 2 ≤
      L.excess (flagZero (z.tray.lab.V w)) (res G a)
    rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code cP c0]
    unfold R12EngineLift.Flag.excess
    rw [GradeOps.flagTail_sq_code cL c0 (-res G a), GradeOps.flagTail_sq_code c0 cL (-res G a),
      ← hsum_add Fr.small hR1_app hR2_app]
    refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr cP c0)
      (approx_add hR1_app hR2_app) fun i => ?_
    have hpt := peel_le_excess (x := cL.val i) l
    have hm1 : G.Mod (max (cL.val i - a) 0 ^ 2) := mod_pow2 (mod_max_zero (mod_sub (cL.mod i) m))
    have hm2 : G.Mod (max (-a - cL.val i) 0 ^ 2) := mod_pow2 (mod_max_zero (mod_sub (mod_neg m) (cL.mod i)))
    have hres := res_mono (mod_pow2 ((peeling G b).mod (cL.mod i))) (mod_add hm1 hm2) hpt
    rw [res_pow2_of_mod ((peeling G b).mod (cL.mod i)), res_add_of_mod hm1 hm2,
      res_pow2_of_mod (mod_max_zero (mod_sub (cL.mod i) m)),
      res_pow2_of_mod (mod_max_zero (mod_sub (mod_neg m) (cL.mod i))),
      res_max_zero (mod_sub (cL.mod i) m), res_max_zero (mod_sub (mod_neg m) (cL.mod i)),
      res_sub_of_mod (cL.mod i) m, res_sub_of_mod (mod_neg m) (cL.mod i), res_neg_of_mod m] at hres
    have h1eq : res G (cL.val i) - res G a = cL.res i + -res G a - c0.res i := by
      rw [h0z i, sub_zero, sub_eq_add_neg]; rfl
    have h2eq : -res G a - res G (cL.val i) = c0.res i + -res G a - cL.res i := by
      rw [h0z i, zero_add]; rfl
    rw [h1eq, h2eq] at hres
    calc (cP.res i - c0.res i) ^ 2 * Fr.mass i
        = res G ((peeling G b).run (cL.val i)) ^ 2 * Fr.mass i := by rw [h0z i, sub_zero]; rfl
      _ ≤ (max (cL.res i + -res G a - c0.res i) 0 ^ 2 + max (c0.res i + -res G a - cL.res i) 0 ^ 2) * Fr.mass i :=
            mul_le_mul_of_nonneg_right hres (Fr.mass_nonneg i)
      _ = max (cL.res i + -res G a - c0.res i) 0 ^ 2 * Fr.mass i + max (c0.res i + -res G a - cL.res i) 0 ^ 2 * Fr.mass i := by
            ring
  have he := hle.trans (z.bounce_smoke (z.X (oneSet u)) a)
  have hg := ((z.near hbase (oneSet u)).bend (peel_soft (G := G) (p := nGoal G) b)).energy
    ((z.cast_mild (oneSet u)).bend (peel_soft (G := G) (p := nGoal G) b))
  have hdiff : (burn (d.Y (oneSet u) plus) b).val - (smoke (z.X (oneSet u)) a).val ≤
      |(burn (z.cast (oneSet u)) b).val - (burn (d.Y (oneSet u) plus) b).val| := by
    have he' : (burn (z.cast (oneSet u)) b).val ≤ (smoke (z.X (oneSet u)) a).val := he
    linarith only [he', neg_le_abs ((burn (z.cast (oneSet u)) b).val - (burn (d.Y (oneSet u) plus) b).val)]
  change W1.Much (nGoal G).val (max ((burn (d.Y (oneSet u) plus) b).val - (smoke (z.X (oneSet u)) a).val) 0) 1
  rcases le_total 0 ((burn (d.Y (oneSet u) plus) b).val - (smoke (z.X (oneSet u)) a).val) with h0 | h0
  · rw [max_eq_left h0]
    exact much_of_abs_le hg (by rw [abs_of_nonneg h0]; exact hdiff)
  · rw [max_eq_right h0]; exact much_zero _

theorem primed (hbase : d.base = z.call) : d.First := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r u h
    have k := rect_markMore r u h
    apply (z.near hbase _).symm.trans
    have t := (z.cast_thin k).near
    rw [z.cast_empty, Ray.plus_zero] at t
    exact (t.symm.mono (res_grow_of_le_L (by omega) (by omega))).trans
      ((z.near hbase r).add (z.near hbase (oneSet u)))
  · have h := (z.near hbase (emptySet Pairing)).symm
    rwa [z.cast_empty] at h
  · intro u hm
    have hmod_pr : G.Mod locPrice.v :=
      mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le
        (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by omega))
        (ErXtrClean.XTR.Lab.scale_moderate locPrice))
    have hpr_n : W1.Grow (nGoal G).val (price G).val 1 :=
      grow_of_mod_grow hmod_pr (grow_changeBase
        (grow_res_base_PB (q_mod_deep (G := G) (i := 506000000) (by omega)))
        ((scaleOf_mod (W3.XTR.qBelow 506000000 (by omega))).mp
          (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 506000000) (hj := by omega) (by omega))
            (ErXtrClean.XTR.Lab.scale_moderate locPrice))))
    have hk : W1.AlmostEq (price G).val (z.X (oneSet u)).energy.val (d.Y (oneSet u) plus).energy.val :=
      much_change hpr_n (z.energy hbase (oneSet u))
    have hhot := z.hot (dot u)
    rw [← ink_singleton] at hhot
    apply hhot
    have h1 := much_add hk hm
    change W1.Much (price G).val ((z.X (oneSet u)).energy.val - (d.Y (oneSet u) plus).energy.val + (d.Y (oneSet u) plus).energy.val) 1 at h1
    rwa [sub_add_cancel] at h1
  · intro u
    have hgr := z.growth (oneSet u)
    rw [reads_one u] at hgr
    have hmod_pr : G.Mod locPrice.v :=
      mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le
        (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by omega))
        (ErXtrClean.XTR.Lab.scale_moderate locPrice))
    have hloc : W1.Grow (price G).val locPrice.v 1 := grow_res_base_PB hmod_pr
    have hsq : W1.Grow (price G).val ((z.X (oneSet u)).energy.val ^ 2) 1 := by
      have h8 : W1.Grow (price G).val ((1 + 1 : Hy ℝ) ^ 3) 1 := by
        rw [show (1 + 1 : Hy ℝ) ^ 3 = (((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1))) by norm_num]
        exact grow_add (grow_add (grow_add (grow_one _) (grow_one _)) (grow_add (grow_one _) (grow_one _)))
          (grow_add (grow_add (grow_one _) (grow_one _)) (grow_add (grow_one _) (grow_one _)))
      obtain ⟨k1, hk1⟩ := hgr
      obtain ⟨k2, hk2⟩ := hloc
      obtain ⟨k3, hk3⟩ := h8
      rw [abs_one, mul_one] at hk2 hk3
      have hmax : max 2 |locPrice.v| ≤ max 2 |(price G).val| ^ max 1 k2 := by
        apply max_le
        · exact le_trans (le_max_left _ _) (le_self_pow₀ (le_trans (by norm_num) (le_max_left _ _)) (by omega))
        · exact hk2.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_right 1 k2))
      refine ⟨max 1 k2 * k1 + k3, ?_⟩
      rw [abs_one, mul_one, pow_add, pow_mul]
      exact hk1.trans (mul_le_mul (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmax k1)
        hk3 (abs_nonneg _) (pow_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) _))
    have hle_sq : |(z.X (oneSet u)).energy.val| ≤ |(z.X (oneSet u)).energy.val ^ 2| + 1 := by
      rw [abs_pow]; nlinarith only [sq_nonneg (|(z.X (oneSet u)).energy.val| - 1), abs_nonneg (z.X (oneSet u)).energy.val]
    have hmX : W1.Grow (price G).val (z.X (oneSet u)).energy.val 1 :=
      grow_of_abs_le_L (grow_add (grow_of_abs_le_L hsq (by rw [abs_abs])) (grow_one _))
        (by rw [abs_of_nonneg (add_nonneg (abs_nonneg ((z.X (oneSet u)).energy.val ^ 2)) zero_le_one)]; exact hle_sq)
    have hpr_n : W1.Grow (nGoal G).val (price G).val 1 :=
      grow_of_mod_grow hmod_pr (grow_changeBase
        (grow_res_base_PB (q_mod_deep (G := G) (i := 506000000) (by omega)))
        ((scaleOf_mod (W3.XTR.qBelow 506000000 (by omega))).mp
          (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 506000000) (hj := by omega) (by omega))
            (ErXtrClean.XTR.Lab.scale_moderate locPrice))))
    have hdiff : W1.AlmostEq (price G).val (z.X (oneSet u)).energy.val (d.Y (oneSet u) plus).energy.val :=
      much_change hpr_n (z.energy hbase (oneSet u))
    have hlt1 : |(z.X (oneSet u)).energy.val - (d.Y (oneSet u) plus).energy.val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hdiff ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
    have hleY : |(d.Y (oneSet u) plus).energy.val| ≤ |(z.X (oneSet u)).energy.val| + 1 := by
      have := abs_sub_abs_le_abs_sub (d.Y (oneSet u) plus).energy.val (z.X (oneSet u)).energy.val
      rw [abs_sub_comm] at this; linarith only [this, hlt1]
    exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L hmX (by rw [abs_abs])) (grow_one _))
      (by rw [abs_of_nonneg (add_nonneg (abs_nonneg (z.X (oneSet u)).energy.val) zero_le_one)]; exact hleY)
  · intro r
    rw [Ray.near_zero, Gain.energy]
    have hmY : (d.Y r plus).Mild (nGoal G) := by
      have hdiff := z.energy hbase r
      have hmX := z.mild r
      have hlt1 : |(z.X r).energy.val - (d.Y r plus).energy.val| ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hdiff ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
      have hleY : |(d.Y r plus).energy.val| ≤ |(z.X r).energy.val| + 1 := by
        have := abs_sub_abs_le_abs_sub (d.Y r plus).energy.val (z.X r).energy.val
        rw [abs_sub_comm] at this; linarith only [this, hlt1]
      exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L hmX (by rw [abs_abs])) (grow_one _))
        (by rw [abs_of_nonneg (add_nonneg (abs_nonneg (z.X r).energy.val) zero_le_one)]; exact hleY)
    have hpool2 : W1.Much (jGoal G).val (PlayDeck.pool.cash G ^ 2).val 1 := by
      have hm1 : W1.Much (Q 505000000) (Q 506000000)⁻¹ 1 := q_inv_much_of_lt (by omega)
      have hgj : W1.Grow (Q 505000000) (jGoal G).val 1 := grow_val_res_L (q_mod_deep (by omega))
      have hm2 : W1.Much (jGoal G).val ((Q 506000000)⁻¹ ^ 2) 1 := by
        rw [sq]
        exact much_mul_grow (much_change hgj hm1) (grow_of_abs_le_L (grow_one _) (by
          rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 506000000))), abs_one]
          exact inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 506000000))))
      have heq : PlayDeck.pool.cash G ^ 2 = res G ((Q 506000000)⁻¹ ^ 2) := by
        unfold Gain.cash; rw [pool_val, show (hnatToReal N)⁻¹ = (Q 506000000)⁻¹ from rfl,
          ← res_pow2_of_mod (q_inv_mod_deep G 506000000)]
      rw [heq]; exact much_res_val_L (mod_pow2 (q_inv_mod_deep G 506000000)) hm2
    have hprod_m : W1.Much (jGoal G).val (PlayDeck.pool.cash G ^ 2 * (d.Y r plus).energy).val 1 := by
      have hmN : W1.Much (jGoal G).val (PlayDeck.pool.cash G ^ 2).val 1 := hpool2
      have hbd_r : hnatToReal (HFinset.card r) + 1 ≤ 3 * Q 506000000 := by
        have hb := reads_bound r; have h2 := q_ge_two 506000000
        change hnatToReal (HFinset.card r) ≤ 2 * Q 506000000 at hb; linarith only [hb, h2]
      have hgr := z.growth r
      obtain ⟨k, hk⟩ := hgr
      have hloc_j : W1.Grow (jGoal G).val locPrice.v 1 :=
        grow_changeBase (q_grow_res_L (by omega) (by omega))
          (grow_changeBase (q_grow_of_le_PB (i := 100) (j := 505000000) (by omega))
            ((scaleOf_mod (W3.XTR.qBelow 100 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate locPrice)))
      have hinvN : W1.Much (jGoal G).val (Q 506000000)⁻¹ 1 :=
        much_change (grow_val_res_L (q_mod_deep (by omega))) (q_inv_much_of_lt (i := 505000000) (j := 506000000) (by omega))
      have hsq_m : W1.Much (jGoal G).val (((Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val) ^ 2) 1 := by
        have hqpos : (0 : Hy ℝ) < Q 506000000 := lt_of_lt_of_le (by norm_num) (q_ge_two 506000000)
        have h27 : (hnatToReal (HFinset.card r) + 1) ^ 3 ≤ 27 * Q 506000000 ^ 3 := by
          have hnn : 0 ≤ hnatToReal (HFinset.card r) + 1 := by linarith only [real_nat_nn (HFinset.card r)]
          have h1 := pow_le_pow_left₀ hnn hbd_r 3
          have h2 : (3 * Q 506000000) ^ 3 = 27 * Q 506000000 ^ 3 := by ring
          linarith only [h1, h2]
        have hle_sq : |((Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val) ^ 2| ≤
            (Q 506000000)⁻¹ * (27 * max 2 |locPrice.v| ^ k) := by
          have hnn1 : 0 ≤ ((Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val) ^ 2 := sq_nonneg _
          rw [abs_of_nonneg hnn1]
          have hrew : ((Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val) ^ 2 =
              (Q 506000000)⁻¹ ^ 4 * ((z.X r).energy.val ^ 2) := by ring
          rw [hrew]
          have h1 : (z.X r).energy.val ^ 2 ≤ max 2 |locPrice.v| ^ k * (27 * Q 506000000 ^ 3) := by
            have ha := le_abs_self ((z.X r).energy.val ^ 2)
            have hnn_r : 0 ≤ (hnatToReal (HFinset.card r) + 1) ^ 3 := pow_nonneg (by linarith only [real_nat_nn (HFinset.card r)]) 3
            rw [abs_of_nonneg hnn_r] at hk
            exact ha.trans (hk.trans (mul_le_mul_of_nonneg_left h27 (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k)))
          have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr hqpos.le) 4)
          have hcancel : (Q 506000000)⁻¹ ^ 4 * (max 2 |locPrice.v| ^ k * (27 * Q 506000000 ^ 3)) =
              (Q 506000000)⁻¹ * (27 * max 2 |locPrice.v| ^ k) := by field_simp [hqpos.ne']
          linarith only [h2, hcancel]
        have hgr_c : W1.Grow (jGoal G).val (27 * max 2 |locPrice.v| ^ k) 1 := by
          obtain ⟨m1, hm1⟩ := hloc_j
          rw [abs_one, mul_one] at hm1
          have hmax : max 2 |locPrice.v| ≤ max 2 |(jGoal G).val| ^ max 1 m1 := by
            apply max_le
            · exact le_trans (le_max_left _ _) (le_self_pow₀ (le_trans (by norm_num) (le_max_left _ _)) (by omega))
            · exact hm1.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_right 1 m1))
          refine ⟨max 1 m1 * k + 5, ?_⟩
          rw [abs_one, mul_one, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k)),
            pow_add, pow_mul, mul_comm (27 : Hy ℝ)]
          have h27le : (27 : Hy ℝ) ≤ max 2 |(jGoal G).val| ^ 5 := by
            have h2 : (2 : Hy ℝ) ≤ max 2 |(jGoal G).val| := le_max_left _ _
            have h32 : (2 : Hy ℝ) ^ 5 ≤ max 2 |(jGoal G).val| ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
            linarith only [h32]
          exact mul_le_mul (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmax k) h27le (by norm_num)
            (pow_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) _)
        exact much_of_abs_le (much_mul_grow hinvN hgr_c)
          (hle_sq.trans (le_abs_self _))
      have hmX_p : W1.Much (jGoal G).val ((Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val) 1 :=
        much_of_sq_much_L hsq_m
      have hdiff_m : W1.Much (jGoal G).val ((Q 506000000)⁻¹ ^ 2 * ((d.Y r plus).energy.val - (z.X r).energy.val)) 1 := by
        have hlt1 : |(d.Y r plus).energy.val - (z.X r).energy.val| ≤ 1 := by
          have hd := almostEq_symm_L (z.energy hbase r)
          by_contra hgt; push Not at hgt
          exact hd ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
        have hgr_inv : W1.Grow (jGoal G).val (Q 506000000)⁻¹ 1 :=
          grow_of_abs_le_L (grow_one _) (by
            rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 506000000))), abs_one]
            exact inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 506000000)))
        have hgr_diff : W1.Grow (jGoal G).val ((d.Y r plus).energy.val - (z.X r).energy.val) 1 :=
          grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact hlt1)
        rw [sq]
        exact much_mul_grow (much_mul_grow hinvN hgr_inv) hgr_diff
      have hmY_p : W1.Much (jGoal G).val ((Q 506000000)⁻¹ ^ 2 * (d.Y r plus).energy.val) 1 := by
        have hs := much_add hdiff_m hmX_p
        have heq : (Q 506000000)⁻¹ ^ 2 * ((d.Y r plus).energy.val - (z.X r).energy.val) +
            (Q 506000000)⁻¹ ^ 2 * (z.X r).energy.val = (Q 506000000)⁻¹ ^ 2 * (d.Y r plus).energy.val := by ring
        rwa [heq] at hs
      have hres_eq : PlayDeck.pool.cash G ^ 2 * (d.Y r plus).energy = res G ((Q 506000000)⁻¹ ^ 2 * (d.Y r plus).energy.val) := by
        calc PlayDeck.pool.cash G ^ 2 * (d.Y r plus).energy
            = res G ((Q 506000000)⁻¹ ^ 2) * res G (d.Y r plus).energy.val := by
                unfold Gain.cash
                rw [pool_val, show (hnatToReal N)⁻¹ = (Q 506000000)⁻¹ from rfl,
                  ← res_pow2_of_mod (q_inv_mod_deep G 506000000), res_val]
          _ = res G ((Q 506000000)⁻¹ ^ 2 * (d.Y r plus).energy.val) :=
                (res_mul_of_mod (mod_pow2 (q_inv_mod_deep G 506000000)) (mod_mem (d.Y r plus).energy.property)).symm
      rw [hres_eq]
      exact much_res_val_L (mod_mul (mod_pow2 (q_inv_mod_deep G 506000000)) (mod_mem (d.Y r plus).energy.property)) hmY_p
    exact hprod_m
  · intro u
    have ht : W1.Much (dGoal G).val (smoke (z.X (oneSet u)) (Q 503500002)).val 1 := by
      refine z.soot (ink (oneSet u)) (i := 503500000) (by omega) (by omega) ?_
      rw [ink_card, reads_one u]; exact mod_one _
    have hsb := much_change_q_L (G := G) (i := 503500000) (j := 506000000) (by omega) (by omega)
      (z.soot_bound hbase u clip (Q 503500002) (q_mod_deep (i := 503500002) (by omega)) (by
        have hsep := q_separate (i := 503500002) (j := 504000000) (by omega) 2
        have h2 := q_ge_two 503500002
        change Q 503500002 ≤ Q 504000000 / 2
        nlinarith only [hsep, h2]))
    have hnn : (0 : Hy ℝ) ≤ (burn (d.X u plus) clip).val := Ray.energy_nonneg _
    have hle : (burn (d.X u plus) clip).val ≤
        max ((burn (d.X u plus) clip).val - (smoke (z.X (oneSet u)) (Q 503500002)).val) 0 +
        (smoke (z.X (oneSet u)) (Q 503500002)).val := by
      linarith only [le_max_left ((burn (d.X u plus) clip).val - (smoke (z.X (oneSet u)) (Q 503500002)).val) 0]
    exact much_of_abs_le (much_add hsb ht) (by
      rw [abs_of_nonneg hnn]
      exact hle.trans (le_abs_self _))
  · intro u
    have ht : W1.Much (wGoal G).val (smoke (z.X (oneSet u)) (Q 500000002)).val 1 := by
      refine z.soot (ink (oneSet u)) (i := 500000000) (by omega) (by omega) ?_
      rw [ink_card, reads_one u]; exact mod_one _
    have hsb := much_change_q_L (G := G) (i := 500000000) (j := 506000000) (by omega) (by omega)
      (z.soot_bound hbase u warm (Q 500000002) (q_mod_deep (i := 500000002) (by omega)) (by
        have hsep := q_separate (i := 500000002) (j := 501000000) (by omega) 2
        have h2 := q_ge_two 500000002
        change Q 500000002 ≤ Q 501000000 / 2
        nlinarith only [hsep, h2]))
    have hnn : (0 : Hy ℝ) ≤ (burn (d.X u plus) warm).val := Ray.energy_nonneg _
    have hle : (burn (d.X u plus) warm).val ≤
        max ((burn (d.X u plus) warm).val - (smoke (z.X (oneSet u)) (Q 500000002)).val) 0 +
        (smoke (z.X (oneSet u)) (Q 500000002)).val := by
      linarith only [le_max_left ((burn (d.X u plus) warm).val - (smoke (z.X (oneSet u)) (Q 500000002)).val) 0]
    exact much_of_abs_le (much_add hsb ht) (by
      rw [abs_of_nonneg hnn]
      exact hle.trans (le_abs_self _))

end WithBase
end LaunchCore.Stock

namespace LaunchPack
/-! ## 2. `Play/Seat` & `Launch/Keys` (aligned with Reserve `Seating`) -/

section SeatKeys

/-- Lift a permutation along an internal injection (`Play/Seat.lean`). -/
def raise {I U : Obj.{0}} (e : Arr I U) (he : Function.Injective (ieval e)) (p : HPerm I) : HPerm U := by
  let st := obj_pair_tok I U
  let j0 := st.choose
  let α := st.choose_spec.choose
  let β := st.choose_spec.choose_spec.choose
  have hI : I.token = g j0 α := st.choose_spec.choose_spec.choose_spec.1
  have hU : U.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  let te := exists_pay ((tok_payload e).trans (arrTok hI hU))
  let tp := exists_pay ((tok_payload p).trans (permTok (atStage hI te.choose)))
  let r := te.choose.comp tp.choose
  have hIr := atStage hI r
  have hUr := atStage hU r
  have he_ev := injective_at hIr hUr (payAt te.choose_spec.choose_spec.symm tp.choose) he
  let q := reindex_of_eventually he_ev
  exact pack (permTok (atStage hUr q.choose))
    (fun k => Equiv.Perm.viaEmbedding (tp.choose_spec.choose (q.choose k))
      ⟨te.choose_spec.choose (tp.choose (q.choose k)), q.choose_spec.2 k⟩)

theorem raise_hit {I U : Obj.{0}} (e : Arr I U) (he : Function.Injective (ieval e))
    (p : HPerm I) (i : I) :
    hpermApply (raise e he p) (ieval e i) = ieval e (hpermApply p i) := by
  unfold raise; dsimp only
  set st := obj_pair_tok I U
  set j0 := st.choose
  set α := st.choose_spec.choose
  set β := st.choose_spec.choose_spec.choose
  have hI : I.token = g j0 α := st.choose_spec.choose_spec.choose_spec.1
  have hU : U.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  set te := exists_pay ((tok_payload e).trans (arrTok hI hU))
  set tp := exists_pay ((tok_payload p).trans (permTok (atStage hI te.choose)))
  let r := te.choose.comp tp.choose
  have hIr := atStage hI r
  have hUr := atStage hU r
  have he_ev := injective_at hIr hUr (payAt te.choose_spec.choose_spec.symm tp.choose) he
  set q := reindex_of_eventually he_ev
  have hr_pay : payload (pack (permTok (atStage hUr q.choose))
      (fun k => Equiv.Perm.viaEmbedding (tp.choose_spec.choose (q.choose k))
        ⟨te.choose_spec.choose (tp.choose (q.choose k)), q.choose_spec.2 k⟩)) =
      pay q.choose.stage (fun k => Equiv.Perm.viaEmbedding (tp.choose_spec.choose (q.choose k))
        ⟨te.choose_spec.choose (tp.choose (q.choose k)), q.choose_spec.2 k⟩) := payPack _ _
  obtain ⟨s, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage hIr q.choose))
  have hei := evalPay (atStage (atStage hUr q.choose) s) (payAt (payAt (payAt te.choose_spec.choose_spec.symm tp.choose) q.choose) s) his'.symm
  have hpi := PlayBand.permPay (payAt (payAt tp.choose_spec.choose_spec.symm q.choose) s) his'.symm
  have hepi := evalPay (atStage (atStage hUr q.choose) s) (payAt (payAt (payAt te.choose_spec.choose_spec.symm tp.choose) q.choose) s) hpi
  have h1 := PlayBand.permPay (payAt hr_pay s) hei
  exact payload_inj (h1.trans ((pay_eq.mpr (Eventually.of_forall fun k =>
    Equiv.Perm.viaEmbedding_apply (tp.choose_spec.choose (q.choose (s k)))
      ⟨te.choose_spec.choose (tp.choose (q.choose (s k))), q.choose_spec.2 (s k)⟩ (is' k))).trans hepi.symm))

theorem raise_miss {I U : Obj.{0}} {e : Arr I U} {he : Function.Injective (ieval e)}
    (p : HPerm I) {u : U} (k : ∀ i : I, u ≠ ieval e i) :
    hpermApply (raise e he p) u = u := by
  unfold raise; dsimp only
  set st := obj_pair_tok I U
  set j0 := st.choose
  set α := st.choose_spec.choose
  set β := st.choose_spec.choose_spec.choose
  have hI : I.token = g j0 α := st.choose_spec.choose_spec.choose_spec.1
  have hU : U.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  set te := exists_pay ((tok_payload e).trans (arrTok hI hU))
  set tp := exists_pay ((tok_payload p).trans (permTok (atStage hI te.choose)))
  let r := te.choose.comp tp.choose
  have hIr := atStage hI r
  have hUr := atStage hU r
  have he_ev := injective_at hIr hUr (payAt te.choose_spec.choose_spec.symm tp.choose) he
  set q := reindex_of_eventually he_ev
  have hr_pay : payload (pack (permTok (atStage hUr q.choose))
      (fun k => Equiv.Perm.viaEmbedding (tp.choose_spec.choose (q.choose k))
        ⟨te.choose_spec.choose (tp.choose (q.choose k)), q.choose_spec.2 k⟩)) =
      pay q.choose.stage (fun k => Equiv.Perm.viaEmbedding (tp.choose_spec.choose (q.choose k))
        ⟨te.choose_spec.choose (tp.choose (q.choose k)), q.choose_spec.2 k⟩) := payPack _ _
  obtain ⟨s, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage hUr q.choose))
  have hnot_mem : ∀ᶠ a in base s.stage,
      us a ∉ Set.range (⟨te.choose_spec.choose (tp.choose (q.choose (s a))), q.choose_spec.2 (s a)⟩ :
        α (r (q.choose (s a))) ↪ β (r (q.choose (s a)))) := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim s.stage))).mp
      (Eventually.of_forall fun a => Classical.em (us a ∈ Set.range
        (⟨te.choose_spec.choose (tp.choose (q.choose (s a))), q.choose_spec.2 (s a)⟩ :
          α (r (q.choose (s a))) ↪ β (r (q.choose (s a))))))
    apply hor.resolve_left
    intro hmem
    obtain ⟨t', _, ht'⟩ := reindex_of_eventually hmem
    let is' : ∀ a, α (r (q.choose (s (t' a)))) := fun a => (ht' a).choose
    let i0 : I := pack (atStage (atStage hIr q.choose) (s.comp t')) is'
    have hi0_pay : payload i0 = pay t'.stage is' := payPack _ _
    have hei := evalPay (atStage (atStage hUr q.choose) (s.comp t'))
      (payAt (payAt (payAt te.choose_spec.choose_spec.symm tp.choose) q.choose) (s.comp t')) hi0_pay
    exact k i0 (payload_inj ((payAt hus.symm t').trans
      ((pay_eq.mpr (Eventually.of_forall fun a => (ht' a).choose_spec.symm)).trans hei.symm)))
  have h1 := PlayBand.permPay (payAt hr_pay s) hus.symm
  exact payload_inj (h1.trans ((pay_eq.mpr (hnot_mem.mono fun a ha =>
    Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ha)).trans hus))

def reindex {I : Obj.{0}} (p : HPerm I) : HPerm (Tags I) := by
  let st := obj_pair_tok (HFin copies) I
  let j0 := st.choose
  let α := st.choose_spec.choose
  let β := st.choose_spec.choose_spec.choose
  have hJ : (HFin copies).token = g j0 α := st.choose_spec.choose_spec.choose_spec.1
  have hI : I.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  let tp := exists_pay ((tok_payload p).trans (permTok hI))
  exact pack (permTok (prodTok (atStage hJ tp.choose) (atStage hI tp.choose)))
    (fun k => Equiv.prodCongr (Equiv.refl _) (tp.choose_spec.choose k))

@[simp] theorem reindex_apply {I : Obj.{0}} (p : HPerm I) (j : HFin copies) (i : I) :
    hpermApply (reindex p) (ipair j i) = ipair j (hpermApply p i) := by
  unfold reindex; dsimp only
  set st := obj_pair_tok (HFin copies) I
  set j0 := st.choose
  set α := st.choose_spec.choose
  set β := st.choose_spec.choose_spec.choose
  have hJ : (HFin copies).token = g j0 α := st.choose_spec.choose_spec.choose_spec.1
  have hI : I.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  set tp := exists_pay ((tok_payload p).trans (permTok hI))
  have hr_pay : payload (pack (permTok (prodTok (atStage hJ tp.choose) (atStage hI tp.choose)))
      (fun k => Equiv.prodCongr (Equiv.refl _) (tp.choose_spec.choose k))) =
      pay tp.choose.stage (fun k => Equiv.prodCongr (Equiv.refl _) (tp.choose_spec.choose k)) := payPack _ _
  obtain ⟨q1, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hJ tp.choose))
  obtain ⟨q2, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage (atStage hI tp.choose) q1))
  let q := q1.comp q2
  have hpair := ipair_pay (payAt hjs.symm q2) his'.symm
  have h1 := PlayBand.permPay (payAt hr_pay q) hpair
  have hpi := PlayBand.permPay (payAt tp.choose_spec.choose_spec.symm q) his'.symm
  exact payload_inj (h1.trans (ipair_pay (payAt hjs.symm q2) hpi).symm)

def bankSpin {I : Obj.{0}} (seat : Seating I) (p : HPerm I) : HPerm Bank :=
  raise seat.map seat.injective (reindex p)

abbrev IV (I : Obj.{0}) := Arr I (fixed ℤ)

abbrev spanN (I : Obj.{0}) : Hy ℕ := copies * hcard I

private structure StampData {I : Obj.{0}} (seat : Seating I) (v : IV I) where
  j : Stage
  αJ : Sample → Type
  αI : Sample → Type
  αB : Sample → Type
  hJ : (HFin copies).token = g j αJ
  hI : I.token = g j αI
  hB : Bank.token = g j αB
  es : ∀ k, αJ k × αI k → αB k
  he : payload seat.map = pay j es
  he_inj : ∀ k, Function.Injective (es k)
  vs : ∀ k, αI k → ℤ
  hv : payload v = pay j vs

private noncomputable def mkStampData {I : Obj.{0}} (seat : Seating I) (v : IV I) : StampData seat v := by
  let st := obj_pair_tok (Tags I) Bank
  let j0 := st.choose
  let β := st.choose_spec.choose_spec.choose
  have hB : Bank.token = g j0 β := st.choose_spec.choose_spec.choose_spec.2
  let stI := obj_pair_tok (HFin copies) I
  let r1 := Reidx.grow (Stage.le_joint_left j0 stI.choose)
  let r2 := Reidx.grow (Stage.le_joint_right j0 stI.choose)
  have hJ1 : (HFin copies).token = g r1.stage (fun k => stI.choose_spec.choose (r2 k)) :=
    atStage stI.choose_spec.choose_spec.choose_spec.1 r2
  have hI1 : I.token = g r1.stage (fun k => stI.choose_spec.choose_spec.choose (r2 k)) :=
    atStage stI.choose_spec.choose_spec.choose_spec.2 r2
  have hT1 := prodTok hJ1 hI1
  have hB1 := atStage hB r1
  let te := exists_pay ((tok_payload seat.map).trans (arrTok hT1 hB1))
  let tv := exists_pay ((tok_payload v).trans (arrTok (atStage hI1 te.choose) (fixedTok ℤ te.choose.stage)))
  let r := te.choose.comp tv.choose
  have hTr := atStage hT1 r
  have hBr := atStage hB1 r
  have he_ev := injective_at hTr hBr (payAt te.choose_spec.choose_spec.symm tv.choose) seat.injective
  let q := reindex_of_eventually he_ev
  exact {
    j := q.choose.stage
    αJ := fun k => stI.choose_spec.choose (r2 (r (q.choose k)))
    αI := fun k => stI.choose_spec.choose_spec.choose (r2 (r (q.choose k)))
    αB := fun k => β (r1 (r (q.choose k)))
    hJ := atStage (atStage hJ1 r) q.choose
    hI := atStage (atStage hI1 r) q.choose
    hB := atStage hBr q.choose
    es := fun k => te.choose_spec.choose (tv.choose (q.choose k))
    he := payAt (payAt te.choose_spec.choose_spec.symm tv.choose) q.choose
    he_inj := fun k => q.choose_spec.2 k
    vs := fun k => tv.choose_spec.choose (q.choose k)
    hv := payAt tv.choose_spec.choose_spec.symm q.choose
  }

/-- Replicate integer coefficients onto seated slots, zero elsewhere (`Play/Seat.lean`). -/
def stamp {I : Obj.{0}} (seat : Seating I) (v : IV I) : Weights :=
  let d := mkStampData seat v
  pack (arrTok d.hB (fixedTok ℤ d.j))
    (fun k => Function.extend (d.es k) (fun t => d.vs k t.2) (fun _ => 0))

@[simp] theorem stamp_hit {I : Obj.{0}} (seat : Seating I) (v : IV I) (t : Tags I) :
    ieval (stamp seat v) (ieval seat.map t) = ieval v (isnd t) := by
  let d := mkStampData seat v
  have hs_pay : payload (stamp seat v) =
      pay d.j (fun k => Function.extend (d.es k) (fun t => d.vs k t.2) (fun _ => 0)) :=
    payPack (arrTok d.hB (fixedTok ℤ d.j)) _
  obtain ⟨s, ts, hts⟩ := exists_pay ((tok_payload t).trans (prodTok d.hJ d.hI))
  have het := evalPay (atStage d.hB s) (payAt d.he s) hts.symm
  have h1 := evalPay (fixedTok ℤ s.stage) (payAt hs_pay s) het
  have hsnd := sndPay (atStage d.hJ s) (atStage d.hI s) hts.symm
  have hv := evalPay (fixedTok ℤ s.stage) (payAt d.hv s) hsnd
  exact payload_inj (h1.trans ((pay_eq.mpr (Eventually.of_forall fun k =>
    (d.he_inj (s k)).extend_apply _ _ (ts k))).trans hv.symm))

theorem stamp_miss {I : Obj.{0}} (seat : Seating I) (v : IV I) (b : Bank)
    (k : ∀ t : Tags I, b ≠ ieval seat.map t) :
    ieval (stamp seat v) b = 0 := by
  let d := mkStampData seat v
  have hs_pay : payload (stamp seat v) =
      pay d.j (fun k => Function.extend (d.es k) (fun t => d.vs k t.2) (fun _ => 0)) :=
    payPack (arrTok d.hB (fixedTok ℤ d.j)) _
  obtain ⟨s, bs, hbs⟩ := exists_pay ((tok_payload b).trans d.hB)
  have hnot : ∀ᶠ a in base s.stage, ¬ ∃ t, d.es (s a) t = bs a := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim s.stage))).mp
      (Eventually.of_forall fun a => Classical.em (∃ t, d.es (s a) t = bs a))
    apply hor.resolve_left
    intro hex
    obtain ⟨t', _, ht'⟩ := reindex_of_eventually hex
    let ts := fun a => (ht' a).choose
    let t0 : Tags I := pack (atStage (prodTok d.hJ d.hI) (s.comp t')) ts
    have ht0_pay : payload t0 = pay t'.stage ts := payPack _ _
    have het := evalPay (atStage d.hB (s.comp t')) (payAt d.he (s.comp t')) ht0_pay
    exact k t0 (payload_inj ((payAt hbs.symm t').trans
      ((pay_eq.mpr (Eventually.of_forall fun a => (ht' a).choose_spec.symm)).trans het.symm)))
  have h1 := evalPay (fixedTok ℤ s.stage) (payAt hs_pay s) hbs.symm
  have h0 : payload (0 : fixed ℤ) = pay s.stage (fun _ => (0 : ℤ)) :=
    payFixed (0 : fixed ℤ) (germ_const s.stage (0 : ℤ)).symm
  exact payload_inj (h1.trans ((pay_eq.mpr (hnot.mono fun a ha => Function.extend_apply' _ _ _ ha)).trans h0.symm))

theorem bank_cases {I : Obj.{0}} (seat : Seating I) (b : Bank) :
    (∃ (j : HFin copies) (i : I), b = ieval seat.map (ipair j i)) ∨ ∀ t : Tags I, b ≠ ieval seat.map t := by
  by_cases h : ∃ t : Tags I, b = ieval seat.map t
  · obtain ⟨t, rfl⟩ := h
    left; exact ⟨ifst t, isnd t, by rw [ipair_eta]⟩
  · right; intro t ht; exact h ⟨t, ht⟩

theorem stamp_spin {I : Obj.{0}} (seat : Seating I) (p : HPerm I) (v w : IV I)
    (h : ∀ i : I, ieval v (hpermApply p i) = ieval w i) (b : Bank) :
    ieval (stamp seat v) (hpermApply (bankSpin seat p) b) = ieval (stamp seat w) b := by
  unfold bankSpin
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [raise_hit, stamp_hit, stamp_hit, reindex_apply, isnd_ipair, isnd_ipair, h i]
  · rw [raise_miss _ k, stamp_miss seat _ _ k, stamp_miss seat _ _ k]

theorem seating_le {I : Obj.{0}} (h : Seating I) : spanN I ≤ N :=
  bank_room h.size

theorem seating_span {I : Obj.{0}} (h : Seating I) :
    W1.Grow accuracy.v (hnatToReal (spanN I)) (hnatToReal copies) := by
  unfold spanN
  rw [real_mul_nat]
  obtain ⟨k, hk⟩ := h.size
  refine ⟨k, ?_⟩
  rw [abs_one, mul_one] at hk
  rw [abs_mul, abs_of_nonneg (real_nat_nn copies), mul_comm (hnatToReal copies)]
  have h1 := mul_le_mul_of_nonneg_right hk (real_nat_nn copies)
  simpa only [mul_assoc] using h1

theorem seating_short {I : Obj.{0}} (h : Seating I) (v : IV I) (b : Bank)
    (le : spanN I ≤ hval b) : ieval (stamp h v) b = 0 :=
  stamp_miss h v b fun t ht => (h.early t).not_ge (ht ▸ le)

theorem internal_stamp {I : Obj.{0}} (seat : Seating I) :
    IsInternal (A := IV I) (B := Weights) (stamp seat) := by
  obtain ⟨j0, α, β, hT, hB⟩ := obj_pair_tok (Tags I) Bank
  obtain ⟨j1, γ, δI, hJ, hI⟩ := obj_pair_tok (HFin copies) I
  let r1 := Reidx.grow (Stage.le_joint_left j0 j1)
  let r2 := Reidx.grow (Stage.le_joint_right j0 j1)
  have hJ1 := atStage hJ r2
  have hI1 := atStage hI r2
  have hT1 := prodTok hJ1 hI1
  have hB1 := atStage hB r1
  obtain ⟨te, es, hes⟩ := exists_pay ((tok_payload seat.map).trans (arrTok hT1 hB1))
  have he_ev := injective_at (atStage hT1 te) (atStage hB1 te) hes.symm seat.injective
  obtain ⟨q, _, hq⟩ := reindex_of_eventually he_ev
  have hIq := atStage (atStage hI1 te) q
  have hBq := atStage (atStage hB1 te) q
  let u : Arr (IV I) Weights :=
    pack (arrTok (arrTok hIq (fixedTok ℤ q.stage)) (arrTok hBq (fixedTok ℤ q.stage)))
      (fun k (f : δI (r2 (te (q k))) → ℤ) => Function.extend (es (q k)) (fun t => f t.2) (fun _ => 0))
  have hu_pay : payload u = pay q.stage (fun k (f : δI (r2 (te (q k))) → ℤ) => Function.extend (es (q k)) (fun t => f t.2) (fun _ => 0)) :=
    payPack _ _
  refine ⟨u, funext fun v => ?_⟩
  apply arr_ext; intro b
  obtain ⟨s1, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok hIq (fixedTok ℤ q.stage)))
  obtain ⟨s2, bs, hbs⟩ := exists_pay ((tok_payload b).trans (atStage hBq s1))
  have hev_u := evalPay (arrTok (atStage hBq s1) (fixedTok ℤ s1.stage)) (payAt hu_pay s1) hvs.symm
  have hev_ub := evalPay (fixedTok ℤ s2.stage) (payAt hev_u s2) hbs.symm
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | hmiss
  · rw [stamp_hit, isnd_ipair]
    obtain ⟨s3, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage (atStage (atStage (atStage hJ1 te) q) s1) s2))
    obtain ⟨s4, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage (atStage (atStage hIq s1) s2) s3))
    have hpair := ipair_pay (payAt hjs.symm s4) his'.symm
    have hmap := evalPay (atStage (atStage (atStage (atStage hBq s1) s2) s3) s4)
      (payAt (payAt (payAt (payAt (payAt hes.symm q) s1) s2) s3) s4) hpair
    have hbeq : ∀ᶠ k in base s4.stage,
        es (q (s1 (s2 (s3 (s4 k))))) (js (s4 k), is' k) = bs (s3 (s4 k)) :=
      pay_eq.mp (hmap.symm.trans (payAt (payAt hbs.symm s3) s4))
    have hvi := evalPay (fixedTok ℤ s4.stage) (payAt (payAt (payAt hvs.symm s2) s3) s4) his'.symm
    exact payload_inj (hvi.trans ((pay_eq.mpr (hbeq.mono fun k hk => by
      rw [← hk, (hq (s1 (s2 (s3 (s4 k))))).extend_apply])).trans (payAt (payAt hev_ub s3) s4).symm))
  · rw [stamp_miss seat v b hmiss]
    have hnot : ∀ᶠ a in base s2.stage, ¬ ∃ t, es (q (s1 (s2 a))) t = bs a := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim s2.stage))).mp
        (Eventually.of_forall fun a => Classical.em (∃ t, es (q (s1 (s2 a))) t = bs a))
      apply hor.resolve_left; intro hex
      obtain ⟨t', _, ht'⟩ := reindex_of_eventually hex
      let t0 : Tags I := pack (atStage (atStage (atStage (atStage (atStage hT1 te) q) s1) s2) t') (fun a => (ht' a).choose)
      have ht0_pay : payload t0 = pay t'.stage (fun a => (ht' a).choose) := payPack _ _
      have het := evalPay (atStage (atStage (atStage hBq s1) s2) t')
        (payAt (payAt (payAt (payAt hes.symm q) s1) s2) t') ht0_pay
      exact hmiss t0 (payload_inj ((payAt hbs.symm t').trans
        ((pay_eq.mpr (Eventually.of_forall fun a => (ht' a).choose_spec.symm)).trans het.symm)))
    have h0 : payload (0 : fixed ℤ) = pay s2.stage (fun _ => (0 : ℤ)) :=
      payFixed (0 : fixed ℤ) (germ_const s2.stage (0 : ℤ)).symm
    exact payload_inj (h0.trans ((pay_eq.mpr (hnot.mono fun a ha => (Function.extend_apply' _ _ _ ha).symm)).trans hev_ub.symm))

def active : Arr Bank Pairing :=
  (StackOps.internal_ipair (internalConst Bank live) (internalId Bank)).choose

theorem active_apply (i : Bank) : ieval active i = ipair live i :=
  (congrFun (StackOps.internal_ipair (internalConst Bank live) (internalId Bank)).choose_spec i).symm

theorem active_inj : Function.Injective (ieval active) := by
  intro a b h
  rw [active_apply, active_apply] at h
  simpa only [isnd_ipair] using congrArg isnd h

def engage (p : HPerm Bank) : HPerm Pairing := raise active active_inj p

theorem engage_live (p : HPerm Bank) (i : Bank) :
    hpermApply (engage p) (ipair live i) = ipair live (hpermApply p i) := by
  rw [← active_apply i, ← active_apply (hpermApply p i)]
  exact raise_hit active active_inj p i

theorem engage_spare (p : HPerm Bank) (i : Bank) :
    hpermApply (engage p) (ipair spare i) = ipair spare i := by
  refine raise_miss p fun j h => ?_
  rw [active_apply] at h
  have hf := congrArg ifst h
  rw [ifst_ipair, ifst_ipair] at hf
  exact sides_ne hf.symm

def pointPatch : Arr Pairing Dot :=
  (StackOps.internal_ipair (internalConst Pairing first) (internalId Pairing)).choose

theorem pointPatch_apply (u : Pairing) : ieval pointPatch u = dot u :=
  (congrFun (StackOps.internal_ipair (internalConst Pairing first) (internalId Pairing)).choose_spec u).symm

theorem pointPatch_inj : Function.Injective (ieval pointPatch) := by
  intro a b h
  rw [pointPatch_apply, pointPatch_apply] at h
  unfold dot at h
  simpa only [isnd_ipair] using congrArg isnd h

theorem point_image (p : HPerm Pairing) (r : Reads) :
    himage (raise pointPatch pointPatch_inj p) (ink r) = ink (himage p r) := by
  apply hfinset_ext (dot (ipair live (hFin_of_lt (qn_pos 506000000)).choose))
  intro d
  rw [mem_himage, mem_ink_iff]
  constructor
  · rintro ⟨d0, hd0, rfl⟩
    rw [mem_ink_iff] at hd0
    obtain ⟨u, hu, rfl⟩ := hd0
    refine ⟨hpermApply p u, mem_himage.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [← pointPatch_apply u, ← pointPatch_apply (hpermApply p u)]
    exact (raise_hit pointPatch pointPatch_inj p u).symm
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_himage.mp hv
    refine ⟨dot u, (mem_ink_iff r (dot u)).mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [← pointPatch_apply u, ← pointPatch_apply (hpermApply p u)]
    exact raise_hit pointPatch pointPatch_inj p u

@[simp] theorem image_full (p : HPerm Pairing) : himage p LaunchCore.full = LaunchCore.full := by
  have : HFinite Pairing := finite_prod
  apply hfinset_ext (ipair live (hFin_of_lt (qn_pos 506000000)).choose)
  intro u
  rw [mem_himage, iff_true_intro (mem_full u), iff_true]
  exact ⟨hpermApply (hpermInv p) u, mem_full _, by rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]⟩

theorem image_one (p : HPerm Pairing) (x : Pairing) : himage p (oneSet x) = oneSet (hpermApply p x) := by
  apply hfinset_ext (hpermApply p x); intro u
  rw [mem_himage, mem_oneSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [mem_oneSet_iff.mp hi]
  · rintro rfl; exact ⟨x, mem_oneSet_iff.mpr rfl, rfl⟩

private theorem hpermApply_inj {A : Obj.{0}} (p : HPerm A) {i j : A}
    (h : hpermApply p i = hpermApply p j) : i = j := by
  have h1 := congrArg (hpermApply (hpermInv p)) h
  simpa only [← hpermApply_mul, hperm_inv_mul, hpermApply_one] using h1

theorem image_compl (p : HPerm Pairing) (r : Reads) :
    himage p (oppSet r) = oppSet (himage p r) := by
  have : HFinite Pairing := finite_prod
  apply hfinset_ext (ipair live (hFin_of_lt (qn_pos 506000000)).choose)
  intro u
  rw [mem_himage, mem_oppSet_iff, mem_himage]
  constructor
  · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
    have hji : j = i := hpermApply_inj p hij
    exact ((mem_oppSet_iff r i).mp hi) (hji ▸ hj)
  · intro hno
    refine ⟨hpermApply (hpermInv p) u, (mem_oppSet_iff r _).mpr fun hm => ?_,
      by rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]⟩
    exact hno ⟨hpermApply (hpermInv p) u, hm, by rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]⟩

end SeatKeys

/-! ## 3. `Play/Round`: Temperature Quantization -/

section PlayRound

def bucket (x : Hy ℝ) : Hy ℤ :=
  min (δz * δz) (max (-(δz * δz)) (Notch.hfloor (δ * x)))

theorem internal_bucket : IsInternal (A := fixed ℝ) (B := fixed ℤ) bucket := by
  have h1 := internalComp Notch.internal_hfloor
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y) (internalConst (fixed ℝ) δ) (internalId (fixed ℝ)))
  have h2 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => max x y)
    (internalConst (fixed ℝ) (B := fixed ℤ) (-(δz * δz))) h1
  exact ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => min x y)
    (internalConst (fixed ℝ) (B := fixed ℤ) (δz * δz)) h2

def quant {I : Obj.{0}} (v : Temp I) : IV I :=
  icomp internal_bucket.choose v

@[simp] theorem quant_apply {I : Obj.{0}} (v : Temp I) (i : I) :
    ieval (quant v) i = bucket (ieval v i) := by
  unfold quant; rw [compEval]; exact (congrFun internal_bucket.choose_spec (ieval v i)).symm

theorem internal_quant (I : Obj.{0}) : IsInternal (A := Temp I) (B := IV I) (quant (I := I)) := by
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r, bs, hbs⟩ := exists_pay ((tok_payload internal_bucket.choose).trans (arrTok (fixedTok ℝ j0) (fixedTok ℤ j0)))
  have hI' := atStage hI r
  let u : Arr (Temp I) (IV I) :=
    pack (arrTok (arrTok hI' (fixedTok ℝ r.stage)) (arrTok hI' (fixedTok ℤ r.stage)))
      (fun k (f : α (r k) → ℝ) i => bs k (f i))
  have hu_pay : payload u = pay r.stage (fun k (f : α (r k) → ℝ) i => bs k (f i)) := payPack _ _
  refine ⟨u, funext fun v => ?_⟩
  apply arr_ext; intro i
  rw [quant_apply]
  obtain ⟨q1, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok hI' (fixedTok ℝ r.stage)))
  obtain ⟨q2, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage hI' q1))
  let q := q1.comp q2
  have h1 := evalPay (arrTok (atStage hI' q1) (fixedTok ℤ q1.stage)) (payAt hu_pay q1) hvs.symm
  have h2 := evalPay (fixedTok ℤ q.stage) (payAt h1 q2) his'.symm
  have hvi := evalPay (fixedTok ℝ q.stage) (payAt hvs.symm q2) his'.symm
  have h3 := evalPay (fixedTok ℤ q.stage) (payAt hbs.symm q) hvi
  rw [congrFun internal_bucket.choose_spec (ieval v i)]
  exact payload_inj (h3.trans h2.symm)

def point {I : Obj.{0}} (v : IV I) : Temp I :=
  let hdiv := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x / y)
    (internal_hintToReal (internalId (fixed ℤ))) (internalConst (fixed ℤ) (B := fixed ℝ) δ)
  icomp hdiv.choose v

@[simp] theorem point_apply {I : Obj.{0}} (v : IV I) (i : I) :
    ieval (point v) i = hintToReal (ieval v i) / δ := by
  unfold point; rw [compEval]
  have h := (congrFun (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x / y)
    (internal_hintToReal (internalId (fixed ℤ))) (internalConst (fixed ℤ) (B := fixed ℝ) δ)).choose_spec (ieval v i)).symm
  exact h

def changeBy {I : Obj.{0}} (v w : IV I) : IV I :=
  (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y) (internal_eval v) (internal_eval w)).choose

@[simp] theorem change_apply {I : Obj.{0}} (v w : IV I) (i : I) :
    ieval (changeBy v w) i = ieval v i - ieval w i :=
  (congrFun (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y)
    (internal_eval v) (internal_eval w)).choose_spec i).symm

theorem δz_real : hintToReal δz = δ := by
  unfold δz δ; exact nat_z_real _

theorem δ_pos : (0 : Hy ℝ) < δ :=
  lt_of_lt_of_le (by norm_num) (q_ge_two 503500000)

private theorem hintToReal_mul_LP (a b : Hy ℤ) :
    hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) =
    hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => Int.cast_mul (fa k) (fb k))

theorem bucket_bound (x : Hy ℝ) : |hintToReal (bucket x)| ≤ δ * δ := by
  unfold bucket
  have hsq_nn : -(δz * δz) ≤ δz * δz := by
    rw [← hintToReal_le_iff, int_neg, hintToReal_mul_LP, δz_real]
    nlinarith only [δ_pos]
  have h1 : -(δz * δz) ≤ min (δz * δz) (max (-(δz * δz)) (Notch.hfloor (δ * x))) :=
    le_min hsq_nn (le_max_left _ _)
  have h2 : min (δz * δz) (max (-(δz * δz)) (Notch.hfloor (δ * x))) ≤ δz * δz := min_le_left _ _
  have hr1 := hintToReal_mono h1
  have hr2 := hintToReal_mono h2
  rw [int_neg, hintToReal_mul_LP, δz_real] at hr1
  rw [hintToReal_mul_LP, δz_real] at hr2
  exact abs_le.mpr ⟨hr1, hr2⟩

theorem bucket_close {x : Hy ℝ} (m : accuracy.Mod x) :
    W1.AlmostEq accuracy.v x (hintToReal (bucket x) / δ) := by
  have hlt : |x| ≤ δ - 1 := by
    have hm1 : accuracy.Mod (|x| + 1) := mod_add (mod_abs m) (mod_one _)
    have hbd := q_bound (i := 503000000) (j := 503500000) (hi := by omega) (by omega) hm1
    have hnn : 0 ≤ |x| + 1 := by linarith only [abs_nonneg x]
    rw [abs_of_nonneg hnn] at hbd
    change |x| + 1 ≤ δ at hbd
    linarith only [hbd]
  have hpos := Notch.pos (δ * x)
  have hfl_bd : -(δ * δ) ≤ hintToReal (Notch.hfloor (δ * x)) ∧
      hintToReal (Notch.hfloor (δ * x)) ≤ δ * δ := by
    have hax := abs_le.mp hlt
    have hδ2 : (2 : Hy ℝ) ≤ δ := q_ge_two 503500000
    constructor
    · nlinarith only [hpos.2, hax.1, hδ2]
    · nlinarith only [hpos.1, hax.2, hδ2]
  have hfl_int : -(δz * δz) ≤ Notch.hfloor (δ * x) ∧ Notch.hfloor (δ * x) ≤ δz * δz := by
    constructor
    · rw [← hintToReal_le_iff, int_neg, hintToReal_mul_LP, δz_real]; exact hfl_bd.1
    · rw [← hintToReal_le_iff, hintToReal_mul_LP, δz_real]; exact hfl_bd.2
  have hbeq : bucket x = Notch.hfloor (δ * x) := by
    unfold bucket; rw [max_eq_right hfl_int.1, min_eq_right hfl_int.2]
  rw [hbeq]
  have hdiff : |x - hintToReal (Notch.hfloor (δ * x)) / δ| ≤ δ⁻¹ := by
    have hδ := δ_pos
    rw [abs_le]
    constructor
    · have h1 : hintToReal (Notch.hfloor (δ * x)) / δ ≤ x := (div_le_iff₀ hδ).mpr (by linarith only [hpos.1])
      linarith only [h1, inv_nonneg.mpr hδ.le]
    · have h1 : x - hintToReal (Notch.hfloor (δ * x)) / δ ≤ 1 / δ := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hδ]; linarith only [hpos.2]
      rwa [one_div] at h1
  have hacc_gr : W1.Grow (Q 503000000) accuracy.v 1 :=
    (scaleOf_mod (W3.XTR.qBelow 503000000 (by omega))).mp (ErXtrClean.XTR.Lab.scale_moderate accuracy)
  have hmδ : W1.Much accuracy.v δ⁻¹ 1 :=
    much_change hacc_gr (q_inv_much_of_lt (i := 503000000) (j := 503500000) (by omega))
  exact much_of_abs_le hmδ (hdiff.trans (le_abs_self _))

private theorem hfloor_int (z : Hy ℤ) : Notch.hfloor (hintToReal z) = z := by
  obtain ⟨st, fz, rfl⟩ := hy_single_germ z
  rw [hintToReal, Notch.hfloor, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => Int.floor_intCast (fz k))

@[simp] theorem bucket_zero : bucket 0 = 0 := by
  unfold bucket
  rw [mul_zero, show (0 : Hy ℝ) = hintToReal 0 from by change std (0 : ℝ) = hyMap (fun z : ℤ => (z : ℝ)) (std 0); rw [hyMap_std, Int.cast_zero],
    hfloor_int]
  have h0 : (0 : Hy ℤ) ≤ δz * δz := by
    rw [← hintToReal_le_iff, hintToReal_mul_LP, δz_real,
      show hintToReal 0 = 0 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]]
    nlinarith only [δ_pos]
  have hneg : -(δz * δz) ≤ 0 := by
    rw [← hintToReal_le_iff, int_neg, hintToReal_mul_LP, δz_real,
      show hintToReal 0 = 0 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]]
    nlinarith only [δ_pos]
  rw [max_eq_right hneg, min_eq_right h0]

@[simp] theorem bucket_one : bucket 1 = δz := by
  unfold bucket
  rw [mul_one, ← δz_real, hfloor_int]
  have hδ2 : (2 : Hy ℝ) ≤ δ := q_ge_two 503500000
  have hlo : -(δz * δz) ≤ δz := by
    rw [← hintToReal_le_iff, int_neg, hintToReal_mul_LP, δz_real]; nlinarith only [hδ2]
  have hhi : δz ≤ δz * δz := by
    rw [← hintToReal_le_iff, hintToReal_mul_LP, δz_real]; nlinarith only [hδ2]
  rw [max_eq_right hlo, min_eq_right hhi]

@[simp] theorem bucket_neg : bucket (-1) = -δz := by
  unfold bucket
  rw [mul_neg, mul_one, ← δz_real, ← int_neg, hfloor_int]
  have hδ2 : (2 : Hy ℝ) ≤ δ := q_ge_two 503500000
  have hlo : -(δz * δz) ≤ -δz := by
    rw [← hintToReal_le_iff, int_neg, int_neg, hintToReal_mul_LP, δz_real]; nlinarith only [hδ2]
  have hhi : -δz ≤ δz * δz := by
    rw [← hintToReal_le_iff, int_neg, hintToReal_mul_LP, δz_real]; nlinarith only [hδ2]
  rw [max_eq_right hlo, min_eq_right hhi]

theorem point_near {I : Obj.{0}} {v : Temp I} (m : ∀ i : I, accuracy.Mod (ieval v i)) (i : I) :
    W1.AlmostEq accuracy.v (ieval v i) (ieval (point (quant v)) i) := by
  rw [point_apply, quant_apply]; exact bucket_close (m i)

theorem stamp_valid {I : Obj.{0}} (seat : Seating I) (v : Temp I) :
    Valid (stamp seat (quant v)) := by
  intro b
  have hcap : δ * δ ≤ hnatToReal cap := by
    have h2 : (W3.XTR.qScale 503500001 (by omega)).Mod (δ * δ) :=
      mod_mul (q_mod (by omega)) (q_mod (by omega))
    exact (le_abs_self _).trans (q_bound (i := 503500001) (j := 503600000) (hi := by omega) (by omega) h2)
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, isnd_ipair, quant_apply]
    exact (bucket_bound (ieval v i)).trans hcap
  · rw [stamp_miss seat _ _ k]
    have hz : hintToReal 0 = 0 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]
    rw [hz, abs_zero]; exact real_nat_nn cap

theorem stamp_change_valid {I : Obj.{0}} (seat : Seating I) (v w : Temp I) :
    Valid (stamp seat (changeBy (quant v) (quant w))) := by
  intro b
  have hcap : 2 * (δ * δ) ≤ hnatToReal cap := by
    have h2 : (W3.XTR.qScale 503500001 (by omega)).Mod (2 * (δ * δ)) :=
      mod_mul (mod_two _) (mod_mul (q_mod (by omega)) (q_mod (by omega)))
    exact (le_abs_self _).trans (q_bound (i := 503500001) (j := 503600000) (hi := by omega) (by omega) h2)
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, isnd_ipair, change_apply, quant_apply, quant_apply, hintToReal_sub]
    have h1 := bucket_bound (ieval v i)
    have h2 := bucket_bound (ieval w i)
    have htri := abs_sub (hintToReal (bucket (ieval v i))) (hintToReal (bucket (ieval w i)))
    linarith only [h1, h2, htri, hcap]
  · rw [stamp_miss seat _ _ k]
    have hz : hintToReal 0 = 0 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]
    rw [hz, abs_zero]; exact real_nat_nn cap

theorem stamp_change {I : Obj.{0}} (seat : Seating I) (v w : IV I) (b : Bank) :
    ieval (stamp seat v) b = ieval (stamp seat w) b + ieval (stamp seat (changeBy v w)) b := by
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, stamp_hit, stamp_hit, isnd_ipair, change_apply]; ring
  · rw [stamp_miss seat _ _ k, stamp_miss seat _ _ k, stamp_miss seat _ _ k, add_zero]

theorem tempZero_apply {I : Obj.{0}} (i : I) : ieval (tempZero I) i = 0 := by
  unfold tempZero; exact const_eval (std (0 : ℝ)) i

theorem stamp_zero {I : Obj.{0}} (seat : Seating I) (b : Bank) :
    ieval (stamp seat (quant (tempZero I))) b = 0 := by
  rcases bank_cases seat b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, isnd_ipair, quant_apply, tempZero_apply, bucket_zero]
  · exact stamp_miss seat _ _ k

theorem spin_apply {I : Obj.{0}} (p : HPerm I) (v : Temp I) (i : I) :
    ieval (spin p v) (hpermApply p i) = ieval v i := by
  unfold spin; dsimp only
  let a := obj_single_tok I
  have hI := a.choose_spec.choose_spec
  let tp := exists_pay ((tok_payload p).trans (permTok hI))
  let tv := exists_pay ((tok_payload v).trans (arrTok (atStage hI tp.choose) (fixedTok ℝ tp.choose.stage)))
  have hsp_pay : payload (pack (arrTok (atStage (atStage hI tp.choose) tv.choose) (fixedTok ℝ tv.choose.stage))
      (fun k x => tv.choose_spec.choose k ((tp.choose_spec.choose (tv.choose k)).symm x))) =
      pay tv.choose.stage (fun k x => tv.choose_spec.choose k ((tp.choose_spec.choose (tv.choose k)).symm x)) :=
    payPack _ _
  obtain ⟨q, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage (atStage hI tp.choose) tv.choose))
  have hpi := PlayBand.permPay (payAt (payAt tp.choose_spec.choose_spec.symm tv.choose) q) his'.symm
  have h1 := evalPay (fixedTok ℝ q.stage) (payAt hsp_pay q) hpi
  have h2 := evalPay (fixedTok ℝ q.stage) (payAt tv.choose_spec.choose_spec.symm q) his'.symm
  exact payload_inj (h1.trans ((pay_eq.mpr (Eventually.of_forall fun k => by
    rw [Equiv.symm_apply_apply])).trans h2.symm))

theorem stamp_moves {I : Obj.{0}} (seat : Seating I) (p : HPerm I) (v : Temp I) (b : Bank) :
    ieval (stamp seat (quant (spin p v))) (hpermApply (bankSpin seat p) b) =
      ieval (stamp seat (quant v)) b :=
  stamp_spin seat p _ _ (fun i => by rw [quant_apply, quant_apply, spin_apply]) b

end PlayRound

/-! ## 4. `Play/Line` & `Play/Linear`: Active-Bank Linear Programs -/

section PlayLine
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

abbrev sign : Bit → Hy ℝ := signVal
@[simp] theorem sign_plus : sign plus = 1 := signVal_plus
@[simp] theorem sign_minus : sign minus = -1 := signVal_minus
theorem sign_rev (s : Bit) : sign (rev s) = -sign s := signVal_rev s

def stepGain (g : Gain) (x : Hy ℤ) : Gain where
  val := g.val * |hintToReal (cellVal (entr x))|
  nn := mul_nonneg g.nn (abs_nonneg _)
  small := by
    have hbd := cellVal_le (entr x)
    have hmod_cap : polish.Mod (hnatToReal cap + 1) :=
      mod_add (q_mod (i := 503600000) (j := 509000000) (hj := by omega) (by omega)) (mod_one _)
    have hmod_x : polish.Mod |hintToReal (cellVal (entr x))| :=
      mod_of_abs_le hmod_cap (by
        rw [abs_abs, abs_of_nonneg (show 0 ≤ hnatToReal cap + 1 by linarith only [real_nat_nn cap])]
        exact hbd)
    exact mod_mul g.small hmod_x

def turn (s : Bit) (x : Hy ℤ) : Bit := side (entr x) s

theorem stepGain_val (g : Gain) {x : Hy ℤ} (h : |hintToReal x| ≤ hnatToReal cap) :
    (stepGain g x).val = g.val * |hintToReal x| := by
  unfold stepGain; dsimp only; rw [cellVal_entr h]

theorem vector (g : Gain) (s : Bit) {x : Hy ℤ} (h : |hintToReal x| ≤ hnatToReal cap) :
    (stepGain g x).val * sign (turn s x) = sign s * (g.val * hintToReal x) := by
  rw [stepGain_val g h]
  unfold turn side
  rw [cellVal_entr h]
  have hz0 : hintToReal 0 = 0 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]
  by_cases hneg : x < 0
  · have hnegR : hintToReal x < 0 := by
      have hle : hintToReal x ≤ 0 := by rw [← hz0]; exact hintToReal_mono hneg.le
      have hne : hintToReal x ≠ 0 := by
        intro heq; apply hneg.ne; rw [← hz0] at heq
        exact le_antisymm (hintToReal_le_iff.mp heq.le) (hintToReal_le_iff.mp heq.symm.le)
      exact lt_of_le_of_ne hle hne
    rw [ite_eq_left ⟨entr_ne_variance x, hneg⟩, sign_rev, abs_of_neg hnegR]; ring
  · have hnnR : 0 ≤ hintToReal x := by
      rw [← hz0]; exact hintToReal_mono (not_lt.mp hneg)
    rw [ite_eq_right (fun hc => hneg hc.2), abs_of_nonneg hnnR]; ring

end PlayLine
end LaunchPack

namespace PlayDeck.Deck
open LaunchPack

section LineAndLinear
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def line (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (j : Hy ℕ) : E.Ray :=
  (g * cool).on (d.path live (linear v) s j)

def cell (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (i : Bank) : E.Ray :=
  (stepGain g (ieval v i)).on (d.X (ipair live i) (turn s (ieval v i)))

theorem line_run (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (j : Hy ℕ) :
    d.line g v s j = g.on (d.run live v s j) := by
  rw [line, Gain.mul_on, Deck.run]

theorem line_beam (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (j : Hy ℕ) :
    d.bay.Beam (d.line g v s j) (d.line g v (rev s) j) :=
  (g * cool).beam (d.path_wave live (linear v) s j).beam

theorem cell_span (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (i : Bank) :
    d.bay.Span (d.cell g v s i) :=
  (stepGain g (ieval v i)).span (d.X_beam (ipair live i) (turn s (ieval v i))).span

omit [PlayerDials.Deep G] in
private theorem flagRescore_congr_LP {V : C.Obj} (X : Flag V) {f g : Hy ℝ → Hy ℝ}
    (hf_m : Monotone f) (hg_m : Monotone g)
    (hf_mod : ∀ {x}, G.Mod x → G.Mod (f x)) (hg_mod : ∀ {x}, G.Mod x → G.Mod (g x))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p)))
    (hg_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => g (a p)))
    (hfg : ∀ x, f x = g x) :
    flagRescore X f hf_m hf_mod hf_int = flagRescore X g hg_m hg_mod hg_int := by
  have heq : f = g := funext hfg
  subst heq; rfl

theorem cell_eq (d : Deck E) (g : Gain) (v : Weights) (s : Bit) :
    d.cell g v s = fun i => (g * cool).on (d.atom live (linear v) s i) := by
  funext i
  apply Ray.ext; intro w
  unfold cell atom Deck.a Deck.X Gain.on Ray.bend turn
  rw [linear_apply]
  dsimp only
  rw [flagRescore_comp, flagRescore_comp]
  refine flagRescore_congr_LP _ _ _ _ _ _ _ fun x => ?_
  change (stepGain g (ieval v i)).val * (cool.val * x) =
    (g.val * cool.val) * (effect (entr (ieval v i)) s x)
  unfold stepGain effect
  rw [ite_eq_right (entr_ne_variance (ieval v i))]
  ring

theorem cell_zero (d : Deck E) (g : Gain) {v : Weights} (s : Bit) (i : Bank) (z : ieval v i = 0) :
    d.cell g v s i = 0 := by
  apply Ray.ext; intro w
  unfold cell Gain.on Ray.bend; rw [z]; dsimp only
  have hz : hintToReal 0 = 0 := by change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std, Int.cast_zero]
  have hsg : (stepGain g 0).val = 0 := by
    rw [stepGain_val g (by rw [hz, abs_zero]; exact real_nat_nn cap), hz, abs_zero, mul_zero]
  apply R12EngineLift.Flag.ext; intro t
  change (flagRescore (d.X (ipair live i) (turn s 0) w) ((stepGain g 0).curve G).run _ _ _).cut t =
    if t ≤ 0 then (⊤ : (E.V w).Sub) else ⊥
  have hrun (x : Hy ℝ) : ((stepGain g 0).curve G).run x = 0 := by
    change (stepGain g 0).val * x = 0; rw [hsg, zero_mul]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    apply le_antisymm le_top
    have hlow : (d.X (ipair live i) (turn s 0) w).cut (-W1.horizonH) = ⊤ :=
      R12EngineLift.XTR.Lab.horizon_low (C := C) _
    rw [← hlow]
    exact le_cut_flagRescore (by rw [hrun]; exact ht)
  · rw [ite_eq_right ht]
    apply le_antisymm _ bot_le
    refine cut_flagRescore_le.mpr fun a ha => ?_
    rw [hrun] at ha; exact (ht ha).elim

variable {d : Deck E}

theorem Plays.line (p : d.Plays) (g : Gain) (v : Weights) (s : Bit) :
    Fold (peak G) (d.cell g v s) (d.line g v s) := by
  rw [d.cell_eq]
  exact (g * cool).fold (p.fold live (linear v) s)

theorem Plays.sheet (p : d.Plays) (g : Gain) (v : Weights) (s : Bit) :
    d.bay.Score (small_bank G) (d.cell g v s) (d.line g v s N) :=
  (p.line g v s).score (Deck.bank_mod_deep G) (smallCard G) (fun _ => d.cell_span g v s _)

theorem Plays.finish (p : d.Plays) (g : Gain) (v : Weights) (s : Bit) {n : Hy ℕ} (le : n ≤ N)
    (short : ∀ i : Bank, n ≤ hval i → ieval v i = 0) :
    Ray.Near (peak G) (d.line g v s N) (d.line g v s n) := by
  have y := (p.line g v s).score_at (Deck.bank_mod_deep G) (smallCard G) (fun _ => d.cell_span g v s _) n le
  have eq : Fold.mask (d.cell g v s) n = d.cell g v s := by
    funext i; unfold Fold.mask; split_ifs with hlt
    · rfl
    · exact (d.cell_zero g s i (short i (not_lt.mp hlt))).symm
  rw [eq] at y
  exact Bay.match_values (p.sheet g v s) y (fun _ _ => almostEq_refl (peak G).val _)

theorem cell_pair (g : Gain) (s : Bit) (i : Bank) {v : Weights} (ok : Valid v)
    {Z : E.Ray} (z : d.bay.Cal Z) :
    W1.AlmostEq (peak G).val ((d.cell g v s i).pair Z).val
      (res G (sign s * (g.val * hintToReal (ieval v i))) * (d.X (ipair live i) plus).pair Z).val := by
  unfold cell; rw [Gain.pair, ← vector g s (ok i)]
  have hm_sg : G.Mod (stepGain g (ieval v i)).val := (stepGain g (ieval v i)).mod G
  have he := (d.X_beam (ipair live i) plus).splits z
  rw [rev_plus, Ray.Splits, Ray.pair_comm Z, Ray.pair_comm Z] at he
  rcases signs (turn s (ieval v i)) with k | k
  · rw [k, sign_plus, mul_one]; exact almostEq_refl (peak G).val _
  · rw [k, sign_minus, mul_neg_one]
    have hneg : res G (-(stepGain g (ieval v i)).val) = -(stepGain g (ieval v i)).cash G := by
      unfold Gain.cash; exact res_neg_of_mod hm_sg
    rw [hneg, neg_mul]
    have hsum : (stepGain g (ieval v i)).cash G * (d.X (ipair live i) minus).pair Z -
        -((stepGain g (ieval v i)).cash G * (d.X (ipair live i) plus).pair Z) =
        ((d.X (ipair live i) plus).pair Z + (d.X (ipair live i) minus).pair Z) * (stepGain g (ieval v i)).cash G := by ring
    have hgr : W1.Grow (peak G).val ((stepGain g (ieval v i)).cash G).val 1 :=
      (stepGain g (ieval v i)).grow_peak G
    have hhe : W1.Much (peak G).val ((d.X (ipair live i) plus).pair Z + (d.X (ipair live i) minus).pair Z).val 1 := by
      simpa only [sub_zero] using (show W1.Much (peak G).val (((d.X (ipair live i) plus).pair Z + (d.X (ipair live i) minus).pair Z).val - 0) 1 from he)
    have h2 : W1.Much (peak G).val ((stepGain g (ieval v i)).cash G * (d.X (ipair live i) minus).pair Z -
        -((stepGain g (ieval v i)).cash G * (d.X (ipair live i) plus).pair Z)).val 1 := by
      rw [hsum]
      exact much_mul_res_grow_L hhe hgr
    exact almostEq_of_res_sub_L h2

private theorem cell_pair_approx (d : Deck E) (g : Gain) (v : Weights) (s : Bit) (Z : E.Ray) :
    ∃ u, Approx (I := Bank) (fun i => (d.cell g v s i).pair Z) u := by
  let _ : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  rw [d.cell_eq]
  exact ((g * cool).legal_on (d.legal_atom_bank live (linear v) s)).pair_approx Z

theorem Plays.line_eq (p : d.Plays) {g h : Gain} {v w : Weights} {s t : Bit}
    (ov : Valid v) (ow : Valid w)
    (e : ∀ i : Bank, sign s * (g.val * hintToReal (ieval v i)) = sign t * (h.val * hintToReal (ieval w i))) :
    Ray.Near (peak G) (d.line g v s N) (d.line h w t N) := by
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  refine Bay.Cal.ext (d.line_beam g v s N).fst (d.line_beam h w t N).fst fun Z z => ?_
  have hk : W1.AlmostEq (peak G).val
      (hsum (I := Bank) (fun i => (d.cell g v s i).pair Z)).val
      (hsum (I := Bank) (fun i => (d.cell h w t i).pair Z)).val := by
    refine PlayBand.almostEq_hsum (small_bank G) (smallCard G)
      (d.cell_pair_approx g v s Z) (d.cell_pair_approx h w t Z) fun i => ?_
    have m := cell_pair g s i ov z
    rw [e i] at m
    exact almostEq_trans_L m (almostEq_symm_L (cell_pair h t i ow z))
  exact almostEq_trans_L ((p.sheet g v s).eq z) (almostEq_trans_L hk (almostEq_symm_L ((p.sheet h w t).eq z)))

theorem Plays.line_zero (p : d.Plays) (g : Gain) (s : Bit) {v : Weights} (e : ∀ i : Bank, ieval v i = 0) :
    Ray.Near (peak G) (d.line g v s N) 0 := by
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  refine Bay.Cal.ext (d.line_beam g v s N).fst Bay.Cal.zero fun Z z => ?_
  have hk : hsum (I := Bank) (fun i => (d.cell g v s i).pair Z) = 0 := by
    have hf : (fun i : Bank => (d.cell g v s i).pair Z) = fun _ => 0 :=
      funext fun i => by rw [d.cell_zero g s i (e i), Ray.zero_pair]
    rw [hf, hsum_zero (small_bank G)]
  have h1 := (p.sheet g v s).eq z
  rw [hk] at h1
  rw [Ray.zero_pair]
  exact h1

theorem Plays.line_add (p : d.Plays) (g : Gain) {u v w : Weights}
    (ou : Valid u) (ov : Valid v) (ow : Valid w)
    (e : ∀ i : Bank, ieval u i = ieval v i + ieval w i) :
    Ray.Near (peak G) (d.line g u plus N) (d.line g v plus N + d.line g w plus N) := by
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have vc := (d.line_beam g v plus N).fst
  have wc := (d.line_beam g w plus N).span
  refine Bay.Cal.ext (d.line_beam g u plus N).fst (vc.add wc.cal) fun Z z => ?_
  have hk : W1.AlmostEq (peak G).val
      (hsum (I := Bank) (fun i => (d.cell g u plus i).pair Z)).val
      (hsum (I := Bank) (fun i => (d.cell g v plus i).pair Z) +
       hsum (I := Bank) (fun i => (d.cell g w plus i).pair Z)).val := by
    rw [← hsum_add (small_bank G) (d.cell_pair_approx g v plus Z) (d.cell_pair_approx g w plus Z)]
    refine PlayBand.almostEq_hsum (small_bank G) (smallCard G)
      (d.cell_pair_approx g u plus Z)
      (approx_add (d.cell_pair_approx g v plus Z) (d.cell_pair_approx g w plus Z)) fun i => ?_
    have ha := cell_pair g plus i ou z
    have hmv : G.Mod (sign plus * (g.val * hintToReal (ieval v i))) := by
      rw [sign_plus, one_mul]
      exact mod_mul (g.mod G) (mod_of_abs_le (q_mod_deep (i := 503600000) (by omega))
        (by rw [abs_of_nonneg (real_nat_nn cap)]; exact ov i))
    have hmw : G.Mod (sign plus * (g.val * hintToReal (ieval w i))) := by
      rw [sign_plus, one_mul]
      exact mod_mul (g.mod G) (mod_of_abs_le (q_mod_deep (i := 503600000) (by omega))
        (by rw [abs_of_nonneg (real_nat_nn cap)]; exact ow i))
    have hc : res G (sign plus * (g.val * hintToReal (ieval u i))) =
        res G (sign plus * (g.val * hintToReal (ieval v i))) +
        res G (sign plus * (g.val * hintToReal (ieval w i))) := by
      rw [e i, hintToReal_add, mul_add, mul_add, res_add_of_mod hmv hmw]
    rw [hc, add_mul] at ha
    have hv := cell_pair g plus i ov z
    have hw := cell_pair g plus i ow z
    have hsum_vw : W1.AlmostEq (peak G).val
        (res G (sign plus * (g.val * hintToReal (ieval v i))) * (d.X (ipair live i) plus).pair Z +
         res G (sign plus * (g.val * hintToReal (ieval w i))) * (d.X (ipair live i) plus).pair Z).val
        ((d.cell g v plus i).pair Z + (d.cell g w plus i).pair Z).val := by
      have h1 := res_sub_of_almostEq_L (almostEq_symm_L hv)
      have h2 := res_sub_of_almostEq_L (almostEq_symm_L hw)
      have hm := much_add_res_L h1 h2
      have hring : (res G (sign plus * (g.val * hintToReal (ieval v i))) * (d.X (ipair live i) plus).pair Z - (d.cell g v plus i).pair Z) +
          (res G (sign plus * (g.val * hintToReal (ieval w i))) * (d.X (ipair live i) plus).pair Z - (d.cell g w plus i).pair Z) =
          (res G (sign plus * (g.val * hintToReal (ieval v i))) * (d.X (ipair live i) plus).pair Z +
           res G (sign plus * (g.val * hintToReal (ieval w i))) * (d.X (ipair live i) plus).pair Z) -
          ((d.cell g v plus i).pair Z + (d.cell g w plus i).pair Z) := by ring
      rw [hring] at hm
      exact almostEq_of_res_sub_L hm
    exact almostEq_trans_L ha hsum_vw
  have h1 := (p.sheet g u plus).eq z
  have h2 := (p.sheet g v plus).eq z
  have h3 := (p.sheet g w plus).eq z
  have h4 := wc.add_pair vc z
  have hsum23 : W1.AlmostEq (peak G).val
      (hsum (I := Bank) (fun i => (d.cell g v plus i).pair Z) + hsum (I := Bank) (fun i => (d.cell g w plus i).pair Z)).val
      ((d.line g v plus N).pair Z + (d.line g w plus N).pair Z).val := by
    have ha := res_sub_of_almostEq_L (almostEq_symm_L h2)
    have hb := res_sub_of_almostEq_L (almostEq_symm_L h3)
    have hm := much_add_res_L ha hb
    have hring : (hsum (I := Bank) (fun i => (d.cell g v plus i).pair Z) - (d.line g v plus N).pair Z) +
        (hsum (I := Bank) (fun i => (d.cell g w plus i).pair Z) - (d.line g w plus N).pair Z) =
        (hsum (I := Bank) (fun i => (d.cell g v plus i).pair Z) + hsum (I := Bank) (fun i => (d.cell g w plus i).pair Z)) -
        ((d.line g v plus N).pair Z + (d.line g w plus N).pair Z) := by ring
    rw [hring] at hm
    exact almostEq_of_res_sub_L hm
  exact almostEq_trans_L h1 (almostEq_trans_L hk (almostEq_trans_L hsum23 (almostEq_symm_L h4)))

end LineAndLinear
end PlayDeck.Deck

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
