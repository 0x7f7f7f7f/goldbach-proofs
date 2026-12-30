import Conjectures.Bsd.S1P751XtrLiveScores.M07a1PlayDeck

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Page, Play/Atom, Play/Deck, Play/Gain, Play/Numbers, Play/First (part 2). -/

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
open W3.XTR (Bit hpermApply accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open DpCore LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials
open scoped Classical

namespace PlayDeck

/-! ## 3. `Play/Page`: Instructions, Programs, and Token Names -/

section PlayPage

/-- Special variance instruction: last element `cap + cap + 1` of `Cell = HFin (cap + cap + 1 + 1)`. -/
def variance : Cell :=
  (hFin_of_lt (nat_lt_succ (cap + cap + 1))).choose

theorem variance_val : hval variance = cap + cap + 1 :=
  (hFin_of_lt (nat_lt_succ (cap + cap + 1))).choose_spec

/-- Integer value of a `Cell` (`(c.val : ℤ) - cap`). -/
def cellVal (c : Cell) : Hy ℤ := hnatToInt (hval c) - hnatToInt cap

theorem internal_cellVal : IsInternal (A := Cell) (B := fixed ℤ) cellVal :=
  ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
    (unaryInternalP (fun n : ℕ => (n : ℤ)) (hval_internal _))
    (internalConst Cell (B := fixed ℤ) (hnatToInt cap))

private theorem entr_lt (x : Hy ℤ) :
    min (hyMap Int.toNat (x + hnatToInt cap)) (cap + cap) < cap + cap + 1 + 1 := by
  obtain ⟨j, fx, fc, hfx, hfc⟩ := hy_pair_germ x cap
  rw [← hfx, ← hfc]
  have h1 : hnatToInt (germ j fc) = germ j (fun k => (fc k : ℤ)) := hyMap_germ _ _ _
  have h2 : germ j fc + germ j fc = germ j (fun k => fc k + fc k) := hyMap₂_germ (· + ·) _ _ _
  have h1_nat : (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) := (germ_const _ _).symm
  rw [h1, h2]
  change hyPred₂ (· < ·) (hyMap₂ min (hyMap Int.toNat (hyMap₂ (· + ·) _ _)) _)
    (hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _)
  rw [h1_nat, hyMap₂_germ (· + ·), hyMap_germ, hyMap₂_germ min, hyMap₂_germ (· + ·), hyMap₂_germ (· + ·), hyPred₂_iff]
  exact Eventually.of_forall fun k => by omega

/-- Encode an integer `x` into `Cell` (clamped to `[-cap, cap]`). -/
def entr (x : Hy ℤ) : Cell :=
  (hFin_of_lt (entr_lt x)).choose

theorem entr_val (x : Hy ℤ) : hval (entr x) = min (hyMap Int.toNat (x + hnatToInt cap)) (cap + cap) :=
  (hFin_of_lt (entr_lt x)).choose_spec

theorem internal_entr : IsInternal (A := fixed ℤ) (B := Cell) entr := by
  obtain ⟨j, fc, hfc⟩ := hy_single_germ cap
  have hcap2 : cap + cap + 1 + 1 = germ j (fun k => fc k + fc k + 1 + 1) := by
    rw [← hfc, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    change hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _) _ = _
    rw [hyMap₂_germ (· + ·), hyMap₂_germ (· + ·), hyMap₂_germ (· + ·)]
  let u : Arr (fixed ℤ) Cell :=
    pack (arrTok (fixedTok ℤ j) (fin_token hcap2))
      (fun k (x : ℤ) => (⟨min (x + (fc k : ℤ)).toNat (fc k + fc k), by omega⟩ : Fin (fc k + fc k + 1 + 1)))
  have hu_pay : payload u = pay j
      (fun k (x : ℤ) => (⟨min (x + (fc k : ℤ)).toNat (fc k + fc k), by omega⟩ : Fin (fc k + fc k + 1 + 1))) := payPack _ _
  refine ⟨u, funext fun x => ?_⟩
  apply hFin_val_inj
  rw [entr_val]
  obtain ⟨q, fx, hfx⟩ := exists_pay ((tok_payload (I := fixed ℤ) x).trans (fixedTok ℤ j))
  have hx_eq : x = germ q.stage fx := fixedPay (x := (x : fixed ℤ)) hfx.symm
  have hev := evalPay (fin_token (reindexNat hcap2 q)) (payAt hu_pay q) hfx.symm
  rw [valPay (reindexNat hcap2 q) hev, hx_eq, reindexGermP hfc.symm q]
  symm
  change germ q.stage _ = hyMap₂ min (hyMap Int.toNat (hyMap₂ (· + ·) _ (hyMap (fun n : ℕ => (n : ℤ)) _))) (hyMap₂ (· + ·) _ _)
  rw [hyMap_germ, hyMap₂_germ (· + ·), hyMap_germ, hyMap₂_germ (· + ·), hyMap₂_germ min]

theorem cellVal_le (c : Cell) : |hintToReal (cellVal c)| ≤ hnatToReal cap + 1 := by
  have hlt : hval c < cap + cap + 1 + 1 := hFin_val_lt c
  obtain ⟨j, fv, fc, hfv, hfc⟩ := hy_pair_germ (hval c) cap
  have hlt' : ∀ᶠ k in base j, fv k < fc k + fc k + 1 + 1 := by
    rw [← hfv, ← hfc, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at hlt
    change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _) _) at hlt
    rw [hyMap₂_germ (· + ·), hyMap₂_germ (· + ·), hyMap₂_germ (· + ·), hyPred₂_iff] at hlt
    exact hlt
  unfold cellVal
  rw [← hfv, ← hfc, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  change hyPred₂ (· ≤ ·)
    (hyMap₂ max (hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· - ·) (hyMap (fun n : ℕ => (n : ℤ)) _) (hyMap (fun n : ℕ => (n : ℤ)) _)))
      (hyMap Neg.neg (hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· - ·) (hyMap (fun n : ℕ => (n : ℤ)) _) (hyMap (fun n : ℕ => (n : ℤ)) _)))))
    (hyMap₂ (· + ·) (hyMap (fun n : ℕ => (n : ℝ)) _) _)
  rw [hyMap_germ, hyMap_germ, hyMap₂_germ (· - ·), hyMap_germ, hyMap_germ, hyMap₂_germ max,
    hyMap_germ, hyMap₂_germ (· + ·), hyPred₂_iff]
  exact hlt'.mono fun k hk => by
    have h1 : (|(fv k : ℝ) - (fc k : ℝ)| : ℝ) ≤ (fc k : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [show (fv k : ℝ) ≤ 2 * (fc k : ℝ) + 1 by exact_mod_cast (show fv k ≤ 2 * fc k + 1 by omega), show (0 : ℝ) ≤ (fv k : ℝ) from Nat.cast_nonneg _]
    simpa [abs] using h1

theorem cellVal_entr {x : Hy ℤ} (h : |hintToReal x| ≤ hnatToReal cap) : cellVal (entr x) = x := by
  unfold cellVal; rw [entr_val]
  obtain ⟨j, fx, fc, hfx, hfc⟩ := hy_pair_germ x cap
  have h' : ∀ᶠ k in base j, |(fx k : ℝ)| ≤ (fc k : ℝ) := by
    rw [← hfx, ← hfc] at h
    change hyPred₂ (· ≤ ·) (hyMap₂ max (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap Neg.neg (hyMap (fun z : ℤ => (z : ℝ)) _)))
      (hyMap (fun n : ℕ => (n : ℝ)) _) at h
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ max, hyMap_germ, hyPred₂_iff] at h
    exact h
  rw [← hfx, ← hfc]
  change hyMap₂ (· - ·) (hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ min (hyMap Int.toNat (hyMap₂ (· + ·) _ (hyMap (fun n : ℕ => (n : ℤ)) _))) (hyMap₂ (· + ·) _ _)))
    (hyMap (fun n : ℕ => (n : ℤ)) _) = _
  rw [hyMap_germ, hyMap₂_germ (· + ·), hyMap_germ, hyMap₂_germ (· + ·), hyMap₂_germ min, hyMap_germ, hyMap₂_germ (· - ·)]
  apply germ_eq.mpr
  exact h'.mono fun k hk => by
    have h1 : -(fc k : ℤ) ≤ fx k ∧ fx k ≤ (fc k : ℤ) := by
      have ha := abs_le.mp hk; exact ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
    have hle_m : (fx k + (fc k : ℤ)).toNat ≤ fc k + fc k := by
      have hnn : 0 ≤ fx k + (fc k : ℤ) := by omega
      have hcast : ((fx k + (fc k : ℤ)).toNat : ℤ) = fx k + (fc k : ℤ) := Int.toNat_of_nonneg hnn
      omega
    dsimp only
    rw [min_eq_left hle_m, Int.toNat_of_nonneg (by omega)]
    omega

@[simp] theorem entr_ne_variance (x : Hy ℤ) : entr x ≠ variance := by
  intro h
  have hv := congrArg hval h
  rw [entr_val, variance_val] at hv
  have hle : min (hyMap Int.toNat (x + hnatToInt cap)) (cap + cap) ≤ cap + cap := min_le_right _ _
  rw [hv] at hle
  have hlt : cap + cap < cap + cap + 1 := nat_lt_succ (cap + cap)
  exact not_lt_of_ge hle hlt

abbrev Weights := Arr Bank (fixed ℤ)

def Valid (v : Weights) : Prop := ∀ i, |hintToReal (ieval v i)| ≤ hnatToReal cap

/-- Program of coefficients `linear v : Page`. -/
def linear (v : Weights) : Page :=
  icomp internal_entr.choose v

theorem linear_apply (v : Weights) (i : Bank) : ieval (linear v) i = entr (ieval v i) := by
  unfold linear; rw [compEval]; exact (congrFun internal_entr.choose_spec (ieval v i)).symm

theorem internal_linear : IsInternal (A := Weights) (B := Page) linear := by
  obtain ⟨u, hu⟩ := internal_entr
  obtain ⟨j0, α, β, hB, hC⟩ := obj_pair_tok Bank Cell
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload internal_entr.choose).trans (arrTok (fixedTok ℤ j0) hC))
  let hB' := atStage hB r; let hC' := atStage hC r
  let w : Arr Weights Page :=
    pack (arrTok (arrTok hB' (fixedTok ℤ r.stage)) (arrTok hB' hC')) (fun k (f : α (r k) → ℤ) (b : α (r k)) => us k (f b))
  have hw_pay : payload w = pay r.stage (fun k (f : α (r k) → ℤ) (b : α (r k)) => us k (f b)) := payPack _ _
  refine ⟨w, funext fun v => ?_⟩
  apply arr_ext; intro i
  rw [linear_apply]
  obtain ⟨q1, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok hB' (fixedTok ℤ r.stage)))
  obtain ⟨q2, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hB' q1))
  let q := q1.comp q2
  have hev_w := evalPay (arrTok (atStage hB' q1) (atStage hC' q1)) (payAt hw_pay q1) hvs.symm
  have hev_wi := evalPay (atStage hC' q) (payAt hev_w q2) his.symm
  have hev_vi := evalPay (fixedTok ℤ q.stage) (payAt hvs.symm q2) his.symm
  have hev_u := evalPay (atStage hC' q) (payAt hus.symm q) hev_vi
  rw [congrFun internal_entr.choose_spec (ieval v i)]
  exact payload_inj (hev_wi.trans hev_u.symm).symm

/-- Program all variance. -/
def spread : Page := iconst Bank variance

@[simp] theorem spread_apply (i : Bank) : ieval spread i = variance := const_eval _ _

/-- Clamp `n : Hy ℕ` to `EndPos = HFin (bankSize + 1)`. -/
def endPos (n : Hy ℕ) : EndPos := hFinOfClamp bankSize n

theorem endPos_val (n : Hy ℕ) : hval (endPos n) = min n bankSize := hFinOfClamp_val bankSize n

theorem internal_endPos : IsInternal (A := fixed ℕ) (B := EndPos) endPos :=
  internal_hFinOfClamp bankSize

/-- Route token name to base reads or computed row. -/
def route (β : Type*) (base : Reads → β) (path : Row → β) (t : Name) : β :=
  if ifst t = plus then base (ifst (isnd t)) else path (isnd (isnd t))

def readName (r : Reads) : Name :=
  ipair plus (ipair r (ipair live (ipair spread (endPos 0))))

def pathName (b : Bit) (q : Page) (t : Hy ℕ) : Name :=
  ipair minus (ipair (emptySet Pairing) (ipair b (ipair q (endPos t))))

theorem internal_readName : IsInternal (A := Reads) (B := Name) readName :=
  StackOps.internal_ipair (internalConst Reads plus)
    (StackOps.internal_ipair (internalId Reads)
      (internalConst Reads (ipair live (ipair spread (endPos 0)))))

theorem internal_pathName_arg {I : Obj.{0}} {b : I → Bit} {q : I → Page} {t : I → Hy ℕ}
    (hb : IsInternal b) (hq : IsInternal q) (ht : IsInternal (A := I) (B := fixed ℕ) t) :
    IsInternal (A := I) (B := Name) (fun i => pathName (b i) (q i) (t i)) :=
  StackOps.internal_ipair (internalConst I minus)
    (StackOps.internal_ipair (internalConst I (emptySet Pairing))
      (StackOps.internal_ipair hb (StackOps.internal_ipair hq (internalComp internal_endPos ht))))

/-- Sign flip on `Tok = ProdObj Name Bit`. -/
def twin (t : Tok) : Tok := ipair (ifst t) (rev (isnd t))

theorem internal_twin : IsInternal (A := Tok) (B := Tok) twin :=
  StackOps.internal_ipair (StackOps.internal_ifst Name Bit)
    (internalComp internal_rev (StackOps.internal_isnd Name Bit))

@[simp] theorem twin_pair (n : Name) (s : Bit) : twin (ipair n s) = ipair n (rev s) := by
  unfold twin; rw [ifst_ipair, isnd_ipair]

@[simp] theorem twin_twin (t : Tok) : twin (twin t) = t := by
  unfold twin; rw [ifst_ipair, isnd_ipair, rev_rev, ipair_eta]

end PlayPage

/-! ## 4. `Play/Atom`: Clipped-Square and Linear Rescore Curves -/

section PlayAtom

def weigh (x : Hy ℝ) : Hy ℝ := min |x| (clip * K) ^ 2

def signVal (s : Bit) : Hy ℝ := if s = plus then 1 else -1

@[simp] theorem signVal_plus : signVal plus = 1 := ite_eq_left rfl
@[simp] theorem signVal_minus : signVal minus = -1 := ite_eq_right signs_ne

theorem signVal_rev (s : Bit) : signVal (rev s) = -signVal s := by
  rcases signs s with rfl | rfl <;> simp

theorem internal_signVal {I : Obj.{0}} {s : I → Bit} (hs : IsInternal s) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => signVal (s i)) := by
  obtain ⟨u, hu⟩ := internal_ite_real_pred (internal_pred_eq hs (internalConst I plus))
    (internalConst I (B := fixed ℝ) 1) (internalConst I (B := fixed ℝ) (-1))
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]; unfold signVal; split_ifs <;> rfl

def effect (c : Cell) (s : Bit) (x : Hy ℝ) : Hy ℝ :=
  if c = variance then signVal s * weigh x + 2 * (clip * K) * x
  else |hintToReal (cellVal c)| * x

theorem internal_effect {I : Obj.{0}} {c : I → Cell} {s : I → Bit} {x : I → Hy ℝ}
    (hc : IsInternal c) (hs : IsInternal s) (hx : IsInternal (A := I) (B := fixed ℝ) x) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => effect (c i) (s i) (x i)) :=
  internal_ite_real_pred (internal_pred_eq hc (internalConst I variance))
    (internal_real_add
      (internal_real_mul (internal_signVal hs)
        (internal_real_sq (internal_real_min (internal_real_abs hx) (internalConst I (B := fixed ℝ) (clip * K)))))
      (internal_real_mul (internalConst I (B := fixed ℝ) (2 * (clip * K))) hx))
    (internal_real_mul (internal_real_abs (internal_hintToReal (internalComp internal_cellVal hc))) hx)

theorem clip_K_pos : (0 : Hy ℝ) < clip * K :=
  mul_pos (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000))
    (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000))

theorem weigh_gap (x y : Hy ℝ) : |weigh x - weigh y| ≤ 2 * (clip * K) * |x - y| := by
  have hck : 0 ≤ clip * K := clip_K_pos.le
  unfold weigh
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (add_nonneg (le_min (abs_nonneg x) hck) (le_min (abs_nonneg y) hck))]
    linarith [min_le_right |x| (clip * K), min_le_right |y| (clip * K)]
  · have hmin : |min |x| (clip * K) - min |y| (clip * K)| ≤ |(|x|) - (|y|)| := by
      rcases le_total |x| (clip * K) with hx | hx <;> rcases le_total |y| (clip * K) with hy | hy
      · rw [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx),
          abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy),
          abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
      · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
    exact hmin.trans (abs_abs_sub_abs_le_abs_sub x y)

theorem effect_mono (c : Cell) (s : Bit) : Monotone (effect c s) := by
  intro x y h
  unfold effect; split
  · have hgap := abs_le.mp (weigh_gap y x)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
    rcases signs s with rfl | rfl <;> simp only [signVal_plus, signVal_minus] <;> linarith
  · exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem effect_flip (c : Cell) (s : Bit) (x : Hy ℝ) :
    effect c (rev s) x = -effect c s (-x) := by
  unfold effect; split
  · rw [signVal_rev]; unfold weigh; rw [abs_neg]; ring
  · ring

private theorem grow_mul_one {p a b : Hy ℝ} (ha : W1.Grow p a 1) (hb : W1.Grow p b 1) :
    W1.Grow p (a * b) 1 := by
  simpa only [mul_one] using grow_mul ha hb

theorem effect_grow (c : Cell) (s : Bit) {x p : Hy ℝ}
    (m : W1.Grow p K 1) (h : W1.Grow p x 1) : W1.Grow p (effect c s x) 1 := by
  have hck_pos : 0 ≤ clip * K := clip_K_pos.le
  have hclip_le : clip ≤ K := by
    have h1 := q_bound (i := 504000001) (j := 507000000) (hi := by omega) (by omega) (q_mod (i := 504000000) (by omega))
    exact (le_abs_self clip).trans h1
  have hclip : W1.Grow p clip 1 := grow_of_abs_le m (by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)),
      abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000))]
    exact hclip_le)
  have hcap_le : hnatToReal cap ≤ K := by
    have h1 := q_bound (i := 503600001) (j := 507000000) (hi := by omega) (by omega) (q_mod (i := 503600000) (by omega))
    exact (le_abs_self _).trans h1
  have hcap : W1.Grow p (hnatToReal cap) 1 := grow_of_abs_le m (by
    rw [abs_of_nonneg (real_nat_nn _), abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000))]
    exact hcap_le)
  unfold effect; split
  · have hw : W1.Grow p (weigh x) 1 := by
      unfold weigh
      have hle : min |x| (clip * K) ^ 2 ≤ (clip * K) ^ 2 :=
        pow_le_pow_left₀ (le_min (abs_nonneg x) hck_pos) (min_le_right _ _) 2
      have hnn : 0 ≤ min |x| (clip * K) ^ 2 := sq_nonneg _
      have hck1 : W1.Grow p (clip * K) 1 := grow_mul_one hclip m
      have hck : W1.Grow p ((clip * K) ^ 2) 1 := by rw [sq]; exact grow_mul_one hck1 hck1
      exact grow_of_abs_le hck (by rw [abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg (clip * K))]; exact hle)
    have hsg : W1.Grow p (signVal s) 1 := by
      rcases signs s with rfl | rfl
      · rw [signVal_plus]; exact grow_one p
      · rw [signVal_minus]; exact grow_of_abs_le (grow_one p) (by rw [abs_neg, abs_one])
    have h2 : W1.Grow p 2 1 := by simpa using grow_nat p 2
    exact grow_add (grow_mul_one hsg hw) (grow_mul_one (grow_mul_one h2 (grow_mul_one hclip m)) h)
  · have hcv : W1.Grow p |hintToReal (cellVal c)| 1 :=
      grow_of_abs_le (grow_add hcap (grow_one p)) (by
        rw [abs_abs, abs_of_nonneg (add_nonneg (real_nat_nn _) zero_le_one)]; exact cellVal_le c)
    exact grow_mul_one hcv h

theorem effect_raw (c : Cell) (s : Bit) {x : Hy ℝ} (h : |x| ≤ hintToReal rawRad) :
    |effect c s x| ≤ hintToReal atomRad := by
  have hraw : hintToReal rawRad = Q 507100000 := by unfold rawRad; exact nat_z_real _
  have hatom : hintToReal atomRad = Q 507200000 := by unfold atomRad; exact nat_z_real _
  rw [hraw] at h; rw [hatom]
  have hgr_x : W1.Grow (Q 507100000) x 1 := ⟨1, by
    rw [pow_one, abs_one, mul_one]; exact h.trans (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hgr_K : W1.Grow (Q 507100000) K 1 :=
    (scaleOf_mod (W3.XTR.qBelow 507100000 (by omega))).mp
      (q_mod_of_le (i := 507000000) (j := 507100000) (hj := by omega) (by omega))
  have hgr := effect_grow c s hgr_K hgr_x
  exact q_bound (i := 507100000) (j := 507200000) (hi := by omega) (by omega)
    ((scaleOf_mod (W3.XTR.qBelow 507100000 (by omega))).mpr hgr)

variable {G : Scale} [PlayerDials.Deep G]

def dial (G : Scale) [PlayerDials.Deep G] (c : Cell) (s : Bit) : Curve G where
  run := effect c s
  mono := effect_mono c s
  mod _ h := effect_grow c s (q_mod_deep (by omega)) h
  internal P u hu := internal_effect (internalConst P.obj c) (internalConst P.obj s) hu

theorem dial_rev (c : Cell) (s : Bit) : dial G c (rev s) = (dial G c s).flip := by
  cases h : (dial G c (rev s)); cases h' : (dial G c s).flip
  have hr : (dial G c (rev s)).run = (dial G c s).flip.run := funext (effect_flip c s)
  rw [h, h'] at hr; dsimp only at hr; subst hr; rfl

theorem dial_tame (c : Cell) (s : Bit) : (dial G c s).Tame (peak G) :=
  fun _ h => effect_grow c s (q_grow_peak (by omega)) h

private theorem hintToReal_mul_P (a b : Hy ℤ) : hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) = hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ (· * ·), hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ (· * ·)]
  exact germ_eq.mpr (Eventually.of_forall fun k => by push_cast; rfl)

theorem hintToReal_abs (z : Hy ℤ) : |hintToReal z| = hintToReal (hyMap abs z) := by
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  change hyMap₂ max (hyMap (fun a : ℤ => (a : ℝ)) _) (hyMap Neg.neg (hyMap (fun a : ℤ => (a : ℝ)) _)) =
    hyMap (fun a : ℤ => (a : ℝ)) (hyMap abs _)
  rw [hyMap_germ, hyMap_germ, hyMap₂_germ max, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => by
    change max (fz k : ℝ) (-(fz k : ℝ)) = ((|fz k| : ℤ) : ℝ)
    rw [Int.cast_abs]; rfl)

theorem hintToReal_min (a b : Hy ℤ) : min (hintToReal a) (hintToReal b) = hintToReal (min a b) := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyMap₂ min (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _) =
    hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ min _ _)
  rw [hyMap_germ, hyMap_germ, hyMap₂_germ min, hyMap₂_germ min, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => by push_cast; rfl)

theorem dial_whole (c : Cell) (s : Bit) : (dial G c s).Whole := by
  intro x
  have h2 : (2 : Hy ℝ) = hintToReal 2 := by
    rw [show (2 : Hy ℤ) = 1 + 1 by norm_num, hintToReal_add, hintToReal_one]; norm_num
  have hex : ∃ z : Hy ℤ, effect c s (hintToReal x) = hintToReal z := by
    have hK : K = hintToReal Kz := (nat_z_real _).symm
    have hclip : clip = hintToReal clipZ := (nat_z_real _).symm
    unfold effect weigh
    split_ifs with h1
    · rcases signs s with rfl | rfl
      · rw [signVal_plus, one_mul, hK, hclip, h2, ← hintToReal_mul_P, hintToReal_abs, hintToReal_min,
          sq, ← hintToReal_mul_P, ← hintToReal_mul_P, ← hintToReal_mul_P, ← hintToReal_add]
        exact ⟨_, rfl⟩
      · rw [signVal_minus, neg_one_mul, hK, hclip, h2, ← hintToReal_mul_P, hintToReal_abs, hintToReal_min,
          sq, ← hintToReal_mul_P, ← hintToReal_neg, ← hintToReal_mul_P, ← hintToReal_mul_P, ← hintToReal_add]
        exact ⟨_, rfl⟩
    · rw [hintToReal_abs, ← hintToReal_mul_P]
      exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hex
  change hintToReal (hyMap (fun r => ⌊r⌋) (effect c s (hintToReal x))) = effect c s (hintToReal x)
  rw [hz]
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  unfold hintToReal
  change hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) (hyMap (fun a : ℤ => (a : ℝ)) _)) = _
  rw [hyMap_germ, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => by simp only [Int.floor_intCast])

def side (c : Cell) (s : Bit) : Bit :=
  if c ≠ variance ∧ cellVal c < 0 then rev s else s

theorem internal_side {I : Obj.{0}} {c : I → Cell} {s : I → Bit}
    (hc : IsInternal c) (hs : IsInternal s) :
    IsInternal (A := I) (B := Bit) (fun i => side (c i) (s i)) := by
  have h1 : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ c i ≠ variance := by
    obtain ⟨p, hp⟩ := internal_pred_eq hc (internalConst I variance)
    obtain ⟨q, hq⟩ := unaryInternalP Not ⟨p, rfl⟩
    refine ⟨q, fun i => ?_⟩
    change Truth (ieval q i) ↔ ¬ (c i = variance)
    rw [← hp i, ← congrFun hq i]
    obtain ⟨j, fp, hfp⟩ := hy_single_germ (ieval p i)
    rw [← hfp, hyMap_germ]
    have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
      unfold Truth
      have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
        rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
        exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
          fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
      rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
    rw [ht, ht]
    exact ⟨fun h h2 => by obtain ⟨_, ⟨a, b⟩⟩ := (h.and h2).exists; exact a b,
      fun h => ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left h⟩
  have h2 : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ cellVal (c i) < 0 := by
    obtain ⟨p, hp⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x < y)
      (internalComp internal_cellVal hc) (internalConst I (B := fixed ℤ) 0)
    refine ⟨p, fun i => ?_⟩
    rw [← congrFun hp i]
    obtain ⟨j, f1, f2, hf1, hf2⟩ := hy_pair_germ (cellVal (c i)) (0 : Hy ℤ)
    rw [← hf1, ← hf2, hyMap₂_germ]
    have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
      unfold Truth
      have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
        rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
        exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
          fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
      rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
    rw [ht]; exact (hyPred₂_iff (· < ·)).symm
  obtain ⟨u, hu⟩ := internal_ite_pred (internal_and_pred h1 h2) (internalComp internal_rev hs) hs
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]; unfold side; split_ifs <;> rfl

theorem side_rev (c : Cell) (s : Bit) : side c (rev s) = rev (side c s) := by
  unfold side; split <;> rfl

@[simp] theorem side_variance (s : Bit) : side variance s = s := by simp [side]

end PlayAtom

/-! ## 5. `Play/Deck`: Token Deck and Running Sums -/

section PlayDeckStruct
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

structure Deck (E : Lab C) [PlayerDials.Deep G] where
  bay : Bay E (peak G)
  tok : Tok → E.Ray
  legal : LegalRayFam tok
  wave (t : Name) (s : Bit) : bay.Wave (tok (ipair t s)) (tok (ipair t (rev s)))

namespace Deck
variable (d : Deck E)

def base (r : Reads) (s : Bit) : E.Ray := d.tok (ipair (readName r) s)
def path (b : Bit) (q : Page) (s : Bit) (j : Hy ℕ) : E.Ray := d.tok (ipair (pathName b q j) s)
def x (u : Pairing) (s : Bit) : E.Ray := d.base (oneSet u) s
def a (u : Pairing) (c : Cell) (s : Bit) : E.Ray := (d.x u (side c s)).bend (dial G c s)
def atom (b : Bit) (q : Page) (s : Bit) (i : Bank) : E.Ray := d.a (ipair b i) (ieval q i) s

theorem base_wave (r : Reads) (s : Bit) : d.bay.Wave (d.base r s) (d.base r (rev s)) := d.wave _ _
theorem path_wave (b : Bit) (q : Page) (s : Bit) (j : Hy ℕ) :
    d.bay.Wave (d.path b q s j) (d.path b q (rev s) j) := d.wave _ _
theorem x_wave (u : Pairing) (s : Bit) : d.bay.Wave (d.x u s) (d.x u (rev s)) := d.base_wave _ _

theorem a_wave (u : Pairing) (c : Cell) (s : Bit) : d.bay.Wave (d.a u c s) (d.a u c (rev s)) := by
  unfold a; rw [side_rev, dial_rev]
  exact (d.x_wave u (side c s)).bend (dial_tame c s) (dial_whole c s)

theorem atom_wave (b : Bit) (q : Page) (s : Bit) (i : Bank) :
    d.bay.Wave (d.atom b q s i) (d.atom b q (rev s) i) := d.a_wave _ _ _

theorem legal_base_s (s : Bit) : LegalRayFam (I := Reads) (fun r => d.base r s) :=
  d.legal.comp (StackOps.internal_ipair internal_readName (internalConst Reads s))

theorem legal_path_end (b : Bit) (q : Page) (s : Bit) :
    LegalRayFam (I := EndPos) (fun e => d.path b q s (hval e)) :=
  d.legal.comp (StackOps.internal_ipair
    (internal_pathName_arg (internalConst EndPos b) (internalConst EndPos q) (t := fun e : EndPos => hval e) (hval_internal (bankSize + 1)))
    (internalConst EndPos s))

theorem legal_x_s (s : Bit) : LegalRayFam (I := Pairing) (fun u => d.x u s) :=
  (d.legal_base_s s).comp (internal_oneSet Pairing)

theorem legal_atom_bank (b : Bit) (q : Page) (s : Bit) :
    LegalRayFam (I := Bank) (fun i => d.atom b q s i) := by
  have hx : LegalRayFam (I := Bank) (fun i => d.x (ipair b i) (side (ieval q i) s)) :=
    d.legal.comp (StackOps.internal_ipair
      (internalComp internal_readName
        (internalComp (internal_oneSet Pairing) (StackOps.internal_ipair (internalConst Bank b) (internalId Bank))))
      (internal_side (internal_eval q) (internalConst Bank s)))
  refine hx.bend_param (fun i => dial G (ieval q i) s) fun P vi t hvi ht => ?_
  exact internal_effect (internalComp (internal_eval q) hvi) (internalConst P s) ht

def Box (r : Hy ℤ) : Prop := ∀ t, (d.tok t).ZBox r

structure Plays : Prop where
  zero (b : Bit) (q : Page) (s : Bit) : Ray.Near (peak G) (d.path b q s 0) 0
  step (b : Bit) (q : Page) (s : Bit) (i : Bank) :
    Ray.Near (peak G) (d.path b q s (hval i + 1)) (d.path b q s (hval i) + d.atom b q s i)

theorem smallCard (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val (res G (hnatToReal (hcard Bank))).val 1 := by
  rw [Bank, card_fin]
  exact grow_of_mod_grow (q_mod_deep (by omega)) (q_grow_peak (by omega))

theorem bank_mod_deep (G : Scale) [PlayerDials.Deep G] : G.Mod (hnatToReal bankSize) :=
  q_mod_deep (by omega)

variable {d}

theorem Plays.fold (p : d.Plays) (b : Bit) (q : Page) (s : Bit) :
    Fold (peak G) (d.atom b q s) (d.path b q s) where
  zero := p.zero b q s
  mild i _ := ray_whole_mild (d.path_wave b q s i).fst
  step i := p.step b q s i
  pair_approx Z := by
    let _ : HFinite Bank := finite_fin bankSize
    let _ : Testable Bank := small_testable (small_bank G)
    let _ : Nonempty Bank := nonempty_bank
    exact ⟨(d.legal_atom_bank b q s).pair_approx Z,
      (d.legal_path_end b q s).pair_approx_nat (bank_mod_deep G) Z⟩

theorem Plays.score (p : d.Plays) (b : Bit) (q : Page) (s : Bit) :
    d.bay.Score (small_bank G) (d.atom b q s) (d.path b q s N) :=
  (p.fold b q s).score (bank_mod_deep G) (smallCard G) fun i => (d.atom_wave b q s i).beam.span

theorem Plays.score_at (p : d.Plays) (b : Bit) (q : Page) (s : Bit) {j : Hy ℕ} (h : j ≤ N) :
    d.bay.Score (small_bank G) (Fold.mask (d.atom b q s) j) (d.path b q s j) :=
  (p.fold b q s).score_at (bank_mod_deep G) (smallCard G) (fun i => (d.atom_wave b q s i).beam.span) j h

theorem duo (d : Deck E) (t : Tok) : d.bay.Wave (d.tok t) (d.tok (twin t)) := by
  have heq : t = ipair (ifst t) (isnd t) := (ipair_eta t).symm
  conv_lhs => rw [heq]
  conv_rhs => rw [heq, twin_pair]
  exact d.wave (ifst t) (isnd t)

end Deck
end PlayDeckStruct

/-! ## 6. `Play/Gain`: Nonnegative Gains Moderate at `polish` -/

section PlayGain

structure Gain where
  val : Hy ℝ
  nn : 0 ≤ val
  small : polish.Mod val

namespace Gain

def mul (g h : Gain) : Gain := ⟨g.val * h.val, mul_nonneg g.nn h.nn, mod_mul g.small h.small⟩
instance : Mul Gain := ⟨mul⟩
@[simp] theorem val_mul (g h : Gain) : (g * h).val = g.val * h.val := rfl

theorem mod (g : Gain) (G : Scale) [PlayerDials.Deep G] : G.Mod g.val :=
  mod_of_scale_le Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509000000) (j := 510000000) (by omega)) g.small)

def cash (g : Gain) (G : Scale) [PlayerDials.Deep G] : G.R := res G g.val

theorem grow_peak (g : Gain) (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val (g.cash G).val 1 := by
  have h1 : W1.Grow polish.v g.val 1 := g.small
  have h2 : W1.Grow (peak G).val polish.v 1 := (ErXtrClean.XTR.Lab.res_growth (G := G)
    (mod_of_scale_le Deep.high (ErXtrClean.XTR.Lab.qscale_order (i := 509000000) (j := 510000000) (by omega)))).2
  exact grow_of_mod_grow (g.mod G) (grow_changeBase h2 h1)

def curve (g : Gain) (G : Scale) [PlayerDials.Deep G] : Curve G where
  run x := g.val * x
  mono _ _ h := mul_le_mul_of_nonneg_left h g.nn
  mod _ h := mod_mul (g.mod G) h
  internal P _ hu := internal_real_mul (internalConst P.obj (B := fixed ℝ) g.val) hu

variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def on (g : Gain) (X : E.Ray) : E.Ray := X.bend (g.curve G)

theorem tame (g : Gain) : (g.curve G).Tame (peak G) := fun _ h => by
  have h1 : W1.Grow (peak G).val g.val 1 := grow_changeBase
    ((ErXtrClean.XTR.Lab.res_growth (G := G)
      (mod_of_scale_le Deep.high (ErXtrClean.XTR.Lab.qscale_order (i := 509000000) (j := 510000000) (by omega)))).2)
    g.small
  exact grow_mul h1 h

theorem gentle (g : Gain) : (g.curve G).Gentle (peak G) g.val where
  lip {x y} _ := by change g.val * y - g.val * x ≤ g.val * (y - x); linarith
  small := grow_changeBase
    ((ErXtrClean.XTR.Lab.res_growth (G := G)
      (mod_of_scale_le Deep.high (ErXtrClean.XTR.Lab.qscale_order (i := 509000000) (j := 510000000) (by omega)))).2)
    g.small
  zero := by change W1.Grow (peak G).val (g.val * 0) 1; rw [mul_zero]; exact grow_zero _

theorem legal_on {I : Obj.{0}} (g : Gain) {f : I → E.Ray} (hf : LegalRayFam f) :
    LegalRayFam (fun i => g.on (f i)) :=
  hf.bend_param (fun _ => g.curve G) fun P _ t _ ht =>
    internal_real_mul (internalConst P (B := fixed ℝ) g.val) ht

theorem on_scale (g : Gain) (X : E.Ray) : g.on X = X.scale g.val (g.mod G) := by
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · change (flagRescore (X w) (g.curve G).run (g.curve G).mono (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := X w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
      (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
    intro a ha
    change t ≤ g.val * a at ha
    change (X w).cut a ≤ (flagScale (X w) g.val (g.mod G)).cut t
    unfold flagScale
    exact le_cut_flagRescore (by simpa only [max_eq_left g.nn] using ha)
  · change (flagScale (X w) g.val (g.mod G)).cut t ≤ _
    unfold flagScale
    rw [cut_flagRescore_le]
    intro a ha
    rw [max_eq_left g.nn] at ha
    exact le_cut_flagRescore (X := X w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
      (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal) ha

theorem pair (g : Gain) (X Y : E.Ray) : (g.on X).pair Y = g.cash G * X.pair Y := by
  unfold cash Ray.pair
  rw [← E.mean_mul (res G g.val) (E.ray_pair_approx X Y)]
  congr 1; funext w
  obtain ⟨F, x, y, _⟩ := flagFrame (X w) (Y w)
  let gx : F.Code ((g.on X) w) := x.combine x (fun u _ => g.val * u)
    ⟨fun hk _ => mul_le_mul_of_nonneg_left hk g.nn, fun hk _ => mod_mul (g.mod G) hk,
     fun P u _ hu _ => internal_real_mul (internalConst P.obj (B := fixed ℝ) g.val) hu⟩
  rw [gx.pair y, x.pair y, ← hsum_mul_left F.small (res G g.val) (frame_code_pair_approx x y)]
  congr 1; funext i
  have hres : gx.res i = res G g.val * x.res i := res_mul_of_mod (g.mod G) (x.mod i)
  rw [hres]; ring

@[simp] theorem on_add (g : Gain) (X Y : E.Ray) : g.on (X + Y) = g.on X + g.on Y := by
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · change (flagRescore (flagAdd (X w) (Y w)) (g.curve G).run (g.curve G).mono
      (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := flagAdd (X w) (Y w)) (f := (g.curve G).run)
      (hf_mono := (g.curve G).mono) (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
    intro s hs
    change (flagAdd (X w) (Y w)).cut s ≤ (flagAdd ((g.on X) w) ((g.on Y) w)).cut t
    rw [(flagAdd_adds (X w) (Y w)) s]
    intro a b hab
    have htab : t ≤ g.val * a + g.val * b := by
      calc t ≤ g.val * s := hs
        _ ≤ g.val * (a + b) := mul_le_mul_of_nonneg_left hab g.nn
        _ = g.val * a + g.val * b := mul_add _ _ _
    exact (inf_le_inf
      (le_cut_flagRescore (X := X w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
        (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal) le_rfl)
      (le_cut_flagRescore (X := Y w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
        (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal) le_rfl)).trans
      (le_cut_flagCombine (hf := canCombine_add G) htab)
  · change (flagAdd ((g.on X) w) ((g.on Y) w)).cut t ≤ _
    rw [(flagAdd_adds ((g.on X) w) ((g.on Y) w)) t]
    intro a b hab
    rcases eq_or_lt_of_le g.nn with h0 | hpos
    · by_cases ha0 : 0 < a
      · have hbot : ((g.on X) w).cut a = ⊥ := by
          apply bot_unique
          change (flagRescore (X w) (g.curve G).run (g.curve G).mono (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut a ≤ ⊥
          rw [cut_flagRescore_le (X := X w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
            (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
          intro x hx; change a ≤ g.val * x at hx; rw [← h0, zero_mul] at hx; linarith
        rw [hbot, bot_inf_eq]; exact bot_le
      · by_cases hb0 : 0 < b
        · have hbot : ((g.on Y) w).cut b = ⊥ := by
            apply bot_unique
            change (flagRescore (Y w) (g.curve G).run (g.curve G).mono (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut b ≤ ⊥
            rw [cut_flagRescore_le (X := Y w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
              (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
            intro x hx; change b ≤ g.val * x at hx; rw [← h0, zero_mul] at hx; linarith
          rw [hbot, inf_bot_eq]; exact bot_le
        · have ht_le : t ≤ 0 := hab.trans (add_nonpos (not_lt.mp ha0) (not_lt.mp hb0))
          obtain ⟨gr, hgr⟩ := (flagAdd (X w) (Y w)).support
          have htop : (flagAdd (X w) (Y w)).cut (grainLo gr) = ⊤ := hgr.full fun z hz => grainLo_le hz
          have hle : ⊤ ≤ ((g.on (X + Y)) w).cut t := htop ▸ le_cut_flagRescore (X := flagAdd (X w) (Y w))
            (f := (g.curve G).run) (hf_mono := (g.curve G).mono) (hf_mod := fun hm => (g.curve G).mod hm)
            (hf_int := (g.curve G).internal) (by change t ≤ g.val * grainLo gr; rw [← h0, zero_mul]; exact ht_le)
          exact le_top.trans hle
    · have hxa : ((g.on X) w).cut a ≤ (X w).cut (a / g.val) := by
        change (flagRescore (X w) (g.curve G).run (g.curve G).mono (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut a ≤ _
        rw [cut_flagRescore_le (X := X w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
          (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
        intro x hx; change a ≤ g.val * x at hx
        exact (X w).antitone ((div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hx))
      have hyb : ((g.on Y) w).cut b ≤ (Y w).cut (b / g.val) := by
        change (flagRescore (Y w) (g.curve G).run (g.curve G).mono (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut b ≤ _
        rw [cut_flagRescore_le (X := Y w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
          (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
        intro y hy; change b ≤ g.val * y at hy
        exact (Y w).antitone ((div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hy))
      have hsum_le : t ≤ g.val * (a / g.val + b / g.val) := by
        rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']; exact hab
      exact (inf_le_inf hxa hyb).trans
        ((le_cut_flagCombine (hf := canCombine_add G) (t := a / g.val + b / g.val) le_rfl).trans
          (le_cut_flagRescore (X := flagAdd (X w) (Y w)) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
            (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal) hsum_le))

@[simp] theorem on_zero (g : Gain) : g.on (0 : E.Ray) = 0 := by
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  change (flagRescore (flagZero (E.V w)) (g.curve G).run (g.curve G).mono
    (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut t = R12EngineLift.Flag.zeroCut (E.V w) t
  unfold R12EngineLift.Flag.zeroCut
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    apply top_unique
    have h0 : (flagZero (E.V w)).cut 0 = ⊤ := ite_eq_left le_rfl
    rw [← h0]
    exact le_cut_flagRescore (X := flagZero (E.V w)) (f := (g.curve G).run)
      (hf_mono := (g.curve G).mono) (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)
      (by change t ≤ g.val * 0; rw [mul_zero]; exact ht)
  · rw [ite_eq_right ht]
    apply bot_unique
    rw [cut_flagRescore_le (X := flagZero (E.V w)) (f := (g.curve G).run)
      (hf_mono := (g.curve G).mono) (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
    intro a ha
    change t ≤ g.val * a at ha
    have ha_pos : ¬ a ≤ 0 := fun hle => ht (ha.trans (mul_nonpos_of_nonneg_of_nonpos g.nn hle))
    change (if a ≤ 0 then (⊤ : (E.V w).Sub) else ⊥) ≤ ⊥
    rw [ite_eq_right ha_pos]

theorem d2 (g : Gain) (X Y : E.Ray) : (g.on X).d2 (g.on Y) = g.cash G ^ 2 * X.d2 Y := by
  rw [Ray.d2_formula, Ray.d2_formula]
  unfold Ray.energy
  rw [g.pair X (g.on X), Ray.pair_comm X (g.on X), g.pair X X,
    g.pair Y (g.on Y), Ray.pair_comm Y (g.on Y), g.pair Y Y,
    g.pair X (g.on Y), Ray.pair_comm X (g.on Y), g.pair Y X, Ray.pair_comm Y X]
  ring

theorem energy (g : Gain) (X : E.Ray) : (g.on X).energy = g.cash G ^ 2 * X.energy := by
  have h := g.d2 X 0
  rw [on_zero, Ray.d2_zero, Ray.d2_zero] at h; exact h

theorem mul_on (g h : Gain) (X : E.Ray) : (g * h).on X = g.on (h.on X) := by
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · change (flagRescore (X w) ((g * h).curve G).run ((g * h).curve G).mono
      (fun hm => ((g * h).curve G).mod hm) ((g * h).curve G).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := X w) (f := ((g * h).curve G).run) (hf_mono := ((g * h).curve G).mono)
      (hf_mod := fun hm => ((g * h).curve G).mod hm) (hf_int := ((g * h).curve G).internal)]
    intro a ha
    have ha' : t ≤ g.val * (h.val * a) := by
      change t ≤ (g.val * h.val) * a at ha; rwa [mul_assoc] at ha
    exact (le_cut_flagRescore (X := X w) (f := (h.curve G).run) (hf_mono := (h.curve G).mono)
      (hf_mod := fun hm => (h.curve G).mod hm) (hf_int := (h.curve G).internal) le_rfl).trans
      (le_cut_flagRescore (X := (h.on X) w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
        (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal) ha')
  · change (flagRescore ((h.on X) w) (g.curve G).run (g.curve G).mono
      (fun hm => (g.curve G).mod hm) (g.curve G).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := (h.on X) w) (f := (g.curve G).run) (hf_mono := (g.curve G).mono)
      (hf_mod := fun hm => (g.curve G).mod hm) (hf_int := (g.curve G).internal)]
    intro b hb
    change (flagRescore (X w) (h.curve G).run (h.curve G).mono
      (fun hm => (h.curve G).mod hm) (h.curve G).internal).cut b ≤ _
    rw [cut_flagRescore_le (X := X w) (f := (h.curve G).run) (hf_mono := (h.curve G).mono)
      (hf_mod := fun hm => (h.curve G).mod hm) (hf_int := (h.curve G).internal)]
    intro a ha
    have hab : t ≤ (g * h).val * a := by
      calc t ≤ g.val * b := hb
        _ ≤ g.val * (h.val * a) := mul_le_mul_of_nonneg_left ha g.nn
        _ = (g * h).val * a := by rw [val_mul, mul_assoc]
    exact le_cut_flagRescore (X := X w) (f := ((g * h).curve G).run) (hf_mono := ((g * h).curve G).mono)
      (hf_mod := fun hm => ((g * h).curve G).mod hm) (hf_int := ((g * h).curve G).internal) hab

theorem pull {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (g : Gain) (f : HPerm Ω) (X : (room Ω pos).Ray) : (g.on X).pull f = g.on (X.pull f) := rfl

theorem near (g : Gain) {p : G.R} (gp : W1.Grow p.val (g.cash G).val 1) {X Y : E.Ray} (e : Ray.Near p X Y) :
    Ray.Near p (g.on X) (g.on Y) := by
  unfold Ray.Near at e ⊢; rw [g.d2 X Y]
  have hv : (g.cash G ^ 2 * X.d2 Y).val = (g.cash G).val * (g.cash G).val * (X.d2 Y).val := by
    change (g.cash G ^ 2).val * (X.d2 Y).val = _; rw [sq]; rfl
  rw [hv, mul_comm]; exact much_mul_grow e (grow_mul gp gp)

theorem near_peak (g : Gain) {X Y : E.Ray} (e : Ray.Near (peak G) X Y) :
    Ray.Near (peak G) (g.on X) (g.on Y) := g.near (g.grow_peak G) e

theorem mild (g : Gain) {p : G.R} (gp : W1.Grow p.val (g.cash G).val 1) {X : E.Ray} (m : X.Mild p) :
    (g.on X).Mild p := by
  unfold Ray.Mild at m ⊢; rw [g.energy X]
  have hv : (g.cash G ^ 2 * X.energy).val = (g.cash G).val * (g.cash G).val * X.energy.val := by
    change (g.cash G ^ 2).val * X.energy.val = _; rw [sq]; rfl
  rw [hv]; exact grow_mul (grow_mul gp gp) m

theorem mild_peak (g : Gain) {X : E.Ray} (m : X.Mild (peak G)) : (g.on X).Mild (peak G) :=
  g.mild (g.grow_peak G) m

theorem beam (g : Gain) {F : Bay E (peak G)} {X Y : E.Ray} (h : F.Beam X Y) :
    F.Beam (g.on X) (g.on Y) := by
  have hflip : (g.curve G).flip = g.curve G := by
    cases hc : g.curve G; unfold Curve.flip
    have hr : (fun x => -((g.curve G).run (-x))) = (g.curve G).run := funext fun x => by
      change -(g.val * -x) = g.val * x; ring
    congr 1; simpa [hc] using hr
  have hb := h.bend g.gentle
  simpa only [on, hflip] using hb

theorem span (g : Gain) {F : Bay E (peak G)} {X : E.Ray} (h : F.Span X) : F.Span (g.on X) :=
  (g.beam h.choose_spec).span

theorem fold (g : Gain) {n : Hy ℕ} {a : HFin n → E.Ray} {P : Hy ℕ → E.Ray}
    (f : Fold (peak G) a P) : Fold (peak G) (fun i => g.on (a i)) (fun i => g.on (P i)) where
  zero := by rw [← g.on_zero]; exact g.near_peak f.zero
  mild i b := g.mild_peak (f.mild i b)
  step i := by rw [← g.on_add]; exact g.near_peak (f.step i)
  pair_approx Z := by
    obtain ⟨⟨ua, hua⟩, ⟨up, hup⟩⟩ := f.pair_approx Z
    have hmul_a : ∃ u, Approx (fun i : HFin n => g.cash G * (a i).pair Z) u := approx_mul (g.cash G) ⟨ua, hua⟩
    obtain ⟨w, hw⟩ := hmul_a
    refine ⟨⟨w, fun i => by dsimp only; rw [g.pair]; exact hw i⟩, ?_⟩
    obtain ⟨w2, hw2⟩ := internal_real_mul (internalConst (fixed ℕ) (B := fixed ℝ) (g.cash G).val) ⟨up, rfl⟩
    refine ⟨w2, fun k hk => ?_⟩
    rw [← congrFun hw2 k, g.pair]
    change G.Tiny ((g.cash G).val * ieval up k - (g.cash G).val * ((P k).pair Z).val)
    rw [← mul_sub, mul_comm]
    exact tiny_mul_mod (hup k hk) (mod_mem (g.cash G).property)

end Gain

def cool : Gain := ⟨K⁻¹, inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000)).le,
  mod_of_abs_le (mod_one polish) (by
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000))), abs_one]
    exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 507000000)))⟩

def dry : Gain := ⟨(K ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg K),
  mod_of_abs_le (mod_one polish) (by
    have hK2 : (1 : Hy ℝ) ≤ K ^ 2 := by nlinarith [q_ge_two 507000000]
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 1) hK2)), abs_one]
    exact inv_le_one_of_one_le₀ hK2)⟩

def pool : Gain := ⟨(hnatToReal N)⁻¹, inv_nonneg.mpr (hnatToReal_nonneg N),
  mod_of_abs_le (mod_one polish) (by
    have hN2 : (2 : Hy ℝ) ≤ hnatToReal N := q_ge_two 506000000
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) hN2)), abs_one]
    exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) hN2))⟩

@[simp] theorem cool_val : cool.val = K⁻¹ := rfl
@[simp] theorem dry_val : dry.val = (K ^ 2)⁻¹ := rfl
@[simp] theorem pool_val : pool.val = (hnatToReal N)⁻¹ := rfl

end PlayGain

/-! ## 7. `Play/Numbers`: Normalized Averages and Variance Proxy -/

section PlayNumbers
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def ones : Weights := iconst Bank (1 : Hy ℤ)
@[simp] theorem ones_apply (i : Bank) : ieval ones i = 1 := const_eval _ _

namespace Deck
variable (d : Deck E)

def Y (r : Reads) (s : Bit) : E.Ray := cool.on (d.base r s)
def X (u : Pairing) (s : Bit) : E.Ray := cool.on (d.x u s)
def Wind (u : Pairing) (s : Bit) : E.Ray := dry.on (d.a u variance s)
def run (b : Bit) (v : Weights) (s : Bit) (j : Hy ℕ) : E.Ray := cool.on (d.path b (linear v) s j)
def M (b s : Bit) : E.Ray := (pool * cool).on (d.path b (linear ones) s N)
def Vane (b s : Bit) : E.Ray := (pool * dry).on (d.path b spread s N)

theorem Y_beam (r : Reads) (s : Bit) : d.bay.Beam (d.Y r s) (d.Y r (rev s)) := cool.beam (d.base_wave r s).beam
theorem X_beam (u : Pairing) (s : Bit) : d.bay.Beam (d.X u s) (d.X u (rev s)) := cool.beam (d.x_wave u s).beam
theorem Wind_beam (u : Pairing) (s : Bit) : d.bay.Beam (d.Wind u s) (d.Wind u (rev s)) := dry.beam (d.a_wave u variance s).beam
theorem run_beam (b : Bit) (v : Weights) (s : Bit) (j : Hy ℕ) : d.bay.Beam (d.run b v s j) (d.run b v (rev s) j) :=
  cool.beam (d.path_wave b (linear v) s j).beam
theorem M_beam (b s : Bit) : d.bay.Beam (d.M b s) (d.M b (rev s)) := (pool * cool).beam (d.path_wave b (linear ones) s N).beam
theorem Vane_beam (b s : Bit) : d.bay.Beam (d.Vane b s) (d.Vane b (rev s)) := (pool * dry).beam (d.path_wave b spread s N).beam

theorem bank_avg (f : Bank → G.R) (hf : ∃ u, Approx (I := Bank) f u) :
    let _ : HFinite Bank := finite_fin bankSize
    ErXtrClean.ravg f = pool.cash G * hsum (I := Bank) f := by
  let _ : HFinite Bank := finite_fin bankSize
  let _ : Nonempty Bank := nonempty_bank
  obtain ⟨u, hu⟩ := hf
  have hNpos : (0 : Hy ℝ) < hnatToReal N := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)
  have hcardB : hnatToReal (hcard Bank) = hnatToReal N := by rw [Bank, card_fin]
  have hinv : pool.cash G * res G (hnatToReal N) = 1 := by
    unfold Gain.cash
    rw [← res_mul_of_mod (pool.mod G) (bank_mod_deep G)]
    change res G ((hnatToReal N)⁻¹ * hnatToReal N) = 1
    rw [inv_mul_cancel₀ hNpos.ne', res_one]
  rw [Approx.hsum_eq (small_bank G) hu, approx_ravg_eq hu, sumInternal_eq_card_mul_mean u,
    hcardB, res_mul_of_mod (bank_mod_deep G) hu.mean_mod, ← mul_assoc, hinv, one_mul]

variable {d}

theorem Plays.avg (p : d.Plays) (b : Bit) (q : Page) (s : Bit) (g : Gain) {Z : E.Ray} (z : d.bay.Cal Z) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (peak G).val (((pool * g).on (d.path b q s N)).pair Z).val
      (ErXtrClean.ravg (fun i : Bank => (g.on (d.atom b q s i)).pair Z)).val := by
  let _ : HFinite Bank := finite_fin bankSize
  have score := (g.fold (p.fold b q s)).score (bank_mod_deep G) (smallCard G)
    fun i => g.span (d.atom_wave b q s i).beam.span
  rw [Gain.mul_on, Gain.pair, bank_avg _ (score.pair_approx Z)]
  have hpool_gr : W1.Grow (peak G).val (pool.cash G).val 1 := pool.grow_peak G
  exact almostEq_mul_left hpool_gr (score.eq z)

theorem Plays.V_pair (p : d.Plays) (b s : Bit) {Z : E.Ray} (z : d.bay.Cal Z) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (peak G).val ((d.Vane b s).pair Z).val
      (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair b i) s).pair Z)).val := by
  simpa only [Vane, atom, spread_apply, Wind] using p.avg b spread s dry z

variable (d)

theorem a_zero (u : Pairing) (s : Bit) : d.a u (entr 0) s = 0 := by
  have hv0 : cellVal (entr 0) = 0 := cellVal_entr (by rw [hintToReal_zero, abs_zero]; exact hnatToReal_nonneg cap)
  unfold a
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  have heff (x : Hy ℝ) : (dial G (entr 0) s).run x = 0 := by
    change effect (entr 0) s x = 0
    unfold effect; rw [ite_eq_right (entr_ne_variance 0), hv0, hintToReal_zero, abs_zero, zero_mul]
  change (flagRescore (d.x u (side (entr 0) s) w) (dial G (entr 0) s).run (dial G (entr 0) s).mono
    (fun hm => (dial G (entr 0) s).mod hm) (dial G (entr 0) s).internal).cut t = R12EngineLift.Flag.zeroCut (E.V w) t
  unfold R12EngineLift.Flag.zeroCut
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    apply top_unique
    obtain ⟨gr, hgr⟩ := (d.x u (side (entr 0) s) w).support
    have htop : (d.x u (side (entr 0) s) w).cut (grainLo gr) = ⊤ := hgr.full fun z hz => grainLo_le hz
    rw [← htop]
    exact le_cut_flagRescore (X := d.x u (side (entr 0) s) w) (f := (dial G (entr 0) s).run)
      (hf_mono := (dial G (entr 0) s).mono) (hf_mod := fun hm => (dial G (entr 0) s).mod hm)
      (hf_int := (dial G (entr 0) s).internal) (by rw [heff]; exact ht)
  · rw [ite_eq_right ht]
    apply bot_unique
    rw [cut_flagRescore_le (X := d.x u (side (entr 0) s) w) (f := (dial G (entr 0) s).run)
      (hf_mono := (dial G (entr 0) s).mono) (hf_mod := fun hm => (dial G (entr 0) s).mod hm)
      (hf_int := (dial G (entr 0) s).internal)]
    intro a ha; rw [heff] at ha; exact (ht ha).elim

theorem a_one (u : Pairing) (s : Bit) : d.a u (entr 1) s = d.x u s := by
  have hv1 : cellVal (entr 1) = 1 := cellVal_entr (by
    rw [hintToReal_one, abs_one]; exact le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 503600000))
  have hside : side (entr 1) s = s := by
    unfold side; rw [hv1]
    have h01 : ¬ (1 : Hy ℤ) < 0 := not_lt.mpr (by rw [← hintToReal_le_iff, hintToReal_zero, hintToReal_one]; norm_num)
    simp [h01]
  have heff (x : Hy ℝ) : (dial G (entr 1) s).run x = x := by
    change effect (entr 1) s x = x
    unfold effect; rw [ite_eq_right (entr_ne_variance 1), hv1, hintToReal_one, abs_one, one_mul]
  unfold a; rw [hside]
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · change (flagRescore (d.x u s w) (dial G (entr 1) s).run (dial G (entr 1) s).mono
      (fun hm => (dial G (entr 1) s).mod hm) (dial G (entr 1) s).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := d.x u s w) (f := (dial G (entr 1) s).run)
      (hf_mono := (dial G (entr 1) s).mono) (hf_mod := fun hm => (dial G (entr 1) s).mod hm)
      (hf_int := (dial G (entr 1) s).internal)]
    intro a ha; rw [heff] at ha; exact (d.x u s w).antitone ha
  · exact le_cut_flagRescore (X := d.x u s w) (f := (dial G (entr 1) s).run)
      (hf_mono := (dial G (entr 1) s).mono) (hf_mod := fun hm => (dial G (entr 1) s).mod hm)
      (hf_int := (dial G (entr 1) s).internal) (by rw [heff])

variable {d}

theorem Plays.M_pair (p : d.Plays) (b s : Bit) {Z : E.Ray} (z : d.bay.Cal Z) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (peak G).val ((d.M b s).pair Z).val
      (ErXtrClean.ravg (fun i : Bank => (d.X (ipair b i) s).pair Z)).val := by
  simpa only [M, atom, linear_apply, ones_apply, a_one, X] using p.avg b (linear ones) s cool z

def squareVal (x : Hy ℝ) : Hy ℝ := min |x| clip ^ 2

def wallop (G : Scale) [PlayerDials.Deep G] (s : Bit) : Curve G where
  run x := dry.val * effect variance s (K * x)
  mono _ _ h := mul_le_mul_of_nonneg_left
    (effect_mono variance s (mul_le_mul_of_nonneg_left h (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000)).le)) dry.nn
  mod _ h := mod_mul (dry.mod G) (effect_grow variance s (q_mod_deep (by omega))
    (mod_mul (q_mod_deep (by omega)) h))
  internal P _ hu := internal_real_mul (internalConst P.obj (B := fixed ℝ) dry.val)
    (internal_effect (internalConst P.obj variance) (internalConst P.obj s)
      (internal_real_mul (internalConst P.obj (B := fixed ℝ) K) hu))

theorem wallop_eq (s : Bit) (x : Hy ℝ) :
    (wallop G s).run x = signVal s * squareVal x + 2 * clip * x := by
  have hk : (0 : Hy ℝ) < K := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000)
  simp only [wallop, effect, ite_true, weigh, dry_val, squareVal, abs_mul, abs_of_pos hk]
  rw [mul_comm clip K, ← mul_min_of_nonneg _ _ hk.le, mul_pow]
  field_simp [hk.ne']

theorem wind (d : Deck E) (u : Pairing) (s : Bit) :
    d.Wind u s = (d.X u s).bend (wallop G s) := by
  have hk : (0 : Hy ℝ) < K := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000)
  unfold Wind X a
  rw [side_variance]
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  have hcomp (x : Hy ℝ) : (dry.curve G).run ((dial G variance s).run x) =
      (wallop G s).run ((cool.curve G).run x) := by
    change dry.val * effect variance s x = dry.val * effect variance s (K * (K⁻¹ * x))
    rw [mul_inv_cancel_left₀ hk.ne']
  apply le_antisymm
  · change (flagRescore ((d.x u s).bend (dial G variance s) w) (dry.curve G).run (dry.curve G).mono
      (fun hm => (dry.curve G).mod hm) (dry.curve G).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := (d.x u s).bend (dial G variance s) w) (f := (dry.curve G).run)
      (hf_mono := (dry.curve G).mono) (hf_mod := fun hm => (dry.curve G).mod hm) (hf_int := (dry.curve G).internal)]
    intro a ha
    change (flagRescore (d.x u s w) (dial G variance s).run (dial G variance s).mono
      (fun hm => (dial G variance s).mod hm) (dial G variance s).internal).cut a ≤ _
    rw [cut_flagRescore_le (X := d.x u s w) (f := (dial G variance s).run)
      (hf_mono := (dial G variance s).mono) (hf_mod := fun hm => (dial G variance s).mod hm) (hf_int := (dial G variance s).internal)]
    intro b hb
    have htb : t ≤ (wallop G s).run ((cool.curve G).run b) := by
      rw [← hcomp]; exact ha.trans (mul_le_mul_of_nonneg_left hb dry.nn)
    exact (le_cut_flagRescore (X := d.x u s w) (f := (cool.curve G).run)
      (hf_mono := (cool.curve G).mono) (hf_mod := fun hm => (cool.curve G).mod hm) (hf_int := (cool.curve G).internal) le_rfl).trans
      (le_cut_flagRescore (X := (d.x u s).bend (cool.curve G) w) (f := (wallop G s).run)
        (hf_mono := (wallop G s).mono) (hf_mod := fun hm => (wallop G s).mod hm) (hf_int := (wallop G s).internal) htb)
  · change (flagRescore ((d.x u s).bend (cool.curve G) w) (wallop G s).run (wallop G s).mono
      (fun hm => (wallop G s).mod hm) (wallop G s).internal).cut t ≤ _
    rw [cut_flagRescore_le (X := (d.x u s).bend (cool.curve G) w) (f := (wallop G s).run)
      (hf_mono := (wallop G s).mono) (hf_mod := fun hm => (wallop G s).mod hm) (hf_int := (wallop G s).internal)]
    intro a ha
    change (flagRescore (d.x u s w) (cool.curve G).run (cool.curve G).mono
      (fun hm => (cool.curve G).mod hm) (cool.curve G).internal).cut a ≤ _
    rw [cut_flagRescore_le (X := d.x u s w) (f := (cool.curve G).run)
      (hf_mono := (cool.curve G).mono) (hf_mod := fun hm => (cool.curve G).mod hm) (hf_int := (cool.curve G).internal)]
    intro b hb
    have htb : t ≤ (dry.curve G).run ((dial G variance s).run b) := by
      rw [hcomp]; exact ha.trans ((wallop G s).mono hb)
    exact (le_cut_flagRescore (X := d.x u s w) (f := (dial G variance s).run)
      (hf_mono := (dial G variance s).mono) (hf_mod := fun hm => (dial G variance s).mod hm) (hf_int := (dial G variance s).internal) le_rfl).trans
      (le_cut_flagRescore (X := (d.x u s).bend (dial G variance s) w) (f := (dry.curve G).run)
        (hf_mono := (dry.curve G).mono) (hf_mod := fun hm => (dry.curve G).mod hm) (hf_int := (dry.curve G).internal) htb)

abbrev punch (G : Scale) [PlayerDials.Deep G] : G.R := res G (2 * clip)

theorem wind_energy (d : Deck E) (u : Pairing) (s : Bit) :
    (d.Wind u s).energy ≤ res G (2 * clip ^ 4) + 2 * (punch G) ^ 2 * (d.X u s).energy := by
  rw [d.wind]
  have mclip : G.Mod clip := q_mod_deep (by omega)
  have m2c4 : G.Mod (2 * clip ^ 4) := mod_mul (mod_two G) (by rw [show clip ^ 4 = (clip ^ 2) ^ 2 by ring]; exact mod_pow2 (mod_pow2 mclip))
  have m2c : G.Mod (2 * clip) := mod_mul (mod_two G) mclip
  unfold Ray.energy Ray.pair
  have hmean_rhs : res G (2 * clip ^ 4) + 2 * punch G ^ 2 * E.mean (fun w => R12EngineLift.Flag.pairCuts (d.X u s w).cut (d.X u s w).cut) =
      E.mean (fun w => res G (2 * clip ^ 4) * (E.V w).dim + 2 * punch G ^ 2 * R12EngineLift.Flag.pairCuts (d.X u s w).cut (d.X u s w).cut) := by
    rw [E.mean_add (approx_mul _ E.dim_approx) (approx_mul _ (E.ray_pair_approx (d.X u s) (d.X u s))),
      E.mean_const_dim, E.mean_mul _ (E.ray_pair_approx (d.X u s) (d.X u s))]
  rw [hmean_rhs]
  refine E.mean_mono (E.ray_pair_approx ((d.X u s).bend (wallop G s)) ((d.X u s).bend (wallop G s)))
    (approx_add (approx_mul _ E.dim_approx) (approx_mul _ (E.ray_pair_approx (d.X u s) (d.X u s)))) fun w => ?_
  obtain ⟨F, x, _, _⟩ := flagFrame (d.X u s w) (d.X u s w)
  let wx : F.Code (((d.X u s).bend (wallop G s)) w) := x.combine x (fun t _ => (wallop G s).run t)
    ⟨fun hk _ => (wallop G s).mono hk, fun hk _ => (wallop G s).mod hk, fun P a _ ha _ => (wallop G s).internal P a ha⟩
  rw [wx.pair wx, x.pair x, ← F.sum_mass,
    ← hsum_mul_left F.small (res G (2 * clip ^ 4)) (frame_mass_approx F),
    ← hsum_mul_left F.small (2 * punch G ^ 2) (frame_code_pair_approx x x),
    ← hsum_add F.small (approx_mul _ (frame_mass_approx F)) (approx_mul _ (frame_code_pair_approx x x))]
  refine hsum_le F.small (frame_code_pair_approx wx wx)
    (approx_add (approx_mul _ (frame_mass_approx F)) (approx_mul _ (frame_code_pair_approx x x))) fun i => ?_
  have hpt : (wallop G s).run (x.val i) ^ 2 ≤ 2 * clip ^ 4 + 2 * (2 * clip) ^ 2 * x.val i ^ 2 := by
    rw [wallop_eq]
    have hsq1 : (signVal s * squareVal (x.val i)) ^ 2 ≤ clip ^ 4 := by
      have hsq_le : squareVal (x.val i) ≤ clip ^ 2 := by
        unfold squareVal
        exact pow_le_pow_left₀ (le_min (abs_nonneg _) (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le) (min_le_right _ _) 2
      have hsq_nn : 0 ≤ squareVal (x.val i) := sq_nonneg _
      rcases signs s with rfl | rfl
      · rw [signVal_plus, one_mul, show clip ^ 4 = (clip ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ hsq_nn hsq_le 2
      · rw [signVal_minus, neg_one_mul, neg_sq, show clip ^ 4 = (clip ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ hsq_nn hsq_le 2
    have hsq_nn2 : 0 ≤ (signVal s * squareVal (x.val i) - 2 * clip * x.val i) ^ 2 := sq_nonneg _
    have h2ab : (signVal s * squareVal (x.val i) + 2 * clip * x.val i) ^ 2 +
        (signVal s * squareVal (x.val i) - 2 * clip * x.val i) ^ 2 =
        2 * (signVal s * squareVal (x.val i)) ^ 2 + 2 * (2 * clip) ^ 2 * x.val i ^ 2 := by ring
    linarith only [hsq1, hsq_nn2, h2ab]
  have hres := res_mono (mod_pow2 ((wallop G s).mod (x.mod i)))
    (mod_add m2c4 (mod_mul (mod_mul (mod_two G) (mod_pow2 m2c)) (mod_pow2 (x.mod i)))) hpt
  rw [res_pow2_of_mod ((wallop G s).mod (x.mod i)),
    res_add_of_mod m2c4 (mod_mul (mod_mul (mod_two G) (mod_pow2 m2c)) (mod_pow2 (x.mod i))),
    res_mul_of_mod (mod_mul (mod_two G) (mod_pow2 m2c)) (mod_pow2 (x.mod i)),
    res_mul_of_mod (mod_two G) (mod_pow2 m2c), res_two G, res_pow2_of_mod m2c, res_pow2_of_mod (x.mod i)] at hres
  have hm := F.mass_nonneg i
  have hmul := mul_le_mul_of_nonneg_right hres hm
  change wx.res i * wx.res i * F.mass i ≤ res G (2 * clip ^ 4) * F.mass i + 2 * punch G ^ 2 * (x.res i * x.res i * F.mass i)
  have hwx : wx.res i = res G ((wallop G s).run (x.val i)) := rfl
  have hx' : x.res i = res G (x.val i) := rfl
  rw [hwx, hx']; unfold punch; rw [sq, sq] at hmul; linarith only [hmul]

end Deck
end PlayNumbers

/-! ## 8. `Play/First`: Peeling, Burn, and First Statistics -/

section PlayFirst
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def peel (b x : Hy ℝ) : Hy ℝ := max 0 (x - |b| / 2) + min 0 (x + |b| / 2)

def peeling (G : Scale) (b : Hy ℝ) : Curve G where
  run := peel b
  mono x y h := by
    unfold peel
    have h1 : max (0 : Hy ℝ) (x - |b| / 2) ≤ max 0 (y - |b| / 2) := max_le_max_left 0 (by linarith)
    have h2 : min (0 : Hy ℝ) (x + |b| / 2) ≤ min 0 (y + |b| / 2) := min_le_min_left 0 (by linarith)
    exact add_le_add h1 h2
  mod {x} hx := by
    unfold peel
    have hab : |max 0 (x - |b| / 2) + min 0 (x + |b| / 2)| ≤ |x| := by
      have hb : 0 ≤ |b| / 2 := div_nonneg (abs_nonneg b) zero_le_two
      rcases le_total x (-(|b| / 2)) with h1 | h1
      · have h1a : x - |b| / 2 ≤ 0 := by linarith
        have h1b : x + |b| / 2 ≤ 0 := by linarith
        have h1c : x ≤ 0 := by linarith
        rw [max_eq_left h1a, zero_add, min_eq_right h1b, abs_of_nonpos h1b, abs_of_nonpos h1c]; linarith
      · rcases le_total x (|b| / 2) with h2 | h2
        · have h2a : x - |b| / 2 ≤ 0 := by linarith
          have h2b : 0 ≤ x + |b| / 2 := by linarith
          rw [max_eq_left h2a, min_eq_left h2b, add_zero, abs_zero]; exact abs_nonneg x
        · have h3a : 0 ≤ x - |b| / 2 := by linarith
          have h3b : 0 ≤ x + |b| / 2 := by linarith
          have h3c : 0 ≤ x := by linarith
          rw [max_eq_right h3a, min_eq_left h3b, add_zero, abs_of_nonneg h3a, abs_of_nonneg h3c]; linarith
    exact mod_of_abs_le hx hab
  internal P _ hu :=
    internal_real_add
      (internal_real_max (internalConst P.obj (B := fixed ℝ) 0)
        (internal_real_sub hu (internalConst P.obj (B := fixed ℝ) (|b| / 2))))
      (internal_real_min (internalConst P.obj (B := fixed ℝ) 0)
        (internal_real_add hu (internalConst P.obj (B := fixed ℝ) (|b| / 2))))

omit [PlayerDials.Deep G] in
theorem peel_soft {p : G.R} (b : Hy ℝ) : (peeling G b).Gentle p 1 where
  lip {x y} h := by
    change peel b y - peel b x ≤ 1 * (y - x)
    rw [one_mul]; unfold peel
    have h1 : max 0 (y - |b| / 2) - max 0 (x - |b| / 2) ≤ y - x := by
      rcases le_total (x - |b| / 2) 0 with hx | hx <;> rcases le_total (y - |b| / 2) 0 with hy | hy
      · rw [max_eq_left hx, max_eq_left hy, sub_self]; linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero]; linarith
      · rw [max_eq_right hx, max_eq_left hy]; linarith
      · rw [max_eq_right hx, max_eq_right hy]; linarith
    have h2 : min 0 (y + |b| / 2) - min 0 (x + |b| / 2) ≤ y - x := by
      rcases le_total (x + |b| / 2) 0 with hx | hx <;> rcases le_total (y + |b| / 2) 0 with hy | hy
      · rw [min_eq_right hx, min_eq_right hy]; linarith
      · rw [min_eq_right hx, min_eq_left hy, zero_sub]; linarith
      · rw [min_eq_left hx, min_eq_right hy]; linarith
      · rw [min_eq_left hx, min_eq_left hy, sub_self]; linarith
    have hb : 0 ≤ |b| / 2 := div_nonneg (abs_nonneg b) zero_le_two
    -- Disjointness of positive and negative parts gives sum ≤ y - x!
    rcases le_total x (-|b| / 2) with hx1 | hx1
    · rw [max_eq_left (by linarith : x - |b| / 2 ≤ 0), min_eq_right (by linarith : x + |b| / 2 ≤ 0)]
      rcases le_total y (-|b| / 2) with hy1 | hy1
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; linarith
      · rw [min_eq_left (by linarith : 0 ≤ y + |b| / 2)]
        rcases le_total y (|b| / 2) with hy2 | hy2
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith : 0 ≤ x + |b| / 2), min_eq_left (by linarith : 0 ≤ y + |b| / 2)]
      linarith
  small := grow_one p.val
  zero := by
    change W1.Grow p.val (peel b 0) 1
    unfold peel
    have hb : 0 ≤ |b| / 2 := div_nonneg (abs_nonneg b) zero_le_two
    rw [zero_sub, zero_add, max_eq_left (neg_nonpos.mpr hb), min_eq_left hb, add_zero]
    exact grow_zero p.val

theorem peel_square {b x : Hy ℝ} (n : 0 ≤ b) (h : b ≤ |x|) : x ^ 2 ≤ 4 * peel b x ^ 2 := by
  unfold peel
  rw [abs_of_nonneg n]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    rw [max_eq_right (by linarith), min_eq_left (by linarith), add_zero]
    nlinarith
  · rw [abs_of_nonpos hx] at h
    rw [max_eq_left (by linarith), min_eq_right (by linarith), zero_add]
    nlinarith

def burn (X : E.Ray) (b : Hy ℝ) : G.R := (X.bend (peeling G b)).energy

omit [PlayerDials.Deep G] in
theorem burn_nn (X : E.Ray) (b : Hy ℝ) : 0 ≤ burn X b := Ray.energy_nonneg _

omit [PlayerDials.Deep G] in
theorem burn_beam {p : G.R} {F : Bay E p} {X Y : E.Ray} (e : F.Beam X Y) (b : Hy ℝ) :
    W1.AlmostEq p.val (burn X b).val (burn Y b).val := by
  have h := (e.bend (peel_soft b)).opp.energy
  have hflip : (peeling G b).flip = peeling G b := by
    have hr : (fun x => -(peel b (-x))) = peel b := funext fun x => by
      unfold peel
      have hb : 0 ≤ |b| / 2 := div_nonneg (abs_nonneg b) zero_le_two
      rcases le_total x (-|b| / 2) with h1 | h1
      · rw [max_eq_left (by linarith : x - |b| / 2 ≤ 0), min_eq_right (by linarith : x + |b| / 2 ≤ 0),
          max_eq_right (by linarith : 0 ≤ -x - |b| / 2), min_eq_left (by linarith : 0 ≤ -x + |b| / 2)]; ring
      · rcases le_total x (|b| / 2) with h2 | h2
        · rw [max_eq_left (by linarith : x - |b| / 2 ≤ 0), min_eq_left (by linarith : 0 ≤ x + |b| / 2),
            max_eq_left (by linarith : -x - |b| / 2 ≤ 0), min_eq_left (by linarith : 0 ≤ -x + |b| / 2)]; ring
        · rw [max_eq_right (by linarith : 0 ≤ x - |b| / 2), min_eq_left (by linarith : 0 ≤ x + |b| / 2),
            max_eq_left (by linarith : -x - |b| / 2 ≤ 0), min_eq_right (by linarith : -x + |b| / 2 ≤ 0)]; ring
    cases hc : peeling G b
    have hrun : (peeling G b).run = peel b := rfl
    rw [hc] at hrun; dsimp only at hrun; subst hrun
    unfold Curve.flip; congr 1
  rwa [hflip] at h

abbrev warm : Hy ℝ := Q 501000000
abbrev wGoal (G : Scale) : G.R := res G (Q 500000000)

/-- Insert a `Pairing` into a `Reads` finset. -/
def markMore (r : Reads) (u : Pairing) : Reads := by
  let a := obj_single_tok Pairing
  have h := a.choose_spec.choose_spec
  let tr := exists_pay ((tok_payload r).trans (finsetTok h))
  let tu := exists_pay ((tok_payload u).trans (atStage h tr.choose))
  exact pack (finsetTok (atStage (atStage h tr.choose) tu.choose))
    (fun k => insert (tu.choose_spec.choose k) (tr.choose_spec.choose (tu.choose k)))

theorem mem_markMore (r : Reads) (u x : Pairing) :
    HFinset.mem x (markMore r u) ↔ x = u ∨ HFinset.mem x r := by
  unfold markMore; dsimp only
  set a := obj_single_tok Pairing
  have h := a.choose_spec.choose_spec
  set tr := exists_pay ((tok_payload r).trans (finsetTok h))
  set tu := exists_pay ((tok_payload u).trans (atStage h tr.choose))
  have hm_pay : payload (pack (finsetTok (atStage (atStage h tr.choose) tu.choose))
      (fun k => insert (tu.choose_spec.choose k) (tr.choose_spec.choose (tu.choose k)))) =
      pay tu.choose.stage (fun k => insert (tu.choose_spec.choose k) (tr.choose_spec.choose (tu.choose k))) := payPack _ _
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage (atStage h tr.choose) tu.choose))
  rw [memPay hxs.symm (payAt hm_pay q),
    memPay hxs.symm (payAt (payAt tr.choose_spec.choose_spec.symm tu.choose) q)]
  have hxu : x = u ↔ ∀ᶠ k in base q.stage, xs k = tu.choose_spec.choose (q k) := by
    constructor
    · intro heq; subst heq
      exact pay_eq.mp (hxs.trans (payAt tu.choose_spec.choose_spec.symm q))
    · intro hev
      exact payload_inj (hxs.symm.trans ((pay_eq.mpr hev).trans (payAt tu.choose_spec.choose_spec.symm q).symm))
  rw [hxu]
  have hmem_iff : (∀ᶠ k in base q.stage, xs k ∈ insert (tu.choose_spec.choose (q k)) (tr.choose_spec.choose (tu.choose (q k)))) ↔
      (∀ᶠ k in base q.stage, xs k = tu.choose_spec.choose (q k) ∨ xs k ∈ tr.choose_spec.choose (tu.choose (q k))) := by
    simp only [Finset.mem_insert]
  rw [hmem_iff]
  exact Ultrafilter.eventually_or (f := uf.map (trim q.stage))

namespace Deck
variable {d : Deck E}

structure First (d : Deck E) : Prop where
  add (r : Reads) (u : Pairing) (h : ¬ HFinset.mem u r) :
    Ray.Near (nGoal G) (d.Y (markMore r u) plus) (d.Y r plus + d.X u plus)
  zero : Ray.Near (nGoal G) (d.Y (emptySet Pairing) plus) 0
  low (u : Pairing) : ¬ W1.Much (price G).val (d.X u plus).energy.val 1
  high (u : Pairing) : (d.X u plus).Mild (price G)
  short (r : Reads) : Ray.Near (jGoal G) (pool.on (d.Y r plus)) 0
  tail (u : Pairing) : W1.Much (dGoal G).val (burn (d.X u plus) clip).val 1
  warm_tail (u : Pairing) : W1.Much (wGoal G).val (burn (d.X u plus) warm).val 1

theorem First.copy (h : d.First) {e : Deck E} (k : e.base = d.base) : e.First := by
  have hx : e.X = d.X := by funext u s; unfold X Deck.x; rw [k]
  have hy : e.Y = d.Y := by funext r s; unfold Y; rw [k]
  exact ⟨by rw [hx, hy]; exact h.add, by rw [hy]; exact h.zero,
    by rw [hx]; exact h.low, by rw [hx]; exact h.high,
    by rw [hy]; exact h.short, by rw [hx]; exact h.tail, by rw [hx]; exact h.warm_tail⟩

theorem First.mild (h : d.First) (u : Pairing) (s : Bit) : (d.X u s).Mild (price G) := by
  have he := (d.X_beam u plus).opp.energy
  rw [rev_plus] at he
  rcases signs s with rfl | rfl
  · exact h.high u
  · have hgp : W1.Grow (peak G).val (price G).val 1 := by
      have hmod : G.Mod locPrice.v :=
        mod_of_scale_le Deep.high (mod_of_scale_le
          (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by omega))
          (ErXtrClean.XTR.Lab.scale_moderate locPrice))
      have hpol : W1.Grow polish.v locPrice.v 1 :=
        mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 509000000) (by omega))
          (ErXtrClean.XTR.Lab.scale_moderate locPrice)
      have hpk : W1.Grow (peak G).val polish.v 1 :=
        (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).2
      exact grow_of_mod_grow hmod (grow_changeBase hpk hpol)
    have he' : W1.AlmostEq (price G).val (d.X u plus).energy.val (d.X u minus).energy.val :=
      much_change hgp he
    have hdiff : W1.Grow (price G).val ((d.X u minus).energy.val - (d.X u plus).energy.val) 1 :=
      grow_of_abs_le (grow_one (price G).val) (by
        have hlt : |(d.X u plus).energy.val - (d.X u minus).energy.val| < 1 := by
          by_contra hge; push Not at hge
          exact he' ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hge⟩
        rw [abs_sub_comm, abs_one]; exact hlt.le)
    have hsum := grow_add (h.high u) hdiff
    unfold Ray.Mild; simpa only [add_sub_cancel] using hsum

theorem First.burn_clip (h : d.First) (u : Pairing) (s : Bit) :
    W1.Much (dGoal G).val (burn (d.X u s) clip).val 1 := by
  have he := burn_beam (d.X_beam u plus) clip
  rw [rev_plus] at he
  rcases signs s with rfl | rfl
  · exact h.tail u
  · have hgd : W1.Grow (peak G).val (dGoal G).val 1 :=
      grow_of_mod_grow (q_mod_deep (by omega)) (q_grow_peak (by omega))
    have he' : W1.Much (dGoal G).val ((burn (d.X u plus) clip).val - (burn (d.X u minus) clip).val) 1 :=
      much_change hgd he
    have hsum := much_add (h.tail u) (much_neg he')
    simpa only [neg_sub, add_sub_cancel] using hsum

end Deck
end PlayFirst

end PlayDeck
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
