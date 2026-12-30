import Conjectures.Bsd.S1P751XtrLiveScores.M06bDitherCodec

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Lab Parse, Reel, Horn, Wave, Curve sun/threshold, and Cable Wire/Twin/Cost
   adapted to HXSysGlobal + DitherCodec (zero deferred helpers). -/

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
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open W3.XTR (hpermApply)
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore DitherCodec
open scoped Classical

namespace LabProject

theorem lp_unaryInternal {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem lp_hintToReal_mul (a b : Hy ℤ) : hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) = hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_mul _ _)

theorem lp_hintToReal_lt_iff {a b : Hy ℤ} : hintToReal a < hintToReal b ↔ a < b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyPred₂ (· < ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _) ↔ hyPred₂ (· < ·) _ _
  rw [hyMap_germ, hyMap_germ, hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun _ hk => by exact_mod_cast hk, fun h => h.mono fun _ hk => by exact_mod_cast hk⟩

private theorem mod_min {G : Scale} {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem lp_mod_max {G : Scale} {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem lp_tiny_mul_approx {G : Scale} {a a' b b' : Hy ℝ}
    (ha : G.Tiny (a - a')) (hb : G.Tiny (b - b')) (ma' : G.Mod a') (mb' : G.Mod b') :
    G.Tiny (a * b - a' * b') := by
  have ma : G.Mod a := by
    have h := mod_add (mod_of_tiny ha) ma'; rwa [sub_add_cancel] at h
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact tiny_add (by rw [mul_comm]; exact tiny_mul_mod hb ma) (tiny_mul_mod ha mb')

private theorem zsegMk_hlt {a b : Hy ℤ} (z : Hy ℤ) (hlo : a ≤ z) (hhi : z ≤ b) :
    hyMap₂ (fun x y : ℤ => (y - x).toNat) a z < zsegLen a b := by
  obtain ⟨j, fa, fb, fz, ha, hb, hz⟩ := hy_triple_germ a b z
  rw [← ha, ← hz] at hlo
  rw [← hz, ← hb] at hhi
  have h1 := (hyPred₂_iff (· ≤ ·)).mp hlo
  have h2 := (hyPred₂_iff (· ≤ ·)).mp hhi
  unfold zsegLen; rw [← ha, ← hb, ← hz, hyMap₂_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· < ·)).mpr ?_
  filter_upwards [h1, h2] with k p1 p2
  omega

def zsegMk {a b : Hy ℤ} (z : Hy ℤ) (hlo : a ≤ z) (hhi : z ≤ b) : ZSeg a b :=
  (hFin_of_lt (zsegMk_hlt z hlo hhi)).choose

theorem zsegMk_val {a b : Hy ℤ} (z : Hy ℤ) (hlo : a ≤ z) (hhi : z ≤ b) :
    ZSeg.val (zsegMk z hlo hhi) = z := by
  unfold zsegMk ZSeg.val
  rw [(hFin_of_lt (zsegMk_hlt z hlo hhi)).choose_spec]
  obtain ⟨j, fa, fz, rfl, rfl⟩ := hy_pair_germ a z
  have h1 := (hyPred₂_iff (· ≤ ·)).mp hlo
  unfold hnatToInt
  change hyMap₂ (· + ·) _ (hyMap (fun n : ℕ => (n : ℤ)) (hyMap₂ (fun x y : ℤ => (y - x).toNat) _ _)) = _
  rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
  refine germ_eq.mpr ?_
  filter_upwards [h1] with k hk
  omega

theorem lp_mean_hsum_eq {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {E : Lab C} {I : Obj.{0}} (smI : G.Small I) {f : I → E.Ω → G.R}
    (hf : ∃ u, Approx (I := ProdObj I E.Ω) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => E.mean (fun w => f i w)) = E.mean (fun w => hsum (I := I) (fun i => f i w)) := by
  unfold Lab.mean
  rw [hsum_div smI E.mass (approx_ravg_of_pair (f := f) hf), ravg_hsum_comm (f := f) smI hf]

theorem lp_zseg_val_internal (a b : Hy ℤ) :
    IsInternal (A := ZSeg a b) (B := fixed ℤ) (fun i => ZSeg.val i) := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
    (internalConst (ZSeg a b) (B := fixed ℤ) a)
    (lp_unaryInternal (fun n : ℕ => (n : ℤ)) (hval_internal (zsegLen a b)))
  refine ⟨w, funext fun i => ?_⟩
  rw [← congrFun hw i]; rfl

private theorem much_of_grow {p q x : Hy ℝ} (h : W1.Grow q p 1) (hx : W1.Much q x 1) :
    W1.Much p x 1 := much_change h hx

private theorem much_of_tiny {G : Scale} {p x : Hy ℝ} (mp : G.Mod p) (hx : G.Tiny x) :
    W1.Much p x 1 := much_change mp hx

theorem lp_grow_of_grow {p q x : Hy ℝ} (h : W1.Grow p q 1) (hx : W1.Grow q x 1) :
    W1.Grow p x 1 := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := hx
  rw [abs_one, mul_one] at hm hn
  refine ⟨m * n + n, ?_⟩
  rw [abs_one, mul_one]
  have hbase : max 2 |q| ≤ max 2 |p| ^ (m + 1) := by
    apply max_le
    · calc (2 : Hy ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ max 2 |p| ^ 1 := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 1
        _ ≤ max 2 |p| ^ (m + 1) := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (Nat.succ_le_succ (Nat.zero_le m))
    · exact hm.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (Nat.le_succ m))
  calc |x| ≤ max 2 |q| ^ n := hn
    _ ≤ (max 2 |p| ^ (m + 1)) ^ n := pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hbase n
    _ = max 2 |p| ^ ((m + 1) * n) := (pow_mul _ _ _).symm
    _ = max 2 |p| ^ (m * n + n) := by ring_nf

theorem lp_almostLE_mul_nonneg {p L a b : Hy ℝ} (hLnn : 0 ≤ L) (hL : W1.Grow p L 1)
    (h : W1.AlmostLE p a b) : W1.AlmostLE p (L * a) (L * b) := by
  change W1.Much p (max (a - b) 0) 1 at h
  change W1.Much p (max (L * a - L * b) 0) 1
  have hm : max (L * a - L * b) 0 = L * max (a - b) 0 := by
    rw [← mul_sub]
    rcases le_total (a - b) 0 with h1 | h1
    · rw [max_eq_right h1, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hLnn h1)]
    · rw [max_eq_left h1, max_eq_left (mul_nonneg hLnn h1)]
  rw [hm, mul_comm]; exact much_mul_grow h hL

/-! ## 1. `Parse` (`Lab/Parse.lean`) -/

section ParseSec
variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {C' : HXSysGlobal H μ}
variable [EngineHxLaws C] [EngineHxLaws C'] {E : Lab C} {D : Lab C'}
variable {p : G.R} {q : H.R}

/-- Through-tier lattice morphism on cuts (`Lab/Parse.lean`). -/
structure Parse (p : G.R) (q : H.R) (rel : E.Cut → D.Cut → Prop) : Prop where
  top : rel ⊤ ⊤
  bot : rel ⊥ ⊥
  inf {a b u v} : rel a u → rel b v → rel (a ⊓ b) (u ⊓ v)
  sup {a b u v} : rel a u → rel b v → rel (a ⊔ b) (u ⊔ v)
  mono {a b u v} : rel a u → rel b v → wall p a ≤ wall p b → wall q u ≤ wall q v

namespace Parse

theorem eq {rel : E.Cut → D.Cut → Prop} (h : Parse p q rel)
    {a b u v} (x : rel a u) (y : rel b v) (e : wall p a = wall p b) :
    wall q u = wall q v :=
  le_antisymm (h.mono x y e.le) (h.mono y x e.ge)

theorem compl {rel : E.Cut → D.Cut → Prop} (h : Parse p q rel)
    {a b u v} (x : rel a u) (y : rel b v)
    (e : IsCompl (wall p a) (wall p b)) : IsCompl (wall q u) (wall q v) := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← wall_inf, ← wall_sup,
    ← wall_bot, ← wall_top] at e ⊢
  exact ⟨h.eq (h.inf x y) h.bot e.1, h.eq (h.sup x y) h.top e.2⟩

theorem go {rel : E.Cut → D.Cut → Prop} (h : Parse p q rel)
    {a a' b b' c u u' v v' w} (x : rel a u) (x' : rel a' u')
    (y : rel b v) (y' : rel b' v') (z : rel c w)
    (g : Go p a a' b b' c) : Go q u u' v v' w :=
  ⟨h.compl x x' g.left, h.compl y y' g.right,
   h.mono x (h.sup (h.inf x y) (h.inf x y')) g.ports,
   h.mono (h.inf x y) z g.horn⟩

end Parse
end ParseSec

/-! ## 2. `Reel`, 2D Spin Decomposition (`pair_zbox`), `trace`, and `sum_back` -/

section ReelSec
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {p : G.R}

theorem ray_cut_zero (t : Hy ℝ) :
    (0 : E.Ray).cut t = if t ≤ 0 then ⊤ else ⊥ := by
  apply Cut.ext; intro w
  change (flagZero (E.V w)).cut t = (if t ≤ 0 then (⊤ : E.Cut) else ⊥) w
  split_ifs with h <;> simp [flagZero, flagConst, h]

/-- Integer reel `[-r, r]` for telescoping sums (`Lab/Reel.lean`). -/
structure Reel (p : G.R) where
  r : Hy ℤ
  nn : 0 ≤ r
  tame : W1.Grow p.val (hintToReal r) 1

namespace Reel
variable (R : Reel p)

def count : Hy ℕ := hyMap (fun z : ℤ => z.toNat) (2 * R.r)
abbrev Edge : Obj.{0} := HFin R.count

theorem count_val : hnatToInt R.count = 2 * R.r := by
  obtain ⟨j, fr, hfr⟩ := hy_single_germ R.r
  have hnn : 0 ≤ R.r := R.nn
  rw [← hfr, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at hnn
  have hnn' := (hyPred₂_iff (· ≤ ·)).mp hnn
  unfold count hnatToInt
  rw [← hfr, show (2 : Hy ℤ) = germ j (fun _ => (2 : ℤ)) from (germ_const _ _).symm]
  change hyMap (fun n : ℕ => (n : ℤ)) (hyMap (fun z : ℤ => z.toNat) (hyMap₂ (· * ·) _ _)) = hyMap₂ (· * ·) _ _
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (hnn'.mono fun k hk => Int.toNat_of_nonneg (by omega))

theorem mod : G.Mod (hintToReal R.r) := mod_of_grow R.tame (mod_mem p.property)

theorem count_mod : G.Mod (hnatToReal R.count) := by
  have heq : hnatToReal R.count = 2 * hintToReal R.r := by
    rw [← nat_z_real, R.count_val, lp_hintToReal_mul, show hintToReal (2 : Hy ℤ) = 2 by
      change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num]
  rw [heq]; exact mod_mul (mod_two G) R.mod

theorem small : G.Small R.Edge :=
  ⟨(finite_fin R.count).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact R.count_mod⟩

theorem short : W1.Grow p.val (res G (hnatToReal (hcard R.Edge))).val 1 := by
  rw [card_fin]
  have heq : hnatToReal R.count = 2 * hintToReal R.r := by
    rw [← nat_z_real, R.count_val, lp_hintToReal_mul, show hintToReal (2 : Hy ℤ) = 2 by
      change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num]
  exact grow_of_mod_grow R.count_mod (by rw [heq]; exact grow_mul_nat 2 R.tame)

def mark (i : R.Edge) : Hy ℤ := -R.r + hnatToInt (hval i) + 1

theorem mark_internal : IsInternal (A := R.Edge) (B := fixed ℤ) R.mark := by
  have h1 := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
    (internalConst R.Edge (B := fixed ℤ) (-R.r)) (internalComp hnatToInt_internal (hval_internal R.count))
  exact ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b) h1 (internalConst R.Edge (B := fixed ℤ) 1)

theorem bounds (i : R.Edge) : -R.r < R.mark i ∧ R.mark i ≤ R.r := by
  have hc := R.count_val
  have hlt : hval i < R.count := hFin_val_lt i
  generalize hvi : hval i = vi at hlt ⊢
  obtain ⟨j, fr, fc, fi, hfr, hfc, hfi⟩ := hy_triple_germ R.r R.count vi
  rw [← hfr, ← hfc] at hc
  rw [← hfc, ← hfi] at hlt
  have hc' : ∀ᶠ k in base j, (fc k : ℤ) = 2 * fr k := by
    rw [show (2 : Hy ℤ) = germ j (fun _ => (2 : ℤ)) from (germ_const _ _).symm] at hc
    change hyMap (fun n : ℕ => (n : ℤ)) _ = hyMap₂ (· * ·) _ _ at hc
    rw [hyMap_germ, hyMap₂_germ] at hc; exact germ_eq.mp hc
  have hlt' := (hyPred₂_iff (· < ·)).mp hlt
  unfold mark; rw [hvi, ← hfr, ← hfi]
  rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
  constructor
  · change hyPred₂ (· < ·) (hyMap (fun z : ℤ => -z) _)
      (hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap (fun z : ℤ => -z) _) (hyMap (fun n : ℕ => (n : ℤ)) _)) _)
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ, hyMap₂_germ]
    exact (hyPred₂_iff (· < ·)).mpr (hc'.and hlt' |>.mono fun _ ⟨_, _⟩ => by omega)
  · change hyPred₂ (· ≤ ·)
      (hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap (fun z : ℤ => -z) _) (hyMap (fun n : ℕ => (n : ℤ)) _)) _) _
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ, hyMap₂_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hc'.and hlt' |>.mono fun _ ⟨h1, h2⟩ => by omega)

private theorem extendFinArr (n : Hy ℕ) (u : Arr (HFin (n + 1)) (fixed ℝ)) :
    ∃ ug : Arr (fixed ℕ) (fixed ℝ), ∀ i : HFin (n + 1), ieval ug (hval i) = ieval u i := by
  obtain ⟨j, fn, hfn⟩ := hy_single_germ n
  have hn1 : n + 1 = germ j (fun k => fn k + 1) := by
    rw [← hfn, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    change hyMap₂ (· + ·) _ _ = _; rw [hyMap₂_germ]
  obtain ⟨r, fu, hfu⟩ := exists_pay ((tok_payload u).trans (arrTok (fin_token hn1) (fixedTok ℝ j)))
  let ug : Arr (fixed ℕ) (fixed ℝ) :=
    pack (arrTok (fixedTok ℕ r.stage) (fixedTok ℝ r.stage))
      (fun k (m : ℕ) => if hm : m < fn (r k) + 1 then fu k ⟨m, hm⟩ else 0)
  have hpug : payload ug = pay r.stage (fun k (m : ℕ) => if hm : m < fn (r k) + 1 then fu k ⟨m, hm⟩ else 0) :=
    payPack (arrTok (fixedTok ℕ r.stage) (fixedTok ℝ r.stage)) _
  refine ⟨ug, fun i => ?_⟩
  have hnr1 : n + 1 = germ r.stage (fun k => fn (r k) + 1) := reindexNat hn1 r
  obtain ⟨r', xi, hxi⟩ := exists_pay ((tok_payload i).trans (fin_token hnr1))
  have hnr1' : n + 1 = germ r'.stage (fun k => fn (r (r' k)) + 1) := reindexNat hnr1 r'
  have hv : hval i = germ r'.stage (fun k => (xi k).val) := valPay hnr1' hxi.symm
  have hvp : payload (show fixed ℕ from hval i) = pay r'.stage (fun k => (xi k).val) :=
    payFixed (hval i) hv
  have hev1 := evalPay (fixedTok ℝ r'.stage) (payAt hpug r') hvp
  have hev2 := evalPay (fixedTok ℝ r'.stage) (payAt hfu.symm r') hxi.symm
  rw [fixedPay hev1, fixedPay hev2]
  exact germ_eq.mpr (Eventually.of_forall fun k => by dsimp only; rw [dite_eq_left (xi k).isLt])

theorem telescopeNat {f : Hy ℤ → G.R} {u : Arr (HFin (R.count + 1)) (fixed ℝ)}
    (hu : ∀ i : HFin (R.count + 1), G.EqMod (ieval u i) (f (-R.r + hnatToInt (hval i))).val) :
    f R.r - f (-R.r) = hsum (I := R.Edge) (fun i => f (R.mark i) - f (R.mark i - 1)) := by
  let g : Hy ℕ → G.R := fun n => f (-R.r + hnatToInt n)
  obtain ⟨ug, hug⟩ := extendFinArr R.count u
  have hgu : ∀ k : Hy ℕ, k ≤ R.count → G.EqMod (ieval ug k) (g k).val := fun k hk => by
    have hlt : k < R.count + 1 := by
      obtain ⟨j, fk, fc, h1, h2⟩ := hy_pair_germ k R.count
      rw [← h1, ← h2] at hk ⊢
      rw [show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
      change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
      rw [hyMap₂_germ]
      refine (hyPred₂_iff (· < ·)).mpr ?_
      filter_upwards [(hyPred₂_iff (· ≤ ·)).mp hk] with s hs; omega
    obtain ⟨i, hi⟩ := hFin_of_lt hlt
    rw [← hi, hug i]; exact hu i
  have hstep := hsum_hFin_step R.count_mod hgu
  have hgn : g R.count = f R.r := by
    dsimp only [g]; rw [R.count_val, show -R.r + 2 * R.r = R.r by ring]
  have hg0 : g 0 = f (-R.r) := by
    dsimp only [g]
    have h0 : hnatToInt (0 : Hy ℕ) = 0 := by
      change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std]; rfl
    rw [h0, add_zero]
  rw [hgn, hg0] at hstep
  rw [← hstep]
  refine congrArg (hsum (I := R.Edge)) (funext fun i => ?_)
  dsimp only [g, mark]
  have hs : hnatToInt (hval i + 1) = hnatToInt (hval i) + 1 := by
    obtain ⟨j, fi, hfi⟩ := hy_single_germ (hval i)
    rw [← hfi, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm,
      show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
    unfold hnatToInt; change hyMap _ (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) (hyMap _ _) _
    rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => by push_cast; ring)
  rw [hs, show -R.r + (hnatToInt (hval i) + 1) = -R.r + hnatToInt (hval i) + 1 by ring,
    show -R.r + hnatToInt (hval i) + 1 - 1 = -R.r + hnatToInt (hval i) by ring]

theorem telescope {f : Hy ℤ → G.R} {u : Arr (fixed ℤ) (fixed ℝ)}
    (hu : ∀ z : Hy ℤ, -R.r ≤ z → z ≤ R.r → G.EqMod (ieval u z) (f z).val) :
    f R.r - f (-R.r) = hsum (I := R.Edge) (fun i => f (R.mark i) - f (R.mark i - 1)) := by
  let g : Hy ℕ → G.R := fun n => f (-R.r + hnatToInt n)
  obtain ⟨uA, huA⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
    (internalConst (fixed ℕ) (B := fixed ℤ) (-R.r)) hnatToInt_internal
  obtain ⟨ug, hug⟩ := internalComp ⟨u, rfl⟩ ⟨uA, rfl⟩
  have hgu : ∀ k : Hy ℕ, k ≤ R.count → G.EqMod (ieval ug k) (g k).val := fun k hk => by
    rw [← congrFun hug k, ← congrFun huA k]
    refine hu (-R.r + hnatToInt k) ?_ ?_
    · rw [← hintToReal_le_iff, hintToReal_add, hintToReal_neg]
      have hnn := hintToReal_mono (nat_z_nn k); rw [hintToReal_zero] at hnn; linarith
    · have hle : hnatToInt k ≤ hnatToInt R.count := by
        obtain ⟨j, fk, fc, h1, h2⟩ := hy_pair_germ k R.count
        rw [← h1, ← h2] at hk ⊢; unfold hnatToInt; rw [hyMap_germ, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hk).mono fun _ h => Int.ofNat_le.mpr h)
      rw [R.count_val] at hle
      rw [← hintToReal_le_iff, hintToReal_add, hintToReal_neg]
      have hle' := hintToReal_mono hle
      rw [lp_hintToReal_mul, show hintToReal (2 : Hy ℤ) = 2 by
        change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num] at hle'
      linarith
  have hstep := hsum_hFin_step R.count_mod hgu
  have hgn : g R.count = f R.r := by
    dsimp only [g]; rw [R.count_val, show -R.r + 2 * R.r = R.r by ring]
  have hg0 : g 0 = f (-R.r) := by
    dsimp only [g]
    have h0 : hnatToInt (0 : Hy ℕ) = 0 := by
      change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std]; rfl
    rw [h0, add_zero]
  rw [hgn, hg0] at hstep
  rw [← hstep]; congr 1; funext i
  dsimp only [g, mark]
  have hs : hnatToInt (hval i + 1) = hnatToInt (hval i) + 1 := by
    obtain ⟨j, fi, hfi⟩ := hy_single_germ (hval i)
    rw [← hfi, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm,
      show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
    unfold hnatToInt; change hyMap _ (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) (hyMap _ _) _
    rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => Int.natCast_add _ _)
  rw [hs, add_sub_cancel_right, add_assoc]

/-- Reversal bijection `turn` on `HFin n`. -/
def turnArr (n : Hy ℕ) : Arr (HFin n) (HFin n) := by
  let st := hy_single_germ n
  exact pack (arrTok (fin_token st.choose_spec.choose_spec.symm) (fin_token st.choose_spec.choose_spec.symm))
    (fun _ i => i.rev)

theorem turnArr_val (n : Hy ℕ) (i : HFin n) : hval (ieval (turnArr n) i) + hval i + 1 = n := by
  let st := hy_single_germ n
  have hn : n = germ st.choose st.choose_spec.choose := st.choose_spec.choose_spec.symm
  have hp : payload (turnArr n) = pay st.choose (fun k (a : Fin (st.choose_spec.choose k)) => a.rev) :=
    payPack (arrTok (fin_token hn) (fin_token hn)) _
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn))
  have hnr : n = germ r.stage (fun k => st.choose_spec.choose (r k)) := reindexNat hn r
  have hev := evalPay (fin_token hnr) (payAt hp r) hxs.symm
  rw [valPay hnr hev, valPay hnr hxs.symm]
  refine Eq.trans ?_ hnr.symm
  rw [show (1 : Hy ℕ) = germ r.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
  change hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _ = _
  rw [hyMap₂_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => by have := (xs k).isLt; simp only [Fin.val_rev]; omega)

theorem turnArr_bij (n : Hy ℕ) : Function.Bijective (ieval (turnArr n)) := by
  apply Function.Involutive.bijective; intro i
  apply hFin_val_inj
  have h1 := turnArr_val n i
  have h2 := turnArr_val n (ieval (turnArr n) i)
  obtain ⟨j, fa, fb, fc, hfa, hfb, hfc⟩ := hy_triple_germ (hval (ieval (turnArr n) (ieval (turnArr n) i))) (hval (ieval (turnArr n) i)) (hval i)
  obtain ⟨r, fn, hfn⟩ := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ j))
  have hn := fixedPay (x := (show fixed ℕ from n)) hfn.symm
  rw [reindexGerm hfb.symm r, reindexGerm hfc.symm r, hn,
    show (1 : Hy ℕ) = germ r.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at h1
  rw [reindexGerm hfa.symm r, reindexGerm hfb.symm r, hn,
    show (1 : Hy ℕ) = germ r.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at h2
  have h1' : ∀ᶠ k in base r.stage, fb (r k) + fc (r k) + 1 = fn k := by
    change hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _ = _ at h1
    rw [hyMap₂_germ, hyMap₂_germ] at h1
    exact germ_eq.mp h1
  have h2' : ∀ᶠ k in base r.stage, fa (r k) + fb (r k) + 1 = fn k := by
    change hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _ = _ at h2
    rw [hyMap₂_germ, hyMap₂_germ] at h2
    exact germ_eq.mp h2
  rw [reindexGerm hfa.symm r, reindexGerm hfc.symm r]
  refine germ_eq.mpr ?_
  filter_upwards [h1', h2'] with k e1 e2
  omega

theorem mark_turn (i : R.Edge) : R.mark (ieval (turnArr R.count) i) = 1 - R.mark i := by
  have h1 := turnArr_val R.count i
  have hc := R.count_val
  have h1z : hnatToInt (hval (ieval (turnArr R.count) i)) + hnatToInt (hval i) + 1 = 2 * R.r := by
    rw [← hc]
    generalize hv1 : hval (ieval (turnArr R.count) i) = v1 at h1 ⊢
    generalize hv2 : hval i = v2 at h1 ⊢
    rw [← h1]
    obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ v1 v2
    rw [← ha, ← hb, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm,
      show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
    unfold hnatToInt
    change hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap _ _) (hyMap _ _)) _ = hyMap _ (hyMap₂ (· + ·) (hyMap₂ (· + ·) _ _) _)
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => by push_cast; ring)
  unfold mark
  have h1r := congrArg hintToReal h1z
  have htr : hintToReal (-R.r + hnatToInt (hval (ieval (turnArr R.count) i)) + 1) =
      hintToReal (1 - (-R.r + hnatToInt (hval i) + 1)) := by
    simp only [hintToReal_add, hintToReal_sub, hintToReal_neg, hintToReal_one, lp_hintToReal_mul,
      show hintToReal (2 : Hy ℤ) = 2 by
        change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num] at h1r ⊢
    linarith
  exact le_antisymm (hintToReal_le_iff.mp htr.le) (hintToReal_le_iff.mp htr.ge)

theorem sum_back {f : Hy ℤ → G.R} (hf : ∃ u, Approx (I := R.Edge) (fun i => f (R.mark i)) u) :
    hsum (I := R.Edge) (fun i => f (R.mark i)) = hsum (I := R.Edge) (fun i => f (1 - R.mark i)) :=
  hsum_reindex R.small R.small (turnArr R.count) (turnArr_bij R.count) hf fun i => by rw [R.mark_turn i]

set_option maxHeartbeats 600000 in
private theorem frame_spin_sum {V : C.Obj} {X : Flag V} (h : X.ZOn (-R.r) R.r)
    {F : Frame V} (x : F.Code X) {k : F.index} (hzero : ¬ F.low k ≤ F.high k) :
    hsum (I := R.Edge) (fun i => res G (if hintToReal (R.mark i) ≤ x.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2))) =
      x.res k := by
  have hlo : -hintToReal R.r ≤ x.val k := by
    by_contra hlt
    have htop : X.cut (-hintToReal R.r) = ⊤ := h.within.low (by rw [hintToReal_neg])
    have hle := (x.marks (-hintToReal R.r)).no hlt
    rw [htop] at hle; exact hzero (le_top.trans hle)
  have hhi : x.val k ≤ hintToReal R.r := by
    by_contra hlt; push Not at hlt
    have hbot : X.cut (x.val k) = ⊥ := h.within.high hlt
    have hle := (x.marks (x.val k)).yes le_rfl
    rw [hbot] at hle; exact hzero (hle.trans bot_le)
  have hint_x : hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)) = x.val k := by
    by_contra hne
    have hgt : x.val k < hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)) :=
      lt_of_le_of_ne (le_ceilR _) (Ne.symm hne)
    have h1 := (x.marks (x.val k)).yes le_rfl
    have h2 := (x.marks (hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)))).no (not_le_of_gt hgt)
    rw [h.integral (x.val k)] at h2
    exact hzero (h1.trans h2)
  let zx : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) (x.val k)
  let trk : Hy ℤ → G.R := fun j => res G (min (x.val k) (hintToReal j) + (hintToReal R.r - hintToReal j) / 2)
  obtain ⟨utrk, hutrk⟩ : ∃ u : Arr (fixed ℤ) (fixed ℝ), ∀ j : Hy ℤ, -R.r ≤ j → j ≤ R.r → G.EqMod (ieval u j) (trk j).val := by
    have hjr : IsInternal (A := fixed ℤ) (B := fixed ℝ) hintToReal :=
      lp_unaryInternal (fun z : ℤ => (z : ℝ)) (internalId (fixed ℤ))
    have hsub := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a - b) (internalConst _ (hintToReal R.r)) hjr
    have hdiv := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a / b) hsub (internalConst _ (2 : Hy ℝ))
    have hmin := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => min a b) (internalConst _ (x.val k)) hjr
    obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a + b) hmin hdiv
    refine ⟨u, fun j hjl hjh => ?_⟩
    rw [← congrFun hu j]
    have mj : G.Mod (hintToReal j) := mod_of_abs_le R.mod
      (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hjl, hintToReal_mono hjh⟩)
    have hdiv2 : ∀ {a : Hy ℝ}, G.Mod a → G.Mod (a / 2) := fun ha => by
      rw [div_eq_mul_one_div]; exact mod_mul ha (mod_half G)
    have heq_u : hyMap₂ (fun a b : ℝ => a + b)
        (hyMap₂ (fun a b : ℝ => min a b) (x.val k) (hintToReal j))
        (hyMap₂ (fun a b : ℝ => a / b) (hyMap₂ (fun a b : ℝ => a - b) (hintToReal R.r) (hintToReal j)) 2) =
        min (x.val k) (hintToReal j) + (hintToReal R.r - hintToReal j) / 2 := rfl
    change G.EqMod (hyMap₂ (fun a b : ℝ => a + b) _ _) (trk j).val
    rw [heq_u]
    exact res_approx (mod_add (mod_min (x.mod k) mj) (hdiv2 (mod_sub R.mod mj)))
  have htel := R.telescope hutrk
  have hends : trk R.r - trk (-R.r) = x.res k := by
    dsimp only [trk]
    rw [min_eq_left hhi, sub_self, zero_div, add_zero, hintToReal_neg,
      min_eq_right hlo, sub_neg_eq_add, show hintToReal R.r + hintToReal R.r = 2 * hintToReal R.r by ring,
      mul_div_cancel_left₀ _ (by norm_num : (2 : Hy ℝ) ≠ 0),
      show -hintToReal R.r + hintToReal R.r = 0 by ring, res_zero, sub_zero]
    exact rfl
  rw [← hends, htel]
  refine congrArg (hsum (I := R.Edge)) (funext fun i => ?_)
  have hb := R.bounds i
  have hm1 : G.Mod (hintToReal (R.mark i)) :=
    mod_of_abs_le R.mod (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hb.1.le, hintToReal_mono hb.2⟩)
  have hm0 : G.Mod (hintToReal (R.mark i - 1)) := by
    rw [hintToReal_sub, hintToReal_one]; exact mod_sub hm1 (mod_one G)
  have hdiv2 : ∀ {a : Hy ℝ}, G.Mod a → G.Mod (a / 2) := fun ha => by
    rw [div_eq_mul_one_div]; exact mod_mul ha (mod_half G)
  have hmod1 : G.Mod (min (x.val k) (hintToReal (R.mark i)) + (hintToReal R.r - hintToReal (R.mark i)) / 2) :=
    mod_add (mod_min (x.mod k) hm1) (hdiv2 (mod_sub R.mod hm1))
  have hmod0 : G.Mod (min (x.val k) (hintToReal (R.mark i - 1)) + (hintToReal R.r - hintToReal (R.mark i - 1)) / 2) :=
    mod_add (mod_min (x.mod k) hm0) (hdiv2 (mod_sub R.mod hm0))
  dsimp only [trk]
  rw [← res_sub_of_mod hmod1 hmod0]
  congr 1
  rw [hintToReal_sub, hintToReal_one]
  by_cases hle : hintToReal (R.mark i) ≤ x.val k
  · have hle0 : hintToReal (R.mark i) - 1 ≤ x.val k := by linarith
    rw [ite_eq_left hle, min_eq_right hle, min_eq_right hle0]; ring
  · have hgt : x.val k < hintToReal (R.mark i) := lt_of_not_ge hle
    have hle' : zx ≤ R.mark i - 1 := by
      have hltz : zx < R.mark i := lp_hintToReal_lt_iff.mp (by rw [hint_x]; exact hgt)
      obtain ⟨j, fz, fm, h1, h2⟩ := hy_pair_germ zx (R.mark i)
      rw [← h1, ← h2] at hltz ⊢
      rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
      change hyPred₂ (· ≤ ·) _ (hyMap₂ (· - ·) _ _)
      rw [hyMap₂_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hltz).mono fun _ h => by omega)
    have hle0 : x.val k ≤ hintToReal (R.mark i) - 1 := by
      rw [← hint_x, ← hintToReal_one, ← hintToReal_sub]; exact hintToReal_mono hle'
    rw [ite_eq_right hle, min_eq_left hgt.le, min_eq_left hle0]; ring

private theorem spin_pair_pointwise {V : C.Obj} (X Z : Flag V) (a b : Hy ℤ) :
    R12EngineLift.Flag.pairCuts
      (flagRescore X (spinCurve G a).run (spinCurve G a).mono (fun hx => (spinCurve G a).mod hx) (spinCurve G a).internal).cut
      (flagRescore Z (spinCurve G b).run (spinCurve G b).mono (fun hx => (spinCurve G b).mod hx) (spinCurve G b).internal).cut =
      (X.cut (hintToReal a) ⊓ Z.cut (hintToReal b)).dim -
      ((X.cut (hintToReal a)).dim + (Z.cut (hintToReal b)).dim) / 2 + (1 / 4 : G.R) * V.dim := by
  obtain ⟨F, x, z, _⟩ := flagFrame X Z
  let xa : F.Code (flagRescore X (spinCurve G a).run (spinCurve G a).mono (fun hx => (spinCurve G a).mod hx) (spinCurve G a).internal) :=
    x.combine x (fun u _ => spinCurve G a u)
      ⟨fun hk _ => (spinCurve G a).mono hk, fun hk _ => (spinCurve G a).mod hk,
       fun P u _ hu _ => (spinCurve G a).internal P u hu⟩
  let zb : F.Code (flagRescore Z (spinCurve G b).run (spinCurve G b).mono (fun hx => (spinCurve G b).mod hx) (spinCurve G b).internal) :=
    z.combine z (fun u _ => spinCurve G b u)
      ⟨fun hk _ => (spinCurve G b).mono hk, fun hk _ => (spinCurve G b).mod hk,
       fun P u _ hu _ => (spinCurve G b).internal P u hu⟩
  rw [xa.pair zb, ((x.marks (hintToReal a)).inf (z.marks (hintToReal b))).dim,
    (x.marks (hintToReal a)).dim, (z.marks (hintToReal b)).dim, ← F.sum_mass]
  have hpa := approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal a)) x.internal)
    (frame_mass_approx F) (approx_const F.index 0)
  have hpb := approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal b)) z.internal)
    (frame_mass_approx F) (approx_const F.index 0)
  have hpab : ∃ u, Approx (I := F.index) (fun k => if hintToReal a ≤ x.val k ∧ hintToReal b ≤ z.val k then F.mass k else 0) u := by
    obtain ⟨u, hu⟩ := approx_ite (internal_and_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal a)) x.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal b)) z.internal))
      (frame_mass_approx F) (approx_const F.index 0)
    exact ⟨u, fun k => by
      have huk := hu k; dsimp only at huk ⊢
      by_cases h1 : hintToReal a ≤ x.val k <;> by_cases h2 : hintToReal b ≤ z.val k <;>
        simpa only [h1, h2, and_self, and_false, false_and, ite_true, ite_false] using huk⟩
  have hhalf_a : ∃ u, Approx (I := F.index) (fun k => ((if hintToReal a ≤ x.val k then F.mass k else 0) +
      (if hintToReal b ≤ z.val k then F.mass k else 0)) / 2) u := by
    obtain ⟨u, hu⟩ := approx_mul (1 / 2 : G.R) (approx_add hpa hpb)
    exact ⟨u, fun k => by simpa only [one_div, inv_mul_eq_div] using hu k⟩
  have hsum_half : (hsum (I := F.index) (fun k => if hintToReal a ≤ x.val k then F.mass k else 0) +
      hsum (I := F.index) (fun k => if hintToReal b ≤ z.val k then F.mass k else 0)) / 2 =
      hsum (I := F.index) (fun k => ((if hintToReal a ≤ x.val k then F.mass k else 0) +
        (if hintToReal b ≤ z.val k then F.mass k else 0)) / 2) := by
    rw [← hsum_add F.small hpa hpb]
    have hm := hsum_mul_left F.small (1 / 2 : G.R) (approx_add hpa hpb)
    simpa only [one_div, inv_mul_eq_div] using hm.symm
  have hsum_eq :
      hsum (I := F.index) (fun k => if hintToReal a ≤ x.val k ∧ hintToReal b ≤ z.val k then F.mass k else 0) -
      (hsum (I := F.index) (fun k => if hintToReal a ≤ x.val k then F.mass k else 0) +
       hsum (I := F.index) (fun k => if hintToReal b ≤ z.val k then F.mass k else 0)) / 2 +
      (1 / 4 : G.R) * hsum (I := F.index) F.mass =
      hsum (I := F.index) (fun k =>
        (if hintToReal a ≤ x.val k ∧ hintToReal b ≤ z.val k then F.mass k else 0) -
        ((if hintToReal a ≤ x.val k then F.mass k else 0) + (if hintToReal b ≤ z.val k then F.mass k else 0)) / 2 +
        (1 / 4 : G.R) * F.mass k) := by
    symm
    rw [hsum_add F.small (approx_sub hpab hhalf_a) (approx_mul (1 / 4 : G.R) (frame_mass_approx F)),
      hsum_sub F.small hpab hhalf_a, hsum_mul_left F.small (1 / 4 : G.R) (frame_mass_approx F), ← hsum_half]
  trans (hsum (I := F.index) (fun k =>
      (if hintToReal a ≤ x.val k ∧ hintToReal b ≤ z.val k then F.mass k else 0) -
      ((if hintToReal a ≤ x.val k then F.mass k else 0) + (if hintToReal b ≤ z.val k then F.mass k else 0)) / 2 +
      (1 / 4 : G.R) * F.mass k))
  · congr 1; funext k
    have h12 : res G ((1 : Hy ℝ) / 2) = 1 / 2 := res_half G
    have hm12 : res G (-((1 : Hy ℝ) / 2)) = -(1 / 2) := by rw [res_neg_of_mod (mod_half G), h12]
    change res G (if hintToReal a ≤ x.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) *
        res G (if hintToReal b ≤ z.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) * F.mass k = _
    by_cases ha : hintToReal a ≤ x.val k <;> by_cases hb : hintToReal b ≤ z.val k <;>
      simp only [ha, hb, and_self, and_false, false_and, ite_true, ite_false, h12, hm12] <;> ring
  · rw [← hsum_eq]
    congr 1; congr 1; congr 1; funext k
    by_cases ha : hintToReal a ≤ x.val k <;> by_cases hb : hintToReal b ≤ z.val k <;> simp [ha, hb]

/-- Joint approximation of `(i, j, w) ↦ pairCuts (X.bend (spin i) w) (Z.bend (spin j) w)`. -/
theorem pair_spin_pt_approx (R Q : Reel p) (X Z : E.Ray) :
    ∃ u, Approx (I := ProdObj (ProdObj R.Edge Q.Edge) E.Ω)
      (fun q => R12EngineLift.Flag.pairCuts
        ((X.bend (spinCurve G (R.mark (left (left q))))) (right q)).cut
        ((Z.bend (spinCurve G (Q.mark (right (left q))))) (right q)).cut) u := by
  let P : Probe := ⟨ProdObj (ProdObj R.Edge Q.Edge) E.Ω,
    testable_prod (testable_prod (small_testable R.small) (small_testable Q.small)) E.test⟩
  obtain ⟨uR, huR⟩ := in_right (I := ProdObj R.Edge Q.Edge) (J := E.Ω)
  have htX : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => hintToReal (R.mark (left (left q)))) :=
    lp_unaryInternal (fun z : ℤ => (z : ℝ)) (internalComp R.mark_internal (internalComp in_left in_left))
  have htZ : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => hintToReal (Q.mark (right (left q)))) :=
    lp_unaryInternal (fun z : ℤ => (z : ℝ)) (internalComp Q.mark_internal (internalComp in_right in_left))
  have hW : Plot (I := P) (fun q => (E.V (ieval uR q)).wire) := E.legal_wire P uR
  have hDen : C.zoneSpace.plot (I := P) (fun q => Law.code (E.V (ieval uR q)).den) := E.legal_den P uR
  have hX : C.zoneSpace.plot (I := P) (fun q => Law.code ((X (ieval uR q)).cut (hintToReal (R.mark (left (left q))))).zone) := by
    have h1 := (X.legal P uR).1 P (iid P.obj) _ htX
    convert h1 using 1; funext q
    have hi : ieval (iid P.obj) q = q := idEval P.obj q
    have hcongr : ∀ a b : P.obj, a = b →
        Law.code ((X (ieval uR a)).cut (hintToReal (R.mark (left (left q))))).zone =
        Law.code ((X (ieval uR b)).cut (hintToReal (R.mark (left (left q))))).zone := fun a b h => by subst h; rfl
    exact (hcongr _ _ hi).symm
  have hZ : C.zoneSpace.plot (I := P) (fun q => Law.code ((Z (ieval uR q)).cut (hintToReal (Q.mark (right (left q))))).zone) := by
    have h1 := (Z.legal P uR).1 P (iid P.obj) _ htZ
    convert h1 using 1; funext q
    have hi : ieval (iid P.obj) q = q := idEval P.obj q
    have hcongr : ∀ a b : P.obj, a = b →
        Law.code ((Z (ieval uR a)).cut (hintToReal (Q.mark (right (left q))))).zone =
        Law.code ((Z (ieval uR b)).cut (hintToReal (Q.mark (right (left q))))).zone := fun a b h => by subst h; rfl
    exact (hcongr _ _ hi).symm
  have hprod := EnginePlot.Coherent.legal_prod hW hW
  have hfst := EnginePlot.Coherent.legal_fst hW hW
  have hsnd := EnginePlot.Coherent.legal_snd hW hW
  have hsub := EnginePlot.Coherent.legal_hsub hprod hW hfst hsnd
  have hInf : C.zoneSpace.plot (I := P) (fun q => Law.code (((X (ieval uR q)).cut (hintToReal (R.mark (left (left q)))) ⊓
      (Z (ieval uR q)).cut (hintToReal (Q.mark (right (left q))))).zone)) :=
    C.legal_imageZone _ _ _ _ hprod hW (C.legal_cutZone _ _ _ _ hprod hW (C.legal_prodZone _ _ _ _ hW hW hX hZ) hsub) hfst
  have haInf := approx_sub (C.legal_length (P := P) _ _ hW hInf) (C.legal_length (P := P) _ _ hW hDen)
  have haX := approx_sub (C.legal_length (P := P) _ _ hW hX) (C.legal_length (P := P) _ _ hW hDen)
  have haZ := approx_sub (C.legal_length (P := P) _ _ hW hZ) (C.legal_length (P := P) _ _ hW hDen)
  have haDim : ∃ u, Approx (I := P.obj) (fun q => (E.V (right q)).dim) u := approx_comp E.dim_approx in_right
  obtain ⟨u, hu⟩ := approx_add (approx_sub haInf (approx_div 2 (approx_add haX haZ))) (approx_mul (1 / 4 : G.R) haDim)
  refine ⟨u, fun q => ?_⟩
  have hq : right q = ieval uR q := congrFun huR q
  have hrew : R12EngineLift.Flag.pairCuts
      ((X.bend (spinCurve G (R.mark (left (left q))))) (right q)).cut
      ((Z.bend (spinCurve G (Q.mark (right (left q))))) (right q)).cut =
      (C.length (((X (ieval uR q)).cut (hintToReal (R.mark (left (left q)))) ⊓
        (Z (ieval uR q)).cut (hintToReal (Q.mark (right (left q))))).zone) - C.length (E.V (ieval uR q)).den) -
      ((C.length ((X (ieval uR q)).cut (hintToReal (R.mark (left (left q))))).zone - C.length (E.V (ieval uR q)).den) +
       (C.length ((Z (ieval uR q)).cut (hintToReal (Q.mark (right (left q))))).zone - C.length (E.V (ieval uR q)).den)) / 2 +
      (1 / 4 : G.R) * (E.V (right q)).dim := by
    have hsp := spin_pair_pointwise (X (right q)) (Z (right q)) (R.mark (left (left q))) (Q.mark (right (left q)))
    change R12EngineLift.Flag.pairCuts
      ((X.bend (spinCurve G (R.mark (left (left q))))) (right q)).cut
      ((Z.bend (spinCurve G (Q.mark (right (left q))))) (right q)).cut = _ at hsp
    rw [hsp]
    have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
        ((X w1).cut (hintToReal (R.mark (left (left q)))) ⊓ (Z w1).cut (hintToReal (Q.mark (right (left q))))).dim -
        (((X w1).cut (hintToReal (R.mark (left (left q))))).dim + ((Z w1).cut (hintToReal (Q.mark (right (left q))))).dim) / 2 =
        (C.length (((X w2).cut (hintToReal (R.mark (left (left q)))) ⊓ (Z w2).cut (hintToReal (Q.mark (right (left q))))).zone) - C.length (E.V w2).den) -
        ((C.length ((X w2).cut (hintToReal (R.mark (left (left q))))).zone - C.length (E.V w2).den) +
         (C.length ((Z w2).cut (hintToReal (Q.mark (right (left q))))).zone - C.length (E.V w2).den)) / 2 := fun w1 w2 h => by
      subst h; rfl
    rw [hcongr _ _ hq]
  dsimp only; rw [hrew]; exact hu q

theorem pair_spin_approx (R Q : Reel p) (X Z : E.Ray) :
    ∃ u, Approx (I := ProdObj R.Edge Q.Edge)
      (fun q => (X.bend (spinCurve G (R.mark (left q)))).pair (Z.bend (spinCurve G (Q.mark (right q))))) u := by
  let f : ProdObj R.Edge Q.Edge → E.Ω → G.R := fun p w =>
    R12EngineLift.Flag.pairCuts
      ((X.bend (spinCurve G (R.mark (left p)))) w).cut
      ((Z.bend (spinCurve G (Q.mark (right p)))) w).cut
  obtain ⟨u, hu⟩ := approx_div E.mass (approx_ravg_of_pair (f := f) (pair_spin_pt_approx R Q X Z))
  exact ⟨u, fun q => hu q⟩

set_option maxHeartbeats 800000 in
/-- Double spin decomposition of `X.pair Z` when `X.ZBox R.r` and `Z.ZBox Q.r`! -/
theorem pair_zbox (R Q : Reel p) {X Z : E.Ray} (hX : X.ZBox R.r) (hZ : Z.ZBox Q.r) :
    X.pair Z = hsum (I := R.Edge) (fun i => hsum (I := Q.Edge) (fun j =>
      (X.bend (spinCurve G (R.mark i))).pair (Z.bend (spinCurve G (Q.mark j))))) := by
  have h1 (w : E.Ω) :
      R12EngineLift.Flag.pairCuts (X w).cut (Z w).cut =
      hsum (I := R.Edge) (fun i => hsum (I := Q.Edge) (fun j =>
        R12EngineLift.Flag.pairCuts ((X.bend (spinCurve G (R.mark i))) w).cut
          ((Z.bend (spinCurve G (Q.mark j))) w).cut)) := by
    obtain ⟨F, x, z, _⟩ := flagFrame (X w) (Z w)
    rw [x.pair z]
    let sx : R.Edge → F.index → G.R := fun i k =>
      res G (if hintToReal (R.mark i) ≤ x.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2))
    let sz : Q.Edge → F.index → G.R := fun j k =>
      res G (if hintToReal (Q.mark j) ≤ z.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2))
    have hsx_app : ∃ u, Approx (I := ProdObj R.Edge F.index) (fun q => sx (left q) (right q)) u := by
      have hp := internal_real_le
        (internalComp (lp_unaryInternal (fun z : ℤ => (z : ℝ)) R.mark_internal) in_left)
        (internalComp x.internal (in_right (I := R.Edge) (J := F.index)))
      obtain ⟨u, hu⟩ := approx_ite hp (approx_const _ (1 / 2 : G.R)) (approx_const _ (-(1 / 2 : G.R)))
      exact ⟨u, fun q => by
        have hq := hu q; dsimp only [sx] at hq ⊢
        change G.EqMod (ieval u q) (if hintToReal (R.mark (left q)) ≤ x.val (right q) then (1 / 2 : G.R) else -(1 / 2 : G.R)).val at hq
        by_cases hc : hintToReal (R.mark (left q)) ≤ x.val (right q)
        · rw [ite_eq_left hc] at hq ⊢; rw [res_half]; exact hq
        · rw [ite_eq_right hc] at hq ⊢; rw [res_neg_of_mod (mod_half G), res_half]; exact hq⟩
    have hsz_app : ∃ u, Approx (I := ProdObj Q.Edge F.index) (fun q => sz (left q) (right q)) u := by
      have hp := internal_real_le
        (internalComp (lp_unaryInternal (fun z : ℤ => (z : ℝ)) Q.mark_internal) in_left)
        (internalComp z.internal (in_right (I := Q.Edge) (J := F.index)))
      obtain ⟨u, hu⟩ := approx_ite hp (approx_const _ (1 / 2 : G.R)) (approx_const _ (-(1 / 2 : G.R)))
      exact ⟨u, fun q => by
        have hq := hu q; dsimp only [sz] at hq ⊢
        change G.EqMod (ieval u q) (if hintToReal (Q.mark (left q)) ≤ z.val (right q) then (1 / 2 : G.R) else -(1 / 2 : G.R)).val at hq
        by_cases hc : hintToReal (Q.mark (left q)) ≤ z.val (right q)
        · rw [ite_eq_left hc] at hq ⊢; rw [res_half]; exact hq
        · rw [ite_eq_right hc] at hq ⊢; rw [res_neg_of_mod (mod_half G), res_half]; exact hq⟩
    have hpt (i : R.Edge) (j : Q.Edge) :
        R12EngineLift.Flag.pairCuts ((X.bend (spinCurve G (R.mark i))) w).cut
          ((Z.bend (spinCurve G (Q.mark j))) w).cut =
        hsum (I := F.index) (fun k => sx i k * sz j k * F.mass k) := by
      let xi : F.Code ((X.bend (spinCurve G (R.mark i))) w) :=
        x.combine x (fun u _ => spinCurve G (R.mark i) u)
          ⟨fun hk _ => (spinCurve G (R.mark i)).mono hk, fun hk _ => (spinCurve G (R.mark i)).mod hk,
           fun P u _ hu _ => (spinCurve G (R.mark i)).internal P u hu⟩
      let zj : F.Code ((Z.bend (spinCurve G (Q.mark j))) w) :=
        z.combine z (fun u _ => spinCurve G (Q.mark j) u)
          ⟨fun hk _ => (spinCurve G (Q.mark j)).mono hk, fun hk _ => (spinCurve G (Q.mark j)).mod hk,
           fun P u _ hu _ => (spinCurve G (Q.mark j)).internal P u hu⟩
      exact xi.pair zj
    rw [congrArg (hsum (I := R.Edge)) (funext fun i => congrArg (hsum (I := Q.Edge)) (funext fun j => hpt i j))]
    have hinner (i : R.Edge) :
        hsum (I := Q.Edge) (fun j => hsum (I := F.index) (fun k => sx i k * sz j k * F.mass k)) =
        hsum (I := F.index) (fun k => sx i k * z.res k * F.mass k) := by
      have hpair_q : ∃ u, Approx (I := ProdObj Q.Edge F.index) (fun q => sx i (right q) * sz (left q) (right q) * F.mass (right q)) u := by
        obtain ⟨u1, hu1⟩ := approx_comp (approx_slice_left hsx_app i) (in_right (I := Q.Edge) (J := F.index))
        obtain ⟨u2, hu2⟩ := hsz_app
        obtain ⟨u3, hu3⟩ := approx_comp (frame_mass_approx F) (in_right (I := Q.Edge) (J := F.index))
        obtain ⟨u12, hu12⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨u2, rfl⟩
        obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u12, rfl⟩ ⟨u3, rfl⟩
        refine ⟨u, fun q => ?_⟩
        rw [← congrFun hu q, ← congrFun hu12 q]
        exact lp_tiny_mul_approx (lp_tiny_mul_approx (hu1 q) (hu2 q) (mod_mem (sx i (right q)).property) (mod_mem (sz (left q) (right q)).property))
          (hu3 q) (mod_mem (sx i (right q) * sz (left q) (right q)).property) (mod_mem (F.mass (right q)).property)
      rw [hsum_comm (f := fun j k => sx i k * sz j k * F.mass k) Q.small F.small hpair_q]
      refine congrArg (hsum (I := F.index)) (funext fun k => ?_)
      by_cases hzero : F.low k ≤ F.high k
      · rw [F.cross_zero hzero, mul_zero]
        have h0 : (fun j : Q.Edge => sx i k * sz j k * (0 : G.R)) = fun _ => 0 :=
          funext fun j => mul_zero _
        rw [h0, hsum_zero Q.small]
      · have heq : (fun j : Q.Edge => sx i k * sz j k * F.mass k) = fun j => (sx i k * F.mass k) * sz j k :=
          funext fun j => by ring
        rw [heq, hsum_mul_left Q.small (sx i k * F.mass k) (approx_slice_right (f := sz) hsz_app k),
          Q.frame_spin_sum (hZ w) z hzero]
        ring
    rw [congrArg (hsum (I := R.Edge)) (funext hinner)]
    have hpair_r : ∃ u, Approx (I := ProdObj R.Edge F.index) (fun q => sx (left q) (right q) * z.res (right q) * F.mass (right q)) u := by
      obtain ⟨u1, hu1⟩ := hsx_app
      obtain ⟨u2, hu2⟩ := approx_comp (frame_res_mul_mass_approx F z.val z.internal z.mod) (in_right (I := R.Edge) (J := F.index))
      obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨u2, rfl⟩
      refine ⟨u, fun q => ?_⟩
      rw [← congrFun hu q]
      have hmul_eq : (sx (left q) (right q) * z.res (right q) * F.mass (right q)).val =
          (sx (left q) (right q)).val * (z.res (right q) * F.mass (right q)).val := by
        rw [mul_assoc]; rfl
      rw [hmul_eq]
      exact lp_tiny_mul_approx (hu1 q) (hu2 q) (mod_mem (sx (left q) (right q)).property)
        (mod_mem (z.res (right q) * F.mass (right q)).property)
    rw [hsum_comm (f := fun i k => sx i k * z.res k * F.mass k) R.small F.small hpair_r]
    refine congrArg (hsum (I := F.index)) (funext fun k => ?_)
    by_cases hzero : F.low k ≤ F.high k
    · rw [F.cross_zero hzero, mul_zero]
      have h0 : (fun i : R.Edge => sx i k * z.res k * (0 : G.R)) = fun _ => 0 :=
        funext fun i => mul_zero _
      rw [h0, hsum_zero R.small]
    · have heq : (fun i : R.Edge => sx i k * z.res k * F.mass k) = fun i => (z.res k * F.mass k) * sx i k :=
        funext fun i => by ring
      rw [heq, hsum_mul_left R.small (z.res k * F.mass k) (approx_slice_right (f := sx) hsx_app k),
        R.frame_spin_sum (hX w) x hzero]
      ring
  have hpt_app := pair_spin_pt_approx R Q X Z
  let f3 : R.Edge → Q.Edge → E.Ω → G.R := fun i j w =>
    R12EngineLift.Flag.pairCuts ((X.bend (spinCurve G (R.mark i))) w).cut ((Z.bend (spinCurve G (Q.mark j))) w).cut
  have hinner_app : ∃ u, Approx (I := ProdObj R.Edge E.Ω)
      (fun q => hsum (I := Q.Edge) (fun j => f3 (left q) j (right q))) u := by
    obtain ⟨u0, hu0⟩ := hpt_app
    have hre : ∃ v, Approx (I := ProdObj (ProdObj R.Edge E.Ω) Q.Edge)
        (fun p => f3 (left (left p)) (right p) (right (left p))) v := by
      obtain ⟨φ, hφ⟩ := zip_internal (zip_internal (internalComp in_left in_left) in_right) (internalComp in_right in_left)
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩ ⟨φ, hφ⟩
      refine ⟨v, fun p => ?_⟩
      have hp : ieval v p = ieval u0 (zip (zip (left (left p)) (right p)) (right (left p))) := by
        rw [← congrFun hv p]
      dsimp only [f3]; rw [hp]
      have h0 := hu0 (zip (zip (left (left p)) (right p)) (right (left p)))
      dsimp only at h0
      rwa [left_zip, right_zip, left_zip, right_zip] at h0
    obtain ⟨w, hw⟩ := approx_hsum Q.small hre
    refine ⟨w, fun q => ?_⟩
    have hq := hw q
    dsimp only at hq
    have heq : (fun j => f3 (left (left (zip q j))) (right (zip q j)) (right (left (zip q j)))) =
        (fun j => f3 (left q) j (right q)) := funext fun j => by rw [left_zip, right_zip]
    rwa [heq] at hq
  unfold Ray.pair
  rw [congrArg E.mean (funext h1), ← lp_mean_hsum_eq (f := fun i w => hsum (I := Q.Edge) (fun j => f3 i j w)) R.small hinner_app]
  refine congrArg (hsum (I := R.Edge)) (funext fun i => ?_)
  have hslice_i : ∃ u, Approx (I := ProdObj Q.Edge E.Ω) (fun q => f3 i (left q) (right q)) u := by
    obtain ⟨u0, hu0⟩ := hpt_app
    obtain ⟨φ, hφ⟩ := zip_internal (zip_internal (internalConst (ProdObj Q.Edge E.Ω) i) in_left) in_right
    obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩ ⟨φ, hφ⟩
    refine ⟨v, fun q => ?_⟩
    have hq : ieval v q = ieval u0 (zip (zip i (left q)) (right q)) := by
      rw [← congrFun hv q]
    dsimp only [f3]; rw [hq]
    have h0 := hu0 (zip (zip i (left q)) (right q))
    dsimp only at h0
    rwa [left_zip, right_zip, left_zip, right_zip] at h0
  rw [← lp_mean_hsum_eq (f := fun j w => f3 i j w) Q.small hslice_i]

/-- Rise `f (mark i) - f (mark i - 1)` and `trace` formula (`Lab/Cost.lean`). -/
def rise (f : Curve G) (i : R.Edge) : Hy ℝ :=
  f (hintToReal (R.mark i)) - f (hintToReal (R.mark i - 1))

theorem rise_nn (f : Curve G) (i : R.Edge) : 0 ≤ R.rise f i :=
  sub_nonneg.mpr (f.mono (by rw [hintToReal_sub, hintToReal_one]; linarith))

theorem rise_tame (f : Curve G) (t : f.Tame p) (i : R.Edge) : W1.Grow p.val (R.rise f i) 1 := by
  have hb := R.bounds i
  have hnnr : (0 : Hy ℝ) ≤ hintToReal R.r := by simpa only [hintToReal_zero] using hintToReal_mono R.nn
  have hm : W1.Grow p.val (hintToReal (R.mark i)) 1 :=
    grow_of_abs_le R.tame (by rw [abs_of_nonneg hnnr]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hb.1.le, hintToReal_mono hb.2⟩)
  have hm1 : W1.Grow p.val (hintToReal (R.mark i - 1)) 1 := by
    rw [hintToReal_sub, hintToReal_one, sub_eq_add_neg]
    exact grow_add hm (grow_of_abs_le (grow_one p.val) (by norm_num))
  unfold rise; rw [sub_eq_add_neg]
  exact grow_add (t hm) (grow_of_abs_le (t hm1) (by rw [abs_neg]))

theorem rise_mod (f : Curve G) (t : f.Tame p) (i : R.Edge) : G.Mod (R.rise f i) :=
  mod_of_grow (R.rise_tame f t i) (mod_mem p.property)

def start (f : Curve G) : Hy ℝ := f (hintToReal (-R.r))

theorem start_tame (f : Curve G) (t : f.Tame p) : W1.Grow p.val (R.start f) 1 :=
  t (by rw [hintToReal_neg]; exact grow_of_abs_le R.tame (by rw [abs_neg]))

theorem start_mod (f : Curve G) (t : f.Tame p) : G.Mod (R.start f) :=
  mod_of_grow (R.start_tame f t) (mod_mem p.property)

theorem rise_internal (f : Curve G) : IsInternal (A := R.Edge) (B := fixed ℝ) (R.rise f) := by
  have h1 := f.internal ⟨R.Edge, small_testable R.small⟩ _ (lp_unaryInternal (fun z : ℤ => (z : ℝ)) R.mark_internal)
  have h2 := f.internal ⟨R.Edge, small_testable R.small⟩ _
    (lp_unaryInternal (fun z : ℤ => (z : ℝ)) (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b) R.mark_internal (internalConst R.Edge (B := fixed ℤ) 1)))
  exact ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a - b) h1 h2

set_option maxHeartbeats 800000 in
theorem trace (f : Curve G) (t : f.Tame p) {X : E.Ray} (hx : X.ZBox R.r) :
    (X.bend f).tr - res G (R.start f) =
      hsum (I := R.Edge) (fun i => res G (R.rise f i) * (X.cut (hintToReal (R.mark i))).dim) := by
  have hpt (w : E.Ω) :
      flagTr ((X.bend f) w) - res G (R.start f) * (E.V w).dim =
      hsum (I := R.Edge) (fun i => res G (R.rise f i) * ((X w).cut (hintToReal (R.mark i))).dim) := by
    obtain ⟨F, x, _, _⟩ := flagFrame (X w) (X w)
    let xf : F.Code ((X.bend f) w) := x.combine x (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    rw [flagTr_code xf, ← F.sum_mass, ← hsum_mul_left F.small (res G (R.start f)) (frame_mass_approx F)]
    change hsum (I := F.index) (fun i => res G (xf.val i) * F.mass i) -
      hsum (I := F.index) (fun i => res G (R.start f) * F.mass i) = _
    rw [← hsum_sub F.small (frame_res_mul_mass_approx F xf.val xf.internal xf.mod) (approx_mul (res G (R.start f)) (frame_mass_approx F))]
    have hcut_eq (i : R.Edge) :
        res G (R.rise f i) * ((X w).cut (hintToReal (R.mark i))).dim =
        hsum (I := F.index) (fun k => res G (R.rise f i) * (if hintToReal (R.mark i) ≤ x.val k then F.mass k else 0)) := by
      rw [(x.marks (hintToReal (R.mark i))).dim]
      exact (hsum_mul_left F.small (res G (R.rise f i))
        (approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (R.mark i))) x.internal)
          (frame_mass_approx F) (approx_const F.index 0))).symm
    rw [congrArg (hsum (I := R.Edge)) (funext hcut_eq)]
    have hpair_app : ∃ u, Approx (I := ProdObj R.Edge F.index)
        (fun q => res G (R.rise f (left q)) * (if hintToReal (R.mark (left q)) ≤ x.val (right q) then F.mass (right q) else 0)) u := by
      obtain ⟨ur, hur⟩ := R.rise_internal f
      have hr_app : Approx (I := R.Edge) (fun i => res G (R.rise f i)) ur := fun i => by
        rw [← congrFun hur i]; exact res_approx (R.rise_mod f t i)
      obtain ⟨u1, hu1⟩ := approx_comp ⟨ur, hr_app⟩ (in_left (I := R.Edge) (J := F.index))
      have hp := internal_real_le
        (internalComp (lp_unaryInternal (fun z : ℤ => (z : ℝ)) R.mark_internal) in_left)
        (internalComp x.internal (in_right (I := R.Edge) (J := F.index)))
      obtain ⟨u2, hu2⟩ := approx_ite hp (approx_comp (frame_mass_approx F) in_right) (approx_const _ 0)
      obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨u2, rfl⟩
      refine ⟨u, fun q => ?_⟩
      rw [← congrFun hu q]
      exact lp_tiny_mul_approx (hu1 q) (hu2 q) (mod_mem (res G (R.rise f (left q))).property)
        (mod_mem (if hintToReal (R.mark (left q)) ≤ x.val (right q) then F.mass (right q) else 0).property)
    rw [hsum_comm (f := fun i k => res G (R.rise f i) * (if hintToReal (R.mark i) ≤ x.val k then F.mass k else 0)) R.small F.small hpair_app]
    refine congrArg (hsum (I := F.index)) (funext fun k => ?_)
    by_cases hzero : F.low k ≤ F.high k
    · rw [F.cross_zero hzero, mul_zero, mul_zero, sub_self]
      have h0 : (fun i : R.Edge => res G (R.rise f i) * (if hintToReal (R.mark i) ≤ x.val k then (0 : G.R) else 0)) = fun _ => 0 :=
        funext fun i => by rw [ite_self, mul_zero]
      rw [h0, hsum_zero R.small]
    · have hlo : -hintToReal R.r ≤ x.val k := by
        by_contra hlt
        have htop : (X w).cut (-hintToReal R.r) = ⊤ := (hx w).within.low (by rw [hintToReal_neg])
        have hle := (x.marks (-hintToReal R.r)).no hlt
        rw [htop] at hle; exact hzero (le_top.trans hle)
      have hhi : x.val k ≤ hintToReal R.r := by
        by_contra hlt; push Not at hlt
        have hbot : (X w).cut (x.val k) = ⊥ := (hx w).within.high hlt
        have hle := (x.marks (x.val k)).yes le_rfl
        rw [hbot] at hle; exact hzero (hle.trans bot_le)
      have hint_x : hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)) = x.val k := by
        by_contra hne
        have hgt : x.val k < hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)) :=
          lt_of_le_of_ne (le_ceilR _) (Ne.symm hne)
        have h1 := (x.marks (x.val k)).yes le_rfl
        have h2 := (x.marks (hintToReal (hyMap (fun r : ℝ => ⌈r⌉) (x.val k)))).no (not_le_of_gt hgt)
        rw [(hx w).integral (x.val k)] at h2; exact hzero (h1.trans h2)
      let zx : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) (x.val k)
      let trk : Hy ℤ → G.R := fun j => res G (f (min (x.val k) (hintToReal j)))
      have hsm1 : G.Small (HFin (R.count + 1)) := by
        refine ⟨(finite_fin _).out, ?_⟩
        change G.Mod (hnatToReal (hcard (HFin (R.count + 1))))
        rw [card_fin, real_add_nat, real_one_nat]; exact mod_add R.count_mod (mod_one G)
      obtain ⟨utrk, hutrk⟩ : ∃ u : Arr (HFin (R.count + 1)) (fixed ℝ),
          ∀ i : HFin (R.count + 1), G.EqMod (ieval u i) (trk (-R.r + hnatToInt (hval i))).val := by
        have hidx : IsInternal (A := HFin (R.count + 1)) (B := fixed ℤ) (fun i => -R.r + hnatToInt (hval i)) :=
          ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
            (internalConst _ (-R.r)) (internalComp hnatToInt_internal (hval_internal _))
        have hmin := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => min a b)
          (internalConst _ (x.val k)) (lp_unaryInternal (fun z : ℤ => (z : ℝ)) hidx)
        obtain ⟨u, hu⟩ := f.internal ⟨HFin (R.count + 1), small_testable hsm1⟩ _ hmin
        refine ⟨u, fun i => ?_⟩
        rw [← congrFun hu i]
        have hbound : -R.r ≤ -R.r + hnatToInt (hval i) ∧ -R.r + hnatToInt (hval i) ≤ R.r := by
          have hlt := hFin_val_lt i
          have hnn : 0 ≤ hnatToInt (hval i) := nat_z_nn (hval i)
          have hle : hnatToInt (hval i) ≤ 2 * R.r := by
            rw [← R.count_val]
            obtain ⟨j, fv, fc, h1, h2⟩ := hy_pair_germ (hval i) R.count
            rw [← h1, ← h2] at hlt ⊢
            rw [show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at hlt
            change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _) at hlt
            rw [hyMap₂_germ] at hlt
            unfold hnatToInt; rw [hyMap_germ, hyMap_germ]
            refine (hyPred₂_iff (· ≤ ·)).mpr ?_
            filter_upwards [(hyPred₂_iff (· < ·)).mp hlt] with s hs; omega
          constructor
          · rw [← hintToReal_le_iff, hintToReal_add, hintToReal_neg]
            have h0 := hintToReal_mono hnn; rw [hintToReal_zero] at h0; linarith
          · rw [← hintToReal_le_iff, hintToReal_add, hintToReal_neg]
            have h2 := hintToReal_mono hle
            rw [lp_hintToReal_mul, show hintToReal (2 : Hy ℤ) = 2 by
              change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num] at h2
            linarith
        have mj : G.Mod (hintToReal (-R.r + hnatToInt (hval i))) := mod_of_abs_le R.mod
          (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hbound.1, hintToReal_mono hbound.2⟩)
        exact res_approx (f.mod (mod_min (x.mod k) mj))
      have htel := R.telescopeNat hutrk
      have hends : trk R.r - trk (-R.r) = xf.res k - res G (R.start f) := by
        dsimp only [trk, start]
        rw [min_eq_left hhi, min_eq_right (by rw [hintToReal_neg]; exact hlo)]; rfl
      have hstep_app : ∃ u, Approx (I := R.Edge) (fun i => trk (R.mark i) - trk (R.mark i - 1)) u := by
        have hidx1 : IsInternal (A := R.Edge) (B := fixed ℝ) (fun i => min (x.val k) (hintToReal (R.mark i))) :=
          ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => min a b) (internalConst _ (x.val k))
            (lp_unaryInternal (fun z : ℤ => (z : ℝ)) R.mark_internal)
        have hidx0 : IsInternal (A := R.Edge) (B := fixed ℝ) (fun i => min (x.val k) (hintToReal (R.mark i - 1))) :=
          ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => min a b) (internalConst _ (x.val k))
            (lp_unaryInternal (fun z : ℤ => (z : ℝ)) (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b) R.mark_internal (internalConst _ 1)))
        obtain ⟨u1, hu1⟩ := f.internal ⟨R.Edge, small_testable R.small⟩ _ hidx1
        obtain ⟨u2, hu2⟩ := f.internal ⟨R.Edge, small_testable R.small⟩ _ hidx0
        refine approx_sub ⟨u1, fun i => ?_⟩ ⟨u2, fun i => ?_⟩
        · rw [← congrFun hu1 i]
          have hb := R.bounds i
          have hm1 : G.Mod (hintToReal (R.mark i)) := mod_of_abs_le R.mod
            (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hb.1.le, hintToReal_mono hb.2⟩)
          exact res_approx (f.mod (mod_min (x.mod k) hm1))
        · rw [← congrFun hu2 i]
          have hb := R.bounds i
          have hm1 : G.Mod (hintToReal (R.mark i)) := mod_of_abs_le R.mod
            (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hb.1.le, hintToReal_mono hb.2⟩)
          have hm0 : G.Mod (hintToReal (R.mark i - 1)) := by
            rw [hintToReal_sub, hintToReal_one]; exact mod_sub hm1 (mod_one G)
          exact res_approx (f.mod (mod_min (x.mod k) hm0))
      have hmul : (xf.res k - res G (R.start f)) * F.mass k =
          hsum (I := R.Edge) (fun i => (trk (R.mark i) - trk (R.mark i - 1)) * F.mass k) := by
        rw [← hends, htel, mul_comm, ← hsum_mul_left R.small (F.mass k) hstep_app]
        exact congrArg (hsum (I := R.Edge)) (funext fun i => mul_comm _ _)
      rw [show res G (xf.val k) * F.mass k - res G (R.start f) * F.mass k = (xf.res k - res G (R.start f)) * F.mass k by
        change res G (xf.val k) * F.mass k - res G (R.start f) * F.mass k = (res G (xf.val k) - res G (R.start f)) * F.mass k; ring, hmul]
      refine congrArg (hsum (I := R.Edge)) (funext fun i => ?_)
      have hb := R.bounds i
      have hm1 : G.Mod (hintToReal (R.mark i)) :=
        mod_of_abs_le R.mod (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal R.r from by simpa only [hintToReal_zero] using hintToReal_mono R.nn)]; exact abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hb.1.le, hintToReal_mono hb.2⟩)
      have hm0 : G.Mod (hintToReal (R.mark i - 1)) := by
        rw [hintToReal_sub, hintToReal_one]; exact mod_sub hm1 (mod_one G)
      dsimp only [trk, rise]
      rw [← res_sub_of_mod (f.mod (mod_min (x.mod k) hm1)) (f.mod (mod_min (x.mod k) hm0))]
      by_cases hle : hintToReal (R.mark i) ≤ x.val k
      · have hle0 : hintToReal (R.mark i - 1) ≤ x.val k := by rw [hintToReal_sub, hintToReal_one]; linarith
        rw [ite_eq_left hle, min_eq_right hle, min_eq_right hle0]
      · have hgt : x.val k < hintToReal (R.mark i) := lt_of_not_ge hle
        have hle' : zx ≤ R.mark i - 1 := by
          have hltz : zx < R.mark i := lp_hintToReal_lt_iff.mp (by rw [hint_x]; exact hgt)
          obtain ⟨j, fz, fm, h1, h2⟩ := hy_pair_germ zx (R.mark i)
          rw [← h1, ← h2] at hltz ⊢
          rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
          change hyPred₂ (· ≤ ·) _ (hyMap₂ (· - ·) _ _)
          rw [hyMap₂_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hltz).mono fun _ h => by omega)
        have hle0 : x.val k ≤ hintToReal (R.mark i - 1) := by rw [← hint_x]; exact hintToReal_mono hle'
        rw [ite_eq_right hle, min_eq_left hgt.le, min_eq_left hle0, sub_self, res_zero, zero_mul, mul_zero]
  let fCut : R.Edge → E.Ω → G.R := fun i w => res G (R.rise f i) * ((X w).cut (hintToReal (R.mark i))).dim
  have hpair_cut : ∃ u, Approx (I := ProdObj R.Edge E.Ω) (fun q => fCut (left q) (right q)) u := by
    let P : Probe := ⟨ProdObj R.Edge E.Ω, testable_prod (small_testable R.small) E.test⟩
    obtain ⟨uR, huR⟩ := in_right (I := R.Edge) (J := E.Ω)
    have hW : Plot (I := P) (fun q => (E.V (ieval uR q)).wire) := E.legal_wire P uR
    have hDen : C.zoneSpace.plot (I := P) (fun q => Law.code (E.V (ieval uR q)).den) := E.legal_den P uR
    have htX : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => hintToReal (R.mark (left q))) :=
      lp_unaryInternal (fun z : ℤ => (z : ℝ)) (internalComp R.mark_internal in_left)
    have hX : C.zoneSpace.plot (I := P) (fun q => Law.code ((X (ieval uR q)).cut (hintToReal (R.mark (left q)))).zone) := by
      have h1 := (X.legal P uR).1 P (iid P.obj) _ htX
      convert h1 using 1; funext q
      have hi : ieval (iid P.obj) q = q := idEval P.obj q
      have hcongr : ∀ a b : P.obj, a = b →
          Law.code ((X (ieval uR a)).cut (hintToReal (R.mark (left q)))).zone =
          Law.code ((X (ieval uR b)).cut (hintToReal (R.mark (left q)))).zone := fun a b h => by subst h; rfl
      exact (hcongr _ _ hi).symm
    obtain ⟨uc, huc⟩ := approx_sub (C.legal_length (P := P) _ _ hW hX) (C.legal_length (P := P) _ _ hW hDen)
    obtain ⟨ur, hur⟩ := R.rise_internal f
    have hr_app : Approx (I := R.Edge) (fun i => res G (R.rise f i)) ur := fun i => by
      rw [← congrFun hur i]; exact res_approx (R.rise_mod f t i)
    obtain ⟨u1, hu1⟩ := approx_comp ⟨ur, hr_app⟩ (in_left (I := R.Edge) (J := E.Ω))
    obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨uc, rfl⟩
    refine ⟨u, fun q => ?_⟩
    dsimp only [fCut]; rw [← congrFun hu q]
    have hdim_eq : ((X (right q)).cut (hintToReal (R.mark (left q)))).dim =
        C.length ((X (ieval uR q)).cut (hintToReal (R.mark (left q)))).zone - C.length (E.V (ieval uR q)).den := by
      have hq : right q = ieval uR q := congrFun huR q
      have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
          ((X w1).cut (hintToReal (R.mark (left q)))).dim =
          C.length ((X w2).cut (hintToReal (R.mark (left q)))).zone - C.length (E.V w2).den := fun w1 w2 h => by
        subst h; rfl
      exact hcongr _ _ hq
    have hc' : G.Tiny (ieval uc q - ((X (right q)).cut (hintToReal (R.mark (left q)))).dim.val) := by
      rw [hdim_eq]; exact huc q
    exact lp_tiny_mul_approx (hu1 q) hc' (mod_mem (res G (R.rise f (left q))).property)
      (mod_mem ((X (right q)).cut (hintToReal (R.mark (left q)))).dim.property)
  have hmean : (X.bend f).tr - res G (R.start f) = E.mean (fun w => flagTr ((X.bend f) w) - res G (R.start f) * (E.V w).dim) := by
    unfold Ray.tr
    rw [E.mean_sub (E.ray_tr_approx (X.bend f)) (approx_mul (res G (R.start f)) E.dim_approx), E.mean_const_dim]
  rw [hmean, congrArg E.mean (funext hpt), ← lp_mean_hsum_eq (f := fCut) R.small hpair_cut]
  refine congrArg (hsum (I := R.Edge)) (funext fun i => ?_)
  dsimp only [fCut]; unfold Cut.dim
  change E.mean (fun w => res G (R.rise f i) * ((X.cut (hintToReal (R.mark i))) w).dim) = _
  rw [E.mean_mul (res G (R.rise f i)) (E.cut_dim_approx (X.cut (hintToReal (R.mark i))))]

end Reel

end ReelSec

end LabProject
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
