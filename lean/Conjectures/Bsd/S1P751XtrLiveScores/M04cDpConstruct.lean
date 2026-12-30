import Conjectures.Bsd.S1P751XtrLiveScores.M04bDpGraph

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Depth-1 DP-Graph objects (Amb, GtrZ, Gtr, Rtr, Ucut), exact reversal symmetry (Rtr_swap),
   partition of unity, kernel dimension bound, and Z-restricted lift lower bound. -/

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
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps DpGraph
open scoped Classical

namespace DpConstruct

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem abs_germ (j : Stage) (f : Sample → ℤ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

section GraphDef
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

abbrev Tset (_S : CutSeq V N R) : Obj.{0} := HFin (N + 1)
abbrev Kset (_S : CutSeq V N R) : Obj.{0} := HFin N
abbrev Mset (S : CutSeq V N R) : Obj.{0} := ZSeg (-S.M) S.M
abbrev Vset (_S : CutSeq V N R) : Obj.{0} := ZSeg (-R) R
abbrev Node (S : CutSeq V N R) : Obj.{0} := ProdObj (Tset S) (Mset S)
abbrev Edge (S : CutSeq V N R) : Obj.{0} := ProdObj (Kset S) (ProdObj (Mset S) (Vset S))
abbrev KM (S : CutSeq V N R) : Obj.{0} := ProdObj (Kset S) (Mset S)

theorem smNode : G.Small (Node S) := prod_small S.smN1 S.smM
theorem smKM : G.Small (KM S) := prod_small S.smN S.smM
theorem smEdge : G.Small (Edge S) := prod_small S.smN (prod_small S.smM S.smV)

/-- Ambient object `V × V^{Node} × V^{Edge}` carrying `(x, u(t, m), f(k, m, v))`. -/
def Amb : C.Obj :=
  V.prod ((objPow (smNode S) V).prod (objPow (smEdge S) V))

def projXWire : WireMap (Amb S) V := WireMap.fst V _
def projUWire : WireMap (Amb S) (objPow (smNode S) V) :=
  (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V)).comp (WireMap.snd V _)
def projFWire : WireMap (Amb S) (objPow (smEdge S) V) :=
  (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V)).comp (WireMap.snd V _)

def projX : Hom (Amb S) V := (projXWire S).hom
def projU : Hom (Amb S) (objPow (smNode S) V) := (projUWire S).hom
def projF : Hom (Amb S) (objPow (smEdge S) V) := (projFWire S).hom

def coordUWire (nm : Node S) : WireMap (Amb S) V :=
  (evalWireMap (smNode S) V nm).comp (projUWire S)
def coordFWire (e : Edge S) : WireMap (Amb S) V :=
  (evalWireMap (smEdge S) V e).comp (projFWire S)

def coordU (nm : Node S) : Hom (Amb S) V := (coordUWire S nm).hom
def coordF (e : Edge S) : Hom (Amb S) V := (coordFWire S e).hom

/-- Zero element in `Mset S = ZSeg (-S.M) S.M`. -/
def mZero : Mset S := by
  have hM := S.nnM
  let s := hy_single_germ S.M
  let j := s.choose
  let fM := s.choose_spec.choose
  have hfM : S.M = germ j fM := s.choose_spec.choose_spec.symm
  have hnn : ∀ᶠ k in base j, 0 ≤ fM k := by
    rw [hfM, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hM
    exact (hyPred₂_iff (· ≤ ·)).mp hM
  have hlen : zsegLen (-S.M) S.M = germ j (fun k => max (fM k - (-fM k) + 1).toNat 1) := by
    rw [hfM, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fM)) (germ j fM) = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (hnn.mono fun k hk => (Nat.max_eq_left (by omega : 1 ≤ (fM k - (-fM k) + 1).toNat)).symm)
  exact pack (fin_token hlen) (fun k =>
    (if h : 0 ≤ fM k then ⟨(fM k).toNat, by omega⟩
     else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩ :
     Fin (max (fM k - (-fM k) + 1).toNat 1)))

theorem mZero_val : ZSeg.val (mZero S) = 0 := by
  unfold ZSeg.val
  let s := hy_single_germ S.M
  let j := s.choose
  let fM := s.choose_spec.choose
  have hfM : S.M = germ j fM := s.choose_spec.choose_spec.symm
  have hnn : ∀ᶠ k in base j, 0 ≤ fM k := by
    have hM := S.nnM
    rw [hfM, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hM
    exact (hyPred₂_iff (· ≤ ·)).mp hM
  have hlen : zsegLen (-S.M) S.M = germ j (fun k => max (fM k - (-fM k) + 1).toNat 1) := by
    rw [hfM, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fM)) (germ j fM) = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (hnn.mono fun k hk => (Nat.max_eq_left (by omega : 1 ≤ (fM k - (-fM k) + 1).toNat)).symm)
  have hm0_pay : payload (mZero S) = pay j (fun k =>
      (if h : 0 ≤ fM k then ⟨(fM k).toNat, by omega⟩
       else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩ :
       Fin (max (fM k - (-fM k) + 1).toNat 1))) := payPack (fin_token hlen) _
  rw [valPay hlen hm0_pay, hfM, hnatToInt, hyMap_germ,
    show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ j fM)) _ = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (hnn.mono fun k hk => by dsimp only; rw [dite_eq_left hk, Int.toNat_of_nonneg hk]; ring)

/-- Internal negation bijection on any symmetric `ZSeg (-B) B` (`0 ≤ B`). -/
def zsegNeg {B : Hy ℤ} (hB : 0 ≤ B) : Arr (ZSeg (-B) B) (ZSeg (-B) B) := by
  let s := hy_single_germ B
  let j := s.choose
  let fB := s.choose_spec.choose
  have hfB : B = germ j fB := s.choose_spec.choose_spec.symm
  have hnn : ∀ᶠ k in base j, 0 ≤ fB k := by
    rw [hfB, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hB
    exact (hyPred₂_iff (· ≤ ·)).mp hB
  have hlen : zsegLen (-B) B = germ j (fun k => max (fB k - (-fB k) + 1).toNat 1) := by
    rw [hfB, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fB)) (germ j fB) = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (hnn.mono fun k hk => (Nat.max_eq_left (by omega : 1 ≤ (fB k - (-fB k) + 1).toNat)).symm)
  exact pack (arrTok (fin_token hlen) (fin_token hlen)) (fun k (i : Fin (max (fB k - (-fB k) + 1).toNat 1)) =>
    (⟨max (fB k - (-fB k) + 1).toNat 1 - 1 - i.val, by omega⟩ : Fin (max (fB k - (-fB k) + 1).toNat 1)))

theorem zsegNeg_val {B : Hy ℤ} (hB : 0 ≤ B) (i : ZSeg (-B) B) :
    ZSeg.val (ieval (zsegNeg hB) i) = -ZSeg.val i := by
  let s := hy_single_germ B
  let j := s.choose
  let fB := s.choose_spec.choose
  have hfB : B = germ j fB := s.choose_spec.choose_spec.symm
  have hnn : ∀ᶠ k in base j, 0 ≤ fB k := by
    rw [hfB, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hB
    exact (hyPred₂_iff (· ≤ ·)).mp hB
  have hlen : zsegLen (-B) B = germ j (fun k => max (fB k - (-fB k) + 1).toNat 1) := by
    rw [hfB, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fB)) (germ j fB) = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (hnn.mono fun k hk => (Nat.max_eq_left (by omega : 1 ≤ (fB k - (-fB k) + 1).toNat)).symm)
  obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
  have hneg_pay : payload (zsegNeg hB) = pay j (fun k (i : Fin (max (fB k - (-fB k) + 1).toNat 1)) =>
      (⟨max (fB k - (-fB k) + 1).toNat 1 - 1 - i.val, by omega⟩ : Fin (max (fB k - (-fB k) + 1).toNat 1))) :=
    payPack (arrTok (fin_token hlen) (fin_token hlen)) _
  have he := evalPay (atStage (fin_token hlen) r) (payAt hneg_pay r) his.symm
  have hv1 := valPay (reindexNat hlen r) he
  have hv2 := valPay (reindexNat hlen r) his.symm
  unfold ZSeg.val
  rw [hv1, hv2, hnatToInt, hnatToInt, hyMap_germ, hyMap_germ]
  have hB_r : B = germ r.stage (fun k => fB (r k)) := reindexGerm hfB r
  rw [show -B = -germ r.stage (fun k => fB (r k)) from congrArg Neg.neg hB_r]
  change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ r.stage _)) (germ r.stage _) =
    hyMap (fun z : ℤ => -z) (hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ r.stage _)) (germ r.stage _))
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ, hyMap_germ]
  refine germ_eq.mpr ?_
  filter_upwards [(base_reidx r).mpr hnn] with k hk
  have hlt := (is k).isLt
  omega

theorem zsegNeg_invol {B : Hy ℤ} (hB : 0 ≤ B) (i : ZSeg (-B) B) :
    ieval (zsegNeg hB) (ieval (zsegNeg hB) i) = i := by
  have hv : ZSeg.val (ieval (zsegNeg hB) (ieval (zsegNeg hB) i)) = ZSeg.val i := by
    rw [zsegNeg_val, zsegNeg_val, neg_neg]
  exact zseg_val_inj hv

theorem internal_nat_le {I : Obj.{0}} {a b : I → Hy ℕ}
    (ha : IsInternal (A := I) (B := fixed ℕ) a) (hb : IsInternal (A := I) (B := fixed ℕ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i ≤ b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x ≤ y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  change Truth (hyMap₂ (· ≤ ·) (germ j fa) (germ j fb)) ↔ germ j fa ≤ germ j fb
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· ≤ ·)).symm

theorem internal_nat_lt {I : Obj.{0}} {a b : I → Hy ℕ}
    (ha : IsInternal (A := I) (B := fixed ℕ) a) (hb : IsInternal (A := I) (B := fixed ℕ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i < b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x < y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  change Truth (hyMap₂ (· < ·) (germ j fa) (germ j fb)) ↔ germ j fa < germ j fb
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· < ·)).symm

theorem internal_int_le {I : Obj.{0}} {a b : I → Hy ℤ}
    (ha : IsInternal (A := I) (B := fixed ℤ) a) (hb : IsInternal (A := I) (B := fixed ℤ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i ≤ b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x ≤ y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  change Truth (hyMap₂ (· ≤ ·) (germ j fa) (germ j fb)) ↔ germ j fa ≤ germ j fb
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· ≤ ·)).symm

theorem internal_int_lt {I : Obj.{0}} {a b : I → Hy ℤ}
    (ha : IsInternal (A := I) (B := fixed ℤ) a) (hb : IsInternal (A := I) (B := fixed ℤ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i < b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x < y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  change Truth (hyMap₂ (· < ·) (germ j fa) (germ j fb)) ↔ germ j fa < germ j fb
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· < ·)).symm

theorem internal_int_abs_le {I : Obj.{0}} {a b : I → Hy ℤ}
    (ha : IsInternal (A := I) (B := fixed ℤ) a) (hb : IsInternal (A := I) (B := fixed ℤ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ |a i| ≤ b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => |x| ≤ y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  change Truth (hyMap₂ (fun x y : ℤ => |x| ≤ y) (germ j fa) (germ j fb)) ↔ |germ j fa| ≤ germ j fb
  rw [hyMap₂_germ, truth_germ, abs_germ]
  exact (hyPred₂_iff (· ≤ ·)).symm

theorem internal_equal_pair {I A : Obj.{0}} {a b : I → A}
    (ha : IsInternal (A := I) a) (hb : IsInternal (A := I) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i = b i := by
  obtain ⟨ua, rfl⟩ := ha; obtain ⟨ub, rfl⟩ := hb
  obtain ⟨j0, αI, αA, hI, hA⟩ := obj_pair_tok I A
  obtain ⟨r1, as, has⟩ := exists_pay ((tok_payload ua).trans (arrTok hI hA))
  obtain ⟨r2, bs, hbs⟩ := exists_pay ((tok_payload ub).trans (arrTok (atStage hI r1) (atStage hA r1)))
  let hI' := atStage (atStage hI r1) r2
  let hA' := atStage (atStage hA r1) r2
  let f_eq : Arr I (fixed Prop) := pack (arrTok hI' (fixedTok Prop r2.stage)) (fun s x => as (r2 s) x = bs s x)
  have hfeq_pay : payload f_eq = pay r2.stage (fun s x => as (r2 s) x = bs s x) := payPack _ _
  refine ⟨f_eq, fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have e1 := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hfeq_pay q) his.symm)
  have ea := evalPay (atStage hA' q) (payAt (payAt has.symm r2) q) his.symm
  have eb := evalPay (atStage hA' q) (payAt hbs.symm q) his.symm
  rw [e1, truth_germ]
  exact ⟨fun h => payload_inj (ea.trans ((pay_eq.mpr h).trans eb.symm)),
    fun h => pay_eq.mp (ea.symm.trans ((congrArg payload h).trans eb))⟩

theorem internal_and_pred {I : Obj.{0}} {p q : I → Prop}
    (hp : ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ p i)
    (hq : ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ q i) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ p i ∧ q i := by
  obtain ⟨up, hup⟩ := hp; obtain ⟨uq, huq⟩ := hq
  exact ⟨ipredAnd up uq, fun i => by rw [truth_ipredAnd, hup i, huq i]⟩

private theorem curryPred {A B : Obj.{0}} {p : ProdObj A B → Prop}
    (hp : ∃ u : Arr (ProdObj A B) (fixed Prop), ∀ x, Truth (ieval u x) ↔ p x) :
    ∃ f : Arr A (IPred B), ∀ a b, Truth (ieval (ieval f a) b) ↔ p (zip a b) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨j0, α, β, hA, hB⟩ := obj_pair_tok A B
  have hP := prodTok hA hB
  let l0 : Arr (ProdObj A B) A := pack (arrTok hP hA) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj A B) B := pack (arrTok hP hB) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (α k) (β k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (α k) (β k)) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let u' : Arr (ProdObj A B) (fixed Prop) := icomp u φ
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hP (fixedTok Prop j0)))
  let hA' := atStage hA r; let hB' := atStage hB r
  let f : Arr A (IPred B) := pack (arrTok hA' (arrTok hB' (fixedTok Prop r.stage))) (fun s a b => us s (a, b))
  have hf_pay : payload f = pay r.stage (fun s a b => us s (a, b)) := payPack _ _
  refine ⟨f, fun a b => ?_⟩
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload a).trans hA')
  obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload b).trans (atStage hB' q1))
  let p0 : ProdObj A B := pack (prodTok (atStage (atStage hA' q1) q2) (atStage (atStage hB' q1) q2))
    (fun s => (as (q2 s), bs s))
  have hp0_pay : payload p0 = pay q2.stage (fun s => (as (q2 s), bs s)) := payPack _ _
  have hl_p0 : ieval l0 p0 = a := payload_inj (
    (evalPay (atStage (atStage hA' q1) q2) (payAt (payAt (payAt hl0 r) q1) q2) hp0_pay).trans (payAt has.symm q2).symm)
  have hr_p0 : ieval r0 p0 = b := payload_inj (
    (evalPay (atStage (atStage hB' q1) q2) (payAt (payAt (payAt hr0 r) q1) q2) hp0_pay).trans hbs)
  have hphi_p0 : ieval φ p0 = zip a b := by rw [← congrFun hφ p0, hl_p0, hr_p0]
  have hf1 := evalPay (arrTok (atStage (atStage hB' q1) q2) (fixedTok Prop q2.stage))
    (payAt (payAt hf_pay q1) q2) (payAt has.symm q2)
  have hf2 := fixedPay (evalPay (fixedTok Prop q2.stage) hf1 hbs.symm)
  have hu' := fixedPay (evalPay (fixedTok Prop q2.stage) (payAt (payAt hus.symm q1) q2) hp0_pay)
  have heq : ieval (ieval f a) b = ieval u (zip a b) := by
    rw [hf2, ← hu', compEval, hphi_p0]
  rw [heq]; exact hu (zip a b)

private theorem exists_outPred :
    ∃ f : Arr (KM S) (IPred (Edge S)), ∀ (km : KM S) (e : Edge S),
      Truth (ieval (ieval f km) e) ↔ left e = left km ∧ left (right e) = right km := by
  have hp : ∃ u : Arr (ProdObj (KM S) (Edge S)) (fixed Prop), ∀ x,
      Truth (ieval u x) ↔ left (right x) = left (left x) ∧ left (right (right x)) = right (left x) :=
    internal_and_pred
      (internal_equal_pair (I := ProdObj (KM S) (Edge S)) (internalComp in_left in_right) (internalComp in_left in_left))
      (internal_equal_pair (I := ProdObj (KM S) (Edge S)) (internalComp in_left (internalComp in_right in_right)) (internalComp in_right in_left))
  obtain ⟨f, hf⟩ := curryPred hp
  exact ⟨f, fun km e => by simpa only [left_zip, right_zip] using hf km e⟩

/-- Outgoing-edge fiber predicate `outPred (k, m) := {(k', m', v) | k' = k ∧ m' = m}`. -/
def outPred : Arr (KM S) (IPred (Edge S)) := (exists_outPred S).choose

theorem truth_outPred (km : KM S) (e : Edge S) :
    Truth (ieval (ieval (outPred S) km) e) ↔ left e = left km ∧ left (right e) = right km :=
  (exists_outPred S).choose_spec km e

private theorem exists_inPred :
    ∃ f : Arr (KM S) (IPred (Edge S)), ∀ (km : KM S) (e : Edge S),
      Truth (ieval (ieval f km) e) ↔
        left e = left km ∧ ZSeg.val (left (right e)) + ZSeg.val (right (right e)) = ZSeg.val (right km) := by
  have hsum_int : IsInternal (A := ProdObj (KM S) (Edge S)) (B := fixed ℤ)
      (fun x => ZSeg.val (left (right (right x))) + ZSeg.val (right (right (right x)))) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
      (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_right in_right)))
      (internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right in_right)))
  have hrhs_int : IsInternal (A := ProdObj (KM S) (Edge S)) (B := fixed ℤ)
      (fun x => ZSeg.val (right (left x))) :=
    internalComp CutSeq.zsegVal_internal (internalComp in_right in_left)
  have hp := internal_and_pred
    (internal_equal_pair (internalComp in_left in_right) (internalComp in_left in_left))
    (internal_equal_pair hsum_int hrhs_int)
  obtain ⟨f, hf⟩ := curryPred hp
  exact ⟨f, fun km e => by simpa only [left_zip, right_zip] using hf km e⟩

/-- Incoming-edge fiber predicate `inPred (k, m') := {(k', m, v) | k' = k ∧ val m + val v = val m'}`. -/
def inPred : Arr (KM S) (IPred (Edge S)) := (exists_inPred S).choose

theorem truth_inPred (km : KM S) (e : Edge S) :
    Truth (ieval (ieval (inPred S) km) e) ↔
      left e = left km ∧ ZSeg.val (left (right e)) + ZSeg.val (right (right e)) = ZSeg.val (right km) :=
  (exists_inPred S).choose_spec km e

/-- Outgoing DP transition map `(outEq z)_{(k, m)} = u(cast k, m) - ∑_v f(k, m, v)`. -/
def outEqWire : WireMap (Amb S) (objPow (smKM S) V) :=
  tupleWireMap (smKM S)
    (fun km => subWireMap (coordUWire S (zip (hFinCast (left km)) (right km)))
      ((subtotalWireMap (smEdge S) V (ieval (outPred S) km)).comp (projFWire S)))
    (by
      intro Q u
      have hL : IsInternal (A := Q.obj) (B := Node S)
          (fun q => zip (hFinCast (left (ieval u q))) (right (ieval u q))) := by
        have h1 := internalComp (hFinCast_internal N) (internalComp in_left ⟨u, rfl⟩)
        have h2 := internalComp in_right ⟨u, rfl⟩
        exact zip_internal h1 h2
      have heval : κ.arrSpace.plot (I := Q) (fun q => Law.code
          (Knobs.eval (fun _ : Node S => V.wire) (zip (hFinCast (left (ieval u q))) (right (ieval u q))))) :=
        EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
          (row_const V.wire) (boxedU_of_internal hL)
      have hc1 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) heval ((κ.allArr _ _).legal_all (projUWire S).op Q)
      have hsub := EnginePlot.Coherent.legal_subtotal (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
        (κ.allWire.legal_all V.wire Q) (boxedU_of_internal (internalComp ⟨outPred S, rfl⟩ ⟨u, rfl⟩))
      have hc2 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hsub ((κ.allArr _ _).legal_all (projFWire S).op Q)
      exact EnginePlot.Coherent.legal_hsub (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc1 hc2)

/-- Incoming DP transition map `(inEq z)_{(k, m')} = u(succ k, m') - ∑_{m + v = m'} f(k, m, v)`. -/
def inEqWire : WireMap (Amb S) (objPow (smKM S) V) :=
  tupleWireMap (smKM S)
    (fun km => subWireMap (coordUWire S (zip (hFinSucc (left km)) (right km)))
      ((subtotalWireMap (smEdge S) V (ieval (inPred S) km)).comp (projFWire S)))
    (by
      intro Q u
      have hL : IsInternal (A := Q.obj) (B := Node S)
          (fun q => zip (hFinSucc (left (ieval u q))) (right (ieval u q))) :=
        zip_internal (internalComp (hFinSucc_internal N) (internalComp in_left ⟨u, rfl⟩))
          (internalComp in_right ⟨u, rfl⟩)
      have heval : κ.arrSpace.plot (I := Q) (fun q => Law.code
          (Knobs.eval (fun _ : Node S => V.wire) (zip (hFinSucc (left (ieval u q))) (right (ieval u q))))) :=
        EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
          (row_const V.wire) (boxedU_of_internal hL)
      have hc1 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) heval ((κ.allArr _ _).legal_all (projUWire S).op Q)
      have hsub := EnginePlot.Coherent.legal_subtotal (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
        (κ.allWire.legal_all V.wire Q) (boxedU_of_internal (internalComp ⟨inPred S, rfl⟩ ⟨u, rfl⟩))
      have hc2 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hsub ((κ.allArr _ _).legal_all (projFWire S).op Q)
      exact EnginePlot.Coherent.legal_hsub (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc1 hc2)

def eq1Sub : (Amb S).Sub :=
  ker (subWireMap (coordUWire S (zip (hFinZero N) (mZero S))) (projXWire S)).hom

/-- Internal predicate helper for `|val m| ≤ t * R` and `t ≤ r` (used for `boxU`, `boxF`, `eq2`, `eq3`). -/
private theorem legal_cond_sub {I : Obj.{0}} {p : I → Prop}
    (hp : ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ p i)
    {A B : I → V.Sub} (hA : LegalFam (fun i => (A i).zone)) (hB : LegalFam (fun i => (B i).zone)) :
    LegalFam (fun i => (if p i then A i else B i).zone) := by
  obtain ⟨w, hw⟩ := hp
  intro Q u
  obtain ⟨v, hv⟩ := legalMap_of_internal ⟨w, rfl⟩ Q u
  refine C.zoneSpace.patch v (hA Q u) (hB Q u) ?_ ?_
  · intro q hq
    have ht : p (ieval u q) := (hw (ieval u q)).mp (by rwa [← congrFun hv q] at hq)
    simp only [ite_eq_left ht]
  · intro q hq
    have ht : ¬ p (ieval u q) := fun h => hq (by rw [← congrFun hv q]; exact (hw _).mpr h)
    simp only [ite_eq_right ht]

/-- Truncated `Z`-restricted DP-graph `GtrZ S Z r : (Amb S).Sub` (depth-1 `Sub`, ZERO `Writes O`!). -/
def GtrZ (Z : V.Sub) (r : Tset S) : (Amb S).Sub :=
  have hvalT : IsInternal (A := Tset S) (B := fixed ℕ) (fun t : Tset S => hval t) := hval_internal (N + 1)
  have hvalK : IsInternal (A := Kset S) (B := fixed ℕ) (fun k : Kset S => hval k) := hval_internal N
  have hboxU_leg : LegalFam (fun nm : Node S =>
      (if hval (left nm) ≤ hval r ∧ |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R then Z else ⊥).zone) := by
    have h1 := legal_cond_sub (I := Node S) (A := fun _ => Z) (B := fun _ => ⊥)
      (internal_and_pred
        (internal_nat_le (internalComp hvalT in_left) (internalConst (Node S) (B := fixed ℕ) (hval r)))
        (internal_int_abs_le (internalComp CutSeq.zsegVal_internal in_right)
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
            (internalComp hnatToInt_internal (internalComp hvalT in_left))
            (internalConst (Node S) (B := fixed ℤ) R))))
      (legalFam_const_sub Z) (legalFam_const_sub ⊥)
    convert h1
  have hboxF_leg : LegalFam (fun e : Edge S =>
      (if hval (left e) < hval r ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
       then Z ⊓ S.E (left e) (right (right e)) else ⊥).zone) := by
    have h1 := legal_cond_sub (I := Edge S) (A := fun e => Z ⊓ S.E (left e) (right (right e))) (B := fun _ => ⊥)
      (internal_and_pred
        (internal_nat_lt (internalComp hvalK in_left) (internalConst (Edge S) (B := fixed ℕ) (hval r)))
        (internal_int_abs_le (internalComp CutSeq.zsegVal_internal (internalComp in_left in_right))
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x * y)
            (internalComp hnatToInt_internal (internalComp hvalK in_left))
            (internalConst (Edge S) (B := fixed ℤ) R))))
      (by
        intro Q u
        have hk := internalComp in_left ⟨u, rfl⟩
        have hv := internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right ⟨u, rfl⟩))
        have hnv : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => -ZSeg.val (right (right (ieval u q)))) :=
          ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x - y) (internalConst Q.obj (B := fixed ℤ) 0) hv |>
            fun ⟨w, hw⟩ => ⟨w, funext fun q => (zero_sub _).symm.trans (congrFun hw q)⟩
        have hA := S.legalA Q _ _ hk hv
        have hA' := S.legalA' Q _ _ hk hnv
        have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hA hA'
        have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp1 ((κ.allArr _ _).legal_all _ Q)
        have hE := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc1 ((κ.allArr _ _).legal_all _ Q)
        have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) (fun _ => Z.zone) _
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hE
        have hc2 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc2 ((κ.allArr _ _).legal_all _ Q))
      (legalFam_const_sub ⊥)
    convert h1
  have heq_leg : LegalFam (fun km : KM S => (if hval (left km) < hval r then (⊥ : V.Sub) else ⊤).zone) := by
    have h1 := legal_cond_sub (I := KM S) (A := fun _ => (⊥ : V.Sub)) (B := fun _ => (⊤ : V.Sub))
      (internal_nat_lt (internalComp hvalK in_left) (internalConst (KM S) (B := fixed ℕ) (hval r)))
      (legalFam_const_sub ⊥) (legalFam_const_sub ⊤)
    convert h1
  let boxX := (projX S).preimage Z
  let boxU := (projU S).preimage (subPi (smNode S) (HXSysGlobal.Obj.legal_const V) _ hboxU_leg)
  let boxF := (projF S).preimage (subPi (smEdge S) (HXSysGlobal.Obj.legal_const V) _ hboxF_leg)
  let eq2 := (outEqWire S).hom.preimage (subPi (smKM S) (HXSysGlobal.Obj.legal_const V) _ heq_leg)
  let eq3 := (inEqWire S).hom.preimage (subPi (smKM S) (HXSysGlobal.Obj.legal_const V) _ heq_leg)
  boxX ⊓ boxU ⊓ boxF ⊓ eq1Sub S ⊓ eq2 ⊓ eq3

def Gtr (r : Tset S) : (Amb S).Sub := GtrZ S ⊤ r

def Rtr (r : Tset S) (m : Mset S) : V.Sub :=
  (coordU S (zip r m)).image (Gtr S r)

private theorem wireMap_comp_apply {X Y Z : C.Obj} (g : WireMap Y Z) (f : WireMap X Y) (x : X.El ⊤) :
    (g.comp f).hom x = g.hom (f.hom x) := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  exact view_eq_iff.mpr (by dsimp only [WireMap.comp]; rw [C.act_comp, sub_self]; exact (C.repr ⊤ Z.den).zero_mem)

/-- Membership characterization of `GtrZ S Z r` at observation `⊤`. -/
theorem mem_GtrZ {Z : V.Sub} {r : Tset S} {z : (Amb S).El ⊤} :
    (GtrZ S Z r).contains z ↔
      Z.contains (projX S z) ∧
      (∀ nm : Node S,
        (if hval (left nm) ≤ hval r ∧ |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R then Z else ⊥).contains
          (coordU S nm z)) ∧
      (∀ e : Edge S,
        (if hval (left e) < hval r ∧ |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
         then Z ⊓ S.E (left e) (right (right e)) else ⊥).contains (coordF S e z)) ∧
      coordU S (zip (hFinZero N) (mZero S)) z = projX S z ∧
      (∀ km : KM S, hval (left km) < hval r →
        coordU S (zip (hFinCast (left km)) (right km)) z =
          (subtotalWireMap (smEdge S) V (ieval (outPred S) km)).hom (projF S z)) ∧
      (∀ km : KM S, hval (left km) < hval r →
        coordU S (zip (hFinSucc (left km)) (right km)) z =
          (subtotalWireMap (smEdge S) V (ieval (inPred S) km)).hom (projF S z)) := by
  unfold GtrZ
  simp only [Sub.mem_inf, Hom.mem_preimage, eq1Sub, HomOps.mem_ker, subWireMap_apply, sub_eq_zero]
  have hmem_pi {I : Obj.{0}} (sm : G.Small I) (U : I → V.Sub) (hU : LegalFam (fun i => (U i).zone))
      (w : (objPow sm V).El ⊤) :
      (subPi sm (HXSysGlobal.Obj.legal_const V) U hU).contains w ↔ ∀ i, (U i).contains ((evalWireMap sm V i).hom w) := by
    obtain ⟨p, hp, rfl⟩ := view_exists w
    rw [Sub.view_mem]
    have hW : LegalFam (fun _ : I => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    exact (C.repr_pi (s := ⊤) sm sm hW hU p).trans (forall_congr' fun i => (Sub.view_mem (U i) _).symm)
  rw [hmem_pi (smNode S), hmem_pi (smEdge S), hmem_pi (smKM S), hmem_pi (smKM S)]
  have hU_ev (nm : Node S) : (evalWireMap (smNode S) V nm).hom (projU S z) = coordU S nm z :=
    (wireMap_comp_apply _ _ z).symm
  have hF_ev (e : Edge S) : (evalWireMap (smEdge S) V e).hom (projF S z) = coordF S e z :=
    (wireMap_comp_apply _ _ z).symm
  have hout_ev (km : KM S) : (evalWireMap (smKM S) V km).hom ((outEqWire S).hom z) =
      coordU S (zip (hFinCast (left km)) (right km)) z -
        (subtotalWireMap (smEdge S) V (ieval (outPred S) km)).hom (projF S z) := by
    exact (tupleWireMap_eval (smKM S) _ _ km z).trans (by rw [subWireMap_apply, wireMap_comp_apply]; rfl)
  have hin_ev (km : KM S) : (evalWireMap (smKM S) V km).hom ((inEqWire S).hom z) =
      coordU S (zip (hFinSucc (left km)) (right km)) z -
        (subtotalWireMap (smEdge S) V (ieval (inPred S) km)).hom (projF S z) := by
    exact (tupleWireMap_eval (smKM S) _ _ km z).trans (by rw [subWireMap_apply, wireMap_comp_apply]; rfl)
  simp only [hU_ev, hF_ev, hout_ev, hin_ev]
  have hcond_bot (P : Prop) [Decidable P] (x : V.El ⊤) : (if P then (⊥ : V.Sub) else ⊤).contains x ↔ (P → x = 0) := by
    split_ifs with h
    · simp only [h, true_implies]; exact sub_mem_bot
    · simp only [h, false_implies, iff_true]; exact sub_mem_top x
  simp only [hcond_bot, sub_eq_zero]
  tauto

theorem GtrZ_mono_Z {Z1 Z2 : V.Sub} (h : Z1 ≤ Z2) (r : Tset S) :
    GtrZ S Z1 r ≤ GtrZ S Z2 r := by
  apply sub_le_iff_top.mpr; intro z hz
  obtain ⟨hx, hU, hF, h1, h2, h3⟩ := (mem_GtrZ S).mp hz
  refine (mem_GtrZ S).mpr ⟨h hx, fun nm => ?_, fun e => ?_, h1, h2, h3⟩
  · have hnm := hU nm
    split_ifs at hnm ⊢
    · exact h hnm
    · exact hnm
  · have he := hF e
    split_ifs at he ⊢
    · exact (inf_le_inf_right _ h) he
    · exact he

theorem GtrZ_le_Gtr (Z : V.Sub) (r : Tset S) : GtrZ S Z r ≤ Gtr S r :=
  GtrZ_mono_Z S le_top r

/-- Base step `r = 0`: `(projX S).image (GtrZ S Z 0) = Z` and `GtrZ S Z 0 ⊓ ker (projX S) = ⊥`. -/
theorem GtrZ_zero_image (Z : V.Sub) :
    (projX S).image (GtrZ S Z (hFinZero N)) = Z := by
  apply le_antisymm
  · apply (image_le_iff (projX S)).mpr
    apply sub_le_iff_top.mpr; intro z hz
    exact (Hom.mem_preimage (projX S) Z z).mpr ((mem_GtrZ S).mp hz).1
  · apply sub_le_iff_top.mpr; intro x hx
    obtain ⟨px, hpx, rfl⟩ := view_exists x
    -- Construct `z = (x, single (0, 0) x, 0)`!
    let _ : κ.Ar (Node S) := κ.arity (smNode S)
    have hW : LegalFam (fun _ : Node S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hN : LegalFam (fun _ : Node S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
    let u0_pin : C.Pin ⊤ (Knobs.pi (fun _ : Node S => V.wire)) :=
      C.act (Knobs.single (fun _ : Node S => V.wire) (zip (hFinZero N) (mZero S))) px
    have hu0_eval : ∀ nm : Node S,
        C.act (Knobs.eval (fun _ : Node S => V.wire) nm) u0_pin =
        if nm = zip (hFinZero N) (mZero S) then px else 0 := fun nm => by
      dsimp only [u0_pin]
      rw [← C.act_comp]
      by_cases h : nm = zip (hFinZero N) (mZero S)
      · rw [ite_eq_left h, h, κ.coherent.eval_single_self hW, C.act_id]
      · rw [ite_eq_right h, κ.coherent.eval_single_of_ne h hW, C.act_zero_map]
    have hu0_mem : u0_pin ∈ C.repr ⊤ (objPow (smNode S) V).num := by
      dsimp only [objPow, HXSysGlobal.Obj.pi]
      rw [HXSysGlobal.Obj.piNum_eq (smNode S) (fun _ : Node S => V) (HXSysGlobal.Obj.legal_const V)]
      exact (C.repr_pi (s := ⊤) (smNode S) (smNode S) hW hN u0_pin).mpr fun nm => by
        rw [hu0_eval nm]; split_ifs
        · exact hpx
        · exact (C.repr ⊤ V.num).zero_mem
    let z : (Amb S).El ⊤ := pairEl (V.view px hpx)
      (pairEl ((objPow (smNode S) V).view u0_pin hu0_mem) 0)
    refine (Hom.mem_image (projX S) _ _).mpr ⟨z, ?_, ?_⟩
    · apply (mem_GtrZ S).mpr
      have hpx_eq : projX S z = V.view px hpx := by
        change (WireMap.fst V _).hom z = _; rw [WireMap.fst_apply, fst_pair]
      have hcu_eq (nm : Node S) : coordU S nm z = if nm = zip (hFinZero N) (mZero S) then V.view px hpx else 0 := by
        have h1 : projU S z = (objPow (smNode S) V).view u0_pin hu0_mem := by
          change ((WireMap.fst _ _).comp (WireMap.snd V _)).hom z = _
          rw [wireMap_comp_apply, WireMap.snd_apply, snd_pair, WireMap.fst_apply, fst_pair]
        have h2 : coordU S nm z = (evalWireMap (smNode S) V nm).hom (projU S z) :=
          wireMap_comp_apply _ _ z
        rw [h2, h1]
        by_cases hnm : nm = zip (hFinZero N) (mZero S)
        · rw [ite_eq_left hnm]
          exact view_eq_iff.mpr (by
            dsimp only [evalWireMap, objPow, HXSysGlobal.Obj.pi]
            have h0 : C.act (Knobs.eval (fun _ : Node S => V.wire) nm) u0_pin = px := by
              rw [hu0_eval nm, ite_eq_left hnm]
            change C.act (Knobs.eval (fun _ : Node S => V.wire) nm) u0_pin - px ∈ C.repr ⊤ V.den
            rw [h0, sub_self]; exact (C.repr ⊤ V.den).zero_mem)
        · rw [ite_eq_right hnm]
          exact view_eq_zero_iff.mpr (by
            dsimp only [evalWireMap, objPow, HXSysGlobal.Obj.pi]
            have h0 : C.act (Knobs.eval (fun _ : Node S => V.wire) nm) u0_pin = 0 := by
              rw [hu0_eval nm, ite_eq_right hnm]
            change C.act (Knobs.eval (fun _ : Node S => V.wire) nm) u0_pin ∈ C.repr ⊤ V.den
            rw [h0]; exact (C.repr ⊤ V.den).zero_mem)
      have hcf_eq (e : Edge S) : coordF S e z = 0 := by
        have h1 : projF S z = 0 := by
          change ((WireMap.snd _ _).comp (WireMap.snd V _)).hom z = 0
          rw [wireMap_comp_apply, WireMap.snd_apply, WireMap.snd_apply, snd_pair, snd_pair]
        have h2 : coordF S e z = (evalWireMap (smEdge S) V e).hom (projF S z) :=
          wireMap_comp_apply _ _ z
        rw [h2, h1, Hom.apply_zero]
      have hnot_lt : ∀ k : Kset S, ¬ (hval k < hval (hFinZero N)) := fun k hlt => by
        rw [hFinZero_val N] at hlt
        obtain ⟨j, fk, hfk⟩ := hy_single_germ (hval k)
        rw [← hfk, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hlt
        exact (Eventually.exists (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ h => Nat.not_lt_zero _ h)).choose_spec
      refine ⟨hpx_eq.symm ▸ hx, fun nm => ?_, fun e => ?_, ?_, fun km h => (hnot_lt _ h).elim, fun km h => (hnot_lt _ h).elim⟩
      · rw [hcu_eq nm]
        by_cases hnm : nm = zip (hFinZero N) (mZero S)
        · rw [ite_eq_left hnm]
          have hcond : hval (left nm) ≤ hval (hFinZero N) ∧ |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R := by
            have habs0 : |(0 : Hy ℤ)| = 0 := by
              change hyMap₂ max (std (0 : ℤ)) (-std (0 : ℤ)) = std 0
              rw [show -(std (0 : ℤ)) = std 0 from neg_zero, hyMap₂_std, max_self]
            have hz : hnatToInt (0 : Hy ℕ) = 0 := by
              change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std, Int.ofNat_zero]
            rw [hnm, left_zip, right_zip, hFinZero_val N, mZero_val, habs0, hz, zero_mul]
            exact ⟨le_rfl, le_rfl⟩
          rw [ite_eq_left hcond]; exact hx
        · rw [ite_eq_right hnm]; split_ifs <;> exact sub_mem_zero _
      · rw [hcf_eq e, ite_eq_right (fun h => hnot_lt _ h.1)]; exact sub_mem_zero _
      · rw [hcu_eq _, ite_eq_left rfl, hpx_eq]
    · change (WireMap.fst V _).hom z = _; rw [WireMap.fst_apply, fst_pair]

theorem GtrZ_zero_ker (Z : V.Sub) : GtrZ S Z (hFinZero N) ⊓ ker (projX S) = ⊥ := by
  apply bot_unique
  apply sub_le_iff_top.mpr; intro z hz
  obtain ⟨hg, hkx⟩ := Sub.mem_inf.mp hz
  have hx0 : projX S z = 0 := (HomOps.mem_ker (projX S)).mp hkx
  obtain ⟨_, hU, hF, heq1, _, _⟩ := (mem_GtrZ S).mp hg
  have hnot_lt : ∀ k : Kset S, ¬ (hval k < hval (hFinZero N)) := fun k hlt => by
    rw [hFinZero_val N] at hlt
    obtain ⟨j, fk, hfk⟩ := hy_single_germ (hval k)
    rw [← hfk, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hlt
    exact (Eventually.exists (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ h => Nat.not_lt_zero _ h)).choose_spec
  have hU0 : projU S z = 0 := by
    obtain ⟨pu, hpu, heu⟩ := view_exists (projU S z)
    rw [← heu, view_eq_zero_iff]
    dsimp only [objPow, HXSysGlobal.Obj.pi]
    rw [HXSysGlobal.Obj.piDen_eq (smNode S) (fun _ : Node S => V) (HXSysGlobal.Obj.legal_const V)]
    have hW : LegalFam (fun _ : Node S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hD : LegalFam (fun _ : Node S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
    refine (C.repr_pi (s := ⊤) (smNode S) (smNode S) hW hD pu).mpr fun nm => ?_
    have hcu : coordU S nm z = 0 := by
      by_cases hnm : nm = zip (hFinZero N) (mZero S)
      · rw [hnm, heq1, hx0]
      · have hnot : ¬ (hval (left nm) ≤ hval (hFinZero N) ∧ |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R) := by
          rintro ⟨h1, h2⟩
          rw [hFinZero_val N] at h1
          have hl0 : left nm = hFinZero N := hFin_val_inj (by rw [hFinZero_val N]; exact le_antisymm h1 (nat_zero_le _))
          have hz : hnatToInt (0 : Hy ℕ) = 0 := by
            change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std, Int.ofNat_zero]
          rw [hl0, hFinZero_val N, hz, zero_mul] at h2
          have hr0 : right nm = mZero S := zseg_val_inj (by
            rw [mZero_val]
            have hle1 : ZSeg.val (right nm) ≤ 0 := le_sup_left.trans h2
            have hle2 : -ZSeg.val (right nm) ≤ 0 := le_sup_right.trans h2
            obtain ⟨j, fv, hfv⟩ := hy_single_germ (ZSeg.val (right nm))
            rw [← hfv, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hle1 hle2 ⊢
            change hyMap (fun a : ℤ => -a) (germ j fv) ≤ _ at hle2
            rw [hyMap_germ] at hle2
            exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hle1).and ((hyPred₂_iff (· ≤ ·)).mp hle2) |>.mono fun _ ⟨a, b⟩ => by dsimp only at a b ⊢; omega))
          exact hnm (by rw [← prod_eta nm, hl0, hr0])
        have h2 := hU nm; rw [ite_eq_right hnot] at h2; exact sub_mem_bot.mp h2
    have h3 : (evalWireMap (smNode S) V nm).hom (projU S z) = 0 :=
      (wireMap_comp_apply (evalWireMap (smNode S) V nm) (projUWire S) z).symm.trans hcu
    rw [← heu] at h3
    exact view_eq_zero_iff.mp h3
  have hF0 : projF S z = 0 := by
    obtain ⟨pf, hpf, hef⟩ := view_exists (projF S z)
    rw [← hef, view_eq_zero_iff]
    dsimp only [objPow, HXSysGlobal.Obj.pi]
    rw [HXSysGlobal.Obj.piDen_eq (smEdge S) (fun _ : Edge S => V) (HXSysGlobal.Obj.legal_const V)]
    have hW : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hD : LegalFam (fun _ : Edge S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
    refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW hD pf).mpr fun e => ?_
    have hcf : coordF S e z = 0 := by
      have h2 := hF e; rw [ite_eq_right (fun h => hnot_lt _ h.1)] at h2; exact sub_mem_bot.mp h2
    have h3 : (evalWireMap (smEdge S) V e).hom (projF S z) = 0 :=
      (wireMap_comp_apply (evalWireMap (smEdge S) V e) (projFWire S) z).symm.trans hcf
    rw [← hef] at h3
    exact view_eq_zero_iff.mp h3
  have hU_eq (w : (V.prod ((objPow (smNode S) V).prod (objPow (smEdge S) V))).El ⊤) :
      pairFst (pairSnd w) = projU S w := by
    rw [← WireMap.fst_apply (pairSnd w), ← WireMap.snd_apply w]
    exact (wireMap_comp_apply (WireMap.fst (objPow (smNode S) V) (objPow (smEdge S) V))
      (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) w).symm
  have hF_eq (w : (V.prod ((objPow (smNode S) V).prod (objPow (smEdge S) V))).El ⊤) :
      pairSnd (pairSnd w) = projF S w := by
    rw [← WireMap.snd_apply (pairSnd w), ← WireMap.snd_apply w]
    exact (wireMap_comp_apply (WireMap.snd (objPow (smNode S) V) (objPow (smEdge S) V))
      (WireMap.snd V ((objPow (smNode S) V).prod (objPow (smEdge S) V))) w).symm
  apply sub_mem_bot.mpr
  change (z : (V.prod ((objPow (smNode S) V).prod (objPow (smEdge S) V))).El ⊤) = 0
  apply prod_ext
  · exact (WireMap.fst_apply (X := V) (Y := (objPow (smNode S) V).prod (objPow (smEdge S) V)) z).symm.trans
      (hx0.trans ((Hom.apply_zero (projX S)).symm.trans
        (WireMap.fst_apply (X := V) (Y := (objPow (smNode S) V).prod (objPow (smEdge S) V)) 0)))
  · apply prod_ext
    · exact (hU_eq z).trans (hU0.trans ((Hom.apply_zero (projU S)).symm.trans (hU_eq 0).symm))
    · exact (hF_eq z).trans (hF0.trans ((Hom.apply_zero (projF S)).symm.trans (hF_eq 0).symm))

/-- Helper: preimage of a legal family of subspaces along a fixed `Hom` is legal. -/
theorem legalFam_preimage_fixed {X Y : C.Obj} (f : Hom X Y) {I : Obj.{0}}
    {U : I → Y.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (f.preimage (U i)).zone) := by
  intro Q u
  have hp1 := C.legal_prodZone (fun _ => X.wire) (fun _ => Y.wire) (fun _ => X.num) (fun q => (U (ieval u q)).zone)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) (hU Q u)
  have hp2 := C.legal_prodZone (fun _ => Knobs.prod X.wire Y.wire) (fun _ => Knobs.prod X.wire Y.wire)
    (fun _ => f.graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all _ Q) hp1
  have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod X.wire Y.wire))
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
  have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have hpre := C.legal_imageZone _ _ _ (fun _ => Knobs.fst X.wire Y.wire)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
  convert hpre using 1; funext q; congr 1; exact Hom.preimage_zone f (U (ieval u q))

/-- Helper: image of a legal family of subspaces along a fixed `Hom` is legal. -/
theorem legalFam_image_fixed {X Y : C.Obj} (f : Hom X Y) {I : Obj.{0}}
    {U : I → X.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (f.image (U i)).zone) := by
  intro Q u
  have hp1 := C.legal_prodZone (fun _ => X.wire) (fun _ => Y.wire) (fun q => (U (ieval u q)).zone) (fun _ => Y.num)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hU Q u) ((C.zoneAll _).legal_all _ Q)
  have hp2 := C.legal_prodZone (fun _ => Knobs.prod X.wire Y.wire) (fun _ => Knobs.prod X.wire Y.wire)
    (fun _ => f.graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all _ Q) hp1
  have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod X.wire Y.wire))
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
  have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have him := C.legal_imageZone _ _ _ (fun _ => Knobs.snd X.wire Y.wire)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
  convert him using 1; funext q; congr 1; exact Hom.image_zone f (U (ieval u q))

/-- Joint legality of `q ↦ (GtrZ S (Z q) (r q)).zone` for any legal `Z` and internal `r`! -/
theorem legal_GtrZ_param {I : Obj.{0}} {Z : I → V.Sub} (hZ : LegalFam (fun i => (Z i).zone))
    {r : I → Tset S} (hr : IsInternal (A := I) r) :
    LegalFam (fun i => (GtrZ S (Z i) (r i)).zone) := by
  unfold GtrZ
  refine legalFam_inf_sub (legalFam_inf_sub (legalFam_inf_sub (legalFam_inf_sub (legalFam_inf_sub ?_ ?_) ?_) ?_) ?_) ?_
  · exact legalFam_preimage_fixed (projX S) hZ
  · apply legalFam_preimage_fixed (projU S)
    intro Q u
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Node S)) (fun _ => smNode S)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hneP : Nonempty P
      · obtain ⟨p0⟩ := hneP
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have hvu : IsInternal (A := P.obj) (fun p => ieval u (ieval v p)) := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
        have hrp : IsInternal (A := P.obj) (fun p => r (ieval u (ieval v p))) := internalComp hr hvu
        obtain ⟨pa, hpa⟩ := internal_nat_le (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩))
          (internalComp (hval_internal (N + 1)) hrp)
        obtain ⟨pb, hpb⟩ := internal_int_abs_le
          (internalComp CutSeq.zsegVal_internal (internalComp in_right ⟨ka, rfl⟩))
          (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a * b)
            (internalComp hnatToInt_internal (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩)))
            (internalConst P.obj (B := fixed ℤ) R))
        obtain ⟨pc, hpc⟩ := internal_and_pred ⟨pa, hpa⟩ ⟨pb, hpb⟩
        have hZp : C.zoneSpace.plot (I := P) (fun p => Law.code (Z (ieval u (ieval v p))).zone) := by
          convert (legalFam_comp hZ hvu) P (iid P.obj) using 1; funext p; simp [idEval]
        exact C.zoneSpace.patch pc hZp ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
          (fun p hp => by
            dsimp only; rw [hkeq p]
            have hp' : hval (left (ieval ka p)) ≤ hval (r (ieval u (ieval v p))) ∧
                |ZSeg.val (right (ieval ka p))| ≤ hnatToInt (hval (left (ieval ka p))) * R := (hpc p).mp hp
            rw [ite_eq_left hp'])
          (fun p hp => by
            dsimp only; rw [hkeq p]
            have hp' : ¬ (hval (left (ieval ka p)) ≤ hval (r (ieval u (ieval v p))) ∧
                |ZSeg.val (right (ieval ka p))| ≤ hnatToInt (hval (left (ieval ka p))) * R) := mt (hpc p).mpr hp
            rw [ite_eq_right hp'])
      · exact C.zoneSpace.empty hneP _
  · apply legalFam_preimage_fixed (projF S)
    intro Q u
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (Edge S)) (fun _ => smEdge S)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hneP : Nonempty P
      · obtain ⟨p0⟩ := hneP
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have hvu : IsInternal (A := P.obj) (fun p => ieval u (ieval v p)) := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
        have hrp : IsInternal (A := P.obj) (fun p => r (ieval u (ieval v p))) := internalComp hr hvu
        obtain ⟨pa, hpa⟩ := internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
          (internalComp (hval_internal (N + 1)) hrp)
        obtain ⟨pb, hpb⟩ := internal_int_abs_le
          (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_right ⟨ka, rfl⟩)))
          (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a * b)
            (internalComp hnatToInt_internal (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩)))
            (internalConst P.obj (B := fixed ℤ) R))
        obtain ⟨pc, hpc⟩ := internal_and_pred ⟨pa, hpa⟩ ⟨pb, hpb⟩
        have hEp : LegalFam (fun p : P.obj => (S.E (left (ieval ka p)) (right (right (ieval ka p)))).zone) := by
          intro P2 u2
          have hk2 : IsInternal (A := P2.obj) (fun q => left (ieval ka (ieval u2 q))) :=
            internalComp in_left (internalComp ⟨ka, rfl⟩ ⟨u2, rfl⟩)
          have hv2 : IsInternal (A := P2.obj) (B := fixed ℤ) (fun q => ZSeg.val (right (right (ieval ka (ieval u2 q))))) :=
            internalComp CutSeq.zsegVal_internal (internalComp in_right (internalComp in_right (internalComp ⟨ka, rfl⟩ ⟨u2, rfl⟩)))
          have hnv2 : IsInternal (A := P2.obj) (B := fixed ℤ) (fun q => -ZSeg.val (right (right (ieval ka (ieval u2 q))))) :=
            ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b) (internalConst P2.obj (B := fixed ℤ) 0) hv2 |>
              fun ⟨w, hw⟩ => ⟨w, funext fun q => (zero_sub _).symm.trans (congrFun hw q)⟩
          have hA1 := S.legalA P2 _ _ hk2 hv2
          have hA2 := S.legalA' P2 _ _ hk2 hnv2
          have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
            (κ.allWire.legal_all _ P2) (κ.allWire.legal_all _ P2) hA1 hA2
          have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P2) (κ.allWire.legal_all _ P2) hp ((κ.allArr _ _).legal_all _ P2)
          exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P2) (κ.allWire.legal_all _ P2) hc ((κ.allArr _ _).legal_all _ P2)
        have hZE := (legalFam_inf_sub (legalFam_comp hZ hvu) hEp) P (iid P.obj)
        have hZE' : C.zoneSpace.plot (I := P) (fun p => Law.code (Z (ieval u (ieval v p)) ⊓ S.E (left (ieval ka p)) (right (right (ieval ka p)))).zone) := by
          convert hZE using 1; funext p; simp [idEval]
        exact C.zoneSpace.patch pc hZE' ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
          (fun p hp => by
            dsimp only; rw [hkeq p]
            have hp' : hval (left (ieval ka p)) < hval (r (ieval u (ieval v p))) ∧
                |ZSeg.val (left (right (ieval ka p)))| ≤ hnatToInt (hval (left (ieval ka p))) * R := (hpc p).mp hp
            rw [ite_eq_left hp'])
          (fun p hp => by
            dsimp only; rw [hkeq p]
            have hp' : ¬ (hval (left (ieval ka p)) < hval (r (ieval u (ieval v p))) ∧
                |ZSeg.val (left (right (ieval ka p)))| ≤ hnatToInt (hval (left (ieval ka p))) * R) := mt (hpc p).mpr hp
            rw [ite_eq_right hp'])
      · exact C.zoneSpace.empty hneP _
  · exact legalFam_const_sub (eq1Sub S)
  · apply legalFam_preimage_fixed (outEqWire S).hom
    intro Q u
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (KM S)) (fun _ => smKM S)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hneP : Nonempty P
      · obtain ⟨p0⟩ := hneP
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have hrp : IsInternal (A := P.obj) (fun p => r (ieval u (ieval v p))) :=
          internalComp hr (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
        obtain ⟨pa, hpa⟩ := internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
          (internalComp (hval_internal (N + 1)) hrp)
        exact C.zoneSpace.patch pa ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P)
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hpa p).mp hp)])
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (mt (hpa p).mpr hp)])
      · exact C.zoneSpace.empty hneP _
  · apply legalFam_preimage_fixed (inEqWire S).hom
    intro Q u
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (KM S)) (fun _ => smKM S)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hneP : Nonempty P
      · obtain ⟨p0⟩ := hneP
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have hrp : IsInternal (A := P.obj) (fun p => r (ieval u (ieval v p))) :=
          internalComp hr (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
        obtain ⟨pa, hpa⟩ := internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
          (internalComp (hval_internal (N + 1)) hrp)
        exact C.zoneSpace.patch pa ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P)
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hpa p).mp hp)])
          (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (mt (hpa p).mpr hp)])
      · exact C.zoneSpace.empty hneP _

theorem legal_GtrZ
    (Z : V.Sub) : LegalFam (fun r : Tset S => (GtrZ S Z r).zone) :=
  legal_GtrZ_param S (legalFam_const_sub Z) (internalId (Tset S))

theorem legal_Rtr
    (r : Tset S) : LegalFam (fun m : Mset S => (Rtr S r m).zone) := by
  intro Q u
  obtain ⟨w, hw⟩ := zip_internal (internalConst Q.obj r) ⟨u, rfl⟩
  have hcu : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (zip r (ieval u q))).op) :=
    EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
        (row_const V.wire) (boxedU_of_internal ⟨w, hw⟩))
      ((κ.allArr _ _).legal_all (projUWire S).op Q)
  have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => V.wire)
    (fun _ => (Gtr S r).zone) (fun q => (coordUWire S (zip r (ieval u q))).op)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all (Gtr S r).zone Q) hcu
  have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all V.den Q)
  have hsum := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
  convert hsum using 1; funext q; congr 1
  exact Hom.wireMap_image_zone (coordUWire S (zip r (ieval u q))) (Gtr S r)

theorem legal_Rtr_pair : LegalFam (fun rm : ProdObj (Tset S) (Mset S) => (Rtr S (left rm) (right rm)).zone) := by
  intro Q u
  have hG : C.zoneSpace.plot (I := Q) (fun q => Law.code (Gtr S (left (ieval u q))).zone) :=
    (legal_GtrZ_param S (legalFam_const_sub (I := ProdObj (Tset S) (Mset S)) ⊤) in_left) Q u
  have hcu : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (ieval u q)).op) :=
    EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
        (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩))
      ((κ.allArr _ _).legal_all (projUWire S).op Q)
  have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => V.wire)
    (fun q => (Gtr S (left (ieval u q))).zone) (fun q => (coordUWire S (ieval u q)).op)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hG hcu
  have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all V.den Q)
  have hsum := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
  convert hsum using 1; funext q; congr 1
  dsimp only [Rtr]
  rw [prod_eta (ieval u q)]
  exact Hom.wireMap_image_zone (coordUWire S (ieval u q)) (Gtr S (left (ieval u q)))

end GraphDef

end DpConstruct

namespace DpCore.CutSeq
open DpConstruct
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

theorem legal_GtrZ (Z : V.Sub) : LegalFam (fun r : Tset S => (GtrZ S Z r).zone) :=
  DpConstruct.legal_GtrZ S Z

theorem legal_Rtr (r : Tset S) : LegalFam (fun m : Mset S => (Rtr S r m).zone) :=
  DpConstruct.legal_Rtr S r

theorem legal_E_ge (r : Kset S) (w : Vset S) :
    LegalFam (fun v : Vset S => (if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥).zone) := by
  convert legalFam_ite_sub (internal_int_le (internalConst (Vset S) (B := fixed ℤ) (ZSeg.val w)) CutSeq.zsegVal_internal)
    (S.legal_E r) (legalFam_const_sub ⊥)

theorem legal_GtrZ_E_ge (r : Kset S) (w : Vset S) :
    LegalFam (fun v : Vset S => (if ZSeg.val w ≤ ZSeg.val v then GtrZ S (S.E r v) (hFinCast r) else ⊥).zone) := by
  convert legalFam_ite_sub (internal_int_le (internalConst (Vset S) (B := fixed ℤ) (ZSeg.val w)) CutSeq.zsegVal_internal)
    (legal_GtrZ_param S (S.legal_E r) (internalConst (Vset S) (hFinCast r))) (legalFam_const_sub ⊥)

theorem legal_projX_GtrZ_E (r : Kset S) :
    LegalFam (fun w : Vset S => ((projX S).image (GtrZ S (S.E r w) (hFinCast r))).zone) :=
  legalFam_image_fixed (projX S) (legal_GtrZ_param S (S.legal_E r) (internalConst (Vset S) (hFinCast r)))

theorem legal_projX_GtrZ_E_ge (r : Kset S) (w : Vset S) :
    LegalFam (fun v : Vset S => (if ZSeg.val w ≤ ZSeg.val v
      then (projX S).image (GtrZ S (S.E r v) (hFinCast r)) else ⊥).zone) := by
  convert legalFam_ite_sub (internal_int_le (internalConst (Vset S) (B := fixed ℤ) (ZSeg.val w)) CutSeq.zsegVal_internal)
    (S.legal_projX_GtrZ_E r) (legalFam_const_sub ⊥)

theorem leak_E_GtrZ_approx (r : Kset S) :
    ∃ u, Approx (I := Vset S) (fun w => subLeak (S.E r w) ((projX S).image (GtrZ S (S.E r w) (hFinCast r)))) u :=
  approx_subLeak_of_legal (small_testable S.smV) (S.legal_E r) (S.legal_projX_GtrZ_E r)

theorem leak_E_ge_approx (r : Kset S) (w : Vset S) :
    ∃ u, Approx (I := Vset S) (fun v =>
      subLeak (if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥)
              (if ZSeg.val w ≤ ZSeg.val v then (projX S).image (GtrZ S (S.E r v) (hFinCast r)) else ⊥)) u :=
  approx_subLeak_of_legal (small_testable S.smV) (S.legal_E_ge r w) (S.legal_projX_GtrZ_E_ge r w)

end DpCore.CutSeq

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
