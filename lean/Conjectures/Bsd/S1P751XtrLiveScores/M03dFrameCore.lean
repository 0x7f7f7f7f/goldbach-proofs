import Conjectures.Bsd.S1P751XtrLiveScores.M03cFlagCombine

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Frames, Codes, Joint Rectangle Apartment, Supermodular lifts, Pairings,
   and CAT(0) Flag metric theory for HXSysGlobal.Obj.Flag. -/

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
open SubOps HomOps PiOps SectorOps FlagCombine
open scoped Classical

namespace FrameMetric

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem abs_germ (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem truth_germ (j : Stage) (f : Sample → Prop) :
    Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
  unfold Truth
  have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔
      germ j f = germ j (fun _ => True) := by
    rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
    refine ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
      fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
  rw [h1, germ_eq]
  exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩

private theorem approx_sub {G : Scale} {I : Obj.{0}} {f g : I → G.R} {a b : Arr I (fixed ℝ)}
    (ha : Approx f a) (hb : Approx g b) :
    ∃ w : Arr I (fixed ℝ), Approx (fun i => f i - g i) w := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((f i).val - (g i).val))
  have hwi : (ieval w i : Hy ℝ) = (ieval a i : Hy ℝ) - (ieval b i : Hy ℝ) := (congrFun hw i).symm
  rw [hwi, show (ieval a i : Hy ℝ) - ieval b i - ((f i).val - (g i).val) =
    (ieval a i - (f i).val) + -(ieval b i - (g i).val) by ring]
  exact tiny_add (ha i) (tiny_neg (hb i))

private theorem hnatToReal_pow (x : Hy ℕ) (n : ℕ) : hnatToReal (x ^ n) = (hnatToReal x) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Hy ℕ) = germ Stage.first (fun _ => 1) from (germ_const _ _).symm,
      hnatToReal, hyMap_germ]
    exact germ_const Stage.first (1 : ℝ)
  | succ k ih =>
    rw [pow_succ, pow_succ, real_mul_nat, ih]

theorem testable_prod {I J : Obj.{0}} (tI : Testable I) (tJ : Testable J) :
    Testable (ProdObj I J) := by
  let _ : HFinite I := ⟨tI.1⟩
  let _ : HFinite J := ⟨tJ.1⟩
  obtain ⟨n1, h1⟩ := tI.2
  obtain ⟨n2, h2⟩ := tJ.2
  refine ⟨(finite_prod (I := I) (J := J)).out, n1 + n2, ?_⟩
  rw [underN, card_prod]
  rw [underN] at h1 h2
  have h0J : (0 : Hy ℝ) ≤ hnatToReal (hcard J) := by
    obtain ⟨j, fn, hfn⟩ := hy_single_germ (hcard J)
    rw [← hfn, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have h0H : (0 : Hy ℝ) ≤ W1.horizonH := by
    obtain ⟨j, fh, hfh⟩ := hy_single_germ W1.horizonN
    change (0 : Hy ℝ) ≤ hnatToReal W1.horizonN
    rw [← hfh, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hr1 : hnatToReal (hcard I) ≤ W1.horizonH ^ n1 := by
    change hnatToReal (hcard I) ≤ (hnatToReal W1.horizonN) ^ n1
    rw [← hnatToReal_pow]; exact real_le_iff.mpr h1
  have hr2 : hnatToReal (hcard J) ≤ W1.horizonH ^ n2 := by
    change hnatToReal (hcard J) ≤ (hnatToReal W1.horizonN) ^ n2
    rw [← hnatToReal_pow]; exact real_le_iff.mpr h2
  apply real_le_iff.mp
  rw [real_mul_nat, hnatToReal_pow, show hnatToReal W1.horizonN = W1.horizonH from rfl, pow_add]
  exact mul_le_mul hr1 hr2 h0J (pow_nonneg h0H n1)

theorem testable_zseg_ticks {G : Scale} {b : Hy ℝ} (mb : G.Mod b) (hnn : 0 ≤ b) :
    Testable (ZSeg (hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh))
      (hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh))) := by
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  refine ⟨(finite_fin _).out, 3, ?_⟩
  rw [underN]
  have hlt : b < W1.horizonH := (le_abs_self b).trans_lt (ErXtrClean.XTR.Lab.mod_horizon mb)
  have hmod10 : G.Mod (10 : Hy ℝ) := by
    have h2 : G.Mod ((1 : Hy ℝ) + 1) := mod_add (mod_one G) (mod_one G)
    have h4 : G.Mod (((1 : Hy ℝ) + 1) + ((1 : Hy ℝ) + 1)) := mod_add h2 h2
    have h8 : G.Mod ((((1 : Hy ℝ) + 1) + ((1 : Hy ℝ) + 1)) + (((1 : Hy ℝ) + 1) + ((1 : Hy ℝ) + 1))) :=
      mod_add h4 h4
    have h10 := mod_add h8 h2
    convert h10 using 1; norm_num
  have h10 : (10 : Hy ℝ) < W1.horizonH :=
    (by norm_num : (10 : Hy ℝ) ≤ |(10 : Hy ℝ)|).trans_lt (ErXtrClean.XTR.Lab.mod_horizon hmod10)
  have hcard_le : hnatToReal (hcard (ZSeg atick btick)) ≤ W1.horizonH ^ 3 := by
    rw [card_fin]
    obtain ⟨j, fb, fh, hb_eq, hh_eq⟩ := hy_pair_germ b W1.horizonH
    have he_eq : Mesh.mesh = germ j (fun k => (fh k)⁻¹) := by
      rw [Mesh.mesh, ← hh_eq]; exact hyMap_germ Inv.inv j fh
    have hbh : ∀ᶠ k in base j, 0 ≤ fb k ∧ fb k < fh k ∧ (10 : ℝ) < fh k := by
      have h1 : ∀ᶠ k in base j, 0 ≤ fb k := by
        rw [← hb_eq, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
        exact (hyPred₂_iff (· ≤ ·)).mp hnn
      have h2 : ∀ᶠ k in base j, fb k < fh k := by
        rw [← hb_eq, ← hh_eq] at hlt; exact (hyPred₂_iff (· < ·)).mp hlt
      have h3 : ∀ᶠ k in base j, (10 : ℝ) < fh k := by
        rw [← hh_eq, show (10 : Hy ℝ) = germ j (fun _ => 10) from (germ_const _ _).symm] at h10
        exact (hyPred₂_iff (· < ·)).mp h10
      exact h1.and (h2.and h3)
    have hza : atick = germ j (fun k => ⌊-(fb k) / (fh k)⁻¹⌋) := by
      simp only [atick, ← hb_eq, he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    have hzb : btick = germ j (fun k => ⌊fb k / (fh k)⁻¹⌋) := by
      simp only [btick, ← hb_eq, he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    have hlen : zsegLen atick btick = germ j (fun k => (⌊fb k / (fh k)⁻¹⌋ - ⌊-(fb k) / (fh k)⁻¹⌋ + 1).toNat) := by
      rw [zsegLen, hza, hzb, hyMap₂_germ]
    have hpow : W1.horizonH ^ 3 = germ j (fun k => fh k ^ 3) := by
      rw [← hh_eq, pow_three]
      change hyMap₂ (fun x y : ℝ => x * y) _ (hyMap₂ (fun x y : ℝ => x * y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x * y), hyMap₂_germ (fun x y : ℝ => x * y)]
      exact germ_eq.mpr (Eventually.of_forall fun k => by ring)
    rw [hlen, hnatToReal, hyMap_germ, hpow]
    refine (hyPred₂_iff (· ≤ ·)).mpr (hbh.mono fun k ⟨h0, hlt', h10'⟩ => ?_)
    have hpos : (0 : ℝ) < fh k := by linarith
    have hfl1 : (⌊fb k / (fh k)⁻¹⌋ : ℝ) ≤ fb k * fh k := by
      rw [div_inv_eq_mul]; exact Int.floor_le _
    have hfl2 : -(fb k * fh k) - 1 ≤ (⌊-(fb k) / (fh k)⁻¹⌋ : ℝ) := by
      rw [div_inv_eq_mul, neg_mul]; linarith [Int.lt_floor_add_one (-(fb k * fh k))]
    have hdiff : ((⌊fb k / (fh k)⁻¹⌋ - ⌊-(fb k) / (fh k)⁻¹⌋ + 1 : ℤ) : ℝ) ≤ 2 * (fb k * fh k) + 2 := by
      push_cast; linarith
    have hnonneg : (0 : ℤ) ≤ ⌊fb k / (fh k)⁻¹⌋ - ⌊-(fb k) / (fh k)⁻¹⌋ + 1 := by
      have : (⌊-(fb k) / (fh k)⁻¹⌋ : ℤ) ≤ ⌊fb k / (fh k)⁻¹⌋ := by
        apply Int.floor_mono; rw [div_inv_eq_mul, div_inv_eq_mul]; nlinarith
      omega
    have hcast : (((⌊fb k / (fh k)⁻¹⌋ - ⌊-(fb k) / (fh k)⁻¹⌋ + 1).toNat : ℕ) : ℝ) =
        ((⌊fb k / (fh k)⁻¹⌋ - ⌊-(fb k) / (fh k)⁻¹⌋ + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    have hprod : fb k * fh k ≤ fh k * fh k := mul_le_mul_of_nonneg_right hlt'.le hpos.le
    nlinarith
  have hpow3 : hnatToReal (W1.horizonN ^ 3) = W1.horizonH ^ 3 := by
    rw [pow_three, pow_three, real_mul_nat, real_mul_nat]; rfl
  exact real_le_iff.mp (hpow3.symm ▸ hcard_le)

/-! ## 1. `scaleRSpace` → `Approx` bridge and `hsum`–`Mesh.integral` Fubini -/

section SumIntegral
variable {G : Scale}

/-- A `scaleRSpace` plot over a `Probe P` yields an exact internal real representation (hence `Approx`). -/
theorem approx_of_scaleR_plot {P : Probe} {f : P → G.R}
    (hf : scaleRSpace.plot (I := P) (fun i => Law.code (f i))) :
    ∃ u : Arr P.obj (fixed ℝ), (∀ i, (ieval u i : Hy ℝ) = (f i).val) ∧ Approx f u := by
  obtain ⟨w, hw, heq⟩ := hf
  obtain ⟨u, hu⟩ := hw
  refine ⟨u, fun i => ?_, fun i => ?_⟩
  · have h1 := (heq i).2
    have h2 : ieval u i = w i := (congrFun hu i).symm
    rw [h2, ← h1]
  · have h1 := (heq i).2
    have h2 : ieval u i = w i := (congrFun hu i).symm
    rw [h2, ← h1]
    exact eqMod_refl _

theorem approx_of_legalFam_scaleR {I : Obj.{0}} (tI : Testable I) {f : I → G.R} (hf : LegalFam f) :
    ∃ u : Arr I (fixed ℝ), (∀ i, (ieval u i : Hy ℝ) = (f i).val) ∧ Approx f u := by
  let P : Probe := ⟨I, tI⟩
  have hp : scaleRSpace.plot (I := P) (fun i => Law.code (f i)) := by
    have h0 := hf P (iid I)
    convert h0 using 1
    funext i
    rw [idEval I i]
  exact approx_of_scaleR_plot hp

/-- Any `G.R`-valued function on `V.Sub` that sends legal families over `Testable` indices to `Approx` families. -/
def LegalSubVal {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} (h : V.Sub → G.R) : Prop :=
  ∀ {I : Obj.{0}} (_tI : Testable I) {u : I → V.Sub}, LegalFam (fun i => (u i).zone) →
    ∃ a : Arr I (fixed ℝ), Approx (fun i => h (u i)) a

theorem legalSubVal_dim {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} :
    LegalSubVal (V := V) (fun U => U.dim) := by
  intro I tI u hu
  let P : Probe := ⟨I, tI⟩
  have hU_p : C.zoneSpace.plot (I := P) (fun i => Law.code (u i).zone) := by
    have h0 := hu P (iid I)
    convert h0 using 1
    funext i
    rw [idEval I i]
  obtain ⟨a, ha⟩ := C.legal_length (P := P) (fun _ => V.wire) (fun i => (u i).zone)
    (κ.allWire.legal_all V.wire P) hU_p
  obtain ⟨b, hb⟩ := approx_const I (C.length V.den)
  exact approx_sub ha hb

theorem legalSubVal_inf_dim {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} (A : V.Sub) :
    LegalSubVal (V := V) (fun U => (A ⊓ U).dim) := by
  intro I tI u hu
  apply legalSubVal_dim tI (u := fun i => A ⊓ u i)
  intro Q r
  have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
    (fun _ => A.zone) (fun q => (u (ieval r q)).zone)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all _ Q) (hu Q r)
  have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
    ((κ.allArr _ _).legal_all _ Q)
  exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
    ((κ.allArr _ _).legal_all _ Q)

theorem legalSubVal_add {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {h1 h2 : V.Sub → G.R}
    (l1 : LegalSubVal h1) (l2 : LegalSubVal h2) : LegalSubVal (fun U => h1 U + h2 U) := by
  intro I tI u hu
  obtain ⟨a1, ha1⟩ := l1 tI hu
  obtain ⟨a2, ha2⟩ := l2 tI hu
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨a1, rfl⟩ ⟨a2, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((h1 (u i)).val + (h2 (u i)).val))
  have hwi : (ieval w i : Hy ℝ) = (ieval a1 i : Hy ℝ) + (ieval a2 i : Hy ℝ) := (congrFun hw i).symm
  rw [hwi, show (ieval a1 i : Hy ℝ) + ieval a2 i - ((h1 (u i)).val + (h2 (u i)).val) =
    (ieval a1 i - (h1 (u i)).val) + (ieval a2 i - (h2 (u i)).val) by ring]
  exact tiny_add (ha1 i) (ha2 i)

theorem legalSubVal_neg {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {h : V.Sub → G.R}
    (l : LegalSubVal h) : LegalSubVal (fun U => -h U) := by
  intro I tI u hu
  obtain ⟨a, ha⟩ := l tI hu
  obtain ⟨b, hb⟩ := approx_const I (0 : G.R)
  obtain ⟨w, hw⟩ := approx_sub hb ha
  exact ⟨w, fun i => by simpa only [zero_sub] using hw i⟩

theorem legalSubVal_sub {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {h1 h2 : V.Sub → G.R}
    (l1 : LegalSubVal h1) (l2 : LegalSubVal h2) : LegalSubVal (fun U => h1 U - h2 U) := by
  intro I tI u hu
  obtain ⟨a1, ha1⟩ := l1 tI hu
  obtain ⟨a2, ha2⟩ := l2 tI hu
  exact approx_sub ha1 ha2

/-- Any `LegalSubVal` applied to a legal family of cuts (minus `zeroCut`) is `Mesh.Represents` on `[-b, b]`. -/
theorem mesh_represents_of_legalSubVal {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    {X : Hy ℝ → V.Sub} (lX : LegalFam (fun t : fixed ℝ => (X t).zone))
    {g : V.Sub → G.R} (lg : LegalSubVal g) {b : Hy ℝ} (mb : G.Mod b) (hnn : 0 ≤ b) :
    ∃ u : Arr (fixed ℝ) (fixed ℝ),
      Mesh.Represents b (fun t => g (X t) - g (R12EngineLift.Flag.zeroCut V t)) u := by
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  let T : Obj.{0} := ZSeg atick btick
  have tT : Testable T := testable_zseg_ticks mb hnn
  have hle : atick ≤ btick := by
    obtain ⟨j, fb, fe, hb_eq, he_eq⟩ := hy_pair_germ b Mesh.mesh
    have h0 : ∀ᶠ k in base j, 0 ≤ fb k ∧ 0 < fe k := by
      have h1 : ∀ᶠ k in base j, 0 ≤ fb k := by
        rw [← hb_eq, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
        exact (hyPred₂_iff (· ≤ ·)).mp hnn
      have h2 : ∀ᶠ k in base j, 0 < fe k := by
        have hmp := mesh_pos
        rw [← he_eq, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hmp
        exact (hyPred₂_iff (· < ·)).mp hmp
      exact h1.and h2
    have ha : atick = germ j (fun k => ⌊-(fb k) / fe k⌋) := by
      simp only [atick, ← hb_eq, ← he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    have hb : btick = germ j (fun k => ⌊fb k / fe k⌋) := by
      simp only [btick, ← hb_eq, ← he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [ha, hb]
    exact (hyPred₂_iff (· ≤ ·)).mpr (h0.mono fun k ⟨h1, h2⟩ =>
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h2.le))
  have htick_int : IsInternal (A := T) (B := fixed ℝ) (fun i : T => Mesh.tick (ZSeg.val i)) := by
    obtain ⟨j1, fa, fb, ha, hb⟩ := hy_pair_germ atick btick
    obtain ⟨r, es, hes⟩ := exists_pay ((tok_payload (I := fixed ℝ) Mesh.mesh).trans (fixedTok ℝ j1))
    have hfa : atick = germ r.stage (fun k => fa (r k)) := reindexGerm ha.symm r
    have hfb : btick = germ r.stage (fun k => fb (r k)) := reindexGerm hb.symm r
    have hfe : Mesh.mesh = germ r.stage es := fixedPay (x := (Mesh.mesh : fixed ℝ)) hes.symm
    have hlen : zsegLen atick btick = germ r.stage (fun k => (fb (r k) - fa (r k) + 1).toNat) := by
      rw [hfa, hfb, zsegLen, hyMap₂_germ]
    let f_arr : Arr T (fixed ℝ) := pack (arrTok (fin_token hlen) (fixedTok ℝ r.stage))
      (fun k (x : Fin ((fb (r k) - fa (r k) + 1).toNat)) => ((fa (r k) + (x.val : ℤ) : ℤ) : ℝ) * es k)
    have hf_pay : payload f_arr = pay r.stage
        (fun k (x : Fin ((fb (r k) - fa (r k) + 1).toNat)) => ((fa (r k) + (x.val : ℤ) : ℤ) : ℝ) * es k) :=
      payPack _ _
    refine ⟨f_arr, funext fun i => ?_⟩
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
    have hval' := valPay (reindexNat hlen q) hxs.symm
    have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hf_pay q) hxs.symm)
    rw [hev, Mesh.tick, ZSeg.val, hval', hnatToInt, hyMap_germ, reindexGerm hfa q, reindexGerm hfe q]
    change hyMap₂ (fun x y : ℝ => x * y) (hyMap (fun z : ℤ => (z : ℝ))
      (hyMap₂ (fun x y : ℤ => x + y) _ _)) _ = _
    rw [hyMap₂_germ (fun x y : ℤ => x + y), hyMap_germ, hyMap₂_germ (fun x y : ℝ => x * y)]
  have lXT : LegalFam (fun i : T => (X (Mesh.tick (ZSeg.val i))).zone) := fun Q r => by
    obtain ⟨v, hv⟩ := internalComp htick_int ⟨r, rfl⟩
    have h1 := lX Q v
    convert h1 using 1; funext q; exact congrArg (fun x => Law.code (X x).zone) (congrFun hv q)
  have lZT : LegalFam (fun i : T => (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val i))).zone) := fun Q r => by
    obtain ⟨v, hv⟩ := internalComp htick_int ⟨r, rfl⟩
    have h1 := ErXtrClean.legal_iff.mp (flagZero V).legal Q v
    convert h1 using 1; funext q
    exact congrArg (fun x => Law.code (R12EngineLift.Flag.zeroCut V x).zone) (congrFun hv q)
  obtain ⟨u1, hu1⟩ := lg tT lXT
  obtain ⟨u2, hu2⟩ := lg tT lZT
  obtain ⟨u0, hu0⟩ := approx_sub hu1 hu2
  -- Lift `u0 : Arr T (fixed ℝ)` to `u : Arr (fixed ℝ) (fixed ℝ)` by snapping `t ↦ ⌊t / e + 1/2⌋`!
  obtain ⟨j1, fa, fb, ha, hb⟩ := hy_pair_germ atick btick
  obtain ⟨r1, es, hes⟩ := exists_pay ((tok_payload (I := fixed ℝ) Mesh.mesh).trans (fixedTok ℝ j1))
  have hfa1 : atick = germ r1.stage (fun k => fa (r1 k)) := reindexGerm ha.symm r1
  have hfb1 : btick = germ r1.stage (fun k => fb (r1 k)) := reindexGerm hb.symm r1
  have hfe1 : Mesh.mesh = germ r1.stage es := fixedPay (x := (Mesh.mesh : fixed ℝ)) hes.symm
  have hle1 : ∀ᶠ k in base r1.stage, fa (r1 k) ≤ fb (r1 k) := by
    rw [hfa1, hfb1] at hle; exact (hyPred₂_iff (· ≤ ·)).mp hle
  have hlen1 : zsegLen atick btick = germ r1.stage (fun k => max (fb (r1 k) - fa (r1 k) + 1).toNat 1) := by
    rw [hfa1, hfb1, zsegLen, hyMap₂_germ]
    exact germ_eq.mpr (hle1.mono fun k hk => by
      have hpos : 1 ≤ (fb (r1 k) - fa (r1 k) + 1).toNat := by omega
      exact (Nat.max_eq_left hpos).symm)
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u0).trans (arrTok (fin_token hlen1) (fixedTok ℝ r1.stage)))
  let j := r2.stage
  let faj := fun k => fa (r1 (r2 k))
  let fbj := fun k => fb (r1 (r2 k))
  let esj := fun k => es (r2 k)
  let hlenj : zsegLen atick btick = germ j (fun k => max (fbj k - faj k + 1).toNat 1) :=
    reindexNat hlen1 r2
  let liftFn : ∀ k, ℝ → ℝ := fun k t =>
    let idx := ⌊t / esj k + 1 / 2⌋
    if h : faj k ≤ idx ∧ idx ≤ fbj k then
      us k ⟨(idx - faj k).toNat, Nat.lt_of_lt_of_le
        ((Int.toNat_lt_toNat (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega)).mpr
          (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega))
        (Nat.le_max_left _ _)⟩
    else 0
  let u : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ j) (fixedTok ℝ j)) liftFn
  have hu_pay : payload u = pay j liftFn := payPack _ _
  refine ⟨u, fun i hlo hhi => ?_⟩
  have hi_lo : atick ≤ i := by
    have hlt : -b / Mesh.mesh < hyMap (fun n : ℤ => (n : ℝ)) i := by
      rw [div_lt_iff₀ mesh_pos]; exact hlo
    obtain ⟨q, fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) i).trans (fixedTok ℤ j))
    have hi_eq : i = germ q.stage fi := fixedPay (x := (i : fixed ℤ)) hfi.symm
    obtain ⟨q', bs, hbs⟩ := exists_pay ((tok_payload (I := fixed ℝ) b).trans (fixedTok ℝ q.stage))
    have hb_q' : b = germ q'.stage bs := fixedPay (x := (b : fixed ℝ)) hbs.symm
    have he_q' : Mesh.mesh = germ q'.stage (fun k => esj (q (q' k))) :=
      reindexGerm (reindexGerm hfe1 r2) (q.comp q')
    have hi_q' : i = germ q'.stage (fun k => fi (q' k)) := reindexGerm hi_eq q'
    have hat : atick = germ q'.stage (fun k => ⌊-(bs k) / esj (q (q' k))⌋) := by
      simp only [atick, hb_q', he_q']
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [hb_q', he_q', hi_q'] at hlt
    change hyPred₂ (· < ·) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) (hyMap _ _) at hlt
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ] at hlt
    have hlt' := (hyPred₂_iff (· < ·)).mp hlt
    rw [hat, hi_q']
    exact (hyPred₂_iff (· ≤ ·)).mpr (hlt'.mono fun k hk =>
      Int.cast_le.mp ((Int.floor_le _).trans (le_of_lt hk)))
  have hi_hi : i ≤ btick := by
    have hle' : hyMap (fun n : ℤ => (n : ℝ)) i ≤ b / Mesh.mesh := by
      rw [le_div_iff₀ mesh_pos]; exact hhi
    obtain ⟨q, fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) i).trans (fixedTok ℤ j))
    have hi_eq : i = germ q.stage fi := fixedPay (x := (i : fixed ℤ)) hfi.symm
    obtain ⟨q', bs, hbs⟩ := exists_pay ((tok_payload (I := fixed ℝ) b).trans (fixedTok ℝ q.stage))
    have hb_q' : b = germ q'.stage bs := fixedPay (x := (b : fixed ℝ)) hbs.symm
    have he_q' : Mesh.mesh = germ q'.stage (fun k => esj (q (q' k))) :=
      reindexGerm (reindexGerm hfe1 r2) (q.comp q')
    have hi_q' : i = germ q'.stage (fun k => fi (q' k)) := reindexGerm hi_eq q'
    have hbt : btick = germ q'.stage (fun k => ⌊bs k / esj (q (q' k))⌋) := by
      simp only [btick, hb_q', he_q']
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [hb_q', he_q', hi_q'] at hle'
    change hyPred₂ (· ≤ ·) (hyMap _ _) (hyMap₂ (fun x y : ℝ => x / y) _ _) at hle'
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y)] at hle'
    have hle'' := (hyPred₂_iff (· ≤ ·)).mp hle'
    rw [hbt, hi_q']
    exact (hyPred₂_iff (· ≤ ·)).mpr (hle''.mono fun k hk => Int.le_floor.mpr hk)
  -- Construct the element `ti : T` with `ZSeg.val ti = i`!
  obtain ⟨q, fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) i).trans (fixedTok ℤ j))
  have hi_eq : i = germ q.stage fi := fixedPay (x := (i : fixed ℤ)) hfi.symm
  have hfa_q : atick = germ q.stage (fun k => faj (q k)) := reindexGerm (reindexGerm hfa1 r2) q
  have hfb_q : btick = germ q.stage (fun k => fbj (q k)) := reindexGerm (reindexGerm hfb1 r2) q
  have hfe_q : Mesh.mesh = germ q.stage (fun k => esj (q k)) := reindexGerm (reindexGerm hfe1 r2) q
  have hlo_q : ∀ᶠ k in base q.stage, faj (q k) ≤ fi k := by
    rw [hfa_q, hi_eq] at hi_lo; exact (hyPred₂_iff (· ≤ ·)).mp hi_lo
  have hhi_q : ∀ᶠ k in base q.stage, fi k ≤ fbj (q k) := by
    rw [hfb_q, hi_eq] at hi_hi; exact (hyPred₂_iff (· ≤ ·)).mp hi_hi
  have hpos_q : ∀ᶠ k in base q.stage, 0 < esj (q k) := by
    have hmp := mesh_pos
    rw [hfe_q, show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm] at hmp
    exact (hyPred₂_iff (· < ·)).mp hmp
  have hlen_q : zsegLen atick btick = germ q.stage (fun k => max (fbj (q k) - faj (q k) + 1).toNat 1) :=
    reindexNat hlenj q
  let tIdx : ∀ k, Fin (max (fbj (q k) - faj (q k) + 1).toNat 1) := fun k =>
    if h : faj (q k) ≤ fi k ∧ fi k ≤ fbj (q k) then
      ⟨(fi k - faj (q k)).toNat, Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)⟩
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  let ti : T := pack (fin_token hlen_q) tIdx
  have hti_pay : payload ti = pay q.stage tIdx := payPack _ _
  have hval_ti : ZSeg.val ti = i := by
    have hv := valPay hlen_q hti_pay
    unfold ZSeg.val
    rw [hv, hnatToInt, hyMap_germ, hfa_q, hi_eq]
    change hyMap₂ (fun x y : ℤ => x + y) _ _ = _
    rw [hyMap₂_germ (fun x y : ℤ => x + y)]
    apply germ_eq.mpr
    filter_upwards [hlo_q, hhi_q] with k h1 h2
    dsimp only [tIdx]; rw [dite_eq_left ⟨h1, h2⟩]; dsimp only; omega
  have hev_u0 : (ieval u0 ti : Hy ℝ) = germ q.stage (fun k => us (q k) (tIdx k)) :=
    fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hti_pay)
  have htick_eq : Mesh.tick i = germ q.stage (fun k => (fi k : ℝ) * esj (q k)) := by
    rw [Mesh.tick, hi_eq, hfe_q]
    change hyMap₂ (fun x y : ℝ => x * y) (hyMap (fun z : ℤ => (z : ℝ)) _) _ = _
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x * y)]
  obtain ⟨q', ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ q.stage))
  have hts_eq : ∀ᶠ k in base q'.stage, ts k = (fi (q' k) : ℝ) * esj (q (q' k)) := by
    have h1 : germ q'.stage ts = germ q'.stage (fun k => (fi (q' k) : ℝ) * esj (q (q' k))) :=
      (fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm).symm.trans (reindexGerm htick_eq q')
    exact germ_eq.mp h1
  have hev_u : (ieval u (Mesh.tick i) : Hy ℝ) = germ q'.stage (fun k => liftFn (q (q' k)) (ts k)) :=
    fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt (payAt hu_pay q) q') hts.symm)
  have heq : ieval u (Mesh.tick i) = ieval u0 ti := by
    rw [hev_u, reindexGerm hev_u0 q']
    apply germ_eq.mpr
    have hlo' : ∀ᶠ k in base q'.stage, faj (q (q' k)) ≤ fi (q' k) := by
      have := hi_lo
      rw [reindexGerm hfa_q q', reindexGerm hi_eq q'] at this
      exact (hyPred₂_iff (· ≤ ·)).mp this
    have hhi' : ∀ᶠ k in base q'.stage, fi (q' k) ≤ fbj (q (q' k)) := by
      have := hi_hi
      rw [reindexGerm hfb_q q', reindexGerm hi_eq q'] at this
      exact (hyPred₂_iff (· ≤ ·)).mp this
    have hpos' : ∀ᶠ k in base q'.stage, 0 < esj (q (q' k)) := by
      have hmp := mesh_pos
      rw [reindexGerm hfe_q q', show (0 : Hy ℝ) = germ q'.stage (fun _ => 0) from (germ_const _ _).symm] at hmp
      exact (hyPred₂_iff (· < ·)).mp hmp
    filter_upwards [hts_eq, hlo', hhi', hpos'] with k htk h1 h2 hpos
    rw [htk]
    dsimp only [liftFn, tIdx]
    have hdiv : (fi (q' k) : ℝ) * esj (q (q' k)) / esj (q (q' k)) + 1 / 2 = (fi (q' k) : ℝ) + 1 / 2 := by
      rw [mul_div_cancel_right₀ _ hpos.ne']
    have hfl : ⌊(fi (q' k) : ℝ) * esj (q (q' k)) / esj (q (q' k)) + 1 / 2⌋ = fi (q' k) := by
      rw [hdiv]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hcond : faj (q (q' k)) ≤ ⌊(fi (q' k) : ℝ) * esj (q (q' k)) / esj (q (q' k)) + 1 / 2⌋ ∧
        ⌊(fi (q' k) : ℝ) * esj (q (q' k)) / esj (q (q' k)) + 1 / 2⌋ ≤ fbj (q (q' k)) := by
      rw [hfl]; exact ⟨h1, h2⟩
    rw [dite_eq_left hcond, dite_eq_left ⟨h1, h2⟩]
    congr 1
    exact Fin.ext (by simp only [hfl])
  rw [heq, ← hval_ti]
  exact hu0 ti

set_option maxHeartbeats 800000 in
/-- Fubini between a small `hsum` and `Mesh.integral` for staircase functions. -/
theorem hsum_stair_integral {I : Obj.{0}} (sm : G.Small I)
    {x : I → Hy ℝ} (hx : IsInternal (A := I) (B := fixed ℝ) x) (mx : ∀ i, G.Mod (x i))
    {w : I → G.R} (hw : ∃ u : Arr I (fixed ℝ), Approx w u)
    {b : Hy ℝ} (mb : G.Mod b) (hnn : 0 ≤ b) (hb : ∀ i, |x i| ≤ b) :
    hsum (I := I) (fun i => res G (x i) * w i) =
      Mesh.integral (fun t => hsum (I := I) (fun i =>
        (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0))) := by
  let _ : HFinite I := ⟨sm.1⟩
  by_cases hne : Nonempty I
  · obtain ⟨ux, hux⟩ := hx
    obtain ⟨uw, huw⟩ := hw
    obtain ⟨j0, α, hI⟩ := obj_single_tok I
    obtain ⟨r1, xs, hxs⟩ := exists_pay ((tok_payload ux).trans (arrTok hI (fixedTok ℝ j0)))
    obtain ⟨r2, ws, hws⟩ := exists_pay ((tok_payload uw).trans (arrTok (atStage hI r1) (fixedTok ℝ r1.stage)))
    have ⟨r3, es, bs, hes, hbs⟩ :
        ∃ (r3 : Reidx r2.stage) (es bs : Sample → ℝ), Mesh.mesh = germ r3.stage es ∧ b = germ r3.stage bs := by
      obtain ⟨j1, es0, bs0, he0, hb0⟩ := hy_pair_germ Mesh.mesh b
      let q1 := Reidx.grow (Stage.le_joint_left r2.stage j1)
      let q2 := Reidx.grow (Stage.le_joint_right r2.stage j1)
      exact ⟨q1, fun k => es0 (q2 k), fun k => bs0 (q2 k), reindexGerm he0.symm q2, reindexGerm hb0.symm q2⟩
    obtain ⟨i_def⟩ := hne
    obtain ⟨r4, id_s, _⟩ := exists_pay ((tok_payload i_def).trans (atStage (atStage (atStage hI r1) r2) r3))
    let j := r4.stage
    let hIj := atStage (atStage (atStage (atStage hI r1) r2) r3) r4
    let αj := fun k => α (r1 (r2 (r3 (r4 k))))
    let xsj := fun k => xs (r2 (r3 (r4 k)))
    let wsj := fun k => ws (r3 (r4 k))
    let esj := fun k => es (r4 k)
    let bsj := fun k => bs (r4 k)
    have hxsj : payload ux = pay j xsj := payAt (payAt (payAt hxs.symm r2) r3) r4
    have hwsj : payload uw = pay j wsj := payAt (payAt hws.symm r3) r4
    have hesj : Mesh.mesh = germ j esj := reindexGerm hes r4
    have hbsj : b = germ j bsj := reindexGerm hbs r4
    have hfin : ∀ᶠ k in base j, Finite (αj k) := (finiteAt hIj).mp sm.1
    let F : ∀ k, ℝ → ℝ := fun k t =>
      if h : Finite (αj k) then
        letI := Fintype.ofFinite (αj k)
        ∑ a : αj k, ((if t ≤ xsj k a then wsj k a else 0) - (if t ≤ 0 then wsj k a else 0))
      else 0
    let uT : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ j) (fixedTok ℝ j)) F
    have huT : payload uT = pay j F := payPack _ _
    let f : Hy ℝ → G.R := fun t => hsum (I := I) (fun i =>
      (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0))
    have hsupp : Mesh.Supported f b := by
      refine ⟨mb, fun t ht => ?_⟩
      have hzero : ∀ i : I, (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0) = 0 := by
        intro i
        have hxi := abs_le.mp (hb i)
        by_cases h1 : t ≤ -b
        · rw [ite_eq_left (h1.trans hxi.1), ite_eq_left (h1.trans (neg_nonpos.mpr hnn)), sub_self]
        · have h2 : b < t := by
            by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
          rw [ite_eq_right (not_le.mpr (hxi.2.trans_lt h2)), ite_eq_right (not_le.mpr (hnn.trans_lt h2)), sub_self]
      have hfun : (fun i : I => (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0)) = fun _ => 0 :=
        funext hzero
      dsimp only [f]
      rw [hfun, hsum_const sm 0, mul_zero]
    have hrepr : Mesh.Represents b f uT := by
      intro idx _ _
      let t := Mesh.tick idx
      obtain ⟨r, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
      have ht_eq : t = germ r.stage ts := fixedPay (x := (t : fixed ℝ)) hts.symm
      have hevT : (ieval uT t : Hy ℝ) = germ r.stage (fun k => F (r k) (ts k)) :=
        fixedPay (evalPay (fixedTok ℝ r.stage) (payAt huT r) hts.symm)
      let g_arr : Arr I (fixed ℝ) := pack (arrTok (atStage hIj r) (fixedTok ℝ r.stage))
        (fun k a => (if ts k ≤ xsj (r k) a then wsj (r k) a else 0) - (if ts k ≤ 0 then wsj (r k) a else 0))
      have hg_pay : payload g_arr = pay r.stage
          (fun k a => (if ts k ≤ xsj (r k) a then wsj (r k) a else 0) - (if ts k ≤ 0 then wsj (r k) a else 0)) :=
        payPack _ _
      have hg_app : Approx (fun i : I => (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0)) g_arr := by
        intro i
        obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hIj r))
        have he1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hg_pay q) his.symm)
        have hex : x i = germ q.stage (fun k => xsj (r (q k)) (is k)) := by
          rw [hux]; exact fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hxsj r) q) his.symm)
        have hew : (ieval uw i : Hy ℝ) = germ q.stage (fun k => wsj (r (q k)) (is k)) :=
          fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hwsj r) q) his.symm)
        have htq : t = germ q.stage (fun k => ts (q k)) := reindexGerm ht_eq q
        have h0q : (0 : Hy ℝ) = germ q.stage (fun _ => 0) := (germ_const _ _).symm
        have hpart1 : G.EqMod (germ q.stage (fun k => if ts (q k) ≤ xsj (r (q k)) (is k) then wsj (r (q k)) (is k) else 0))
            (if t ≤ x i then w i else 0).val := by
          by_cases htx : t ≤ x i
          · rw [ite_eq_left htx]
            have hle : ∀ᶠ k in base q.stage, ts (q k) ≤ xsj (r (q k)) (is k) := by
              rw [htq, hex] at htx; exact (hyPred₂_iff (· ≤ ·)).mp htx
            have heq : germ q.stage (fun k => if ts (q k) ≤ xsj (r (q k)) (is k) then wsj (r (q k)) (is k) else 0) =
                ieval uw i := by
              rw [hew]; exact germ_eq.mpr (hle.mono fun k hk => ite_eq_left hk)
            rw [heq]; exact huw i
          · rw [ite_eq_right htx]
            have hgt : ∀ᶠ k in base q.stage, ¬ (ts (q k) ≤ xsj (r (q k)) (is k)) := by
              have hlt : x i < t := lt_of_not_ge htx
              rw [htq, hex] at hlt; exact ((hyPred₂_iff (· < ·)).mp hlt).mono fun k hk => not_le.mpr hk
            have heq : germ q.stage (fun k => if ts (q k) ≤ xsj (r (q k)) (is k) then wsj (r (q k)) (is k) else 0) = 0 := by
              rw [h0q]; exact germ_eq.mpr (hgt.mono fun k hk => ite_eq_right hk)
            rw [heq]; exact eqMod_refl 0
        have hpart2 : G.EqMod (germ q.stage (fun k => if ts (q k) ≤ 0 then wsj (r (q k)) (is k) else 0))
            (if t ≤ 0 then w i else 0).val := by
          by_cases ht0 : t ≤ 0
          · rw [ite_eq_left ht0]
            have hle : ∀ᶠ k in base q.stage, ts (q k) ≤ 0 := by
              rw [htq, h0q] at ht0; exact (hyPred₂_iff (· ≤ ·)).mp ht0
            have heq : germ q.stage (fun k => if ts (q k) ≤ 0 then wsj (r (q k)) (is k) else 0) = ieval uw i := by
              rw [hew]; exact germ_eq.mpr (hle.mono fun k hk => ite_eq_left hk)
            rw [heq]; exact huw i
          · rw [ite_eq_right ht0]
            have hgt : ∀ᶠ k in base q.stage, ¬ (ts (q k) ≤ 0) := by
              have hlt : (0 : Hy ℝ) < t := lt_of_not_ge ht0
              rw [htq, h0q] at hlt; exact ((hyPred₂_iff (· < ·)).mp hlt).mono fun k hk => not_le.mpr hk
            have heq : germ q.stage (fun k => if ts (q k) ≤ 0 then wsj (r (q k)) (is k) else 0) = 0 := by
              rw [h0q]; exact germ_eq.mpr (hgt.mono fun k hk => ite_eq_right hk)
            rw [heq]; exact eqMod_refl 0
        rw [he1]
        let A : Hy ℝ := germ q.stage (fun k => if ts (q k) ≤ xsj (r (q k)) (is k) then wsj (r (q k)) (is k) else 0)
        let B : Hy ℝ := germ q.stage (fun k => if ts (q k) ≤ 0 then wsj (r (q k)) (is k) else 0)
        have hsub : germ q.stage (fun k => (if ts (q k) ≤ xsj (r (q k)) (is k) then wsj (r (q k)) (is k) else 0) -
              (if ts (q k) ≤ 0 then wsj (r (q k)) (is k) else 0)) = A - B :=
          (hyMap₂_germ (fun a b : ℝ => a - b) _ _ _).symm
        rw [hsub]
        change G.Tiny ((A - B) - ((if t ≤ x i then w i else 0).val - (if t ≤ 0 then w i else 0).val))
        rw [show (A - B) - ((if t ≤ x i then w i else 0).val - (if t ≤ 0 then w i else 0).val) =
          (A - (if t ≤ x i then w i else 0).val) + -(B - (if t ≤ 0 then w i else 0).val) by ring]
        exact tiny_add hpart1 (tiny_neg hpart2)
      have hsum_eq : sumInternal g_arr = ieval uT t := by
        rw [sumAt (atStage hIj r) hg_pay, hevT]
        apply germ_eq.mpr
        filter_upwards [(finiteAt (atStage hIj r)).mp sm.1] with k hfk
        dsimp only [F]
        rw [dite_eq_left hfk]
        let _ := Fintype.ofFinite (αj (r k))
        exact tsum_fintype _
      have hf_eq : f t = res G (sumInternal g_arr) := Approx.hsum_eq sm hg_app
      rw [hf_eq, hsum_eq]
      exact res_approx (by rw [← hsum_eq]; exact Approx.sum_mod sm hg_app)
    rw [mesh_integral_eq hsupp hrepr]
    have hls : Mesh.lineSum b uT = germ j (fun k => Mesh.integralAt (esj k) (bsj k) (F k)) :=
      lineSum_at hesj hbsj huT
    let p_arr : Arr I (fixed ℝ) := pack (arrTok hIj (fixedTok ℝ j)) (fun k a => xsj k a * wsj k a)
    have hp_pay : payload p_arr = pay j (fun k a => xsj k a * wsj k a) := payPack _ _
    have hp_app : Approx (fun i : I => res G (x i) * w i) p_arr := by
      intro i
      obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans hIj)
      have hep := fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hp_pay r) his.symm)
      have hex : x i = germ r.stage (fun k => xsj (r k) (is k)) := by
        rw [hux]; exact fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hxsj r) his.symm)
      have hew : (ieval uw i : Hy ℝ) = germ r.stage (fun k => wsj (r k) (is k)) :=
        fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hwsj r) his.symm)
      have hmul : (ieval p_arr i : Hy ℝ) = x i * ieval uw i := by
        rw [hep, hex, hew]; exact (hyMap₂_germ (fun a b : ℝ => a * b) _ _ _).symm
      rw [hmul]
      change G.Tiny (x i * ieval uw i - (res G (x i)).val * (w i).val)
      rw [show x i * ieval uw i - (res G (x i)).val * (w i).val =
        (x i - (res G (x i)).val) * ieval uw i + (res G (x i)).val * (ieval uw i - (w i).val) by ring]
      have hmw_i : G.Mod (ieval uw i) := by
        have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval uw i - (w i).val) from huw i))
          (mod_mem (w i).property)
        change G.Mod (ieval uw i - (w i).val + (w i).val) at h1
        rwa [sub_add_cancel] at h1
      exact tiny_add (tiny_mul_mod (res_approx (mx i)) hmw_i)
        (by rw [mul_comm]; exact tiny_mul_mod (huw i) (mod_mem (res G (x i)).property))
    rw [Approx.hsum_eq sm hp_app]
    -- Pick maximizers of `|wsj k a|` and `|xsj k a|` directly at stage `j`!
    let pickW : ∀ k, αj k := fun k =>
      if h : Finite (αj k) then
        letI := Fintype.ofFinite (αj k)
        (Finset.exists_max_image Finset.univ (fun a => |wsj k a|) ⟨id_s k, Finset.mem_univ _⟩).choose
      else id_s k
    let pickX : ∀ k, αj k := fun k =>
      if h : Finite (αj k) then
        letI := Fintype.ofFinite (αj k)
        (Finset.exists_max_image Finset.univ (fun a => |xsj k a|) ⟨id_s k, Finset.mem_univ _⟩).choose
      else id_s k
    let iW : I := pack hIj pickW
    let iX : I := pack hIj pickX
    have hiW_pay : payload iW = pay j pickW := payPack hIj pickW
    have hiX_pay : payload iX = pay j pickX := payPack hIj pickX
    have hiW_ev : (ieval uw iW : Hy ℝ) = germ j (fun k => wsj k (pickW k)) :=
      fixedPay (evalPay (fixedTok ℝ j) hwsj hiW_pay)
    have hiX_ev : x iX = germ j (fun k => xsj k (pickX k)) := by
      rw [hux]; exact fixedPay (evalPay (fixedTok ℝ j) hxsj hiX_pay)
    have hmod_iW : G.Mod |(ieval uw iW : Hy ℝ)| := by
      have hm1 : G.Mod (ieval uw iW) := by
        have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval uw iW - (w iW).val) from huw iW))
          (mod_mem (w iW).property)
        change G.Mod (ieval uw iW - (w iW).val + (w iW).val) at h1
        rwa [sub_add_cancel] at h1
      exact mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp hm1)
    have hpos_e : ∀ᶠ k in base j, 0 < esj k := by
      have h0 : (0 : Hy ℝ) = germ j (fun _ => 0) := (germ_const _ _).symm
      have hp := mesh_pos
      rw [h0, hesj] at hp; exact (hyPred₂_iff (· < ·)).mp hp
    have hnn_b : ∀ᶠ k in base j, 0 ≤ bsj k := by
      have h0 : (0 : Hy ℝ) = germ j (fun _ => 0) := (germ_const _ _).symm
      rw [h0, hbsj] at hnn; exact (hyPred₂_iff (· ≤ ·)).mp hnn
    have hx_le_b : ∀ᶠ k in base j, |xsj k (pickX k)| ≤ bsj k := by
      have h1 := hb iX
      rw [hiX_ev, hbsj, abs_germ] at h1
      exact (hyPred₂_iff (· ≤ ·)).mp h1
    have hbound : |Mesh.lineSum b uT - sumInternal p_arr| ≤
        hnatToReal (hcard I) * Mesh.mesh * |(ieval uw iW : Hy ℝ)| := by
      have hL : |Mesh.lineSum b uT - sumInternal p_arr| =
          germ j (fun k => |Mesh.integralAt (esj k) (bsj k) (F k) - ∑' a : αj k, xsj k a * wsj k a|) := by
        rw [hls, sumAt hIj hp_pay]
        change |hyMap₂ (fun a b : ℝ => a - b) _ _| = _
        rw [hyMap₂_germ (fun a b : ℝ => a - b), abs_germ]
      have hR : hnatToReal (hcard I) * Mesh.mesh * |(ieval uw iW : Hy ℝ)| =
          germ j (fun k => (Nat.card (αj k) : ℝ) * esj k * |wsj k (pickW k)|) := by
        rw [cardAt hIj, hesj, hiW_ev, hnatToReal, hyMap_germ, abs_germ]
        change hyMap₂ (fun a b : ℝ => a * b) (hyMap₂ (fun a b : ℝ => a * b) _ _) _ = _
        rw [hyMap₂_germ (fun a b : ℝ => a * b), hyMap₂_germ (fun a b : ℝ => a * b)]
      rw [hL, hR]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hfin, hpos_e, hnn_b, hx_le_b] with k hfk hek hbk hxk
      let _ := Fintype.ofFinite (αj k)
      rw [tsum_fintype, Nat.card_eq_fintype_card]
      have hF_eq : Mesh.integralAt (esj k) (bsj k) (F k) =
          ∑ a : αj k, Mesh.integralAt (esj k) (bsj k)
            (fun t => (if t ≤ xsj k a then wsj k a else 0) - (if t ≤ 0 then wsj k a else 0)) := by
        unfold Mesh.integralAt F
        simp only [dite_eq_left hfk, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hF_eq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ a : αj k,
          |Mesh.integralAt (esj k) (bsj k)
              (fun t => (if t ≤ xsj k a then wsj k a else 0) - (if t ≤ 0 then wsj k a else 0)) -
            xsj k a * wsj k a| ≤ esj k * |wsj k (pickW k)| := by
        intro a
        have hwa : |wsj k a| ≤ |wsj k (pickW k)| := by
          dsimp only [pickW]; rw [dite_eq_left hfk]
          exact (Finset.exists_max_image Finset.univ (fun z => |wsj k z|)
            ⟨id_s k, Finset.mem_univ _⟩).choose_spec.2 a (Finset.mem_univ _)
        have hxa : |xsj k a| ≤ bsj k := by
          have h1 : |xsj k a| ≤ |xsj k (pickX k)| := by
            dsimp only [pickX]; rw [dite_eq_left hfk]
            exact (Finset.exists_max_image Finset.univ (fun z => |xsj k z|)
              ⟨id_s k, Finset.mem_univ _⟩).choose_spec.2 a (Finset.mem_univ _)
          exact h1.trans hxk
        have hstep (c : ℝ) (hc : |c| ≤ bsj k) :
            ∑ idx ∈ Mesh.ticks (esj k) (-bsj k) (bsj k), esj k * (if (idx : ℝ) * esj k ≤ c then wsj k a else 0) =
              ((⌊c / esj k⌋ : ℝ) - (⌊-bsj k / esj k⌋ : ℝ)) * esj k * wsj k a := by
          have hfl : ⌊-bsj k / esj k⌋ ≤ ⌊c / esj k⌋ :=
            Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hc).1 hek.le)
          have hfu : ⌊c / esj k⌋ ≤ ⌊bsj k / esj k⌋ :=
            Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hc).2 hek.le)
          have hfilt : (Mesh.ticks (esj k) (-bsj k) (bsj k)).filter (fun idx : ℤ => (idx : ℝ) * esj k ≤ c) =
              Finset.Ioc ⌊-bsj k / esj k⌋ ⌊c / esj k⌋ := by
            ext idx
            rw [Finset.mem_filter, Mesh.ticks, Finset.mem_Ioc, Finset.mem_Ioc, ← le_div_iff₀ hek, ← Int.le_floor]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hfu⟩, h.2⟩⟩
          rw [← Finset.mul_sum, ← Finset.sum_filter (p := fun idx : ℤ => (idx : ℝ) * esj k ≤ c), hfilt,
            Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
          have hz : ((⌊c / esj k⌋ - ⌊-bsj k / esj k⌋).toNat : ℤ) = ⌊c / esj k⌋ - ⌊-bsj k / esj k⌋ :=
            Int.toNat_of_nonneg (by omega)
          have hr_eq : ((⌊c / esj k⌋ - ⌊-bsj k / esj k⌋).toNat : ℝ) =
              (⌊c / esj k⌋ : ℝ) - (⌊-bsj k / esj k⌋ : ℝ) := by exact_mod_cast hz
          rw [hr_eq]; ring
        have hint : Mesh.integralAt (esj k) (bsj k)
              (fun t => (if t ≤ xsj k a then wsj k a else 0) - (if t ≤ 0 then wsj k a else 0)) =
            (⌊xsj k a / esj k⌋ : ℝ) * esj k * wsj k a := by
          unfold Mesh.integralAt
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [hstep (xsj k a) hxa, hstep 0 (by rw [abs_zero]; exact hbk), zero_div, Int.floor_zero,
            Int.cast_zero]
          ring
        rw [hint, show (⌊xsj k a / esj k⌋ : ℝ) * esj k * wsj k a - xsj k a * wsj k a =
          ((⌊xsj k a / esj k⌋ : ℝ) * esj k - xsj k a) * wsj k a by ring, abs_mul]
        have hfl := floor_mul_bounds hek (xsj k a)
        have hsub : |(⌊xsj k a / esj k⌋ : ℝ) * esj k - xsj k a| ≤ esj k :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul hsub hwa (abs_nonneg _) hek.le)
      calc
        ∑ a : αj k, |Mesh.integralAt (esj k) (bsj k)
              (fun t => (if t ≤ xsj k a then wsj k a else 0) - (if t ≤ 0 then wsj k a else 0)) -
            xsj k a * wsj k a|
            ≤ ∑ _a : αj k, esj k * |wsj k (pickW k)| := Finset.sum_le_sum fun a _ => hterm a
        _ = (Fintype.card (αj k) : ℝ) * esj k * |wsj k (pickW k)| := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have htiny : G.Tiny (Mesh.lineSum b uT - sumInternal p_arr) := by
      have hm_all : G.Mod (hnatToReal (hcard I) * |(ieval uw iW : Hy ℝ)|) := mod_mul sm.2 hmod_iW
      have ht : G.Tiny (hnatToReal (hcard I) * Mesh.mesh * |(ieval uw iW : Hy ℝ)|) := by
        rw [show hnatToReal (hcard I) * Mesh.mesh * |(ieval uw iW : Hy ℝ)| =
          Mesh.mesh * (hnatToReal (hcard I) * |(ieval uw iW : Hy ℝ)|) by ring]
        exact tiny_mul_mod (mesh_tiny G) hm_all
      exact tiny_of_abs_le ht (hbound.trans (le_abs_self _))
    exact (res_of_eqMod (eqMod_trans htiny (res_approx (Approx.sum_mod sm hp_app)))).symm
  · have h1 : hsum (I := I) (fun i => res G (x i) * w i) = 0 := by
      unfold hsum
      have he : ∃ u, Approx (fun i : I => res G (x i) * w i) u :=
        ⟨pack (arrTok (obj_single_tok I).choose_spec.choose_spec (fixedTok ℝ (obj_single_tok I).choose))
          (fun _ _ => 0), fun i => (hne ⟨i⟩).elim⟩
      rw [dite_eq_left he, sumInternal_empty hne]
      exact res_zero G
    have h2 : (fun t : Hy ℝ => hsum (I := I) (fun i =>
        (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0))) = fun _ => 0 := by
      funext t
      unfold hsum
      have he : ∃ u, Approx (fun i : I => (if t ≤ x i then w i else 0) - (if t ≤ 0 then w i else 0)) u :=
        ⟨pack (arrTok (obj_single_tok I).choose_spec.choose_spec (fixedTok ℝ (obj_single_tok I).choose))
          (fun _ _ => 0), fun i => (hne ⟨i⟩).elim⟩
      rw [dite_eq_left he, sumInternal_empty hne]
      exact res_zero G
    rw [h1, h2, mesh_integral_zero]

end SumIntegral

/-! ## 2. `Frame` and `Frame.Code` -/

section FrameDef
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

/-- Frame on `V`: a small chain of subspaces from `⊥` to `⊤` tracking a distributive lattice. -/
structure Frame (V : C.Obj) where
  index : Obj.{0}
  small : G.Small index
  pre : index → V.Sub
  post : index → V.Sub
  low : index → V.Sub
  high : index → V.Sub
  legal_pre : LegalFam (fun i => (pre i).zone)
  legal_post : LegalFam (fun i => (post i).zone)
  legal_low : LegalFam (fun i => (low i).zone)
  legal_high : LegalFam (fun i => (high i).zone)
  join (i : index) : pre i ⊔ low i = post i
  meet (i : index) : post i ⊓ high i = pre i
  telescope (h : V.Sub → G.R) (lh : LegalSubVal h) :
    hsum (I := index) (fun i => h (post i) - h (pre i)) = h ⊤ - h ⊥

namespace Frame

def gap (h : V.Sub → G.R) (a b : V.Sub) : G.R := h (a ⊓ b) + h (a ⊔ b) - h a - h b

theorem gap_of_le (h : V.Sub → G.R) {a b : V.Sub} (k : a ≤ b) : gap h a b = 0 := by
  rw [gap, inf_of_le_left k, sup_of_le_right k]; ring

theorem gap_of_ge (h : V.Sub → G.R) {a b : V.Sub} (k : b ≤ a) : gap h a b = 0 := by
  rw [gap, inf_of_le_right k, sup_of_le_left k]; ring

variable (F : Frame V)

def step (h : V.Sub → G.R) (i : F.index) : G.R := h (F.post i) - h (F.pre i)
def mass (i : F.index) : G.R := F.step (fun U => U.dim) i
def defect (h : V.Sub → G.R) (a : V.Sub) : G.R :=
  hsum (I := F.index) (fun i => gap h (F.pre i) (F.post i ⊓ a))

theorem pre_le_post (i : F.index) : F.pre i ≤ F.post i := by rw [← F.join]; exact le_sup_left
theorem low_le_post (i : F.index) : F.low i ≤ F.post i := by rw [← F.join]; exact le_sup_right
theorem pre_le_high (i : F.index) : F.pre i ≤ F.high i := by rw [← F.meet]; exact inf_le_right

theorem sum_mass : hsum (I := F.index) F.mass = V.dim := by
  have h := F.telescope (fun U => U.dim) legalSubVal_dim
  rwa [sub_bot_dim, sub_zero] at h

theorem mass_nonneg (i : F.index) : 0 ≤ F.mass i :=
  sub_nonneg.mpr (sub_dim_mono (F.pre_le_post i))

theorem cross_zero {i : F.index} (h : F.low i ≤ F.high i) : F.mass i = 0 := by
  have k : F.post i ≤ F.high i := by rw [← F.join]; exact sup_le (F.pre_le_high i) h
  rw [mass, step, ← F.meet, inf_of_le_left k, sub_self]

theorem in_step {a : V.Sub} {i : F.index} (h : F.low i ≤ a) :
    F.pre i ⊔ (F.post i ⊓ a) = F.post i :=
  le_antisymm (sup_le (F.pre_le_post i) inf_le_left)
    ((F.join i).symm.le.trans (sup_le_sup le_rfl (le_inf (F.low_le_post i) h)))

theorem outside {a : V.Sub} {i : F.index} (h : a ≤ F.high i) : F.post i ⊓ a ≤ F.pre i := by
  rw [← F.meet]; exact inf_le_inf le_rfl h

theorem defect_bot (h : V.Sub → G.R) : F.defect h ⊥ = 0 := by
  unfold defect
  have h0 : (fun i => gap h (F.pre i) (F.post i ⊓ ⊥)) = fun _ => 0 :=
    funext fun i => by rw [inf_bot_eq]; exact gap_of_ge h bot_le
  rw [h0, hsum_const F.small 0, mul_zero]

theorem defect_top (h : V.Sub → G.R) : F.defect h ⊤ = 0 := by
  unfold defect
  have h0 : (fun i => gap h (F.pre i) (F.post i ⊓ ⊤)) = fun _ => 0 :=
    funext fun i => by rw [inf_top_eq]; exact gap_of_le h (F.pre_le_post i)
  rw [h0, hsum_const F.small 0, mul_zero]

theorem defect_dim (a : V.Sub) : F.defect (fun U => U.dim) a = 0 := by
  unfold defect
  have h0 : (fun i => gap (fun U => U.dim) (F.pre i) (F.post i ⊓ a)) = fun _ => 0 :=
    funext fun i => by unfold gap; linarith [sub_dim_inf_add_sup (F.pre i) (F.post i ⊓ a)]
  rw [h0, hsum_const F.small 0, mul_zero]

/-- Internal predicate marking a subspace `a` in frame `F`. -/
structure Marks (F : Frame V) (a : V.Sub) (p : F.index → Prop) : Prop where
  internal : ∃ u : Arr F.index (fixed Prop), ∀ i, Truth (ieval u i) ↔ p i
  yes {i : F.index} : p i → F.low i ≤ a
  no {i : F.index} : ¬ p i → a ≤ F.high i

theorem marks_top : F.Marks ⊤ (fun _ => True) := by
  let u_top : Arr F.index (fixed Prop) := pack (arrTok (obj_single_tok F.index).choose_spec.choose_spec
      (fixedTok Prop (obj_single_tok F.index).choose)) (fun _ _ => True)
  have hu_pay : payload u_top = pay (obj_single_tok F.index).choose (fun _ _ => True) := payPack _ _
  refine ⟨⟨u_top, fun i => ?_⟩, fun _ => le_top, fun h => (h trivial).elim⟩
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (obj_single_tok F.index).choose_spec.choose_spec)
  have hev := evalPay (fixedTok Prop r.stage) (payAt hu_pay r) hxs.symm
  have htr : Truth (ieval u_top i) := by
    rw [fixedPay hev, truth_germ]; exact Eventually.of_forall fun _ => trivial
  exact ⟨fun _ => trivial, fun _ => htr⟩

theorem marks_bot : F.Marks ⊥ (fun _ => False) := by
  let u_bot : Arr F.index (fixed Prop) := pack (arrTok (obj_single_tok F.index).choose_spec.choose_spec
      (fixedTok Prop (obj_single_tok F.index).choose)) (fun _ _ => False)
  have hu_pay : payload u_bot = pay (obj_single_tok F.index).choose (fun _ _ => False) := payPack _ _
  refine ⟨⟨u_bot, fun i => ?_⟩, fun h => h.elim, fun _ => bot_le⟩
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (obj_single_tok F.index).choose_spec.choose_spec)
  have hev := evalPay (fixedTok Prop r.stage) (payAt hu_pay r) hxs.symm
  refine ⟨fun h => ?_, fun h => h.elim⟩
  rw [fixedPay hev, truth_germ] at h
  exact (Eventually.exists h).choose_spec

theorem Marks.inf {F : Frame V} {a b : V.Sub} {p q : F.index → Prop}
    (hp : F.Marks a p) (hq : F.Marks b q) : F.Marks (a ⊓ b) (fun i => p i ∧ q i) := by
  obtain ⟨up, hup⟩ := hp.internal
  obtain ⟨uq, huq⟩ := hq.internal
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : Prop => x ∧ y) ⟨up, rfl⟩ ⟨uq, rfl⟩
  refine ⟨⟨u, fun i => ?_⟩, fun e => le_inf (hp.yes e.1) (hq.yes e.2),
    fun e => (not_and_or.mp e).elim (fun x => inf_le_left.trans (hp.no x))
      (fun x => inf_le_right.trans (hq.no x))⟩
  have heq : ieval u i = hyMap₂ (· ∧ ·) (ieval up i) (ieval uq i) := (congrFun hu i).symm
  rw [heq, ← hup i, ← huq i]
  obtain ⟨j, fp, fq, hp_eq, hq_eq⟩ := hy_pair_germ (ieval up i) (ieval uq i)
  rw [← hp_eq, ← hq_eq, hyMap₂_germ, truth_germ, truth_germ, truth_germ]
  exact ⟨fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩,
    fun ⟨h1, h2⟩ => h1.and h2⟩

theorem Marks.sup {F : Frame V} {a b : V.Sub} {p q : F.index → Prop}
    (hp : F.Marks a p) (hq : F.Marks b q) : F.Marks (a ⊔ b) (fun i => p i ∨ q i) := by
  obtain ⟨up, hup⟩ := hp.internal
  obtain ⟨uq, huq⟩ := hq.internal
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : Prop => x ∨ y) ⟨up, rfl⟩ ⟨uq, rfl⟩
  refine ⟨⟨u, fun i => ?_⟩, fun e => e.elim (fun x => (hp.yes x).trans le_sup_left)
      (fun x => (hq.yes x).trans le_sup_right),
    fun e => sup_le (hp.no (not_or.mp e).1) (hq.no (not_or.mp e).2)⟩
  have heq : ieval u i = hyMap₂ (· ∨ ·) (ieval up i) (ieval uq i) := (congrFun hu i).symm
  rw [heq, ← hup i, ← huq i]
  obtain ⟨j, fp, fq, hp_eq, hq_eq⟩ := hy_pair_germ (ieval up i) (ieval uq i)
  rw [← hp_eq, ← hq_eq, hyMap₂_germ, truth_germ, truth_germ, truth_germ]
  constructor
  · intro h
    exact (Ultrafilter.eventually_or (f := uf.map (trim j))).mp h
  · intro h
    exact h.elim (fun h1 => h1.mono fun _ => Or.inl) (fun h2 => h2.mono fun _ => Or.inr)

theorem Marks.formula {F : Frame V} {a : V.Sub} {p : F.index → Prop}
    (m : F.Marks a p) (h : V.Sub → G.R) (lh : LegalSubVal h) :
    h a - h ⊥ + F.defect h a = hsum (I := F.index) (fun i => if p i then F.step h i else 0) := by
  have lh_inf : LegalSubVal (fun u => h (u ⊓ a)) := by
    intro I tI u hu
    apply lh tI (u := fun i => u i ⊓ a)
    intro Q r
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun q => (u (ieval r q)).zone) (fun _ => a.zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hu Q r) ((C.zoneAll _).legal_all _ Q)
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  have e := F.telescope (fun u => h (u ⊓ a)) lh_inf
  rw [top_inf_eq, bot_inf_eq] at e
  rw [← e, defect]
  have tF := small_testable F.small
  have h1 := lh_inf tF F.legal_post
  have h2 := lh_inf tF F.legal_pre
  have h3 := lh tF (u := fun i => F.pre i ⊓ (F.post i ⊓ a)) (by
    intro Q r
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun q => (F.pre (ieval r q)).zone) (fun q => (F.post (ieval r q) ⊓ a).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_pre Q r) (by
        have hp' := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
          (fun q => (F.post (ieval r q)).zone) (fun _ => a.zone)
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_post Q r) ((C.zoneAll _).legal_all _ Q)
        have hc' := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp'
          ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc'
          ((κ.allArr _ _).legal_all _ Q))
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q))
  have h4 := lh tF (u := fun i => F.pre i ⊔ (F.post i ⊓ a)) (by
    intro Q r
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun q => (F.pre (ieval r q)).zone) (fun q => (F.post (ieval r q) ⊓ a).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_pre Q r) (by
        have hp' := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
          (fun q => (F.post (ieval r q)).zone) (fun _ => a.zone)
          (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_post Q r) ((C.zoneAll _).legal_all _ Q)
        have hc' := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp'
          ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc'
          ((κ.allArr _ _).legal_all _ Q))
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q))
  have h5 := lh tF F.legal_pre
  have hstep_app : ∃ u, Approx (fun i => h (F.post i ⊓ a) - h (F.pre i ⊓ a)) u := by
    obtain ⟨u1, hu1⟩ := h1; obtain ⟨u2, hu2⟩ := h2
    exact approx_sub hu1 hu2
  have hgap_app : ∃ u, Approx (fun i => gap h (F.pre i) (F.post i ⊓ a)) u := by
    obtain ⟨u3, hu3⟩ := h3; obtain ⟨u4, hu4⟩ := h4; obtain ⟨u5, hu5⟩ := h5; obtain ⟨u1, hu1⟩ := h1
    obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u3, rfl⟩ ⟨u4, rfl⟩
    have hw1a : Approx (fun i => h (F.pre i ⊓ (F.post i ⊓ a)) + h (F.pre i ⊔ (F.post i ⊓ a))) w1 := fun i => by
      change G.Tiny (ieval w1 i - ((h (F.pre i ⊓ (F.post i ⊓ a))).val + (h (F.pre i ⊔ (F.post i ⊓ a))).val))
      have hwi : (ieval w1 i : Hy ℝ) = (ieval u3 i : Hy ℝ) + (ieval u4 i : Hy ℝ) := (congrFun hw1 i).symm
      rw [hwi, show (ieval u3 i : Hy ℝ) + ieval u4 i -
          ((h (F.pre i ⊓ (F.post i ⊓ a))).val + (h (F.pre i ⊔ (F.post i ⊓ a))).val) =
        (ieval u3 i - (h (F.pre i ⊓ (F.post i ⊓ a))).val) +
        (ieval u4 i - (h (F.pre i ⊔ (F.post i ⊓ a))).val) by ring]
      exact tiny_add (hu3 i) (hu4 i)
    obtain ⟨w2, hw2⟩ := approx_sub hw1a hu5
    exact approx_sub hw2 hu1
  rw [← hsum_add F.small hstep_app hgap_app]
  congr 1
  funext i
  unfold gap
  rw [← inf_assoc, inf_of_le_left (F.pre_le_post i)]
  split_ifs with hp
  · rw [F.in_step (m.yes hp), step]; ring
  · rw [sup_of_le_left (F.outside (m.no hp))]; ring

theorem Marks.dim {F : Frame V} {a : V.Sub} {p : F.index → Prop} (m : F.Marks a p) :
    a.dim = hsum (I := F.index) (fun i => if p i then F.mass i else 0) := by
  have h := m.formula (fun U => U.dim) legalSubVal_dim
  rwa [sub_bot_dim, sub_zero, F.defect_dim, add_zero] at h

/-- Coordinates of a `Flag V` on a `Frame V`. -/
structure Code (F : Frame V) (X : Flag V) where
  val : F.index → Hy ℝ
  mod (i : F.index) : G.Mod (val i)
  internal : IsInternal (A := F.index) (B := fixed ℝ) val
  low (i : F.index) : F.low i ≤ X.cut (val i)
  high {i : F.index} {t : Hy ℝ} : val i < t → X.cut t ≤ F.high i

namespace Code
variable {F : Frame V} {X Y : Flag V} (x : Code F X) (y : Code F Y)

def res (i : F.index) : G.R := ScaleExt.res G (x.val i)

theorem marks (t : Hy ℝ) : F.Marks (X.cut t) (fun i => t ≤ x.val i) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a ≤ b)
    (internalConst F.index (B := fixed ℝ) t) x.internal
  refine ⟨⟨u, fun i => ?_⟩, fun {i} h => (x.low i).trans (X.antitone h), fun {i} h => x.high (not_le.mp h)⟩
  rw [← congrFun hu i]
  obtain ⟨j, ft, fx, ht_eq, hx_eq⟩ := hy_pair_germ t (x.val i)
  rw [← ht_eq, ← hx_eq]
  change Truth (hyMap₂ (· ≤ ·) (germ j ft) (germ j fx)) ↔ germ j ft ≤ germ j fx
  rw [hyMap₂_germ, truth_germ]
  exact (hyPred₂_iff (· ≤ ·)).symm

def inf : Code F (flagInf X Y) where
  val i := min (x.val i) (y.val i)
  mod i := by
    rcases le_total (x.val i) (y.val i) with h | h
    · rw [min_eq_left h]; exact x.mod i
    · rw [min_eq_right h]; exact y.mod i
  internal := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => min a b) x.internal y.internal
  low i := le_inf ((x.low i).trans (X.antitone (min_le_left _ _)))
    ((y.low i).trans (Y.antitone (min_le_right _ _)))
  high {i t} h := by
    rcases lt_or_ge (x.val i) t with hx | hx
    · exact inf_le_left.trans (x.high hx)
    · have hy : y.val i < t := by
        rcases min_cases (x.val i) (y.val i) with ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · linarith
      exact inf_le_right.trans (y.high hy)

def sup : Code F (flagSup X Y) where
  val i := max (x.val i) (y.val i)
  mod i := by
    rcases le_total (x.val i) (y.val i) with h | h
    · rw [max_eq_right h]; exact y.mod i
    · rw [max_eq_left h]; exact x.mod i
  internal := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => max a b) x.internal y.internal
  low i := by
    rcases le_total (x.val i) (y.val i) with h | h
    · rw [max_eq_right h]; exact (y.low i).trans le_sup_right
    · rw [max_eq_left h]; exact (x.low i).trans le_sup_left
  high {i t} h :=
    sup_le (x.high ((le_max_left _ _).trans_lt h)) (y.high ((le_max_right _ _).trans_lt h))

def combine (f : Hy ℝ → Hy ℝ → Hy ℝ) (hf : CanCombine G f) : Code F (flagCombine X Y f hf) where
  val i := f (x.val i) (y.val i)
  mod i := hf.mod (x.mod i) (y.mod i)
  internal := hf.internal ⟨F.index, small_testable F.small⟩ x.val y.val x.internal y.internal
  low i := (le_inf (x.low i) (y.low i)).trans (le_cut_flagCombine le_rfl)
  high {i t} h := cut_flagCombine_le.mpr fun a b w => by
    rcases lt_or_ge (x.val i) a with ha | ha
    · exact inf_le_left.trans (x.high ha)
    · rcases lt_or_ge (y.val i) b with hb | hb
      · exact inf_le_right.trans (y.high hb)
      · exact (not_le.mpr h (w.trans (hf.mono ha hb))).elim

def add : Code F (flagAdd X Y) := x.combine y _ (canCombine_add G)

def scale (a : Hy ℝ) (ma : G.Mod a) : Code F (flagScale X a ma) where
  val i := max a 0 * x.val i
  mod i := mod_mul (by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]; exact mod_zero G
    · rw [max_eq_left h]; exact ma) (x.mod i)
  internal := ErXtrClean.XTR.Scan.binaryInternal (fun u v : ℝ => u * v)
    (internalConst F.index (B := fixed ℝ) (max a 0)) x.internal
  low i := by
    unfold flagScale
    exact (x.low i).trans (le_cut_flagRescore (a := x.val i) le_rfl)
  high {i t} h := by
    unfold flagScale
    exact cut_flagRescore_le.mpr fun u hu => by
      have hlt : x.val i < u := by
        by_contra hge
        have hle := mul_le_mul_of_nonneg_left (not_lt.mp hge) (le_max_right a 0)
        exact not_le.mpr h (hu.trans hle)
      exact x.high hlt

def shift (a : Hy ℝ) (ma : G.Mod a) : Code F (flagShift X a ma) where
  val i := x.val i + a
  mod i := mod_add (x.mod i) ma
  internal := ErXtrClean.XTR.Scan.binaryInternal (fun u v : ℝ => u + v) x.internal
    (internalConst F.index (B := fixed ℝ) a)
  low i := by change F.low i ≤ X.cut (x.val i + a - a); rw [add_sub_cancel_right]; exact x.low i
  high {i t} h := by change X.cut (t - a) ≤ F.high i; exact x.high (by linarith)

def const (F : Frame V) (a : Hy ℝ) (ma : G.Mod a) : Code F (flagConst V a ma) where
  val _ := a
  mod _ := ma
  internal := internalConst F.index (B := fixed ℝ) a
  low _ := by change F.low _ ≤ if a ≤ a then ⊤ else ⊥; rw [ite_eq_left le_rfl]; exact le_top
  high h := by change (if _ ≤ a then ⊤ else ⊥) ≤ _; rw [ite_eq_right (not_le.mpr h)]; exact bot_le

def zero (F : Frame V) : Code F (flagZero V) := Code.const F 0 (mod_zero G)

def zfloor : Code F (flagZFloor X) where
  val i := hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (x.val i))
  mod i := by
    obtain ⟨j, fx, hx⟩ := hy_single_germ (x.val i)
    have hmx : G.Mod |germ j fx| :=
      mod_iff.mpr (by simpa only [abs_abs, hx] using mod_iff.mp (x.mod i))
    obtain ⟨n, hn⟩ := mod_iff.mp (mod_add hmx (mod_one G))
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    have hL : |hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (x.val i))| =
        germ j (fun k => |((⌊fx k⌋ : ℤ) : ℝ)|) := by
      rw [← hx]; simp only [hintToReal, hyMap_germ]
      exact abs_germ j (fun k => ((⌊fx k⌋ : ℤ) : ℝ))
    have hR1 : |germ j fx| + 1 = germ j (fun k => |fx k| + 1) := by
      rw [abs_germ j fx, show (1 : Hy ℝ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      change hyMap₂ (fun a b : ℝ => a + b) _ _ = _
      exact hyMap₂_germ (fun a b : ℝ => a + b) _ _ _
    have hR : |(|germ j fx| + 1)| = germ j (fun k => |(|fx k| + 1)|) := by
      rw [hR1]; exact abs_germ j (fun k => |fx k| + 1)
    rw [hL, hR]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
      have hfl : |((⌊fx k⌋ : ℤ) : ℝ)| ≤ |fx k| + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le (fx k), Int.lt_floor_add_one (fx k)],
          by linarith [le_abs_self (fx k), Int.floor_le (fx k)]⟩
      exact hfl.trans (le_abs_self _))
  internal := by
    obtain ⟨u, hu⟩ := x.internal
    obtain ⟨j, α, hI⟩ := obj_single_tok F.index
    obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j)))
    let f : Arr F.index (fixed ℝ) := pack (arrTok (atStage hI r) (fixedTok ℝ r.stage))
      (fun k a => ((⌊us k a⌋ : ℤ) : ℝ))
    have hf_pay : payload f = pay r.stage (fun k a => ((⌊us k a⌋ : ℤ) : ℝ)) := payPack _ _
    refine ⟨f, funext fun i => ?_⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI r))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hf_pay q) his.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) his.symm)
    rw [e1, congrFun hu i, e2]
    simp only [hintToReal, hyMap_germ]
  low i := by
    rw [cut_flagZFloor]
    refine (x.low i).trans (X.antitone ?_)
    obtain ⟨j, fx, hx⟩ := hy_single_germ (x.val i)
    rw [← hx]
    simp only [ceilR, hintToReal, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
      rw [Int.ceil_intCast]; exact Int.floor_le (fx k))
  high {i t} h := by
    rw [cut_flagZFloor]
    refine x.high ?_
    obtain ⟨j, fx, ft, hx, ht⟩ := hy_pair_germ (x.val i) t
    rw [← hx, ← ht] at h ⊢
    simp only [ceilR, hintToReal, hyMap_germ] at h ⊢
    have h' := (hyPred₂_iff (· < ·)).mp h
    exact (hyPred₂_iff (· < ·)).mpr (h'.mono fun k hk => by
      have h1 : ⌊fx k⌋ < ⌈ft k⌉ := by
        exact_mod_cast hk.trans_le (Int.le_ceil (ft k))
      have h2 : (⌊fx k⌋ : ℝ) + 1 ≤ (⌈ft k⌉ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h1
      linarith [Int.lt_floor_add_one (fx k)])

def Ordered (x : Code F X) : Prop := ∀ i, F.post i ≤ X.cut (x.val i)

theorem Ordered.defect_zero {x : Code F X} (o : x.Ordered) (h : V.Sub → G.R) (t : Hy ℝ) :
    F.defect h (X.cut t) = 0 := by
  unfold defect
  have h0 : (fun i => gap h (F.pre i) (F.post i ⊓ X.cut t)) = fun _ => 0 := funext fun i => by
    rcases le_or_gt t (x.val i) with e | e
    · rw [inf_of_le_left ((o i).trans (X.antitone e))]
      exact gap_of_le h (F.pre_le_post i)
    · exact gap_of_ge h (F.outside (x.high e))
  rw [h0, hsum_const F.small 0, mul_zero]

/-- Uniform moderate bound for `x.val` over `F.index`. -/
theorem exists_bound : ∃ b : Hy ℝ, G.Mod b ∧ 0 ≤ b ∧ ∀ i, |x.val i| ≤ b := by
  by_cases hne : Nonempty F.index
  · obtain ⟨i0⟩ := hne
    obtain ⟨ux, hux⟩ := x.internal
    obtain ⟨j, α, hI⟩ := obj_single_tok F.index
    obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload ux).trans (arrTok hI (fixedTok ℝ j)))
    obtain ⟨q, i0s, _⟩ := exists_pay ((tok_payload i0).trans (atStage hI r))
    let hIq := atStage (atStage hI r) q
    let pick : ∀ k, α (r (q k)) := fun k =>
      if h : Finite (α (r (q k))) then
        letI := Fintype.ofFinite (α (r (q k)))
        (Finset.exists_max_image Finset.univ (fun a => |xs (q k) a|) ⟨i0s k, Finset.mem_univ _⟩).choose
      else i0s k
    let iMax : F.index := pack hIq pick
    have hiMax_pay : payload iMax = pay q.stage pick := payPack hIq pick
    refine ⟨|x.val iMax|, mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp (x.mod iMax)),
      abs_nonneg _, fun i => ?_⟩
    obtain ⟨p, is, his⟩ := exists_pay ((tok_payload i).trans hIq)
    have he1 : x.val i = germ p.stage (fun k => xs (q (p k)) (is k)) := by
      rw [hux]; exact fixedPay (evalPay (fixedTok ℝ p.stage) (payAt (payAt hxs.symm q) p) his.symm)
    have he2 : x.val iMax = germ p.stage (fun k => xs (q (p k)) (pick (p k))) := by
      rw [hux]; exact fixedPay (evalPay (fixedTok ℝ p.stage) (payAt (payAt hxs.symm q) p) (payAt hiMax_pay p))
    rw [he1, he2, abs_germ, abs_germ]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [(finiteAt (atStage hIq p)).mp F.small.1] with k hfk
    dsimp only [pick]
    rw [dite_eq_left hfk]
    let _ := Fintype.ofFinite (α (r (q (p k))))
    exact (Finset.exists_max_image Finset.univ (fun a => |xs (q (p k)) a|)
      ⟨i0s (p k), Finset.mem_univ _⟩).choose_spec.2 (is k) (Finset.mem_univ _)
  · exact ⟨0, mod_zero G, le_rfl, fun i => (hne ⟨i⟩).elim⟩

/-- Lifting formula on a frame for any `h` that is additive on marked sets. -/
theorem lift_eq (h : V.Sub → G.R) (w : F.index → G.R)
    (hw : ∃ u : Arr F.index (fixed ℝ), Approx w u)
    (he : ∀ {a : V.Sub} {p : F.index → Prop}, F.Marks a p →
      h a - h ⊥ = hsum (I := F.index) (fun i => if p i then w i else 0)) :
    R12EngineLift.Flag.liftCuts X.cut h = hsum (I := F.index) (fun i => x.res i * w i) := by
  obtain ⟨b, mb, hnn, hb⟩ := x.exists_bound
  dsimp only [Code.res]
  rw [hsum_stair_integral F.small x.internal x.mod hw mb hnn hb]
  unfold R12EngineLift.Flag.liftCuts
  congr 1
  funext t
  have h1 := he (x.marks t)
  have h2 := he ((Code.zero F).marks t)
  have hdiff : h (X.cut t) - h (R12EngineLift.Flag.zeroCut V t) =
      (h (X.cut t) - h ⊥) - (h ((flagZero V).cut t) - h ⊥) := by
    change h (X.cut t) - h (R12EngineLift.Flag.zeroCut V t) =
      (h (X.cut t) - h ⊥) - (h (R12EngineLift.Flag.zeroCut V t) - h ⊥)
    ring
  rw [hdiff, h1, h2]
  -- Both `if t ≤ x.val i then w i else 0` and `if t ≤ 0 then w i else 0` have `Approx`!
  obtain ⟨uw, huw⟩ := hw
  obtain ⟨ux, hux⟩ := x.internal
  obtain ⟨j0, α, hI⟩ := obj_single_tok F.index
  obtain ⟨r1, xs, hxs⟩ := exists_pay ((tok_payload ux).trans (arrTok hI (fixedTok ℝ j0)))
  obtain ⟨r2, ws, hws⟩ := exists_pay ((tok_payload uw).trans (arrTok (atStage hI r1) (fixedTok ℝ r1.stage)))
  obtain ⟨r3, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ r2.stage))
  let hI3 := atStage (atStage (atStage hI r1) r2) r3
  let a1 : Arr F.index (fixed ℝ) := pack (arrTok hI3 (fixedTok ℝ r3.stage))
    (fun k a => if ts k ≤ xs (r2 (r3 k)) a then ws (r3 k) a else 0)
  let a2 : Arr F.index (fixed ℝ) := pack (arrTok hI3 (fixedTok ℝ r3.stage))
    (fun k a => if ts k ≤ 0 then ws (r3 k) a else 0)
  have ha1_pay : payload a1 = pay r3.stage (fun k a => if ts k ≤ xs (r2 (r3 k)) a then ws (r3 k) a else 0) :=
    payPack _ _
  have ha2_pay : payload a2 = pay r3.stage (fun k a => if ts k ≤ 0 then ws (r3 k) a else 0) :=
    payPack _ _
  have ha1 : Approx (fun i => if t ≤ x.val i then w i else 0) a1 := by
    intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI3)
    have he1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt ha1_pay q) his.symm)
    have hex : x.val i = germ q.stage (fun k => xs (r2 (r3 (q k))) (is k)) := by
      rw [hux]; exact fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt (payAt hxs.symm r2) r3) q) his.symm)
    have hew : (ieval uw i : Hy ℝ) = germ q.stage (fun k => ws (r3 (q k)) (is k)) :=
      fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hws.symm r3) q) his.symm)
    have htq : t = germ q.stage (fun k => ts (q k)) :=
      reindexGerm (fixedPay (x := (t : fixed ℝ)) hts.symm) q
    rw [he1]; dsimp only
    by_cases htx : t ≤ x.val i
    · rw [ite_eq_left htx]
      have hle : ∀ᶠ k in base q.stage, ts (q k) ≤ xs (r2 (r3 (q k))) (is k) := by
        rw [htq, hex] at htx; exact (hyPred₂_iff (· ≤ ·)).mp htx
      have heq : germ q.stage (fun k => if ts (q k) ≤ xs (r2 (r3 (q k))) (is k) then ws (r3 (q k)) (is k) else 0) =
          ieval uw i := by rw [hew]; exact germ_eq.mpr (hle.mono fun _ hk => ite_eq_left hk)
      rw [heq]; exact huw i
    · rw [ite_eq_right htx]
      have hgt : ∀ᶠ k in base q.stage, ¬ (ts (q k) ≤ xs (r2 (r3 (q k))) (is k)) := by
        have hlt : x.val i < t := lt_of_not_ge htx
        rw [htq, hex] at hlt; exact ((hyPred₂_iff (· < ·)).mp hlt).mono fun _ hk => not_le.mpr hk
      have heq : germ q.stage (fun k => if ts (q k) ≤ xs (r2 (r3 (q k))) (is k) then ws (r3 (q k)) (is k) else 0) = 0 := by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hgt.mono fun _ hk => ite_eq_right hk)
      rw [heq]; exact eqMod_refl 0
  have ha2 : Approx (fun i => if t ≤ 0 then w i else 0) a2 := by
    intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI3)
    have he1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt ha2_pay q) his.symm)
    have hew : (ieval uw i : Hy ℝ) = germ q.stage (fun k => ws (r3 (q k)) (is k)) :=
      fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hws.symm r3) q) his.symm)
    have htq : t = germ q.stage (fun k => ts (q k)) :=
      reindexGerm (fixedPay (x := (t : fixed ℝ)) hts.symm) q
    have h0q : (0 : Hy ℝ) = germ q.stage (fun _ => 0) := (germ_const _ _).symm
    rw [he1]; dsimp only
    by_cases ht0 : t ≤ 0
    · rw [ite_eq_left ht0]
      have hle : ∀ᶠ k in base q.stage, ts (q k) ≤ 0 := by
        rw [htq, h0q] at ht0; exact (hyPred₂_iff (· ≤ ·)).mp ht0
      have heq : germ q.stage (fun k => if ts (q k) ≤ 0 then ws (r3 (q k)) (is k) else 0) = ieval uw i := by
        rw [hew]; exact germ_eq.mpr (hle.mono fun _ hk => ite_eq_left hk)
      rw [heq]; exact huw i
    · rw [ite_eq_right ht0]
      have hgt : ∀ᶠ k in base q.stage, ¬ (ts (q k) ≤ 0) := by
        have hlt : (0 : Hy ℝ) < t := lt_of_not_ge ht0
        rw [htq, h0q] at hlt; exact ((hyPred₂_iff (· < ·)).mp hlt).mono fun _ hk => not_le.mpr hk
      have heq : germ q.stage (fun k => if ts (q k) ≤ 0 then ws (r3 (q k)) (is k) else 0) = 0 := by
        rw [h0q]; exact germ_eq.mpr (hgt.mono fun _ hk => ite_eq_right hk)
      rw [heq]; exact eqMod_refl 0
  exact (hsum_sub F.small ⟨a1, ha1⟩ ⟨a2, ha2⟩).symm

theorem tr : R12EngineLift.Flag.liftCuts X.cut (fun U => U.dim) = hsum (I := F.index) (fun i => x.res i * F.mass i) := by
  have hm_app : ∃ u, Approx F.mass u := by
    obtain ⟨u1, hu1⟩ := legalSubVal_dim (small_testable F.small) F.legal_post
    obtain ⟨u2, hu2⟩ := legalSubVal_dim (small_testable F.small) F.legal_pre
    exact approx_sub hu1 hu2
  refine x.lift_eq (fun U => U.dim) F.mass hm_app ?_
  intro a p m
  rw [sub_bot_dim, sub_zero, m.dim]

theorem moment {a : V.Sub} {p : F.index → Prop} (m : F.Marks a p) :
    R12EngineLift.Flag.liftCuts X.cut (fun b => (a ⊓ b).dim) =
      hsum (I := F.index) (fun i => if p i then x.res i * F.mass i else 0) := by
  have hm_app : ∃ u, Approx F.mass u := by
    obtain ⟨u1, hu1⟩ := legalSubVal_dim (small_testable F.small) F.legal_post
    obtain ⟨u2, hu2⟩ := legalSubVal_dim (small_testable F.small) F.legal_pre
    exact approx_sub hu1 hu2
  obtain ⟨up, hup⟩ := m.internal
  obtain ⟨um, hum⟩ := hm_app
  obtain ⟨j0, α, hI⟩ := obj_single_tok F.index
  obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload up).trans (arrTok hI (fixedTok Prop j0)))
  obtain ⟨r2, ms, hms⟩ := exists_pay ((tok_payload um).trans (arrTok (atStage hI r1) (fixedTok ℝ r1.stage)))
  let hI2 := atStage (atStage hI r1) r2
  let w_arr : Arr F.index (fixed ℝ) := pack (arrTok hI2 (fixedTok ℝ r2.stage))
    (fun k i => if ps (r2 k) i then ms k i else 0)
  have hw_pay : payload w_arr = pay r2.stage (fun k i => if ps (r2 k) i then ms k i else 0) := payPack _ _
  have hw_app : Approx (fun i => if p i then F.mass i else 0) w_arr := by
    intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI2)
    have he1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm)
    have hep : ieval up i = germ q.stage (fun k => ps (r2 (q k)) (is k)) :=
      fixedPay (evalPay (fixedTok Prop q.stage) (payAt (payAt hps.symm r2) q) his.symm)
    have hem : (ieval um i : Hy ℝ) = germ q.stage (fun k => ms (q k) (is k)) :=
      fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hms.symm q) his.symm)
    rw [he1]; dsimp only
    by_cases hpi : p i
    · rw [ite_eq_left hpi]
      have ht : ∀ᶠ k in base q.stage, ps (r2 (q k)) (is k) := by
        have htr := (hup i).mpr hpi; rw [hep, truth_germ] at htr; exact htr
      have heq : germ q.stage (fun k => if ps (r2 (q k)) (is k) then ms (q k) (is k) else 0) = ieval um i := by
        rw [hem]; exact germ_eq.mpr (ht.mono fun _ hk => ite_eq_left hk)
      rw [heq]; exact hum i
    · rw [ite_eq_right hpi]
      have hnt : ∀ᶠ k in base q.stage, ¬ ps (r2 (q k)) (is k) := by
        have htr : ¬ (∀ᶠ k in base q.stage, ps (r2 (q k)) (is k)) := by
          intro h; apply hpi; apply (hup i).mp; rw [hep, truth_germ]; exact h
        exact ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (ps (r2 (q k)) (is k)))).resolve_left htr
      have heq : germ q.stage (fun k => if ps (r2 (q k)) (is k) then ms (q k) (is k) else 0) = 0 := by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hnt.mono fun _ hk => ite_eq_right hk)
      rw [heq]; exact eqMod_refl 0
  refine (x.lift_eq (fun b => (a ⊓ b).dim) (fun i => if p i then F.mass i else 0) ⟨w_arr, hw_app⟩ ?_).trans ?_
  · intro b q n
    rw [inf_bot_eq, sub_bot_dim, sub_zero, (m.inf n).dim]
    congr 1; funext i; by_cases hq : q i <;> by_cases hp : p i <;> simp [hp, hq]
  · congr 1; funext i; split_ifs <;> simp

theorem pair : R12EngineLift.Flag.pairCuts X.cut Y.cut = hsum (I := F.index) (fun i => x.res i * y.res i * F.mass i) := by
  have hm_app : ∃ u, Approx F.mass u := by
    obtain ⟨u1, hu1⟩ := legalSubVal_dim (small_testable F.small) F.legal_post
    obtain ⟨u2, hu2⟩ := legalSubVal_dim (small_testable F.small) F.legal_pre
    exact approx_sub hu1 hu2
  obtain ⟨um, hum⟩ := hm_app
  obtain ⟨uy, huy⟩ := y.internal
  obtain ⟨w_arr, hw_arr⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨uy, rfl⟩ ⟨um, rfl⟩
  have hw_app : Approx (fun i => y.res i * F.mass i) w_arr := fun i => by
    have hmul : (ieval w_arr i : Hy ℝ) = y.val i * ieval um i := by
      have h1 : (ieval w_arr i : Hy ℝ) = ieval uy i * ieval um i := (congrFun hw_arr i).symm
      rw [h1, ← congrFun huy i]
    rw [hmul]
    change G.Tiny (y.val i * ieval um i - (y.res i).val * (F.mass i).val)
    rw [show y.val i * ieval um i - (y.res i).val * (F.mass i).val =
      (y.val i - (y.res i).val) * ieval um i + (y.res i).val * (ieval um i - (F.mass i).val) by ring]
    have hmu : G.Mod (ieval um i) := by
      have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i))
        (mod_mem (F.mass i).property)
      change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
      rwa [sub_add_cancel] at h1
    exact tiny_add (tiny_mul_mod (res_approx (y.mod i)) hmu)
      (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mem (y.res i).property))
  have hl := x.lift_eq (fun a => R12EngineLift.Flag.liftCuts Y.cut (fun b => (a ⊓ b).dim))
    (fun i => y.res i * F.mass i) ⟨w_arr, hw_app⟩ (fun {a p} m => by
      have hbot : R12EngineLift.Flag.liftCuts Y.cut (fun b => (⊥ ⊓ b).dim) = 0 := by
        unfold R12EngineLift.Flag.liftCuts
        have h0 : (fun t : Hy ℝ => (⊥ ⊓ Y.cut t).dim - (⊥ ⊓ R12EngineLift.Flag.zeroCut V t).dim) = fun _ => 0 :=
          funext fun t => by rw [bot_inf_eq, bot_inf_eq, sub_self]
        rw [h0]; exact mesh_integral_zero G
      rw [hbot, sub_zero]
      exact y.moment m)
  refine hl.trans ?_
  congr 1; funext i; ring

theorem lift_defect (h : V.Sub → G.R) (lh : LegalSubVal h) :
    R12EngineLift.Flag.liftCuts X.cut h + R12EngineLift.Flag.liftCuts X.cut (F.defect h) =
      hsum (I := F.index) (fun i => x.res i * F.step h i) := by
  have hs_app : ∃ u, Approx (F.step h) u := by
    obtain ⟨u1, hu1⟩ := lh (small_testable F.small) F.legal_post
    obtain ⟨u2, hu2⟩ := lh (small_testable F.small) F.legal_pre
    exact approx_sub hu1 hu2
  have hcomb : R12EngineLift.Flag.liftCuts X.cut (fun a => h a + F.defect h a) =
      hsum (I := F.index) (fun i => x.res i * F.step h i) := by
    refine x.lift_eq (fun a => h a + F.defect h a) (F.step h) hs_app ?_
    intro a p m
    rw [F.defect_bot h, add_zero, add_sub_right_comm]
    exact m.formula h lh
  rw [← hcomb]
  -- Additivity of `R12EngineLift.Flag.liftCuts` on `h` and `F.defect h`
  obtain ⟨b, mb, hnn, hb⟩ := x.exists_bound
  have hsupp_of (g : V.Sub → G.R) :
      Mesh.Supported (fun t => g (X.cut t) - g (R12EngineLift.Flag.zeroCut V t)) b := by
    refine ⟨mb, fun t ht => ?_⟩
    dsimp only
    have hlo : ∀ i, -b ≤ x.val i := fun i => (abs_le.mp (hb i)).1
    have hhi : ∀ i, x.val i ≤ b := fun i => (abs_le.mp (hb i)).2
    by_cases h1 : t ≤ -b
    · have hXt : X.cut t = ⊤ := by
        apply sub_eq_of_le_of_dim_ge le_top
        rw [sub_top_dim, (x.marks t).dim, ← F.sum_mass]
        have h1' : (fun i => if t ≤ x.val i then F.mass i else 0) = F.mass :=
          funext fun i => ite_eq_left (h1.trans (hlo i))
        rw [h1']
      rw [hXt, R12EngineLift.Flag.zeroCut, ite_eq_left (h1.trans (neg_nonpos.mpr hnn)), sub_self]
    · have h2 : b < t := by by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      have hXt : X.cut t = ⊥ := by
        apply (sub_eq_of_le_of_dim_ge bot_le ?_).symm
        rw [sub_bot_dim, (x.marks t).dim]
        have h2' : (fun i => if t ≤ x.val i then F.mass i else 0) = fun _ => 0 :=
          funext fun i => ite_eq_right (not_le.mpr ((hhi i).trans_lt h2))
        rw [h2', hsum_const F.small 0, mul_zero]
      rw [hXt, R12EngineLift.Flag.zeroCut, ite_eq_right (not_le.mpr (hnn.trans_lt h2)), sub_self]
  have lX : LegalFam (fun t : fixed ℝ => (X.cut t).zone) := fun Q r => ErXtrClean.legal_iff.mp X.legal Q r
  have ldef : LegalSubVal (F.defect h) := by
    intro I tI u hu
    -- `F.defect h (u i) = hsum_j gap h (F.pre j) (F.post j ⊓ u i)`
    let P := ProdObj I F.index
    have tP : Testable P := testable_prod tI (small_testable F.small)
    have lpre : LegalFam (fun p : P => (F.pre (right p)).zone) := fun Q r => by
      obtain ⟨v, hv⟩ := legalMap_of_internal in_right Q r
      have hp := F.legal_pre Q v
      convert hp using 1; funext q; exact congrArg (fun z => Law.code (F.pre z).zone) (congrFun hv q)
    have lpa : LegalFam (fun p : P => (F.post (right p) ⊓ u (left p)).zone) := fun Q r => by
      obtain ⟨v1, hv1⟩ := legalMap_of_internal in_right Q r
      obtain ⟨v2, hv2⟩ := legalMap_of_internal in_left Q r
      have h1 : C.zoneSpace.plot (I := Q) (fun q => Law.code (F.post (right (ieval r q))).zone) := by
        have hp := F.legal_post Q v1; convert hp using 1; funext q; exact congrArg (fun z => Law.code (F.post z).zone) (congrFun hv1 q)
      have h2 : C.zoneSpace.plot (I := Q) (fun q => Law.code (u (left (ieval r q))).zone) := by
        have hp := hu Q v2; convert hp using 1; funext q; exact congrArg (fun z => Law.code (u z).zone) (congrFun hv2 q)
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) h1 h2
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have linf : LegalFam (fun p : P => (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p))).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (lpre Q r) (lpa Q r)
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have lsup : LegalFam (fun p : P => (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p))).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (lpre Q r) (lpa Q r)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
    obtain ⟨u1, hu1⟩ := lh tP linf
    obtain ⟨u2, hu2⟩ := lh tP lsup
    obtain ⟨u3, hu3⟩ := lh tP lpre
    obtain ⟨u4, hu4⟩ := lh tP lpa
    obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
    have hw1a : Approx (fun p : P => h (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p))) +
        h (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p)))) w1 := fun p => by
      change G.Tiny (ieval w1 p -
        ((h (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p)))).val +
          (h (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p)))).val))
      have hwp : (ieval w1 p : Hy ℝ) = (ieval u1 p : Hy ℝ) + (ieval u2 p : Hy ℝ) := (congrFun hw1 p).symm
      rw [hwp, show (ieval u1 p : Hy ℝ) + ieval u2 p -
          ((h (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p)))).val +
            (h (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p)))).val) =
        (ieval u1 p - (h (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p)))).val) +
        (ieval u2 p - (h (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p)))).val) by ring]
      exact tiny_add (hu1 p) (hu2 p)
    obtain ⟨w2, hw2⟩ := approx_sub hw1a hu3
    obtain ⟨w3, hw3⟩ := approx_sub hw2 hu4
    -- Sum `w3` over `F.index` fiberwise at a common stage via direct product coordinates!
    obtain ⟨j0, α, β, hI, hF⟩ := obj_pair_tok I F.index
    let proj1 : Arr P I := pack (arrTok (prodTok hI hF) hI) (fun _ x => x.1)
    let proj2 : Arr P F.index := pack (arrTok (prodTok hI hF) hF) (fun _ x => x.2)
    have hproj1_pay : payload proj1 = pay j0 (fun _ (x : α _ × β _) => x.1) := payPack _ _
    have hproj2_pay : payload proj2 = pay j0 (fun _ (x : α _ × β _) => x.2) := payPack _ _
    obtain ⟨w3', hw3'⟩ := internalComp (f := fun p : P => zip (ieval proj1 p) (ieval proj2 p))
      ⟨w3, rfl⟩ (in_zip ⟨proj1, rfl⟩ ⟨proj2, rfl⟩)
    obtain ⟨r, gs, hgs⟩ := exists_pay ((tok_payload w3').trans (arrTok (prodTok hI hF) (fixedTok ℝ j0)))
    let hIr := atStage hI r
    let hFr := atStage hF r
    let sumArr : Arr I (fixed ℝ) := pack (arrTok hIr (fixedTok ℝ r.stage))
      (fun k (a : α (r k)) => ∑' b : β (r k), gs k (a, b))
    have hsumArr_pay : payload sumArr = pay r.stage (fun k (a : α (r k)) => ∑' b : β (r k), gs k (a, b)) :=
      payPack _ _
    refine ⟨sumArr, fun i => ?_⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hIr)
    have hfe := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hsumArr_pay q) his.symm)
    let fib : Arr F.index (fixed ℝ) := pack (arrTok (atStage hFr q) (fixedTok ℝ q.stage))
      (fun k (b : β (r (q k))) => gs (q k) (is k, b))
    have hfib_pay : payload fib = pay q.stage (fun k (b : β (r (q k))) => gs (q k) (is k, b)) := payPack _ _
    have hfib : Approx (fun j : F.index => gap h (F.pre j) (F.post j ⊓ u i)) fib := fun j => by
      obtain ⟨q', js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hFr q))
      have he1 := fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt hfib_pay q') hjs.symm)
      let p_elt : P := pack (prodTok (atStage (atStage hIr q) q') (atStage (atStage hFr q) q'))
        (fun k => (is (q' k), js k))
      have hp_pay : payload p_elt = pay q'.stage (fun k => (is (q' k), js k)) := payPack _ _
      have hp1 : ieval proj1 p_elt = i := payload_inj <|
        (evalPay (atStage (atStage hIr q) q') (payAt (payAt (payAt hproj1_pay r) q) q') hp_pay).trans
          (payAt his.symm q').symm
      have hp2 : ieval proj2 p_elt = j := payload_inj <|
        (evalPay (atStage (atStage hFr q) q') (payAt (payAt (payAt hproj2_pay r) q) q') hp_pay).trans hjs
      have he2 : (ieval w3 (zip i j) : Hy ℝ) = germ q'.stage (fun k => gs (q (q' k)) (is (q' k), js k)) := by
        rw [← hp1, ← hp2, congrFun hw3' p_elt]
        exact fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt (payAt hgs.symm q) q') hp_pay)
      have h3 := hw3 (zip i j)
      simp only [left_zip, right_zip] at h3
      rw [he1, ← he2]; exact h3
    have hsum_eq : sumInternal fib = ieval sumArr i := by
      rw [sumAt (atStage hFr q) hfib_pay, hfe]
    have hdef_eq : F.defect h (u i) = ScaleExt.res G (sumInternal fib) := Approx.hsum_eq F.small hfib
    dsimp only
    rw [hdef_eq, hsum_eq]
    exact res_approx (by rw [← hsum_eq]; exact Approx.sum_mod F.small hfib)
  obtain ⟨uh, huh⟩ := mesh_represents_of_legalSubVal lX lh mb hnn
  obtain ⟨ud, hud⟩ := mesh_represents_of_legalSubVal lX ldef mb hnn
  have hadd := mesh_integral_add (hsupp_of h) (hsupp_of (F.defect h)) huh hud
  unfold R12EngineLift.Flag.liftCuts
  rw [← hadd]
  congr 1; funext t; ring

theorem Ordered.lift {x : Code F X} (o : x.Ordered) (h : V.Sub → G.R) (lh : LegalSubVal h) :
    R12EngineLift.Flag.liftCuts X.cut h = hsum (I := F.index) (fun i => x.res i * F.step h i) := by
  have h1 := x.lift_defect h lh
  have hzero : R12EngineLift.Flag.liftCuts X.cut (F.defect h) = 0 := by
    unfold R12EngineLift.Flag.liftCuts
    have h0 : (fun t => F.defect h (X.cut t) - F.defect h (R12EngineLift.Flag.zeroCut V t)) = fun _ => 0 := funext fun t => by
      rw [o.defect_zero h t, R12EngineLift.Flag.zeroCut]
      split_ifs <;> simp [F.defect_top h, F.defect_bot h]
    rw [h0]; exact mesh_integral_zero G
  rw [hzero, add_zero] at h1
  exact h1

theorem lift_add (o : (x.add y).Ordered) (h : V.Sub → G.R) (lh : LegalSubVal h) :
    R12EngineLift.Flag.liftCuts (flagAdd X Y).cut h =
      (R12EngineLift.Flag.liftCuts X.cut h + R12EngineLift.Flag.liftCuts X.cut (F.defect h)) +
      (R12EngineLift.Flag.liftCuts Y.cut h + R12EngineLift.Flag.liftCuts Y.cut (F.defect h)) := by
  rw [o.lift h lh, x.lift_defect h lh, y.lift_defect h lh]
  have hs_app : ∃ u, Approx (F.step h) u := by
    obtain ⟨u1, hu1⟩ := lh (small_testable F.small) F.legal_post
    obtain ⟨u2, hu2⟩ := lh (small_testable F.small) F.legal_pre
    exact approx_sub hu1 hu2
  obtain ⟨us, hus⟩ := hs_app
  have hmul_app (z : Code F X) : ∃ u, Approx (fun i => z.res i * F.step h i) u := by
    obtain ⟨uz, huz⟩ := z.internal
    obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨uz, rfl⟩ ⟨us, rfl⟩
    refine ⟨w, fun i => ?_⟩
    have hm : (ieval w i : Hy ℝ) = z.val i * ieval us i := by
      have h1 : (ieval w i : Hy ℝ) = ieval uz i * ieval us i := (congrFun hw i).symm
      rw [h1, ← congrFun huz i]
    rw [hm]
    change G.Tiny (z.val i * ieval us i - (z.res i).val * (F.step h i).val)
    rw [show z.val i * ieval us i - (z.res i).val * (F.step h i).val =
      (z.val i - (z.res i).val) * ieval us i + (z.res i).val * (ieval us i - (F.step h i).val) by ring]
    have hms : G.Mod (ieval us i) := by
      have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval us i - (F.step h i).val) from hus i))
        (mod_mem (F.step h i).property)
      change G.Mod (ieval us i - (F.step h i).val + (F.step h i).val) at h1
      rwa [sub_add_cancel] at h1
    exact tiny_add (tiny_mul_mod (res_approx (z.mod i)) hms)
      (by rw [mul_comm]; exact tiny_mul_mod (hus i) (mod_mem (z.res i).property))
  have hmul_appY : ∃ u, Approx (fun i => y.res i * F.step h i) u := by
    obtain ⟨uy, huy⟩ := y.internal
    obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨uy, rfl⟩ ⟨us, rfl⟩
    refine ⟨w, fun i => ?_⟩
    have hm : (ieval w i : Hy ℝ) = y.val i * ieval us i := by
      have h1 : (ieval w i : Hy ℝ) = ieval uy i * ieval us i := (congrFun hw i).symm
      rw [h1, ← congrFun huy i]
    rw [hm]
    change G.Tiny (y.val i * ieval us i - (y.res i).val * (F.step h i).val)
    rw [show y.val i * ieval us i - (y.res i).val * (F.step h i).val =
      (y.val i - (y.res i).val) * ieval us i + (y.res i).val * (ieval us i - (F.step h i).val) by ring]
    have hms : G.Mod (ieval us i) := by
      have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval us i - (F.step h i).val) from hus i))
        (mod_mem (F.step h i).property)
      change G.Mod (ieval us i - (F.step h i).val + (F.step h i).val) at h1
      rwa [sub_add_cancel] at h1
    exact tiny_add (tiny_mul_mod (res_approx (y.mod i)) hms)
      (by rw [mul_comm]; exact tiny_mul_mod (hus i) (mod_mem (y.res i).property))
  rw [← hsum_add F.small (hmul_app x) hmul_appY]
  congr 1; funext i
  have hr : (x.add y).res i = x.res i + y.res i := res_add_of_mod (x.mod i) (y.mod i)
  rw [hr, add_mul]

end Code
end Frame
end FrameDef


end FrameMetric

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
