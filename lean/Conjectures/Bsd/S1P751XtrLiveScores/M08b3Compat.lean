import Conjectures.Bsd.S1P751XtrLiveScores.M08b2LaunchAnchor

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Compatibility bridge for `FrameMetric`, `pay_heq_of_eq`, `LegalResidue`,
   and `flagRescore` helpers used across `M08c–M09b3`. -/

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
open W3.XTR (Temp hpermApply)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore
open scoped Classical

namespace FrameMetric
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

def frame_one (X : Flag V) : Σ F : Frame V, F.Code X :=
  let h := flagOrderedFrame X
  ⟨h.choose, h.choose_spec.choose⟩

def frame_two (X Y : Flag V) : Σ F : Frame V, F.Code X × F.Code Y :=
  let h := flagFrame X Y
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩

def codeConst (F : Frame V) (a : Hy ℝ) (ma : G.Mod a) : F.Code (flagConst V a ma) :=
  Frame.Code.const F a ma

def codeZero (F : Frame V) : F.Code (flagZero V) :=
  Frame.Code.zero F

def codeShift {F : Frame V} {X : Flag V} (x : F.Code X) (a : Hy ℝ) (ma : G.Mod a) :
    F.Code (flagShift X a ma) :=
  x.shift a ma

def codeRescore {F : Frame V} {X : Flag V} (x : F.Code X)
    (f : Hy ℝ → Hy ℝ) (hf_mono : Monotone f) (hf_mod : ∀ {u}, G.Mod u → G.Mod (f u))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a →
      IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))) :
    F.Code (flagRescore X f hf_mono hf_mod hf_int) :=
  x.combine x (fun u _ => f u) ⟨fun h _ => hf_mono h, fun h _ => hf_mod h, fun P a _ ha _ => hf_int P a ha⟩

theorem code_const_val {F : Frame V} (a : Hy ℝ) (ma : G.Mod a) (i : F.index) :
    (codeConst F a ma).res i = res G a := rfl

theorem code_zero_val_canonical {F : Frame V} (i : F.index) :
    (codeZero F).res i = 0 := res_zero G

theorem flag_pair_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    R12EngineLift.Flag.pairCuts X.cut Y.cut = hsum (I := F.index) (fun i => x.res i * y.res i * F.mass i) :=
  x.pair y

theorem flag_tail_sq_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y)
    {a : Hy ℝ} (ma : G.Mod a) :
    X.tail Y (res G a) ^ 2 = hsum (I := F.index) (fun i => max (x.res i + res G a - y.res i) 0 ^ 2 * F.mass i) :=
  GradeOps.flagTail_sq_code x y (res G a)

private theorem res_mul_tiny {G : Scale} (a b : G.R) : G.Tiny (a.val * b.val - (a * b).val) := by
  have h : G.Tiny (a.val * b.val - (res G (a.val * b.val)).val) :=
    res_approx (mod_mul (mod_mem a.property) (mod_mem b.property))
  have heq : res G (a.val * b.val) = a * b :=
    (res_mul_of_mod (mod_mem a.property) (mod_mem b.property)).trans (congrArg₂ (· * ·) (res_val a) (res_val b))
  rwa [heq] at h

private theorem res_sub_tiny {G : Scale} (a b : G.R) : G.Tiny (a.val - b.val - (a - b).val) := by
  have h : G.Tiny (a.val - b.val - (res G (a.val - b.val)).val) :=
    res_approx (mod_sub (mod_mem a.property) (mod_mem b.property))
  have heq : res G (a.val - b.val) = a - b :=
    (res_sub_of_mod (mod_mem a.property) (mod_mem b.property)).trans (congrArg₂ (· - ·) (res_val a) (res_val b))
  rwa [heq] at h

private theorem res_sq_tiny {G : Scale} (a : G.R) : G.Tiny (a.val ^ 2 - (a ^ 2).val) := by
  have h : G.Tiny (a.val ^ 2 - (res G (a.val ^ 2)).val) :=
    res_approx (mod_pow2 (mod_mem a.property))
  have heq : res G (a.val ^ 2) = a ^ 2 :=
    (res_pow2_of_mod (mod_mem a.property)).trans (congrArg (· ^ 2) (res_val a))
  rwa [heq] at h

theorem frame_mul_res_mul_mass_approx (F : Frame V) {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    ∃ u, Approx (I := F.index) (fun i => x.res i * y.res i * F.mass i) u := by
  have hma : ∃ u, Approx F.mass u :=
    approx_sub (legalSubVal_dim (small_testable F.small) F.legal_post)
      (legalSubVal_dim (small_testable F.small) F.legal_pre)
  obtain ⟨um, hum⟩ := hma
  obtain ⟨ua, hua⟩ := x.internal; obtain ⟨ub, hub⟩ := y.internal
  obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨ua, rfl⟩ ⟨ub, rfl⟩
  obtain ⟨w2, hw2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨w1, rfl⟩ ⟨um, rfl⟩
  refine ⟨w2, fun i => ?_⟩
  have hm : (ieval w2 i : Hy ℝ) = x.val i * y.val i * ieval um i := by
    rw [(congrFun hw2 i).symm, (congrFun hw1 i).symm, ← congrFun hua i, ← congrFun hub i]; rfl
  rw [hm]
  have hmu : G.Mod (ieval um i) := by
    have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i)) (mod_mem (F.mass i).property)
    change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
    rwa [sub_add_cancel] at h1
  have h1 : G.Tiny (x.val i * y.val i - (x.res i).val * (y.res i).val) := by
    rw [show x.val i * y.val i - (x.res i).val * (y.res i).val =
      (x.val i - (x.res i).val) * y.val i + (x.res i).val * (y.val i - (y.res i).val) by ring]
    exact tiny_add (tiny_mul_mod (res_approx (x.mod i)) (y.mod i))
      (by rw [mul_comm]; exact tiny_mul_mod (res_approx (y.mod i)) (mod_mem (x.res i).property))
  have hprod : G.Tiny (x.val i * y.val i * ieval um i - (x.res i * y.res i).val * (F.mass i).val) := by
    have h1' : G.Tiny (x.val i * y.val i - (x.res i * y.res i).val) := by
      have hs := tiny_add h1 (res_mul_tiny (x.res i) (y.res i))
      rwa [sub_add_sub_cancel] at hs
    rw [show x.val i * y.val i * ieval um i - (x.res i * y.res i).val * (F.mass i).val =
      (x.val i * y.val i - (x.res i * y.res i).val) * ieval um i +
      (x.res i * y.res i).val * (ieval um i - (F.mass i).val) by ring]
    exact tiny_add (tiny_mul_mod h1' hmu) (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mem (x.res i * y.res i).property))
  have htot := tiny_add hprod (res_mul_tiny (x.res i * y.res i) (F.mass i))
  rwa [sub_add_sub_cancel] at htot

theorem frame_sq_sub_mul_mass_approx (F : Frame V) {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    ∃ u, Approx (I := F.index) (fun i => (x.res i - y.res i) ^ 2 * F.mass i) u := by
  have hma : ∃ u, Approx F.mass u :=
    approx_sub (legalSubVal_dim (small_testable F.small) F.legal_post)
      (legalSubVal_dim (small_testable F.small) F.legal_pre)
  obtain ⟨um, hum⟩ := hma
  obtain ⟨ua, hua⟩ := x.internal; obtain ⟨ub, hub⟩ := y.internal
  obtain ⟨wd, hwd⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => (p - q) ^ 2) ⟨ua, rfl⟩ ⟨ub, rfl⟩
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨wd, rfl⟩ ⟨um, rfl⟩
  refine ⟨w, fun i => ?_⟩
  have hm : (ieval w i : Hy ℝ) = (x.val i - y.val i) ^ 2 * ieval um i := by
    have h1 : (ieval w i : Hy ℝ) = ieval wd i * ieval um i := (congrFun hw i).symm
    have h2 : (ieval wd i : Hy ℝ) = (ieval ua i - ieval ub i) ^ 2 := by
      have h0 := (congrFun hwd i).symm
      obtain ⟨j, fa, fb, hfa, hfb⟩ := hy_pair_germ (ieval ua i) (ieval ub i)
      rw [← hfa, ← hfb] at h0 ⊢
      rw [hyMap₂_germ] at h0
      rw [h0, sq]
      change _ = hyMap₂ (fun p q : ℝ => p * q) (hyMap₂ (fun p q : ℝ => p - q) _ _) (hyMap₂ (fun p q : ℝ => p - q) _ _)
      rw [hyMap₂_germ (fun p q : ℝ => p - q), hyMap₂_germ (fun p q : ℝ => p * q)]
      exact germ_eq.mpr (Eventually.of_forall fun k => by ring)
    rw [h1, h2, ← congrFun hua i, ← congrFun hub i]
  rw [hm]
  have hmu : G.Mod (ieval um i) := by
    have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i)) (mod_mem (F.mass i).property)
    change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
    rwa [sub_add_cancel] at h1
  have hdiff : G.Tiny ((x.val i - y.val i) - (x.res i - y.res i).val) := by
    have h1 : G.Tiny ((x.val i - y.val i) - ((x.res i).val - (y.res i).val)) := by
      rw [show (x.val i - y.val i) - ((x.res i).val - (y.res i).val) =
        (x.val i - (x.res i).val) + -(y.val i - (y.res i).val) by ring]
      exact tiny_add (res_approx (x.mod i)) (tiny_neg (res_approx (y.mod i)))
    have hs := tiny_add h1 (res_sub_tiny (x.res i) (y.res i))
    rwa [sub_add_sub_cancel] at hs
  have hsq : G.Tiny ((x.val i - y.val i) ^ 2 - ((x.res i - y.res i) ^ 2).val) := by
    have h1 : G.Tiny ((x.val i - y.val i) ^ 2 - (x.res i - y.res i).val ^ 2) := by
      rw [show (x.val i - y.val i) ^ 2 - (x.res i - y.res i).val ^ 2 =
        ((x.val i - y.val i) - (x.res i - y.res i).val) * ((x.val i - y.val i) + (x.res i - y.res i).val) by ring]
      exact tiny_mul_mod hdiff (mod_add (mod_sub (x.mod i) (y.mod i)) (mod_mem (x.res i - y.res i).property))
    have hs := tiny_add h1 (res_sq_tiny (x.res i - y.res i))
    rwa [sub_add_sub_cancel] at hs
  have hprod : G.Tiny ((x.val i - y.val i) ^ 2 * ieval um i - ((x.res i - y.res i) ^ 2).val * (F.mass i).val) := by
    rw [show (x.val i - y.val i) ^ 2 * ieval um i - ((x.res i - y.res i) ^ 2).val * (F.mass i).val =
      ((x.val i - y.val i) ^ 2 - ((x.res i - y.res i) ^ 2).val) * ieval um i +
      ((x.res i - y.res i) ^ 2).val * (ieval um i - (F.mass i).val) by ring]
    exact tiny_add (tiny_mul_mod hsq hmu) (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mem ((x.res i - y.res i) ^ 2).property))
  have htot := tiny_add hprod (res_mul_tiny ((x.res i - y.res i) ^ 2) (F.mass i))
  rwa [sub_add_sub_cancel] at htot

end FrameMetric

section CompatHelpers

private theorem d_val_heq {A B : Type} {a : A} {b : B}
    (h : GermKit.D.mk A a = GermKit.D.mk B b) : HEq a b := by
  cases h; exact HEq.rfl

theorem pay_heq_of_eq {s : Stage} {α β : Sample → Type}
    {u : ∀ k, α k} {v : ∀ k, β k}
    (h : GermKit.pay s u = GermKit.pay s v) :
    ∀ᶠ k in base s, HEq (u k) (v k) :=
  (GermKit.geq.mp h).mono fun _ hk => d_val_heq hk

theorem flagRescore_comp {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
    (X : Flag V)
    {f g : Hy ℝ → Hy ℝ} (hf_m : Monotone f) (hg_m : Monotone g)
    (hf_mod : ∀ {x}, G.Mod x → G.Mod (f x)) (hg_mod : ∀ {x}, G.Mod x → G.Mod (g x))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p)))
    (hg_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => g (a p))) :
    flagRescore (flagRescore X f hf_m hf_mod hf_int) g hg_m hg_mod hg_int =
      flagRescore X (fun x => g (f x)) (hg_m.comp hf_m) (fun h => hg_mod (hf_mod h))
        (fun P a ha => hg_int P (fun p => f (a p)) (hf_int P a ha)) := by
  apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · exact cut_flagRescore_le.mpr fun y hy => cut_flagRescore_le.mpr fun x hx =>
      le_cut_flagRescore (hy.trans (hg_m hx))
  · exact cut_flagRescore_le.mpr fun x hx =>
      (le_cut_flagRescore (a := x) (t := f x) le_rfl).trans (le_cut_flagRescore (a := f x) (t := t) hx)

theorem flagRescore_id {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
    (X : Flag V) :
    flagRescore X id monotone_id (fun h => h) (fun _ _ ha => ha) = X := by
  apply R12EngineLift.Flag.ext; intro t
  exact cut_flagRescore_of fun _ => Iff.rfl

theorem flagRescore_zero {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
    {f : Hy ℝ → Hy ℝ} (hf_m : Monotone f) (hf_mod : ∀ {x}, G.Mod x → G.Mod (f x))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))) :
    flagRescore (flagZero V) f hf_m hf_mod hf_int = flagConst V (f 0) (hf_mod (mod_zero G)) := by
  apply R12EngineLift.Flag.ext; intro t
  change (flagRescore (flagZero V) f hf_m hf_mod hf_int).cut t = if t ≤ f 0 then ⊤ else ⊥
  by_cases h : t ≤ f 0
  · rw [ite_eq_left h]
    apply le_antisymm le_top
    have h0 : (flagZero V).cut 0 = ⊤ := by change (if (0 : Hy ℝ) ≤ 0 then ⊤ else ⊥) = ⊤; rw [ite_eq_left le_rfl]
    rw [← h0]; exact le_cut_flagRescore h
  · rw [ite_eq_right h]
    apply le_antisymm _ bot_le
    refine cut_flagRescore_le.mpr fun a ha => ?_
    have ha0 : ¬ a ≤ 0 := fun hle => h (ha.trans (hf_m hle))
    change (if a ≤ 0 then ⊤ else ⊥) ≤ ⊥
    rw [ite_eq_right ha0]

theorem flagRescore_within {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
    (X : Flag V) {f : Hy ℝ → Hy ℝ} (hf_m : Monotone f) (hf_mod : ∀ {x}, G.Mod x → G.Mod (f x))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p)))
    {lo hi : Hy ℝ} (hlo : ∀ x, lo ≤ f x) (hhi : ∀ x, f x ≤ hi) :
    (flagRescore X f hf_m hf_mod hf_int).Within lo hi := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · apply le_antisymm le_top
    have hlow : X.cut (-W1.horizonH) = ⊤ := R12EngineLift.XTR.Lab.horizon_low (C := C) X
    rw [← hlow]; exact le_cut_flagRescore (ht.trans (hlo _))
  · apply le_antisymm _ bot_le
    refine cut_flagRescore_le.mpr fun a ha => ?_
    exact absurd (ha.trans (hhi a)) (not_le.mpr ht)

theorem flagRescore_cut_scale {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
    (X : Flag V) {c : Hy ℝ} (hc : 0 < c) (mc : G.Mod c)
    (hmono : Monotone (fun x => c * x))
    (hmod : ∀ {x}, G.Mod x → G.Mod (c * x))
    (hint : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a → IsInternal (A := P.obj) (B := fixed ℝ) (fun p => c * a p))
    (t : Hy ℝ) :
    (flagRescore X (fun x => c * x) hmono hmod hint).cut t = X.cut (t / c) :=
  cut_flagRescore_of fun u => (div_le_iff₀' hc).symm

theorem legalResidue_of_approx {H : Scale} {Ω : Obj.{0}} {f : Ω → H.R}
    (hf : ∃ w, Approx (I := Ω) f w) :
    ErXtrClean.XTR.Player.LegalResidue f := by
  obtain ⟨w, hw⟩ := hf
  intro Q u
  refine ⟨fun q => ieval w (ieval u q), internalComp ⟨w, rfl⟩ ⟨u, rfl⟩, fun q => ?_⟩
  have hq := hw (ieval u q)
  have hm : H.Mod (ieval w (ieval u q)) := by
    have h1 := mod_add (mod_of_tiny hq) (mod_mem (f (ieval u q)).property)
    change H.Mod ((ieval w (ieval u q) - (f (ieval u q)).val) + (f (ieval u q)).val) at h1
    rwa [sub_add_cancel] at h1
  refine ⟨hm, ?_⟩
  have ht : H.Tiny ((res H (ieval w (ieval u q))).val - (f (ieval u q)).val) := by
    rw [show (res H (ieval w (ieval u q))).val - (f (ieval u q)).val =
      -(ieval w (ieval u q) - (res H (ieval w (ieval u q))).val) + (ieval w (ieval u q) - (f (ieval u q)).val) by ring]
    exact tiny_add (tiny_neg (res_approx hm)) hq
  symm
  by_contra hne
  have hnz : (res H (ieval w (ieval u q)) - f (ieval u q)).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Subtype.ext h0))
  exact nontiny_mem (res H (ieval w (ieval u q)) - f (ieval u q)).property hnz ht

theorem ray_tail2_cutTail_legal {H : Scale} {μ : Sig H} {E : HXSysGlobal H μ} [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : E.Obj} {pos : 0 < V.dim}
    {I : Obj.{0}} (F : Temp I → (room Ω pos).Ray) (v w : Temp I) (a : Hy ℝ) :
    ErXtrClean.XTR.Player.LegalResidue
      (R12EngineLift.XTR.Player.cutTail (fun u x => (F u x).cut) v w a) := by
  have heq : R12EngineLift.XTR.Player.cutTail (fun u x => (F u x).cut) v w a =
      fun x => (F v x).tail (F w x) (res H a) ^ 2 := funext fun _ => rfl
  rw [heq]
  exact legalResidue_of_approx ((room Ω pos).ray_tail2_approx (F v) (F w) (res H a))

theorem ray_move_approx_legal {H : Scale} {μ : Sig H} {E : HXSysGlobal H μ} [EngineHxLaws E]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : E.Obj} {pos : 0 < V.dim}
    {I : Obj.{0}} (F : Temp I → (room Ω pos).Ray) (p : HPerm Ω) (v w : Temp I) :
    ErXtrClean.XTR.Player.LegalResidue
      (R12EngineLift.XTR.Player.cutMove (fun u x => (F u x).cut) p v w) := by
  have heq : R12EngineLift.XTR.Player.cutMove (fun u x => (F u x).cut) p v w =
      fun x => ((F v).pull p x).d (F w x) ^ 2 := funext fun _ => rfl
  rw [heq]
  exact legalResidue_of_approx ((room Ω pos).ray_d2_approx ((F v).pull p) (F w))

theorem approx_ravg_right {G : Scale} {I Ω : Obj.{0}} [HFinite Ω] [Nonempty Ω]
    {f : ProdObj I Ω → G.R} (hf : ∃ u, Approx (I := ProdObj I Ω) f u) :
    ∃ w, Approx (I := I) (fun i => ErXtrClean.ravg (fun j : Ω => f (ipair i j))) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨φ, hφ⟩ := StackOps.internal_ipair (in_left (I := I) (J := Ω)) (in_right (I := I) (J := Ω))
  obtain ⟨v, hv⟩ := internalComp ⟨u, rfl⟩ ⟨φ, rfl⟩
  refine approx_ravg_of_pair (I := I) (Ω := Ω) (f := fun i j => f (ipair i j)) ⟨v, fun p => ?_⟩
  rw [← congrFun hv p, ← congrFun hφ p]
  exact hu (ipair (left p) (right p))

theorem ravg_eq_hsum_div {G : Scale} {I : Obj.{0}} (sm : G.Small I) [HFinite I] [Nonempty I]
    {f : I → G.R} (hf : ∃ u, Approx (I := I) f u) :
    ErXtrClean.ravg f = hsum (I := I) f / res G (hnatToReal (hcard I)) := by
  obtain ⟨u, hu⟩ := hf
  have h := hsum_eq_card_mul_ravg sm hu
  have hpos : (0 : G.R) < res G (hnatToReal (hcard I)) := by
    have h1 : (1 : Hy ℝ) ≤ hnatToReal (hcard I) := by
      have hc : (1 : Hy ℕ) ≤ hcard I := by
        obtain ⟨i0⟩ := ‹Nonempty I›
        obtain ⟨j, α, hI⟩ := obj_single_tok I
        obtain ⟨q, x0, _⟩ := exists_pay ((tok_payload i0).trans hI)
        rw [cardAt (atStage hI q), show (1 : Hy ℕ) = germ q.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
        refine (hyPred₂_iff (· ≤ ·)).mpr (((finiteAt (atStage hI q)).mp ‹HFinite I›.out).mono fun k hk => ?_)
        let _ := hk; let _ := Fintype.ofFinite (α (q k))
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨x0 k⟩
      have hr := real_le_iff.mpr hc
      rwa [real_one_nat] at hr
    have h1r : (1 : G.R) ≤ res G (hnatToReal (hcard I)) := by
      rw [← res_one G]; exact res_mono (mod_one G) sm.2 h1
    linarith only [h1r]
  rw [eq_div_iff hpos.ne', mul_comm]; exact h.symm

end CompatHelpers

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
