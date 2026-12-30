import Conjectures.Bsd.S1P751XtrLiveScores.M06aDitherCore

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Dither Send, Fix, and Codec (transport from random sectors in V to a fixed
   amplified sector in t.Deck V), plus Stack closure properties (iso, sector,
   power, sectors) for HXSysGlobal. -/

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
open SubOps HomOps PiOps SectorOps FrameMetric LabCore LabCore.Lab DitherCore
open scoped Classical

namespace DitherCore.Tilt
abbrev Key {G : Scale} (t : Tilt G) (Ω : Obj.{0}) : Obj.{0} := Arr t.Col (ProdObj Coin Ω)
end DitherCore.Tilt

namespace DitherCodec

variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V W : C.Obj}

private theorem sub_ext {X : C.Obj} {U W : X.Sub} (h : U.zone = W.zone) : U = W := by
  cases U; cases W; cases h; rfl

private theorem sub_sup_inf_assoc {X : C.Obj} {A B C' : X.Sub} (h : A ≤ C') :
    (A ⊔ B) ⊓ C' = A ⊔ (B ⊓ C') := by
  have hle : A ⊔ (B ⊓ C') ≤ (A ⊔ B) ⊓ C' :=
    sup_le (le_inf le_sup_left h) (inf_le_inf le_sup_right le_rfl)
  symm; apply sub_eq_of_le_of_dim_ge hle
  have h1 := sub_dim_inf_add_sup A (B ⊓ C')
  have h2 := sub_dim_inf_add_sup (A ⊔ B) C'
  have h3 := sub_dim_inf_add_sup A B
  have h4 := sub_dim_inf_add_sup B C'
  have h5 : A ⊓ (B ⊓ C') = A ⊓ B := by
    rw [← inf_assoc, inf_comm A B, inf_assoc, inf_eq_left.mpr h, inf_comm]
  have h6 : (A ⊔ B) ⊔ C' = B ⊔ C' := by
    rw [sup_assoc, sup_comm B C', ← sup_assoc, sup_eq_right.mpr h, sup_comm]
  rw [h5] at h1; rw [h6] at h2
  linarith only [h1, h2, h3, h4]

private theorem subPi_mono {I : Obj.{0}} (sm : G.Small I) {U W : I → V.Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hW : LegalFam (fun i => (W i).zone))
    (h : ∀ i, U i ≤ W i) :
    subPi sm (HXSysGlobal.Obj.legal_const V) U hU ≤ subPi sm (HXSysGlobal.Obj.legal_const V) W hW := by
  apply Sub.cut5_zone_le.mp; apply subzone_top; intro x hx
  have hV : LegalFam (fun _ : I => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  exact (C.repr_pi (s := ⊤) sm sm hV hW x).mpr fun i =>
    (Sub.cut5_zone_le.mpr (h i)) ⊤ (((C.repr_pi (s := ⊤) sm sm hV hU x).mp hx) i)

private theorem subPi_congr {I : Obj.{0}} (sm : G.Small I) {U W : I → V.Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hW : LegalFam (fun i => (W i).zone))
    (h : ∀ i, U i = W i) :
    subPi sm (HXSysGlobal.Obj.legal_const V) U hU = subPi sm (HXSysGlobal.Obj.legal_const V) W hW := by
  have heq : U = W := funext h; subst heq; rfl

private theorem mod_of_eqMod {x y : Hy ℝ} (h : G.EqMod x y) (my : G.Mod y) : G.Mod x := by
  have ht : G.Mod (x - y) := mod_iff.mpr ⟨0, by
    rw [pow_zero]
    have h0 := tiny_iff.mp h 0
    rw [pow_zero, inv_one] at h0
    exact h0.le⟩
  rw [show x = (x - y) + y by ring]
  exact mod_add ht my

private theorem res_eq_of_eqMod {x : Hy ℝ} {y : G.R} (h : G.EqMod x y.val) : res G x = y := by
  have mx : G.Mod x := mod_of_eqMod h (mod_mem y.property)
  have ht : G.Tiny ((res G x).val - y.val) := by
    rw [show (res G x).val - y.val = -(x - (res G x).val) + (x - y.val) by ring]
    exact tiny_add (tiny_neg (res_approx mx)) h
  by_contra hne
  have hnz : (res G x - y).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Subtype.ext h0))
  exact nontiny_mem (res G x - y).property hnz ht

/-! ## 1. WireMap image/preimage legality and `send` -/

theorem Hom.wireMap_preimage_zone (f : WireMap V W) (U : W.Sub) :
    (f.hom.preimage U).zone =
      C.imageZone (C.cutZone (C.prodZone V.num U.zone) (Descends.equation V W f.op))
        (Knobs.fst V.wire W.wire) := by
  apply C.ext; ext x
  rw [C.repr_image]
  constructor
  · intro hx
    have hnum : x ∈ C.repr ⊤ V.num := (f.hom.preimage U).hi ⊤ hx
    have hmem : (f.hom.preimage U).contains (V.view x hnum) := (Sub.view_mem _ hnum).mpr hx
    have hfx : U.contains (f.hom (V.view x hnum)) := (Hom.mem_preimage f.hom U _).mp hmem
    have hfx' : C.act f.op x ∈ C.repr ⊤ U.zone := (Sub.view_mem U (f.n hnum)).mp hfx
    refine ⟨C.pairPin x (C.act f.op x), ?_, C.fst_pairPin x (C.act f.op x)⟩
    rw [C.repr_cut, C.repr_prod, Descends.eqn, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hnum, hfx'⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rw [C.repr_cut, C.repr_prod, Descends.eqn] at hp
    have hfx : C.act f.op (C.act (Knobs.fst V.wire W.wire) p) = C.act (Knobs.snd V.wire W.wire) p :=
      sub_eq_zero.mp hp.2
    have hnum : C.act (Knobs.fst V.wire W.wire) p ∈ C.repr ⊤ V.num := hp.1.1
    have hmem : (f.hom.preimage U).contains (V.view (C.act (Knobs.fst V.wire W.wire) p) hnum) := by
      rw [Hom.mem_preimage]
      change U.contains (W.view (C.act f.op (C.act (Knobs.fst V.wire W.wire) p)) (f.n hnum))
      rw [Sub.view_mem, hfx]
      exact hp.1.2
    exact (Sub.view_mem _ hnum).mp hmem

theorem legalFam_image_wireMap {I : Obj.{0}} (f : WireMap V W) {U : I → V.Sub}
    (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (f.hom.image (U i)).zone) := by
  intro Q u
  have him := C.legal_imageZone (fun _ => V.wire) (fun _ => W.wire) (fun q => (U (ieval u q)).zone)
    (fun _ => f.op) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hU Q u)
    ((κ.allArr _ _).legal_all f.op Q)
  have hprod := C.legal_prodZone (fun _ => W.wire) (fun _ => W.wire) _ (fun _ => W.den)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all W.den Q)
  have hsup := C.legal_imageZone (fun _ => Knobs.prod W.wire W.wire) (fun _ => W.wire) _
    (fun _ => Knobs.add W.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod
    ((κ.allArr _ _).legal_all _ Q)
  convert hsup using 1; funext q; exact congrArg Law.code (Hom.wireMap_image_zone f (U (ieval u q)))

theorem legalFam_preimage_wireMap {I : Obj.{0}} (f : WireMap V W) {U : I → W.Sub}
    (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (f.hom.preimage (U i)).zone) := by
  intro Q u
  have hprod := C.legal_prodZone (fun _ => V.wire) (fun _ => W.wire) (fun _ => V.num)
    (fun q => (U (ieval u q)).zone) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all V.num Q) (hU Q u)
  have hcut := C.legal_cutZone (fun _ => Knobs.prod V.wire W.wire) (fun _ => W.wire) _
    (fun _ => Descends.equation V W f.op) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    hprod ((κ.allArr _ _).legal_all _ Q)
  have him := C.legal_imageZone (fun _ => Knobs.prod V.wire W.wire) (fun _ => V.wire) _
    (fun _ => Knobs.fst V.wire W.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    hcut ((κ.allArr _ _).legal_all _ Q)
  convert him using 1; funext q; exact congrArg Law.code (Hom.wireMap_preimage_zone f (U (ieval u q)))

theorem legalFam_down_sector {I : Obj.{0}} (s : Sector V) {U : I → V.Sub}
    (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (SectorOps.down s (U i)).zone) := by
  have h1 := legalFam_sup_sub (legalFam_inf_sub hU (legalFam_const_sub s.hi)) (legalFam_const_sub s.lo)
  exact h1

/-- Feed a cut through `f` and back, down to a fixed pad sector `s`. -/
def send (f : Hom V W) (s : Sector V) (U : V.Sub) : s.obj.Sub :=
  SectorOps.down s (f.preimage (f.image U))

theorem legalFam_send_wireMap {I : Obj.{0}} (f : WireMap V W) (s : Sector V)
    {U : I → V.Sub} (hU : LegalFam (fun i => (U i).zone)) :
    LegalFam (fun i => (send f.hom s (U i)).zone) :=
  legalFam_down_sector s (legalFam_preimage_wireMap f (legalFam_image_wireMap f hU))

theorem send_mono (f : Hom V W) (s : Sector V) : Monotone (send f s) :=
  fun _ _ h => SectorOps.down_mono s (preimage_mono f (image_mono f h))

theorem leak_send (f : Hom V W) (s : Sector V) (A B : V.Sub) :
    subLeak (send f s A) (send f s B) ≤ subLeak A B := by
  rw [← SectorOps.leak_up s, send, send, SectorOps.up_down, SectorOps.up_down]
  apply (subLeak_sup_le _ _ _ _).trans
  rw [subLeak_self, add_zero]
  apply (subLeak_inf_le _ _ _ _).trans
  rw [subLeak_self, add_zero]
  exact (leak_preimage_le f _ _).trans (leak_image_le f A B)

theorem leak_image_cost (f : Hom V W) {A B U : V.Sub} (a : A ≤ U) (b : B ≤ U) :
    subLeak A B ≤ subLeak (f.image A) (f.image B) + cost f U := by
  rw [subLeak_eq, subLeak_eq, ← image_sup f]
  have h : ((A ⊔ B) ⊓ ker f).dim ≤ cost f U :=
    (sub_dim_mono (inf_le_inf (sup_le a b) le_rfl)).trans (cost_bounds f U).1
  have hr := dim_inf_ker_add_image f (A ⊔ B)
  have hle := dim_image_le f B
  linarith only [h, hr, hle]

theorem leak_send_lower (f : Hom V W) (s : Sector V) {A B L U : V.Sub}
    (a : A ≤ U) (b : B ≤ U) (l : L ≤ A) (m : L ≤ B) (low : s.lo ≤ L) :
    subLeak A B ≤ subLeak (send f s A) (send f s B) + (cost f U + cost f (L ⊔ s.hi)) := by
  let M := f.image (L ⊔ s.hi)
  have la : L ≤ f.preimage (f.image A) := (image_le_iff f).mp (image_mono f l)
  have lb : L ≤ f.preimage (f.image B) := (image_le_iff f).mp (image_mono f m)
  have sb : SectorOps.up s (send f s B) ≤ f.preimage (f.image B) := by
    rw [send, SectorOps.up_down]; exact sup_le inf_le_left (low.trans lb)
  have h : subLeak (f.image A ⊓ M) (f.image B) ≤ subLeak (send f s A) (send f s B) := by
    dsimp only [M]
    rw [inf_comm, ← image_inf_preimage f, leak_image f, sub_sup_inf_assoc la]
    rw [sup_subLeak, subLeak_eq_zero.mpr (lb.trans le_sup_right), zero_add, ← SectorOps.leak_up s]
    refine le_trans ?_ (subLeak_anti_right _ sb)
    apply subLeak_mono_left
    rw [send, SectorOps.up_down, inf_comm]
    exact le_sup_left
  have q := subLeak_anti_right (f.image A) (inf_le_right (a := M) (b := f.image B))
  rw [subLeak_inf] at q
  have h' : subLeak (f.image A) M ≤ cost f (L ⊔ s.hi) := by
    apply (subLeak_mono_left le_top _).trans
    rw [top_subLeak]
    exact (cost_bounds f (L ⊔ s.hi)).2.1
  have him := leak_image_cost f a b
  linarith only [him, h, q, h']

/-! ## 2. `Dither.Fix` (coin averaging, `deal`, `joinDeal`, `damage`, `copies`, `freeze`) -/

abbrev Half (Ω : Obj.{0}) : Obj.{0} := ProdObj Coin Ω
abbrev Draw (Ω : Obj.{0}) : Obj.{0} := ProdObj (Half Ω) Ω

def src {Ω : Obj.{0}} (y : Half Ω) : Prop := left y = std true

theorem internal_src {Ω : Obj.{0}} :
    ∃ q : Arr (Half Ω) (fixed Prop), ∀ y, Truth (ieval q y) ↔ src y := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : Bool => a = b)
    (in_left (I := Coin) (J := Ω)) (internalConst (Half Ω) (B := Coin) (std true))
  exact ⟨u, fun y => by rw [← congrFun hu y]; exact truth_eq _ _⟩

def deal {Ω : Obj.{0}} (L D : Ω → V.Sub) (z : Draw Ω) : V.Sub :=
  if src (left z) then L (right z) else D (right (left z))

theorem legalFam_deal {Ω : Obj.{0}} {L D : Ω → V.Sub}
    (hL : LegalFam (fun w => (L w).zone)) (hD : LegalFam (fun w => (D w).zone)) :
    LegalFam (fun z : Draw Ω => (deal L D z).zone) := by
  have hp : ∃ q : Arr (Draw Ω) (fixed Prop), ∀ z, Truth (ieval q z) ↔ src (left z) := by
    obtain ⟨q0, hq0⟩ := internal_src (Ω := Ω)
    obtain ⟨q, hq⟩ := internalComp ⟨q0, rfl⟩ (in_left (I := Half Ω) (J := Ω))
    exact ⟨q, fun z => by rw [← congrFun hq z]; exact hq0 (left z)⟩
  exact legalFam_ite_sub hp (legalFam_comp hL (in_right (I := Half Ω) (J := Ω)))
    (legalFam_comp hD (internalComp (in_right (I := Coin) (J := Ω)) (in_left (I := Half Ω) (J := Ω))))

instance instHFiniteCoin : HFinite Coin := ⟨(finiteAt (fixedTok Bool Stage.first)).mpr (Eventually.of_forall fun _ => inferInstance)⟩
instance instNonemptyCoin : Nonempty Coin := ⟨std true⟩

theorem testable_coin : Testable Coin := by
  refine ⟨instHFiniteCoin.out, 1, ?_⟩
  rw [underN, pow_one, cardAt (fixedTok Bool Stage.first)]
  change germ Stage.first (fun _ => Nat.card Bool) ≤ germ Stage.first (fun s => max s.idx (horizonCount s.idx))
  refine (hyPred₂_iff (· ≤ ·)).mpr ((ShelfModel.idx_ge (fun _ => 2)).mono fun s hs => ?_)
  have h2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [h2]; exact hs.trans (le_max_left _ _)

theorem ravg_coin {f : Coin → G.R} (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg f = (f (std true) + f (std false)) / 2 := by
  obtain ⟨u, hu⟩ := hf
  have h2ne : (2 : G.R) ≠ 0 := two_ne_zero
  rw [eq_div_iff h2ne]
  obtain ⟨r, fs, hfs⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok Bool Stage.first) (fixedTok ℝ Stage.first)))
  have hft : ieval u (std true) = germ r.stage (fun k => fs k true) := by
    have ht : payload (I := Coin) (std true) = pay r.stage (fun _ => true) :=
      payAt (payFixed (std true) (germ_const Stage.first true).symm) r
    exact fixedPay (evalPay (fixedTok ℝ r.stage) hfs.symm ht)
  have hff : ieval u (std false) = germ r.stage (fun k => fs k false) := by
    have hf' : payload (I := Coin) (std false) = pay r.stage (fun _ => false) :=
      payAt (payFixed (std false) (germ_const Stage.first false).symm) r
    exact fixedPay (evalPay (fixedTok ℝ r.stage) hfs.symm hf')
  have hmean : meanInternal u = (ieval u (std true) + ieval u (std false)) / 2 := by
    rw [meanAt (atStage (fixedTok Bool Stage.first) r) hfs.symm, hft, hff,
      show (2 : Hy ℝ) = germ r.stage (fun _ => (2 : ℝ)) from (germ_const _ _).symm]
    change germ r.stage _ = hyMap₂ (· / ·) (hyMap₂ (· + ·) _ _) _
    rw [hyMap₂_germ, hyMap₂_germ]
    apply congrArg (germ r.stage); funext k
    rw [tsum_fintype, Fintype.sum_bool, Nat.card_eq_fintype_card]; norm_num
  have hmt : G.Mod (ieval u (std true)) := mod_of_eqMod (hu (std true)) (mod_mem (f (std true)).property)
  have hmf : G.Mod (ieval u (std false)) := mod_of_eqMod (hu (std false)) (mod_mem (f (std false)).property)
  have h2m : 2 * meanInternal u = ieval u (std true) + ieval u (std false) := by
    rw [hmean, mul_div_cancel₀ _ (by norm_num : (2 : Hy ℝ) ≠ 0)]
  rw [approx_ravg_eq hu, mul_comm, ← res_two G, ← res_mul_of_mod (mod_two G) hu.mean_mod, h2m,
    res_add_of_mod hmt hmf, res_eq_of_eqMod (hu (std true)), res_eq_of_eqMod (hu (std false))]

theorem std_false_ne_true : (std false : Coin) ≠ std true := by
  intro h
  rw [← germ_const Stage.first false, ← germ_const Stage.first true] at h
  obtain ⟨_, hk⟩ := (germ_eq.mp h).exists
  cases hk

section DealMean
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]

theorem deal_mean (L D : Ω → V.Sub) (f : V.Sub → G.R)
    (hfL : ∃ u, Approx (fun w => f (L w)) u)
    (hfD : ∃ u, Approx (fun w => f (D w)) u)
    (hfp : ∃ u, Approx (I := Draw Ω) (fun z => f (deal L D z)) u) :
    ErXtrClean.ravg (fun z : Draw Ω => f (deal L D z)) =
      ErXtrClean.ravg (fun x : Ω => f (L x) + f (D x)) / 2 := by
  haveI : HFinite (Half Ω) := finite_prod
  haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
  rw [ravg_prod (f := fun z : Draw Ω => f (deal L D z)) hfp]
  let g2 : Half Ω → G.R := fun y => ErXtrClean.ravg (fun w : Ω => f (deal L D (zip y w)))
  have hg2_app : ∃ u, Approx (I := Half Ω) g2 u := by
    have hp1 : ∃ u, Approx (I := Draw Ω) (fun z => f (deal L D (zip (left z) (right z)))) u := by
      obtain ⟨u, hu⟩ := hfp
      exact ⟨u, fun z => by dsimp only; rw [prod_eta z]; exact hu z⟩
    exact approx_ravg_of_pair (f := fun y w => f (deal L D (zip y w))) hp1
  change ErXtrClean.ravg g2 = _
  rw [ravg_prod (f := g2) hg2_app]
  have hcoin_app : ∃ u, Approx (I := Coin) (fun b => ErXtrClean.ravg (fun x : Ω => g2 (zip b x))) u := by
    have hp2 : ∃ u, Approx (I := Half Ω) (fun y => g2 (zip (left y) (right y))) u := by
      obtain ⟨u, hu⟩ := hg2_app
      exact ⟨u, fun y => by dsimp only; rw [prod_eta y]; exact hu y⟩
    exact approx_ravg_of_pair (f := fun b x => g2 (zip b x)) hp2
  rw [ravg_coin hcoin_app]
  have ht : ErXtrClean.ravg (fun x : Ω => g2 (zip (std true) x)) = ErXtrClean.ravg (fun w : Ω => f (L w)) := by
    have hpt (x : Ω) : g2 (zip (std true) x) = ErXtrClean.ravg (fun w : Ω => f (L w)) := by
      dsimp only [g2, deal, src]; simp only [left_zip, right_zip, ↓reduceIte]
    simp_rw [hpt]; exact ravg_const Ω _
  have hf' : ErXtrClean.ravg (fun x : Ω => g2 (zip (std false) x)) = ErXtrClean.ravg (fun x : Ω => f (D x)) := by
    have hpt (x : Ω) : g2 (zip (std false) x) = f (D x) := by
      dsimp only [g2, deal, src]; simp only [left_zip, right_zip, std_false_ne_true, ↓reduceIte]
      exact ravg_const Ω _
    simp_rw [hpt]
  rw [ht, hf', ravg_add hfL hfD]

theorem stable_deal {L D : Ω → V.Sub}
    (lL : LegalFam (fun w => (L w).zone)) (lD : LegalFam (fun w => (D w).zone)) (ε : G.R)
    (m : V.dim / 2 - ε ≤ ErXtrClean.ravg (fun x : Ω => (L x).dim + (D x).dim) / 2)
    (b : ∀ Z : V.Sub, ErXtrClean.ravg (fun x : Ω => (L x ⊓ Z).dim + (D x ⊓ Z).dim) / 2 ≤ Z.dim / 2 + ε) :
    haveI : HFinite (Draw Ω) := finite_prod
    haveI : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
    Stable (deal L D) ε := by
  haveI : HFinite (Half Ω) := finite_prod
  haveI : HFinite (Draw Ω) := finite_prod
  haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
  have tDraw : Testable (Draw Ω) := testable_prod (testable_prod testable_coin ‹Testable Ω›) ‹Testable Ω›
  have hdeal := legalFam_deal lL lD
  refine ⟨hdeal, ?_, fun Z => ?_⟩
  · rw [deal_mean L D Sub.dim (approx_dim_of_legal ‹Testable Ω› lL)
      (approx_dim_of_legal ‹Testable Ω› lD) (approx_dim_of_legal tDraw hdeal)]
    exact m
  · rw [deal_mean L D (fun A => (A ⊓ Z).dim)
      (approx_dim_of_legal ‹Testable Ω› (legalFam_inf_sub lL (legalFam_const_sub Z)))
      (approx_dim_of_legal ‹Testable Ω› (legalFam_inf_sub lD (legalFam_const_sub Z)))
      (approx_dim_of_legal tDraw (legalFam_inf_sub hdeal (legalFam_const_sub Z)))]
    exact b Z

end DealMean

/-- Source/pad labels and pad randomness (alias in `DitherCore.Tilt.Key`). -/
theorem legalFam_joinDeal {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω)
    {L D : Ω → V.Sub} (hL : LegalFam (fun w => (L w).zone)) (hD : LegalFam (fun w => (D w).zone))
    (x : t.Hand Ω) :
    LegalFam (fun i : t.Col => (if src (ieval y i) then L (ieval x i) else D (right (ieval y i))).zone) := by
  have hp : ∃ q : Arr t.Col (fixed Prop), ∀ i, Truth (ieval q i) ↔ src (ieval y i) := by
    obtain ⟨q0, hq0⟩ := internal_src (Ω := Ω)
    obtain ⟨q, hq⟩ := internalComp ⟨q0, rfl⟩ (internal_eval y)
    exact ⟨q, fun i => by rw [← congrFun hq i]; exact hq0 (ieval y i)⟩
  exact legalFam_ite_sub hp (legalFam_comp hL (internal_eval x))
    (legalFam_comp hD (internalComp (in_right (I := Coin) (J := Ω)) (internal_eval y)))

def joinDeal {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω)
    {L D : Ω → V.Sub} (hL : LegalFam (fun w => (L w).zone)) (hD : LegalFam (fun w => (D w).zone))
    (x : t.Hand Ω) : (t.Deck V).Sub :=
  subPi t.smCol (HXSysGlobal.Obj.legal_const V)
    (fun i => if src (ieval y i) then L (ieval x i) else D (right (ieval y i)))
    (legalFam_joinDeal y hL hD x)

def secHi {Ω : Obj.{0}} (F : Ω → Sector V) (x : Ω) : V.Sub := (F x).hi
def secLo {Ω : Obj.{0}} (F : Ω → Sector V) (x : Ω) : V.Sub := (F x).lo

/-- Sum of costs for high-source/low-pad and low-source/high-pad. -/
def damage {t : Tilt G} {Ω : Obj.{0}} (S P : Ω → Sector V)
    (hSh : LegalFam (fun w => (S w).hi.zone)) (hSl : LegalFam (fun w => (S w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (hPl : LegalFam (fun w => (P w).lo.zone))
    (A : t.Mat) (y : t.Key Ω) (x : t.Hand Ω) : G.R :=
  cost (fold V A) (joinDeal y hSh hPl x) + cost (fold V A) (joinDeal y hSl hPh x)

def copies {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) : G.R :=
  hsum (I := t.Col) (fun i => if src (ieval y i) then 1 else 0)

private theorem invert_internal {I Ω : Obj.{0}} :
    ∃ u : Arr (Arr I (Half Ω)) (Arr I (Half Ω)),
      ∀ (y : Arr I (Half Ω)) (i : I),
        ieval (ieval u y) i = zip (hyMap (fun b : Bool => !b) (left (ieval y i))) (right (ieval y i)) := by
  have hev : IsInternal (A := ProdObj (Arr I (Half Ω)) I) (B := Half Ω)
      (fun p => ieval (left p) (right p)) :=
    internal_eval₂ in_left in_right
  have hnot : IsInternal (A := ProdObj (Arr I (Half Ω)) I) (B := Coin)
      (fun p => hyMap (fun b : Bool => !b) (left (ieval (left p) (right p)))) :=
    unaryInternal (fun b : Bool => !b) (internalComp in_left hev)
  exact internal_curry (f := fun y i => zip (hyMap (fun b : Bool => !b) (left (ieval y i))) (right (ieval y i)))
    (in_zip hnot (internalComp in_right hev))

def invertArr {I Ω : Obj.{0}} : Arr (Arr I (Half Ω)) (Arr I (Half Ω)) :=
  (invert_internal (I := I) (Ω := Ω)).choose

theorem invertArr_eval {I Ω : Obj.{0}} (y : Arr I (Half Ω)) (i : I) :
    ieval (ieval (invertArr (I := I) (Ω := Ω)) y) i =
      zip (hyMap (fun b : Bool => !b) (left (ieval y i))) (right (ieval y i)) :=
  (invert_internal (I := I) (Ω := Ω)).choose_spec y i

def invert {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) : t.Key Ω :=
  ieval invertArr y

theorem invert_involutive {t : Tilt G} {Ω : Obj.{0}} [HFinite Ω] : Function.Involutive (invert (t := t) (Ω := Ω)) := by
  haveI : HFinite Coin := ⟨(finiteAt (fixedTok Bool Stage.first)).mpr (Eventually.of_forall fun _ => inferInstance)⟩
  intro y; apply arr_ext; intro i
  unfold invert
  rw [invertArr_eval, invertArr_eval, left_zip, right_zip]
  have hnn : hyMap (fun b : Bool => !b) (hyMap (fun b : Bool => !b) (left (ieval y i))) = left (ieval y i) := by
    obtain ⟨j, fb, hfb⟩ := hy_single_germ (left (ieval y i))
    rw [← hfb, hyMap_germ, hyMap_germ]; simp only [Bool.not_not]
  rw [hnn, prod_eta]

theorem invert_bij {t : Tilt G} {Ω : Obj.{0}} [HFinite Ω] : Function.Bijective (invert (t := t) (Ω := Ω)) :=
  invert_involutive.bijective

theorem src_invert_iff {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) (i : t.Col) :
    src (ieval (invert y) i) ↔ ¬ src (ieval y i) := by
  unfold src invert
  rw [invertArr_eval, left_zip]
  obtain ⟨j, fb, hfb⟩ := hy_single_germ (left (ieval y i))
  rw [← hfb, hyMap_germ, show (std true : Hy Bool) = germ j (fun _ => true) from (germ_const _ _).symm]
  constructor
  · intro h1 h2
    have e1 := germ_eq.mp h1
    have e2 := germ_eq.mp h2
    obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
    dsimp only at hk1 hk2; rw [hk2] at hk1; cases hk1
  · intro hne
    have hor := (Ultrafilter.eventually_or (f := ShelfModel.uf.map (trim j))).mp
      (Eventually.of_forall fun k => Classical.em (fb k = true))
    have hfalse : ∀ᶠ k in base j, fb k = false := by
      have hnot : ¬ ∀ᶠ k in base j, fb k = true := fun h => hne (germ_eq.mpr h)
      exact (hor.resolve_left hnot).mono fun k hk => by cases h : fb k <;> simp_all
    exact germ_eq.mpr (hfalse.mono fun k hk => by change (!fb k) = true; rw [hk]; rfl)

theorem approx_copies_ind {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) :
    ∃ u, Approx (I := t.Col) (fun i => if src (ieval y i) then (1 : G.R) else 0) u := by
  obtain ⟨q0, hq0⟩ := internal_src (Ω := Ω)
  obtain ⟨q, hq⟩ := internalComp ⟨q0, rfl⟩ (internal_eval y)
  obtain ⟨u, hu⟩ := approx_ite (p := fun i => src (ieval y i))
    ⟨q, fun i => by rw [← congrFun hq i]; exact hq0 (ieval y i)⟩
    (approx_const t.Col 1) (approx_const t.Col 0)
  exact ⟨u, fun i => by have h := hu i; dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩

theorem copies_add_invert {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) :
    copies y + copies (invert y) = 2 * t.M := by
  rw [← t.count, ← mul_one (res G (hnatToReal (hcard t.Col))), ← hsum_const t.smCol 1]
  unfold copies
  rw [← hsum_add t.smCol (approx_copies_ind y) (approx_copies_ind (invert y))]
  congr 1; funext i
  have he := src_invert_iff y i
  by_cases h : src (ieval y i)
  · simp [h, he]
  · simp [h, he]

theorem copies_bound {t : Tilt G} {Ω : Obj.{0}} (y : t.Key Ω) : copies y ≤ 2 * t.M := by
  rw [← t.count, ← mul_one (res G (hnatToReal (hcard t.Col))), ← hsum_const t.smCol 1]
  unfold copies
  exact hsum_le t.smCol (approx_copies_ind y) (approx_const t.Col 1) fun i => by
    split_ifs <;> norm_num

/-- Every internal real-valued function on a nonempty hyperfinite object attains its minimum,
    so its `ravg` upper bound yields a witness point. -/
theorem below {I : Obj.{0}} [fin : HFinite I] [ne : Nonempty I] {f : I → G.R}
    (hf : ∃ u, Approx f u) {x : G.R} (h : ErXtrClean.ravg f ≤ x) : ∃ i, f i ≤ x := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r, fs, hfs⟩ := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j0)))
  have hI' := atStage hI r
  have ⟨w_init⟩ := ne
  obtain ⟨t0, ws0, _⟩ := exists_pay ((tok_payload w_init).trans hI')
  have hI'' := atStage hI' t0
  have hfin : ∀ᶠ k in base t0.stage, Finite (α (r (t0 k))) := (finiteAt hI'').mp fin.out
  obtain ⟨t, _, ht⟩ := reindex_of_eventually hfin
  let pick : ∀ k, α (r (t0 (t k))) := fun k => by
    haveI : Finite (α (r (t0 (t k)))) := ht k
    letI : Fintype (α (r (t0 (t k)))) := Fintype.ofFinite _
    haveI : Nonempty (α (r (t0 (t k)))) := ⟨ws0 (t k)⟩
    exact (Finset.exists_min_image Finset.univ (fs (t0 (t k))) Finset.univ_nonempty).choose
  let i0 : I := pack (atStage hI'' t) pick
  have hi0_pay : payload i0 = pay t.stage pick := payPack _ _
  have hmin : ∀ i : I, f i0 ≤ f i := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI'' t))
    have hu0 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt (payAt hfs.symm t0) t) q) (payAt hi0_pay q))
    have hui := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt (payAt hfs.symm t0) t) q) his.symm)
    have hle : ieval u i0 ≤ ieval u i := by
      rw [hu0, hui]
      refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => ?_)
      have : Finite (α (r (t0 (t (q k))))) := ht (q k)
      let _ : Fintype (α (r (t0 (t (q k))))) := Fintype.ofFinite _
      have : Nonempty (α (r (t0 (t (q k))))) := ⟨ws0 (t (q k))⟩
      exact (Finset.exists_min_image Finset.univ (fs (t0 (t (q k)))) Finset.univ_nonempty).choose_spec.2
        (is k) (Finset.mem_univ _)
    have h1 := res_eq_of_eqMod (hu i0)
    have h2 := res_eq_of_eqMod (hu i)
    rw [← h1, ← h2]
    exact res_mono (mod_of_eqMod (hu i0) (mod_mem (f i0).property))
      (mod_of_eqMod (hu i) (mod_mem (f i).property)) hle
  have hr : f i0 ≤ ErXtrClean.ravg f := by
    rw [← ravg_const I (f i0)]
    exact ravg_mono (approx_const I (f i0)) ⟨u, hu⟩ hmin
  exact ⟨i0, hr.trans h⟩

private theorem zipHands_internal {I J K : Obj.{0}} :
    ∃ u : Arr (ProdObj (Arr I J) (Arr I K)) (Arr I (ProdObj J K)),
      ∀ (p : ProdObj (Arr I J) (Arr I K)) (i : I),
        ieval (ieval u p) i = zip (ieval (left p) i) (ieval (right p) i) :=
  internal_curry (f := fun (p : ProdObj (Arr I J) (Arr I K)) (i : I) => zip (ieval (left p) i) (ieval (right p) i))
    (in_zip (internal_eval₂ (internalComp in_left in_left) in_right)
      (internal_eval₂ (internalComp in_right in_left) in_right))

/-- Internal zipper `zipHandsArr : Arr (ProdObj (Arr I J) (Arr I K)) (Arr I (ProdObj J K))`. -/
def zipHandsArr {I J K : Obj.{0}} : Arr (ProdObj (Arr I J) (Arr I K)) (Arr I (ProdObj J K)) :=
  (zipHands_internal (I := I) (J := J) (K := K)).choose

theorem zipHandsArr_eval {I J K : Obj.{0}} (y : Arr I J) (x : Arr I K) (i : I) :
    ieval (ieval (zipHandsArr (I := I) (J := J) (K := K)) (zip y x)) i = zip (ieval y i) (ieval x i) := by
  have h := (zipHands_internal (I := I) (J := J) (K := K)).choose_spec (zip y x) i
  simpa only [zipHandsArr, left_zip, right_zip] using h

theorem zipHandsArr_bij {I J K : Obj.{0}} [HFinite I] [HFinite J] [HFinite K] :
    Function.Bijective (fun p : ProdObj (Arr I J) (Arr I K) => ieval zipHandsArr p) := by
  haveI : HFinite (Arr I J) := arr_finite
  haveI : HFinite (Arr I K) := arr_finite
  constructor
  · intro p1 p2 heq
    have hL : left p1 = left p2 := by
      apply arr_ext; intro i
      have hi := congrArg (fun z => left (ieval z i)) heq
      rw [← prod_eta p1, ← prod_eta p2, zipHandsArr_eval, zipHandsArr_eval, left_zip, left_zip] at hi
      exact hi
    have hR : right p1 = right p2 := by
      apply arr_ext; intro i
      have hi := congrArg (fun z => right (ieval z i)) heq
      rw [← prod_eta p1, ← prod_eta p2, zipHandsArr_eval, zipHandsArr_eval, right_zip, right_zip] at hi
      exact hi
    rw [← prod_eta p1, ← prod_eta p2, hL, hR]
  · intro z
    obtain ⟨yl, hyl⟩ := internalComp (in_left (I := J) (J := K)) (internal_eval z)
    obtain ⟨xr, hxr⟩ := internalComp (in_right (I := J) (J := K)) (internal_eval z)
    refine ⟨zip yl xr, ?_⟩
    apply arr_ext; intro i
    rw [zipHandsArr_eval, ← congrFun hyl i, ← congrFun hxr i, prod_eta]

section Freeze
variable {t : Tilt G} {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
  [Testable (t.Hand Ω)] [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))]

theorem approx_cost_draw (L D : Ω → V.Sub)
    (lL : LegalFam (fun w => (L w).zone)) (lD : LegalFam (fun w => (D w).zone))
    [Testable t.Mat] :
    haveI : HFinite (Half Ω) := finite_prod
    haveI : HFinite (Draw Ω) := finite_prod
    haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
    haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
    let hTz (z : t.Hand (Draw Ω)) : LegalFam (fun k => (deal L D (ieval z k)).zone) :=
      legalFam_comp (legalFam_deal lL lD) (internal_eval z)
    ∃ u, Approx (I := ProdObj t.Mat (t.Hand (Draw Ω)))
      (fun p => cost (fold V (left p)) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal L D (ieval (right p) k)) (hTz (right p)))) u := by
  haveI : HFinite (Half Ω) := finite_prod
  haveI : HFinite (Draw Ω) := finite_prod
  haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
  have tDraw : Testable (Draw Ω) := testable_prod (testable_prod testable_coin ‹Testable Ω›) ‹Testable Ω›
  have hdeal := legalFam_deal lL lD
  let hTz (z : t.Hand (Draw Ω)) : LegalFam (fun k => (deal L D (ieval z k)).zone) :=
    legalFam_comp hdeal (internal_eval z)
  have him_pair : ∃ u, Approx (I := ProdObj t.Mat (t.Hand (Draw Ω)))
      (fun p => ((fold V (left p)).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal L D (ieval (right p) k)) (hTz (right p)))).dim) u := by
    obtain ⟨u, hu⟩ := approx_through_fan hdeal (testable_prod ‹Testable t.Mat› ‹Testable (t.Hand (Draw Ω))›)
      left in_left right in_right (fun _ => t.m) (fun _ => 2 * t.m)
      (internalConst _ (B := fixed ℕ) t.m) (internalConst _ (B := fixed ℕ) (2 * t.m))
    exact ⟨u, fun p => by
      have hp := hu p; dsimp only at hp ⊢
      rw [final_rank, fan_last (t := t) (V := V) (left p) _ (hTz (right p))] at hp
      exact hp⟩
  have hin_pair : ∃ u, Approx (I := ProdObj t.Mat (t.Hand (Draw Ω)))
      (fun p => (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal L D (ieval (right p) k)) (hTz (right p))).dim) u := by
    have hpair : ∃ u, Approx (I := ProdObj t.Col (t.Hand (Draw Ω)))
        (fun q => (deal L D (ieval (right q) (left q))).dim) u := by
      let P : Probe := ⟨ProdObj t.Col (t.Hand (Draw Ω)), testable_prod (small_testable t.smCol) ‹Testable (t.Hand (Draw Ω))›⟩
      obtain ⟨ev, hev⟩ := internal_eval₂ (in_right (I := t.Col) (J := t.Hand (Draw Ω))) (in_left (I := t.Col) (J := t.Hand (Draw Ω)))
      have hleg : C.zoneSpace.plot (I := P) (fun q => Law.code (deal L D (ieval (right q) (left q))).zone) := by
        have h1 := hdeal P ev; convert h1 using 1; funext q; rw [← congrFun hev q]
      obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ (κ.allWire.legal_all V.wire P) hleg
      exact approx_sub ⟨u1, hu1⟩ (approx_const P.obj (C.length V.den))
    obtain ⟨u, hu⟩ := approx_hsum_right (f := fun k z => (deal L D (ieval z k)).dim) t.smCol hpair
    obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ (in_right (I := t.Mat) (J := t.Hand (Draw Ω)))
    exact ⟨u', fun p => by rw [← congrFun hu' p]; dsimp only; rw [subPi_dim]; exact hu (right p)⟩
  unfold cost
  exact approx_add (approx_sub hin_pair him_pair) (approx_sub (approx_const _ (t.Goal V).dim) him_pair)

theorem cost_split (L D : Ω → V.Sub)
    (lL : LegalFam (fun w => (L w).zone)) (lD : LegalFam (fun w => (D w).zone))
    (A : t.Mat) [Testable t.Mat] :
    haveI : HFinite (Half Ω) := finite_prod
    haveI : HFinite (Draw Ω) := finite_prod
    haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
    haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
    haveI : HFinite (t.Hand (Draw Ω)) := arr_finite
    haveI : Nonempty (t.Hand (Draw Ω)) := arr_nonempty
    haveI : HFinite (t.Key Ω) := arr_finite
    haveI : Nonempty (t.Key Ω) := arr_nonempty
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    let hTz (z : t.Hand (Draw Ω)) : LegalFam (fun k => (deal L D (ieval z k)).zone) :=
      legalFam_comp (legalFam_deal lL lD) (internal_eval z)
    ErXtrClean.ravg (fun z : t.Hand (Draw Ω) =>
        cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
          (fun k => deal L D (ieval z k)) (hTz z))) =
      ErXtrClean.ravg (fun y : t.Key Ω => ErXtrClean.ravg (fun x : t.Hand Ω =>
        cost (fold V A) (joinDeal y lL lD x))) := by
  haveI : HFinite (Half Ω) := finite_prod
  haveI : HFinite (Draw Ω) := finite_prod
  haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : HFinite (t.Hand (Draw Ω)) := arr_finite
  haveI : Nonempty (t.Hand (Draw Ω)) := arr_nonempty
  haveI : HFinite (t.Key Ω) := arr_finite
  haveI : Nonempty (t.Key Ω) := arr_nonempty
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  haveI : HFinite (ProdObj (t.Key Ω) (t.Hand Ω)) := finite_prod
  haveI : Nonempty (ProdObj (t.Key Ω) (t.Hand Ω)) :=
    ⟨zip (Classical.choice ‹Nonempty (t.Key Ω)›) (Classical.choice ‹Nonempty (t.Hand Ω)›)⟩
  let hTz (z : t.Hand (Draw Ω)) : LegalFam (fun k => (deal L D (ieval z k)).zone) :=
    legalFam_comp (legalFam_deal lL lD) (internal_eval z)
  let F : t.Hand (Draw Ω) → G.R := fun z =>
    cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal L D (ieval z k)) (hTz z))
  have hF_app : ∃ u, Approx F u :=
    approx_slice_left (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal L D (ieval z k)) (hTz z))) (approx_cost_draw L D lL lD) A
  have h1 := ravg_reindex (f := F) zipHandsArr zipHandsArr_bij hF_app
  change ErXtrClean.ravg F = _
  rw [← h1]
  have hF_comp : ∃ u, Approx (I := ProdObj (t.Key Ω) (t.Hand Ω))
      (fun p => cost (fold V A) (joinDeal (left p) lL lD (right p))) u := by
    obtain ⟨u, hu⟩ := hF_app
    obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ ⟨zipHandsArr, rfl⟩
    refine ⟨u', fun p => ?_⟩
    rw [← congrFun hu' p]
    have hp := hu (ieval zipHandsArr p)
    have heq : F (ieval zipHandsArr p) = cost (fold V A) (joinDeal (left p) lL lD (right p)) := by
      dsimp only [F, joinDeal]
      exact congrArg (cost (fold V A)) (subPi_congr t.smCol _ _ fun k => by
        conv_lhs => rw [← prod_eta p]
        rw [zipHandsArr_eval]; unfold deal; rw [left_zip, right_zip])
    dsimp only; rwa [← heq]
  have heq_fn : (fun p : ProdObj (t.Key Ω) (t.Hand Ω) => F (ieval zipHandsArr p)) =
      (fun p => cost (fold V A) (joinDeal (left p) lL lD (right p))) := funext fun p => by
    dsimp only [F, joinDeal]
    exact congrArg (cost (fold V A)) (subPi_congr t.smCol _ _ fun k => by
      conv_lhs => rw [← prod_eta p]
      rw [zipHandsArr_eval]; unfold deal; rw [left_zip, right_zip])
  rw [heq_fn, ravg_prod (f := fun p : ProdObj (t.Key Ω) (t.Hand Ω) => cost (fold V A) (joinDeal (left p) lL lD (right p))) hF_comp]
  simp only [left_zip, right_zip]

/-- Keep source randomness. Freeze matrix `A` and key `y`, with at least half the columns
    marked source (`t.M ≤ copies y`). -/
theorem freeze [Testable t.Mat] {ε : G.R} (S P : Ω → Sector V)
    (hSh : LegalFam (fun w => (S w).hi.zone)) (hSl : LegalFam (fun w => (S w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (hPl : LegalFam (fun w => (P w).lo.zone))
    (s : haveI : HFinite (Draw Ω) := finite_prod
         haveI : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
         Stable (deal (secHi S) (secLo P)) ε)
    (p : haveI : HFinite (Draw Ω) := finite_prod
         haveI : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
         Stable (deal (secLo S) (secHi P)) ε) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    ∃ (A : t.Mat) (y : t.Key Ω), t.M ≤ copies y ∧
      ErXtrClean.ravg (damage S P hSh hSl hPh hPl A y) ≤ 4 * (8 * t.B * V.dim + 10 * t.M * ε) := by
  haveI : HFinite (Half Ω) := finite_prod
  haveI : HFinite (Draw Ω) := finite_prod
  haveI : Nonempty (Half Ω) := ⟨zip (std true) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : Nonempty (Draw Ω) := ⟨zip (Classical.choice ‹Nonempty (Half Ω)›) (Classical.choice ‹Nonempty Ω›)⟩
  haveI : HFinite (t.Hand (Draw Ω)) := arr_finite
  haveI : Nonempty (t.Hand (Draw Ω)) := arr_nonempty
  haveI : HFinite (t.Key Ω) := arr_finite
  haveI : Nonempty (t.Key Ω) := arr_nonempty
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  haveI : HFinite t.Mat := hfinite_mat t
  haveI : Nonempty t.Mat := nonempty_mat t
  haveI : HFinite (ProdObj (t.Key Ω) (t.Hand Ω)) := finite_prod
  haveI : Nonempty (ProdObj (t.Key Ω) (t.Hand Ω)) :=
    ⟨zip (Classical.choice ‹Nonempty (t.Key Ω)›) (Classical.choice ‹Nonempty (t.Hand Ω)›)⟩
  have hApp1 := approx_cost_draw (secHi S) (secLo P) hSh hPl (t := t)
  have hApp2 := approx_cost_draw (secLo S) (secHi P) hSl hPh (t := t)
  have hPairApp1 (A : t.Mat) : ∃ u, Approx (I := ProdObj (t.Key Ω) (t.Hand Ω))
      (fun q => cost (fold V A) (joinDeal (left q) hSh hPl (right q))) u := by
    obtain ⟨u, hu⟩ := approx_slice_left (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secHi S) (secLo P) (ieval z k)) (legalFam_comp (legalFam_deal hSh hPl) (internal_eval z)))) hApp1 A
    obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ ⟨zipHandsArr, rfl⟩
    refine ⟨u', fun q => ?_⟩
    rw [← congrFun hu' q]
    have hq := hu (ieval zipHandsArr q)
    have heq : cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal (secHi S) (secLo P) (ieval (ieval zipHandsArr q) k))
        (legalFam_comp (legalFam_deal hSh hPl) (internal_eval (ieval zipHandsArr q)))) =
        cost (fold V A) (joinDeal (left q) hSh hPl (right q)) := by
      dsimp only [joinDeal]
      exact congrArg (cost (fold V A)) (subPi_congr t.smCol _ _ fun k => by
        conv_lhs => rw [← prod_eta q]
        rw [zipHandsArr_eval]; unfold deal; rw [left_zip, right_zip]; rfl)
    dsimp only; rwa [← heq]
  have hPairApp2 (A : t.Mat) : ∃ u, Approx (I := ProdObj (t.Key Ω) (t.Hand Ω))
      (fun q => cost (fold V A) (joinDeal (left q) hSl hPh (right q))) u := by
    obtain ⟨u, hu⟩ := approx_slice_left (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secLo S) (secHi P) (ieval z k)) (legalFam_comp (legalFam_deal hSl hPh) (internal_eval z)))) hApp2 A
    obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ ⟨zipHandsArr, rfl⟩
    refine ⟨u', fun q => ?_⟩
    rw [← congrFun hu' q]
    have hq := hu (ieval zipHandsArr q)
    have heq : cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal (secLo S) (secHi P) (ieval (ieval zipHandsArr q) k))
        (legalFam_comp (legalFam_deal hSl hPh) (internal_eval (ieval zipHandsArr q)))) =
        cost (fold V A) (joinDeal (left q) hSl hPh (right q)) := by
      dsimp only [joinDeal]
      exact congrArg (cost (fold V A)) (subPi_congr t.smCol _ _ fun k => by
        conv_lhs => rw [← prod_eta q]
        rw [zipHandsArr_eval]; unfold deal; rw [left_zip, right_zip]; rfl)
    dsimp only; rwa [← heq]
  let d (A : t.Mat) (y : t.Key Ω) : G.R := ErXtrClean.ravg (damage S P hSh hSl hPh hPl A y)
  have hd_app (A : t.Mat) : ∃ u, Approx (I := t.Key Ω) (d A) u :=
    approx_ravg_of_pair (f := fun y x => damage S P hSh hSl hPh hPl A y x) (approx_add (hPairApp1 A) (hPairApp2 A))
  have hr_eq (A : t.Mat) : ErXtrClean.ravg (d A) =
      ErXtrClean.ravg (fun z : t.Hand (Draw Ω) => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal (secHi S) (secLo P) (ieval z k)) (legalFam_comp (legalFam_deal hSh hPl) (internal_eval z)))) +
      ErXtrClean.ravg (fun z : t.Hand (Draw Ω) => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => deal (secLo S) (secHi P) (ieval z k)) (legalFam_comp (legalFam_deal hSl hPh) (internal_eval z)))) := by
    rw [cost_split (secHi S) (secLo P) hSh hPl A, cost_split (secLo S) (secHi P) hSl hPh A]
    have ha1 := approx_ravg_of_pair (f := fun y x => cost (fold V A) (joinDeal y hSh hPl x)) (hPairApp1 A)
    have ha2 := approx_ravg_of_pair (f := fun y x => cost (fold V A) (joinDeal y hSl hPh x)) (hPairApp2 A)
    refine (?_ : ErXtrClean.ravg (d A) = ErXtrClean.ravg (fun y => ErXtrClean.ravg (fun x => cost (fold V A) (joinDeal y hSh hPl x)) + ErXtrClean.ravg (fun x => cost (fold V A) (joinDeal y hSl hPh x)))).trans (ravg_add ha1 ha2)
    congr 1; funext y
    exact ravg_add (approx_slice_left (f := fun y x => cost (fold V A) (joinDeal y hSh hPl x)) (hPairApp1 A) y)
      (approx_slice_left (f := fun y x => cost (fold V A) (joinDeal y hSl hPh x)) (hPairApp2 A) y)
  have havgA_app : ∃ u, Approx (I := t.Mat) (fun A => ErXtrClean.ravg (d A)) u := by
    have h1 := approx_ravg_of_pair (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secHi S) (secLo P) (ieval z k)) (legalFam_comp (legalFam_deal hSh hPl) (internal_eval z)))) hApp1
    have h2 := approx_ravg_of_pair (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secLo S) (secHi P) (ieval z k)) (legalFam_comp (legalFam_deal hSl hPh) (internal_eval z)))) hApp2
    obtain ⟨u, hu⟩ := approx_add h1 h2
    exact ⟨u, fun A => by dsimp only; rw [hr_eq A]; exact hu A⟩
  let b : G.R := 8 * t.B * V.dim + 10 * t.M * ε
  have h : ErXtrClean.ravg (fun A => ErXtrClean.ravg (d A)) ≤ b + b := by
    haveI : Testable (Draw Ω) := testable_prod (testable_prod testable_coin ‹Testable Ω›) ‹Testable Ω›
    have h1 := approx_ravg_of_pair (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secHi S) (secLo P) (ieval z k)) (legalFam_comp (legalFam_deal hSh hPl) (internal_eval z)))) hApp1
    have h2 := approx_ravg_of_pair (f := fun A z => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => deal (secLo S) (secHi P) (ieval z k)) (legalFam_comp (legalFam_deal hSl hPh) (internal_eval z)))) hApp2
    simp_rw [hr_eq]
    rw [ravg_add h1 h2]
    exact add_le_add (s.cost_bound (t := t)) (p.cost_bound (t := t))
  obtain ⟨A, hA⟩ := below havgA_app h
  have hd_inv_app : ∃ u, Approx (I := t.Key Ω) (fun y => d A (invert y)) u := by
    obtain ⟨u, hu⟩ := hd_app A
    obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ ⟨invertArr, rfl⟩
    exact ⟨u', fun y => by rw [← congrFun hu' y]; exact hu (invert y)⟩
  have q : ErXtrClean.ravg (fun y => d A y + d A (invert y)) ≤ 4 * b := by
    rw [ravg_add (hd_app A) hd_inv_app]
    have hinv : ErXtrClean.ravg (fun y => d A (invert y)) = ErXtrClean.ravg (d A) :=
      ravg_reindex (f := d A) invertArr invert_bij (hd_app A)
    rw [hinv]; linarith only [hA]
  obtain ⟨y, hy⟩ := below (approx_add (hd_app A) hd_inv_app) q
  have hnn (y' : t.Key Ω) : 0 ≤ d A y' := by
    have hd_y := approx_add (approx_slice_left (f := fun y x => cost (fold V A) (joinDeal y hSh hPl x)) (hPairApp1 A) y')
      (approx_slice_left (f := fun y x => cost (fold V A) (joinDeal y hSl hPh x)) (hPairApp2 A) y')
    exact ravg_nonneg hd_y fun x => add_nonneg (cost_nonneg _ _) (cost_nonneg _ _)
  by_cases hcy : t.M ≤ copies y
  · exact ⟨A, y, hcy, (le_add_of_nonneg_right (hnn (invert y))).trans hy⟩
  · exact ⟨A, invert y, by linarith only [hcy, copies_add_invert y],
      (le_add_of_nonneg_left (hnn y)).trans hy⟩

end Freeze

/-! ## 3. `Dither.Codec` -/

/-- Transport from random sectors in `V` to a fixed amplified sector,
    as a natural transformation on raw `V` cuts. -/
structure Codec (t : Tilt G) {Ω : Obj.{0}} [HFinite Ω] [Nonempty Ω]
    (S : Ω → Sector V) (δ : G.R) where
  out : Sector (t.Deck V)
  push : (Ω → V.Sub) → t.Hand Ω → out.obj.Sub
  legal_push {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) :
    LegalFam (fun x : t.Hand Ω => (push X x).zone)
  legal_push_param {I : Obj.{0}} {X : I → Ω → V.Sub}
    (hX : LegalFam (fun p : ProdObj I Ω => (X (left p) (right p)).zone)) :
    LegalFam (fun p : ProdObj I (t.Hand Ω) => (push (X (left p)) (right p)).zone)
  mono {X Y : Ω → V.Sub} (lX : LegalFam (fun w => (X w).zone)) (lY : LegalFam (fun w => (Y w).zone))
      (h : ∀ o, X o ≤ Y o) (x : t.Hand Ω) : push X x ≤ push Y x
  natural (X : Ω → V.Sub) (g : Ω → Ω) (x y : t.Hand Ω)
      (h : ∀ i, g (ieval x i) = ieval y i) : push (fun o => X (g o)) x = push X y
  n : G.R
  many : t.M ≤ n
  few : n ≤ 2 * t.M
  size : |out.obj.dim - n * ErXtrClean.ravg (fun o => (S o).obj.dim)| ≤ δ
  upper {X Y : Ω → V.Sub} (lX : LegalFam (fun w => (X w).zone)) (lY : LegalFam (fun w => (Y w).zone)) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    ErXtrClean.ravg (fun x => subLeak (push X x) (push Y x)) ≤ n * ErXtrClean.ravg (fun o => subLeak (X o) (Y o))
  lower {X Y : Ω → V.Sub} (lX : LegalFam (fun w => (X w).zone)) (lY : LegalFam (fun w => (Y w).zone))
      (bX : ∀ o, (S o).lo ≤ X o ∧ X o ≤ (S o).hi)
      (bY : ∀ o, (S o).lo ≤ Y o ∧ Y o ≤ (S o).hi) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    n * ErXtrClean.ravg (fun o => subLeak (X o) (Y o)) ≤ ErXtrClean.ravg (fun x => subLeak (push X x) (push Y x)) + δ

section CodecBuild
variable {t : Tilt G} {Ω : Obj.{0}} [Nonempty Ω]

theorem subPi_inf {I : Obj.{0}} (sm : G.Small I)
    {A B : I → V.Sub} (hA : LegalFam (fun i => (A i).zone)) (hB : LegalFam (fun i => (B i).zone)) :
    subPi sm (HXSysGlobal.Obj.legal_const V) A hA ⊓ subPi sm (HXSysGlobal.Obj.legal_const V) B hB =
      subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => A i ⊓ B i) (legalFam_inf_sub hA hB) := by
  apply sub_ext; apply C.ext; ext v
  have hW : LegalFam (fun _ : I => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  let v' : C.Pin ⊤ (Knobs.pi (fun _ : I => V.wire)) := v
  have h1 : v' ∈ C.repr ⊤ (C.zoneInf (C.piZone sm (fun i => (A i).zone)) (C.piZone sm (fun i => (B i).zone))) ↔
      v' ∈ C.repr ⊤ (C.piZone sm (fun i => (A i ⊓ B i).zone)) := by
    rw [C.repr_zoneInf _ _ ⊤ v', C.repr_pi (s := ⊤) sm sm hW hA v', C.repr_pi (s := ⊤) sm sm hW hB v',
      C.repr_pi (s := ⊤) sm sm hW (legalFam_inf_sub hA hB) v']
    constructor
    · rintro ⟨ha, hb⟩ i
      exact (C.repr_zoneInf (A i).zone (B i).zone ⊤ _).mpr ⟨ha i, hb i⟩
    · intro h
      exact ⟨fun i => ((C.repr_zoneInf (A i).zone (B i).zone ⊤ _).mp (h i)).1,
        fun i => ((C.repr_zoneInf (A i).zone (B i).zone ⊤ _).mp (h i)).2⟩
  exact h1

theorem subPi_sup {I : Obj.{0}} (sm : G.Small I)
    {A B : I → V.Sub} (hA : LegalFam (fun i => (A i).zone)) (hB : LegalFam (fun i => (B i).zone)) :
    subPi sm (HXSysGlobal.Obj.legal_const V) A hA ⊔ subPi sm (HXSysGlobal.Obj.legal_const V) B hB =
      subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => A i ⊔ B i) (legalFam_sup_sub hA hB) := by
  have hle : subPi sm (HXSysGlobal.Obj.legal_const V) A hA ⊔ subPi sm (HXSysGlobal.Obj.legal_const V) B hB ≤
      subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => A i ⊔ B i) (legalFam_sup_sub hA hB) :=
    sup_le (subPi_mono sm hA (legalFam_sup_sub hA hB) fun i => le_sup_left)
      (subPi_mono sm hB (legalFam_sup_sub hA hB) fun i => le_sup_right)
  apply sub_eq_of_le_of_dim_ge hle
  have h1 := sub_dim_inf_add_sup (subPi sm (HXSysGlobal.Obj.legal_const V) A hA)
    (subPi sm (HXSysGlobal.Obj.legal_const V) B hB)
  rw [subPi_inf sm hA hB, subPi_dim, subPi_dim, subPi_dim] at h1
  rw [subPi_dim]
  have haA := approx_dim_of_legal (small_testable sm) hA
  have haB := approx_dim_of_legal (small_testable sm) hB
  have haI := approx_dim_of_legal (small_testable sm) (legalFam_inf_sub hA hB)
  have haS := approx_dim_of_legal (small_testable sm) (legalFam_sup_sub hA hB)
  have hsum_eq : hsum (I := I) (fun i => (A i ⊓ B i).dim) + hsum (I := I) (fun i => (A i ⊔ B i).dim) =
      hsum (I := I) (fun i => (A i).dim) + hsum (I := I) (fun i => (B i).dim) := by
    rw [← hsum_add sm haI haS, ← hsum_add sm haA haB]
    congr 1; funext i; exact sub_dim_inf_add_sup (A i) (B i)
  linarith only [h1, hsum_eq]

theorem subPi_leak {I : Obj.{0}} (sm : G.Small I)
    {A B : I → V.Sub} (hA : LegalFam (fun i => (A i).zone)) (hB : LegalFam (fun i => (B i).zone)) :
    subLeak (subPi sm (HXSysGlobal.Obj.legal_const V) A hA) (subPi sm (HXSysGlobal.Obj.legal_const V) B hB) =
      hsum (I := I) (fun i => subLeak (A i) (B i)) := by
  unfold subLeak
  rw [subPi_inf sm hA hB, subPi_dim, subPi_dim,
    ← hsum_sub sm (approx_dim_of_legal (small_testable sm) hA)
      (approx_dim_of_legal (small_testable sm) (legalFam_inf_sub hA hB))]

/-- Output sector: pad columns get `P` sector; bottom on source columns. -/
def pad {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (y : t.Key Ω) : Sector (t.Deck V) where
  lo := joinDeal y (legalFam_const_sub (⊥ : V.Sub)) hPl (iconst t.Col (Classical.choice ‹Nonempty Ω›))
  hi := joinDeal y (legalFam_const_sub (⊥ : V.Sub)) hPh (iconst t.Col (Classical.choice ‹Nonempty Ω›))
  le := subPi_mono t.smCol _ _ fun i => by
    split_ifs
    · exact le_rfl
    · exact (P _).le

theorem pad_le {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (y : t.Key Ω)
    {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (x : t.Hand Ω) :
    (pad hPl hPh y).lo ≤ joinDeal y hX hPl x := by
  unfold pad joinDeal; dsimp only
  exact subPi_mono t.smCol _ _ fun i => by
    split_ifs
    · exact bot_le
    · exact le_rfl

theorem pad_sup {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (y : t.Key Ω)
    {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (x : t.Hand Ω) :
    joinDeal y hX hPl x ⊔ (pad hPl hPh y).hi = joinDeal y hX hPh x := by
  unfold pad joinDeal; dsimp only
  rw [subPi_sup]
  exact subPi_congr t.smCol _ _ fun i => by
    split_ifs
    · exact sup_bot_eq _
    · exact sup_eq_right.mpr (P _).le

theorem pad_dim {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (y : t.Key Ω)
    {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (x : t.Hand Ω) :
    (pad hPl hPh y).obj.dim = (joinDeal y hX hPh x).dim - (joinDeal y hX hPl x).dim := by
  rw [SectorOps.dim_obj (pad hPl hPh y)]
  unfold pad joinDeal; dsimp only
  rw [subPi_dim, subPi_dim, subPi_dim, subPi_dim,
    ← hsum_sub t.smCol (approx_dim_of_legal (small_testable t.smCol) (legalFam_joinDeal y (legalFam_const_sub ⊥) hPh (iconst t.Col (Classical.choice ‹Nonempty Ω›))))
      (approx_dim_of_legal (small_testable t.smCol) (legalFam_joinDeal y (legalFam_const_sub ⊥) hPl (iconst t.Col (Classical.choice ‹Nonempty Ω›)))),
    ← hsum_sub t.smCol (approx_dim_of_legal (small_testable t.smCol) (legalFam_joinDeal y hX hPh x))
      (approx_dim_of_legal (small_testable t.smCol) (legalFam_joinDeal y hX hPl x))]
  congr 1; funext i
  by_cases h : src (ieval y i) <;> simp only [h, ↓reduceIte, sub_self]

theorem join_mono {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone)) (y : t.Key Ω)
    {X Y : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (hY : LegalFam (fun w => (Y w).zone))
    (h : ∀ o, X o ≤ Y o) (x : t.Hand Ω) :
    joinDeal y hX hPl x ≤ joinDeal y hY hPl x :=
  subPi_mono t.smCol _ _ fun i => by
    split_ifs
    · exact h _
    · exact le_rfl

set_option maxHeartbeats 600000 in
theorem join_leak [HFinite Ω] [Testable Ω] [Testable (t.Hand Ω)]
    {P : Ω → Sector V} (hPl : LegalFam (fun w => (P w).lo.zone)) (y : t.Key Ω)
    {X Y : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (hY : LegalFam (fun w => (Y w).zone)) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    ErXtrClean.ravg (fun x : t.Hand Ω => subLeak (joinDeal y hX hPl x) (joinDeal y hY hPl x)) =
      copies y * ErXtrClean.ravg (fun o => subLeak (X o) (Y o)) := by
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  have hleak_x (x : t.Hand Ω) :
      subLeak (joinDeal y hX hPl x) (joinDeal y hY hPl x) =
      hsum (I := t.Col) (fun i => if src (ieval y i) then subLeak (X (ieval x i)) (Y (ieval x i)) else 0) := by
    unfold joinDeal
    rw [subPi_leak]
    congr 1; funext i
    split_ifs
    · rfl
    · exact subLeak_self _
  simp_rw [hleak_x]
  let fC : t.Col → t.Hand Ω → G.R := fun i x =>
    if src (ieval y i) then subLeak (X (ieval x i)) (Y (ieval x i)) else 0
  have hfC_pair : ∃ u, Approx (I := ProdObj t.Col (t.Hand Ω)) (fun p => fC (left p) (right p)) u := by
    have hp : ∃ q : Arr (ProdObj t.Col (t.Hand Ω)) (fixed Prop), ∀ p, Truth (ieval q p) ↔ src (ieval y (left p)) := by
      obtain ⟨q0, hq0⟩ := internal_src (Ω := Ω)
      obtain ⟨q, hq⟩ := internalComp ⟨q0, rfl⟩ (internalComp (internal_eval y) (in_left (I := t.Col) (J := t.Hand Ω)))
      exact ⟨q, fun p => by rw [← congrFun hq p]; exact hq0 (ieval y (left p))⟩
    have hleak_pair : ∃ u, Approx (I := ProdObj t.Col (t.Hand Ω))
        (fun p => subLeak (X (ieval (right p) (left p))) (Y (ieval (right p) (left p)))) u := by
      let P' : Probe := ⟨ProdObj t.Col (t.Hand Ω), testable_prod (small_testable t.smCol) ‹Testable (t.Hand Ω)›⟩
      obtain ⟨ev, hev⟩ := internal_eval₂ (in_right (I := t.Col) (J := t.Hand Ω)) (in_left (I := t.Col) (J := t.Hand Ω))
      have hX' : LegalFam (fun p : ProdObj t.Col (t.Hand Ω) => (X (ieval (right p) (left p))).zone) := by
        have h1 := legalFam_comp hX ⟨ev, rfl⟩
        convert h1 using 1; funext p; rw [← congrFun hev p]
      have hY' : LegalFam (fun p : ProdObj t.Col (t.Hand Ω) => (Y (ieval (right p) (left p))).zone) := by
        have h1 := legalFam_comp hY ⟨ev, rfl⟩
        convert h1 using 1; funext p; rw [← congrFun hev p]
      exact approx_subLeak_of_legal P'.test hX' hY'
    obtain ⟨u, hu⟩ := approx_ite hp hleak_pair (approx_const _ 0)
    exact ⟨u, fun p => by have h := hu p; dsimp only [fC] at h ⊢; split_ifs at h ⊢ <;> exact h⟩
  rw [← ravg_hsum_comm (f := fC) t.smCol hfC_pair]
  unfold copies
  rw [mul_comm, ← hsum_mul_left t.smCol (ErXtrClean.ravg (fun o => subLeak (X o) (Y o))) (approx_copies_ind y)]
  congr 1; funext i
  dsimp only [fC]
  by_cases h : src (ieval y i)
  · simp only [h, ↓reduceIte, mul_one]
    exact @ravg_coord G t.Col Ω ⟨t.smCol.1⟩ ‹HFinite Ω› ‹Nonempty Ω› i (fun o => subLeak (X o) (Y o))
      (approx_subLeak_of_legal ‹Testable Ω› hX hY)
  · simp only [h, ↓reduceIte, mul_zero, ravg_const]

/-- Legality of `joinDeal` parameterized by an outer index `I` (for arbitrary pad `D`). -/
theorem legalFam_joinDeal_param {I : Obj.{0}} {D : Ω → V.Sub}
    (hD : LegalFam (fun w => (D w).zone)) (y : t.Key Ω)
    {X : I → Ω → V.Sub} (hX : LegalFam (fun p : ProdObj I Ω => (X (left p) (right p)).zone)) :
    LegalFam (fun p : ProdObj I (t.Hand Ω) => (joinDeal y
      (fun Q u => by
        obtain ⟨u1, hu1⟩ := zip_internal (internalConst Q.obj (left p)) ⟨u, rfl⟩
        have h1 := hX Q u1; convert h1 using 1; funext q
        change Law.code (X (left p) (ieval u q)).zone = Law.code (X (left (ieval u1 q)) (right (ieval u1 q))).zone
        rw [← congrFun hu1 q, left_zip, right_zip])
      hD (right p)).zone) := by
  intro Q u
  apply C.legal_piZone (indexPlot_const_rc Q t.Col) (fun _ => t.smCol)
  · have hW_leg : LegalFam (fun _ : t.Col => V.wire) := fun P' _ => κ.allWire.legal_all V.wire P'
    exact row_of_legalFam hW_leg
  · intro P' v k hk
    by_cases hne : Nonempty P'
    · obtain ⟨p0⟩ := hne; obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
      have hkeq (a : P') : k a = ieval ka a := payload_inj (hka a)
      have hk_int : IsInternal (A := P'.obj) (B := t.Col) k := ⟨ka, funext fun a => hkeq a⟩
      have hp : ∃ r : Arr P'.obj (fixed Prop), ∀ a, Truth (ieval r a) ↔ src (ieval y (k a)) := by
        obtain ⟨q0, hq0⟩ := internal_src (Ω := Ω)
        obtain ⟨r, hr⟩ := internalComp ⟨q0, rfl⟩ (internalComp (internal_eval y) hk_int)
        exact ⟨r, fun a => by rw [← congrFun hr a]; exact hq0 (ieval y (k a))⟩
      obtain ⟨r, hr⟩ := hp
      have hX_p : C.zoneSpace.plot (I := P') (fun a => Law.code (X (left (ieval u (ieval v a))) (ieval (right (ieval u (ieval v a))) (k a))).zone) := by
        have hL : IsInternal (A := P'.obj) (fun a => left (ieval u (ieval v a))) :=
          internalComp in_left (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)
        have hR : IsInternal (A := P'.obj) (fun a => ieval (right (ieval u (ieval v a))) (k a)) :=
          internal_eval₂ (internalComp in_right (internalComp ⟨u, rfl⟩ ⟨v, rfl⟩)) hk_int
        obtain ⟨w, hw⟩ := zip_internal hL hR
        have h1 := hX P' w
        convert h1 using 1; funext a
        change Law.code (X (left (ieval u (ieval v a))) (ieval (right (ieval u (ieval v a))) (k a))).zone =
          Law.code (X (left (ieval w a)) (right (ieval w a))).zone
        rw [← congrFun hw a, left_zip, right_zip]
      have hD_p : C.zoneSpace.plot (I := P') (fun a => Law.code (D (right (ieval y (k a)))).zone) := by
        obtain ⟨w, hw⟩ := internalComp in_right (internalComp (internal_eval y) hk_int)
        have h1 := hD P' w
        convert h1 using 1; funext a; rw [← congrFun hw a]
      exact C.zoneSpace.patch r hX_p hD_p
        (fun a ha => by dsimp only; rw [ite_eq_left ((hr a).mp ha)])
        (fun a ha => by dsimp only; rw [ite_eq_right (mt (hr a).mpr ha)])
    · exact C.zoneSpace.empty hne _

theorem legalFam_joinDeal_hand {X D : Ω → V.Sub}
    (hX : LegalFam (fun w => (X w).zone)) (hD : LegalFam (fun w => (D w).zone)) (y : t.Key Ω) :
    LegalFam (fun x : t.Hand Ω => (joinDeal y hX hD x).zone) := by
  have hP' := legalFam_joinDeal_param (I := fixed Unit) hD y
    (X := fun _ w => X w) (legalFam_comp hX (in_right (I := fixed Unit) (J := Ω)))
  have h1' := legalFam_comp hP' (zip_internal (internalConst (t.Hand Ω) (B := fixed Unit) (std ())) (internalId (t.Hand Ω)))
  convert h1' using 1; funext x; rw [right_zip]

set_option maxHeartbeats 800000 in
theorem encode [HFinite Ω] [Testable Ω] [Testable (t.Hand Ω)]
    {S P : Ω → Sector V}
    (hSh : LegalFam (fun w => (S w).hi.zone)) (hSl : LegalFam (fun w => (S w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (hPl : LegalFam (fun w => (P w).lo.zone))
    (y : t.Key Ω) (A : t.Mat) (many : t.M ≤ copies y)
    (δ : G.R)
    (h : haveI : HFinite (t.Hand Ω) := arr_finite
         haveI : Nonempty (t.Hand Ω) := arr_nonempty
         ErXtrClean.ravg (damage S P hSh hSl hPh hPl A y) ≤ δ) :
    Nonempty (Codec t S δ) := by
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  let f := fold V A
  let fW := foldWireMap V A
  let s := pad hPl hPh y
  let cellJoinOf (F : t.Col → V.Sub) : (t.Deck V).Sub :=
    if hL : LegalFam (fun i : t.Col => (F i).zone)
    then subPi t.smCol (HXSysGlobal.Obj.legal_const V) F hL
    else ⊥
  let cellJoin (X : Ω → V.Sub) (x : t.Hand Ω) : (t.Deck V).Sub :=
    cellJoinOf (fun i : t.Col => if src (ieval y i) then X (ieval x i) else (P (right (ieval y i))).lo)
  have hcell_eq {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) (x : t.Hand Ω) :
      cellJoin X x = joinDeal y hX hPl x := by
    dsimp only [cellJoin, cellJoinOf, joinDeal]; exact dite_eq_left (legalFam_joinDeal y hX hPl x)
  have hcell_nat (X : Ω → V.Sub) (g : Ω → Ω) (x z : t.Hand Ω) (he : ∀ i, g (ieval x i) = ieval z i) :
      cellJoin (fun o => X (g o)) x = cellJoin X z :=
    congrArg cellJoinOf (funext fun i => by dsimp only; rw [he i])
  have hcell_mono {X Y : Ω → V.Sub} (lX : LegalFam (fun w => (X w).zone))
      (lY : LegalFam (fun w => (Y w).zone)) (hXY : ∀ o, X o ≤ Y o) (x : t.Hand Ω) :
      send f s (cellJoin X x) ≤ send f s (cellJoin Y x) := by
    rw [hcell_eq lX, hcell_eq lY]
    exact send_mono f s (join_mono hPl y lX lY hXY x)
  have hcell_leg {X : Ω → V.Sub} (hX : LegalFam (fun w => (X w).zone)) :
      LegalFam (fun x : t.Hand Ω => (send f s (cellJoin X x)).zone) := by
    have h2 := legalFam_send_wireMap fW s (legalFam_joinDeal_hand hX hPl y)
    convert h2 using 1; funext x; rw [hcell_eq hX x]; rfl
  have hcell_leg_param {I : Obj.{0}} {X : I → Ω → V.Sub}
      (hX : LegalFam (fun p : ProdObj I Ω => (X (left p) (right p)).zone)) :
      LegalFam (fun p : ProdObj I (t.Hand Ω) => (send f s (cellJoin (X (left p)) (right p))).zone) := by
    have h1 := legalFam_send_wireMap fW s (legalFam_joinDeal_param hPl y hX)
    convert h1 using 1; funext p
    have hXp : LegalFam (fun w => (X (left p) w).zone) := fun Q u => by
      obtain ⟨u1, hu1⟩ := zip_internal (internalConst Q.obj (left p)) ⟨u, rfl⟩
      have hq := hX Q u1; convert hq using 1; funext q
      change Law.code (X (left p) (ieval u q)).zone = Law.code (X (left (ieval u1 q)) (right (ieval u1 q))).zone
      rw [← congrFun hu1 q, left_zip, right_zip]
    rw [hcell_eq hXp (right p)]; rfl
  have hdamage_app : ∃ u, Approx (I := t.Hand Ω) (damage S P hSh hSl hPh hPl A y) u := by
    have him1 := approx_dim_of_legal ‹Testable (t.Hand Ω)› (legalFam_image_wireMap fW (legalFam_joinDeal_hand hSh hPl y))
    have him2 := approx_dim_of_legal ‹Testable (t.Hand Ω)› (legalFam_image_wireMap fW (legalFam_joinDeal_hand hSl hPh y))
    have hin1 := approx_dim_of_legal ‹Testable (t.Hand Ω)› (legalFam_joinDeal_hand hSh hPl y)
    have hin2 := approx_dim_of_legal ‹Testable (t.Hand Ω)› (legalFam_joinDeal_hand hSl hPh y)
    unfold damage cost
    exact approx_add
      (approx_add (approx_sub hin1 him1) (approx_sub (approx_const _ _) him1))
      (approx_add (approx_sub hin2 him2) (approx_sub (approx_const _ _) him2))
  refine ⟨⟨s, fun X x => send f s (cellJoin X x),
    fun hX => hcell_leg hX,
    fun hX => hcell_leg_param hX,
    fun lX lY hXY x => hcell_mono lX lY hXY x,
    fun X g x z he => by rw [hcell_nat X g x z he],
    copies y, many, copies_bound y, ?_, ?_, ?_⟩⟩
  · apply le_trans _ h
    have he (o : Ω) : (S o).obj.dim = subLeak (S o).hi (S o).lo := by
      rw [subLeak, inf_eq_right.mpr (S o).le, SectorOps.dim_obj]
    simp_rw [he]
    rw [← join_leak hPl y hSh hSl]
    have hg (x : t.Hand Ω) :
        |s.obj.dim - subLeak (joinDeal y hSh hPl x) (joinDeal y hSl hPl x)| ≤
          damage S P hSh hSl hPh hPl A y x := by
      have hl := join_mono hPl y hSl hSh (fun o => (S o).le) x
      dsimp only [s]; unfold damage
      rw [pad_dim hPl hPh y hSl x, subLeak, inf_eq_right.mpr hl]
      have hb1 := (cost_bounds (fold V A) (joinDeal y hSl hPh x)).2.2
      have hb2 := (cost_bounds (fold V A) (joinDeal y hSh hPl x)).2.2
      rw [abs_le] at hb1 hb2 ⊢
      exact ⟨by linarith only [hb1.1, hb1.2, hb2.1, hb2.2], by linarith only [hb1.1, hb1.2, hb2.1, hb2.2]⟩
    have hleak_app : ∃ u, Approx (I := t.Hand Ω)
        (fun x => subLeak (joinDeal y hSh hPl x) (joinDeal y hSl hPl x)) u :=
      approx_subLeak_of_legal ‹Testable (t.Hand Ω)› (legalFam_joinDeal_hand hSh hPl y) (legalFam_joinDeal_hand hSl hPl y)
    rw [abs_le]
    constructor
    · rw [← ravg_neg hdamage_app, ← ravg_const (t.Hand Ω) s.obj.dim, ← ravg_sub (approx_const _ _) hleak_app]
      exact ravg_mono (approx_neg hdamage_app) (approx_sub (approx_const _ _) hleak_app) fun x => (abs_le.mp (hg x)).1
    · rw [← ravg_const (t.Hand Ω) s.obj.dim, ← ravg_sub (approx_const _ _) hleak_app]
      exact ravg_mono (approx_sub (approx_const _ _) hleak_app) hdamage_app fun x => (abs_le.mp (hg x)).2
  · intro X Y lX lY
    rw [← join_leak hPl y lX lY]
    refine ravg_mono (approx_subLeak_of_legal ‹Testable (t.Hand Ω)› (hcell_leg lX) (hcell_leg lY))
      (approx_subLeak_of_legal ‹Testable (t.Hand Ω)› (legalFam_joinDeal_hand lX hPl y) (legalFam_joinDeal_hand lY hPl y)) fun x => ?_
    rw [hcell_eq lX x, hcell_eq lY x]
    exact leak_send f s _ _
  · intro X Y lX lY bx by'
    rw [← join_leak hPl y lX lY]
    have hsend_app := approx_subLeak_of_legal ‹Testable (t.Hand Ω)› (hcell_leg lX) (hcell_leg lY)
    refine le_trans ?_ (add_le_add le_rfl h)
    rw [← ravg_add hsend_app hdamage_app]
    refine ravg_mono (approx_subLeak_of_legal ‹Testable (t.Hand Ω)› (legalFam_joinDeal_hand lX hPl y) (legalFam_joinDeal_hand lY hPl y))
      (approx_add hsend_app hdamage_app) fun x => ?_
    rw [hcell_eq lX x, hcell_eq lY x]
    unfold damage
    rw [← pad_sup hPl hPh y hSl x]
    exact leak_send_lower f s
      (join_mono hPl y lX hSh (fun o => (bx o).2) x)
      (join_mono hPl y lY hSh (fun o => (by' o).2) x)
      (join_mono hPl y hSl lX (fun o => (bx o).1) x)
      (join_mono hPl y hSl lY (fun o => (by' o).1) x)
      (pad_le hPl hPh y hSl x)

theorem codec [HFinite Ω] [Testable Ω] [Testable (t.Hand Ω)]
    [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    {S P : Ω → Sector V}
    (hSh : LegalFam (fun w => (S w).hi.zone)) (hSl : LegalFam (fun w => (S w).lo.zone))
    (hPh : LegalFam (fun w => (P w).hi.zone)) (hPl : LegalFam (fun w => (P w).lo.zone))
    (ε : G.R)
    (s : haveI : HFinite (Draw Ω) := finite_prod
         haveI : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
         Stable (deal (secHi S) (secLo P)) ε)
    (p : haveI : HFinite (Draw Ω) := finite_prod
         haveI : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
         Stable (deal (secLo S) (secHi P)) ε) :
    Nonempty (Codec t S (4 * (8 * t.B * V.dim + 10 * t.M * ε))) := by
  obtain ⟨A, y, m, h⟩ := freeze (t := t) S P hSh hSl hPh hPl s p
  exact encode hSh hSl hPh hPl y A m _ h

end CodecBuild

end DitherCodec

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
