import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det
import Conjectures.Bsd.ClosureP03TowerExistence.BaseMaps

import Conjectures.Bsd.W28Coords07Of04

open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC04C06
open Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped PowerSeries
open PowerSeries
noncomputable section
namespace W28JetBridge

set_option maxHeartbeats 900000 in
theorem band_eq (E : Curve) (n : ℕ) (j : Fin n) :
    CurveJet.band E SeedC03.KB n j = curveBand E SeedC03.KB n j := by
  rfl'

theorem point_eq (E : Curve) (P : curvePoint E) :
    toTowerPoint E P = E.map kbEquiv.toRingHom P := by
  cases P <;> rfl

theorem arc_eq (E : Curve) : curveArc E SeedC03.KB = E.arc SeedC03.KB :=
  (E.existsUnique_of_constantCoeff (A := SeedC03.KB) X constantCoeff_X).unique
    (Classical.epsilon_spec (E.existsUnique_of_constantCoeff _ constantCoeff_X).exists) (E.arc_z _)

theorem arcAt_map (E : Curve) (P : curvePoint E) :
    Curve.Proj.map (PowerSeries.map kbEquiv.toRingHom) (curveArcAt E SeedC03.KB (Curve.Point.toProj P)) =
      CurveJet.arcAt E (toTowerPoint E P).toProj := by
  let _ : E.Smooth KB⟦X⟧ := E.smooth_map C
  have ho : Curve.Proj.map (PowerSeries.map kbEquiv.toRingHom) (E.arc SeedC03.KB) =
      E.arc KB := by
    exact Curve.map_arc_of_z E _ _ (by simp [isUnit_iff_constantCoeff]) (by simp)
  have hc : (PowerSeries.map kbEquiv.toRingHom).comp C = C.comp kbEquiv.toRingHom := by
    ext a
    simp
  erw [point_eq, Curve.Point.toProj_map]
  unfold curveArcAt CurveJet.arcAt
  erw [arc_eq, Curve.Proj.map_add, ho, Curve.Proj.map_map, Curve.Proj.map_map, hc]
  rfl

abbrev K := SeedC03.KB
abbrev H := PowerSeries K
abbrev φ : K →+* K := kbEquiv.toRingHom
abbrev φs := PowerSeries.map φ
theorem local_hom : IsLocalHom φs := by
  constructor
  intro x
  simp only [φs, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro h e
  apply h
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, e, map_zero]

def ev (E : Curve) (P : E.Proj H) : (E.X K).Fn →+* H :=
  (AG.Space.Fn.eval (X := E.X K) (R := AG.LR.of K H) P).toRingHom

theorem eval_row {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Curve) (d j : ℕ) (x u : R) :
    f (lattesRow E d j x u) = lattesRow E d j (f x) (f u) := by
  induction d using Nat.strong_induction_on generalizing j x u with
  | ind d ih =>
    conv => lhs; rw [lattesRow]
    conv => rhs; rw [lattesRow]
    by_cases hd : d = 0
    · simp [hd]
    have hi : lattesStep d (j % 4) < d := by unfold lattesStep; omega
    simp only [hd, ↓reduceDIte, map_mul, ih _ hi, lattesPre, lattesNum, lattesDen,
      lattesQuad, apply_ite f, map_pow, map_sub, map_add, map_mul, map_ofNat, map_intCast]

theorem eval_form {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Curve) (n j : ℕ) (x y z : R) :
    f (lattesForm E n j x y z) = lattesForm E n j (f x) (f y) (f z) := by
  simp only [lattesForm, lattesHalf, apply_ite f, map_mul, map_pow, eval_row]

theorem eval_band (E : Curve) (n : ℕ) (j : Fin n) (P : E.Proj H) :
    ev E P (curveBand E K n j) = lattesForm E n j P.x P.y P.z :=
  eval_form (ev E P) E n j (E.sx K) (E.sy K) (E.sz K)

theorem band_map (E : Curve) (n : ℕ) (j : Fin n) (P : E.Proj H) :
    ev E (P.map φs) (CurveJet.band E K n j) = φs (ev E P (curveBand E K n j)) := by
  let _ : IsLocalHom φs := local_hom
  rw [band_eq, eval_band, eval_band, eval_form]
  change lattesForm E n j (P.map φs).toRaw.x (P.map φs).toRaw.y (P.map φs).toRaw.z = _
  rw [Curve.Proj.toRaw_map_of_local]
  rfl

theorem ev_smul (E : Curve) (P : E.Proj H) (a : K) (s : (E.X K).Fn) :
    ev E P (a • s) = C a * ev E P s := by
  rw [Algebra.smul_def, map_mul]
  rfl

theorem sec_map (E : Curve) (n : ℕ) (x : Fin n → K) (P : E.Proj H) :
    ev E (P.map φs) (CurveJet.bandSec E K n (kbEquiv ∘ x)) =
      φs (ev E P (curveBandSec E K n x)) := by
  change ev E _ (∑ j, kbEquiv (x j) • CurveJet.band E K n j) =
    φs (ev E P (∑ j, x j • curveBand E K n j))
  simp only [map_sum, ev_smul, band_map, map_mul, φs, PowerSeries.map_C]
  rfl

theorem van_iff (E : Curve) (P : curvePoint E) (r n : ℕ) (x : Fin n → K) :
    CurveJet.Van E (toTowerPoint E P).toProj r (CurveJet.bandSec E K n (kbEquiv ∘ x)) ↔
      curveVan E K (Curve.Point.toProj P) r (curveBandSec E K n x) := by
  change X^r ∣ ev E (CurveJet.arcAt E (toTowerPoint E P).toProj)
    (CurveJet.bandSec E K n (kbEquiv ∘ x)) ↔
    X^r ∣ ev E (curveArcAt E K (Curve.Point.toProj P)) (curveBandSec E K n x)
  rw [← arcAt_map E P, sec_map, X_pow_dvd_iff, X_pow_dvd_iff]
  simp only [φs, PowerSeries.coeff_map, map_eq_zero_iff φ φ.injective]

def liftBill (d : Bill) : RadcomMegaC07C08.Bill := ⟨d.fn, d.cofinite, d.field⟩

theorem liftPays {d : Bill} {s : ℕ → Set SeedC03.KB} (h : Budget.Pays d s) :
    RadcomMegaC07C08.Budget.Pays (liftBill d) s := by
  intro ε he
  filter_upwards [h ε he] with D hD
  obtain ⟨a,h0,ha,hx⟩ := hD
  refine ⟨liftBill a,h0,ha,fun x h => ?_⟩
  exact hx x h

theorem liftGoodAtom (k : ℕ) (n : ℕ → ℕ)
    (a : ∀ D, Matrix (Fin (n D)) (Fin (n D)) SeedC03.KB)
    (h : Mold.Good ⊤ (Mold.atom k n a)) :
    RadcomMegaC07C08.Mold.Good ⊤ (RadcomMegaC07C08.Mold.atom k n a) := by
  obtain ⟨hf,hb,hp,hi⟩ := h
  refine ⟨hf,hb,?_,hi⟩
  have hz := liftPays hp
  rw [show liftBill 0 = 0 from rfl] at hz
  exact hz

theorem liftGood (w : ℝ) (h : Mold.Good ⊤ (moldUnary w)) :
    RadcomMegaC07C08.Mold.Good ⊤ (RadcomMegaC07C08.Mold.unary w) :=
  liftGoodAtom 1 (usize w) (fun _ => 1) h

theorem global_iff (w b : ℝ) (M : (RadcomMegaC07C08.Mold.unary w).Mat
    (RadcomMegaC07C08.Mold.unary b)) :
    RadcomMegaC07C08.Mold.Mat.Global ⊤ M ↔
      @Mold.Mat.Global (moldUnary w) (moldUnary b) ⊤ M := by
  constructor
  · exact E159Aux.global_matTr
  · intro h
    obtain ⟨d,hd⟩ := h.paid
    exact ⟨⟨liftGood w h.src, liftGood b h.tgt, h.grade, h.based, h.left, h.right⟩,
      liftBill d, liftPays hd⟩

theorem spec_eq (E : Curve) (w b : ℝ) (P : curvePoint E) :
    CurveJet.JetSpec E w P b = curveJetSpec E w P b := by
  funext M
  apply propext
  unfold CurveJet.JetSpec curveJetSpec
  refine and_congr (global_iff w b M) ?_
  refine forall_congr' (fun D => ?_)
  refine forall_congr' (fun x => ?_)
  refine iff_congr Iff.rfl ?_
  by_cases h : usize b D < usize w D
  · have h' : RadcomMegaC07C08.usize b D < RadcomMegaC07C08.usize w D := h
    simp only [h,h',ite_true]
    exact van_iff E P _ _ x
  · have h' : ¬RadcomMegaC07C08.usize b D < RadcomMegaC07C08.usize w D := h
    simp only [h,h',ite_false]
    exact Iff.rfl

theorem jet_eq (W : SeedC03.Coh) [i : Coords W] (E : Curve) (t w : ℝ)
    (P : curvePoint E) (z : ℝ) :
    @RadcomMegaC07C08.CohExt.jet W (E159Aux.coords07 W) E t w P z = cohJet W E t w P z := by
  unfold RadcomMegaC07C08.CohExt.jet
  rw [spec_eq E w (min w z) P]
  rfl

end W28JetBridge
end

theorem Conjectures.Bsd.W28Coords07JetOf04 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W], ∃ inst07 : Conjectures.Bsd.RadcomMegaC07C08.Coords W, inst07.toZonal.toHere = inst04.toZonal.toHere ∧ (∀ t w : ℝ, @Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary W inst07 t w = @Conjectures.Bsd.RadcomMegaC04C06.cohUnary W inst04 t w) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (z : ℝ), @Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W inst07 E t w g z = @Conjectures.Bsd.RadcomMegaC04C06.cohJet W inst04 E t w g z) ∧ ∀ {P : Conjectures.Bsd.SeedC04.GoodSet} [hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P] [hreg04 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst04.toZonal.toHere P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E) (q04 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst04.toZonal.toHere P hreg04 E), q07 ≍ q04 → (∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, @Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf W inst07.toZonal.toHere P hreg07 E q07 A = @Conjectures.Bsd.RadcomMegaC04C06.pktRf W P E inst04.toZonal.toHere hreg04 q04 A) ∧ @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst07.toZonal.toHere P hreg07 E q07 = @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst04.toZonal.toHere P hreg04 E q04) := by
  intro W i
  refine ⟨E159Aux.coords07 W, rfl, fun _ _ => rfl, W28JetBridge.jet_eq W, ?_⟩
  intro P h7 h4 E q7 q4 h
  have e : q7 = q4 := eq_of_heq h
  subst q7
  exact ⟨fun _ => rfl, rfl⟩
