import Mathlib
import Conjectures.Bsd.W28JetVanKernelField

open Conjectures.Bsd Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet

/-- As in W28JetCoeffField (lines 126–133), map the finite field back through
the scalar equivalence. Here the same field works for all coefficients of
the new section, by the expansion in W28JetCoeffFieldPaysBandsec. -/
private theorem sectionBased (E : SeedEcTower.Curve) (P : E.Proj SeedEcTower.KB)
    (F : IntermediateField ℚ SeedEcTower.KB) [FiniteDimensional ℚ F]
    (hF : ∀ (k : ℕ) (j : Fin k) (i : ℕ), PowerSeries.coeff i
      (taylor E P (band E SeedEcTower.KB k j)) ∈ F)
    {n : ℕ} (x : Fin n → SeedC03.KB) (hx : ∀ j, kbEquiv (x j) ∈ F) :
    Budget.Based ⊤ (fun _ ↦ {y | ∃ i : ℕ, kbEquiv.symm (PowerSeries.coeff i
      (taylor E P (bandSec E SeedEcTower.KB n (kbEquiv ∘ x)))) = y}) := by
  let φ : SeedEcTower.KB →ₐ[ℚ] SeedC03.KB :=
    { kbEquiv.symm.toRingHom with commutes' := fun q ↦ by simp }
  refine ⟨⟨F.map φ, inferInstance⟩, le_top, Filter.Eventually.of_forall fun _ y hy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hy
  refine ⟨PowerSeries.coeff i (taylor E P (bandSec E SeedEcTower.KB n (kbEquiv ∘ x))),
    ?_, rfl⟩
  rw [W28JetCoeffFieldPaysBandsec.1]
  exact F.sum_mem fun j _ ↦ F.mul_mem (hx j) (hF n j i)

theorem Conjectures.Bsd.W28JetVanKernelJetspec : ((∀ {E : Conjectures.Bsd.SeedEcTower.Curve} (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (w b : ℝ) (J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b)), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec E w g b J → ∀ D : ℕ, Conjectures.Bsd.RadcomMegaC07C08.usize b D < Conjectures.Bsd.RadcomMegaC07C08.usize w D → ∃ x : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D) → Conjectures.Bsd.SeedC03.KB, x ≠ 0 ∧ (J D).mulVec x = 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.usize b D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x))) ∧ (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (w b : ℝ) (J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b)) (F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec E w g b J → FiniteDimensional ℚ F → (∀ (n : ℕ) (j : Fin n) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) ∈ F) → ∀ D : ℕ, Conjectures.Bsd.RadcomMegaC07C08.usize b D < Conjectures.Bsd.RadcomMegaC07C08.usize w D → ∃ x : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D) → Conjectures.Bsd.SeedC03.KB, x ≠ 0 ∧ (J D).mulVec x = 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.usize b D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)) ∧ (∀ j, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv (x j) ∈ F) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)))) = y})) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (m n : ℕ) (F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB), FiniteDimensional ℚ F → m < n → (∀ (k : ℕ) (j : Fin k) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB k j)) ∈ F) → ∃ x : Fin n → Conjectures.Bsd.SeedC03.KB, x ≠ 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E P m (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)) ∧ (∀ j, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv (x j) ∈ F) ∧ (∀ i : ℕ, i < m → PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x))) = 0) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)))) = y})) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (m n : ℕ) (F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB) (d : Conjectures.Bsd.RadcomMegaC07C08.Bill), m < n → (∀ (k : ℕ) (j : Fin k) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB k j)) ∈ F) → (∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))) = y})) → (∀ x : Fin n → Conjectures.Bsd.SeedC03.KB, ∃ b : Fin n → Conjectures.Bsd.RadcomMegaC07C08.Bill, (∀ j, 0 ≤ b j) ∧ ∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (b j) (x j)) → ∃ x : Fin n → Conjectures.Bsd.SeedC03.KB, x ≠ 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E P m (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)) ∧ (∀ j, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv (x j) ∈ F) ∧ ∃ d' : Conjectures.Bsd.RadcomMegaC07C08.Bill, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)))) = y}))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E g w b J hJ D hdim
    obtain ⟨c, hc, hv⟩ := W28JetVanKernelField.2.2.1 E (toTowerPoint E g).toProj _ _ hdim
    let x := kbEquiv.symm ∘ c
    have hx : kbEquiv ∘ x = c := by
      funext j
      simp [x]
    have hn : x ≠ 0 := by
      intro hz
      apply hc
      rw [← hx, hz]
      funext j
      simp
    rw [← hx] at hv
    exact ⟨x, hn, (hJ.2 D x).mpr (by rw [ite_eq_left hdim]; exact hv), hv⟩
  · intro E g w b J F hJ hfin hF D hdim
    obtain ⟨x, hn, hv, hx⟩ := W28JetVanKernelField.2.2.2 E (toTowerPoint E g).toProj
      _ _ F hdim hF
    exact ⟨x, hn, (hJ.2 D x).mpr (by rw [ite_eq_left hdim]; exact hv), hv, hx,
      sectionBased E (toTowerPoint E g).toProj F hF x hx⟩
  · intro E P m n F hfin hdim hF
    obtain ⟨x, hn, hv, hx⟩ := W28JetVanKernelField.2.2.2 E P m n F hdim hF
    exact ⟨x, hn, hv, hx, PowerSeries.X_pow_dvd_iff.mp hv, sectionBased E P F hF x hx⟩
  · intro E P m n F d hdim hF hp hc
    obtain ⟨x, hn, hv, hx⟩ := W28JetVanKernelField.2.2.2 E P m n F hdim hF
    obtain ⟨b, hb, hcover⟩ := hc x
    refine ⟨x, hn, hv, hx, d + ∑ j, b j, ?_⟩
    refine W28JetCoeffFieldPaysBandsec.2.2.2.2.2.2 E P n (kbEquiv ∘ x) d b hb ?_ hp
    intro j
    simpa only [Function.comp_apply, RingEquiv.symm_apply_apply] using hcover j
