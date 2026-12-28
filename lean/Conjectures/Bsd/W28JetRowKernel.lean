import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetRowKernel : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} (w b : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E), (∀ (D : ℕ) (x : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D) → Conjectures.Bsd.SeedC03.KB), Matrix.mulVec (fun (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)) => Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) x = 0 ↔ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.usize b D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x))) ∧ (∀ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ J → (∀ D : ℕ, Conjectures.Bsd.RadcomMegaC07C08.usize b D < Conjectures.Bsd.RadcomMegaC07C08.usize w D) → Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec E w g b J)) := by
  intro E w b g
  have hkernel : ∀ (D : ℕ) (x : Fin (usize w D) → SeedC03.KB),
      Matrix.mulVec (fun (i : Fin (usize b D)) (j : Fin (usize w D)) =>
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))) x = 0 ↔
        CurveJet.Van E (toTowerPoint E g).toProj (usize b D)
          (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x)) := by
    intro D x
    have hsum : ∀ s : Finset (Fin (usize w D)),
        CurveJet.taylor E (toTowerPoint E g).toProj
            (∑ j ∈ s, kbEquiv (x j) • CurveJet.band E SeedEcTower.KB (usize w D) j) =
          ∑ j ∈ s, kbEquiv (x j) •
            CurveJet.taylor E (toTowerPoint E g).toProj
              (CurveJet.band E SeedEcTower.KB (usize w D) j) := by
      intro s
      induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
    have hcoeff : ∀ i : ℕ,
        PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))) =
          ∑ j, PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.band E SeedEcTower.KB (usize w D) j)) * kbEquiv (x j) := by
      intro i
      show PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
          (∑ j, kbEquiv (x j) • CurveJet.band E SeedEcTower.KB (usize w D) j)) = _
      rw [hsum Finset.univ]
      simp [map_sum, mul_comm]
    constructor
    · intro h
      show PowerSeries.X ^ usize b D ∣ CurveJet.taylor E (toTowerPoint E g).toProj
        (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [hcoeff i]
      have hi' := congrFun h ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi'
      have h2 := congrArg kbEquiv hi'
      simpa [map_sum] using h2
    · intro h
      have h0 : ∀ i < usize b D,
          PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp h
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hi := h0 i.val i.isLt
      rw [hcoeff i.val] at hi
      have h2 := congrArg kbEquiv.symm hi
      simpa [map_sum] using h2
  refine ⟨hkernel, fun J hJ hglob hlt => ⟨hglob, fun D x => ?_⟩⟩
  rw [if_pos (hlt D)]
  have hmul : (J D).mulVec x =
      Matrix.mulVec (fun (i : Fin (usize b D)) (j : Fin (usize w D)) =>
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))) x := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [hJ D i j]
  rw [hmul]
  exact hkernel D x
