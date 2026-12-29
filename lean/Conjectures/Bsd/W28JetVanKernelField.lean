import Conjectures.Bsd.W28JetCoeffFieldPaysBandsec

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetVanKernelField : ((∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (r n : ℕ) (c : Fin n → Conjectures.Bsd.SeedEcTower.KB), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E P r (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n c) ↔ ∀ i : ℕ, i < r → ∑ j, c j * PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) = 0) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (m n : ℕ), Module.finrank Conjectures.Bsd.SeedEcTower.KB (LinearMap.ker (Matrix.mulVecLin (fun (i : Fin m) (j : Fin n) => PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))))) + Module.finrank Conjectures.Bsd.SeedEcTower.KB (LinearMap.range (Matrix.mulVecLin (fun (i : Fin m) (j : Fin n) => PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))))) = n ∧ Module.finrank Conjectures.Bsd.SeedEcTower.KB (LinearMap.ker (Matrix.mulVecLin (fun (i : Fin m) (j : Fin n) => PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))))) + m ≥ n) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (m n : ℕ), m < n → ∃ c : Fin n → Conjectures.Bsd.SeedEcTower.KB, c ≠ 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E P m (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n c)) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (m n : ℕ) (F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB), m < n → (∀ (k : ℕ) (j : Fin k) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB k j)) ∈ F) → ∃ x : Fin n → Conjectures.Bsd.SeedC03.KB, x ≠ 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.Van E P m (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv ∘ x)) ∧ ∀ j, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv (x j) ∈ F)) := by
  have hformula := Conjectures.Bsd.W28JetCoeffFieldPaysBandsec.1
  have hvan : ∀ (E : SeedEcTower.Curve) (P : E.Proj SeedEcTower.KB) (r n : ℕ)
      (c : Fin n → SeedEcTower.KB),
      CohExt.CurveJet.Van E P r (CohExt.CurveJet.bandSec E SeedEcTower.KB n c) ↔
        ∀ i : ℕ, i < r → ∑ j, c j * PowerSeries.coeff i
          (CohExt.CurveJet.taylor E P (CohExt.CurveJet.band E SeedEcTower.KB n j)) = 0 := by
    intro E P r n c
    show PowerSeries.X ^ r ∣ CohExt.CurveJet.taylor E P
        (CohExt.CurveJet.bandSec E SeedEcTower.KB n c) ↔ _
    rw [PowerSeries.X_pow_dvd_iff]
    constructor
    · intro h i hi
      rw [← hformula E P n c i]
      exact h i hi
    · intro h i hi
      rw [hformula E P n c i]
      exact h i hi
  have hdim : ∀ (K : Type) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin A)) +
        Module.finrank K (LinearMap.range (Matrix.mulVecLin A)) = n ∧
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin A)) + m ≥ n := by
    intro K _ m n A
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
    have hdom : Module.finrank K (Fin n → K) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hrange : Module.finrank K (LinearMap.range (Matrix.mulVecLin A)) ≤ m := by
      calc Module.finrank K _ ≤ Module.finrank K (Fin m → K) :=
            Submodule.finrank_le _
        _ = m := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    constructor <;> omega
  have hker : ∀ (K : Type) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      m < n → ∃ y : Fin n → K, y ≠ 0 ∧ A.mulVec y = 0 := by
    intro K _ m n A hlt
    have hdim' := (hdim K m n A).2
    have hne : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hdim'
      simp at hdim'
      omega
    obtain ⟨y, hyker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨y, hy0, ?_⟩
    have hy : Matrix.mulVecLin A y = 0 := LinearMap.mem_ker.mp hyker
    rwa [Matrix.mulVecLin_apply] at hy
  refine ⟨hvan, ?_, ?_, ?_⟩
  · intro E P m n
    exact hdim SeedEcTower.KB m n _
  · intro E P m n hlt
    obtain ⟨c, hc0, hc⟩ := hker SeedEcTower.KB m n
      (fun (i : Fin m) (j : Fin n) => PowerSeries.coeff i.val
        (CohExt.CurveJet.taylor E P (CohExt.CurveJet.band E SeedEcTower.KB n j))) hlt
    refine ⟨c, hc0, ?_⟩
    rw [hvan]
    intro i hi
    have hi' := congrFun hc ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi'
    rw [← hi']
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro E P m n F hlt hcoeff
    obtain ⟨y, hy0, hy⟩ := hker F m n
      (fun (i : Fin m) (j : Fin n) => (⟨PowerSeries.coeff i.val
        (CohExt.CurveJet.taylor E P (CohExt.CurveJet.band E SeedEcTower.KB n j)),
        hcoeff n j i.val⟩ : F)) hlt
    refine ⟨fun j => CohExt.kbEquiv.symm (y j : SeedEcTower.KB), ?_, ?_, ?_⟩
    · intro hx
      apply hy0
      funext j
      have hj := congrFun hx j
      simp only [Pi.zero_apply] at hj
      have : (y j : SeedEcTower.KB) = 0 := by
        have h2 := congrArg CohExt.kbEquiv hj
        simpa using h2
      exact Subtype.ext this
    · rw [hvan]
      intro i hi
      have hi' := congrFun hy ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi'
      have hsum : (∑ j, (CohExt.kbEquiv ∘ fun j => CohExt.kbEquiv.symm
            (y j : SeedEcTower.KB)) j * PowerSeries.coeff i
            (CohExt.CurveJet.taylor E P
              (CohExt.CurveJet.band E SeedEcTower.KB n j))) =
          ((∑ j, (⟨PowerSeries.coeff i
            (CohExt.CurveJet.taylor E P
              (CohExt.CurveJet.band E SeedEcTower.KB n j)),
            hcoeff n j i⟩ : F) * y j : F) : SeedEcTower.KB) := by
        rw [IntermediateField.coe_sum]
        exact Finset.sum_congr rfl fun j _ => by
          simp [mul_comm]
      rw [hsum, hi']
      rfl
    · intro j
      show CohExt.kbEquiv (CohExt.kbEquiv.symm (y j : SeedEcTower.KB)) ∈ F
      rw [RingEquiv.apply_symm_apply]
      exact (y j).2
