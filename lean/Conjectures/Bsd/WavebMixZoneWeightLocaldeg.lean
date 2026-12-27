import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZoneWeightLocaldeg :
    (∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r), (∀ q : Conjectures.Bsd.SeedC03.RP, q ≠ r → S.bill.localDeg q = 0) ∧ S.bill.deg = S.bill.localDeg r ∧ Conjectures.Bsd.MegaC14C15.Zone.weight S = S.bill.localDeg r) := by
  intro r S
  have hzero : ∀ q : SeedC03.RP, q ≠ r → S.bill.localDeg q = 0 := by
    intro q hq
    unfold Bill.localDeg
    apply Finset.sum_eq_zero
    intro s _
    have hnot : ¬ S.Has (SeedC03.AV.lift s) := by
      rintro ⟨e, _⟩
      exact hq e
    show SeedC03.AV.weight s *
      (@ite ℝ (S.Has (SeedC03.AV.lift s)) (Classical.propDecidable _) 1 0) = 0
    rw [if_neg hnot]
    simp
  have hdeg : S.bill.deg = S.bill.localDeg r := by
    unfold Bill.deg
    exact tsum_eq_single r hzero
  refine ⟨hzero, hdeg, ?_⟩
  show S.bill.deg = S.bill.localDeg r
  exact hdeg
