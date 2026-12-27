import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Goldbach.BsdClosurePlaceRatProductFormula


noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaWearFixed

theorem Conjectures.Bsd.ShaAvArenaGaugeGainSubLe :
    (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (s : S.menu) {X Y : (S.slot s).obj.Cut} (h : X ≤ Y), Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot s) (S.slot s).base Y - Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot s) (S.slot s).base X ≤ (Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len Y - Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len X) * (6 * s.val.t * Conjectures.Bsd.ShaInitialV2.Fixed.scriptRdLogFixed D.K / s.val.a)) := by
  intro D S s X Y h
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have hbleed : ∀ p : Nat.Primes,
      Conjectures.Bsd.ShaWearFixed.PlateFacts.bleed (S.slot s) (S.slot s).base Y p -
        Conjectures.Bsd.ShaWearFixed.PlateFacts.bleed (S.slot s) (S.slot s).base X p ≤
        (Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len Y -
          Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len X) * s.val.ram D p := by
    intro p
    unfold Conjectures.Bsd.ShaWearFixed.PlateFacts.bleed
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum (g := fun v =>
      scriptWt D ⟨p, v⟩ *
        ((Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len Y -
          Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len X) * s.val.ram D p)) ?_) ?_
    · intro v _
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_
        (Conjectures.Bsd.FsRebuildFixed.FSBase.scriptWt_pos D ⟨p, v⟩).le
      have hle := Conjectures.Bsd.ShaAvImpossibleV1.Tower.Sub.idx_mono
        ((S.slot s).red_mono ⟨p, v⟩ h) ((S.slot s).ram ⟨p, v⟩)
      have e : ∀ Z : (S.slot s).obj.Cut,
          ((S.slot s).red ⟨p, v⟩ Z).idx ((S.slot s).enf ⟨p, v⟩) ((S.slot s).base ⟨p, v⟩) +
            ((S.slot s).red ⟨p, v⟩ Z).idx ((S.slot s).base ⟨p, v⟩)
              (((S.slot s).enf ⟨p, v⟩).down (s.val.ram D p)) =
            (s.val.ram D p) *
              Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len Z := by
        intro Z
        have h1 := ((S.slot s).red ⟨p, v⟩ Z).idx_add ((S.slot s).enf ⟨p, v⟩) ((S.slot s).base ⟨p, v⟩)
          (((S.slot s).enf ⟨p, v⟩).down (s.val.ram D p))
        have hr : ((S.slot s).red ⟨p, v⟩ Z).rank =
            Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len Z :=
          Conjectures.Bsd.ShaAvImpossibleV1.WC.Sound.rank_red ((S.slot s).can 0) ⟨p, v⟩ Z
        rw [((S.slot s).red ⟨p, v⟩ Z).idx_down, hr] at h1
        linarith [h1]
      have eX := e X
      have eY := e Y
      linarith
    · rw [← Finset.sum_mul]
      have hwt := (Conjectures.Bsd.FsRebuildFixed.FSBase.sum_scriptFiber D p _).symm.trans
        (Conjectures.Bsd.FsRebuildFixed.FSBase.sum_scriptFiber_wt D p)
      rw [hwt, one_mul]
  have hdiff : Conjectures.Bsd.ShaInitialV2.Fixed.scriptRdLogFixed D.K =
      ∑ p ∈ Conjectures.Bsd.ShaWearFixed.bad D,
        Conjectures.Bsd.ShaAvCoarseV1.diffLog D.K p := by
    have hprod := Conjectures.Goldbach.BsdClosurePlaceRatProductFormula
      (NumberField.discr D.K : ℚ)
    rw [finsum_eq_sum_of_support_subset _ (s := Conjectures.Bsd.ShaWearFixed.bad D)] at hprod
    · unfold Conjectures.Bsd.ShaInitialV2.Fixed.scriptRdLogFixed
        Conjectures.Bsd.ShaAvCoarseV1.diffLog
      have hfin : (Module.finrank ℚ D.K : ℝ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := D.K)).ne'
      push_cast at hprod
      have hL : Real.log |((NumberField.discr D.K : ℤ) : ℝ)| =
          ∑ p ∈ Conjectures.Bsd.ShaWearFixed.bad D,
            -Real.log ‖((NumberField.discr D.K : ℤ) :
              Conjectures.Bsd.ShaAvCoarseV1.Cp p)‖ := by
        rw [Finset.sum_neg_distrib]
        linarith [hprod]
      first
        | (rw [hL]; simp [Finset.sum_div, neg_div])
        | simp only [zero_sub, ← neg_div, ← Finset.sum_div, hL]
        | (rw [← Finset.sum_div, hL]; simp [neg_div])
    · intro p hp
      by_contra hn
      have hun : Conjectures.Bsd.ShaAvCoarseV1.Unram D.K p := by
        by_contra hnu
        exact hn ((Conjectures.Bsd.ShaWearFixed.mem_bad p).mpr hnu)
      have hnorm : ‖((NumberField.discr D.K : ℤ) :
          Conjectures.Bsd.ShaAvCoarseV1.Cp p)‖ = 1 :=
        Conjectures.Bsd.ShaWearFixed.cp_norm_int_unit_w.mpr hun
      apply hp
      simp [hnorm]
  have hram : ∑ p ∈ Conjectures.Bsd.ShaWearFixed.bad D, s.val.ram D p =
      6 * s.val.t * Conjectures.Bsd.ShaInitialV2.Fixed.scriptRdLogFixed D.K / s.val.a := by
    rw [hdiff, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold Conjectures.Bsd.ShaAvImpossibleV1.Stamp.ram
    ring
  unfold Conjectures.Bsd.ShaWearFixed.PlateFacts.gain
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => hbleed p) ?_
  rw [← Finset.mul_sum, hram]

end
