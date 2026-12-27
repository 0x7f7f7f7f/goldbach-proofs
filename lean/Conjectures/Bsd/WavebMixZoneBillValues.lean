import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZoneBillValues :
    (∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r) (v : Conjectures.Bsd.SeedC03.Abs r), (S.bill v = 1 ↔ v ∈ S) ∧ (S.bill v = 0 ↔ v ∉ S) ∧ (0 ≤ S.bill v ∧ S.bill v ≤ 1) ∧ Sᶜ.bill v = 1 - S.bill v ∧ (Conjectures.Bsd.MegaC14C15.Zone.Has S v ↔ v ∈ S) ∧ (∀ {q : Conjectures.Bsd.SeedC03.RP} (u : Conjectures.Bsd.SeedC03.Abs q), q ≠ r → S.bill u = 0)) := by
  intro r S v
  classical
  have hhas : ∀ (T : Conjectures.Bsd.MegaC14C15.Zone r) (u : Conjectures.Bsd.SeedC03.Abs r),
      Conjectures.Bsd.MegaC14C15.Zone.Has T u ↔ u ∈ T := by
    intro T u
    constructor
    · rintro ⟨e, he⟩
      cases e
      exact he
    · intro hu
      exact ⟨rfl, hu⟩
  have hbill : ∀ (T : Conjectures.Bsd.MegaC14C15.Zone r) (u : Conjectures.Bsd.SeedC03.Abs r),
      T.bill u = if u ∈ T then 1 else 0 := by
    intro T u
    show (if Conjectures.Bsd.MegaC14C15.Zone.Has T u then (1 : ℝ) else 0) =
      if u ∈ T then 1 else 0
    rw [hhas T u]
  by_cases hv : v ∈ S
  · have hcv : v ∉ Sᶜ := fun h => h hv
    refine ⟨by rw [hbill S v, if_pos hv]; exact ⟨fun _ => hv, fun _ => rfl⟩,
      by rw [hbill S v, if_pos hv]; simp [hv],
      by rw [hbill S v, if_pos hv]; norm_num,
      by rw [hbill Sᶜ v, if_neg hcv, hbill S v, if_pos hv]; norm_num,
      hhas S v, ?_⟩
    intro q u hq
    show (if Conjectures.Bsd.MegaC14C15.Zone.Has S u then (1 : ℝ) else 0) = 0
    rw [if_neg]
    rintro ⟨e, -⟩
    exact hq e
  · have hcv : v ∈ Sᶜ := hv
    refine ⟨by rw [hbill S v, if_neg hv]; simp [hv],
      by rw [hbill S v, if_neg hv]; exact ⟨fun _ => hv, fun _ => rfl⟩,
      by rw [hbill S v, if_neg hv]; norm_num,
      by rw [hbill Sᶜ v, if_pos hcv, hbill S v, if_neg hv]; norm_num,
      hhas S v, ?_⟩
    intro q u hq
    show (if Conjectures.Bsd.MegaC14C15.Zone.Has S u then (1 : ℝ) else 0) = 0
    rw [if_neg]
    rintro ⟨e, -⟩
    exact hq e
