import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixReadingRankLimit :
    (∀ (W : Conjectures.Bsd.SeedC03.Coh) (ob : Conjectures.Bsd.MegaC14C15.Mold → Prop) (adm : {X Y : Conjectures.Bsd.MegaC14C15.Mold} → Conjectures.Bsd.MegaC14C15.Mold.Mat X Y → Prop) (R : Conjectures.Bsd.MegaC14C15.Coh.Reading W ob adm) (X Y : Conjectures.Bsd.MegaC14C15.Mold) (A : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y), adm A → (Filter.Tendsto (Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A) (R.ultra : Filter ℕ) (nhds (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (R.map A)))) ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ D in (R.ultra : Filter ℕ), |Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A D - Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (R.map A)| < ε)) := by
  intro W ob adm R X Y A hA
  refine ⟨R.rank hA, fun ε hε => ?_⟩
  have hlim := Metric.tendsto_nhds.mp (R.rank hA) ε hε
  filter_upwards [hlim] with D hD
  rwa [Real.dist_eq] at hD
