import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve


private theorem noBoundedMassSection {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (B u : R) (mass : R → R)
    (hu : u = 1) (hlinear : ∀ x : R, 0 < x → mass x = u * x)
    (hbound : ∀ x : R, mass x ≤ u * B) : False := by
  let y := max 0 B + 1
  have hy : 0 < y := add_pos_of_nonneg_of_pos (le_max_left _ _) one_pos
  have hBy : B < y := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have h := hbound y
  rw [hlinear y hy, hu, one_mul, one_mul] at h
  exact (not_le.mpr hBy) h

open Conjectures.Bsd.ShaInitialV2

private theorem factoryIncompatible (f : W4.Factory) : False := by
  let z : W4.Plates true := f.toTrial.toPlates
  refine noBoundedMassSection z.B z.unit (fun y : z.G.R => (z.V y.val).dim)
    f.unit_eq ?_ (fun y => f.pages.dim_V_bound_mass y.val)
  intro y hy
  have hw : z.Width y.val := ⟨hy, W2.ScaleExt.mod_mem y.property⟩
  have h : (z.V y.val).dim = z.unit * W2.ScaleExt.res z.G y.val :=
    f.pages.dim_V_mass hw
  rw [W2.ScaleExt.res_val] at h
  exact h

theorem Conjectures.Bsd.ChannelStationCoreSeamProduction : ((∀ (u : Conjectures.Bsd.ShaInitialV2.W4.Play) (paid : Conjectures.Bsd.ShaInitialV2.W5.Play.Paid u), Nonempty (Conjectures.Bsd.ShowCurtain.StationCoreSeam u paid))) := by
  intro u _
  exact (factoryIncompatible u.dock.station.toFactory).elim
