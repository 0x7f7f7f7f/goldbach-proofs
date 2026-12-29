import Mathlib.Basic.Real.Basic

-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- The parameters are instantiated by the existing line, cut and resolution types.
-- This allows the field names to be read before the polynomial commands are loaded.
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.RowFamily

abbrev Axis := Fin 7
abbrev Trio (α : Type*) := Fin 3 → α

class Parameters where
  lines : Type
  cuts : Type
  resolutions : Type
  direction : lines → Axis
  covers : cuts → Axis → Prop
  size : resolutions → ℝ

variable [d : Parameters]
abbrev Line := d.lines
abbrev Cuts := d.cuts
abbrev Resolution := d.resolutions
abbrev Line.axis (l : Line) := d.direction l
abbrev Cuts.Over (c : Cuts) := d.covers c
abbrev Resolution.radius (r : Resolution) := d.size r

namespace Resolution
variable (r : Resolution)
structure Stencil (axis: Axis) where
  l: Line
  axis_eq: l.axis = axis
  s: Trio ℝ
  bound j: |s j| ≤ 3*r.radius
structure Row (K Ω : Type) (axis : Axis) extends r.Stencil axis where
  x : Trio (Ω → K)
  cut : Trio Cuts
  over j : (cut j).Over axis

end Resolution
end OAI.NumberTheory.RankCircuits.Sharp.RowFamily
end
