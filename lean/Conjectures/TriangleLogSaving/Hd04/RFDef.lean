import Conjectures.TriangleLogSaving.Hd04.RFrame

namespace HD04.Rect

noncomputable def diff {ι : Type} (q : Rect ι) (f : ι → ℝ) : ℝ :=
  f q.a - f q.b - f q.c + f q.e

end HD04.Rect
