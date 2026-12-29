import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs

noncomputable section
open scoped Classical
namespace EMF

variable {A : Type} [CommRing A]

theorem gl_line (s : A) : gl (lineX s) = 0 := by
  funext i
  fin_cases i <;> simp [gl, lineX] <;> ring

set_option maxHeartbeats 2000000 in
theorem gl_expand (s z : A) (a : T → A) :
    ∃ g : T → A, gl (fun i => lineX s i + z * a i) =
      fun i => z * (Conic.G a (qpol (lineX s) a) i + z * g i) := by
  refine ⟨Conic.G 0 (qf a), ?_⟩
  funext i
  fin_cases i <;> simp [gl, lineX, Conic.G, qpol, qf] <;> ring

theorem g_ann (s : A) (a : T → A) :
    (∑ i, Conic.G a (qpol (lineX s) a) i * lineN s i) = 0 := by
  simp [T, Fin.sum_univ_succ, Conic.G, qpol, lineX, lineN]
  ring

set_option maxHeartbeats 2000000 in
theorem g_dot (v : U → A) :
    (∑ i, Conic.G (sliceX (left v)) (qpol (lineX 0) (sliceX (left v))) i *
      sliceY (right v) i) = mixed v := by
  simp [T, J, Fin.sum_univ_succ, Conic.G, qpol, lineX, sliceX, sliceY, left, right, mixed]

set_option maxHeartbeats 2000000 in
theorem arc_Q (s : A) (l : L → A) :
    chartQ l (lineX s) (lineN s) =
      -l theta - s * c₁ l - s^2 * c₂ l +
      s^3 * (l (tangent 4) - l (tangent 3)) + s^4 * l (e 6) := by
  change chartQ l (lineX s) (lineN s) =
    -l (deep 9) - s * (l (deep 4) + l (deep 5)) -
    s^2 * (l (deep 0) - l (tangent 11) + l (tangent 12)) +
    s^3 * (l (tangent 4) - l (tangent 3)) + s^4 * l (e 6)
  simp [chartQ, pair, H, J, Fin.sum_univ_succ, qpol, qf, lineX, lineN, lb, rootY]
  ring!

end EMF
