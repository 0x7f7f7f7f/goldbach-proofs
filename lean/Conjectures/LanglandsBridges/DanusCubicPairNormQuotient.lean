import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
/- Danus Langlands_function_fields_fact_graph, facts/e6c1a40d509b59ea.md L130. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Original proof. -/

theorem Conjectures.LanglandsBridges.DanusCubicPairNormQuotient : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3] (a y s : R)
      (r n : Polynomial R),
      y^3 + r.eval a * y + n.eval a = 0 →
      let t : Polynomial R := Polynomial.X - Polynomial.C a
      let b := Polynomial.C s
      let d := t + b * Polynomial.C y
      let E : Matrix (Fin 3) (Fin 3) (Polynomial R) :=
        !![d,0,b*n; -b,d,b*r; 0,-b,d]
      E.det = d^3 + b^2*r*d + b^3*n ∧
        (∃! q : Polynomial R, E.det = t*q) ∧
          E.det /ₘ t = t^2 + b^2*r + b^3 * ((Polynomial.C (y^3) + r * Polynomial.C y + n) /ₘ t)) := by
  classical
  intro R hR hC a y s r n hy t b d E
  have hd : E.det = d^3 + b^2*r*d + b^3*n := by
    simp [E, Matrix.det_fin_three]
    ring
  refine ⟨hd, ?_⟩
  let P := Polynomial.C (y^3) + r * Polynomial.C y + n
  have hp : t * (P /ₘ t) = P := by
    apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
    simpa [P, Polynomial.IsRoot] using hy
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : d^3 = t^3 + (b * Polynomial.C y)^3 := add_pow_char t (b * Polynomial.C y) 3
  let Q := t^2 + b^2*r + b^3 * (P /ₘ t)
  have he : E.det = t * Q := by
    rw [hd, hc]
    dsimp only [Q]
    rw [mul_add t (t^2 + b^2*r), mul_left_comm t (b^3), hp]
    simp only [P, d, map_pow]
    ring
  have ht : t.Monic := Polynomial.monic_X_sub_C a
  have hq : E.det /ₘ t = Q := by
    rw [he, Polynomial.mul_divByMonic_cancel_left Q ht]
  refine ⟨⟨Q, he, ?_⟩, hq⟩
  intro u hu
  rw [hu, Polynomial.mul_divByMonic_cancel_left u ht] at hq
  exact hq
