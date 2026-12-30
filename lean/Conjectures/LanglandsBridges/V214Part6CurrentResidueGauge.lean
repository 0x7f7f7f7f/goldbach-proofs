import Mathlib

theorem Conjectures.LanglandsBridges.V214Part6CurrentResidueGauge : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (D : Derivation ℂ R R) (res : R →ₗ[ℂ] ℂ)
      (n : ℕ) (A B C : Matrix (Fin n) (Fin n) R)
      (g : (Matrix (Fin n) (Fin n) R)ˣ),
      let d := fun X : Matrix (Fin n) (Fin n) R => X.map D
      let c := fun X Y => res (Matrix.trace (X * d Y)) / 2
      let br := fun X Y : Matrix (Fin n) (Fin n) R => X * Y - Y * X
      (∀ x, res (D x) = 0) →
      c A B = -c B A ∧
      c (br A B) C + c (br B C) A + c (br C A) B = 0 ∧
      c (g.val * A * g.inv) (g.val * B * g.inv) =
        c A B - res (Matrix.trace (br A B * g.inv * d g.val)) / 2) := by
  classical
  intro R _ _ D res n A B C g d c br h
  have hm (X Y : Matrix (Fin n) (Fin n) R) : d (X*Y) = X * d Y + d X * Y := by
    ext i j
    simp only [d,Matrix.map_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,
      smul_eq_mul,Finset.sum_add_distrib,Matrix.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hz (X : Matrix (Fin n) (Fin n) R) : res (Matrix.trace (d X)) = 0 := by
    have he : Matrix.trace (d X) = D (Matrix.trace X) := by
      simp only [d, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
    rw [he,h]
  have hc (X Y : Matrix (Fin n) (Fin n) R) : c X Y = - c Y X := by
    have he := hz (X*Y)
    rw [hm,Matrix.trace_add,Matrix.trace_mul_comm (d X),map_add] at he
    unfold c
    rw [eq_neg_of_add_eq_zero_left he,neg_div]
  have hj (X Y Z : Matrix (Fin n) (Fin n) R) : c (X*Y) Z + c (Y*Z) X + c (Z*X) Y = 0 := by
    have he := hz (X*Y*Z)
    rw [hm,hm,add_mul,Matrix.trace_add,Matrix.trace_add,Matrix.trace_mul_cycle X (d Y) Z,
      mul_assoc (d X) Y Z, Matrix.trace_mul_comm (d X),map_add,map_add] at he
    unfold c
    linear_combination he / 2
  have hbr (X Y Z : Matrix (Fin n) (Fin n) R) : c (br X Y) Z = c (X*Y) Z - c (Y*X) Z := by
    simp only [c,br, sub_mul,Matrix.trace_sub,map_sub,sub_div]
  refine ⟨hc A B,?_,?_⟩
  · rw [hbr,hbr,hbr]
    linear_combination hj A B C - hj B A C
  · let T := g.val * B * g.inv
    have hg : T * g.val = g.val * B := by
      rw [show T = g.val * B * g.inv from rfl,mul_assoc, g.inv_val, mul_one]
    have hd : g.inv * (d T * g.val) = d B + g.inv * d g.val * B - B * g.inv * d g.val := by
      have hh : g.inv * d (T * g.val) = g.inv * d (g.val * B) := by rw [hg]
      have hi (Z : Matrix (Fin n) (Fin n) R) : g.inv * (g.val * Z) = Z := by rw [← mul_assoc,g.inv_val,one_mul]
      rw [hm T g.val,hm g.val B,mul_add,mul_add,hi] at hh
      have ht : g.inv * T = B * g.inv := by
        unfold T
        rw [← mul_assoc,hi]
      rw [← mul_assoc g.inv T,ht,← mul_assoc g.inv (d g.val)] at hh
      exact eq_sub_of_add_eq' hh
    have he : Matrix.trace (g.val * A * g.inv * d T) =
        Matrix.trace (A * d B) - Matrix.trace (br A B * g.inv * d g.val) := by
      rw [mul_assoc (g.val * A),mul_assoc g.val, Matrix.trace_mul_comm g.val,
        mul_assoc A,mul_assoc g.inv,hd, mul_sub, mul_add,Matrix.trace_sub,Matrix.trace_add]
      unfold br
      rw [sub_mul,sub_mul,Matrix.trace_sub,← mul_assoc A _ B,
        Matrix.trace_mul_comm _ B]
      simp only [mul_assoc]
      abel
    unfold c
    rw [he,map_sub,sub_div]

