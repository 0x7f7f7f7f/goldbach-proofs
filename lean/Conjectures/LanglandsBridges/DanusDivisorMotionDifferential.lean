import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Module.Prod

theorem Conjectures.LanglandsBridges.DanusDivisorMotionDifferential : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Nontrivial R] (D : Polynomial R),
      D.Monic →
      let n := D.natDegree
      let B := fun m : ℕ => Polynomial.degreeLT R m
      ∃ e : (B n × B n) ≃ₗ[R] B (2*n),
        ∀ x, (e x).val = x.1.val + D * x.2.val) := by
  intro R _ _ D hD n B
  have small (x : B n) : x.val.degree < D.degree := by
    rw [Polynomial.degree_eq_natDegree hD.ne_zero]
    exact Polynomial.mem_degreeLT.mp x.property
  have good (x : B n × B n) : x.1.val + D * x.2.val ∈ B (2*n) := by
    apply Polynomial.mem_degreeLT.mpr
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp x.1.property) (Nat.cast_le.mpr (by omega))
    · by_cases hz : D * x.2.val = 0
      · rw [hz];exact Polynomial.mem_degreeLT.mp ((B (2*n)).zero_mem)
      have hx : x.2.val ≠ 0 := by intro h; exact hz (by rw [h,mul_zero])
      apply (Polynomial.natDegree_lt_iff_degree_lt hz).mp
      have hy : x.2.val.natDegree < n :=
        (Polynomial.natDegree_lt_iff_degree_lt hx).mpr (Polynomial.mem_degreeLT.mp x.2.property)
      exact lt_of_le_of_lt (Polynomial.natDegree_mul_le) (show n + x.2.val.natDegree < 2*n by omega)
  have rem (x : B (2*n)) : x.val.modByMonic D ∈ B n := by
    apply Polynomial.mem_degreeLT.mpr
    have h := Polynomial.degree_modByMonic_lt x.val hD
    rw [Polynomial.degree_eq_natDegree hD.ne_zero] at h
    exact h
  have quo (x : B (2*n)) : x.val.divByMonic D ∈ B n := by
    by_cases hz : x.val.divByMonic D = 0
    · rw [hz];exact (B n).zero_mem
    have hx : x.val ≠ 0 := by intro h;exact hz (by rw [h,Polynomial.zero_divByMonic])
    have hy : x.val.natDegree < 2*n :=
      (Polynomial.natDegree_lt_iff_degree_lt hx).mpr (Polynomial.mem_degreeLT.mp x.property)
    apply Polynomial.mem_degreeLT.mpr
    apply (Polynomial.natDegree_lt_iff_degree_lt hz).mp
    rw [Polynomial.natDegree_divByMonic _ hD]
    change x.val.natDegree - n < n
    omega
  refine ⟨{ toFun := fun x => ⟨_,good x⟩
            invFun := fun x => (⟨_,rem x⟩,⟨_,quo x⟩)
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  all_goals first
    | exact fun x => Subtype.ext (Polynomial.modByMonic_add_div x.val D)
    | intro x
      have h := Polynomial.div_modByMonic_unique (f := x.1.val + D * x.2.val) x.2.val x.1.val hD ⟨rfl,small x.1⟩
      exact Prod.ext (Subtype.ext h.2) (Subtype.ext h.1)
    | intros; apply Subtype.ext; simp [mul_add,smul_add,mul_smul_comm,add_add_add_comm]
