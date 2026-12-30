import Mathlib

theorem Conjectures.LanglandsBridges.DanusDoubleKillingRetract : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (B : Matrix I I k), 2 ≤ Fintype.card I → IsUnit B →
      let T := I → I → I → I → k
      let f : T := fun i j l m => B i j * B l m
      let g : T := fun i j l m => B i l * B j m
      ∃ r : T →ₗ[k] (k × k), ∀ a b : k, r (a • f + b • g) = (a,b)) := by
  intro k I _ _ _ _ B hI hB T f g
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hI
  obtain ⟨x, y, hxy⟩ := exists_pair_ne I
  let C := hB.unit.inv
  have hCB : C * B = 1 := hB.unit.inv_val
  have hBC : B * C = 1 := hB.unit.val_inv
  let r (j l : I) : T →ₗ[k] k :=
    { toFun := fun t => ∑ i, ∑ m, (C x i * C m y) * t i j l m
      map_add' := by
        intro t u
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => mul_add _ (t i j l m) (u i j l m)
      map_smul' := by
        intro a t
        simp only [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _ }
  have hh (j l : I) : r j l f = (1 : Matrix I I k) x j * (1 : Matrix I I k) l y := by
    calc
      r j l f = (C * B) x j * (B * C) l y := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold f
        ac_rfl
      _ = _ := by rw [hCB, hBC]
  have hg (j l : I) : r j l g = r l j f := rfl
  refine ⟨(r x y).prod (r y x), fun a b => ?_⟩
  simp [LinearMap.prod_apply, hg, hh, hxy]
