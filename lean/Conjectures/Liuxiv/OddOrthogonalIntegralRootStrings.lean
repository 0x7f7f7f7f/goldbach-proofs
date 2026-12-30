import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.Liuxiv.OddOrthogonalIntegralRootStrings : (∀ (R : Type) [CommRing R] (n : ℕ),
  let I := Option (Fin n ⊕ Fin n)
  let x : Fin n → I := fun i => some (.inl i)
  let y : Fin n → I := fun i => some (.inr i)
  let z : I := none
  let Q := fun v : I → R => (v z)^2 + ∑ i, v (x i) * v (y i)
  let E := fun (i j : I) (a : R) => Matrix.single i j a
  let S := fun (i : Fin n) (u : R) =>
    1 + E z (y i) u - E (x i) z (2*u) - E (x i) (y i) (u^2)
  let D := fun i j (a : R) => 1 + E (x i) (x j) a - E (y j) (y i) a
  let B := fun i j (a : R) => 1 + E (x i) (y j) a - E (x j) (y i) a
  let SO := fun M : Matrix I I R => M.det = 1 ∧ ∀ v, Q (M.mulVec v) = Q v
  (∀ i, Function.Injective (S i) ∧ S i 0 = 1 ∧ (∀ u, SO (S i u)) ∧
    ∀ u v, S i (u+v) = S i u * S i v) ∧
  ∀ i j, i ≠ j → ∀ a t : R,
    SO (D i j a) ∧ SO (B i j a) ∧
    S i a * S j t * S i (-a) * S j (-t) = B i j (-2*a*t) ∧
    D i j a * S j t * D i j (-a) * S j (-t) = S i (a*t) * B i j (a*t^2)) := by
  intro R _ n I
  unfold I
  intro x y z Q E S D B SO
  have hS (i : Fin n) (a : R) (v : Option (Fin n ⊕ Fin n) → R) (p : Option (Fin n ⊕ Fin n)) :
      (S i a).mulVec v p = v p + (if p = z then a * v (y i) else 0)
        - (if p = x i then 2*a*v z else 0) - (if p = x i then a^2*v (y i) else 0) := by
    simp [S,E,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.single_mulVec,Function.update_apply]
  have hD (i j : Fin n) (a : R) (v : Option (Fin n ⊕ Fin n) → R) (p : Option (Fin n ⊕ Fin n)) :
      (D i j a).mulVec v p = v p + (if p = x i then a * v (x j) else 0)
        - (if p = y j then a*v (y i) else 0) := by
    simp [D,E,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.single_mulVec,Function.update_apply]
  have hB (i j : Fin n) (a : R) (v : Option (Fin n ⊕ Fin n) → R) (p : Option (Fin n ⊕ Fin n)) :
      (B i j a).mulVec v p = v p + (if p = x i then a * v (y j) else 0)
        - (if p = x j then a*v (y i) else 0) := by
    simp [B,E,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.single_mulVec,Function.update_apply]
  constructor
  · intro i
    refine ⟨?_,?_,?_,?_⟩
    · intro a b h
      have hh := congrArg (fun m : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) R => m z (y i)) h
      simpa [S,E,x,y,z,Matrix.single_apply,Matrix.one_apply] using hh
    · simp [S,E]
    · intro u
      constructor
      · have he : S i u = Matrix.transvection z (y i) u *
            Matrix.transvection (x i) z (-(2*u)) *
            Matrix.transvection (x i) (y i) (-(u^2)) := by
          simp [S,E,Matrix.transvection,add_mul,mul_add,x,y,z,← Matrix.single_neg,
            sub_eq_add_neg]
        rw [he,Matrix.det_mul,Matrix.det_mul, Matrix.det_transvection_of_ne _ _ (by simp [z,y]),
          Matrix.det_transvection_of_ne _ _ (by simp [z,x]),
          Matrix.det_transvection_of_ne _ _ (by simp [x,y]),one_mul,one_mul]
      · intro v
        let w := (S i u).mulVec v
        have ht : (∑ k, w (x k) * w (y k)) = ∑ k, (v (x k) * v (y k) -
            (if k = i then (2*u*v z + u^2*v (y i))*v (y i) else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k = i
          · subst k
            simp [w,hS,x,y,z]
            ring
          · simp [w,hS,x,y,z,hk]
        unfold Q
        rw [ht,Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
        simp [hS,x,y,z]
        ring
    · intro u v
      apply Matrix.mulVec_injective
      funext w p
      simp only [← Matrix.mulVec_mulVec,hS]
      simp [x,y,z]
      split_ifs <;> ring
  intro i j hij a t
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · have he : D i j a = Matrix.transvection (x i) (x j) a *
        Matrix.transvection (y j) (y i) (-a) := by
      simp [D,E,Matrix.transvection,add_mul,mul_add,x,y,← Matrix.single_neg,sub_eq_add_neg]
    rw [he,Matrix.det_mul,Matrix.det_transvection_of_ne _ _ (by simp [x,hij]),
      Matrix.det_transvection_of_ne _ _ (by simp [y,hij.symm]),one_mul]
  · intro v
    let w := (D i j a).mulVec v
    let c := a * v (x j) * v (y i)
    have ht : (∑ k, w (x k) * w (y k)) = ∑ k, (v (x k) * v (y k) +
        (if k = i then c else 0) - (if k = j then c else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp [w,hD,x,y,c,hij]
        ring
      by_cases hl : k = j
      · subst k
        simp [w,hD,x,y,c,hk]
        ring
      simp [w,hD,x,y,hk,hl]
    unfold Q
    rw [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [hD,x,y,z]
  · have he : B i j a = Matrix.transvection (x i) (y j) a *
        Matrix.transvection (x j) (y i) (-a) := by
      simp [B,E,Matrix.transvection,add_mul,mul_add,x,y,← Matrix.single_neg,sub_eq_add_neg]
    rw [he,Matrix.det_mul,Matrix.det_transvection_of_ne _ _ (by simp [x,y]),
      Matrix.det_transvection_of_ne _ _ (by simp [x,y]),one_mul]
  · intro v
    let w := (B i j a).mulVec v
    let c := a * v (y j) * v (y i)
    have ht : (∑ k, w (x k) * w (y k)) = ∑ k, (v (x k) * v (y k) +
        (if k = i then c else 0) - (if k = j then c else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp [w,hB,x,y,c,hij]
        ring
      by_cases hl : k = j
      · subst k
        simp [w,hB,x,y,c,hk]
        ring
      simp [w,hB,x,y,hk,hl]
    unfold Q
    rw [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [hB,x,y,z]
  · apply Matrix.mulVec_injective
    funext w p
    simp only [← Matrix.mulVec_mulVec,hS,hB]
    simp [x,y,z,hij,hij.symm]
    split_ifs <;> ring
  · apply Matrix.mulVec_injective
    funext w p
    simp only [← Matrix.mulVec_mulVec,hS,hB,hD]
    simp [x,y,z,hij,hij.symm]
    split_ifs <;> ring
