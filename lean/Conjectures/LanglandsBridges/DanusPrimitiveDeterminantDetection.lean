import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusPrimitiveDeterminantDetection : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [LinearOrder I]
      (n : ℕ) (v : I → V) (f : I → V →ₗ[k] k),
      (∀ i j, f i (v j) = if i = j then 1 else 0) →
      LinearIndependent k (fun a : Fin n ↪o I =>
        fun b : Fin n → I => Matrix.det (fun i j : Fin n => f (b i) (v (a j))))) := by
  classical
  intro k V I _ _ _ _ n v f pair
  let D (a : Fin n ↪o I) (b : Fin n → I) : Matrix (Fin n) (Fin n) k :=
    fun i j => f (b i) (v (a j))
  have ev (a b : Fin n ↪o I) : (D a b).det = if a=b then 1 else 0 := by
    split
    · rename_i e
      subst b
      have id : D a a = 1 := by
        ext i j
        simp [D,pair,Matrix.one_apply,a.injective.eq_iff]
      rw [id,Matrix.det_one]
    rename_i ne
    have ex : ∃ i, ∀ j, b i ≠ a j := by
      by_contra! all
      let S := Finset.univ.image a
      have c : S.card = n := by
        unfold S
        rw [Finset.card_image_of_injective _ a.injective,Finset.card_univ,Fintype.card_fin]
      have x : a = S.orderEmbOfFin c := Finset.orderEmbOfFin_unique' c
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have y : b = S.orderEmbOfFin c := by
        apply Finset.orderEmbOfFin_unique' c
        intro i
        obtain ⟨j,e⟩ := all i
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩
      exact ne (x.trans y.symm)
    obtain ⟨i,hi⟩ := ex
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [D,pair,hi j])
  change LinearIndependent k (fun a : Fin n ↪o I => fun b : Fin n → I => (D a b).det)
  rw [linearIndependent_iff']
  intro s g h a ha
  have e := congrFun h (a : Fin n → I)
  simpa [Finset.sum_apply,smul_eq_mul,ev,ha] using e
