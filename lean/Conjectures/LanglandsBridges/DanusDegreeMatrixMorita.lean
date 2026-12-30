import Mathlib

theorem Conjectures.LanglandsBridges.DanusDegreeMatrixMorita : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V]
      [Fintype I] [DecidableEq I] (o : I) (E : I → I → Module.End k V),
      (∀ i j l m, E i j * E l m = if j = l then E i m else 0) →
      (∑ i, E i i) = 1 →
      ∃ e : V ≃ₗ[k] (I → LinearMap.range (E o o)),
        (∀ v i, (e v i).val = E o i v) ∧
        (∀ v, e.symm v = ∑ i, E i o (v i).val)) := by
  classical
  intro k V I _ _ _ _ _ o E h he
  have ht (i j l m : I) (v : V) :
      E i j (E l m v) = if j = l then E i m v else 0 := by
    rw [← Module.End.mul_apply, h]
    split <;> rfl
  let L : V →ₗ[k] (I → LinearMap.range (E o o)) :=
    LinearMap.pi fun i => (E o i).codRestrict _ (fun v =>
      ⟨E o i v, by simp only [ht, if_true]⟩)
  let R := fun v : I → LinearMap.range (E o o) => ∑ i, E i o (v i).val
  have hl : Function.LeftInverse R L := by
    intro v
    change (∑ i, E i o (E o i v)) = v
    simp only [ht, if_true]
    rw [← LinearMap.sum_apply, he]
    rfl
  have hr : Function.RightInverse R L := by
    intro v
    funext i
    apply Subtype.ext
    change E o i (∑ j, E j o (v j).val) = (v i).val
    rw [map_sum]
    simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    obtain ⟨w,hw⟩ := (v i).property
    rw [← hw, ht, if_pos rfl]
  exact ⟨{ L with invFun := R, left_inv := hl, right_inv := hr }, fun _ _ => rfl, fun _ => rfl⟩
