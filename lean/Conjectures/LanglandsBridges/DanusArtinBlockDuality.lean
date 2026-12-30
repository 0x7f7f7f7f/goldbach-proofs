import Mathlib

theorem Conjectures.LanglandsBridges.DanusArtinBlockDuality : (∀ (k I : Type) [Field k] [CharZero k] [Fintype I] (m n d : I → ℕ),
    (∀ i, 0 < d i) →
    ∃ e : (∀ i, Matrix (Fin (m i)) (Fin (n i)) k) ≃ₗ[k]
      Module.Dual k (∀ i, Matrix (Fin (n i)) (Fin (m i)) k),
      ∀ A B, e A B = ∑ i, (d i : k) * Matrix.trace (A i * B i)) := by
  classical
  intro k I _ _ _ m n d hd
  let X := ∀ i, Matrix (Fin (m i)) (Fin (n i)) k
  let Y := ∀ i, Matrix (Fin (n i)) (Fin (m i)) k
  let e : X ≃ₗ[k] Y :=
    { toFun := fun x i => (x i).transpose
      invFun := fun y i => (y i).transpose
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : X →ₗ[k] Module.Dual k Y :=
    { toFun := fun x =>
        { toFun := fun y => ∑ i, (d i : k) * Matrix.trace (x i * y i)
          map_add' := by intro y z; simp [Y,Matrix.mul_add,mul_add,Finset.sum_add_distrib]
          map_smul' := by
            intro a y
            simp only [Y,RingHom.id_apply,Pi.smul_apply,Matrix.mul_smul,Matrix.trace_smul,
              smul_eq_mul,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        simp [X,Matrix.add_mul,add_mul,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro y
        simp [X,Matrix.smul_mul,Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    change F x = 0 at hx
    change x = 0
    funext i
    ext a b
    let y : Y := Pi.single i (Matrix.single b a 1)
    have h := LinearMap.congr_fun hx y
    change (∑ j, (d j : k) * Matrix.trace (x j * y j)) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · have dn : (d i : k) ≠ 0 := by exact_mod_cast (hd i).ne'
      simp only [y,Pi.single_eq_same,Matrix.trace_mul_single] at h
      simpa [X] using (mul_eq_zero.mp h).resolve_left dn
    · intro j _ hji
      simp [y,Pi.single_eq_of_ne hji]
    · simp
  have hdim : Module.finrank k X = Module.finrank k (Module.Dual k Y) := by
    rw [Subspace.dual_finrank_eq]
    exact e.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨LinearEquiv.ofBijective F ⟨hi,hs⟩,fun _ _ => rfl⟩
