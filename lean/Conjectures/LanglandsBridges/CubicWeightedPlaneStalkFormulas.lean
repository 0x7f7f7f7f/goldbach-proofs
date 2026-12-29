import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.CubicWeightedPlaneStalkFormulas : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (X : Type) (e : X)
      (t off c g a b : ℤ → ℕ) (K N M : Option X → ℤ → ℕ),
      let V := fun d : ℕ => Fin d → E
      let T := fun j : ℤ => V (t j)
      let L := fun j : ℤ => Fin 650 → T j
      let P := fun (x : Option X) (j : ℤ) =>
        L j × (Fin (if x = some e then 0 else 78) → T (j-1))
      let target := fun (x : Option X) (j : ℤ) =>
        P x j × (Fin (if x = none then 1 else 0) → P x (j-1))
      let extra := fun (x : Option X) (j : ℤ) =>
        Fin (if x = none then 3003 else 0) → T j
      (∀ j, Nonempty (V (off j) ≃ₗ[E] T j)) →
      (∀ x j, Nonempty (V (K x j) ≃ₗ[E]
        ((T j × T (j-1)) × extra x j × V (N x j)))) →
      ∀ (i : ∀ x j, V (M x j) →ₗ[E] V (N x j))
        (f : ∀ x j, V (N x j) →ₗ[E] target x j)
        (δ : ∀ x j, target x j →ₗ[E] V (M x (j+1)))
        (r : ∀ j, V (g j) →ₗ[E] V (a j))
        (s : ∀ j, V (a j) →ₗ[E] V (b j))
        (d : ∀ j, V (b j) →ₗ[E] V (g (j+1)))
        (u : ∀ j, V (c j) →ₗ[E] V (g j))
        (v : ∀ j, V (g j) →ₗ[E] V (M none j))
        (w : ∀ j, V (M none j) →ₗ[E] V (c (j+1))),
        (∀ x j, LinearMap.range (i x j) = LinearMap.ker (f x j) ∧
          LinearMap.range (f x j) = LinearMap.ker (δ x j) ∧
          LinearMap.range (δ x j) = LinearMap.ker (i x (j+1)) ∧
          Function.Surjective (f x j)) →
        (∀ j, LinearMap.range (r j) = LinearMap.ker (s j) ∧
          LinearMap.range (s j) = LinearMap.ker (d j) ∧
          LinearMap.range (d j) = LinearMap.ker (r (j+1)) ∧
          Function.Bijective (s j)) →
        (∀ j, LinearMap.range (u j) = LinearMap.ker (v j) ∧
          LinearMap.range (v j) = LinearMap.ker (w j) ∧
          LinearMap.range (w j) = LinearMap.ker (u (j+1))) →
        (∀ j, g j = 0 ∧ Function.Bijective (w j)) ∧
        ∀ j : ℤ,
          off j = t j ∧
          K (some e) j = 651 * t j + t (j-1) + M (some e) j ∧
          (∀ x : X, (x ≠ e →
            K (some x) j = 651 * t j + 79 * t (j-1) + M (some x) j)) ∧
          K none j = 3654 * t j + 729 * t (j-1) + 78 * t (j-2) + c (j+1)) := by
  classical
  intro E field ce X e t off c g a b K N M V T L P target extra ho hK i f δ r s d u v w hi hr hu
  have g0 (j) : g j = 0 := by
    have h1 : LinearMap.range (r j) = ⊥ := (hr j).1.trans (LinearMap.ker_eq_bot.mpr (hr j).2.2.2.1)
    have hd (k) : LinearMap.range (d k) = ⊥ := by
      have hf := (hr k).2.1.symm.trans (LinearMap.range_eq_top.mpr (hr k).2.2.2.2)
      exact LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp hf)
    have hij (k) : LinearMap.ker (r (k+1)) = ⊥ := (hr k).2.2.1.symm.trans (hd k)
    have z := hij (j-1)
    rw [sub_add_cancel] at z
    have dim := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp z)
    rw [h1] at dim
    simpa [V] using dim.symm
  have wb (j) : Function.Bijective (w j) := by
    have vv (k) : v k = 0 := by
      letI : Subsingleton (V (g k)) := by rw [g0]; infer_instance
      apply LinearMap.ext
      intro x
      exact (congrArg (v k) (Subsingleton.elim x 0)).trans (map_zero _)
    have uu (k) : u k = 0 := by
      letI : Subsingleton (V (g k)) := by rw [g0]; infer_instance
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
    exact ⟨LinearMap.ker_eq_bot.mp ((hu j).2.1.symm.trans (LinearMap.range_eq_bot.mpr (vv j))),
      LinearMap.range_eq_top.mp ((hu j).2.2.trans (LinearMap.ker_eq_top.mpr (uu _)))⟩
  have kk (x) (j) : K x j = t j + t (j-1) + (if x = none then 3003 else 0) * t j +
      ((650*t j + (if x = some e then 0 else 78)*t (j-1)) +
      (if x = none then 1 else 0)*(650*t (j-1) + (if x = some e then 0 else 78)*t (j-2)) + M x j) := by
    have pi (k) : LinearMap.ker (i x (k+1)) = ⊥ := by
      rw [← (hi x k).2.2.1,LinearMap.range_eq_bot,← LinearMap.ker_eq_top, ← (hi x k).2.1]
      exact LinearMap.range_eq_top.mpr (hi x k).2.2.2
    have ii := pi (j-1)
    rw [sub_add_cancel] at ii
    have dim := (f x j).finrank_range_add_finrank_ker
    rw [← (hi x j).1,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ii),
      LinearMap.range_eq_top.mpr (hi x j).2.2.2,finrank_top] at dim
    have z := (hK x j).some.finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod, ← dim] at z
    simp [extra,target,P,L,T,V,Module.finrank_prod,Module.finrank_pi_fintype,
      show j-1-1=j-2 by omega] at z
    simp only [ite_mul,zero_mul,one_mul]
    omega
  refine ⟨fun j => ⟨g0 j,wb j⟩,?_⟩
  intro j
  have hh := (LinearEquiv.ofBijective (w j) (wb j)).finrank_eq
  simp [V] at hh
  refine ⟨by simpa [T,V] using (ho j).some.finrank_eq,?_,?_,?_⟩
  · rw [kk]; simp;omega
  · intro x hx
    rw [kk];simp [hx];omega
  · rw [kk];simp;omega
