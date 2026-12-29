import Mathlib

set_option maxHeartbeats 1700000 in
theorem diagLiftGeneral : (by
  classical
  exact
    ∀ (K A W Y : Type) [Field K] [CharZero K]
      [AddCommGroup A] [Module K A] [AddCommGroup W] [Module K W]
      [AddCommGroup Y] [Module K Y],
      ∀ (J : Type) [Fintype J],
      let R := Matrix J J K
      ∀ (D : J → R) (X : J → Module.End K W) (B : J → J → A)
        (push : A →ₗ[K] Module.End K W) (post : A →ₗ[K] Module.End K Y)
        (ev : W →ₗ[K] Y) (m : ℕ) (F : ℕ → Submodule K Y),
        LinearIndependent K D →
        (∀ i j, push (B i j) = (36 : K) • ∑ l : J, (D l i j) • X l) →
        (∀ u : A, ∀ w : W, ev (push u w) = post u (ev w)) →
        F 0 = ⊥ → F m = ⊤ →
        (∀ i j : J, ∀ r : ℕ, r < m →
          ∀ y ∈ F (r + 1), post (B i j) y ∈ F r) →
        let stable := fun P : Submodule K W =>
          ∀ l : J, ∀ w ∈ P, X l w ∈ P
        let active := fun P : Submodule K W =>
          stable P ∧ (∃ l : J, ∃ w ∈ P, X l w ≠ 0) ∧
          (∀ Q : Submodule K W, Q ≤ P → stable Q → Q = ⊥ ∨ Q = P)
        (∃ f : (J → K) →ₗ[K] A,
          (∀ x, push (f x) = ∑ l : J, x l • X l) ∧
          ∀ x, f x ∈ Submodule.span K (Set.range fun p : J × J => B p.1 p.2)) ∧
        Submodule.span K {w : W | ∃ P, active P ∧ w ∈ P} ≤ LinearMap.ker ev) := by
  classical
  intro K A W Y _ _ _ _ _ _ _ _ J _ R D X B push post ev m F hd hb he h0 hm dropF stable active
  let d := Fintype.linearCombination K D
  have ker : LinearMap.ker d = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact (funext ((Fintype.linearIndependent_iff.mp hd) x
      (by simpa only [d,Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hx)))
  obtain ⟨L,hL⟩ := d.exists_leftInverse_of_injective ker
  let U := J × J
  let a (t : U) := L (Matrix.single t.1 t.2 1)
  have dual (l i : J) : (∑ t : U, D l t.1 t.2 * a t i) = (Pi.single l (1:K) : J → K) i := by
    have ex : D l = ∑ t : U, (D l t.1 t.2) • (Matrix.single t.1 t.2 1 : R) := by
      ext r s
      simp [U, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type,
        ite_and]
    have h := LinearMap.congr_fun hL ((Pi.single l (1:K) : J → K))
    change L (d _) = _ at h
    have hd' : d (Pi.single l 1) = D l := by simp [d,Fintype.linearCombination_apply,Pi.single_apply]
    rw [hd',ex,map_sum] at h
    simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, a, LinearMap.id_apply]
      using congrFun h i
  let b (i : J) := (36:K)⁻¹ • ∑ t : U, a t i • B t.1 t.2
  have bx (i : J) : push (b i) = X i := by
    unfold b
    rw [map_smul,map_sum]
    simp_rw [map_smul,hb,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    have sc (l : J) (t : U) :
        (36:K)⁻¹ * (a t i * (36 * D l t.1 t.2)) = D l t.1 t.2 * a t i := by field_simp
    simp_rw [sc, ← Finset.sum_smul, dual]
    simp [Pi.single_apply]
  let Z := Submodule.span K (Set.range fun t : U => B t.1 t.2)
  have bz (i : J) : b i ∈ Z :=
    Z.smul_mem _ (Z.sum_mem fun t _ => Z.smul_mem _ (Submodule.subset_span ⟨t,rfl⟩))
  refine ⟨⟨Fintype.linearCombination K b, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,bx]
  · intro x
    rw [Fintype.linearCombination_apply]
    exact Z.sum_mem fun i _ => Z.smul_mem _ (bz i)
  have lower (l : J) (w : W) (r : ℕ) (hr : r < m) (hw : ev w ∈ F (r+1)) :
      ev (X l w) ∈ F r := by
    rw [← bx l, he]
    unfold b
    rw [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
    apply (F r).smul_mem
    apply (F r).sum_mem
    intro t _
    rw [map_smul,LinearMap.smul_apply]
    exact (F r).smul_mem _ (dropF _ _ r hr _ hw)
  apply Submodule.span_le.mpr
  rintro w ⟨P,⟨st,⟨i,x,hx,hne⟩,simple⟩,hw⟩
  have down (r : ℕ) (hr : r ≤ m) (hp : P ≤ (F r).comap ev) : P ≤ LinearMap.ker ev := by
    induction r with
    | zero =>
      rw [h0] at hp
      exact hp
    | succ r ih =>
      let Q := P ⊓ (F r).comap ev
      have gen (l : J) (u : W) (hu : u ∈ P) : X l u ∈ Q :=
        ⟨st _ _ hu, lower l u r hr (hp hu)⟩
      have eq := simple Q inf_le_left (fun l u hu => gen _ _ hu.1)
      rcases eq with e|e
      · have h := gen i x hx
        rw [e] at h
        exact (hne h).elim
      exact ih (by omega) (show P ≤ (F r).comap ev by exact e ▸ (show Q ≤ (F r).comap ev from inf_le_right))
  exact down m le_rfl (by rw [hm]; simp) hw



set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.E7DiagonalLieLiftsAndIsotypeVanishing : (by
  classical
  exact
    ∀ (K A W Y : Type) [Field K] [CharZero K]
      [AddCommGroup A] [Module K A] [AddCommGroup W] [Module K W]
      [AddCommGroup Y] [Module K Y],
      let J := Fin 133
      let R := Matrix J J K
      ∀ (D : J → R) (X : J → Module.End K W) (B : J → J → A)
        (push : A →ₗ[K] Module.End K W) (post : A →ₗ[K] Module.End K Y)
        (ev : W →ₗ[K] Y) (m : ℕ) (F : ℕ → Submodule K Y),
        LinearIndependent K D →
        (∀ i j, push (B i j) = (36 : K) • ∑ l : J, (D l i j) • X l) →
        (∀ u : A, ∀ w : W, ev (push u w) = post u (ev w)) →
        F 0 = ⊥ → F m = ⊤ →
        (∀ i j : J, ∀ r : ℕ, r < m →
          ∀ y ∈ F (r + 1), post (B i j) y ∈ F r) →
        let stable := fun P : Submodule K W =>
          ∀ l : J, ∀ w ∈ P, X l w ∈ P
        let active := fun P : Submodule K W =>
          stable P ∧ (∃ l : J, ∃ w ∈ P, X l w ≠ 0) ∧
          (∀ Q : Submodule K W, Q ≤ P → stable Q → Q = ⊥ ∨ Q = P)
        (∃ f : (J → K) →ₗ[K] A,
          (∀ x, push (f x) = ∑ l : J, x l • X l) ∧
          ∀ x, f x ∈ Submodule.span K (Set.range fun p : J × J => B p.1 p.2)) ∧
        Submodule.span K {w : W | ∃ P, active P ∧ w ∈ P} ≤ LinearMap.ker ev) := by
  classical
  intro K A W Y _ _ _ _ _ _ _ _
  exact diagLiftGeneral K A W Y (Fin 133)
