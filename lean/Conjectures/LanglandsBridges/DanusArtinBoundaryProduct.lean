import Mathlib

theorem Conjectures.LanglandsBridges.DanusArtinBoundaryProduct : (by
  classical
  exact
    ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
      (I : Ideal R) (n : ℕ) (D : Submodule R V) (f : Fin n → V),
      I^n = ⊥ → (∀ i, f i ∈ I • (⊤ : Submodule R V) ⊔ D) →
      PiTensorProduct.tprod R (fun i => D.mkQ (f i)) = 0) := by
  classical
  intro R V _ _ _ I n D f hI hf
  have hq (i : Fin n) : D.mkQ (f i) ∈ I • (⊤ : Submodule R (V ⧸ D)) := by
    change f i ∈ Submodule.comap D.mkQ (I • ⊤)
    rw [Submodule.comap_smul_top_of_surjective I D.mkQ D.mkQ_surjective, Submodule.ker_mkQ]
    exact hf i
  have step {W : Type} [AddCommMonoid W] [Module R W]
      (F : (Π _ : Fin n, V ⧸ D) →ₘₗ[R] W) (s : Finset (Fin n)) :
      ∀ g : Fin n → V ⧸ D, (∀ j ∈ s, g j ∈ I • (⊤ : Submodule R (V ⧸ D))) →
        F g ∈ I ^ s.card • (⊤ : Submodule R W) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro g hg
      rw [Finset.card_insert_of_notMem hi, pow_succ', Submodule.mul_smul]
      have ht : ∀ x : V ⧸ D, F (Function.update g i x) ∈ I ^ s.card • (⊤ : Submodule R W) := by
        intro x
        apply ih
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [Function.update_of_ne hji]
        exact hg j (Finset.mem_insert_of_mem hj)
      have hu : ∀ x ∈ I • (⊤ : Submodule R (V ⧸ D)),
          F (Function.update g i x) ∈ I • (I ^ s.card • (⊤ : Submodule R W)) := by
        intro x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr z _
          rw [F.map_update_smul]
          exact Submodule.smul_mem_smul hr (ht z)
        · intro a b ha hb
          rw [F.map_update_add]
          exact Submodule.add_mem _ ha hb
      simpa only [Function.update_eq_self] using hu (g i) (hg i (Finset.mem_insert_self _ _))
  have h := step (PiTensorProduct.tprod R) Finset.univ (fun i => D.mkQ (f i)) (fun i _ => hq i)
  rw [Finset.card_univ, Fintype.card_fin, hI, Submodule.bot_smul, Submodule.mem_bot] at h
  exact h

