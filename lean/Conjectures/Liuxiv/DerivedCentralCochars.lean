import Conjectures.Liuxiv.DerivedCentralCochars.Root
import Conjectures.Liuxiv.DerivedCentralCochars.Split
import Conjectures.Liuxiv.DerivedCentralCochars.Scalars
import Conjectures.Liuxiv.DerivedCentralCochars.Torsion

theorem Conjectures.Liuxiv.DerivedCentralCochars : (∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G]
      (r s b : ℕ) (T : (Fin s → kˣ) →* G)
      (x : Fin r → Bool → k → G)
      (a : Matrix (Fin r) (Fin s) ℤ) (c : Matrix (Fin s) (Fin r) ℤ),
    (a * c).det ≠ 0 →
    let U := Subgroup.closure {g | ∃ i e t, g = x i e t}
    let wt := fun (i : Fin r) (z : Fin s → kˣ) => ∏ j, z j ^ a i j
    let co := fun (v : Fin s → ℤ) (u : kˣ) => T (fun j => u ^ v j)
    let Z := Subgroup.closure {g | ∃ (v : Fin s → ℤ) (u : kˣ),
      (∀ t, co v t ∈ Subgroup.center G) ∧ g = co v u}
    T.range ⊔ U = ⊤ →
    (∀ i e t u, x i e (t+u) = x i e t * x i e u) →
    (∀ i e t z, T z * x i e t * (T z)⁻¹ =
      x i e (((if e = true then wt i z else (wt i z)⁻¹ : kˣ) : k) * t)) →
    (∀ i u, co (fun j => c j i) u ∈ U) →
    ∀ (d : Fin b → ℕ) (ρ : ∀ i, G →* Matrix.GeneralLinearGroup (Fin (d i)) k),
    (∀ i, 0 < d i) → (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ i (W : Submodule k (Fin (d i) → k)),
      (∀ g v, v ∈ W → (ρ i g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) →
    U = commutator G ∧ (∀ g : G, ∃ z ∈ Z, ∃ h ∈ commutator G, g = z*h) ∧
    let K := Z ⊓ commutator G
    Finite K ∧ Nat.card K ∣ ∏ i, d i) := by
  classical
  intro k G _ _ _ r s b T x a c hd U wt co Z htop hadd hact hco d ρ hpos hfaith hir
  have hZ : Z ≤ Subgroup.center G := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, u, h, rfl⟩
    exact h u
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  have htor : (Z ⊔ U).comap T = ⊤ := by
    apply CoSplit.split k r s a c hd
    · intro i t
      exact (show U ≤ Z ⊔ U from le_sup_right) (hco i t)
    · intro v hv t
      apply (show Z ≤ Z ⊔ U from le_sup_left)
      apply Subgroup.subset_closure
      refine ⟨v, t, ?_, rfl⟩
      intro s'
      let y : Fin s → kˣ := fun j => s' ^ v j
      let C := Subgroup.centralizer ({T y} : Set G)
      have hmem (g : G) (hg : T y * g = g * T y) : g ∈ C := by
        apply Subgroup.mem_centralizer_iff.mpr
        rintro a' (rfl : a' = T y)
        exact hg
      have hh : T.range ⊔ U ≤ C := by
        apply sup_le
        · rintro _ ⟨z, rfl⟩
          exact hmem _ (by rw [← map_mul, ← map_mul, mul_comm])
        · apply (Subgroup.closure_le _).mpr
          rintro _ ⟨i, e, t', rfl⟩
          apply hmem
          have hw : wt i y = 1 := by
            unfold wt y
            simp_rw [← zpow_mul, mul_comm (v _)]
            suffices h : ∀ S : Finset (Fin s), (∏ j ∈ S, s' ^ (a i j * v j)) =
                s' ^ (∑ j ∈ S, a i j * v j) by rw [h, hv, zpow_zero]
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert j S hj ih => rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, zpow_add]
          have he := hact i e t' y
          simp only [hw, inv_one, ite_self, Units.val_one, one_mul] at he
          exact mul_inv_eq_iff_eq_mul.mp he
      rw [htop] at hh
      apply Subgroup.mem_center_iff.mpr
      intro g
      exact (Subgroup.mem_centralizer_iff.mp (hh (Subgroup.mem_top g)) _ (Set.mem_singleton _)).symm
  have he : T.range ⊔ U ≤ Z ⊔ U := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨u, rfl⟩
    change u ∈ (Z ⊔ U).comap T
    rw [htor]
    exact Subgroup.mem_top _
  rw [htop] at he
  have hs (g : G) := Subgroup.mem_sup_of_normal_left.mp (he (Subgroup.mem_top g))
  have hu : U ≤ commutator G := CoSplit.derived k G r s T x a c hd hadd hact
  refine ⟨le_antisymm hu (CoSplit.reverse Z U hZ hs), ?_, ?_⟩
  · intro g
    obtain ⟨z,hz,u,h,rfl⟩ := hs g
    exact ⟨z,hz,u,hu h,rfl⟩
  · obtain ⟨f, hi, ht⟩ := CoSplit.scalars k G b (Z ⊓ commutator G)
      (le_trans inf_le_left hZ) inf_le_right d ρ hpos hfaith hir
    exact CoSplit.torsion b d hpos _ k f hi ht
