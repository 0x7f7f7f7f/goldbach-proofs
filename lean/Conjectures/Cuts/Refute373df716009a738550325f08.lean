import Mathlib

theorem Conjectures.Cuts.Refute373df716009a738550325f08 : ¬ (by
  classical
  exact
    ∀ (r : ℕ) (q : Fin r → ℕ),
      1 ≤ r → (∀ i, 5 ≤ q i) →
      let n := ∑ i, q i
      let N := if Even n then n else n + 1
      let D := Fin 6 → ℕ
      let c : D := ![6, 3, 5, 4, 4, 2]
      let delta : D := ![2, 1, 2, 2, 1, 0]
      let ht := fun m : D => ∑ j, m j
      ∀ (R K k : Type) [CommRing R] [Field K] [Field k]
        (ι : R →+* K) (φ : R →+* k)
        (losses : Finset D) (sdim : D → ℕ),
        Function.Injective ι →
        (∀ m ∈ losses, sdim m + 2 * ht m ≤ 16 * n) →
        (∀ m ∈ losses, ∀ j : Fin 6,
          ∃ (a : Fin r → R) (b : Fin r → D) (M : ℕ) (F : Polynomial R),
            Function.Injective a ∧ (∀ i, φ (a i) = 0) ∧
            (∀ i l, delta l ≤ b i l) ∧
            3 * m j ≤ n * c j ∧ n * c j - 3 * m j ≤ r * M ∧
            (F.map φ).coeff (r * M - (n * c j - 3 * m j)) ≠ 0 ∧
            ∀ i, 3 * b i j ≤ q i * c j ∧ q i * c j - 3 * b i j ≤ M ∧
              ((Polynomial.X : Polynomial K) - Polynomial.C (ι (a i))) ^ (M - (q i * c j - 3 * b i j)) ∣
                F.map ι) →
        (∀ m ∈ losses, ∀ j, r * delta j ≤ m j) ∧
        losses.sup sdim ≤ 16 * (n - 2 * r) ∧
        ht (r • delta) = 8 * r ∧ 2 * ht (r • delta) = 16 * r ∧
        ∀ (E : Type) [Field E] [CharZero E] (j : ℤ)
          (U Y Z G V : Type)
          [AddCommGroup U] [Module E U] [AddCommGroup Y] [Module E Y]
          [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]
          [AddCommGroup G] [Module E G] [AddCommGroup V] [Module E V]
          (ext : U →ₗ[E] Y) (res : Y →ₗ[E] Z)
          (spU : U →ₗ[E] V) (spY : Y ≃ₗ[E] G) (extG : V →ₗ[E] G),
          LinearMap.range ext = LinearMap.ker res →
          (∀ u, spY (ext u) = extG (spU u)) → (∀ v : V, v = 0) →
          Function.Injective res ∧
          ∀ t : ℤ → ℕ,
            let basis := Fin (t (j - (N : ℤ))) ×
              (∀ i : Fin r, {s : Finset (Fin 27) // s.card = q i})
            (Nonempty (Y ≃ₗ[E] (basis → E)) →
              t (j - (N : ℤ)) * (∏ i, Nat.choose 27 (q i)) ≤ Module.finrank E Z)) := by
  classical
  intro claim
  let δ : Fin 6 → ℕ := ![2,1,2,2,1,0]
  let c : Fin 6 → ℕ := ![6,3,5,4,4,2]
  have ht : (∑ i, δ i) = 8 := by decide +kernel
  have hn : (∑ _i : Fin 1, (5 : ℕ)) = 5 := by decide +kernel
  have hc : ∀ j, 3 * δ j ≤ 5 * c j := by decide +kernel
  have bound : ({δ} : Finset (Fin 6 → ℕ)).sup (fun _ => 64) ≤
      16 * ((∑ _i : Fin 1, (5 : ℕ)) - 2 * 1) := by
    refine (claim 1 (fun _ => 5) (by decide) (fun _ => le_rfl)
      ℚ ℚ ℚ (RingHom.id ℚ) (RingHom.id ℚ) {δ} (fun _ => 64)
      (fun _ _ h => h) ?_ ?_).2.1
    · intro m hm
      obtain rfl := Finset.mem_singleton.mp hm
      change 64 + 2 * (∑ i, δ i) ≤ 16 * _
      rw [ht,hn]
    · intro m hm j
      obtain rfl := Finset.mem_singleton.mp hm
      let M := 5 * c j - 3 * δ j
      refine ⟨fun _ => 0, fun _ => δ, M, 1,
        fun i l _ => Subsingleton.elim i l, fun _ => rfl, fun _ _ => le_rfl,?_,?_,?_,?_⟩
      · rw [hn]
        exact hc j
      · rw [hn,one_mul]
      · rw [hn,one_mul]
        change ((1 : Polynomial ℚ).map (RingHom.id ℚ)).coeff (M - M) ≠ 0
        simp
      · intro i
        refine ⟨hc j,le_rfl,?_⟩
        rw [show M - (5 * c j - 3 * δ j) = 0 from Nat.sub_self M, pow_zero]
        exact one_dvd _
  rw [Finset.sup_singleton,hn] at bound
  exact (by decide : ¬(64 ≤ 16 * (5 - 2 * 1) : Prop)) bound
