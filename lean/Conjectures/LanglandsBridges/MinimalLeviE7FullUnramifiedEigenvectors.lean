import Mathlib

theorem Conjectures.LanglandsBridges.MinimalLeviE7FullUnramifiedEigenvectors : (by
  classical
  exact
    ∀ (k G Γ I V : Type) [Field k] [CharZero k] [Group G] [Group Γ]
      [Fintype I] [MulAction Γ I] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ad : G →* (V ≃ₗ[k] V))
      (a : Γ → I → V ≃ₗ[k] V),
      let H := fun i : I => MulAction.stabilizer Γ i
      Module.finrank k V = 133 →
      (∀ x y i v, a (x*y) i v = a x (y • i) (a y i v)) →
      (∀ z : I → V, (∀ x i, z (x • i) = a x i (z i)) → z = 0) →
      ∀ (ρ : ∀ i, ↥(H i) →* G),
        (∀ i (h : ↥(H i)), a h.val i = ad (ρ i h)) →
        let cent := fun i => {x : G | ∀ h, x * ρ i h = ρ i h * x}
        (∀ i, ((∀ v : V, (∀ h, ad (ρ i h) v = v) → v = 0) →
          (cent i).Finite)) →
        ∀ (W : I → Type) (ram : ∀ i, W i → Subgroup ↥(H i))
          (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
          (lev : ∀ i, W i → Submodule k (X i))
          (J : I → Type) (m : ∀ i, J i → ℕ)
          (legs : ∀ i, ∀ j : J i, Fin (m i j) → ↥(H i))
          (Z : ∀ i, J i → Type)
          [∀ i j, AddCommGroup (Z i j)] [∀ i j, Module k (Z i j)]
          (rep : ∀ i j, (Fin (m i j) → G) →* (Z i j ≃ₗ[k] Z i j))
          (v : ∀ i j, Z i j) (ξ : ∀ i j, Module.Dual k (Z i j))
          (S : ∀ i, J i → Module.End k (X i)),
          let good := fun i (w : W i) => ∀ h ∈ ram i w, ρ i h = 1
          let eig := fun i (f : X i) => f ≠ 0 ∧
            (∀ w, good i w → f ∈ lev i w) ∧
            (∀ j, S i j f = ξ i j (rep i j (fun l => ρ i (legs i j l)) (v i j)) • f)
          (∀ i, (cent i).Finite → ∃ f, eig i f) →
          (∀ i, (∀ v : V, (∀ h, ad (ρ i h) v = v) → v = 0) ∧
            (cent i).Finite) ∧
          ∃ f : ∀ i, X i, ∀ i, eig i (f i)) := by
  classical
  intro k G Γ I V _ _ _ _ _ _ _ _ _ ad a H _ mul no ρ comp cent finite
  have fix (i : I) (v : V) (hv : ∀ h, ad (ρ i h) v = v) : v = 0 := by
    let z (j : I) : V := if h : ∃ x : Γ, x • i = j then a h.choose i v else 0
    have atx (x : Γ) : z (x • i) = a x i v := by
      have h : ∃ y : Γ, y • i = x • i := ⟨x,rfl⟩
      unfold z
      rw [dite_eq_left h]
      let u : H i := ⟨x⁻¹ * h.choose, by
        change (x⁻¹ * h.choose) • i = i
        rw [mul_smul,h.choose_spec, inv_smul_smul]⟩
      have hx : h.choose = x * u.val := (mul_inv_cancel_left x h.choose).symm
      conv_lhs => rw [hx, mul, show u.val • i = i from u.property,comp i u,hv u]
    have eq (x : Γ) (j : I) : z (x • j) = a x j (z j) := by
      by_cases h : ∃ y : Γ, y • i = j
      · obtain ⟨y,rfl⟩ := h
        rw [← mul_smul,atx,atx,mul]
      have hh : ¬∃ y : Γ, y • i = x • j := by
        rintro ⟨y,hy⟩
        exact h ⟨x⁻¹ * y,by rw [mul_smul,hy,inv_smul_smul]⟩
      simp [z,h,hh]
    have e := atx 1
    rw [no z eq] at e
    exact (a 1 i).injective (e.symm.trans (map_zero _).symm)
  have fin (i : I) := finite i (fix i)
  intro W ram X _ _ lev J m legs Z _ _ rep v ξ S good eig h
  exact ⟨fun i => ⟨fix i,fin i⟩, Classical.axiomOfChoice (fun i => h i (fin i))⟩
