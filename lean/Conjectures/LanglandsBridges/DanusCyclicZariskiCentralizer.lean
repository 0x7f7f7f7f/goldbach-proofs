import Mathlib

theorem Conjectures.LanglandsBridges.DanusCyclicZariskiCentralizer : (by
  classical
  exact
    ∀ (k H G : Type) [Field k] [Group H] [Group G]
      (n : ℕ) (R : H →* Matrix (Fin n) (Fin n) k)
      (b : H) (Z : Subgroup H) (S : Set H) (f : G →* H),
      Function.Injective R →
      (∀ x ∈ S, Commute b x) → (∀ g, Commute b (f g)) →
      (∀ P : MvPolynomial (Fin n × Fin n) k,
        (∀ m : ℤ, MvPolynomial.eval (fun ij => R (b ^ m) ij.1 ij.2) P = 0) →
        ∀ z ∈ Z, MvPolynomial.eval (fun ij => R z ij.1 ij.2) P = 0) →
      Z ≤ Subgroup.centralizer (S ∪ Set.range f)) := by
  classical
  intro k H G _ _ _ n R b Z S f hR hS hf hP z hz
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hc : Commute b x := by
    rcases hx with hx | ⟨g,rfl⟩
    · exact hS x hx
    · exact hf g
  apply hR
  rw [map_mul, map_mul]
  ext i j
  let P : MvPolynomial (Fin n × Fin n) k :=
    (∑ l, MvPolynomial.C (R x i l) * MvPolynomial.X (l,j)) -
    (∑ l, MvPolynomial.X (i,l) * MvPolynomial.C (R x l j))
  have he (w : H) : MvPolynomial.eval (fun ij => R w ij.1 ij.2) P =
      (R x * R w) i j - (R w * R x) i j := by simp [P, Matrix.mul_apply]
  apply sub_eq_zero.mp
  rw [← he]
  apply hP P _ z hz
  intro m
  rw [he, ← map_mul, ← map_mul, (hc.zpow_left m).eq, sub_self]
