import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Poly

/- Based on quietsmile’s DSWBlock spectral estimates and wuyichao71’s CGU
geometry. Hermite unfolding is paired with the expanded test family itself.
The constant component is subtracted using the common determinant and the
vanishing sum of coefficients. Formalized by allezgavin using Codex. -/

theorem Conjectures.TwinPrimes.OddtwinCuspFiniteHermite : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let rat := algebraMap (Polynomial F) (RatFunc F)
      let t := (rat Polynomial.X)⁻¹
      let Mat := Matrix (Fin 2) (Fin 2) (RatFunc F)
      let N := fun (Q : Polynomial F) (A B : Mat) =>
        Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
          g.det = 1 ∧ Q ∣ g 1 0 ∧
          ∀ i j : Fin 2, let x := (A⁻¹ * (g.map rat) * B - 1) i j
                         x = 0 ∨ RatFunc.intDegree x < 0}
      let G := fun (I : Type) [Fintype I] (Q : Polynomial F) (A : I → Mat) (z : I → ℂ) =>
        |(∑ a : I, ∑ b : I, (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b).re|
      let R := fun H : Polynomial F =>
        {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → F) × (Fin (H.natDegree-(r:ℕ)) → F) //
          mkM _ e.2.1 ∣ H}
      let B := fun (H : Polynomial F) (e : R H) =>
        let a := mkM _ e.val.2.1
        !![rat a, rat (mkV _ e.val.2.2); 0, rat (H / a)]
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (Q : Polynomial F), Q.Monic →
        ∀ (I : Type) [Fintype I] (A : I → Mat) (z : I → ℂ),
          (∃ b : RatFunc F, b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
          ∀ (d : ℕ) (H : Polynomial F), H ≠ 0 → IsCoprime Q H → H.natDegree ≤ 2*d →
          G (I × R H) Q (fun p => B H p.2 * A p.1) (fun p => z p.1) ≤
            C * q^((H.natDegree:ℝ)+ε*d) * G I Q A z) := by
  exact Herm.bridge Herm.poly
