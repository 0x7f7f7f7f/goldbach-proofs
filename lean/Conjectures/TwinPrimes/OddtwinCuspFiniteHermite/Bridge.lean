import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Fold

/- We use quietsmile's DSWBlock polynomial arrays and the scalar invariance
of wuyichao71's CGU correspondence counts. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical
namespace Herm

abbrev Energy {K I : Type} [Field K] [Fintype I] (Q : K[X]) (A : I → Arr K[X]) (z : I → ℂ) : ℝ :=
  |(∑ a, ∑ b, (Nat.card (Corr Q 1 (rat (A a)) (rat (A b))) : ℂ) * starRingEnd ℂ (z a) * z b).re|

def PolyBound (K : Type) [Field K] [Fintype K] (ε C : ℝ) : Prop :=
  ∀ (Q : K[X]), Q.Monic → ∀ (I : Type) [Fintype I] (A : I → Arr K[X]) (z : I → ℂ),
    (∃ b : K[X], b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
    ∀ (d : ℕ) (H : K[X]), H ≠ 0 → IsCoprime Q H → H.natDegree ≤ 2*d →
    Energy Q (fun p : I × Ix H => tri H p.2 * A p.1) (fun p => z p.1) ≤
      C * (Fintype.card K : ℝ)^((H.natDegree:ℝ)+ε*d) * Energy Q A z

variable {K I : Type} [Field K] [Fintype I]

private theorem clear_all (A : I → Mat (RatFunc K)) (b : RatFunc K) (hb : b ≠ 0)
    (hA : ∀ i, (A i).det = b) :
    ∃ (μ : RatFunc K) (P : I → Arr K[X]), μ ≠ 0 ∧ (∀ i, rat (P i) = μ • A i) ∧
      ∃ c : K[X], c ≠ 0 ∧ ∀ i, (P i).det = c := by
  let f : Option (I × Fin 2 × Fin 2) → RatFunc K
    | none => b
    | some (i, j, k) => A i j k
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) f
  let μ := algebraMap K[X] (RatFunc K) r.val
  have hμ : μ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.property
  have hex : ∀ x, ∃ p : K[X], algebraMap K[X] (RatFunc K) p = μ * f x := by
    intro x
    have h := hr x
    rw [Algebra.smul_def] at h
    exact h
  choose g hg using hex
  let P : I → Arr K[X] := fun i =>
    ⟨g (some (i, 0, 0)), g (some (i, 0, 1)), g (some (i, 1, 0)), g (some (i, 1, 1))⟩
  have hP : ∀ i, rat (P i) = μ • A i := by
    intro i
    ext j k
    fin_cases j <;> fin_cases k <;> simp [rat, mat, P, hg, f]
  have hc : algebraMap K[X] (RatFunc K) (r.val * g none) = μ ^ 2 * b := by
    rw [map_mul, hg, pow_two, mul_assoc]
  refine ⟨μ, P, hμ, hP, r.val * g none, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hc
    exact mul_ne_zero (pow_ne_zero 2 hμ) hb hc.symm
  · intro i
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [← rat_det, hP, Matrix.det_smul, Fintype.card_fin, hA, hc]

private def raw (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) : ℝ :=
  |(∑ a, ∑ b, (Nat.card (CGU.Sg Q (A a) (A b)) : ℂ) * starRingEnd ℂ (z a) * z b).re|

private theorem energy_eq (Q : K[X]) (P : I → Arr K[X]) (A : I → Mat (RatFunc K))
    (z : I → ℂ) {μ : RatFunc K} (hμ : μ ≠ 0) (hP : ∀ i, rat (P i) = μ • A i) :
    Energy Q P z = raw Q A z := by
  change raw Q (fun i => rat (P i)) z = _
  simp only [raw, hP, CGU.sg_smul _ _ _ μ hμ]

private def pivot (H : K[X]) (e : Ix H) : Mat (RatFunc K) :=
  let a := CGU.mkM _ e.val.2.1
  let ρ := algebraMap K[X] (RatFunc K)
  !![ρ a, ρ (CGU.mkV _ e.val.2.2); 0, ρ (H / a)]

private theorem rat_tri (H : K[X]) (e : Ix H) : rat (tri H e) = pivot H e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rat, mat, tri, pivot]

theorem bridge : (∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ PolyBound K ε C) →
  (by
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
  intro hp K _ _ ho
  dsimp only
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hp K ho ε hε
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ A z ha hz d H hn hc hd
  obtain ⟨b, hb, hA⟩ := ha
  obtain ⟨μ, P, hμ, hP, hdet⟩ := clear_all A b hb hA
  have hh := hbound Q hQ I P z hdet hz d H hn hc hd
  have hshift : ∀ p : I × Ix H,
      rat (tri H p.2 * P p.1) = μ • (pivot H p.2 * A p.1) := by
    intro p
    rw [rat_mul, hP, rat_tri, Matrix.mul_smul]
  rw [energy_eq Q P A z hμ hP, energy_eq Q _ (fun p : I × Ix H => pivot H p.2 * A p.1)
    (fun p => z p.1) hμ hshift] at hh
  exact hh

end Herm
end
