import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Transport

-- SPDX-License-Identifier: Apache-2.0

open Polynomial

theorem Conjectures.TwinPrimes.OddtwinCuspInfinityShell : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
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
      let x := fun (k : ℕ) (v : Fin k → F) => ∑ i : Fin k, rat (Polynomial.C (v i)) * t^((i:ℕ)+1)
      let W := fun (k : ℕ) (c : F) (v : Fin k → F) =>
        !![1, x k v; 0, 1] * !![0, -rat (Polynomial.C c) * t^k; 1, 0]
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (Q : Polynomial F), Q.Monic →
        ∀ (I : Type) [Fintype I] (A : I → Mat) (z : I → ℂ),
          (∃ b : RatFunc F, b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
          ∀ (d k : ℕ), k ≤ 2*d → ∀ c : F, c ≠ 0 →
          G (I × (Fin k → F)) Q (fun p => A p.1 * W k c p.2) (fun p => z p.1) ≤
            C * q^((k:ℝ)+ε*d) * G I Q A z
) := by
  classical
  intro K _ _ ho
  change ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q : K[X], Q.Monic →
    ∀ (I : Type) [Fintype I] (A : I → Shell.Mat (RatFunc K)) (z : I → ℂ),
    (∃ b : RatFunc K, b ≠ 0 ∧ ∀ i, (A i).det = b) → (∑ i, z i) = 0 →
    ∀ d k : ℕ, k ≤ 2*d → ∀ c : K, c ≠ 0 →
      Shell.gram Q (fun p : I × (Fin k → K) => A p.1 * CGU.WW k c p.2) (fun p => z p.1) ≤
      C * Shell.q K ^ ((k:ℝ)+ε*d) * Shell.gram Q A z
  intro ε he
  obtain ⟨C,hC,h⟩ := Shell.absorb K he
  refine ⟨C,hC,?_⟩
  intro Q hQ I _ A z hd hz d k hk c hc
  obtain ⟨b,hb,hd⟩ := hd
  obtain ⟨μ,a,B,D,hμ,ha,hD,hdet,hB⟩ := Shell.normalize A hb hd
  rw [Shell.gram_WW Q A z k c hc, ← Shell.gram_words Q A z k hμ ha hB,
    ← Shell.gram_normalize Q A z hμ ha hB]
  exact Shell.polynomial_bound ho hQ B z hD hdet hz d k (h d k hk)
