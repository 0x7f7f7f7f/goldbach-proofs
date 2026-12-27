import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup109EpValues

open Polynomial

/-! Short-block input for the spectral cut. This is the range of Proposition 2.7
of Du, Shen and Wang needed in their Proposition 2.8 (2612.03481, section 7).
For each fixed degree d the parent can apply the bound to its column weights f
when the degree and coprimality conditions below hold. The norm bound costs
q raised to (1 + ε)d. It includes the zero column and allows repeated factors of Q.

DswStepCuspDivisorLift supplies the polynomial windows. The proof reduces the
block to scalar return counts, obtains estimates for their moments using the
TgfqtLong trace machinery and the sign argument of F3bgcWeilTwoFullModulusMoment,
and proves continuation on the finite grid by three polynomial paths.
The individual adaptations are credited in the helper files. -/

theorem Conjectures.Goldbach.DswStepCuspShortBlock :
    (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    let Kl := fun c m l : Polynomial K =>
      ∑ x ∈ V c.natDegree, ∑ y ∈ V c.natDegree,
        if c ∣ x*y-1 then E c (m*x+l*y) else 0
    Odd q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (Q H : Polynomial K) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : Polynomial K → ℂ,
      (∑ m ∈ (V i).erase 0, ‖∑ l ∈ V j, f l * ∑ c ∈ (M d).filter (fun c => Q ∣ c), Kl c (H*m) l‖^2) ≤
        C * Real.rpow (q : ℝ) (2*(1+ε)*d) * (∑ l ∈ V j, ‖f l‖^2)) := by
  classical
  intro K _ _ q V M ψ ha hn ht E Kl ho
  exact DSWBlock.target_of_infinite (ψ:=ψ) ⟨ha,hn,ht⟩ ho DSWBlock.Phase.Design.allRoutes.infinite
