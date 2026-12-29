import Mathlib
import Conjectures.LanglandsBridges.ResidualCartanPositions.Proof

theorem Conjectures.LanglandsBridges.ResidualCartanPositions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      (c : PowerSeries k) (κ : Fin 8 → ℕ),
      let K := PowerSeries k
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let θ₆ : Fin 8 → ℤ := ![3,2,2,1,2,1,0,0]
      let A := fun b : Fin 8 → ℤ =>
        if ∃ i : Fin 8, b = -(e i) then (1 : K)
        else if b = θ₆ then c else 0
      let step := fun (v : (Fin 8 → K) × ((Fin 8 → ℤ) → K)) (p : (Fin 8 → ℤ) × K) =>
        let a := p.1
        let z := p.2
        let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
        ((fun i : Fin 8 => v.1 i - z * v.2 (-a) * (a i : K)),
         (fun b : Fin 8 → ℤ =>
           if D b b = 1 then
             v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
               (if D (b - a) (b - a) = 1 then
                 (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
                else 0)
           else 0))
      PowerSeries.order c = 1 →
      ((∃ w : List ((Fin 8 → ℤ) × K),
        (∀ p ∈ w, D p.1 p.1 = 1) ∧
        ∀ b : Fin 8 → ℤ, D b b = 1 →
          (PowerSeries.X : K) ^ (∑ i, b i * (κ i : ℤ)).toNat ∣
            (w.foldl step (0, A)).2 b) ↔
        (∑ i, θ₆ i * (κ i : ℤ)) ≤ 1 ∨
        (∃ j : ℕ, κ = ![0,1,0,0,0,0,0,j]) ∨
        κ = ![0,0,1,0,0,0,0,0])) := by
  classical
  intro k _ _ _ c κ K D e θ A step hc
  have hD : D = LiuA.D := by
    funext a b
    dsimp only [D, LiuA.D]
    rw [Fin.sum_univ_eight]
  dsimp only [step]
  rw [hD]
  exact LiuA.result c hc κ
