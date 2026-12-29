import Mathlib
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Obstruction

theorem Conjectures.LanglandsBridges.E8IntegralCartanObstruction : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 3]
      (c : PowerSeries K) (κ : Fin 8 → ℕ)
      (word : List ((Fin 8 → ℤ) × PowerSeries K)),
      let D := fun (a b : Fin 8 → ℤ) =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let A := fun (a : Fin 8 → ℤ) =>
        if ∃ i : Fin 8, a = -(e i) then (1 : PowerSeries K)
        else if a = ![3,2,2,1,2,1,0,0] then c else 0
      let step := fun (v : (Fin 8 → PowerSeries K) × ((Fin 8 → ℤ) → PowerSeries K))
          (p : (Fin 8 → ℤ) × PowerSeries K) =>
        let a := p.1
        let z := p.2
        let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : PowerSeries K) * v.1 i
        ((fun i : Fin 8 => v.1 i - z * v.2 (-a) * (a i : PowerSeries K)),
         (fun (b : Fin 8 → ℤ) =>
           if D b b = 1 then
             v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
               (if D (b - a) (b - a) = 1 then
                 (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
                else 0)
           else 0))
      let F := word.foldl step (0, A)
      let h := 6 * κ 0 + 3 * κ 1 + 4 * κ 2 + 2 * κ 3 +
        5 * κ 4 + 4 * κ 5 + 3 * κ 6 + 2 * κ 7
      PowerSeries.order c = 1 →
      (∀ p ∈ word, D p.1 p.1 = 1) →
      (∀ b : Fin 8 → ℤ, D b b = 1 →
        (PowerSeries.X : PowerSeries K) ^ (∑ i : Fin 8, b i * (κ i : ℤ)).toNat ∣ F.2 b) →
      (2 ≤ κ 3 → κ = ![0,0,0,2,0,0,0,0]) ∧
      (κ 7 = 0 → 7 ≤ h →
        ∃ m : ℕ, 0 < m ∧
          κ = ![0,0,0,(if h % 3 = 2 then 1 else 0),0,
                (if h % 3 = 1 then 1 else 0),m,0])) := by
  classical
  intro K _ _ _ c κ word D e A step F h hc hw hv
  obtain ⟨hk, hs⟩ := EIC.restrict c κ word hc hw hv
  exact ⟨fun hh => False.elim (by omega), hs⟩
