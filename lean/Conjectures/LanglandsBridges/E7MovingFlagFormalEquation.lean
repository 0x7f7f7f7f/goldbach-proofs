import Mathlib
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Equation

theorem Conjectures.LanglandsBridges.E7MovingFlagFormalEquation : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 3],
      let R := Fin 7 → ℤ
      let O := MvPowerSeries (Fin 34) K
      let X : Fin 34 → O := MvPowerSeries.X
      let V := (Fin 7 → O) × (R → O)
      let D := fun a b : R =>
        (∑ i : Fin 7, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6
      let e := fun (i j : Fin 7) => if i = j then (1 : ℤ) else 0
      let θ : R := ![4,2,3,2,3,2,1]
      let θI : R := ![3,2,2,1,2,1,0]
      let E := fun a : R => ((0, fun b => if b = a then (1 : O) else 0) : V)
      let ad := fun (a : R) (v : V) =>
        let m := ∑ i : Fin 7, ((D a (e i) + D (e i) a : ℤ) : O) * v.1 i
        ((fun i : Fin 7 => -(a i : O) * v.2 (-a)),
          (fun b : R =>
            (if b = a then -m else 0) +
            (if D b b = 1 ∧ D (b - a) (b - a) = 1 then
              (if D a (b - a) % 2 = 0 then (1 : O) else -1) * v.2 (b - a)
            else 0)))
      let step := fun (v : V) (p : R × O) =>
        v + p.2 • ad p.1 v + (p.2 ^ 2 * v.2 (-p.1)) • E p.1
      let j := fun i : Fin 16 => (⟨i.val, Nat.lt_trans i.isLt (by decide : 16 < 34)⟩ : Fin 34)
      ∀ (S : Finset R) (β : Fin 16 → R) (l : R → PowerSeries K),
        (∀ a : R, (a ∈ S ↔ D a a = 1 ∧ a 6 = 1)) →
        Function.Injective β →
        (∀ b : R, (b ∈ Set.range β ↔ b ∈ S ∧ b 5 = 1)) →
        ∀ pos : List (R × O), pos = (List.finRange 16).map (fun i => (β i - e 6, X (j i))) →
        ∀ neg : List (R × O), neg = (List.finRange 16).map (fun i => (-β i, X (j i + 16))) →
        ∀ v : V, v = (pos ++ neg ++ [(-(e 6), X 32)]).foldl step (E (e 6)) →
        let H := (∑ i : Fin 6, v.2 (e i.castSucc)) + X 33 * v.2 (-θI) +
          ∑ b ∈ S, PowerSeries.subst (X 33) (l b) * v.2 (-b)
        let L := fun b => PowerSeries.constantCoeff (l b)
        let c₀ := L θ
        let c₁ := L ![3,1,2,1,3,2,1] + L ![3,2,2,1,2,2,1]
        let c₂ := L ![2,1,1,0,2,2,1] - L ![2,1,1,1,2,1,1] + L ![2,1,2,1,1,1,1]
        (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) →
        let m : ℕ := if c₀ ≠ 0 then 0 else if c₁ ≠ 0 then 1 else 2
        ∃ (φ : O ≃ₐ[K] O) (u : O), IsUnit u ∧
          φ H = u * ((∑ i : Fin 16, X (j i) * X (j i + 16)) +
            (X 32) ^ 2 * (X 33) ^ m)) := by
  intro K _ _ _ R O X V D e θ θI E ad step j S b l hS _ hb pos hpos neg hneg v hv H L c₀ c₁ c₂ h
  rw [hpos, hneg] at hv
  exact EMF.expressed S b l hS hb v hv h
