import Mathlib
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Classification

theorem Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 3],
      let R := Fin 7 → ℤ
      let V := (Fin 7 → K) × (R → K)
      let D := fun a b : R =>
        (∑ i : Fin 7, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6
      let e := fun (i j : Fin 7) => if i = j then (1 : ℤ) else 0
      let θ : R := ![4,2,3,2,3,2,1]
      let θI : R := ![3,2,2,1,2,1,0]
      let E := fun a : R => ((0, fun b => if b = a then (1 : K) else 0) : V)
      let ad := fun (a : R) (v : V) =>
        let m := ∑ i : Fin 7, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
        ((fun i : Fin 7 => -(a i : K) * v.2 (-a)),
          (fun b : R =>
            (if b = a then -m else 0) +
            (if D b b = 1 ∧ D (b - a) (b - a) = 1 then
              (if D a (b - a) % 2 = 0 then (1 : K) else -1) * v.2 (b - a)
            else 0)))
      let step := fun (v : V) (p : R × K) =>
        v + p.2 • ad p.1 v + (p.2 ^ 2 * v.2 (-p.1)) • E p.1
      let flag := fun v : V =>
        ∃ (w : List (R × K)) (r : K),
          r ≠ 0 ∧ (∀ p ∈ w, D p.1 p.1 = 1) ∧ v = r • w.foldl step (E (-θ))
      ∀ (S : Finset R) (l u : R → K) (d : K),
        (∀ a : R, (a ∈ S ↔ D a a = 1 ∧ a 6 = 1)) →
        d ≠ 0 →
        let Z := {v : V | flag v ∧
          (∑ i : Fin 6, v.2 (e i.castSucc)) + (∑ a ∈ S, l a * v.2 (-a)) = 0 ∧
          (∑ i : Fin 6, ad (-(e i.castSucc)) v) + (∑ a ∈ S, l a • ad a v) = 0 ∧
          d * v.2 (-θI) + (∑ a ∈ S, u a * v.2 (-a)) = 0}
        let y := E (e 6)
        let b := l ![3,1,2,1,3,2,1] + l ![3,2,2,1,2,2,1]
        ((l θ ≠ 0 ∨ b ≠ 0) → Z = {v | ∃ a : K, a ≠ 0 ∧ v = a • y}) ∧
        (l θ = 0 → b = 0 →
          ∃ p q : V, LinearIndependent K ![p,q,y] ∧
            Z = {v | ∃ s t c : K,
              (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧
              v = c • ((s ^ 2) • p + (s * t) • q + (t ^ 2) • y)})) := by
  intro K _ _ _ R V D e θ θI E ad step flag S l u d hS hd Z y b
  have ey : EFC.emb (EFC.last K) = y := EFC.emb_last K
  constructor
  · intro ho
    apply Set.ext
    intro v
    have h := EFC.single hS l u hd ho v
    rw [ey] at h
    exact h
  · intro ht hb
    obtain ⟨p,q,hi,h⟩ := EFC.conic hS l u hd ht hb
    rw [ey] at hi h
    exact ⟨p,q,hi,Set.ext h⟩
