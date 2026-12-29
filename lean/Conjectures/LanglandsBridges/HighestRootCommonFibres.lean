import Mathlib
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Bridge
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Solve

theorem Conjectures.LanglandsBridges.HighestRootCommonFibres : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      (CharZero k ∨ CharP k 3) →
      ∀ n q : ℕ, (n = 2 ∨ n = 3) → 0 < q →
        let O := PowerSeries k
        let K := FractionRing O
        let ι := algebraMap O K
        let t := ι (PowerSeries.X : O)
        let R := Fin 8 → ℤ
        let V := (Fin 8 → K) × (R → K)
        let D := fun a b : Fin 8 → ℤ =>
          (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
            a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
        let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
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
        let θ : R := ![6,3,4,2,5,4,3,2]
        let α := e 7
        let ξ := fun j : Fin n =>
          if j.val = 0 then θ else if n = 3 ∧ j.val = 1 then α else 0
        let δ := fun i : Fin n =>
          if n = 2 then (if i.val = 0 then θ - α else α)
          else θ - (if i.val = 0 then ![4,2,3,2,3,2,2,1] else
            if i.val = 1 then ![4,2,3,1,3,3,2,1] else ![4,2,2,1,4,3,2,1])
        let scale := fun (a : R) (v : V) =>
          ((v.1, fun b => t ^ (-(D b a + D a b)) * v.2 b) : V)
        let integral := fun x : K => ∃ z : O, x = ι z
        let reg := fun v : V =>
          (∀ i, integral (v.1 i)) ∧ ∀ b : R, D b b = 1 → integral (v.2 b)
        let same := fun f g : V → V => ∀ v, (reg (f v) ↔ reg (g v))
        let G := List (List (R × O) × Bool)
        let good := fun w : G =>
          w.length = q ∧ ∀ p ∈ w, ∀ b ∈ p.1, D b.1 b.1 = 1
        let path := fun (i : Fin n) (w : G) (v : V) =>
          w.foldl (fun (z : V) (p : List (R × O) × Bool) =>
            scale (if p.2 then θ else 0)
              ((p.1.map (fun b => (b.1, ι b.2))).foldl step z))
            (scale (q • δ i) v)
        let E := Fin n × Fin n × O
        let T := List (List E)
        let flag := fun h : T =>
          h.length = q ∧ ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1
        let row := fun (x : Fin n → K) (p : E) =>
          Function.update x p.1 (x p.1 + ι p.2.2 * x p.2.1)
        let small := fun (h : T) (x : Fin n → K) =>
          h.foldl (fun (z : Fin n → K) (l : List E) (j : Fin n) =>
            (if j.val = 0 then t⁻¹ else (1 : K)) * (l.foldl row z) j) x
        let equal := fun h l : T => ∀ x : Fin n → K,
          ((∀ j, integral (small h x j)) ↔ ∀ j, integral (small l x j))
        let inc := fun p : E =>
          (ξ p.1 - ξ p.2.1, if p.1 < p.2.1 then ι p.2.2 else -(ι p.2.2))
        let large := fun (i : Fin n) (h : T) (v : V) =>
          h.foldl (fun (z : V) (l : List E) => scale (θ - δ i) ((l.map inc).foldl step z))
            (scale (q • δ i) v)
        (∀ (i : Fin n) (h l : T), flag h → flag l → ∀ s : ℕ, s ≤ q →
          (same (large i (h.take s)) (large i (l.take s)) ↔
            equal (h.take s) (l.take s))) ∧
        (∀ (i j : Fin n) (h l : T), flag h → flag l →
          (same (large i h) (large j l) ↔ equal h l)) ∧
        (∀ (i : Fin n) (h : T), flag h →
          ∃ w : G, good w ∧ ∀ s : ℕ, s ≤ q →
            same (path i (w.take s)) (large i (h.take s))) ∧
        (∀ w : Fin n → G, (∀ i, good (w i)) →
          (∀ i j, same (path i (w i)) (path j (w j))) →
            ∃ h : Fin n → T,
              (∀ i, flag (h i)) ∧ (∀ i j, equal (h i) (h j)) ∧
              (∀ i, ∀ p ∈ w i, p.2 = true) ∧
              ∀ (i : Fin n) (s : ℕ), s ≤ q →
                same (path i ((w i).take s)) (large i ((h i).take s)))) := by
  classical
  intro k _ _ hc n q hn hq
  let : NeZero (2 : ERL.F k) := HRC.Raw.two_ne_zero hc
  exact HRC.Raw.of_goal k n q hn (HRC.solve k n q hn hq)
