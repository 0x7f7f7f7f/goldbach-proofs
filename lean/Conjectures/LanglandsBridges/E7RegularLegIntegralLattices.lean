import Mathlib
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Classification

theorem Conjectures.LanglandsBridges.E7RegularLegIntegralLattices : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let O := PowerSeries k
      let K := FractionRing O
      let ι := algebraMap O K
      let t := ι (PowerSeries.X : O)
      let integral := fun x : K => ∃ a : O, x = ι a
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
      let W := List (R × K)
      let valid := fun w : W => ∀ p ∈ w, D p.1 p.1 = 1
      let act := fun (w : W) (v : V) => w.foldl step v
      let reg := fun v : V =>
        (∀ i, integral (v.1 i)) ∧ (∀ b, D b b = 1 → integral (v.2 b))
      let same := fun (f g : V → V) => ∀ v, (reg (f v) ↔ reg (g v))
      let δ : R := ![2,1,1,0,2,2,1]
      let μ := fun d : ℕ =>
        -((d / 3 : ℕ) • (e 6 + δ + θ)) -
          (if d % 3 = 0 then 0 else if d % 3 = 1 then e 6 else e 6 + δ)
      let wt := fun (d : ℕ) (b : R) => D b (μ d) + D (μ d) b
      ∀ (S : Finset R) (c : O) (l : R → O),
        (∀ b : R, (b ∈ S ↔ D b b = 1 ∧ b 6 = 1)) →
        PowerSeries.order c = 1 →
        IsUnit (l θ) →
        let ψ := (∑ i : Fin 6, E (-(e i.castSucc))) + ι c • E θI
        let A := ψ + ∑ b ∈ S, ι (l b) • E b
        let move := fun (n : R → K) (v : V) =>
          act (S.toList.map (fun b => (b, -(n b)))) v
        let central := fun n : R → K =>
          (∀ b, b ∉ S → n b = 0) ∧ move n ψ = ψ
        let normal := fun (d : ℕ) (n : R → K) (v : V) =>
          let z := move n v
          ((z.1, fun b => t ^ (-(wt d b)) * z.2 b) : V)
        (∀ w : W, valid w → reg (act w A) →
          ∃ (d : ℕ) (n : R → K), central n ∧ same (act w) (normal d n)) ∧
        (∀ (d : ℕ) (n : R → K), central n →
          reg (normal d n A) ∧ ∃ w : W, valid w ∧ same (act w) (normal d n)) ∧
        (∀ (d f : ℕ) (n z : R → K), central n → central z →
          (same (normal d n) (normal f z) ↔
            d = f ∧ ∀ b ∈ S, integral (t ^ (-(wt d b)) * (n b - z b))))) := by
  intro k _ _ _ O K ι t integral R V D e θ θI E ad step W valid act reg same δ μ wt S c l hS hc hl
  exact ERL.from_normalTest S c l hS (ERL.classify S c l hS hc hl)
