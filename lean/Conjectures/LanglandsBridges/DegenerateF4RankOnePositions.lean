import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Lattices
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Flags

theorem Conjectures.LanglandsBridges.DegenerateF4RankOnePositions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (r₀ : PowerSeries k),
      PowerSeries.coeff 1 r₀ ≠ 0 →
      let O := PowerSeries k
      let K := FractionRing O
      let ι := algebraMap O K
      let r := ι r₀
      let t := ι (PowerSeries.X : O)
      let L := Fin 6 → ℤ
      let V := (Fin 6 → K) × (L → K)
      let W := List (L × K)
      let e := fun i j : Fin 6 => if i = j then (1 : ℤ) else 0
      let θ : L := ![3,2,2,1,2,1]
      let ρ : L := ![1,0,1,1,1,1]
      let flip := fun a : L => ![a 0,a 1,a 4,a 5,a 2,a 3]
      let B := fun a b : L =>
        (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
      let root := fun a : L => B a a = 1
      let inv := fun v : V =>
        v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
        (∀ a : L, v.2 (flip a) = v.2 a ∧ (¬ root a → v.2 a = 0))
      let pole := fun (m : ℕ) (x : K) => ∃ p : O, t ^ m * x = ι p
      let base := {v : V | inv v ∧ (∀ i, pole 0 (v.1 i)) ∧ (∀ a, pole 0 (v.2 a))}
      let ψ := fun (b : K) (v : V) => v.2 (e 0) + v.2 (e 2) + v.2 (e 3) + b * v.2 (-ρ)
      let step := fun (v : V) (a : L) (z : K) =>
        let h := ∑ j, ((B a (e j) + B (e j) a : ℤ) : K) * v.1 j
        ((fun j : Fin 6 => v.1 j - z * v.2 (-a) * (a j : K)),
         (fun b : L => if root b then v.2 b +
           (if b = a then z ^ 2 * v.2 (-a) - z * h else 0) +
           (if root (b - a) then z * v.2 (b - a) else 0) else 0))
      let move := fun (v : V) (p : L × K) =>
        if flip p.1 = p.1 then step v p.1 p.2 else step (step v p.1 p.2) (flip p.1) p.2
      ∀ (act : W → V → V) (a : Fin 14 → L),
        act = (fun w v => w.reverse.foldl move v) →
        a = ![![0,1,0,0,0,0],![1,1,0,0,0,0],![1,1,1,0,0,0],
          ![1,1,1,0,1,0],![1,1,1,1,0,0],![2,1,1,0,1,0],
          ![1,1,1,1,1,0],![2,1,1,1,1,0],![1,1,1,1,1,1],
          ![2,1,2,1,1,0],![2,1,1,1,1,1],![2,1,2,1,1,1],
          ![2,1,2,1,2,1],![3,1,2,1,2,1]] →
        let tor := fun (m : ℕ) (v : V) =>
          let h := fun b : L => ((m / 2 : ℕ) : ℤ) * b 1 +
            (if m % 2 = 0 then 0 else b 0 - b 1)
          (v.1, fun b : L => t ^ (h b) * v.2 b)
        let c := fun a : k => ι (PowerSeries.C a)
        let r' := c (PowerSeries.constantCoeff r₀)
        let int := fun w : W => ∀ p ∈ w, root p.1 ∧ pole 0 p.2
        let same := fun g h : V → V => g '' base = h '' base
        let pos := fun (g : V → V) (m : ℕ) =>
          ∃ u : W, int u ∧ same g (act u ∘ tor m)
        let upper := fun b x y z : K =>
          [(a 0,x),(a 9,b*x),(a 10,b*x),(a 3,y),(a 4,y),(a 13,b*y),(θ,z)]
        let s : W := [(θ,1),(-θ,1),(θ,1)]
        let T := Bool × K × K × K
        let cell := fun p : T =>
          let w := upper r p.2.1 p.2.2.1 p.2.2.2
          if p.1 then s ++ w ++ s else w
        let image := fun p : T =>
          let u := p.2.2.2 ^ 2 + r * (p.2.2.1 ^ 2 + r * p.2.1 ^ 2) ^ 2
          if p.1 then (!![1,0;u,1] : Matrix (Fin 2) (Fin 2) K) else !![1,u;0,1]
        let atMost := fun (m : ℕ) (w : List T) =>
          ∀ i j, pole m ((w.map image).prod i j)
        let dist := fun (w : List T) (m : ℕ) =>
          atMost m w ∧ (∀ n, (atMost n w → m ≤ n))
        let G := fun w : List T => act (w.flatMap cell)
        let E := fun b : L => ((0,fun h => if h = b then 1 else 0) : V)
        let constant := fun v : V =>
          inv v ∧ v ≠ 0 ∧ (∀ i, v.1 i ∈ Set.range c) ∧ (∀ b, v.2 b ∈ Set.range c)
        let flag := fun (m : ℕ) (v : V) =>
          ∃ (w : List T) (u : W) (z : k), dist w m ∧ int u ∧
            same (G w) (act u ∘ tor 2) ∧ z ≠ 0 ∧
            ∃ h ∈ base, act u (E (-θ)) = c z • v + t • h
        let lev := fun u : W => ∀ p ∈ u, root p.1 ∧ p.1 1 = 0 ∧
          (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ Set.range c
        (∀ (w : List T) (m : ℕ), (dist w m →
          pos (G w) m ∧ ((same (G w) id ∨ pos (G w) 2) ↔ m ≤ 2))) ∧
        (∀ v : V, (constant v →
          (flag 2 v ↔ ∃ (x y z d : k) (b : Bool), d ≠ 0 ∧
            v = c d • act ((if b then s else []) ++ upper r' (c x) (c y) (c z)) (E (-θ))))) ∧
        ∃ u : W, lev u ∧ (∀ v : V, (inv v → ψ r' (act u v) = ψ 0 v)) ∧
          (∀ v : V, (constant v →
            (flag 1 v ↔ ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
              v = act u (c x • E (-(a 13)) + c y • E (a 0)))))) := by
  classical
  intro k _ _ _ r₀ hr O K ι r t L V W e θ ρ flip B root inv pole base ψ step move
    act a ha hroot
  subst act a
  exact RankOne.RawBridge.from_internal (k:=k) (RankOne.ι k r₀) (RankOne.ct k r₀)
    (RankOne.internal k r₀ hr)
