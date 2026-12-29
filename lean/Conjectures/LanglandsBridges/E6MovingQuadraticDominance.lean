import Conjectures.LanglandsBridges.E6MovingQuadraticDominance.Obstructions

theorem Conjectures.LanglandsBridges.E6MovingQuadraticDominance : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n : ℕ) (c : PowerSeries k),
      5 ≤ n → PowerSeries.coeff 0 c = 0 → PowerSeries.coeff 1 c ≠ 0 →
      let D := Fin 6 → ℤ
      let R := PowerSeries k
      let T : R := PowerSeries.X
      let root : ℕ → D := fun u i => Int.ofNat (u / 10 ^ (5 - i.val) % 10)
      let pair : D → D := fun r =>
        ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
          2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
          2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]
      let rt : D → Prop := fun r => (∑ i, r i * pair r i) = 2
      let e : Fin 6 → D := fun i j => if j = i then 1 else 0
      let flip : D → D := fun r => ![r 0, r 1, r 4, r 5, r 2, r 3]
      let X := [100, 1100, 101100, 101110, 111100, 111110, 211110, 212110].map root
      let W := [101111, 111111, 211111, 211121, 212111, 212121, 312121, 322121].map root
      let inner := [10, 1000, 10000, 100000, 100010, 101000, 110000,
        101010, 110010, 111000, 111010, 211010].map root
      ∀ roots : List D, roots = X ++ W ++ X.map flip ++ inner →
      let rows := (D → R) × (Fin 6 → R)
      ∀ init : rows, init =
        (fun s => if ∃ i, s = -e i then 1 else if s = root 211010 then c else 0, 0) →
      ∀ act : (D → R) → rows → D → rows, act = (fun x f r =>
        let z := x r
        (fun s => f.1 s + (if rt (s-r) then z * f.1 (s-r) else 0) +
          (if s = r then z * (∑ i, (pair r i : R) * f.2 i) + z ^ 2 * f.1 (-r) else 0),
         fun i => f.2 i + (r i : R) * z * f.1 (-r))) →
      let pos : D → D := fun m i => (n : ℤ) * e 3 i - pair m i
      let L := fun m : D => n - (m 3).toNat
      ∀ test : D → (D → R) → R → Prop, test = (fun m x P =>
        (∀ i, 0 ≤ m i ∧ 0 ≤ pos m i) ∧
        (∀ r ∈ roots, T ∣ x r) ∧
        (∀ r ∈ roots, T ^ (∑ i, r i * pos m i).toNat ∣
          (roots.foldl (act x) init).1 r) ∧
        ((L m : ℤ) ≤ pos m 3) ∧ T ^ L m ∣ x (e 3) - P) →
      let h := (n - 2) / 2
      let bound : D := fun i => (h : ℤ) * root 212210 i
      let orbit : D → Prop := Relation.ReflTransGen
        (fun p q : D => ∃ i : Fin 6, ∀ j, q j = p j - p i * pair (e i) j) (e 3)
      (∀ (P : R), PowerSeries.coeff 1 P ≠ 0 → ∀ m x, test m x P →
        (n : ℤ) - 3 ≤ m 3 ∧ (10 ≤ n → Even n → (n : ℤ) - 2 ≤ m 3) ∧
        ((∀ i, bound i ≤ m i) ∨
          (m 3 = (n : ℤ) - 3 ∧
            ((n = 6 ∧ pos m = (3 : ℕ) • e 3 + e 1) ∨
             (n = 8 ∧ (pos m = (3 : ℕ) • e 3 + e 1 + e 5 ∨ pos m = (3 : ℕ) • e 3 + e 2))))) ∧
        (11 ≤ n → Odd n → m 3 = (n : ℤ) - 3 → m = bound)) ∧
      (∀ b : k, b ≠ 0 → ∃ (x : D → R) (steps : Fin n → D),
        test bound x (PowerSeries.C b * T) ∧
        (∀ i, orbit (steps i)) ∧ ∑ i, steps i = pos bound)) := by
  intro k _ _ _ n c hn hc0 hc1 D R T root pair rt e flip X W inner roots hroots rows init hinit
    act hact pos L test htest h bound orbit
  have hroots' : roots = Conjectures.LanglandsBridges.E6MovingQuadraticDominance.roots := hroots
  have hinit' : init = Conjectures.LanglandsBridges.E6MovingQuadraticDominance.init c := hinit
  have hact' : act = Conjectures.LanglandsBridges.E6MovingQuadraticDominance.act := by
    rw [hact]
    funext x f r
    dsimp only [Conjectures.LanglandsBridges.E6MovingQuadraticDominance.act]
    congr 1
    funext s
    congr 2
    split_ifs <;> first | rfl | contradiction
  have htest' : test = Conjectures.LanglandsBridges.E6MovingQuadraticDominance.test n c := by
    rw [htest, hroots', hinit', hact']; rfl
  rw [htest']
  constructor
  · intro P hP1 m x htm
    exact Conjectures.LanglandsBridges.E6MovingQuadraticDominance.part1_dominance
      n hn c hc0 hc1 P hP1 m x htm
  · intro b _
    exact Conjectures.LanglandsBridges.E6MovingQuadraticDominance.part2_attainment
      n hn c hc0 b
