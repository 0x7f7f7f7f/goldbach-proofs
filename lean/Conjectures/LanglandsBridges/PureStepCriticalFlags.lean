import Mathlib
import Conjectures.LanglandsBridges.PureStepCriticalFlags.Parametrizations
import Conjectures.LanglandsBridges.PureStepCriticalFlags.QuadraticTests
import Conjectures.LanglandsBridges.PureStepCriticalFlags.LinearTests

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.PureStepCriticalFlags : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (j : ℕ) (α : k),
      1 ≤ j → α ≠ 0 →
      let δ : k := if j = 1 then 1 else 0
      let L := Fin 6 → ℤ
      let V := (Fin 6 → k) × (L → k)
      let W := List (L × k)
      let e := fun i j : Fin 6 => if i = j then (1 : ℤ) else 0
      let θ : L := ![3,2,2,1,2,1]
      let ρ : L := ![1,0,1,1,1,1]
      let flip := fun a : L => ![a 0,a 1,a 4,a 5,a 2,a 3]
      let B := fun a b : L =>
        (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
      let root := fun a : L => B a a = 1
      let ψ := fun v : V => v.2 (e 0) + v.2 (e 2) + v.2 (e 3)
      let step := fun (v : V) (a : L) (z : k) =>
        let h := ∑ j, ((B a (e j) + B (e j) a : ℤ) : k) * v.1 j
        ((fun j : Fin 6 => v.1 j - z * v.2 (-a) * (a j : k)),
         (fun b : L => if root b then v.2 b +
           (if b = a then z ^ 2 * v.2 (-a) - z * h else 0) +
           (if root (b - a) then z * v.2 (b - a) else 0) else 0))
      let move := fun (v : V) (p : L × k) =>
        if flip p.1 = p.1 then step v p.1 p.2 else step (step v p.1 p.2) (flip p.1) p.2
      ∀ (act : W → V → V) (a : Fin 14 → L),
        act = (fun w v => w.reverse.foldl move v) →
        a = ![![0,1,0,0,0,0],![1,1,0,0,0,0],![1,1,1,0,0,0],
          ![1,1,1,0,1,0],![1,1,1,1,0,0],![2,1,1,0,1,0],
          ![1,1,1,1,1,0],![2,1,1,1,1,0],![1,1,1,1,1,1],
          ![2,1,2,1,1,0],![2,1,1,1,1,1],![2,1,2,1,1,1],
          ![2,1,2,1,2,1],![3,1,2,1,2,1]] →
        let E := fun b : L =>
          ((0,fun h => if h = b ∨ h = flip b then 1 else 0) : V)
        let H : V := (fun i => (θ i : k), 0)
        let S := E (-(a 13))
        let T := E θ
        let U := E (- (![1,0,1,0,1,0] : L)) + E (- (![1,0,1,1,0,0] : L))
        let A := E (a 0)
        let P := E (a 3) + E (a 4)
        let B₀ := E (-(a 9)) + E (-(a 10))
        let D := E (-ρ) + α • A
        let d := fun (v : V) (a : L) =>
          let h := ∑ i, ((B a (e i) + B (e i) a : ℤ) : k) * v.1 i
          ((fun i : Fin 6 => -(v.2 (-a) * (a i : k))),
           (fun b : L => (if b = a then -h else 0) +
             (if root (b - a) then v.2 (b - a) else 0)))
        let line := fun v w : V => ∃ r : k, r ≠ 0 ∧ v = r • w
        let critical := fun v : V =>
          (∃ w : W, (∀ p ∈ w, root p.1) ∧ line v (act w (E (-θ)))) ∧
          ψ v = 0 ∧ α * v.2 (-ρ) + δ * v.2 (e 1) = 0 ∧
          (∀ b : L, (root b →
            ψ (if flip b = b then d v b else d v b + d v (flip b)) = 0)) ∧
          (∀ h : Fin 6 → k, (h 2 = h 4 → h 3 = h 5 →
            ψ (0,fun b => v.2 b * ∑ i, ((B b (e i) + B (e i) b : ℤ) : k) * h i) = 0))
        let big := fun x y z : k =>
          E (-θ) + x • S + y • B₀ + z • H + y ^ 2 • U +
            (x * z + y ^ 3) • A + (y * z) • P + z ^ 2 • T
        let cubic := fun u v : k =>
          u ^ 3 • S + (u ^ 2 * v) • U + (u * v ^ 2) • P + v ^ 3 • T
        let con := fun v : V => ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ line v (cubic x y)
        let lin := fun v : V => ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ v = x • S + y • D
        let cover := fun x y : k => (x ^ 3, x * y, y ^ 3)
        (∀ v : V,
          (critical v ∧ v.2 (-θ) ≠ 0 ↔
            ∃ x y z : k, δ * (x * z + y ^ 3) = 0 ∧ line v (big x y z)) ∧
          (critical v ∧ v.2 (-θ) = 0 ↔
            if j = 1 then con v ∨ lin v else
              (∃ x y : k, line v (cubic 1 x + y • A)) ∨
              (∃ z : k, line v (A + z • T)) ∨ line v T) ∧
          (con v ∧ lin v ↔ line v S)) ∧
        (∀ x y z : k, (x * z + y ^ 3 = 0 ↔ ∃ u v : k, cover u v = (x,y,z))) ∧
        (∀ x y u v : k, (cover x y = cover u v ↔
          ∃ r : k, r ^ 3 = 1 ∧ u = r * x ∧ v = r ^ 2 * y)) ∧
        let deg := fun i : ℕ => if j = 1 then (i + 1) / 2 else i
        let rank := fun (i : ℕ) (n : ℤ) => if n = 2 * (deg i : ℤ) then 1 else (0 : ℕ)
        ∀ b r : ℕ → ℤ → ℕ,
          (∀ n, b 0 n = 0) →
          (∀ i : ℕ, (i < 4 → ∀ n : ℤ, r i n ≤ b i n ∧ r i n ≤ rank i (n + 1) ∧
            b (i + 1) n + r i (n - 1) + r i n = b i n + rank i n)) →
          ∀ n : ℤ, b 4 n =
            if n = 0 ∨ n = 4 then 1
            else if n = 2 then (if j = 1 then 2 else 1)
            else if 2 ≤ j ∧ n = 6 then 1 else 0) := by
  classical
  intro k _ _ _ j α hj hα δ L V W e θ ρ flip B root ψ step move act a hact ha
  subst act
  subst a
  exact ⟨CriticalE6.pClassify (k := k) CriticalE6.lin_shape
    (fun l s b r u a p t q => CriticalE6.lin_of_shape l s b r u a p t q) j α hα, CriticalE6.pureEnd k j hj⟩
