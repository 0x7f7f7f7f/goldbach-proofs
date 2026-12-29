import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Classification
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Cone

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.ContactMovingCriticalCone : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (eight : Bool) (j r : k), j ≠ 0 →
      let l : Fin 8 := if eight then 7 else 3
      let e := fun (i h : Fin 8) => if h = i then (1 : ℤ) else 0
      let D := fun (a b : Fin 8 → ℤ) =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let root := fun (a : Fin 8 → ℤ) => D a a = 1 ∧ (eight = true ∨ a 7 = 0)
      let θ : Fin 8 → ℤ :=
        if eight then ![6,3,4,2,5,4,3,2] else ![4,2,3,2,3,2,1,0]
      let η : Fin 8 → ℤ :=
        if eight then ![4,2,3,2,3,2,1,0] else ![2,1,1,0,2,2,1,0]
      let δ : Fin 8 → ℤ := ![2,1,1,0,1,0,0,0]
      let γ := if eight then ![2,1,1,0,2,2,1,0] else δ
      let A := e l
      let u := A + (if eight then ![1,0,1,0,1,1,1,0] else ![1,0,1,0,1,0,0,0])
      let v := A + (if eight then ![1,1,0,0,1,1,1,0] else ![1,1,1,0,0,0,0,0])
      let V := (Fin 8 → k) × ((Fin 8 → ℤ) → k)
      let E := fun (a : Fin 8 → ℤ) => ((0, fun b => if b = a then 1 else 0) : V)
      let H : V := (fun i => (θ i : k), 0)
      let step := fun (y : V) (p : (Fin 8 → ℤ) × k) =>
        let a := p.1
        let z := p.2
        let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : k) * y.1 i
        ((fun i : Fin 8 => y.1 i + z * y.2 (-a) * (a i : k)),
         fun b : Fin 8 → ℤ =>
           if root b then y.2 b + (if b = a then z ^ 2 * y.2 (-a) + z * m else 0) +
             (if root (b - a) then z * y.2 (b - a) else 0)
           else 0)
      let read := fun (y : V) =>
        ∑ h : Fin 8, if h = l ∨ (eight = false ∧ h = 7) then 0 else y.2 (e h)
      let jet := fun (y : V) => j * y.2 (-γ) + (if eight then r * y.2 (-δ) else 0)
      let W := List ((Fin 8 → ℤ) × k)
      let ok := fun (w : W) => ∀ p ∈ w, root p.1
      let act := fun (w : W) (y : V) => w.foldl step y
      let flag := fun (w : W) => act w (E (-θ))
      let tang := fun (w : W) =>
        ∀ b, root b → b l = -1 → read (act w (E b)) = 0
      let integral := fun (w : W) (c : k) =>
        tang w ∧ read (flag w) = 0 ∧ jet (flag w) + c * read (act w H) = 0
      let moving := fun (w : W) =>
        read (flag w) = 0 ∧ tang w ∧ read (act w H) = 0 ∧ jet (flag w) = 0
      let cone := fun (p q x b a : k) =>
        p ^ 2 • E (-θ) + b • E (A - θ) + (x * p) • (E (u - θ) + E (v - θ)) +
          (p * q) • H + x ^ 2 • E (-η) + a • E A + (x * q) • (E u + E v) +
          q ^ 2 • E θ
      (∀ w, ok w → (∀ c : k,
        (integral w c ∧ read (act w H) = 0) ↔ moving w)) ∧
      (∀ y : V, (∃ w, ok w ∧ moving w ∧ flag w = y) ↔
        (y ≠ 0 ∧ ∃ p q x b a : k, p * a + q * b = 0 ∧ y = cone p q x b a)) ∧
      (∀ y : V, (∃ w, ok w ∧ moving w ∧ flag w = y ∧ y.2 (-θ) = 0 ∧ y.2 θ = 0) ↔
        (y ≠ 0 ∧ ∃ b z a : k, y = b • E (A - θ) + z • E (-η) + a • E A))) := by
  classical
  intro k _ _ _ eight j r hj
  exact ⟨MovingContact.xIntegral_iff eight j r, MovingContact.xMain (k := k) MovingContact.extract eight j r hj,
    MovingContact.xSmall (k := k) MovingContact.extract eight j r hj⟩
