import Mathlib
import Conjectures.LanglandsBridges.D4ContactRadicalSplitting

theorem Conjectures.Cuts.Refute4aa44d6f4a9505f822e72ac3 : ¬ (by
  classical
  exact
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [CharP A 2],
      Function.Bijective (fun x : A => x ^ 2) →
      ∀ (i₀ j : A), IsUnit j →
      let S := DualNumber A
      let R := DualNumber S
      let jet := fun (x y : A) => (TrivSqZeroExt.inl x : S) + TrivSqZeroExt.inr y
      let i := jet i₀ j
      ∀ W : Fin 8 → Fin 4 → ℤ,
        W = ![![1,0,0,0], ![0,-1,0,0], ![0,1,0,0], ![-1,0,0,0],
              ![0,0,1,0], ![0,0,-1,0], ![0,0,0,1], ![0,0,0,-1]] →
      let G := Matrix (Fin 2) (Fin 2) S
      let D := Matrix (Fin 8) (Fin 8) S
      let X := fun (r : Fin 4 → ℤ) (z : S) =>
        Matrix.of fun (p q : Fin 8) =>
          if p = q then (1 : S) else if W p = W q + r then z else 0
      let E := fun (g : G) =>
        Matrix.of fun (p q : Fin 8) =>
          if p.val < 4 ∧ q.val < 4 ∧ p.val / 2 = q.val / 2 then
            g (if p.val % 2 = 0 then 0 else 1) (if q.val % 2 = 0 then 0 else 1)
          else if p = q then 1 else 0
      let U := fun (r : Fin 4 → ℤ) (u x : S) =>
        X (r + ![0,0,1,0]) u * X (r + ![0,0,0,1]) x *
        X (r - ![0,0,0,1]) x * X (r - ![0,0,1,0]) (i * u)
      let P := U ![1,0,0,0]
      let N := U ![0,-1,0,0]
      let Z := X ![1,-1,0,0]
      let V := Fin 5 → S
      let H := fun (v : V) (g : G) =>
        P (v 0) (v 1) * N (v 2) (v 3) * Z (v 4) * E g
      let Q := fun (u x : S) => x ^ 2 + i * u ^ 2
      let F : V → G → Matrix (Fin 2) (Fin 2) R := fun v g =>
        let T : G := !![v 4, Q (v 0) (v 1); Q (v 2) (v 3), v 4]
        Matrix.of fun (p q : Fin 2) =>
          (TrivSqZeroExt.inl (g p q) : DualNumber S) +
            (TrivSqZeroExt.inr ((T * g) p q) : R)
      let B := Matrix (Fin 2) (Fin 2) R
      let T := Fin 4 → A
      let J := fun (b : Bool) => if b then (!![0,1;1,0] : G) else 1
      let upper := fun (p : T) => (!![1,jet (p 2) (p 3);0,1] : G)
      let rad := fun (p : T) => ![jet (p 0) 0,jet (p 1) 0,0,0,0]
      let chart := fun b p => E (J b) * H (rad p) (upper p)
      let coord := fun (p : T) =>
        (TrivSqZeroExt.inl (jet (p 2) (p 3)) : R) +
          TrivSqZeroExt.inr (Q (jet (p 0) 0) (jet (p 1) 0))
      let liftB : Bool → T → B := fun b p => F 0 (J b) * (!![1,coord p;0,1] : B)
      let wt : Fin 8 → ℤ := ![1,1,-1,-1,0,0,0,0]
      let amb := fun (M M' : D) =>
        ∃ d : D, M' = M * d ∧ ∀ a b : Fin 8,
          (wt b < wt a → TrivSqZeroExt.fst (d a b) = 0) ∧
          (wt b + 2 = wt a → d a b = 0)
      let rel := fun (M M' : B) => ∃ d : B, M' = M * d ∧ d 0 1 = 0
      (∀ (y z : A),
        (z ^ 2 + i₀ * y ^ 2 = 0 ∧ j * y ^ 2 = 0) ↔ y = 0 ∧ z = 0) ∧
      Function.Bijective coord ∧
      (∀ b p, liftB b p = F 0 (J b) * F (rad p) (upper p) ∧
        (liftB b p).det = 1 ∧
        ¬ (∀ a, TrivSqZeroExt.fst (TrivSqZeroExt.fst (liftB b p a 1)) = 0)) ∧
      (∀ b p q, amb (chart b p) (chart b q) ↔ p = q) ∧
      (∀ (v : V) (g : G), g.det = 1 →
        (∃ b p, amb (chart b p) (H v g)) ∧
        (∀ b p b' q, amb (chart b p) (H v g * chart b' q) ↔
                      rel (liftB b p) (F v g * liftB b' q))) ∧
      (∀ M : B, M.det = 1 → ∃ b p, rel (liftB b p) M)) := by
  intro claim
  have sq : Function.Bijective (fun x : ZMod 2 => x ^ 2) := by
    rw [show (fun x : ZMod 2 => x ^ 2) = id from funext (fun x => ZMod.pow_card x)]
    exact Function.bijective_id
  let S := DualNumber (ZMod 2)
  let p : Fin 4 → ZMod 2 := 0
  let q : Fin 4 → ZMod 2 := ![0,0,1,0]
  let jet := fun (x y : ZMod 2) => (TrivSqZeroExt.inl x : S) + TrivSqZeroExt.inr y
  let upper := fun t : Fin 4 → ZMod 2 =>
    (!![1, jet (t 2) (t 3); 0, 1] : Matrix (Fin 2) (Fin 2) S)
  have hp : upper p = 1 := by
    simp [upper, p, jet, Matrix.one_fin_two]
  -- The first two coordinates coincide, so all factors before E are common.
  have factor (l r : Matrix (Fin 8) (Fin 8) S) :
      l * (r * D44.E (upper q)) = l * (r * D44.E (upper p)) * D44.E (upper q) := by
    rw [hp, D44.eone44, mul_one, mul_assoc]
  -- Each two by two block of E acts inside a single weight space.
  let wt : Fin 8 → ℤ := ![1,1,-1,-1,0,0,0,0]
  have same : ∀ a b : Fin 8, a.val < 4 ∧ b.val < 4 ∧ a.val / 2 = b.val / 2 →
      wt a = wt b := by
    unfold wt
    decide
  have vanish (a b : Fin 8) (h : wt b < wt a) : D44.E (upper q) a b = 0 := by
    have hn : a ≠ b := fun e => (ne_of_gt h) (congrArg wt e)
    exact (ite_eq_right (fun e => (ne_of_gt h) (same a b e))).trans (ite_eq_right hn)
  have unique := (claim (ZMod 2) sq 0 1 isUnit_one D44.W rfl).2.2.2.1 false p q
  have hpq : p = q := by
    apply unique.mp
    refine ⟨D44.E (upper q), factor _ _, ?_⟩
    intro a b
    change (wt b < wt a → TrivSqZeroExt.fst (D44.E (upper q) a b) = 0) ∧
      (wt b + 2 = wt a → D44.E (upper q) a b = 0)
    exact ⟨fun h => by simp only [vanish a b h, TrivSqZeroExt.fst_zero],
      fun h => vanish a b (by omega)⟩
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (congrFun hpq 2)
