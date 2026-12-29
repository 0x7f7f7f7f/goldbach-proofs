import Mathlib
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Orbit

theorem Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p],
      (p = 2 ∨ p = 5) →
      let r := if p = 2 then 2 else 8
      let n := if p = 2 then 6 else 120
      let h := p + 1
      let I := Fin n
      let J := Fin r ⊕ (Bool × I)
      let V := Fin r → ℤ
      let len := fun i : Fin r => if p = 2 ∧ i.val = 1 then (3 : ℤ) else 1
      let edge := fun i j : Fin r =>
        (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)
      let B := fun x y : V =>
        (∑ i, len i * x i * y i) -
        (∑ i : Fin r, ∑ j : Fin r, if edge i j then len j * x i * y j else 0)
      let ht := fun x : V => ∑ i, x i
      ∀ a : I → V, Function.Injective a →
        (∀ v : V, (v ∈ Set.range a ↔
          (∀ i, 0 ≤ v i) ∧ (B v v = 1 ∨ (p = 2 ∧ B v v = 3)))) →
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let isRoot := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let e := fun i : Fin r => fun j : Fin r => if i = j then (1 : ℤ) else 0
        let step : I → Matrix J J (MvPolynomial I k) := fun i =>
          let u := a i
          let t := (MvPolynomial.X i : MvPolynomial I k)
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : MvPolynomial I k) else 0) +
            match j with
            | Sum.inl q =>
                let z := (B u (e q) + B (e q) u) / len q
                if root l = u then -(z : MvPolynomial I k) * t else 0
            | Sum.inr _ =>
                if v = -u then
                  (match l with
                  | Sum.inl q =>
                      let z := u q * len q / B u u
                      (-(z : MvPolynomial I k) * t)
                  | Sum.inr _ => if root l = u then t ^ 2 else 0)
                else
                  let b := ((Finset.range 3).filter (fun j =>
                    isRoot (v - (j + 1) • u))).card
                  let sign : MvPolynomial I k := if B u v % 2 = 0 then 1 else -1
                  ∑ d ∈ Finset.Icc (1 : ℕ) 3,
                    if root l = v + d • u then sign * (Nat.choose (b + d) d : MvPolynomial I k) * t ^ d
                    else 0
        let A : Matrix J J (MvPolynomial I k) := (List.ofFn step).prod
        let φ := fun j : J => ∑ l : J,
          if ht (root l) = 1 then A l j - (if l = j then 1 else 0) else 0
        let ev := fun {U W : Type} (f : W → MvPolynomial U k) (x : U → k) =>
          fun i => MvPolynomial.eval x (f i)
        let w := fun i : I => (ht (a i)).toNat
        ∃ (q : I) (C D : I → MvPolynomial I k)
          (E : J → MvPolynomial I k) (R : I → MvPolynomial J k),
          w q = h ∧
          (∀ x : I → k,
            ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
            ev φ x = ev E (fun i => if i = q then (ev C x i) ^ p else ev C x i)) ∧
          (∀ (s : k) (x : I → k),
            ev C (fun i => s ^ w i * x i) = (fun i => s ^ w i * ev C x i) ∧
            ev E (fun i => s ^ (if i = q then p * h else w i) * x i) =
              (fun j => s ^ (1 - ht (root j)).toNat * ev E x j)) ∧
          ∀ (S : Type) [CommRing S] [Algebra k S],
            let evalS := fun (x : I → S) => MvPolynomial.eval₂Hom (algebraMap k S) x
            let κ := fun z : S => fun i : I => evalS (fun j => if j = q then z else 0) (D i)
            let g := fun x : I → S => Matrix.of fun i j : J => evalS x (A i j)
            (∀ x : I → S, ((∀ j : J, evalS x (φ j) = 0) ↔
              ∃! z : S, z ^ p = 0 ∧ κ z = x)) ∧
            (∀ z t : S, z ^ p = 0 → t ^ p = 0 → g (κ (z + t)) = g (κ z) * g (κ t))) := by
  intro k _ _ p _ hp r n h I J V len edge B ht a ha hr root isRoot e step A φ ev w
  have hB : B = ECO.B (r := r) p := by
    funext x y
    dsimp only [B,ECO.B]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : edge i j
    · rw [ite_eq_left he, ite_eq_left (show ECO.edge i j from he)]
      rfl
    · rw [ite_eq_right he, ite_eq_right (show ¬ ECO.edge i j from he)]
  rw [hB] at hr
  have hg : ECO.Good p a := ⟨ha,hr⟩
  have hstep : step = fun i => ECO.step a p i (MvPolynomial.X i : MvPolynomial I k) := by
    dsimp only [step]
    rw [hB]
    funext i
    apply Matrix.ext
    intro l j
    cases j <;> cases l <;> dsimp only [ECO.step, Matrix.of_apply, ECO.isRoot, isRoot, root, ECO.root,
      ECO.len,len,e,ECO.e] <;> congr!
    all_goals
      exact (fun (P : ℕ → Prop) (u v : DecidablePred P) =>
        congrArg (fun d => @Finset.filter ℕ P d) (Subsingleton.elim u v)) _ _ _
  have hA : A = ECO.mat a p k := by
    dsimp only [A]
    rw [hstep]
    rfl
  have hφ : φ = ECO.pol a p k := by
    dsimp only [φ]
    rw [hA]
    rfl
  obtain ⟨q,C,D,E,R,hq,hx,hs,hker,hadd⟩ := ECO.orbit (k := k) hp hg
  refine ⟨q,C,D,E,R,hq,?_,hs,?_⟩
  · rw [hφ]
    exact hx
  intro S _ _ evalS κ g
  constructor
  · rw [hφ]
    exact hker S
  have hm (x : I → S) : g x = ECO.word a p x := by
    dsimp only [g]
    rw [hA]
    exact ECO.evA_mat (k := k) a p x
  intro z t hz ht'
  rw [hm,hm,hm]
  exact hadd S z t hz ht'
