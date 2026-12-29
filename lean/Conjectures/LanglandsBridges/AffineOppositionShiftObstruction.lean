import Mathlib
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Finish

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.AffineOppositionShiftObstruction : (by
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
        let step := fun {F : Type} [Field F] => fun d : Bool × I × F =>
          let u := if d.1 then a d.2.1 else -(a d.2.1)
          let t := d.2.2
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : F) else 0) +
            match j with
            | Sum.inl q =>
                let z := (B u (e q) + B (e q) u) / len q
                if root l = u then -(z : F) * t else 0
            | Sum.inr _ =>
                if v = -u then
                  (match l with
                  | Sum.inl q =>
                      let z := u q * len q / B u u
                      (-(z : F) * t)
                  | Sum.inr _ => if root l = u then t ^ 2 else 0)
                else
                  let b := ((Finset.range 3).filter (fun j =>
                    isRoot (v - (j + 1) • u))).card
                  let sign : F := if B u v % 2 = 0 then 1 else -1
                  ∑ d ∈ Finset.Icc (1 : ℕ) 3,
                    if root l = v + d • u then sign * (Nat.choose (b + d) d : F) * t ^ d
                    else 0
        let act := fun {F : Type} [Field F] (y : J → F) (g : List (Bool × I × F)) =>
          fun j : J => ∑ l : J, y l * ((g.map step).prod l j)
        let K := LaurentSeries k
        let D := PowerSeries k
        let ι := algebraMap D K
        let C := AlgebraicClosure K
        let χ := fun {F : Type} [Field F] (j : J) =>
          if ht (root j) = 1 then (1 : F) else 0
        let H : ℤ := ((p * h : ℕ) : ℤ)
        let grade := fun (j : J) (m : ℤ) => m * H - ht (root j)
        let br := fun i j l : J =>
          let u := root i
          let v := root j
          match i, j with
          | Sum.inl _, Sum.inl _ => (0 : ℤ)
          | Sum.inl q, Sum.inr _ =>
              if l = j then (B v (e q) + B (e q) v) / len q else 0
          | Sum.inr _, Sum.inl q =>
              if l = i then -((B u (e q) + B (e q) u) / len q) else 0
          | Sum.inr _, Sum.inr _ =>
              if v = -u then
                match l with
                | Sum.inl q => -(u q * len q / B u u)
                | Sum.inr _ => 0
              else if root l = u + v then
                let b := ((Finset.range 3).filter (fun j =>
                  isRoot (v - (j + 1) • u))).card
                (if B u v % 2 = 0 then 1 else -1) * ((b : ℤ) + 1)
              else 0
        let kills := fun (f : J → ℤ → k) =>
          ∀ (i j : J) (m n : ℤ), 1 ≤ grade i m → 1 ≤ grade j n →
            ∑ l : J, (br i j l : k) * f l (m + n) = 0
        let pair := fun (A : J → K) (j : J) (m : ℤ) =>
          HahnSeries.coeff (A j) (-m)
        ∀ A : J → D, (∀ j, PowerSeries.coeff 0 (A j) = (χ j : k)) →
          (∃ g : List (Bool × I × C), ∀ j : J,
            algebraMap K C (ι (A j)) = act (fun i => (χ i : C)) g j) →
          (∀ j : J, ht (root j) = 1 - H → PowerSeries.coeff 1 (A j) ≠ 0) →
          let y := fun j : J => ι (A j)
          let opp : J → J := Sum.elim Sum.inl (fun d => Sum.inr (Bool.not d.1, d.2))
          let f := fun j m => if grade j m = 1 then pair y (opp j) (-m) else 0
          (∀ j m, -1 ≤ grade j m → (pair y j m ≠ 0 ↔ grade j m = -1)) ∧
          (∀ j m, 1 ≤ grade j m → (f j m ≠ 0 ↔ grade j m = 1)) ∧
          kills f ∧
          ∀ (g : List (Bool × I × K)) (c : K), c ≠ 0 →
            ¬ ∀ j m, 1 ≤ grade j m →
              (pair (fun i => c * act y g i) j m ≠ 0 ↔ grade j m = 1)) := by
  classical
  intro k _ _ p _ hp r n h I J V len edge B ht a ha hr
  have hcase : Shift.Cases p r n := by
    unfold Shift.Cases r n
    rcases hp with e | e <;> simp [e]
  have hB : B = ECO.B (r := r) p := by
    funext x y
    dsimp only [B,ECO.B]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : edge i j
    · rw [ite_eq_left he,ite_eq_left (show ECO.edge i j from he)]
      rfl
    · rw [ite_eq_right he,ite_eq_right (show ¬ ECO.edge i j from he)]
  rw [hB] at hr
  have hg : ECO.Good p a := ⟨ha,hr⟩
  intro root isRoot e step act K D ι C χ H grade br kills pair A A0 _orbit Atop y opp f
  have hH : 0 < H := by
    dsimp only [H,h]
    rcases hp with h | h <;> simp [h]
  have hl (j : J) : 1 - H ≤ ht (root j) :=
    Shift.lower_height hg hH (Shift.bound hcase hg) j
  have hn (j : J) : ht (root (opp j)) = -ht (root j) := by
    have ho : opp j = Shift.flip j := by
      rcases j with q | ⟨s,i⟩ <;> rfl
    rw [ho]
    exact (congrArg ECO.ht (Shift.flip_root a j)).trans (ECO.ht_neg _)
  have hu (j : J) : ht (root j) < H := by
    have h := hl (opp j)
    rw [hn] at h
    omega
  have hpair (j : J) (m : ℤ) (hm : -1 ≤ grade j m) :
      pair y j m ≠ 0 ↔ grade j m = -1 :=
    Shift.residue hH (hl j) (hu j) (A j) (A0 j) (Atop j) m hm
  refine ⟨hpair,?_,?_,?_⟩
  · intro j m _
    by_cases he : grade j m = 1
    · have ho : grade (opp j) (-m) = -1 := by
        dsimp only [grade] at he ⊢
        rw [hn,neg_mul]
        omega
      dsimp only [f]
      rw [ite_eq_left he]
      exact iff_of_true ((hpair _ _ ho.ge).mpr ho) he
    · simp [f,he]
  · intro i j m u hm hu'
    apply Finset.sum_eq_zero
    intro l _
    by_cases hb : br i j l = 0
    · simp [hb]
    have hl' : root l = root i + root j := by
      cases i with
      | inl q =>
        cases j with
        | inl t => exact (hb (by simp [br])).elim
        | inr j =>
          by_cases he : l = Sum.inr j
          · rw [he,show root (.inl q) = 0 from rfl,zero_add]
          · exact (hb (by simp only [br,ite_eq_right he])).elim
      | inr i =>
        cases j with
        | inl q =>
          by_cases he : l = Sum.inr i
          · rw [he,show root (.inl q) = 0 from rfl,add_zero]
          · exact (hb (by simp only [br,ite_eq_right he])).elim
        | inr j =>
          by_cases he : root (.inr j) = -root (.inr i)
          · cases l with
            | inl q => rw [he,add_neg_cancel]; rfl
            | inr l => exact (hb (by simp only [br,ite_eq_left he])).elim
          by_contra hn'
          exact hb (by simp only [br,ite_eq_right he,ite_eq_right hn'])
    have he : grade l (m+u) = grade i m + grade j u := by
      dsimp only [grade]
      rw [hl',show ht (root i + root j) = ht (root i) + ht (root j) from ECO.ht_add _ _]
      ring
    have hne : grade l (m+u) ≠ 1 := by omega
    simp only [f,ite_eq_right hne,mul_zero]
  · intro g c hc hz
    have hy := Shift.generic_of_pair (fun j => ht (root j)) H 1 hH y hpair
    obtain ⟨d,hd,hz'⟩ := Shift.shift_degree (fun j => ht (root j)) H hH (act y g) c hc hz
    have hstep : (step (F := K)) = Shift.signed a p := by
      dsimp only [step]
      rw [hB]
      funext u
      apply Matrix.ext
      intro l j
      cases j <;> cases l <;> dsimp only [Shift.signed,Matrix.of_apply,ECO.isRoot,isRoot,
        ECO.root,root,ECO.len,len,e,ECO.e] <;> congr!
      all_goals
        exact (fun (P : ℕ → Prop) (u v : DecidablePred P) =>
          congrArg (fun d => @Finset.filter ℕ P d) (Subsingleton.elim u v)) _ _ _
    dsimp only [act] at hz'
    rw [hstep] at hz'
    exact Shift.finish hcase hg y hy g d hd hz'
