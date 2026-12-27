import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.TmFourCellThreeWayDispatch : (by
  classical
  exact (
    let Tape := ℤ → Bool
    let Cfg := fun k : ℕ => Fin k × ℤ × Tape
    let Table := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let step := fun {k : ℕ} (M : Table k) (z : Cfg k) =>
      let h := z.2.1
      let w := z.2.2
      (M z.1 (w h)).map fun (bit, right, nextState) =>
        (nextState, h + (if right then (1 : ℤ) else -1),
          fun i : ℤ => if i = h then bit else w i)
    let run := fun {k : ℕ} (M : Table k) (z : Cfg k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Cfg k)) (some z)
        (fun _ r => r.bind (step M)) t
    let word := fun (a b c d : Bool) (i : ℤ) =>
      if i = -2 then a else if i = -1 then b else if i = 0 then c else if i = 1 then d else false
    let pass := fun (M : Table 9) (w v : Tape) (e : Fin 9) (h : ℤ) =>
      ∃ t : ℕ, 0 < t ∧ run M (0, 0, w) t = some (e, h, v) ∧
        ∀ j : ℕ, j < t → ∀ z : Cfg 9, run M (0, 0, w) j = some z →
          z.1.val < 6 ∧ -2 ≤ z.2.1 ∧ z.2.1 ≤ 1
    ∃ M : Table 9,
      (∀ x : Bool, pass M (word false false false x) (word false false false x) 6 1) ∧
      pass M (word true true false false) (word true true true false) 7 (-1) ∧
      pass M (word true false false false) (word true false true true) 8 (-1)
  )) := by
  intro Tape Cfg Table step run word pass
  let M : Table 9 := fun q a =>
    match q.val, a with
    | 0, false => some (true, false, 1)
    | 0, true => some (false, true, 6)
    | 1, false => some (false, false, 3)
    | 1, true => some (true, true, 2)
    | 2, false => some (true, false, 5)
    | 2, true => some (true, false, 7)
    | 3, false => some (false, true, 4)
    | 3, true => some (true, true, 5)
    | 4, false => some (false, true, 0)
    | 4, true => some (true, true, 2)
    | 5, false => some (false, true, 4)
    | 5, true => some (true, false, 8)
    | _, _ => none
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x
    refine ⟨5, by decide, ?_, ?_⟩
    · change some ((6 : Fin 9), (1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then false else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then false else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word false false false x) i)) i)) i)) i)) i)) = some _
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      dsimp only [word]
      split_ifs <;> first | rfl | omega
    · intro j hj z hz
      interval_cases j
      · change some ((0 : Fin 9), (0 : ℤ), word false false false x) = some z at hz
        cases hz
        norm_num
      · change some ((1 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else (word false false false x) i)) = some z at hz
        cases hz
        norm_num
      · change some ((3 : Fin 9), (-2 : ℤ), (fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word false false false x) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((4 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (-2 : ℤ) then false else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word false false false x) i)) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((0 : Fin 9), (0 : ℤ), (fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then false else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word false false false x) i)) i)) i)) i)) = some z at hz
        cases hz
        norm_num
  · refine ⟨3, by decide, ?_, ?_⟩
    · change some ((7 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then true else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true true false false) i)) i)) i)) = some _
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      dsimp only [word]
      split_ifs <;> first | rfl | omega
    · intro j hj z hz
      interval_cases j
      · change some ((0 : Fin 9), (0 : ℤ), word true true false false) = some z at hz
        cases hz
        norm_num
      · change some ((1 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else (word true true false false) i)) = some z at hz
        cases hz
        norm_num
      · change some ((2 : Fin 9), (0 : ℤ), (fun i : ℤ => if i = (-1 : ℤ) then true else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true true false false) i)) i)) = some z at hz
        cases hz
        norm_num
  · refine ⟨7, by decide, ?_, ?_⟩
    · change some ((8 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else ((fun i : ℤ => if i = (1 : ℤ) then true else ((fun i : ℤ => if i = (0 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) i)) i)) i)) i)) i)) = some _
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      dsimp only [word]
      split_ifs <;> first | rfl | omega
    · intro j hj z hz
      interval_cases j
      · change some ((0 : Fin 9), (0 : ℤ), word true false false false) = some z at hz
        cases hz
        norm_num
      · change some ((1 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) = some z at hz
        cases hz
        norm_num
      · change some ((3 : Fin 9), (-2 : ℤ), (fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((5 : Fin 9), (-1 : ℤ), (fun i : ℤ => if i = (-2 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((4 : Fin 9), (0 : ℤ), (fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((2 : Fin 9), (1 : ℤ), (fun i : ℤ => if i = (0 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) i)) i)) i)) = some z at hz
        cases hz
        norm_num
      · change some ((5 : Fin 9), (0 : ℤ), (fun i : ℤ => if i = (1 : ℤ) then true else ((fun i : ℤ => if i = (0 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (-2 : ℤ) then true else ((fun i : ℤ => if i = (-1 : ℤ) then false else ((fun i : ℤ => if i = (0 : ℤ) then true else (word true false false false) i)) i)) i)) i)) i)) i)) = some z at hz
        cases hz
        norm_num
