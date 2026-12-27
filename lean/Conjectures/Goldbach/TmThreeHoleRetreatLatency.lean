import Mathlib

theorem Conjectures.Goldbach.TmThreeHoleRetreatLatency : (by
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
    let holes := fun (n a b c : ℤ) (i : ℤ) =>
      decide (0 ≤ i ∧ i ≤ n ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c)
    let block := fun (l r g : ℤ) (i : ℤ) =>
      decide (l ≤ i ∧ i ≤ r ∧ i ≠ g)
    ∀ (k : ℕ) (M : Table k) (start : Fin k) (n d : ℕ), 12 ≤ n →
      ∀ (r s : ℤ), (n : ℤ) - (d : ℤ) ≤ r → (n : ℤ) - (d : ℤ) ≤ s →
      ∀ (f g : Fin k) (t u : ℕ),
        let x : Cfg k := (start, (n : ℤ) + 4, holes n 3 5 8)
        let y : Cfg k := (start, (n : ℤ) + 4, holes n 2 5 8)
        let l := r - (n : ℤ) + 1
        let m := s - (n : ℤ) - 1
        let X : Cfg k := (f, l, block l r (l + 4))
        let Y : Cfg k := (g, m, block m s (s - 3))
        run M x t = some X → run M y u = some Y →
        step M X = none → step M Y = none →
        3 * n ≤ max t u + d + 9
  )) := by
  classical
  intro Tape Cfg Table step run holes block k M start n d hn r s hr hs f g t u
  intro x y l m X Y hx hy stopX stopY
  let R : Cfg k → ℕ → Option (Cfg k) := @run k M
  let S : Cfg k → Option (Cfg k) := @step k M
  change R x t = some X at hx
  change R y u = some Y at hy
  change S X = none at stopX
  change S Y = none at stopY
  have zero (z : Cfg k) : R z 0 = some z := rfl
  have last (z : Cfg k) (j : ℕ) : R z (j+1) = (R z j).bind S := rfl
  have first (z : Cfg k) (j : ℕ) :
      R z (j+1) = (S z).bind (fun v => R v j) := by
    induction j with
    | zero => rw [last, zero]; cases he : S z <;> simp [he, zero]
    | succ j ih =>
      rw [last z (j+1), ih]
      cases S z with
      | none => rfl
      | some v => exact (last v j).symm
  have walk (j : ℕ) (z w : Cfg k) (hz : R z j = some w) :
      z.2.1 - w.2.1 ≤ (j : ℤ) ∧
      ∀ i : ℤ, z.2.2 i ≠ w.2.2 i → 2*i - z.2.1 - w.2.1 ≤ (j : ℤ) := by
    induction j generalizing z with
    | zero =>
      rw [zero, Option.some.injEq] at hz
      subst z
      exact ⟨by simp, fun i h => (h rfl).elim⟩
    | succ j ih =>
      rw [first] at hz
      change ((M z.1 (z.2.2 z.2.1)).map (fun (bit, right, st) =>
          (st, z.2.1 + (if right then (1 : ℤ) else -1),
           fun i : ℤ => if i = z.2.1 then bit else z.2.2 i))).bind
          (fun v => R v j) = some w at hz
      cases hM : M z.1 (z.2.2 z.2.1) with
      | none => rw [hM] at hz; contradiction
      | some v =>
        obtain ⟨bit, right, st⟩ := v
        rw [hM] at hz
        let z' : Cfg k := (st, z.2.1 + (if right then (1 : ℤ) else -1),
           fun i : ℤ => if i = z.2.1 then bit else z.2.2 i)
        change R z' j = some w at hz
        obtain ⟨h1,h2⟩ := ih z' hz
        have hmove : z.2.1 - 1 ≤ z'.2.1 ∧ z'.2.1 ≤ z.2.1 + 1 := by
          dsimp only [z']; split <;> omega
        refine ⟨by omega, ?_⟩
        intro i hi
        by_cases he : i = z.2.1
        · omega
        · have hi' : z'.2.2 i ≠ w.2.2 i := by simpa only [z', ite_eq_right he] using hi
          have := h2 i hi'
          omega
  by_cases small : max r s ≤ 6
  · have hv := (walk u y Y hy).1
    change (n : ℤ)+4-m ≤ (u : ℤ) at hv
    dsimp only [m] at hv
    omega
  have far : ∃ i : ℤ, 3 < i ∧ (n : ℤ) - d - 3 ≤ i ∧
      l ≤ i - n + 4 ∧ m ≤ i - n + 4 ∧ X.2.2 i ≠ Y.2.2 i := by
    dsimp only [X,Y,l,m,block]
    rcases lt_trichotomy r s with h | h | h
    · refine ⟨s, by omega, by omega, by omega, by omega, ?_⟩
      simp only [ne_eq, decide_eq_decide]
      omega
    · refine ⟨r-3, by omega, by omega, by omega, by omega, ?_⟩
      simp only [ne_eq, decide_eq_decide]
      omega
    · refine ⟨r, by omega, by omega, by omega, by omega, ?_⟩
      simp only [ne_eq, decide_eq_decide]
      omega
  obtain ⟨i,hi,hir,hil,him,diff⟩ := far
  have sync : ∀ (j a : ℕ) (p : Fin k) (h : ℤ) (w v : Tape),
      (∀ c : ℤ, 3 < c → w c = v c) →
      R (p,h,w) j = some X → R (p,h,v) a = some Y →
      h + 2*i - 6 - l ≤ (j : ℤ) ∨ h + 2*i - 6 - m ≤ (a : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a p h w v same hX hY
      by_cases low : h ≤ 3
      · by_cases changed : w i ≠ X.2.2 i
        · have H := (walk j (p,h,w) X hX).2 i changed
          change 2*i-h-l ≤ (j : ℤ) at H
          left
          omega
        · have changed' : v i ≠ Y.2.2 i := by
            intro he
            exact diff (((not_ne_iff.mp changed).symm.trans (same i hi)).trans he)
          have H := (walk a (p,h,v) Y hY).2 i changed'
          change 2*i-h-m ≤ (a : ℤ) at H
          right
          omega
      have read := same h (by omega)
      cases he : M p (w h) with
      | none =>
        have sw : S (p,h,w) = none := by simp only [S, step, he, Option.map_none]
        have sv : S (p,h,v) = none := by simp only [S, step, ← read, he, Option.map_none]
        cases j with
        | succ j => rw [first, sw] at hX; contradiction
        | zero =>
          cases a with
          | succ a => rw [first, sv] at hY; contradiction
          | zero =>
            rw [zero, Option.some.injEq] at hX hY
            apply False.elim
            apply diff
            rw [← hX, ← hY]
            exact same i hi
      | some z =>
        obtain ⟨bit, right, p'⟩ := z
        let h' := h + (if right then (1 : ℤ) else -1)
        let upd := fun (w : Tape) (c : ℤ) => if c = h then bit else w c
        have sw : S (p,h,w) = some (p', h', upd w) := by
          simp only [S, step, he]
          rfl
        have sv : S (p,h,v) = some (p', h', upd v) := by
          simp only [S, step, ← read, he]
          rfl
        cases j with
        | zero =>
          rw [zero, Option.some.injEq] at hX
          rw [hX, stopX] at sw
          contradiction
        | succ j =>
          cases a with
          | zero =>
            rw [zero, Option.some.injEq] at hY
            rw [hY, stopY] at sv
            contradiction
          | succ a =>
            rw [first, sw] at hX
            rw [first, sv] at hY
            have same' : ∀ c : ℤ, 3 < c → upd w c = upd v c := by
              intro c hc
              simp only [upd, same c hc]
            have H := ih j (Nat.lt_succ_self j) a p' h' (upd w) (upd v) same' hX hY
            have hmove : h - 1 ≤ h' := by dsimp only [h']; split <;> omega
            omega
  have same : ∀ c : ℤ, 3 < c → holes n 3 5 8 c = holes n 2 5 8 c := by
    intro c hc
    simp only [holes, decide_eq_decide]
    omega
  have H := sync t u start ((n : ℤ) + 4) (holes n 3 5 8) (holes n 2 5 8) same hx hy
  omega
