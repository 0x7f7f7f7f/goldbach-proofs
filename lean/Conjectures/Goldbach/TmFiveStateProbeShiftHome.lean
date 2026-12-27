import Mathlib

namespace Probe
abbrev Tape := ℤ → Bool
abbrev Cfg := Fin 6 × ℤ × Tape
abbrev Table := Fin 6 → Bool → Option (Bool × Bool × Fin 6)
def step (M : Table) (z : Cfg) : Option Cfg :=
  let h := z.2.1
  let w := z.2.2
  (M z.1 (w h)).map fun (bit, right, nextState) =>
    (nextState, h + (if right then (1 : ℤ) else -1),
      fun i : ℤ => if i = h then bit else w i)
def run (M : Table) (z : Cfg) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option Cfg) (some z)
    (fun _ r => r.bind (step M)) t
def Path (M : Table) (z w : Cfg) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M z t = some w ∧
    ∀ j : ℕ, j < t → ∀ x : Cfg, run M z j = some x → x.1.val < 5

theorem Path.trans {M : Table} {x y z : Cfg} (h : Path M x y) (g : Path M y z) :
    Path M x z := by
  obtain ⟨t,ht,hr,hfirst⟩ := h
  obtain ⟨u,hu,hs,hsecond⟩ := g
  have hadd (i : ℕ) : run M x (t+i) = run M y i := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      change (run M x (t+i)).bind (step M) = (run M y i).bind (step M)
      rw [ih]
  refine ⟨t+u, by omega, (hadd u).trans hs, ?_⟩
  intro j hj w hw
  by_cases hlt : j < t
  · exact hfirst j hlt w hw
  · apply hsecond (j-t) (by omega) w
    rw [← hadd, Nat.add_sub_of_le (by omega : t ≤ j)]
    exact hw

theorem Path.one {M : Table} {x y : Cfg} (hx : x.1.val < 5) (h : step M x = some y) :
    Path M x y := by
  refine ⟨1, by decide, h, ?_⟩
  intro j hj w hw
  have : j = 0 := by omega
  subst j
  change some x = some w at hw
  exact Option.some.inj hw ▸ hx

private theorem restore (w : Tape) (x : ℤ) (hx : w x = true) :
    (fun i : ℤ => if i = x then true else w i) = w := by
  funext i
  by_cases hi : i = x
  · subst i; simp [hx]
  · simp [hi]

theorem left {M : Table} {s : Fin 6} {x y : ℤ} {w : Tape}
    (h : M s true = some (true,false,s)) (hs : s.val < 5) (hxy : y < x)
    (hw : ∀ i, y < i → i ≤ x → w i = true) : Path M (s,x,w) (s,y,w) := by
  have a : Path M (s,x,w) (s,x-1,w) := by
    apply Path.one hs
    have e := hw x hxy le_rfl
    simp only [step, e, h, Option.map_some, Bool.false_eq_true, ↓reduceIte, restore w x e,
      sub_eq_add_neg]
  by_cases he : x-1 = y
  · rwa [he] at a
  · exact a.trans (left h hs (by omega : y < x-1) (fun i hi hi' => hw i hi (by omega)))
termination_by (x-y).toNat
decreasing_by omega

theorem right {M : Table} {s : Fin 6} {x y : ℤ} {w : Tape}
    (h : M s true = some (true,true,s)) (hs : s.val < 5) (hxy : x < y)
    (hw : ∀ i, x ≤ i → i < y → w i = true) : Path M (s,x,w) (s,y,w) := by
  have a : Path M (s,x,w) (s,x+1,w) := by
    apply Path.one hs
    have e := hw x le_rfl hxy
    simp only [step, e, h, Option.map_some, ↓reduceIte, restore w x e]
  by_cases he : x+1 = y
  · rwa [he] at a
  · exact a.trans (right h hs (by omega : x+1 < y) (fun i hi hi' => hw i (by omega) hi'))
termination_by (y-x).toNat
decreasing_by omega

def tm : Table := fun s b => match s.val, b with
  | 0, false => some (true,true,1)
  | 0, true => some (true,true,0)
  | 1, false => some (false,false,2)
  | 1, true => some (true,false,3)
  | 2, false => some (false,true,3)
  | 2, true => some (true,false,2)
  | 3, false => some (false,true,5)
  | 3, true => some (true,false,4)
  | 4, _ => some (false,false,2)
  | _, _ => none

theorem move {s t : Fin 6} {x y : ℤ} {w v : Tape} {b c r : Bool}
    (h : tm s b = some (c,r,t)) (hs : s.val < 5) (hb : w x = b)
    (hy : x + (if r then (1:ℤ) else -1) = y)
    (hw : ∀ i : ℤ, (if i = x then c else w i) = v i) :
    Path tm (s,x,w) (t,y,v) := by
  apply Path.one hs
  simp only [step, hb, h, Option.map_some, hy, funext hw]

theorem stay {s t : Fin 6} {x y : ℤ} {w : Tape} {b r : Bool}
    (h : tm s b = some (b,r,t)) (hs : s.val < 5) (hb : w x = b)
    (hy : x + (if r then (1:ℤ) else -1) = y) :
    Path tm (s,x,w) (t,y,w) := by
  apply move h hs hb hy
  intro i
  split
  · subst i; exact hb.symm
  · rfl

theorem start {x : ℤ} {w v : Tape} (hx : x ≤ 0)
    (hw : ∀ i, x ≤ i → i < 0 → w i = true) (hz : w 0 = false)
    (hv : ∀ i, (if i = 0 then true else w i) = v i) :
    Path tm (0,x,w) (1,1,v) := by
  have a : Path tm (0,0,w) (1,1,v) :=
    move (b := false) (c := true) (r := true) rfl (by decide) hz (by decide) hv
  rcases hx.eq_or_lt with e | hl
  · subst x; exact a
  · exact (right (M := tm) (s := 0) rfl (by decide) hl hw).trans a

theorem skip (a x : ℤ) (w : Tape) (ha : a ≤ x)
    (hw : ∀ i, a ≤ i → i ≤ x → w i = true) (h₁ : w (a-1) = false) :
    Path tm (2,x,w) (2,a-2,w) := by
  have l : Path tm (2,x,w) (2,a-1,w) :=
    left rfl (by decide) (by omega) (fun i hi hi' => hw i (by omega) hi')
  have k : Path tm (2,a-1,w) (3,a,w) :=
    stay (b := false) (r := true) rfl (by decide) h₁ (by simp)
  have m : Path tm (3,a,w) (4,a-1,w) :=
    stay (b := true) (r := false) rfl (by decide) (hw a le_rfl ha) (by simp; omega)
  have z : Path tm (4,a-1,w) (2,a-2,w) :=
    stay (b := false) (r := false) rfl (by decide) h₁ (by simp; omega)
  exact l.trans (k.trans (m.trans z))

theorem finish (a x : ℤ) (w : Tape) (ha : a ≤ x)
    (hw : ∀ i, a ≤ i → i ≤ x → w i = true) (h₁ : w (a-1) = false)
    (h₂ : w (a-2) = false) : Path tm (2,x,w) (5,a,w) := by
  have k : Path tm (2,a-2,w) (3,a-1,w) :=
    stay (b := false) (r := true) rfl (by decide) h₂ (by simp; omega)
  have z : Path tm (3,a-1,w) (5,a,w) :=
    stay (b := false) (r := true) rfl (by decide) h₁ (by simp)
  exact (skip a x w ha hw h₁).trans (k.trans z)

theorem turn (v : Tape) (h : v 1 = false) : Path tm (1,1,v) (2,0,v) :=
  stay (b := false) (r := false) rfl (by decide) h (by decide)

theorem changeGap (w v : Tape) (h : w 1 = true) (h₀ : w 0 = true) (h₁ : w (-1) = true)
    (hv : ∀ i, (if i = -1 then false else w i) = v i) :
    Path tm (1,1,w) (2,-2,v) := by
  have k : Path tm (1,1,w) (3,0,w) :=
    stay (b := true) (r := false) rfl (by decide) h (by decide)
  have m : Path tm (3,0,w) (4,-1,w) :=
    stay (b := true) (r := false) rfl (by decide) h₀ (by decide)
  have z : Path tm (4,-1,w) (2,-2,v) :=
    move (b := true) (c := false) (r := false) rfl (by decide) h₁ (by decide) hv
  exact k.trans (m.trans z)

end Probe

open Probe in
theorem Conjectures.Goldbach.TmFiveStateProbeShiftHome : (by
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
    let one := fun (a b i : ℤ) => decide (a ≤ i ∧ i ≤ b)
    let two := fun (a b c d i : ℤ) => decide ((a ≤ i ∧ i ≤ b) ∨ (c ≤ i ∧ i ≤ d))
    let home := fun (M : Table 6) (s : Fin 6) (x : ℤ) (w v : Tape) (h : ℤ) =>
      ∃ t : ℕ, 0 < t ∧ run M (s, x, w) t = some (5, h, v) ∧
        ∀ j : ℕ, j < t → ∀ z : Cfg 6, run M (s, x, w) j = some z → z.1.val < 5
    ∃ M : Table 6,
      (∀ x : ℤ, -2 ≤ x → x ≤ 0 → home M 0 x (one (-2) (-1)) (one (-2) 0) (-2)) ∧
      (∀ p m x : ℤ, 2 ≤ p → 5 ≤ m → -m ≤ x → x ≤ 0 →
        let a := -m - p - 1
        home M 0 x (two a (-m - 2) (-m) (-1)) (two a (-m - 2) (-m) 0) a) ∧
      (∀ l r x : ℤ, 3 ≤ l → 2 ≤ r → -l ≤ x → x ≤ 0 →
        home M 0 x (two (-l) (-1) 1 r) (two (-l) (-2) 0 r) (-l))
  )) := by
  classical
  intro Tape Cfg Table step run one two home
  refine ⟨tm,?_,?_,?_⟩
  · intro x h₁ h₂
    let w := one (-2) (-1)
    let v := one (-2) 0
    have h : Path tm (0,x,w) (1,1,v) := by
      apply start h₂
      · intro i hi hi'; simp [w,one]; omega
      · decide
      · intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [w,v,one] <;> omega
    exact h.trans ((turn v (by decide)).trans
      (finish (-2) 0 v (by decide) (by intro i hi hi'; simp [v,one]; omega) (by decide) (by decide)))
  · intro p m x hp hm hx hx' a
    let w := two a (-m-2) (-m) (-1)
    let v := two a (-m-2) (-m) 0
    have h : Path tm (0,x,w) (1,1,v) := by
      apply start hx'
      · intro i hi hi'; simp [w,two]; omega
      · simp [w,two]; omega
      · intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [w,v,two] <;> omega
    have k : Path tm (2,0,v) (2,-m-2,v) := by
      apply skip
      · omega
      · intro i hi hi'; simp [v,two]; omega
      · simp [v,two]; omega
    have z : Path tm (2,-m-2,v) (5,a,v) := by
      apply finish
      · omega
      · intro i hi hi'; simp [v,two]; omega
      · simp [v,two]; omega
      · simp [v,two]; omega
    exact h.trans ((turn v (by simp [v,two]; omega)).trans (k.trans z))
  · intro l r x hl hr hx hx'
    let w := two (-l) (-1) 1 r
    let u := one (-l) r
    let v := two (-l) (-2) 0 r
    have h : Path tm (0,x,w) (1,1,u) := by
      apply start hx'
      · intro i hi hi'; simp [w,two]; omega
      · simp [w,two]
      · intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [w,u,two,one] <;> omega
    have k : Path tm (1,1,u) (2,-2,v) := by
      apply changeGap
      · simp [u,one]; omega
      · simp [u,one]; omega
      · simp [u,one]; omega
      · intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [u,v,one,two] <;> omega
    have z : Path tm (2,-2,v) (5,-l,v) := by
      apply finish
      · omega
      · intro i hi hi'; simp [v,two]; omega
      · simp [v,two]; omega
      · simp [v,two]; omega
    exact h.trans (k.trans z)
