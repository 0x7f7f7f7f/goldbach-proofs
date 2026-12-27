import Mathlib

namespace Repair
abbrev Tape := ℤ → Bool
abbrev Cfg := Fin 11 × ℤ × Tape
abbrev Table := Fin 11 → Bool → Option (Bool × Bool × Fin 11)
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
    ∀ j : ℕ, j < t → ∀ x : Cfg, run M z j = some x → x.1.val < 10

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

theorem Path.one {M : Table} {x y : Cfg} (hx : x.1.val < 10) (h : step M x = some y) :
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

theorem left {M : Table} {s : Fin 11} {x y : ℤ} {w : Tape}
    (h : M s true = some (true,false,s)) (hs : s.val < 10) (hxy : y < x)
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

theorem right {M : Table} {s : Fin 11} {x y : ℤ} {w : Tape}
    (h : M s true = some (true,true,s)) (hs : s.val < 10) (hxy : x < y)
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
def one (a b i : ℤ) := decide (a ≤ i ∧ i ≤ b)
def two (a b c d i : ℤ) := decide ((a ≤ i ∧ i ≤ b) ∨ (c ≤ i ∧ i ≤ d))

theorem move {tm : Table} {s t : Fin 11} {x y : ℤ} {w v : Tape} {b c r : Bool}
    (h : tm s b = some (c,r,t)) (hs : s.val < 10) (hb : w x = b)
    (hy : x + (if r then (1:ℤ) else -1) = y)
    (hw : ∀ i : ℤ, (if i = x then c else w i) = v i) :
    Path tm (s,x,w) (t,y,v) := by
  apply Path.one hs
  simp only [step, hb, h, Option.map_some, hy, funext hw]

theorem stay {tm : Table} {s t : Fin 11} {x y : ℤ} {w : Tape} {b r : Bool}
    (h : tm s b = some (b,r,t)) (hs : s.val < 10) (hb : w x = b)
    (hy : x + (if r then (1:ℤ) else -1) = y) :
    Path tm (s,x,w) (t,y,w) := by
  apply move h hs hb hy
  intro i
  split
  · subst i; exact hb.symm
  · rfl
theorem finish {tm : Table} (h0 : tm 7 false = some (false,true,10))
    (h1 : tm 7 true = some (true,false,7)) (x y : ℤ) (w : Tape)
    (hy : y-1 ≤ x) (hl : ∀ i, y ≤ i → i ≤ x → w i = true) (he : w (y-1) = false) :
    Path tm (7,x,w) (10,y,w) := by
  have e : Path tm (7,y-1,w) (10,y,w) :=
    stay (b := false) (r := true) h0 (by decide) he (by simp)
  rcases hy.eq_or_lt with h|h
  · rw [← h]; exact e
  · exact (left h1 (by decide) h (fun i hi hu => hl i (by omega) hu)).trans e

def tm : Table := fun s b => match s.val, b with
  | 0, false => some (false,true,1)
  | 0, true => some (true,true,2)
  | 1, false => some (true,true,9)
  | 1, true => some (false,true,9)
  | 2, false => some (true,true,3)
  | 2, true => some (true,true,2)
  | 3, false => some (false,false,5)
  | 3, true => some (true,false,4)
  | 4, false => some (true,true,8)
  | 4, true => some (true,false,6)
  | 5, false => some (false,false,7)
  | 5, true => some (true,false,5)
  | 6, false => some (false,false,9)
  | 6, true => some (false,false,7)
  | 7, false => some (false,true,10)
  | 7, true => some (true,false,7)
  | 8, false => some (false,true,1)
  | 8, true => some (true,true,0)
  | 9, false => some (true,false,4)
  | 9, true => some (true,false,9)
  | _, _ => none

theorem prefixRun (r : ℤ) (hr : 3 ≤ r) (w v : Tape)
    (h0 : w 0 = false) (h1 : w 1 = true) (h2 : w 2 = true)
    (hv : ∀ i : ℤ, (if i = 0 then true else w i) = v i)
    (hs : ∀ i : ℤ, 1 ≤ i → i ≤ r → v i = true) :
    Path tm (0,0,w) (2,r+1,v) := by
  let u : Tape := fun i => if i = 1 then false else w i
  have a₀ : Path tm (0,0,w) (1,1,w) :=
    stay (b := false) (r := true) rfl (by decide) h0 (by decide)
  have a₁ : Path tm (1,1,w) (9,2,u) :=
    move (b := true) (c := false) (r := true) rfl (by decide) h1 (by decide) (fun _ => rfl)
  have a₂ : Path tm (9,2,u) (9,1,u) :=
    stay (b := true) (r := false) rfl (by decide) h2 (by decide)
  have a₃ : Path tm (9,1,u) (4,0,w) := by
    apply move (b := false) (c := true) (r := false) rfl (by decide) rfl (by decide)
    intro i
    by_cases hi : i = 1
    · subst i; simp [h1]
    · simp [u,hi]
  have a₄ : Path tm (4,0,w) (8,1,v) :=
    move (b := false) (c := true) (r := true) rfl (by decide) h0 (by decide) hv
  have a₅ : Path tm (8,1,v) (0,2,v) :=
    stay (b := true) (r := true) rfl (by decide) (hs 1 le_rfl (by omega)) (by decide)
  have a₆ : Path tm (0,2,v) (2,3,v) :=
    stay (b := true) (r := true) rfl (by decide) (hs 2 (by decide) (by omega)) (by decide)
  refine (a₀.trans (a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans a₆)))))).trans ?_
  apply right rfl (by decide) (by omega)
  intro i h h'
  exact hs i (by omega) (by omega)

theorem caseB (m r v : ℤ) (hm : 1 ≤ m) (hr : 3 ≤ r) (hv : 3 ≤ v) :
    Path tm (0,0,fun i => two (-m) (-1) 1 r i || one (r+2) (r+1+v) i)
      (10,-m,two (-m) (r-1) (r+1) (r+1+v)) := by
  let w := two (-m) r (r+2) (r+1+v)
  let u := one (-m) (r+1+v)
  let g := two (-m) (r-1) (r+1) (r+1+v)
  refine (prefixRun r hr _ w ?_ ?_ ?_ ?_ ?_).trans ?_
  · simp [one,two]; omega
  · simp [one,two]; omega
  · simp [one,two]; omega
  · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.or_eq_true,decide_eq_true_eq,w,two,one] <;> grind
  · intro i hi hi'; simp [w,two]; omega
  have a : Path tm (2,r+1,w) (3,r+2,u) := by
    apply move (b := false) (c := true) (r := true) rfl (by decide)
    · simp [w,two]
    · simp; omega
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [decide_eq_true_eq,w,u,two,one] <;> grind
  have b : Path tm (3,r+2,u) (4,r+1,u) :=
    stay (b := true) (r := false) rfl (by decide) (by simp [u,one]; omega) (by simp; omega)
  have c : Path tm (4,r+1,u) (6,r,u) :=
    stay (b := true) (r := false) rfl (by decide) (by simp [u,one]; omega) (by simp)
  have d : Path tm (6,r,u) (7,r-1,g) := by
    apply move (b := true) (c := false) (r := false) rfl (by decide)
    · simp [u,one]; omega
    · simp [sub_eq_add_neg]
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [decide_eq_true_eq,u,g,two,one] <;> grind
  refine (a.trans (b.trans (c.trans d))).trans ?_
  apply finish rfl rfl _ _ _ (by omega)
  · intro i hi hi'; simp [g,two]; omega
  · simp [g,two]; omega

theorem caseCPrefix (p m r : ℤ) (hp : 2 ≤ p) (hm : 1 ≤ m) (hr : 3 ≤ r) :
    let a := -m-p-1
    Path tm (0,0,fun i => two a (-m-2) (-m) (-1) i || one 1 r i)
      (2,r+1,two a (-m-2) (-m) r) := by
  intro a
  apply prefixRun r hr
  · simp [one,two]; omega
  · simp [one,two]; omega
  · simp [one,two]; omega
  · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.or_eq_true,decide_eq_true_eq,two,one] <;> grind
  · intro i hi hi'; simp [two]; omega

theorem base : Path tm (0,0,one 1 1) (10,-1,two (-1) 1 3 5) := by
  have h0 : Path tm (0,0,one 1 1) (1,1,one 1 1) :=
    stay (b := false) (r := true) rfl (by decide) (by decide) (by decide)
  have h1 : Path tm (1,1,one 1 1) (9,2,one 1 0) :=
    move (b := true) (c := false) (r := true) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one] <;> omega)
  have h2 : Path tm (9,2,one 1 0) (4,1,one 2 2) :=
    move (b := false) (c := true) (r := false) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one] <;> omega)
  have h3 : Path tm (4,1,one 2 2) (8,2,one 1 2) :=
    move (b := false) (c := true) (r := true) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one] <;> omega)
  have h4 : Path tm (8,2,one 1 2) (0,3,one 1 2) :=
    stay (b := true) (r := true) rfl (by decide) (by decide) (by decide)
  have h5 : Path tm (0,3,one 1 2) (1,4,one 1 2) :=
    stay (b := false) (r := true) rfl (by decide) (by decide) (by decide)
  have h6 : Path tm (1,4,one 1 2) (9,5,two 1 2 4 4) :=
    move (b := false) (c := true) (r := true) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one,two] <;> omega)
  have h7 : Path tm (9,5,two 1 2 4 4) (4,4,two 1 2 4 5) :=
    move (b := false) (c := true) (r := false) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [two] <;> omega)
  have h8 : Path tm (4,4,two 1 2 4 5) (6,3,two 1 2 4 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h9 : Path tm (6,3,two 1 2 4 5) (9,2,two 1 2 4 5) :=
    stay (b := false) (r := false) rfl (by decide) (by decide) (by decide)
  have h10 : Path tm (9,2,two 1 2 4 5) (9,1,two 1 2 4 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h11 : Path tm (9,1,two 1 2 4 5) (9,0,two 1 2 4 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h12 : Path tm (9,0,two 1 2 4 5) (4,-1,two 0 2 4 5) :=
    move (b := false) (c := true) (r := false) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [two] <;> omega)
  have h13 : Path tm (4,-1,two 0 2 4 5) (8,0,two (-1) 2 4 5) :=
    move (b := false) (c := true) (r := true) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [two] <;> omega)
  have h14 : Path tm (8,0,two (-1) 2 4 5) (0,1,two (-1) 2 4 5) :=
    stay (b := true) (r := true) rfl (by decide) (by decide) (by decide)
  have h15 : Path tm (0,1,two (-1) 2 4 5) (2,2,two (-1) 2 4 5) :=
    stay (b := true) (r := true) rfl (by decide) (by decide) (by decide)
  have h16 : Path tm (2,2,two (-1) 2 4 5) (2,3,two (-1) 2 4 5) :=
    stay (b := true) (r := true) rfl (by decide) (by decide) (by decide)
  have h17 : Path tm (2,3,two (-1) 2 4 5) (3,4,one (-1) 5) :=
    move (b := false) (c := true) (r := true) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one,two] <;> omega)
  have h18 : Path tm (3,4,one (-1) 5) (4,3,one (-1) 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h19 : Path tm (4,3,one (-1) 5) (6,2,one (-1) 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h20 : Path tm (6,2,one (-1) 5) (7,1,two (-1) 1 3 5) :=
    move (b := true) (c := false) (r := false) rfl (by decide) (by decide) (by decide)
      (by intro i; split <;> apply Bool.eq_iff_iff.mpr <;> simp [one,two] <;> omega)
  have h21 : Path tm (7,1,two (-1) 1 3 5) (7,0,two (-1) 1 3 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h22 : Path tm (7,0,two (-1) 1 3 5) (7,-1,two (-1) 1 3 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h23 : Path tm (7,-1,two (-1) 1 3 5) (7,-2,two (-1) 1 3 5) :=
    stay (b := true) (r := false) rfl (by decide) (by decide) (by decide)
  have h24 : Path tm (7,-2,two (-1) 1 3 5) (10,-1,two (-1) 1 3 5) :=
    stay (b := false) (r := true) rfl (by decide) (by decide) (by decide)
  exact ((((((((((((((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17).trans h18).trans h19).trans h20).trans h21).trans h22).trans h23).trans h24)

theorem caseC (p m r : ℤ) (hp : 2 ≤ p) (hm : 1 ≤ m) (hr : 3 ≤ r) :
    let a := -m-p-1
    Path tm (2,r+1,two a (-m-2) (-m) r) (10,a,two a (-m-2) (-m) (r+1)) := by
  intro a
  let w := two a (-m-2) (-m) (r+1)
  have h₁ : Path tm (2,r+1,two a (-m-2) (-m) r) (3,r+2,w) := by
    refine move (b:=false) (c:=true) (r:=true) rfl (by decide) ?_ (by simp; omega) ?_
    · simp only [two, decide_eq_false_iff_not]; omega
    · intro i
      split
      · symm; simp only [w, two, decide_eq_true_eq]; omega
      · simp only [w, two, decide_eq_decide]; omega
  have h₂ : Path tm (3,r+2,w) (5,r+1,w) :=
    stay (b:=false) (r:=false) rfl (by decide) (by simp [w,two]; omega) (by simp; omega)
  have h₃ : Path tm (5,r+1,w) (5,-m-1,w) :=
    left rfl (by decide) (by omega) (by intro i hi hi'; simp [w,two]; omega)
  have h₄ : Path tm (5,-m-1,w) (7,-m-2,w) :=
    stay (b:=false) (r:=false) rfl (by decide) (by simp [w,two]; omega) (by simp; omega)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (finish rfl rfl _ _ _ (by omega)
    (by intro i hi hi'; simp [w,two]; omega) (by simp [w,two]; omega)))))

theorem caseD (p q : ℤ) (hp : (2 ≤ p ∧ 2 ≤ q) ∨ (p = 0 ∧ q = 2)) :
    let b := -p - q - 3
    Path tm (1,0,two b (-q-4) (-q-1) (-2)) (10,b,two b (-3) (-1) 1) := by
  intro b
  have hb : b ≤ -q-3 := by unfold b; omega
  have hq : 2 ≤ q := by omega
  have h10 : tm 1 false = some (true,true,9) := by decide
  have h90 : tm 9 false = some (true,false,4) := by decide
  have h41 : tm 4 true = some (true,false,6) := by decide
  have h60 : tm 6 false = some (false,false,9) := by decide
  have h91 : tm 9 true = some (true,false,9) := by decide
  have h40 : tm 4 false = some (true,true,8) := by decide
  have h81 : tm 8 true = some (true,true,0) := by decide
  have h01 : tm 0 true = some (true,true,2) := by decide
  have h21 : tm 2 true = some (true,true,2) := by decide
  have h20 : tm 2 false = some (true,true,3) := by decide
  have h31 : tm 3 true = some (true,false,4) := by decide
  have h61 : tm 6 true = some (false,false,7) := by decide
  have h70 : tm 7 false = some (false,true,10) := by decide
  have h71 : tm 7 true = some (true,false,7) := by decide
  let w := two b (-q-4) (-q-1) (-2)
  let u : Tape := fun i => w i || one 0 0 i
  let v : Tape := fun i => w i || one 0 1 i
  let y : Tape := fun i => two b (-q-4) (-q-2) (-2) i || one 0 1 i
  let z := two b (-2) 0 1
  let t := one b 1
  let g := two b (-3) (-1) 1
  have a₀ : Path tm (1,0,w) (9,1,u) := by
    apply move h10 (by decide)
    · simp [w,two]; omega
    · decide
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [Bool.or_eq_true,decide_eq_true_eq,u,w,two,one] <;> grind
  have a₁ : Path tm (9,1,u) (4,0,v) := by
    apply move h90 (by decide)
    · simp [u,w,two,one]; omega
    · decide
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [Bool.or_eq_true,decide_eq_true_eq,u,v,w,two,one] <;> grind
  have a₂ : Path tm (4,0,v) (6,-1,v) :=
    stay h41 (by decide) (by simp [v,one]) (by decide)
  have a₃ : Path tm (6,-1,v) (9,-2,v) :=
    stay h60 (by decide) (by simp [v,w,two,one]; omega) (by decide)
  have a₄ : Path tm (9,-2,v) (9,-q-2,v) := by
    apply left h91 (by decide) (by omega)
    intro i hi hi'; simp [v,w,two,one]; omega
  have a₅ : Path tm (9,-q-2,v) (4,-q-3,y) := by
    apply move h90 (by decide)
    · simp [v,w,two,one]; omega
    · simp; omega
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [Bool.or_eq_true,decide_eq_true_eq,y,v,w,two,one] <;> grind
  have a₆ : Path tm (4,-q-3,y) (8,-q-2,z) := by
    apply move h40 (by decide)
    · simp [y,two,one]; omega
    · simp; omega
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [Bool.or_eq_true,decide_eq_true_eq,z,y,two,one] <;> grind
  have a₇ : Path tm (8,-q-2,z) (0,-q-1,z) :=
    stay h81 (by decide) (by simp [z,two]; omega) (by simp; omega)
  have a₈ : Path tm (0,-q-1,z) (2,-q,z) :=
    stay h01 (by decide) (by simp [z,two]; omega) (by simp)
  have a₉ : Path tm (2,-q,z) (2,-1,z) := by
    apply right h21 (by decide) (by omega)
    intro i hi hi'; simp [z,two]; omega
  have a₁₀ : Path tm (2,-1,z) (3,0,t) := by
    apply move h20 (by decide)
    · simp [z,two]
    · decide
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [decide_eq_true_eq,z,t,two,one] <;> grind
  have a₁₁ : Path tm (3,0,t) (4,-1,t) :=
    stay h31 (by decide) (by simp [t,one]; omega) (by decide)
  have a₁₂ : Path tm (4,-1,t) (6,-2,t) :=
    stay h41 (by decide) (by simp [t,one]; omega) (by decide)
  have a₁₃ : Path tm (6,-2,t) (7,-3,g) := by
    apply move h61 (by decide)
    · simp [t,one]; omega
    · decide
    · intro i; split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [decide_eq_true_eq,g,t,two,one,Bool.false_eq_true] <;> grind
  refine (a₀.trans (a₁.trans (a₂.trans a₃))).trans ?_
  refine (a₄.trans (a₅.trans (a₆.trans a₇))).trans ?_
  refine (a₈.trans (a₉.trans (a₁₀.trans a₁₁))).trans ?_
  refine (a₁₂.trans a₁₃).trans ?_
  apply finish h70 h71 _ _ _ (by omega)
  · intro i hi hi'; simp [g,two]; omega
  · simp [g,two]; omega

end Repair

theorem Conjectures.Goldbach.TmTwoEntryUniformTapeRepair : (by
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
    let home := fun (M : Table 11) (s : Fin 11) (x : ℤ) (w v : Tape) (h : ℤ) =>
      ∃ t : ℕ, 0 < t ∧ run M (s, x, w) t = some (10, h, v) ∧
        ∀ j : ℕ, j < t → ∀ z : Cfg 11, run M (s, x, w) j = some z → z.1.val < 10
    ∃ M : Table 11,
      home M 0 0 (one 1 1) (two (-1) 1 3 5) (-1) ∧
      (∀ m r v : ℤ, 1 ≤ m → 3 ≤ r → 3 ≤ v →
        home M 0 0 (fun i => two (-m) (-1) 1 r i || one (r + 2) (r + 1 + v) i)
          (two (-m) (r - 1) (r + 1) (r + 1 + v)) (-m)) ∧
      (∀ p m r : ℤ, 2 ≤ p → 1 ≤ m → 3 ≤ r →
        let a := -m - p - 1
        home M 0 0 (fun i => two a (-m - 2) (-m) (-1) i || one 1 r i)
          (two a (-m - 2) (-m) (r + 1)) a) ∧
      (∀ p q : ℤ, ((2 ≤ p ∧ 2 ≤ q) ∨ (p = 0 ∧ q = 2)) →
        let b := -p - q - 3
        home M 1 0 (two b (-q - 4) (-q - 1) (-2)) (two b (-3) (-1) 1) b)
  )) := by
  exact ⟨Repair.tm, Repair.base, Repair.caseB,
    fun p m r hp hm hr =>
      (Repair.caseCPrefix p m r hp hm hr).trans (Repair.caseC p m r hp hm hr),
    Repair.caseD⟩
