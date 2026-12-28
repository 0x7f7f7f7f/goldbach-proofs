import Mathlib.Data.Nat.Init

section
namespace RQTenRefine
inductive DB where
  | tip (v : ℕ)
  | fork (l r : DB)

def DB.get : DB → ℕ → ℕ
  | .tip v, _ => v
  | .fork l r, i => if i % 2 = 0 then l.get (i/2) else r.get (i/2)

structure Bank where
  atom : ℕ → ℕ
  xm : ℕ → ℕ
  ym : ℕ → ℕ
  row : ℕ → ℕ
  goal : ℕ → ℕ

def base : ℕ := (1 <<< 1024)-1
def otherX (B : Bank) (a : ℕ) := B.xm a ^^^ B.atom a
def otherY (B : Bank) (a : ℕ) := B.ym a ^^^ B.atom a
def sub (x y : ℕ) : Bool := (x &&& y) == x

def extend (s src dst : ℕ) : ℕ := if sub src s then s ||| dst else s
def step (B : Bank) (s r a : ℕ) : ℕ :=
  if r = 62 then extend s (base &&& otherX B a) (otherY B a)
  else if r = 63 then extend s (base &&& otherY B a) (otherX B a)
  else if B.row r != 0 && sub (B.row r) (B.xm a) then
    extend s (B.row r &&& B.atom a) (B.atom a)
  else s

def walk (B : Bank) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k+1, code, s => walk B k (code / 65536) (step B s (code % 64) ((code/64) % 1024))

inductive Tree where
  | endAt (count code goal : ℕ)
  | choose (count code a : ℕ) (x y : Tree)
def series (word : ℕ → ℕ) (B : Bank) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k+1, code, s =>
    let w := word (code % 16384)
    series word B k (code / 16384) (walk B (w % 64) (w / 64) s)

def check (word : ℕ → ℕ) (B : Bank) : Tree → ℕ → Bool
  | .endAt k c g, s => sub (B.goal g) (series word B k c s)
  | .choose k c a x y, s =>
    let t := series word B k c s
    check word B x (t ||| otherX B a) && check word B y (t ||| B.atom a)

def free (P : ℕ → Prop) (mask : ℕ) := ∀ i, P i → mask.testBit i = false
structure Consistent (B : Bank) (P : ℕ → Prop) : Prop where
  goals : ∀ i, ¬free P (B.goal i)
  dichotomy : ∀ a,
    (free P (otherX B a) ∧ free P (otherY B a) ∧
      ∀ r, B.row r ≠ 0 → sub (B.row r) (B.xm a) = true → ¬free P (B.row r &&& B.atom a)) ∨
    (free P (B.atom a) ∧ ¬free P (base &&& otherX B a) ∧ ¬free P (base &&& otherY B a))

variable {B : Bank} {P : ℕ → Prop} {s t : ℕ}

theorem below (h : free P s) (hsub : sub t s = true) : free P t := by
  intro i hi
  have he : t &&& s = t := eq_of_beq hsub
  rw [← he,Nat.testBit_and,h i hi,Bool.and_false]

theorem join (h : free P s) (hg : free P t) : free P (s ||| t) := by
  intro i hi
  rw [Nat.testBit_or,h i hi,hg i hi]
  rfl

theorem advance (h : free P s) {src dst : ℕ} (hstep : free P src → free P dst) :
    free P (extend s src dst) := by
  unfold extend
  split
  · rename_i hh
    exact join h (hstep (below h hh))
  exact h

theorem step_ok (hc : Consistent B P) (h : free P s) (r a : ℕ) :
    free P (step B s r a) := by
  unfold step
  split
  · apply advance h
    intro hx
    exact (hc.dichotomy a).elim (fun h => h.2.1) (fun h => (h.2.1 hx).elim)
  split
  · apply advance h
    intro hx
    exact (hc.dichotomy a).elim (fun h => h.1) (fun h => (h.2.2 hx).elim)
  split
  · rename_i hh
    simp only [Bool.and_eq_true,bne_iff_ne] at hh
    apply advance h
    intro hx
    exact (hc.dichotomy a).elim (fun h => (h.2.2 r hh.1 hh.2 hx).elim) (fun h => h.1)
  exact h

theorem walk_ok (hc : Consistent B P) (k code : ℕ) (h : free P s) : free P (walk B k code s) := by
  induction k generalizing code s with
  | zero => exact h
  | succ k ih =>
    rw [walk]
    exact ih _ (step_ok hc h _ _)

theorem series_ok (word : ℕ → ℕ) (hc : Consistent B P) (k code : ℕ) (h : free P s) :
    free P (series word B k code s) := by
  induction k generalizing code s with
  | zero => exact h
  | succ k ih =>
    rw [series]
    exact ih _ (walk_ok hc _ _ h)

theorem reject (word : ℕ → ℕ) (hc : Consistent B P) (tree : Tree) (h : free P s) :
    check word B tree s = false := by
  induction tree generalizing s with
  | endAt k c g =>
    rw [check]
    exact Bool.eq_false_iff.mpr fun hh => hc.goals g (below (series_ok word hc k c h) hh)
  | choose k c a x y ihx ihy =>
    simp only [check]
    have ht := series_ok word hc k c h
    rcases hc.dichotomy a with ha|ha
    · rw [ihx (join ht ha.1),Bool.false_and]
    rw [ihy (join ht ha.1),Bool.and_false]

end RQTenRefine

namespace RQTenRefine

def Cleared (B : Bank) (d : ℕ) : Prop := ∀ P, Consistent B P → free P d → False
inductive Collection (B : Bank) : List ℕ → Prop
  | empty : Collection B []
  | add {m xs} : Cleared B m → Collection B xs → Collection B (m :: xs)

def selectMask (d : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => d
  | m :: _, 0 => m
  | _ :: xs, k+1 => selectMask d xs k

def more (B : Bank) (xs : List ℕ) : Bank :=
  { B with goal := fun i =>
    if i < 4096 then B.goal i else selectMask (B.goal 0) xs (i - 4096) }

lemma collect {B : Bank} {P : ℕ → Prop} (hc : Consistent B P) {xs}
    (hx : Collection B xs) : Consistent (more B xs) P := by
  refine ⟨?_,hc.dichotomy⟩
  intro i
  change ¬free P (if i < 4096 then B.goal i else selectMask (B.goal 0) xs (i - 4096))
  split
  · exact hc.goals i
  suffices ∀ k, ¬free P (selectMask (B.goal 0) xs k) from this _
  induction hx with
  | empty => intro; exact hc.goals 0
  | add hm _ ih =>
    intro k
    cases k with
    | zero => exact hm P hc
    | succ k => exact ih k

theorem close (word : ℕ → ℕ) (B : Bank) (d : ℕ) (tree : Tree) {xs : List ℕ} (hx : Collection B xs)
    (test : check word (more B xs) tree d = true) : Cleared B d := by
  intro P hc hf
  have he := reject word (collect hc hx) tree hf
  rw [test] at he
  contradiction

theorem root {B : Bank} (hr : Cleared B 0) {P : ℕ → Prop} (hc : Consistent B P) : False :=
  hr P hc (by intro i _; simp)

end RQTenRefine
end
