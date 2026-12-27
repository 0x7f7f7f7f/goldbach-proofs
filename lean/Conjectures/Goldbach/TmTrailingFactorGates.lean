import Mathlib

namespace TmTFG

abbrev S := Fin 18
abbrev Tape := ℤ → Bool
abbrev Z := S × ℤ × Tape
abbrev Act := Bool × Bool × S
def A (b d : Bool) (s : S) : Option Act := some (b,d,s)

structure E where
  T : S → Bool → Option Act
  r : Bool
  v : Bool
  u : S
  c : S
  x : ℤ
  y : ℤ
  f : Tape
  cs : c = 15 ∨ c = 3
  us : u = 13 ∨ u = 10
  left : f (x-1) = false
  right : f (y+1) = false
  ink : ∀ i, x ≤ i → i ≤ y → f i = true
  t0 : T 0 r = A true true 0
  t0e : T 0 (!r) = A v true 10
  t1 : T 1 false = A true false 1
  t1e : T 1 true = A true true 12
  t3 : T 3 true = A true false 16
  t4 : T 4 true = A false false 6
  t5 : T 5 true = A false true 5
  t5e : T 5 false = A false true 12
  t6 : T 6 false = A true false 6
  t6e : T 6 true = A (!r) false 7
  t7 : T 7 true = A r false 7
  t7e : T 7 false = A r false 8
  t8 : T 8 true = A false true 11
  t8e : T 8 false = A false true 0
  t9 : T 9 true = A true true 4
  t10 : T 10 true = A (!v) true u
  t10e : T 10 false = A (!v) true 3
  t11 : T 11 r = A true true 11
  t11e : T 11 (!r) = A true true 5
  t12 : T 12 true = A false false 6
  t12e : T 12 false = A false false 1
  tu : T u true = A true true u
  tue : T u false = A true true c
  t14 : T 14 true = A false true 9
  tc : T c true = A true false 16
  t16 : T 16 true = A true false 16
  t16e : T 16 false = (if v then A true false 14 else A false true 9)

def tick (e : E) (z : Z) : Option Z :=
  (e.T z.1 (z.2.2 z.2.1)).map fun (b,d,s) =>
    (s,z.2.1 + (if d then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)

def OK (e : E) (z : Z) : Prop :=
  e.x-1 ≤ z.2.1 ∧ z.2.1 ≤ e.y+1 ∧ (z.1 = 3 ∨ z.1 = e.c → z.2.2 z.2.1 = true)

inductive Run (e : E) : ℕ → Z → Z → Prop
  | nil (z) : Run e 0 z z
  | one {z w} : tick e z = some w → OK e z → Run e 1 z w
  | add {i j z w t} : Run e i z w → Run e j w t → Run e (i+j) z t

variable {e : E} {s t : S} {a b d : Bool} {p q : ℤ} {f g : Tape} {k : ℕ}

def put (f : Tape) (p : ℤ) (b : Bool) : Tape := fun i => if i = p then b else f i
def fill (f : Tape) (l r : ℤ) (b : Bool) : Tape := fun i =>
  if l ≤ i ∧ i ≤ r then b else f i

lemma step (rule : e.T s a = A b d t)
    (lo : e.x-1 ≤ p) (hi : p ≤ e.y+1) (safe : s = 3 ∨ s = e.c → a = true)
    (read : f p = a) (pos : p + (if d then 1 else -1 : ℤ) = q)
    (write : put f p b = g) : Run e 1 (s,p,f) (t,q,g) := by
  apply Run.one
  · simp only [tick, read, rule, A, Option.map_some]
    change some (t,p + (if d then 1 else -1 : ℤ),put f p b) = _
    rw [pos, write]
  · exact ⟨lo,hi,fun h => read.trans (safe h)⟩

lemma rightScan (rule : e.T s a = A b true s)
    (lo : e.x-1 ≤ p) (hi : q ≤ e.y+2) (safe : s = 3 ∨ s = e.c → a = true)
    (read : ∀ i, p ≤ i → i < q → f i = a) (pos : p + k = q)
    (write : fill f p (q-1) b = g) : Run e k (s,p,f) (s,q,g) := by
  subst g
  induction k generalizing q with
  | zero =>
    have eq : fill f p (q-1) b = f := by
      funext i
      exact ite_eq_right (by omega)
    rw [eq, show q = p by omega]
    exact Run.nil _
  | succ k ih =>
    refine (ih (q := q-1) (by omega) (fun i h h' => read i h (by omega)) (by omega)).add ?_
    refine step rule (by omega) (by omega) safe ?_ ?_ ?_
    · unfold fill
      rw [ite_eq_right (by omega)]
      exact read _ (by omega) (by omega)
    · simp
    · funext i
      unfold put fill
      split_ifs <;> first | rfl | omega

lemma leftScan (rule : e.T s a = A b false s)
    (lo : e.x-2 ≤ q) (hi : p ≤ e.y+1) (safe : s = 3 ∨ s = e.c → a = true)
    (read : ∀ i, q < i → i ≤ p → f i = a) (pos : p - k = q)
    (write : fill f (q+1) p b = g) : Run e k (s,p,f) (s,q,g) := by
  subst g
  induction k generalizing q with
  | zero =>
    have eq : fill f (q+1) p b = f := by
      funext i
      exact ite_eq_right (by omega)
    rw [eq, show q = p by omega]
    exact Run.nil _
  | succ k ih =>
    refine (ih (q := q+1) (by omega) (fun i h h' => read i (by omega) h') (by omega)).add ?_
    refine step rule (by omega) (by omega) safe ?_ ?_ ?_
    · unfold fill
      rw [ite_eq_right (by omega)]
      exact read _ (by omega) (by omega)
    · simp
    · funext i
      unfold put fill
      split_ifs <;> first | rfl | omega

def holes (e : E) (l r : ℤ) : Tape := fun i => if i = l ∨ i = r then false else e.f i
def G (e : E) (m : ℤ) (p q : ℕ) : Z := (6,m,holes e (m-1-p) (m+1+q))
def K (e : E) (m : ℤ) (q : ℕ) : Z := (10,m+1,put (put e.f (m+1+q) false) m e.v)
def O (e : E) (m : ℤ) (q : ℕ) : Z :=
  (if q = 0 then 3 else e.c,m+2+q,put e.f (m+(if e.v then 1 else 0 : ℤ)) false)

lemma Run.time {i j : ℕ} {z w : Z} (h : Run e i z w) (he : i = j) : Run e j z w := he ▸ h

def marked (e : E) (m l r : ℤ) : Tape :=
  fill (put (put e.f r false) m (!e.r)) l (m-1) e.r

lemma down (e : E) (m : ℤ) (p q : ℕ) (hp : e.x ≤ m-1-p) (hq : m+1+q ≤ e.y) :
    Run e (p+2) (G e m p q) (8,m-2-p,marked e m (m-1-p) (m+1+q)) := by
  let F := holes e (m-1-p) (m+1+q)
  let B := put F m (!e.r)
  let C := fill B (m-1-p+1) (m-1) e.r
  have w0 : Run e (1) (6,m,F) (7,m-1,B) := by
    refine step e.t6e (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · simp only [F, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · rfl
  have w1 : Run e (p) (7,m-1,B) (7,m-1-p,C) := by
    refine leftScan e.t7 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · intro i h₁ h₂
      simp only [B, put, F, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · omega
    · rfl
  have w2 : Run e (1) (7,m-1-p,C) (8,m-2-p,marked e m (m-1-p) (m+1+q)) := by
    refine step e.t7e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · simp only [C, fill, B, put, F, holes]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl trivial)]
    · simp <;> omega
    · funext i
      simp only [C, fill, B, put, F, holes, marked]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  exact ((w0.add w1).add w2).time (by omega)

lemma finish (e : E) (m : ℤ) (p q : ℕ) (hp : m-1-p = e.x) (hq : m+1+q ≤ e.y) :
    Run e (2*p+5) (G e m p q) (K e m q) := by
  let B := put (put e.f (m+1+q) false) m (!e.r)
  let F := marked e m (m-1-p) (m+1+q)
  have firstRun := down e m p q hp.ge hq
  have w0 : Run e (1) (8,m-2-p,F) (0,m-1-p,F) := by
    refine step e.t8e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · simp only [F, marked, fill, put]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show m-2-p = e.x-1 by omega, e.left]
    · simp <;> omega
    · funext i
      unfold put
      split
      · subst i
        simp only [F, marked, fill, put]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show m-2-p = e.x-1 by omega, e.left]
      · rfl
  have w1 : Run e (p+1) (0,m-1-p,F) (0,m,B) := by
    refine rightScan e.t0 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · intro i h₁ h₂
      simp only [F, marked, fill]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · omega
    · funext i
      simp only [B, F, marked, fill, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  have w2 : Run e (1) (0,m,B) (10,m+1,put (put e.f (m+1+q) false) m e.v) := by
    refine step e.t0e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · funext i
      simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  exact (((firstRun.add w0).add w1).add w2).time (by omega)

lemma across (e : E) (m : ℤ) (p q : ℕ) (hp : e.x ≤ m-2-p) (hq : m+1+q ≤ e.y) :
    Run e (2*p+q+6) (G e m p q)
      (12,m+2+q,fill (put e.f (m-2-p) false) (m+1) (m+1+q) false) := by
  let B := put (holes e (m-2-p) (m+1+q)) m (!e.r)
  let F := marked e m (m-1-p) (m+1+q)
  let C := put F (m-2-p) false
  let H := holes e (m-2-p) (m+1+q)
  let J := fill H (m+1) (m+1+q-1) false
  have firstRun := down e m p q (by omega) hq
  have w0 : Run e (1) (8,m-2-p,F) (11,m-1-p,C) := by
    refine step e.t8 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · simp only [F, marked, fill, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · rfl
  have w1 : Run e (p+1) (11,m-1-p,C) (11,m,B) := by
    refine rightScan e.t11 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · intro i h₁ h₂
      simp only [C, put, F, marked, fill]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · omega
    · funext i
      simp only [C, put, F, marked, fill, B, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  have w2 : Run e (1) (11,m,B) (5,m+1,H) := by
    refine step e.t11e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · funext i
      simp only [B, H, put, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  have w3 : Run e (q) (5,m+1,H) (5,m+1+q,J) := by
    refine rightScan e.t5 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · intro i h₁ h₂
      simp only [H, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · omega
    · rfl
  have w4 : Run e (1) (5,m+1+q,J) (12,m+2+q,fill (put e.f (m-2-p) false) (m+1) (m+1+q) false) := by
    refine step e.t5e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
    · simp only [J, fill, H, holes]
      rw [ite_eq_right (by omega), ite_eq_left (Or.inr trivial)]
    · simp <;> omega
    · funext i
      simp only [J, fill, H, holes, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  exact (((((firstRun.add w0).add w1).add w2).add w3).add w4).time (by omega)

lemma advance (e : E) (m : ℤ) (p q d : ℕ) (hp : e.x ≤ m-2-p)
    (hm : m+d = e.y) (hq : q < d) :
    Run e (2*p+2*q+8+(if q+1 = d then 2 else 0))
      (G e m p q) (G e m (p+1) ((q+1) % d)) := by
  let B := put e.f (m-2-p) false
  let F := fill B (m+1) (m+1+q) false
  have firstRun := across e m p q hp (by omega)
  by_cases he : q+1 = d
  · rw [ite_eq_left he, he, Nat.mod_self]
    have edge : m+2+q = e.y+1 := by omega
    have w0 : Run e (1) (12,m+2+q,F) (1,m+1+q,F) := by
      refine step e.t12e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · simp only [F, fill, B, put]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), edge, e.right]
      · simp <;> omega
      · funext i
        unfold put
        split
        · subst i
          simp only [F, fill, B, put]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), edge, e.right]
        · rfl
    have w1 : Run e (q+1) (1,m+1+q,F) (1,m,B) := by
      refine leftScan e.t1 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · intro i h₁ h₂
        simp only [F, fill]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · omega
      · funext i
        simp only [F, fill, B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w2 : Run e (1) (1,m,B) (12,m+1,B) := by
      refine step e.t1e (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w3 : Run e (1) (12,m+1,B) (6,m,holes e (m-1-↑(p+1 : ℕ)) (m+1+↑(0 : ℕ))) := by
      refine step e.t12 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [B, put, holes]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact (((((firstRun.add w0).add w1).add w2).add w3)).time (by omega)
  · rw [ite_eq_right he, Nat.mod_eq_of_lt (show q+1 < d by omega)]
    let C := put F (m+2+q) false
    have w0 : Run e (1) (12,m+2+q,F) (6,m+1+q,C) := by
      refine step e.t12 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [F, fill, B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · rfl
    have w1 : Run e (q+1) (6,m+1+q,C) (6,m,holes e (m-1-↑(p+1 : ℕ)) (m+1+↑(q+1 : ℕ))) := by
      refine leftScan e.t6 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · intro i h₁ h₂
        simp only [C, put, F, fill]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · omega
      · funext i
        simp only [C, put, F, fill, B, holes]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact (((firstRun.add w0).add w1)).time (by omega)

def val (h d i : ℕ) := (h+i) % d
def duration (b h d i : ℕ) :=
  2*(b+i)+2*val h d i+8+(if val h d i+1 = d then 2 else 0)

lemma roundRun (e : E) (m : ℤ) (b h d N : ℕ)
    (hN : m-1-b-N = e.x) (hm : m+d = e.y) (hh : h < d) :
    Run e ((∑ i ∈ Finset.range N, duration b h d i) + 2*(b+N+1)+3)
      (G e m b h) (K e m (val h d N)) := by
  have walk : ∀ t ≤ N, Run e (∑ i ∈ Finset.range t, duration b h d i)
      (G e m b h) (G e m (b+t) (val h d t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, val, Nat.add_zero, Nat.mod_eq_of_lt hh]
      exact Run.nil _
    | succ t ih =>
      intro ht
      have ht' : val h d t < d := Nat.mod_lt _ (by omega)
      have eq : val h d (t+1) = (val h d t + 1) % d := by
        unfold val
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      rw [Finset.sum_range_succ, eq, ← Nat.add_assoc b t 1]
      exact (ih (by omega)).add (advance e m (b+t) _ d (by omega) hm ht')
  have hv : val h d N < d := Nat.mod_lt _ (by omega)
  exact ((walk N le_rfl).add (finish e m (b+N) (val h d N) (by omega) (by omega))).time (by omega)

lemma exitRun (e : E) (m : ℤ) (q : ℕ) (lo : e.x < m) (hi : m+1+q ≤ e.y) :
    Run e (q+1) (K e m q) (O e m q) := by
  let H := put e.f (m+1+q) false
  let B := put H m e.v
  let V := put e.f (m+(if e.v then 1 else 0 : ℤ)) false
  by_cases hq : q = 0
  · unfold O
    rw [ite_eq_left hq]
    have w0 : Run e (1) (10,m+1,B) (3,m+2+q,V) := by
      refine step e.t10e (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · simp only [B, H, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [B, H, V, put]
        cases hv : e.v <;> simp only [hv, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] <;>
          split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact w0.time (by omega)
  · unfold O
    rw [ite_eq_right hq]
    let C := put B (m+1) (!e.v)
    have w0 : Run e (1) (10,m+1,B) (e.u,m+2,C) := by
      refine step e.t10 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [B, H, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · rfl
    have w1 : Run e (q-1) (e.u,m+2,C) (e.u,m+1+q,C) := by
      refine rightScan e.tu (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · intro i h₁ h₂
        simp only [C, B, H, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · omega
      · funext i
        simp only [C, B, H, put, fill]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w2 : Run e (1) (e.u,m+1+q,C) (e.c,m+2+q,V) := by
      refine step e.tue (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rcases e.us with hu|hu <;> rw [hc,hu] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · simp only [C, B, H, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [C, B, H, V, put]
        cases hv : e.v <;> simp only [hv, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] <;>
          split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact (((w0.add w1).add w2)).time (by omega)

lemma startRun (e : E) (m : ℤ) (lo : e.x < m) (hi : m+1 ≤ e.y) :
    Run e 3 (14,m-1,e.f) (G e m 0 0) := by
  let B := put e.f (m-1) false
  have w0 : Run e (1) (14,m-1,e.f) (9,m,B) := by
    refine step e.t14 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · exact e.ink _ (by omega) (by omega)
    · simp <;> omega
    · rfl
  have w1 : Run e (1) (9,m,B) (4,m+1,B) := by
    refine step e.t9 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · funext i
      simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  have w2 : Run e (1) (4,m+1,B) (6,m,holes e (m-1-↑(0 : ℕ)) (m+1+↑(0 : ℕ))) := by
    refine step e.t4 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · simp only [B, put]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    · simp <;> omega
    · funext i
      simp only [B, put, holes]
      split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
  exact (((w0.add w1).add w2)).time (by omega)

lemma restart (e : E) (m : ℤ) (q : ℕ) (lo : e.x < m) (hi : m+2+q ≤ e.y) :
    Run e (q+5) (O e m q) (G e (m+1) 0 0) := by
  let V := put e.f (m+(if e.v then 1 else 0 : ℤ)) false
  have rule : e.T (if q = 0 then 3 else e.c) true = A true false 16 := by
    split
    · exact e.t3
    · exact e.tc
  have head : Run e 1 (O e m q) (16,m+1+q,V) := by
    unfold O
    refine step rule (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
    · simp only [V, put]
      split_ifs <;> first | omega | exact e.ink _ (by omega) (by omega)
    · simp <;> omega
    · funext i
      simp only [V, put]
      split_ifs <;> first | rfl | omega | exact (e.ink _ (by omega) (by omega)).symm
  cases hv : e.v
  · have rule16 := e.t16e
    rw [ite_eq_right (by simp [hv])] at rule16
    let B := put e.f m false
    have w0 : Run e (q+1) (16,m+1+q,V) (16,m,V) := by
      refine leftScan e.t16 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · intro i h₁ h₂
        simp only [V, put, hv, Bool.false_eq_true, ite_false]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · omega
      · funext i
        simp only [V, put, fill, hv, Bool.false_eq_true, ite_false]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w1 : Run e (1) (16,m,V) (9,m+1,B) := by
      refine step rule16 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · simp only [V, put, hv, Bool.false_eq_true, ite_false]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [V, B, put, hv, Bool.false_eq_true, ite_false]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w2 : Run e (1) (9,m+1,B) (4,m+2,B) := by
      refine step e.t9 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w3 : Run e (1) (4,m+2,B) (6,m+1,holes e (m+1-1-↑(0 : ℕ)) (m+1+1+↑(0 : ℕ))) := by
      refine step e.t4 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · simp only [B, put]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · simp <;> omega
      · funext i
        simp only [B, put, holes]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact (((((head.add w0).add w1).add w2).add w3)).time (by omega)
  · have rule16 := e.t16e
    rw [ite_eq_left hv] at rule16
    have w0 : Run e (q) (16,m+1+q,V) (16,m+1,V) := by
      refine leftScan e.t16 (by omega) (by omega) (by exact fun _ => rfl) ?_ ?_ ?_
      · intro i h₁ h₂
        simp only [V, put, hv, ite_true]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
      · omega
      · funext i
        simp only [V, put, fill, hv, ite_true]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    have w1 : Run e (1) (16,m+1,V) (14,m+1-1,e.f) := by
      refine step rule16 (by omega) (by omega) (by intro h; rcases e.cs with hc|hc <;> rw [hc] at h <;> exact absurd h (by decide)) ?_ ?_ ?_
      · simp only [V, put, hv, ite_true]

      · simp <;> omega
      · funext i
        simp only [V, put, hv, ite_true]
        split_ifs <;> first | rfl | omega | exact e.ink _ (by omega) (by omega) | exact (e.ink _ (by omega) (by omega)).symm
    exact (((head.add w0).add w1).add (startRun e (m+1) (by omega) (by omega))).time (by omega)

lemma trace (e : E) (z : Z) :
    ∃ w : ℕ → Z, w 0 = z ∧ ∀ t u, Run e t z u →
      w t = u ∧ ∀ i < t, tick e (w i) = some (w (i+1)) ∧ OK e (w i) := by
  let w : ℕ → Z := Nat.rec z (fun _ s => (tick e s).getD s)
  let P := fun (t : ℕ) (u : Z) => w t = u ∧ ∀ i < t, tick e (w i) = some (w (i+1)) ∧ OK e (w i)
  have extend : ∀ {k s u}, Run e k s u → ∀ t, P t s → P (t+k) u := by
    intro k s u run
    induction run with
    | nil => exact fun _ h => h
    | @one s u eq ok =>
      intro t h
      have wt := h.1
      have wn : w (t+1) = u := by
        change (tick e (w t)).getD (w t) = u
        rw [wt, eq]
        rfl
      refine ⟨wn, fun i hi => ?_⟩
      by_cases it : i = t
      · subst i
        rw [wn, wt]
        exact ⟨eq,ok⟩
      exact h.2 _ (by omega)
    | add _ _ ih jh =>
      intro t h
      rw [← Nat.add_assoc]
      exact jh _ (ih _ h)
  refine ⟨w,rfl,fun t u h => ?_⟩
  have hx := extend h 0 ⟨rfl,fun i hi => by omega⟩
  rw [zero_add] at hx
  exact hx

lemma divisor (n d : ℕ) (h : d ≤ n) : d ∣ n-d ↔ d ∣ n := by
  have a := Nat.dvd_add_self_right (m := d) (n := n-d)
  rw [Nat.sub_add_cancel h] at a
  exact a.symm

lemma largest (n j b h D : ℕ) (hj : 1 ≤ j) (hn : j < n)
    (eq : D = if j ∣ (n-j-b+h) then j else Nat.findGreatest (fun k => k ∣ n) (j-1)) :
    1 ≤ D ∧ D ≤ j ∧ ∀ d, D ≤ d → d ≤ j →
      ((if d = j then d ∣ n-j-b+h else d ∣ n) ↔ d = D) := by
  split at eq
  next hgood =>
    refine ⟨by omega,by omega,fun d hd hd' => ?_⟩
    have : d = j := by omega
    subst d
    simp [eq, hgood]
  next hbad =>
    have j2 : 2 ≤ j := by
      by_contra h'
      rw [show j = 1 by omega] at hbad
      exact hbad (one_dvd _)
    have spec := (Nat.findGreatest_eq_iff.mp eq.symm)
    have hd : 1 ≤ D := by
      by_contra hh
      exact spec.2.2 (show D < 1 by omega) (by omega) (one_dvd _)
    have hlt := spec.1
    refine ⟨hd, by omega,fun d h₁ h₂ => ?_⟩
    split
    next he => subst d; exact iff_of_false hbad (by omega)
    next he =>
      constructor
      · intro hdiv
        by_contra hne
        exact spec.2.2 (show D < d by omega) (by omega) hdiv
      · rintro rfl
        exact spec.2.1 (by omega)

lemma proper (n D : ℕ) (hd : 1 ≤ D) (hn : D < n)
    (spec : ∀ d, D ≤ d → d < n → (d ∣ n ↔ d = D)) :
    D = n / n.minFac ∧ (n.Prime ↔ D = 1) := by
  have hdiv := (spec D le_rfl hn).mpr rfl
  have maxD : ∀ d, d < n → d ∣ n → d ≤ D := by
    intro d lt dv
    by_contra! h
    exact h.ne ((spec d h.le lt).mp dv).symm
  have hmin := (Nat.minFac_prime (n := n) (by omega)).two_le
  constructor
  · apply le_antisymm
    · obtain ⟨k, hk⟩ := hdiv
      have k2 : 2 ≤ k := by
        by_contra! hk'
        interval_cases k <;> simp at hk <;> omega
      have hmk := Nat.minFac_le_of_dvd k2 (show k ∣ n from ⟨D,by rw [hk, Nat.mul_comm]⟩)
      apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr
      exact (Nat.mul_le_mul_left D hmk).trans_eq hk.symm
    · apply maxD _ (Nat.div_lt_self (by omega) hmin)
      exact ⟨n.minFac, (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩
  · constructor
    · exact fun hp => (Nat.prime_def_lt.mp hp).2 D hn hdiv
    · intro he
      apply Nat.prime_def_lt'.mpr
      exact ⟨by omega,fun d h2 lt dv => by have := maxD d lt dv; omega⟩

lemma residue (d z : ℕ) (hd : 1 ≤ d) :
    (z % d+1 = d ↔ d ∣ z+1) := by
  have eq : d ∣ z+1 ↔ d ∣ z % d+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  rw [eq]
  constructor
  · intro h
    rw [h]
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < z % d+1) h
    have := Nat.mod_lt z hd
    omega

lemma chain (e : E) (D j : ℕ) (z : Z) (g k o : ℕ → Z)
    (a cost r : ℕ → ℕ) (hd : D ≤ j)
    (base : Run e (a j) z (g j))
    (rounds : ∀ d, D ≤ d → d ≤ j →
      Run e (cost d) (g d) (k d) ∧ Run e (r d+1) (k d) (o d))
    (next : ∀ d, D ≤ d → d < j →
      a d = a (d+1) + cost (d+1) + r (d+1) + 1 + (r (d+1)+5) ∧
      Run e (r (d+1)+5) (o (d+1)) (g d))
    (blank : ∀ d, D ≤ d → d ≤ j → ((o d).2.2 (o d).2.1 = false ↔ d = D)) :
    ∃ w : ℕ → Z, w 0 = z ∧
      (∀ t < a D + cost D + r D + 1, tick e (w t) = some (w (t+1)) ∧ OK e (w t)) ∧
      ∀ d, D ≤ d → d ≤ j →
        w (a d) = g d ∧ w (a d + cost d) = k d ∧ w (a d + cost d + r d + 1) = o d ∧
        a d + cost d + r d + 1 ≤ a D + cost D + r D + 1 ∧
        ((o d).2.2 (o d).2.1 = false ↔ d = D) := by
  obtain ⟨w, wz, record⟩ := trace e z
  have paths : ∀ d, D ≤ d → d ≤ j → Run e (a d) z (g d) ∧
      Run e (a d + cost d) z (k d) ∧ Run e (a d + cost d + r d + 1) z (o d) := by
    intro d low high
    induction high using Nat.decreasingInduction with
    | self =>
      obtain ⟨u,v⟩ := rounds _ hd le_rfl
      exact ⟨base,base.add u,((base.add u).add v).time (by omega)⟩
    | of_succ d lt ih =>
      obtain ⟨eq, h⟩ := next d low lt
      have start := ((ih (by omega)).2.2.add h).time eq.symm
      obtain ⟨u,v⟩ := rounds d low lt.le
      exact ⟨start,start.add u,((start.add u).add v).time (by omega)⟩
  refine ⟨w,wz,(record _ _ (paths D le_rfl hd).2.2).2,fun d low high => ?_⟩
  obtain ⟨u,v,s⟩ := paths d low high
  refine ⟨(record _ _ u).1,(record _ _ v).1,(record _ _ s).1,?_,blank _ low high⟩
  clear u v s
  induction d, low using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have eq := (next d h high).1
    have := ih (by omega)
    omega

end TmTFG

open TmTFG

theorem Conjectures.Goldbach.TmTrailingFactorGates : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (r v split : Bool),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b d : Bool) (s : Fin 18) => some (b,d,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,d,s) =>
        (s,z.2.1 + (if d then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let u : Fin 18 := if split then 13 else 10
    let c : Fin 18 := if split then 15 else 3
    (v = true → split = true) →
    T 0 r = a true true 0 → T 0 (!r) = a v true 10 →
    T 1 false = a true false 1 → T 1 true = a true true 12 →
    T 3 true = a true false 16 →
    T 4 true = a false false 6 →
    T 5 false = a false true 12 → T 5 true = a false true 5 →
    T 6 false = a true false 6 → T 6 true = a (!r) false 7 →
    T 7 false = a r false 8 → T 7 true = a r false 7 →
    T 8 false = a false true 0 → T 8 true = a false true 11 →
    T 9 true = a true true 4 →
    T 10 false = a (!v) true 3 → T 10 true = a (!v) true u →
    T 11 r = a true true 11 → T 11 (!r) = a true true 5 →
    T 12 false = a false false 1 → T 12 true = a false false 6 →
    T u false = a true true c → T u true = a true true u →
    T 14 true = a false true 9 → T c true = a true false 16 →
    T 16 false = (if v then a true false 14 else a false true 9) →
    T 16 true = a true false 16 →
    ∀ (x : ℤ) (n j : ℕ) (f : ℤ → Bool) (inside : Bool) (b h : ℕ),
    1 ≤ j → j < n → b < n-j → h < j →
    (inside = false → b = 0 ∧ h = 0) →
    f (x-1) = false → f (x+n+1) = false →
    (∀ i : ℤ, x ≤ i → i ≤ x+n → f i = true) →
    let D := if j ∣ (n-j-b+h) then j else Nat.findGreatest (fun k => k ∣ n) (j-1)
    let m := fun d : ℕ => x+((n-d : ℕ) : ℤ)
    let l := fun d : ℕ => if d = j then b else 0
    let a₀ := fun d : ℕ => if d = j then h else 0
    let aᵢ := fun d i : ℕ => (a₀ d+i) % d
    let last := fun d : ℕ => n-d-1-l d
    let rem := fun d : ℕ => aᵢ d (last d)
    let cost := fun d : ℕ =>
      (∑ i ∈ Finset.range (last d),
        (2*(l d+i)+2*aᵢ d i+8+(if aᵢ d i+1 = d then 2 else 0))) + 2*(n-d) + 3
    let atG := fun d : ℕ =>
      (if inside then 0 else 3) + ∑ k ∈ Finset.Ico (d+1) (j+1), (cost k + 2*rem k + 6)
    let atK := fun d : ℕ => atG d + cost d
    let gate := fun d : ℕ => atK d + rem d + 1
    let zG := fun d : ℕ => ((6, m d, fun i =>
      if i = m d-1-(l d : ℤ) ∨ i = m d+1+(a₀ d : ℤ) then false else f i) : Z)
    let zK := fun d : ℕ => ((10, m d+1, fun i =>
      if i = m d then v else if i = m d+1+(rem d : ℤ) then false else f i) : Z)
    let zOut := fun d : ℕ =>
      ((if rem d = 0 then 3 else c, m d+2+(rem d : ℤ),
        fun i => if i = m d+(if v then 1 else 0 : ℤ) then false else f i) : Z)
    1 ≤ D ∧ D ≤ j ∧ 0 < gate D ∧
    (inside = false → j = n-1 → D = n / n.minFac ∧ (n.Prime ↔ D = 1)) ∧
    (zOut D).1 = (if D = 1 then 3 else c) ∧ (zOut D).2.1 = x+n+1 ∧
    ∃ w : ℕ → Z, w 0 = (if inside then zG j else (14,m j-1,f)) ∧
      (∀ t : ℕ, t < gate D →
        let z := w t
        tick z = some (w (t+1)) ∧ x-1 ≤ z.2.1 ∧ z.2.1 ≤ x+n+1 ∧
        (z.1 = 3 ∨ z.1 = c → z.2.2 z.2.1 = true)) ∧
      ∀ d : ℕ, D ≤ d → d ≤ j →
        w (atG d) = zG d ∧ w (atK d) = zK d ∧ w (gate d) = zOut d ∧
        gate d ≤ gate D ∧ ((zOut d).2.2 (zOut d).2.1 = false ↔ d = D)) := by
  intro T r v split Z' a tick' u c _ t0 t0e t1 t1e t3 t4 t5e t5 t6 t6e t7e t7
    t8e t8 t9 t10e t10 t11 t11e t12e t12 tue tu t14 tc t16e t16
    x n j f inside b h hj hn hb hh clean left right ink
    D m l a₀ aᵢ last rem cost atG atK gate zG zK zOut
  let e : E := ⟨T,r,v,u,c,x,x+n,f,by unfold c; split <;> simp,
    by unfold u; split <;> simp,left,right,ink,t0,t0e,t1,t1e,t3,t4,t5,t5e,t6,t6e,t7,t7e,
    t8,t8e,t9,t10,t10e,t11,t11e,t12,t12e,tu,tue,t14,tc,t16,t16e⟩
  obtain ⟨hD,hDj,spec⟩ := largest n j b h D hj hn rfl
  have bounds (d : ℕ) (low : D ≤ d) (high : d ≤ j) :
      l d < n-d ∧ a₀ d < d ∧ rem d < d ∧ e.x < m d ∧ m d + d = e.y := by
    have rlt : rem d < d := Nat.mod_lt _ (by omega)
    change _ ∧ _ ∧ _ ∧ x < m d ∧ m d + d = x+n
    unfold m l a₀
    split <;> omega
  have hit (d : ℕ) (low : D ≤ d) (high : d ≤ j) : rem d + 1 = d ↔ d = D := by
    have bl := (bounds d low high).1
    change (a₀ d + last d) % d + 1 = d ↔ _
    rw [residue _ _ (by omega), ← spec d low high]
    unfold last
    by_cases eq : d = j
    · subst d
      simp only [a₀, l, ite_true] at bl ⊢
      rw [show h + (n-j-1-b) + 1 = n-j-b+h by omega]
    · simp only [a₀, l, ite_eq_right eq, zero_add]
      rw [show n-d-1-0+1 = n-d by omega, divisor n d (by omega)]
  have finalHit := (hit D le_rfl hDj).mpr rfl
  have ed : m D + D = x+n := (bounds D le_rfl hDj).2.2.2.2
  refine ⟨hD,hDj,Nat.succ_pos _,?_,?_,?_,?_⟩
  · intro hi hj'
    obtain ⟨eb,eh⟩ := clean hi
    apply proper n D hD (by omega)
    intro d low high
    have hs := spec d low (by omega)
    rw [← hs]
    split
    next he =>
      subst d
      rw [eb,eh,Nat.sub_zero,Nat.add_zero,divisor n j hn.le]
    next => rfl
  · change (if rem D = 0 then (3 : S) else c) = _
    simp only [show rem D = 0 ↔ D = 1 by omega]
  · change m D + 2 + (rem D : ℤ) = x+n+1
    omega
  refine chain e D j (if inside then zG j else (14,m j-1,f)) zG zK zOut atG cost rem hDj ?_ ?_ ?_ ?_
  · have start : atG j = (if inside then 0 else 3) := by simp [atG]
    rw [start]
    cases hi : inside
    · obtain ⟨eb,eh⟩ := clean hi
      have lg : l j = 0 := by simp [l,eb]
      have ag : a₀ j = 0 := by simp [a₀,eh]
      change Run e 3 (14,m j-1,f) (G e (m j) (l j) (a₀ j))
      rw [lg,ag]
      obtain ⟨_,_,_,lo,eq⟩ := bounds j hDj le_rfl
      exact startRun e _ lo (by omega)
    · exact Run.nil _
  · intro d low high
    obtain ⟨bl,al,rl,lo,eq⟩ := bounds d low high
    constructor
    · have he : m d - 1 - l d - last d = e.x := by
        change m d - 1 - l d - last d = x
        unfold m last
        omega
      have run := roundRun e (m d) (l d) (a₀ d) d (last d) he eq al
      have et : l d + last d + 1 = n-d := by unfold last; omega
      rw [et] at run
      exact run
    · exact exitRun e (m d) (rem d) lo (by omega)
  · intro d low high
    constructor
    · unfold atG
      rw [Finset.sum_eq_sum_Ico_succ_bot (show d+1 < j+1 by omega)]
      omega
    · obtain ⟨_,_,rl,lo,eq⟩ := bounds (d+1) (by omega) high
      have miss := mt (hit (d+1) (by omega) high).mp (by omega)
      have lg : l d = 0 := ite_eq_right (by omega)
      have ag : a₀ d = 0 := ite_eq_right (by omega)
      have mg : m d = m (d+1) + 1 := by unfold m; omega
      change Run e _ (O e (m (d+1)) (rem (d+1))) (G e (m d) (l d) (a₀ d))
      rw [lg, ag, mg]
      exact restart e _ _ lo (by omega)
  · intro d low high
    obtain ⟨_,_,rl,lo,eq⟩ := bounds d low high
    change put e.f (m d+(if e.v then 1 else 0 : ℤ)) false (m d+2+rem d) = false ↔ _
    unfold put
    rw [ite_eq_right (by split <;> omega), ← hit d low high]
    by_cases he : rem d + 1 = d
    · rw [show m d+2+rem d = e.y+1 by omega, e.right]
      exact iff_of_true rfl he
    · rw [e.ink _ (by omega) (by omega)]
      exact iff_of_false (by decide) he
