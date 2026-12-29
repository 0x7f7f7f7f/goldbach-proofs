import Mathlib

namespace Triality

variable {K : Type} [Field K]

def quad (x : Fin 8 → K) := x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

def tri (u v z : Fin 8 → K) :=
  u 0 * v 3 * z 7 + u 1 * v 2 * z 7 + u 2 * v 1 * z 7 + u 3 * v 0 * z 7 +
  u 0 * v 5 * z 6 + u 1 * v 4 * z 6 + u 4 * v 1 * z 6 + u 5 * v 0 * z 6 +
  u 0 * v 6 * z 5 + u 2 * v 4 * z 5 + u 4 * v 2 * z 5 + u 6 * v 0 * z 5 +
  u 1 * v 6 * z 4 + u 2 * v 5 * z 4 + u 4 * v 3 * z 4 + u 7 * v 0 * z 4 +
  u 0 * v 7 * z 3 + u 3 * v 4 * z 3 + u 5 * v 2 * z 3 + u 6 * v 1 * z 3 +
  u 1 * v 7 * z 2 + u 3 * v 5 * z 2 + u 5 * v 3 * z 2 + u 7 * v 1 * z 2 +
  u 2 * v 7 * z 1 + u 3 * v 6 * z 1 + u 6 * v 3 * z 1 + u 7 * v 2 * z 1 +
  u 4 * v 7 * z 0 + u 5 * v 6 * z 0 + u 6 * v 5 * z 0 + u 7 * v 4 * z 0

def action (g p q : Fin 4) (d : Bool) (s : K) (v : Fin 8 → K) (t : Fin 8) :=
  let op := fun i j l m : Fin 8 =>
    v t + (if t = i then s * v j else if t = l then s * v m else 0)
  let f := fun i j l m : Fin 8 => if d then op i j l m else op j i m l
  if g = 0 then f 1 2 5 6
  else if g = p then f 0 1 6 7
  else if g = q then f 2 3 4 5
  else f 2 4 3 5

set_option maxHeartbeats 12000000 in
theorem invariance (g : Fin 4) (d : Bool) (s : K) (u v z : Fin 8 → K)
    (two : (2 : K) = 0) :
    tri (action g 2 3 d s u) (action g 3 2 d s v) (action g 1 2 d s z) = tri u v z := by
  fin_cases g <;> cases d <;> norm_num [tri, action]
  · linear_combination (s ^ 1 * u 1 * v 1 * z 7 +
      s ^ 1 * u 0 * v 5 * z 5 +
      s ^ 1 * u 1 * v 4 * z 5 +
      s ^ 1 * u 4 * v 1 * z 5 +
      s ^ 1 * u 5 * v 0 * z 5 +
      s ^ 1 * u 1 * v 5 * z 4 +
      s ^ 1 * u 5 * v 1 * z 3 +
      s ^ 1 * u 1 * v 7 * z 1 +
      s ^ 1 * u 3 * v 5 * z 1 +
      s ^ 1 * u 5 * v 3 * z 1 +
      s ^ 1 * u 7 * v 1 * z 1 +
      s ^ 1 * u 5 * v 5 * z 0) * two
  · linear_combination (s ^ 1 * u 2 * v 2 * z 7 +
      s ^ 1 * u 0 * v 6 * z 6 +
      s ^ 1 * u 2 * v 4 * z 6 +
      s ^ 1 * u 4 * v 2 * z 6 +
      s ^ 1 * u 6 * v 0 * z 6 +
      s ^ 1 * u 2 * v 6 * z 4 +
      s ^ 1 * u 6 * v 2 * z 3 +
      s ^ 1 * u 2 * v 7 * z 2 +
      s ^ 1 * u 3 * v 6 * z 2 +
      s ^ 1 * u 6 * v 3 * z 2 +
      s ^ 1 * u 7 * v 2 * z 2 +
      s ^ 1 * u 6 * v 6 * z 0) * two
  · linear_combination (s ^ 1 * u 0 * v 3 * z 6 +
      s ^ 1 * u 1 * v 2 * z 6 +
      s ^ 1 * u 2 * v 1 * z 6 +
      s ^ 1 * u 3 * v 0 * z 6 +
      s ^ 1 * u 2 * v 2 * z 5 +
      s ^ 1 * u 2 * v 3 * z 4 +
      s ^ 1 * u 3 * v 2 * z 3 +
      s ^ 1 * u 3 * v 3 * z 2 +
      s ^ 1 * u 2 * v 7 * z 0 +
      s ^ 1 * u 3 * v 6 * z 0 +
      s ^ 1 * u 6 * v 3 * z 0 +
      s ^ 1 * u 7 * v 2 * z 0) * two
  · linear_combination (s ^ 1 * u 0 * v 5 * z 7 +
      s ^ 1 * u 1 * v 4 * z 7 +
      s ^ 1 * u 4 * v 1 * z 7 +
      s ^ 1 * u 5 * v 0 * z 7 +
      s ^ 1 * u 4 * v 4 * z 5 +
      s ^ 1 * u 4 * v 5 * z 4 +
      s ^ 1 * u 5 * v 4 * z 3 +
      s ^ 1 * u 5 * v 5 * z 2 +
      s ^ 1 * u 4 * v 7 * z 1 +
      s ^ 1 * u 5 * v 6 * z 1 +
      s ^ 1 * u 6 * v 5 * z 1 +
      s ^ 1 * u 7 * v 4 * z 1) * two
  · linear_combination (s ^ 1 * u 0 * v 2 * z 7 +
      s ^ 1 * u 0 * v 4 * z 6 +
      s ^ 1 * u 0 * v 6 * z 4 +
      s ^ 1 * u 2 * v 4 * z 4 +
      s ^ 1 * u 4 * v 2 * z 4 +
      s ^ 1 * u 6 * v 0 * z 4 +
      s ^ 1 * u 0 * v 7 * z 2 +
      s ^ 1 * u 3 * v 4 * z 2 +
      s ^ 1 * u 5 * v 2 * z 2 +
      s ^ 1 * u 6 * v 1 * z 2 +
      s ^ 1 * u 6 * v 2 * z 1 +
      s ^ 1 * u 6 * v 4 * z 0) * two
  · linear_combination (s ^ 1 * u 1 * v 3 * z 7 +
      s ^ 1 * u 1 * v 5 * z 6 +
      s ^ 1 * u 1 * v 6 * z 5 +
      s ^ 1 * u 2 * v 5 * z 5 +
      s ^ 1 * u 4 * v 3 * z 5 +
      s ^ 1 * u 7 * v 0 * z 5 +
      s ^ 1 * u 1 * v 7 * z 3 +
      s ^ 1 * u 3 * v 5 * z 3 +
      s ^ 1 * u 5 * v 3 * z 3 +
      s ^ 1 * u 7 * v 1 * z 3 +
      s ^ 1 * u 7 * v 3 * z 1 +
      s ^ 1 * u 7 * v 5 * z 0) * two
  · linear_combination (s ^ 1 * u 2 * v 0 * z 7 +
      s ^ 1 * u 4 * v 0 * z 6 +
      s ^ 1 * u 0 * v 6 * z 3 +
      s ^ 1 * u 2 * v 4 * z 3 +
      s ^ 1 * u 4 * v 2 * z 3 +
      s ^ 1 * u 6 * v 0 * z 3 +
      s ^ 1 * u 1 * v 6 * z 2 +
      s ^ 1 * u 2 * v 5 * z 2 +
      s ^ 1 * u 4 * v 3 * z 2 +
      s ^ 1 * u 7 * v 0 * z 2 +
      s ^ 1 * u 2 * v 6 * z 1 +
      s ^ 1 * u 4 * v 6 * z 0) * two
  · linear_combination (s ^ 1 * u 3 * v 1 * z 7 +
      s ^ 1 * u 5 * v 1 * z 6 +
      s ^ 1 * u 0 * v 7 * z 5 +
      s ^ 1 * u 3 * v 4 * z 5 +
      s ^ 1 * u 5 * v 2 * z 5 +
      s ^ 1 * u 6 * v 1 * z 5 +
      s ^ 1 * u 1 * v 7 * z 4 +
      s ^ 1 * u 3 * v 5 * z 4 +
      s ^ 1 * u 5 * v 3 * z 4 +
      s ^ 1 * u 7 * v 1 * z 4 +
      s ^ 1 * u 3 * v 7 * z 1 +
      s ^ 1 * u 5 * v 7 * z 0) * two

def mat (c : K) (x : Fin 8 → K) : Fin 8 → K :=
  ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]

set_option maxHeartbeats 2000000 in
theorem iterates (c : K) (x : Fin 8 → K) (two : (2 : K) = 0) :
    quad (mat c x) = c * x 6 ^ 2 + (x 0 + c * x 7) * x 5 + x 1 * (x 3 + x 4) + x 2 ^ 2 ∧
    quad (mat c (mat c x)) = c * x 5 ^ 2 + x 1 ^ 2 ∧
    quad (mat c (mat c (mat c x))) = c * (x 3 + x 4) ^ 2 + (x 0 + c * x 7) ^ 2 := by
  have h (y : K) : y + y = 0 := by rw [← two_mul, two, zero_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp [quad, mat, Matrix.cons_val, h] <;> ring


abbrev Word (K : Type) := List (Fin 4 × Bool × K)

def act (p q : Fin 4) (w : Word K) (x : Fin 8 → K) :=
  w.foldr (fun g => action g.1 p q g.2.1 g.2.2) x

theorem actTri (w : Word K) (x y z : Fin 8 → K) (two : (2 : K) = 0) :
    tri (act 2 3 w x) (act 3 2 w y) (act 1 2 w z) = tri x y z := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [act, List.foldr_cons, invariance _ _ _ _ _ _ two]
    exact ih

def root (s : K) (a b c d : Fin 8) (v : Fin 8 → K) (i : Fin 8) :=
  v i + (if i = a then s * v b else if i = c then s * v d else 0)

theorem actionRoot (g p q : Fin 4) (d : Bool) (s : K) :
    ∃ a b : Fin 8, a ≠ b ∧ a ≠ 7 - b ∧ b ≠ 7 - b ∧ a ≠ 7 - a ∧
      action g p q d s = root s a b (7 - b) (7 - a) := by
  cases d <;> by_cases h : g = 0
  · exact ⟨2,1,by decide,by decide,by decide,by decide,by simp [action, h, root, funext_iff]⟩
  · by_cases i : g = p
    · subst p; exact ⟨1,0,by decide,by decide,by decide,by decide,by simp [action, h, root, funext_iff]⟩
    by_cases j : g = q
    · subst q; exact ⟨3,2,by decide,by decide,by decide,by decide,by simp [action, h, i, root, funext_iff]⟩
    · exact ⟨4,2,by decide,by decide,by decide,by decide,by simp [action, h, i, j, root, funext_iff]⟩
  · exact ⟨1,2,by decide,by decide,by decide,by decide,by simp [action, h, root, funext_iff]⟩
  · by_cases i : g = p
    · subst p; exact ⟨0,1,by decide,by decide,by decide,by decide,by simp [action, h, root, funext_iff]⟩
    by_cases j : g = q
    · subst q; exact ⟨2,3,by decide,by decide,by decide,by decide,by simp [action, h, i, root, funext_iff]⟩
    · exact ⟨2,4,by decide,by decide,by decide,by decide,by simp [action, h, i, j, root, funext_iff]⟩

theorem stepInv (g p q : Fin 4) (d : Bool) (s : K) (x : Fin 8 → K) (two : (2 : K) = 0) :
    action g p q d s (action g p q d s x) = x := by
  obtain ⟨a,b,hab,_,hb,ha,he⟩ := actionRoot g p q d s
  have hn : 7 - a ≠ 7 - b := (show ∀ i j : Fin 8, i ≠ j → 7 - i ≠ 7 - j by decide) a b hab
  have hz (r : K) : r + r = 0 := by rw [← two_mul, two, zero_mul]
  rw [he]
  funext i
  simp only [root, if_neg (Ne.symm hab), if_neg hb, if_neg (Ne.symm ha), if_neg hn, add_zero,
    hz, add_assoc]

set_option maxHeartbeats 3000000 in
theorem stepQuad (g p q : Fin 4) (d : Bool) (s : K) (x : Fin 8 → K) (two : (2 : K) = 0) :
    quad (action g p q d s x) = quad x := by
  cases d <;> by_cases h : g = 0
  · norm_num [quad, action, h]
    linear_combination (s * x 1 * x 5) * two
  · by_cases hi : g = p
    · subst p; norm_num [quad, action, h]
      linear_combination (s * x 0 * x 6) * two
    by_cases hj : g = q
    · subst q; norm_num [quad, action, h, hi]
      linear_combination (s * x 2 * x 4) * two
    · norm_num [quad, action, h, hi, hj]
      linear_combination (s * x 2 * x 3) * two
  · norm_num [quad, action, h]
    linear_combination (s * x 2 * x 6) * two
  · by_cases hi : g = p
    · subst p; norm_num [quad, action, h]
      linear_combination (s * x 1 * x 7) * two
    by_cases hj : g = q
    · subst q; norm_num [quad, action, h, hi]
      linear_combination (s * x 3 * x 5) * two
    · norm_num [quad, action, h, hi, hj]
      linear_combination (s * x 4 * x 5) * two

theorem actQuad (p q : Fin 4) (w : Word K) (x : Fin 8 → K) (two : (2 : K) = 0) :
    quad (act p q w x) = quad x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [act, List.foldr_cons, stepQuad _ _ _ _ _ _ two]
    exact ih

theorem actInv (p q : Fin 4) (w : Word K) (x : Fin 8 → K) (two : (2 : K) = 0) :
    act p q w.reverse (act p q w x) = x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [act, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      stepInv _ _ _ _ _ _ two]
    exact ih

theorem actAdd (p q : Fin 4) (w : Word K) (x y : Fin 8 → K) :
    act p q w (x + y) = act p q w x + act p q w y := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    change action g.1 p q g.2.1 g.2.2 (act p q w (x+y)) = _
    rw [ih]
    obtain ⟨a,b,_,_,_,_,he⟩ := actionRoot g.1 p q g.2.1 g.2.2
    simp only [act, List.foldr_cons, he]
    funext i
    simp only [root, Pi.add_apply]
    split_ifs <;> ring

theorem actScale (p q : Fin 4) (w : Word K) (t : K) (x : Fin 8 → K) :
    act p q w (t • x) = t • act p q w x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    change action g.1 p q g.2.1 g.2.2 (act p q w (t • x)) = _
    rw [ih]
    obtain ⟨a,b,_,_,_,_,he⟩ := actionRoot g.1 p q g.2.1 g.2.2
    simp only [act, List.foldr_cons, he]
    funext i
    simp only [root, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

end Triality

namespace Triality

variable {k : Type} [Field k]
open HahnSeries

def AtLeast (n : ℤ) (x : LaurentSeries k) := (n : WithTop ℤ) ≤ x.orderTop

variable {x y c : LaurentSeries k} {n m : ℤ}

theorem AtLeast.down (h : AtLeast n x) (le : m ≤ n) : AtLeast m x :=
  le_trans (WithTop.coe_le_coe.mpr le) h

theorem AtLeast.plus (h : AtLeast n x) (g : AtLeast n y) : AtLeast n (x + y) :=
  le_trans (le_min h g) min_orderTop_le_orderTop_add

theorem AtLeast.minus (h : AtLeast n x) (g : AtLeast n y) : AtLeast n (x - y) :=
  le_trans (le_min h g) min_orderTop_le_orderTop_sub

theorem AtLeast.times (h : AtLeast n x) (g : AtLeast m y) : AtLeast (n + m) (x * y) := by
  unfold AtLeast
  rw [orderTop_mul, WithTop.coe_add]
  exact add_le_add h g

theorem oddPair (hc : c.orderTop = ↑(1 : ℤ)) (h : AtLeast n (c * x ^ 2 + y ^ 2)) :
    AtLeast (n / 2) x ∧ AtLeast ((n + 1) / 2) y := by
  have hp : AtLeast n (c * x ^ 2) ∧ AtLeast n (y ^ 2) := by
    unfold AtLeast at *
    rcases lt_trichotomy (c * x ^ 2).orderTop (y ^ 2).orderTop with a|a|a
    · rw [orderTop_add_eq_left a] at h
      exact ⟨h, h.trans a.le⟩
    · rw [sq, sq, orderTop_mul, orderTop_mul, orderTop_mul, hc] at a
      rw [sq, sq, orderTop_mul, orderTop_mul, orderTop_mul, hc]
      generalize x.orderTop = u, y.orderTop = v at a ⊢
      cases u using WithTop.recTopCoe <;> cases v using WithTop.recTopCoe <;>
        simp only [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_eq_coe,
          WithTop.top_add, WithTop.add_top, le_top, WithTop.coe_ne_top, WithTop.top_ne_coe,
          and_self, true_and, and_true] at a ⊢
      all_goals first | contradiction | trivial | omega
    · rw [orderTop_add_eq_right a] at h
      exact ⟨h.trans a.le, h⟩
  unfold AtLeast at hp ⊢
  rw [sq, sq, orderTop_mul, orderTop_mul, orderTop_mul, hc] at hp
  generalize x.orderTop = u, y.orderTop = v at hp ⊢
  cases u using WithTop.recTopCoe <;> cases v using WithTop.recTopCoe <;>
    simp only [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_eq_coe,
          WithTop.top_add, WithTop.add_top, le_top, WithTop.coe_ne_top, WithTop.top_ne_coe,
          and_self, true_and, and_true] at hp ⊢
  all_goals first | contradiction | trivial | omega

set_option maxHeartbeats 2000000 in
theorem localBound (x : Fin 8 → LaurentSeries k) (hc : c.orderTop = ↑(1 : ℤ))
    (hi : ∀ i, AtLeast 0 (x i)) (hn : 2 ≤ n)
    (q : AtLeast n (x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4))
    (q1 : AtLeast n (c * x 6 ^ 2 + (x 0 + c * x 7) * x 5 + x 1 * (x 3 + x 4) + x 2 ^ 2))
    (q2 : AtLeast n (c * x 5 ^ 2 + x 1 ^ 2))
    (q3 : AtLeast n (c * (x 3 + x 4) ^ 2 + (x 0 + c * x 7) ^ 2)) :
    (∀ i, i ≠ 7 → AtLeast 1 (x i)) ∧ (3 ≤ n → AtLeast 1 (x 7)) := by
  obtain ⟨h5', h1'⟩ := oddPair hc q2
  obtain ⟨hz', hy'⟩ := oddPair hc q3
  have h5 := h5'.down (m := 1) (by omega)
  have h1 := h1'.down (m := 1) (by omega)
  have hz := hz'.down (m := 1) (by omega)
  have hy := hy'.down (m := 1) (by omega)
  have a : AtLeast 2 (c * x 6 ^ 2 + x 2 ^ 2) := by
    convert ((q1.down hn).minus ((hy.times h5).plus (h1.times hz))) using 1
    ring
  obtain ⟨h6, h2⟩ := oddPair hc a
  have h0 : AtLeast 1 (x 0) := by
    have h : AtLeast 1 c := hc.ge
    simpa using hy.minus (h.times (hi 7))
  have h07 : AtLeast 1 (x 0 * x 7) := h0.times (hi 7)
  have h16 : AtLeast 2 (x 1 * x 6) := h1.times h6
  have h25 : AtLeast 2 (x 2 * x 5) := h2.times h5
  have h34 : AtLeast 1 (x 3 * x 4) := by
    simpa using (q.down (m := 1) (by omega)).minus
      ((h07.plus (h16.down (by decide))).plus (h25.down (by decide)))
  have h3 : AtLeast 1 (x 3) := by
    have hs : AtLeast 1 (c * (0 : LaurentSeries k) ^ 2 + x 3 ^ 2) := by
      convert (hz.times (hi 3)).minus h34 using 1 <;> ring
    exact (oddPair hc hs).2
  have h4 : AtLeast 1 (x 4) := by simpa using hz.minus h3
  constructor
  · intro i ne
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact False.elim (ne rfl)
  · intro hn3
    have h : AtLeast 2 (c * x 7 ^ 2 + (0 : LaurentSeries k) ^ 2) := by
      have hy2 := hy'.down (m := 2) (by omega)
      convert ((hy2.times (hi 7)).plus ((h16.plus h25).plus (h3.times h4))).minus
        (q.down hn) using 1 <;> ring
    exact (oddPair hc h).1

end Triality

namespace Triality
open HahnSeries
variable {k : Type} [Field k]

def good (w : Word (LaurentSeries k)) := ∀ g ∈ w, AtLeast 0 g.2.2
def allAt (n : ℤ) (x : (Fin 8 → LaurentSeries k)) := ∀ i, AtLeast n (x i)

theorem az (n : ℤ) : AtLeast n (0 : (LaurentSeries k)) := by simp [AtLeast]
theorem ao : AtLeast 0 (1 : (LaurentSeries k)) := by simp [AtLeast]
theorem no1 : ¬AtLeast 1 (1 : (LaurentSeries k)) := by
  unfold AtLeast
  rw [orderTop_one, ← WithTop.coe_zero, WithTop.coe_le_coe]
  decide

theorem allAct {w : Word (LaurentSeries k)} (hw : good w) (p q : Fin 4) {x : (Fin 8 → LaurentSeries k)} {n : ℤ} (hx : allAt n x) :
    allAt n (act p q w x) := by
  induction w with
  | nil => exact hx
  | cons g w ih =>
    have hg := hw g (by simp)
    have hy := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    obtain ⟨a,b,_,_,_,_,he⟩ := actionRoot g.1 p q g.2.1 g.2.2
    intro i
    change AtLeast n (action g.1 p q g.2.1 g.2.2 (act p q w x) i)
    rw [he]
    apply (hy i).plus
    split_ifs
    · simpa only [zero_add] using hg.times (hy b)
    · simpa only [zero_add] using hg.times (hy (7-a))
    · exact az n

theorem back {w : Word (LaurentSeries k)} (hw : good w) (p q : Fin 4) {x : (Fin 8 → LaurentSeries k)} {n : ℤ}
    (two : (2 : (LaurentSeries k)) = 0) (hx : allAt n (act p q w x)) : allAt n x := by
  have hr : good w.reverse := fun g hg => hw g (List.mem_reverse.mp hg)
  simpa only [actInv p q w x two] using allAct hr p q hx

def lastV (K : Type) [Field K] : Fin 8 → K := ![0,0,0,0,0,0,0,1]
def prevV (K : Type) [Field K] : Fin 8 → K := ![0,0,0,0,0,0,1,0]

def diag (b : Fin 8 → ℤ) (x : (Fin 8 → LaurentSeries k)) := ∀ i, AtLeast (b i) (x i)
def invariant (c : (LaurentSeries k)) (w : Word (LaurentSeries k)) (p q : Fin 4) (b : Fin 8 → ℤ) :=
  ∀ x, diag b x → ∃ y, diag b y ∧ act p q w y = mat c (act p q w x)

theorem diagQ {b : Fin 8 → ℤ} {n : ℤ}
    (hb : ∀ i, n ≤ b i + b (7-i)) {x : (Fin 8 → LaurentSeries k)} (hx : diag b x) : AtLeast n (quad x) := by
  have h (i : Fin 8) := ((hx i).times (hx (7-i))).down (hb i)
  exact (((h 0).plus (h 1)).plus (h 2)).plus (h 3)

theorem high {c : (LaurentSeries k)} {w : Word (LaurentSeries k)} {p q : Fin 4} {b : Fin 8 → ℤ} {n : ℤ}
    (two : (2 : (LaurentSeries k)) = 0) (hc : c.orderTop = ↑(1 : ℤ)) (hw : good w)
    (hs : invariant c w p q b) (hp : ∀ i, 0 ≤ b i)
    (hb : ∀ i, n ≤ b i + b (7-i)) (hn : 2 ≤ n) {x : (Fin 8 → LaurentSeries k)} (hx : diag b x) :
    (∀ i, i ≠ 7 → AtLeast 1 (act p q w x i)) ∧ (3 ≤ n → AtLeast 1 (act p q w x 7)) := by
  obtain ⟨y,hy,ey⟩ := hs x hx
  obtain ⟨z,hz,ez⟩ := hs y hy
  obtain ⟨u,hu,eu⟩ := hs z hz
  have h (v : (Fin 8 → LaurentSeries k)) (hv : diag b v) : AtLeast n (quad (act p q w v)) := by
    rw [actQuad p q w v two]
    exact diagQ hb hv
  have a := h y hy
  have d := h z hz
  have e := h u hu
  obtain ⟨f,g,j⟩ := iterates c (act p q w x) two
  rw [ey, f] at a
  rw [ez, ey, g] at d
  rw [eu, ez, ey, j] at e
  exact localBound _ hc (allAct hw p q (fun i => (hx i).down (hp i))) hn (h x hx) a d e

theorem highEnd {c : (LaurentSeries k)} {w : Word (LaurentSeries k)} {p q : Fin 4} {b : Fin 8 → ℤ} {n : ℤ}
    (two : (2 : (LaurentSeries k)) = 0) (hc : c.orderTop = ↑(1 : ℤ)) (hw : good w)
    (hs : invariant c w p q b) (hp : ∀ i, 0 ≤ b i)
    (hb : ∀ i, n ≤ b i + b (7-i)) (hn : 2 ≤ n) (h7 : b 7 = 0) :
    n ≤ 2 ∧ b 6 ≠ 0 ∧ (∀ i, i ≠ 7 → AtLeast 1 (act p q w (lastV (LaurentSeries k)) i)) ∧
      ¬AtLeast 1 (act p q w (lastV (LaurentSeries k)) 7) := by
  have hl : diag b (lastV (LaurentSeries k)) := by
    intro i
    fin_cases i <;> simp [lastV, Matrix.cons_val, h7, AtLeast]
  obtain ⟨h,h'⟩ := high two hc hw hs hp hb hn hl
  have hunit : ¬AtLeast 1 (act p q w (lastV (LaurentSeries k)) 7) := by
    intro hh
    have a : allAt 1 (act p q w (lastV (LaurentSeries k))) := by
      intro i
      by_cases hi : i = 7
      · exact hi.symm ▸ hh
      exact h i hi
    exact no1 (back hw p q two a 7)
  refine ⟨by have := mt h' hunit; omega, ?_, h, hunit⟩
  intro h6
  have hr : diag b (prevV (LaurentSeries k)) := by
    intro i
    fin_cases i <;> simp [prevV, Matrix.cons_val, h6, AtLeast]
  have g := (high two hc hw hs hp hb hn hr).1
  let s := act p q w (lastV (LaurentSeries k)) 7
  let t := act p q w (prevV (LaurentSeries k)) 7
  have h0 : AtLeast 0 s := allAct hw p q (x := lastV (LaurentSeries k)) (n := 0)
    (fun i => (hl i).down (hp i)) 7
  have g0 : AtLeast 0 t := allAct hw p q (x := prevV (LaurentSeries k)) (n := 0)
    (fun i => (hr i).down (hp i)) 7
  have a : allAt 1 (act p q w (s • prevV (LaurentSeries k) + (-t) • lastV (LaurentSeries k))) := by
    rw [actAdd, actScale, actScale]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
    by_cases hi : i = 7
    · subst i
      change AtLeast 1 (s*t - t*s)
      rw [mul_comm, sub_self]
      exact az 1
    exact (h0.times (g i hi)).minus (g0.times (h i hi))
  have ha := back hw p q two a 6
  simp [prevV, lastV, Matrix.cons_val] at ha
  exact hunit ha


def wt (o p q l : ℤ) : Fin 8 → ℤ :=
  let t := 2 * o + q + l
  ![t + 2 * p, t, q + l, l - q, q - l, -(q + l), -t, -(t + 2 * p)]

def levels (o p q l : ℤ) : Fin 8 → ℤ :=
  ![2*o+q+l+2*p, 2*o+q+l+p, o+q+l+p, o+l+p, o+q+p, o+p, p, 0]

noncomputable def raw (w : Word (LaurentSeries k)) (i j : Fin 4) (o p q l d : ℤ) :=
  Set.range (fun x : {v : (Fin 8 → LaurentSeries k) // ∀ i r, 2 * r < wt o p q l i - d → (v i).coeff r = 0} =>
    act i j w x.val)

noncomputable def shiftV (r : ℤ) (x : (Fin 8 → LaurentSeries k)) := (single r (1 : k)) • x

theorem shiftCancel (r : ℤ) (x : (Fin 8 → LaurentSeries k)) : shiftV (-r) (shiftV r x) = x := by
  unfold shiftV
  rw [smul_smul, single_mul_single, neg_add_cancel, one_mul, single_zero_one, one_smul]

theorem shiftAct (r : ℤ) (x : (Fin 8 → LaurentSeries k)) (w : Word (LaurentSeries k)) (i j : Fin 4) :
    act i j w (shiftV r x) = shiftV r (act i j w x) := actScale _ _ _ _ _

theorem shiftMat (r : ℤ) (x : (Fin 8 → LaurentSeries k)) (c : (LaurentSeries k)) :
    mat c (shiftV r x) = shiftV r (mat c x) := by
  funext i
  fin_cases i <;> simp [shiftV, mat, Matrix.cons_val] <;> ring

theorem shiftAt (r n : ℤ) (x : (LaurentSeries k)) :
    AtLeast n (single r (1 : k) * x) ↔ AtLeast (n - r) x := by
  unfold AtLeast
  rw [orderTop_mul, orderTop_single one_ne_zero]
  generalize x.orderTop = u
  cases u using WithTop.recTopCoe
  · simp
  · rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

theorem shiftDiag {r o p q l d : ℤ} (he : 2*r = 2*o+q+l+2*p+d) (x : (Fin 8 → LaurentSeries k)) :
    diag (levels o p q l) (shiftV r x) ↔
      ∀ i j, 2*j < wt o p q l i - d → (x i).coeff j = 0 := by
  have e (i : Fin 8) (j : ℤ) : j < levels o p q l i - r ↔ 2*j < wt o p q l i - d := by
    fin_cases i <;> simp [wt, levels, Matrix.cons_val] <;> omega
  unfold diag
  simp only [shiftV, Pi.smul_apply, smul_eq_mul, shiftAt]
  simp only [AtLeast, le_orderTop_iff_forall,
    WithTop.coe_lt_coe, e]

theorem normalize {r o p q l d : ℤ} {w : Word (LaurentSeries k)} {i j : Fin 4}
    (he : 2*r = 2*o+q+l+2*p+d) (x : (Fin 8 → LaurentSeries k)) :
    x ∈ raw w i j o p q l d ↔
    ∃ y, diag (levels o p q l) y ∧ act i j w y = shiftV r x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨shiftV r y.val, (shiftDiag he _).mpr y.property, shiftAct ..⟩
  · rintro ⟨y,hy,ey⟩
    have h : shiftV r (shiftV (-r) y) = y := by simpa using shiftCancel (-r) y
    refine ⟨⟨shiftV (-r) y, (shiftDiag he _).mp (h.symm ▸ hy)⟩, ?_⟩
    change act i j w (shiftV (-r) y) = x
    rw [shiftAct, ey, shiftCancel]

theorem toInv {r o p q l d : ℤ} {w : Word (LaurentSeries k)} {i j : Fin 4} {c : (LaurentSeries k)}
    (he : 2*r = 2*o+q+l+2*p+d)
    (hs : ∀ x ∈ raw w i j o p q l d, mat c x ∈ raw w i j o p q l d) :
    invariant c w i j (levels o p q l) := by
  intro x hx
  have e : shiftV r (shiftV (-r) (act i j w x)) = act i j w x := by
    simpa using shiftCancel (-r) (act i j w x)
  have h := (normalize (w := w) (i := i) (j := j) he _).mpr ⟨x,hx,e.symm⟩
  have a := (normalize he _).mp (hs _ h)
  rw [← shiftMat, e] at a
  exact a

set_option maxHeartbeats 2000000 in
theorem highLevels {o p q l : ℤ} {w : Word (LaurentSeries k)} {i j : Fin 4} {c : (LaurentSeries k)}
    (two : (2 : (LaurentSeries k)) = 0) (hc : c.orderTop = ↑(1 : ℤ)) (hw : good w)
    (hs : invariant c w i j (levels o p q l))
    (ho : 0 ≤ o) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hn : 2 ≤ 2*o+q+l+2*p) :
    2*o+q+l+2*p ≤ 2 ∧ p ≠ 0 ∧ (∀ a, a ≠ 7 → AtLeast 1 (act i j w (lastV (LaurentSeries k)) a)) ∧
    ¬AtLeast 1 (act i j w (lastV (LaurentSeries k)) 7) := by
  have pos : ∀ a, 0 ≤ levels o p q l a := by
    intro a
    fin_cases a <;> simp [levels, Matrix.cons_val] <;> omega
  have opp : ∀ a, 2*o+q+l+2*p ≤ levels o p q l a + levels o p q l (7 - a) := by
    intro a
    fin_cases a <;> norm_num [levels, Matrix.cons_val, Fin.reduceSub] <;> omega
  exact highEnd two hc hw hs pos opp hn rfl


def Weak (x : (Fin 8 → LaurentSeries k)) := ∀ i, i ≠ 7 → AtLeast 1 (x i)
def Axis (x : (Fin 8 → LaurentSeries k)) := allAt 0 x ∧ Weak x ∧ ¬AtLeast 1 (x 7)

theorem lastAxis : Axis (lastV (LaurentSeries k)) := by
  refine ⟨?_,?_,no1⟩
  · intro i
    fin_cases i <;> simp [lastV, Matrix.cons_val, AtLeast]
  · intro i h
    fin_cases i <;> first | exact az _ | exact False.elim (h rfl)

theorem unitTimes {s y : (LaurentSeries k)} (h : AtLeast 0 s) (hu : ¬AtLeast 1 s) (n : ℤ) :
    AtLeast n (s * y) ↔ AtLeast n y := by
  unfold AtLeast at *
  rw [orderTop_mul]
  generalize s.orderTop = a at *
  have he : a = 0 := by
    cases a using WithTop.recTopCoe
    · exact False.elim (hu le_top)
    · rw [WithTop.coe_le_coe] at h hu
      rw [← WithTop.coe_zero, WithTop.coe_eq_coe]
      omega
  rw [he, zero_add]

theorem dropTerm {a b : (LaurentSeries k)} {n : ℤ} (h : AtLeast n b) :
    AtLeast n (a+b) ↔ AtLeast n a := by
  exact ⟨fun g => by simpa using g.minus h, fun g => g.plus h⟩

theorem weakIff {w : Word (LaurentSeries k)} (hw : good w) (i j : Fin 4) (two : (2 : (LaurentSeries k)) = 0)
    (ha : Axis (act i j w (lastV (LaurentSeries k)))) {x : (Fin 8 → LaurentSeries k)} (hx : allAt 0 x) :
    Weak (act i j w x) ↔ Weak x := by
  let y := act i j w (lastV (LaurentSeries k))
  let v := act i j w x
  have hv : allAt 0 v := allAct hw i j hx
  constructor
  · intro h a ne
    have b : allAt 1 (act i j w (y 7 • x + (-(v 7)) • lastV (LaurentSeries k))) := by
      rw [actAdd, actScale, actScale]
      intro l
      change AtLeast 1 (y 7 * v l + -(v 7) * y l)
      rw [neg_mul, ← sub_eq_add_neg]
      by_cases he : l = 7
      · subst l
        rw [mul_comm, sub_self]
        exact az _
      exact ((ha.1 7).times (h l he)).minus ((hv 7).times (ha.2.1 l he))
    have z := back hw i j two b a
    change AtLeast 1 (y 7 * x a + -(v 7) * lastV (LaurentSeries k) a) at z
    have e : lastV (LaurentSeries k) a = 0 := by fin_cases a <;> first | rfl | exact False.elim (ne rfl)
    rw [e, mul_zero, add_zero] at z
    exact (unitTimes (ha.1 7) ha.2.2 1).mp z
  · intro h a ne
    have b : allAt 1 (x + (-(x 7)) • lastV (LaurentSeries k)) := by
      intro l
      change AtLeast 1 (x l + -(x 7) * lastV (LaurentSeries k) l)
      by_cases he : l = 7
      · subst l
        simp [lastV, Matrix.cons_val, AtLeast]
      have e : lastV (LaurentSeries k) l = 0 := by fin_cases l <;> first | rfl | exact False.elim (he rfl)
      rw [e,mul_zero,add_zero]
      exact h l he
    have z := allAct hw i j b a
    rw [actAdd, actScale] at z
    change AtLeast 1 (v a + -(x 7) * y a) at z
    rw [neg_mul, ← sub_eq_add_neg] at z
    have f : AtLeast 1 (x 7 * y a) := (hx 7).times (ha.2.1 a ne)
    simpa only [sub_add_cancel] using z.plus f

theorem qtest {x : (Fin 8 → LaurentSeries k)} (hx : Weak x) :
    AtLeast 2 (quad x) ↔ AtLeast 2 (x 0 * x 7) := by
  unfold quad
  rw [dropTerm (n := 2) ((hx 3 (by decide)).times (hx 4 (by decide))),
      dropTerm (n := 2) ((hx 2 (by decide)).times (hx 5 (by decide))),
      dropTerm (n := 2) ((hx 1 (by decide)).times (hx 6 (by decide)))]

theorem sharp {x y : (Fin 8 → LaurentSeries k)} (hy : Axis y) (qy : quad y = 0) (hx : allAt 0 x) (hw : Weak x) :
    AtLeast 2 (quad x) ∧ AtLeast 2 (quad (x+y)) ↔ AtLeast 2 (x 0) := by
  have h0 : AtLeast 2 (y 0) := by
    have t := (qtest hy.2.1).mp (by rw [qy]; exact az _)
    rw [mul_comm] at t
    exact (unitTimes (hy.1 7) hy.2.2 2).mp t
  have hxy : Weak (x+y) := fun a ne => (hw a ne).plus (hy.2.1 a ne)
  rw [qtest hw, qtest hxy, Pi.add_apply, Pi.add_apply, add_mul,
    dropTerm (n := 2) (h0.times ((hx 7).plus (hy.1 7))), mul_add]
  constructor
  · rintro ⟨a,b⟩
    have e : AtLeast 2 (x 0 * y 7) := by simpa using b.minus a
    rw [mul_comm] at e
    exact (unitTimes (hy.1 7) hy.2.2 2).mp e
  · intro h
    exact ⟨h.times (hx 7), (h.times (hx 7)).plus (h.times (hy.1 7))⟩


def Keeps (w : Word (LaurentSeries k)) (i j : Fin 4) (b : Fin 8 → ℤ) :=
  ∀ x : (Fin 8 → LaurentSeries k), allAt 0 x → (diag b (act i j w x) ↔ diag b x)

theorem keepHigh {w : Word (LaurentSeries k)} (hw : good w) (i j : Fin 4) (two : (2 : (LaurentSeries k)) = 0)
    (ha : Axis (act i j w (lastV (LaurentSeries k)))) : Keeps w i j (levels 0 1 0 0) := by
  have h (v : (Fin 8 → LaurentSeries k)) (hv : allAt 0 v) :
      diag (levels 0 1 0 0) v ↔ Weak v ∧ AtLeast 2 (v 0) := by
    constructor
    · intro a
      refine ⟨?_, a 0⟩
      intro l ne
      fin_cases l <;> first | exact False.elim (ne rfl) | apply (a _).down <;> decide
    · rintro ⟨b,c⟩ l
      fin_cases l <;> first | exact c | exact hv 7 | exact b _ (by decide)
  intro x hx
  have he : quad (lastV (LaurentSeries k)) = 0 := by simp [quad, lastV, Matrix.cons_val]
  have hp : quad (act i j w (lastV (LaurentSeries k))) = 0 := (actQuad i j w _ two).trans he
  have hv := allAct hw i j hx
  rw [h _ hv, h _ hx]
  have e := weakIff hw i j two ha hx
  by_cases a : Weak x
  · refine and_congr e ?_
    rw [← sharp ha hp hv (e.mpr a), ← sharp lastAxis he hx a, ← actAdd,
      actQuad i j w _ two, actQuad i j w _ two]
  · simp [e, a]

theorem keepRaw {r o p q l d : ℤ} {w : Word (LaurentSeries k)} {i j : Fin 4}
    (he : 2*r = 2*o+q+l+2*p+d) (two : (2 : (LaurentSeries k)) = 0) (hw : good w)
    (ho : 0 ≤ o) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (h : Keeps w i j (levels o p q l)) : raw w i j o p q l d = raw [] i j o p q l d := by
  have hy {y : (Fin 8 → LaurentSeries k)} (a : diag (levels o p q l) y) : allAt 0 y := by
    intro t
    apply (a t).down
    fin_cases t <;> simp [levels, Matrix.cons_val] <;> omega
  ext x
  rw [normalize he, normalize he]
  constructor
  · rintro ⟨y,hb,ey⟩
    exact ⟨act i j w y, (h y (hy hb)).mpr hb, ey⟩
  · rintro ⟨y,hb,ey⟩
    have hr : good w.reverse := fun g hg => hw g (List.mem_reverse.mp hg)
    have e : act i j w (act i j w.reverse y) = y := by
      simpa only [List.reverse_reverse] using actInv i j w.reverse y two
    refine ⟨act i j w.reverse y, (h _ (allAct hr i j (hy hb))).mp ?_, e.trans ey⟩
    rw [e]
    exact hb

theorem keepZero {w : Word (LaurentSeries k)} (hw : good w) (i j : Fin 4) : Keeps w i j (levels 0 0 0 0) := by
  have h (x : (Fin 8 → LaurentSeries k)) (hx : allAt 0 x) : diag (levels 0 0 0 0) x := by
    intro a
    fin_cases a <;> exact hx _
  exact fun x hx => iff_of_true (h _ (allAct hw i j hx)) (h x hx)


noncomputable def test (a b : Fin 8) (x y : (Fin 8 → LaurentSeries k)) :=
  x 0 * y b + x 1 * y 2 + x 2 * y 1 + x a * y 0

theorem transfer {w : Word (LaurentSeries k)} {i j p q : Fin 4} {b : Fin 8 → ℤ}
    {f : ((Fin 8 → LaurentSeries k)) → ((Fin 8 → LaurentSeries k)) → (LaurentSeries k)} (hw : good w) (two : (2 : (LaurentSeries k)) = 0)
    (he : ∀ x y, allAt 0 x → allAt 0 y →
      (AtLeast 1 (f (act i j w x) (act p q w y)) ↔ AtLeast 1 (f x y)))
    (hd : ∀ x, allAt 0 x → (diag b x ↔ ∀ y, allAt 0 y → AtLeast 1 (f x y))) :
    Keeps w i j b := by
  intro x hx
  rw [hd _ (allAct hw i j hx), hd _ hx]
  constructor
  · intro h y hy
    exact (he x y hx hy).mp (h _ (allAct hw p q hy))
  · intro h y hy
    have hr : good w.reverse := fun g hg => hw g (List.mem_reverse.mp hg)
    have a := allAct hr p q hy
    have e := (he x _ hx a).mpr (h _ a)
    have t : act p q w (act p q w.reverse y) = y := by
      simpa only [List.reverse_reverse] using actInv p q w.reverse y two
    rw [t] at e
    exact e

theorem kernel44 (x : (Fin 8 → LaurentSeries k)) (hx : allAt 0 x) :
    diag (levels 0 0 1 0) x ↔ ∀ y, allAt 0 y → AtLeast 1 (test 4 4 x y) := by
  constructor
  · intro h y hy
    have h0 : AtLeast 1 (x 0 * y 4) := (h 0).times (hy 4)
    have h1 : AtLeast 1 (x 1 * y 2) := (h 1).times (hy 2)
    have h2 : AtLeast 1 (x 2 * y 1) := (h 2).times (hy 1)
    have h3 : AtLeast 1 (x 4 * y 0) := (h 4).times (hy 0)
    exact ((h0.plus h1).plus h2).plus h3
  · intro h i
    have h0 := h ![0,0,0,0,1,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h1 := h ![0,0,1,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h2 := h ![0,1,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h4 := h ![1,0,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    simp [test, Matrix.cons_val] at h0 h1 h2 h4
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact hx _

theorem kernel43 (x : (Fin 8 → LaurentSeries k)) (hx : allAt 0 x) :
    diag (levels 0 0 1 0) x ↔ ∀ y, allAt 0 y → AtLeast 1 (test 4 3 x y) := by
  constructor
  · intro h y hy
    have h0 : AtLeast 1 (x 0 * y 3) := (h 0).times (hy 3)
    have h1 : AtLeast 1 (x 1 * y 2) := (h 1).times (hy 2)
    have h2 : AtLeast 1 (x 2 * y 1) := (h 2).times (hy 1)
    have h3 : AtLeast 1 (x 4 * y 0) := (h 4).times (hy 0)
    exact ((h0.plus h1).plus h2).plus h3
  · intro h i
    have h0 := h ![0,0,0,1,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h1 := h ![0,0,1,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h2 := h ![0,1,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h4 := h ![1,0,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    simp [test, Matrix.cons_val] at h0 h1 h2 h4
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact hx _

theorem kernel33 (x : (Fin 8 → LaurentSeries k)) (hx : allAt 0 x) :
    diag (levels 0 0 0 1) x ↔ ∀ y, allAt 0 y → AtLeast 1 (test 3 3 x y) := by
  constructor
  · intro h y hy
    have h0 : AtLeast 1 (x 0 * y 3) := (h 0).times (hy 3)
    have h1 : AtLeast 1 (x 1 * y 2) := (h 1).times (hy 2)
    have h2 : AtLeast 1 (x 2 * y 1) := (h 2).times (hy 1)
    have h3 : AtLeast 1 (x 3 * y 0) := (h 3).times (hy 0)
    exact ((h0.plus h1).plus h2).plus h3
  · intro h i
    have h0 := h ![0,0,0,1,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h1 := h ![0,0,1,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h2 := h ![0,1,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h3 := h ![1,0,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    simp [test, Matrix.cons_val] at h0 h1 h2 h3
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact hx _

theorem kernel34 (x : (Fin 8 → LaurentSeries k)) (hx : allAt 0 x) :
    diag (levels 0 0 0 1) x ↔ ∀ y, allAt 0 y → AtLeast 1 (test 3 4 x y) := by
  constructor
  · intro h y hy
    have h0 : AtLeast 1 (x 0 * y 4) := (h 0).times (hy 4)
    have h1 : AtLeast 1 (x 1 * y 2) := (h 1).times (hy 2)
    have h2 : AtLeast 1 (x 2 * y 1) := (h 2).times (hy 1)
    have h3 : AtLeast 1 (x 3 * y 0) := (h 3).times (hy 0)
    exact ((h0.plus h1).plus h2).plus h3
  · intro h i
    have h0 := h ![0,0,0,0,1,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h1 := h ![0,0,1,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h2 := h ![0,1,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    have h3 := h ![1,0,0,0,0,0,0,0] (by
      intro r; fin_cases r <;> simp [Matrix.cons_val, AtLeast])
    simp [test, Matrix.cons_val] at h0 h1 h2 h3
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact hx _

set_option maxHeartbeats 4000000 in
theorem probe0 (u v z : (Fin 8 → LaurentSeries k)) (hu : Axis u) (hv : allAt 0 v) (hz : allAt 0 z) :
    AtLeast 1 (tri u v z) ↔ AtLeast 1 (test 4 4 v z) := by
  let rest := u 0 * v 3 * z 7 +
    u 1 * v 2 * z 7 +
    u 2 * v 1 * z 7 +
    u 3 * v 0 * z 7 +
    u 0 * v 5 * z 6 +
    u 1 * v 4 * z 6 +
    u 4 * v 1 * z 6 +
    u 5 * v 0 * z 6 +
    u 0 * v 6 * z 5 +
    u 2 * v 4 * z 5 +
    u 4 * v 2 * z 5 +
    u 6 * v 0 * z 5 +
    u 1 * v 6 * z 4 +
    u 2 * v 5 * z 4 +
    u 4 * v 3 * z 4 +
    u 0 * v 7 * z 3 +
    u 3 * v 4 * z 3 +
    u 5 * v 2 * z 3 +
    u 6 * v 1 * z 3 +
    u 1 * v 7 * z 2 +
    u 3 * v 5 * z 2 +
    u 5 * v 3 * z 2 +
    u 2 * v 7 * z 1 +
    u 3 * v 6 * z 1 +
    u 6 * v 3 * z 1 +
    u 4 * v 7 * z 0 +
    u 5 * v 6 * z 0 +
    u 6 * v 5 * z 0
  have hr : AtLeast 1 rest := by
    unfold rest
    refine AtLeast.plus ?_ (((hu.2.1 6 (by decide)).times (hv 5)).times (hz 0))
    refine AtLeast.plus ?_ (((hu.2.1 5 (by decide)).times (hv 6)).times (hz 0))
    refine AtLeast.plus ?_ (((hu.2.1 4 (by decide)).times (hv 7)).times (hz 0))
    refine AtLeast.plus ?_ (((hu.2.1 6 (by decide)).times (hv 3)).times (hz 1))
    refine AtLeast.plus ?_ (((hu.2.1 3 (by decide)).times (hv 6)).times (hz 1))
    refine AtLeast.plus ?_ (((hu.2.1 2 (by decide)).times (hv 7)).times (hz 1))
    refine AtLeast.plus ?_ (((hu.2.1 5 (by decide)).times (hv 3)).times (hz 2))
    refine AtLeast.plus ?_ (((hu.2.1 3 (by decide)).times (hv 5)).times (hz 2))
    refine AtLeast.plus ?_ (((hu.2.1 1 (by decide)).times (hv 7)).times (hz 2))
    refine AtLeast.plus ?_ (((hu.2.1 6 (by decide)).times (hv 1)).times (hz 3))
    refine AtLeast.plus ?_ (((hu.2.1 5 (by decide)).times (hv 2)).times (hz 3))
    refine AtLeast.plus ?_ (((hu.2.1 3 (by decide)).times (hv 4)).times (hz 3))
    refine AtLeast.plus ?_ (((hu.2.1 0 (by decide)).times (hv 7)).times (hz 3))
    refine AtLeast.plus ?_ (((hu.2.1 4 (by decide)).times (hv 3)).times (hz 4))
    refine AtLeast.plus ?_ (((hu.2.1 2 (by decide)).times (hv 5)).times (hz 4))
    refine AtLeast.plus ?_ (((hu.2.1 1 (by decide)).times (hv 6)).times (hz 4))
    refine AtLeast.plus ?_ (((hu.2.1 6 (by decide)).times (hv 0)).times (hz 5))
    refine AtLeast.plus ?_ (((hu.2.1 4 (by decide)).times (hv 2)).times (hz 5))
    refine AtLeast.plus ?_ (((hu.2.1 2 (by decide)).times (hv 4)).times (hz 5))
    refine AtLeast.plus ?_ (((hu.2.1 0 (by decide)).times (hv 6)).times (hz 5))
    refine AtLeast.plus ?_ (((hu.2.1 5 (by decide)).times (hv 0)).times (hz 6))
    refine AtLeast.plus ?_ (((hu.2.1 4 (by decide)).times (hv 1)).times (hz 6))
    refine AtLeast.plus ?_ (((hu.2.1 1 (by decide)).times (hv 4)).times (hz 6))
    refine AtLeast.plus ?_ (((hu.2.1 0 (by decide)).times (hv 5)).times (hz 6))
    refine AtLeast.plus ?_ (((hu.2.1 3 (by decide)).times (hv 0)).times (hz 7))
    refine AtLeast.plus ?_ (((hu.2.1 2 (by decide)).times (hv 1)).times (hz 7))
    refine AtLeast.plus ?_ (((hu.2.1 1 (by decide)).times (hv 2)).times (hz 7))
    exact (((hu.2.1 0 (by decide)).times (hv 3)).times (hz 7))
  have eq : tri u v z = u 7 * test 4 4 v z + rest := by
    unfold tri test rest
    ring
  rw [eq, dropTerm hr, unitTimes (hu.1 7) hu.2.2]

theorem keepLow0 {w : Word (LaurentSeries k)} (hw : good w) (two : (2 : (LaurentSeries k)) = 0)
    (ha : Axis (act 2 3 w (lastV (LaurentSeries k)))) :
    Keeps w 3 2 (levels 0 0 1 0) ∧ Keeps w 1 2 (levels 0 0 1 0) := by
  have ht (v z : (Fin 8 → LaurentSeries k)) (hv : allAt 0 v) (hz : allAt 0 z) :
      AtLeast 1 (test 4 4 (act 3 2 w v) (act 1 2 w z)) ↔ AtLeast 1 (test 4 4 v z) := by
    have t := probe0 (act 2 3 w (lastV (LaurentSeries k))) (act 3 2 w v) (act 1 2 w z)
      ha (allAct hw 3 2 hv) (allAct hw 1 2 hz)
    rw [actTri w _ _ _ two] at t
    exact t.symm.trans (probe0 (lastV (LaurentSeries k)) v z lastAxis hv hz)
  refine ⟨transfer hw two ht kernel44, transfer (p := 3) (q := 2) (f := test 4 4) hw two ?_ kernel44⟩
  intro s t hs ht'
  have flip (d e : (Fin 8 → LaurentSeries k)) : test 4 4 d e = test 4 4 e d := by unfold test; ring
  rw [flip, flip s t]
  exact ht t s ht' hs

set_option maxHeartbeats 4000000 in
theorem probe1 (u v z : (Fin 8 → LaurentSeries k)) (hu : allAt 0 u) (hv : Axis v) (hz : allAt 0 z) :
    AtLeast 1 (tri u v z) ↔ AtLeast 1 (test 4 3 u z) := by
  let rest := u 0 * v 3 * z 7 +
    u 1 * v 2 * z 7 +
    u 2 * v 1 * z 7 +
    u 3 * v 0 * z 7 +
    u 0 * v 5 * z 6 +
    u 1 * v 4 * z 6 +
    u 4 * v 1 * z 6 +
    u 5 * v 0 * z 6 +
    u 0 * v 6 * z 5 +
    u 2 * v 4 * z 5 +
    u 4 * v 2 * z 5 +
    u 6 * v 0 * z 5 +
    u 1 * v 6 * z 4 +
    u 2 * v 5 * z 4 +
    u 4 * v 3 * z 4 +
    u 7 * v 0 * z 4 +
    u 3 * v 4 * z 3 +
    u 5 * v 2 * z 3 +
    u 6 * v 1 * z 3 +
    u 3 * v 5 * z 2 +
    u 5 * v 3 * z 2 +
    u 7 * v 1 * z 2 +
    u 3 * v 6 * z 1 +
    u 6 * v 3 * z 1 +
    u 7 * v 2 * z 1 +
    u 5 * v 6 * z 0 +
    u 6 * v 5 * z 0 +
    u 7 * v 4 * z 0
  have hr : AtLeast 1 rest := by
    unfold rest
    refine AtLeast.plus ?_ (((hu 7).times (hv.2.1 4 (by decide))).times (hz 0))
    refine AtLeast.plus ?_ (((hu 6).times (hv.2.1 5 (by decide))).times (hz 0))
    refine AtLeast.plus ?_ (((hu 5).times (hv.2.1 6 (by decide))).times (hz 0))
    refine AtLeast.plus ?_ (((hu 7).times (hv.2.1 2 (by decide))).times (hz 1))
    refine AtLeast.plus ?_ (((hu 6).times (hv.2.1 3 (by decide))).times (hz 1))
    refine AtLeast.plus ?_ (((hu 3).times (hv.2.1 6 (by decide))).times (hz 1))
    refine AtLeast.plus ?_ (((hu 7).times (hv.2.1 1 (by decide))).times (hz 2))
    refine AtLeast.plus ?_ (((hu 5).times (hv.2.1 3 (by decide))).times (hz 2))
    refine AtLeast.plus ?_ (((hu 3).times (hv.2.1 5 (by decide))).times (hz 2))
    refine AtLeast.plus ?_ (((hu 6).times (hv.2.1 1 (by decide))).times (hz 3))
    refine AtLeast.plus ?_ (((hu 5).times (hv.2.1 2 (by decide))).times (hz 3))
    refine AtLeast.plus ?_ (((hu 3).times (hv.2.1 4 (by decide))).times (hz 3))
    refine AtLeast.plus ?_ (((hu 7).times (hv.2.1 0 (by decide))).times (hz 4))
    refine AtLeast.plus ?_ (((hu 4).times (hv.2.1 3 (by decide))).times (hz 4))
    refine AtLeast.plus ?_ (((hu 2).times (hv.2.1 5 (by decide))).times (hz 4))
    refine AtLeast.plus ?_ (((hu 1).times (hv.2.1 6 (by decide))).times (hz 4))
    refine AtLeast.plus ?_ (((hu 6).times (hv.2.1 0 (by decide))).times (hz 5))
    refine AtLeast.plus ?_ (((hu 4).times (hv.2.1 2 (by decide))).times (hz 5))
    refine AtLeast.plus ?_ (((hu 2).times (hv.2.1 4 (by decide))).times (hz 5))
    refine AtLeast.plus ?_ (((hu 0).times (hv.2.1 6 (by decide))).times (hz 5))
    refine AtLeast.plus ?_ (((hu 5).times (hv.2.1 0 (by decide))).times (hz 6))
    refine AtLeast.plus ?_ (((hu 4).times (hv.2.1 1 (by decide))).times (hz 6))
    refine AtLeast.plus ?_ (((hu 1).times (hv.2.1 4 (by decide))).times (hz 6))
    refine AtLeast.plus ?_ (((hu 0).times (hv.2.1 5 (by decide))).times (hz 6))
    refine AtLeast.plus ?_ (((hu 3).times (hv.2.1 0 (by decide))).times (hz 7))
    refine AtLeast.plus ?_ (((hu 2).times (hv.2.1 1 (by decide))).times (hz 7))
    refine AtLeast.plus ?_ (((hu 1).times (hv.2.1 2 (by decide))).times (hz 7))
    exact (((hu 0).times (hv.2.1 3 (by decide))).times (hz 7))
  have eq : tri u v z = v 7 * test 4 3 u z + rest := by
    unfold tri test rest
    ring
  rw [eq, dropTerm hr, unitTimes (hv.1 7) hv.2.2]

theorem keepLow1 {w : Word (LaurentSeries k)} (hw : good w) (two : (2 : (LaurentSeries k)) = 0)
    (ha : Axis (act 3 2 w (lastV (LaurentSeries k)))) :
    Keeps w 2 3 (levels 0 0 1 0) ∧ Keeps w 1 2 (levels 0 0 0 1) := by
  have ht (u z : (Fin 8 → LaurentSeries k)) (hu : allAt 0 u) (hz : allAt 0 z) :
      AtLeast 1 (test 4 3 (act 2 3 w u) (act 1 2 w z)) ↔ AtLeast 1 (test 4 3 u z) := by
    have t := probe1 (act 2 3 w u) (act 3 2 w (lastV (LaurentSeries k))) (act 1 2 w z)
      (allAct hw 2 3 hu) ha (allAct hw 1 2 hz)
    rw [actTri w _ _ _ two] at t
    exact t.symm.trans (probe1 u (lastV (LaurentSeries k)) z hu lastAxis hz)
  refine ⟨transfer hw two ht kernel43, transfer (p := 2) (q := 3) (f := test 3 4) hw two ?_ kernel34⟩
  intro s t hs ht'
  have flip (d e : (Fin 8 → LaurentSeries k)) : test 3 4 d e = test 4 3 e d := by unfold test; ring
  rw [flip, flip s t]
  exact ht t s ht' hs

set_option maxHeartbeats 4000000 in
theorem probe2 (u v z : (Fin 8 → LaurentSeries k)) (hu : allAt 0 u) (hv : allAt 0 v) (hz : Axis z) :
    AtLeast 1 (tri u v z) ↔ AtLeast 1 (test 3 3 u v) := by
  let rest := u 0 * v 5 * z 6 +
    u 1 * v 4 * z 6 +
    u 4 * v 1 * z 6 +
    u 5 * v 0 * z 6 +
    u 0 * v 6 * z 5 +
    u 2 * v 4 * z 5 +
    u 4 * v 2 * z 5 +
    u 6 * v 0 * z 5 +
    u 1 * v 6 * z 4 +
    u 2 * v 5 * z 4 +
    u 4 * v 3 * z 4 +
    u 7 * v 0 * z 4 +
    u 0 * v 7 * z 3 +
    u 3 * v 4 * z 3 +
    u 5 * v 2 * z 3 +
    u 6 * v 1 * z 3 +
    u 1 * v 7 * z 2 +
    u 3 * v 5 * z 2 +
    u 5 * v 3 * z 2 +
    u 7 * v 1 * z 2 +
    u 2 * v 7 * z 1 +
    u 3 * v 6 * z 1 +
    u 6 * v 3 * z 1 +
    u 7 * v 2 * z 1 +
    u 4 * v 7 * z 0 +
    u 5 * v 6 * z 0 +
    u 6 * v 5 * z 0 +
    u 7 * v 4 * z 0
  have hr : AtLeast 1 rest := by
    unfold rest
    refine AtLeast.plus ?_ (((hu 7).times (hv 4)).times (hz.2.1 0 (by decide)))
    refine AtLeast.plus ?_ (((hu 6).times (hv 5)).times (hz.2.1 0 (by decide)))
    refine AtLeast.plus ?_ (((hu 5).times (hv 6)).times (hz.2.1 0 (by decide)))
    refine AtLeast.plus ?_ (((hu 4).times (hv 7)).times (hz.2.1 0 (by decide)))
    refine AtLeast.plus ?_ (((hu 7).times (hv 2)).times (hz.2.1 1 (by decide)))
    refine AtLeast.plus ?_ (((hu 6).times (hv 3)).times (hz.2.1 1 (by decide)))
    refine AtLeast.plus ?_ (((hu 3).times (hv 6)).times (hz.2.1 1 (by decide)))
    refine AtLeast.plus ?_ (((hu 2).times (hv 7)).times (hz.2.1 1 (by decide)))
    refine AtLeast.plus ?_ (((hu 7).times (hv 1)).times (hz.2.1 2 (by decide)))
    refine AtLeast.plus ?_ (((hu 5).times (hv 3)).times (hz.2.1 2 (by decide)))
    refine AtLeast.plus ?_ (((hu 3).times (hv 5)).times (hz.2.1 2 (by decide)))
    refine AtLeast.plus ?_ (((hu 1).times (hv 7)).times (hz.2.1 2 (by decide)))
    refine AtLeast.plus ?_ (((hu 6).times (hv 1)).times (hz.2.1 3 (by decide)))
    refine AtLeast.plus ?_ (((hu 5).times (hv 2)).times (hz.2.1 3 (by decide)))
    refine AtLeast.plus ?_ (((hu 3).times (hv 4)).times (hz.2.1 3 (by decide)))
    refine AtLeast.plus ?_ (((hu 0).times (hv 7)).times (hz.2.1 3 (by decide)))
    refine AtLeast.plus ?_ (((hu 7).times (hv 0)).times (hz.2.1 4 (by decide)))
    refine AtLeast.plus ?_ (((hu 4).times (hv 3)).times (hz.2.1 4 (by decide)))
    refine AtLeast.plus ?_ (((hu 2).times (hv 5)).times (hz.2.1 4 (by decide)))
    refine AtLeast.plus ?_ (((hu 1).times (hv 6)).times (hz.2.1 4 (by decide)))
    refine AtLeast.plus ?_ (((hu 6).times (hv 0)).times (hz.2.1 5 (by decide)))
    refine AtLeast.plus ?_ (((hu 4).times (hv 2)).times (hz.2.1 5 (by decide)))
    refine AtLeast.plus ?_ (((hu 2).times (hv 4)).times (hz.2.1 5 (by decide)))
    refine AtLeast.plus ?_ (((hu 0).times (hv 6)).times (hz.2.1 5 (by decide)))
    refine AtLeast.plus ?_ (((hu 5).times (hv 0)).times (hz.2.1 6 (by decide)))
    refine AtLeast.plus ?_ (((hu 4).times (hv 1)).times (hz.2.1 6 (by decide)))
    refine AtLeast.plus ?_ (((hu 1).times (hv 4)).times (hz.2.1 6 (by decide)))
    exact (((hu 0).times (hv 5)).times (hz.2.1 6 (by decide)))
  have eq : tri u v z = z 7 * test 3 3 u v + rest := by
    unfold tri test rest
    ring
  rw [eq, dropTerm hr, unitTimes (hz.1 7) hz.2.2]

theorem keepLow2 {w : Word (LaurentSeries k)} (hw : good w) (two : (2 : (LaurentSeries k)) = 0)
    (ha : Axis (act 1 2 w (lastV (LaurentSeries k)))) :
    Keeps w 2 3 (levels 0 0 0 1) ∧ Keeps w 3 2 (levels 0 0 0 1) := by
  have ht (u v : (Fin 8 → LaurentSeries k)) (hu : allAt 0 u) (hv : allAt 0 v) :
      AtLeast 1 (test 3 3 (act 2 3 w u) (act 3 2 w v)) ↔ AtLeast 1 (test 3 3 u v) := by
    have t := probe2 (act 2 3 w u) (act 3 2 w v) (act 1 2 w (lastV (LaurentSeries k)))
      (allAct hw 2 3 hu) (allAct hw 3 2 hv) ha
    rw [actTri w _ _ _ two] at t
    exact t.symm.trans (probe2 u v (lastV (LaurentSeries k)) hu hv lastAxis)
  refine ⟨transfer hw two ht kernel33, transfer (p := 2) (q := 3) (f := test 3 3) hw two ?_ kernel33⟩
  intro s t hs ht'
  have flip (d e : (Fin 8 → LaurentSeries k)) : test 3 3 d e = test 3 3 e d := by unfold test; ring
  rw [flip, flip s t]
  exact ht t s ht' hs

end Triality


namespace Triality

variable {k : Type} [Field k]

def Cut (n : ℤ) (x : LaurentSeries k) : Prop := ∀ j : ℤ, j < n → x.coeff j = 0

theorem cutZero (n : ℤ) : Cut n (0 : LaurentSeries k) := by
  intro j _
  simp

theorem cutAdd {n : ℤ} {x y : LaurentSeries k} (hx : Cut n x) (hy : Cut n y) :
    Cut n (x + y) := by
  intro j hj
  simp [hx j hj, hy j hj]

theorem cutMul {n m : ℤ} {x y : LaurentSeries k} (hx : Cut n x) (hy : Cut m y) :
    Cut (n + m) (x * y) := by
  have ax : (n : WithTop ℤ) ≤ x.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hx j (WithTop.coe_lt_coe.mp hj)
  have ay : (m : WithTop ℤ) ≤ y.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hy j (WithTop.coe_lt_coe.mp hj)
  intro j hj
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [HahnSeries.orderTop_mul]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hj) (by
    rw [WithTop.coe_add]
    exact add_le_add ax ay)

set_option maxHeartbeats 4000000 in
theorem partialResult (a b : ℤ) :
    let T := Fin 4 → ℤ
    let weight : T → T := fun m =>
      ![2 * m 0 - m 1 - m 2 - m 3, 2 * m 1 - m 0,
        2 * m 2 - m 0 - a, 2 * m 3 - m 0 - b]
    let nu : T := if a % 2 = 0 then
      (if b % 2 = 0 then 0 else ![0, 0, 0, 1])
      else (if b % 2 = 0 then ![0, 0, 1, 0] else ![0, 1, 0, 0])
    ∃! m : T, weight m = nu := by
  intro T weight nu
  let s := a + b + nu 1 + nu 2 + nu 3
  let m : T := ![s, (s + nu 1) / 2, (s + nu 2 + a) / 2, (s + nu 3 + b) / 2]
  have hm : weight m = nu := by
    have hz : (0 : T) = ![0, 0, 0, 0] := by funext j; fin_cases j <;> rfl
    funext i
    fin_cases i <;> simp [weight, m, s, nu, hz, Matrix.cons_val] <;>
      split_ifs <;> (try simp [Matrix.cons_val]) <;> omega
  refine ⟨m, hm, ?_⟩
  intro y hy
  have he := hy.trans hm.symm
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  simp [weight, Matrix.cons_val] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

set_option maxHeartbeats 4000000 in
theorem heightRigidity (a b : ℤ) :
    let T := Fin 4 → ℤ
    let weight : T → T := fun m =>
      ![2 * m 0 - m 1 - m 2 - m 3, 2 * m 1 - m 0,
        2 * m 2 - m 0 - a, 2 * m 3 - m 0 - b]
    let nu : T := if a % 2 = 0 then
      (if b % 2 = 0 then 0 else ![0, 0, 0, 1])
      else (if b % 2 = 0 then ![0, 0, 1, 0] else ![0, 1, 0, 0])
    ∀ m : T, let h := weight m
             let r := 2 * h 0 + h 1 + h 2 + h 3
             (∀ i, 0 ≤ h i) →
             (∀ i : Fin 4, i ≠ 0 → r + h i ≤ 2 ∧ (h i = 0 → r < 2)) →
             h = nu := by
  intro T weight nu m h r hn hb
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have b1 := hb 1 (by decide)
  have b2 := hb 2 (by decide)
  have b3 := hb 3 (by decide)
  have hr : 2 * h 0 + h 1 + h 2 + h 3 ≤ 1 := by
    unfold r at b1 b2 b3
    omega
  simp [h, weight, Matrix.cons_val] at hr h0 h1 h2 h3
  have hz : (0 : T) = ![0, 0, 0, 0] := by funext j; fin_cases j <;> rfl
  funext i
  fin_cases i <;> simp [h, weight, nu, hz, Matrix.cons_val] <;>
    split_ifs <;> (try simp [Matrix.cons_val]) <;> omega


def lower (n : ℤ) (x : LaurentSeries k) := ∀ j : ℤ, 2 * j < n → x.coeff j = 0

theorem weaken {n m : ℤ} {x : LaurentSeries k} (h : lower n x) (hm : m ≤ n) :
    lower m x := by
  intro j hj
  exact h j (by omega)

theorem raiseTwo {n : ℤ} {c x : LaurentSeries k} (hc : Cut 1 c) (hx : lower n x) :
    lower (n + 2) (c * x) := by
  have h : Cut ((n + 1) / 2) x := fun j hj => hx j (by omega)
  intro j hj
  exact cutMul hc h j (by omega)

theorem lowerSum {n : ℤ} {x y : LaurentSeries k} (hx : lower n x) (hy : lower n y) :
    lower n (x + y) := by
  intro j hj
  simp [hx j hj, hy j hj]

set_option maxHeartbeats 2000000 in
theorem diagonalStable (c : LaurentSeries k) (hc : Cut 1 c)
    (t p q l d : ℤ) (ht : t = q + l) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hs : p + q + l ≤ 1) (x : Fin 8 → LaurentSeries k) :
    let wt : Fin 8 → ℤ :=
      ![t + 2 * p, t, q + l, l - q, q - l, -(q + l), -t, -(t + 2 * p)]
    let y := ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]
    (∀ i, lower (wt i - d) (x i)) → ∀ i, lower (wt i - d) (y i) := by
  intro wt y h i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp [wt, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases i <;> simp [wt, y, Matrix.cons_val]
  · exact weaken (raiseTwo hc h6) (by omega)
  · exact lowerSum (weaken h0 (by omega)) (weaken (raiseTwo hc h7) (by omega))
  · exact weaken h1 (by omega)
  · exact weaken h2 (by omega)
  · exact weaken h2 (by omega)
  · exact lowerSum (weaken h3 (by omega)) (weaken h4 (by omega))
  · exact weaken h5 (by omega)
  · exact weaken h6 (by omega)


def box (p q l d : ℤ) (x : Fin 8 → LaurentSeries k) : Prop :=
  let t := 2 * (0 : ℤ) + q + l
  let wt : Fin 8 → ℤ :=
    ![t + 2 * p, t, q + l, l - q, q - l, -(q + l), -t, -(t + 2 * p)]
  ∀ i, lower (wt i - d) (x i)

theorem invCut {c : LaurentSeries k} (hc : Cut 1 c) (hu : c.coeff 1 ≠ 0) :
    lower (-2) c⁻¹ := by
  have ne : c ≠ 0 := by intro he; simp [he] at hu
  have h : c.orderTop = (↑(1 : ℤ) : WithTop ℤ) := le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero hu)
    (HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hc j (WithTop.coe_lt_coe.mp hj))
  have eq := HahnSeries.orderTop_mul c c⁻¹
  rw [mul_inv_cancel₀ ne, HahnSeries.orderTop_one, h] at eq
  intro j hj
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  generalize c⁻¹.orderTop = v at eq ⊢
  cases v using WithTop.recTopCoe
  · exact WithTop.coe_lt_top _
  · rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at eq
    exact WithTop.coe_lt_coe.mpr (by omega)

theorem boxNec {p q l d : ℤ} {x : Fin 8 → LaurentSeries k} {c : LaurentSeries k}
    (hc : Cut 1 c) (h : box p q l d x) (hx : x 0 = 1 + c * x 7)
    (hmin : 0 ≤ q + l + 2 * p) (hmax : q + l + 2 * p ≤ 2) : 0 ≤ d := by
  by_contra! hd
  have h7 : Cut 0 (x 7) := by
    intro j hj
    apply h 7
    simp [Matrix.cons_val]
    omega
  have h0 := h 0 0 (by simp [Matrix.cons_val]; omega)
  rw [hx, HahnSeries.coeff_add, cutMul hc h7 0 (by decide)] at h0
  simp [HahnSeries.coeff_one] at h0

theorem boxZero (p q l d : ℤ) : box (k := k) p q l d 0 := by
  intro i j hj
  simp

theorem boxE (p q l d : ℤ) :
    box (k := k) p q l d ![1,0,0,0,0,0,0,0] ↔ q + l + 2 * p ≤ d := by
  constructor
  · intro h
    by_contra! he
    have h0 := h 0 0 (by simp [Matrix.cons_val]; omega)
    simp [HahnSeries.coeff_one] at h0
  · intro h i j hj
    fin_cases i <;> simp [Matrix.cons_val, HahnSeries.coeff_one]
    all_goals simp [Matrix.cons_val] at hj
    all_goals omega

theorem boxPole (p q l d : ℤ) (y : LaurentSeries k) (hy : lower (-2) y)
    (h : 2 ≤ q + l + 2 * p + d) : box p q l d ![0,0,0,0,0,0,0,y] := by
  intro i j hj
  fin_cases i <;> simp [Matrix.cons_val]
  apply hy
  simp [Matrix.cons_val] at hj
  omega

theorem boxCross (p q l d : ℤ) (y : LaurentSeries k) (hy : lower (-2) y)
    (h : q + l + 2 ≤ d) : box p q l d ![0,0,y,0,0,0,0,0] := by
  intro i j hj
  fin_cases i <;> simp [Matrix.cons_val]
  apply hy
  simp [Matrix.cons_val] at hj
  omega

set_option maxHeartbeats 20000000 in
theorem diagonal : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (c : LaurentSeries k) (a b : ℤ),
      let F := LaurentSeries k
      let V := Fin 8 → F
      let T := Fin 4 → ℤ
      let W := List (Fin 4 × Bool × F)
      let L := Set V × Set V × Set V
      let A := 2 * a - b
      let B := 2 * b - a
      let cone := 0 ≤ A ∧ 0 ≤ B
      let weight : T → T := fun m =>
        ![2 * m 0 - m 1 - m 2 - m 3, 2 * m 1 - m 0,
          2 * m 2 - m 0 - a, 2 * m 3 - m 0 - b]
      let nu : T := if a % 2 = 0 then
        (if b % 2 = 0 then 0 else ![0, 0, 0, 1])
        else (if b % 2 = 0 then ![0, 0, 1, 0] else ![0, 1, 0, 0])
      let valid := fun (m : T) (w : W) =>
        (∀ i, 0 ≤ weight m i) ∧
        (∀ g ∈ w, ∀ j : ℤ, j < 0 → g.2.2.coeff j = 0)
      let op := fun (s : F) (v : V) (i j l m : Fin 8) (t : Fin 8) =>
        v t + (if t = i then s * v j else if t = l then s * v m else 0)
      let step := fun (p q : Fin 4) (g : Fin 4 × Bool × F) (v : V) =>
        let f := fun i j l m : Fin 8 =>
          if g.2.1 then op g.2.2 v i j l m else op g.2.2 v j i m l
        if g.1 = 0 then f 1 2 5 6
        else if g.1 = p then f 0 1 6 7
        else if g.1 = q then f 2 3 4 5
        else f 2 4 3 5
      let block := fun (m : T) (w : W) (p q l : Fin 4) (d : ℤ) =>
        let h := weight m
        let t := 2 * h 0 + h q + h l
        let wt : Fin 8 → ℤ :=
          ![t + 2 * h p, t, h q + h l, h l - h q, h q - h l, -(h q + h l), -t, -(t + 2 * h p)]
        Set.range (fun x : {v : V // ∀ (i : Fin 8) (j : ℤ),
          2 * j < wt i - d → (v i).coeff j = 0} => w.foldr (step p q) x.val)
      let model : T → W → L := fun m w =>
        (block m w 2 3 1 A, block m w 3 2 1 B, block m w 1 2 3 (A + B))
      let M : V → V := fun x =>
        ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]
      let cross : V → V → V := fun u v =>
        ![u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0,
          u 0 * v 5 + u 1 * v 4 + u 4 * v 1 + u 5 * v 0,
          u 0 * v 6 + u 2 * v 4 + u 4 * v 2 + u 6 * v 0,
          u 1 * v 6 + u 2 * v 5 + u 4 * v 3 + u 7 * v 0,
          u 0 * v 7 + u 3 * v 4 + u 5 * v 2 + u 6 * v 1,
          u 1 * v 7 + u 3 * v 5 + u 5 * v 3 + u 7 * v 1,
          u 2 * v 7 + u 3 * v 6 + u 6 * v 3 + u 7 * v 2,
          u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4]
      let e : V := ![1, 0, 0, 0, 0, 0, 0, 0]
      let stable := fun U : Set V => ∀ x ∈ U, M x ∈ U
      let fits := fun (D : L) (u v z : V) =>
        stable D.1 ∧ stable D.2.1 ∧ stable D.2.2 ∧
        e + M u ∈ D.1 ∧ e + M v ∈ D.2.1 ∧
        M z + cross u e + cross e v + cross u (M v) ∈ D.2.2
      let wallA := A = 0 ∧ nu 2 = 1
      let wallB := B = 0 ∧ nu 3 = 1
      let corr : V := ![0, 0, 0, 0, 0, 0, c⁻¹, 0]
      (∀ j : ℤ, j < 1 → c.coeff j = 0) → c.coeff 1 ≠ 0 →
        ∀ m : T, weight m = nu → cone →
          ((fits (model m []) 0 0 0 ↔ ¬ (wallA ∨ wallB)) ∧
            fits (model m []) (if wallA then corr else 0) (if wallB then corr else 0) 0)) := by
  intro k fk ak ck c a b F V T W L A B cone weight nu valid op step block model M cross e stable fits wallA wallB corr hc hu m hm hcone
  have ne : c ≠ 0 := by intro he; simp [he] at hu
  have two : (1 : LaurentSeries k) + 1 = 0 := by
    ext j
    simp [CharTwo.add_self_eq_zero]
  have hnu : nu 0 = 0 ∧ 0 ≤ nu 1 ∧ 0 ≤ nu 2 ∧ 0 ≤ nu 3 ∧
      nu 1 + nu 2 + nu 3 ≤ 1 ∧
      (nu 3 + nu 1 + 2 * nu 2 ≤ A ↔ ¬wallA) ∧
      (nu 2 + nu 1 + 2 * nu 3 ≤ B ↔ ¬wallB) ∧
      (wallA → ¬wallB ∧ 2 ≤ nu 3 + nu 1 + 2 * nu 2 + A ∧ nu 2 + nu 3 + 2 ≤ A + B) ∧
      (wallB → 2 ≤ nu 2 + nu 1 + 2 * nu 3 + B ∧ nu 2 + nu 3 + 2 ≤ A + B) := by
    have hz : (0 : T) = ![0,0,0,0] := by funext j; fin_cases j <;> rfl
    unfold cone A B at hcone
    unfold wallA wallB A B nu
    rw [hz]
    split_ifs <;> simp [Matrix.cons_val] <;> omega
  obtain ⟨hn, n1, n2, n3, ns, fa, fb, wa, wb⟩ := hnu
  have hd (p q l : Fin 4) (d : ℤ) (x : V) :
      x ∈ block m [] p q l d ↔ box (nu p) (nu q) (nu l) d x := by
    unfold block
    rw [hm]
    simp only [hn, Set.mem_range, List.foldr_nil]
    constructor
    · rintro ⟨y, rfl⟩
      simpa only [hn, box, lower] using y.property
    · intro h
      exact ⟨⟨x, by simpa only [hn, box, lower] using h⟩, rfl⟩
  have hs (p q l : Fin 4) (d : ℤ) (hp : 0 ≤ nu p) (hq : 0 ≤ nu q) (hl : 0 ≤ nu l)
      (hsum : nu p + nu q + nu l ≤ 1) : stable (block m [] p q l d) := by
    intro x hx
    rw [hd] at hx ⊢
    exact diagonalStable c hc (2 * 0 + nu q + nu l) (nu p) (nu q) (nu l) d
      (by omega) hp hq hl hsum x hx
  have sa := hs 2 3 1 A n2 n3 n1 (by omega)
  have sb := hs 3 2 1 B n3 n2 n1 (by omega)
  have sc := hs 1 2 3 (A + B) n1 n2 n3 ns
  have zv (i : Fin 8) : (0 : V) i = 0 := rfl
  have mz : M 0 = 0 := by funext i; fin_cases i <;> simp [M, zv, Matrix.cons_val]
  have zl (x : V) : cross 0 x = 0 := by funext i; fin_cases i <;> simp [cross, zv, Matrix.cons_val]
  have zr (x : V) : cross x 0 = 0 := by funext i; fin_cases i <;> simp [cross, zv, Matrix.cons_val]
  have ec : e + M corr = ![0,0,0,0,0,0,0,c⁻¹] := by
    funext i
    change e i + M corr i = _
    fin_cases i <;> simp [e, M, corr, Matrix.cons_val, mul_inv_cancel₀ ne, two]
  have ce : cross corr e = ![0,0,c⁻¹,0,0,0,0,0] := by
    funext i; fin_cases i <;> simp [cross, corr, e, Matrix.cons_val]
  have em : cross e corr = ![0,0,c⁻¹,0,0,0,0,0] := by
    funext i; fin_cases i <;> simp [cross, corr, e, Matrix.cons_val]
  have ha : e ∈ block m [] 2 3 1 A ↔ ¬wallA := (hd _ _ _ _ _).trans ((boxE ..).trans fa)
  have hb : e ∈ block m [] 3 2 1 B ↔ ¬wallB := (hd _ _ _ _ _).trans ((boxE ..).trans fb)
  have hz : (0 : V) ∈ block m [] 1 2 3 (A+B) := (hd _ _ _ _ _).mpr (boxZero _ _ _ _)
  have pure : fits (model m []) 0 0 0 ↔ ¬(wallA ∨ wallB) := by
    simp only [fits, model, sa, sb, sc, mz, zl, zr, add_zero, ha, hb, hz, true_and, and_true, not_or]
  refine ⟨pure, ?_⟩
  have hi := invCut hc hu
  by_cases aw : wallA
  · obtain ⟨bn, ha', hc'⟩ := wa aw
    rw [if_pos aw, if_neg bn]
    refine ⟨sa, sb, sc, ?_, ?_, ?_⟩
    · rw [ec]
      exact (hd 2 3 1 A _).mpr (boxPole _ _ _ _ _ hi ha')
    · rw [mz, add_zero]
      exact hb.mpr bn
    · rw [mz, zr, zr, ce, zero_add, add_zero, add_zero]
      exact (hd 1 2 3 (A+B) _).mpr (boxCross _ _ _ _ _ hi hc')
  · rw [if_neg aw]
    by_cases bw : wallB
    · obtain ⟨hb', hc'⟩ := wb bw
      rw [if_pos bw]
      refine ⟨sa, sb, sc, ?_, ?_, ?_⟩
      · rw [mz, add_zero]
        exact ha.mpr aw
      · rw [ec]
        exact (hd 3 2 1 B _).mpr (boxPole _ _ _ _ _ hi hb')
      · rw [mz, zl, zl, em, zero_add, zero_add, add_zero]
        exact (hd 1 2 3 (A+B) _).mpr (boxCross _ _ _ _ _ hi hc')
    · rw [if_neg bw]
      exact pure.mpr (not_or.mpr ⟨aw,bw⟩)

set_option maxHeartbeats 6000000 in
theorem reduction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (c : LaurentSeries k) (a b : ℤ),
      let F := LaurentSeries k
      let V := Fin 8 → F
      let T := Fin 4 → ℤ
      let W := List (Fin 4 × Bool × F)
      let L := Set V × Set V × Set V
      let A := 2 * a - b
      let B := 2 * b - a
      let cone := 0 ≤ A ∧ 0 ≤ B
      let weight : T → T := fun m =>
        ![2 * m 0 - m 1 - m 2 - m 3, 2 * m 1 - m 0,
          2 * m 2 - m 0 - a, 2 * m 3 - m 0 - b]
      let nu : T := if a % 2 = 0 then
        (if b % 2 = 0 then 0 else ![0, 0, 0, 1])
        else (if b % 2 = 0 then ![0, 0, 1, 0] else ![0, 1, 0, 0])
      let valid := fun (m : T) (w : W) =>
        (∀ i, 0 ≤ weight m i) ∧
        (∀ g ∈ w, ∀ j : ℤ, j < 0 → g.2.2.coeff j = 0)
      let op := fun (s : F) (v : V) (i j l m : Fin 8) (t : Fin 8) =>
        v t + (if t = i then s * v j else if t = l then s * v m else 0)
      let step := fun (p q : Fin 4) (g : Fin 4 × Bool × F) (v : V) =>
        let f := fun i j l m : Fin 8 =>
          if g.2.1 then op g.2.2 v i j l m else op g.2.2 v j i m l
        if g.1 = 0 then f 1 2 5 6
        else if g.1 = p then f 0 1 6 7
        else if g.1 = q then f 2 3 4 5
        else f 2 4 3 5
      let block := fun (m : T) (w : W) (p q l : Fin 4) (d : ℤ) =>
        let h := weight m
        let t := 2 * h 0 + h q + h l
        let wt : Fin 8 → ℤ :=
          ![t + 2 * h p, t, h q + h l, h l - h q, h q - h l, -(h q + h l), -t, -(t + 2 * h p)]
        Set.range (fun x : {v : V // ∀ (i : Fin 8) (j : ℤ),
          2 * j < wt i - d → (v i).coeff j = 0} => w.foldr (step p q) x.val)
      let model : T → W → L := fun m w =>
        (block m w 2 3 1 A, block m w 3 2 1 B, block m w 1 2 3 (A + B))
      let M : V → V := fun x =>
        ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]
      let cross : V → V → V := fun u v =>
        ![u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0,
          u 0 * v 5 + u 1 * v 4 + u 4 * v 1 + u 5 * v 0,
          u 0 * v 6 + u 2 * v 4 + u 4 * v 2 + u 6 * v 0,
          u 1 * v 6 + u 2 * v 5 + u 4 * v 3 + u 7 * v 0,
          u 0 * v 7 + u 3 * v 4 + u 5 * v 2 + u 6 * v 1,
          u 1 * v 7 + u 3 * v 5 + u 5 * v 3 + u 7 * v 1,
          u 2 * v 7 + u 3 * v 6 + u 6 * v 3 + u 7 * v 2,
          u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4]
      let e : V := ![1, 0, 0, 0, 0, 0, 0, 0]
      let stable := fun U : Set V => ∀ x ∈ U, M x ∈ U
      let fits := fun (D : L) (u v z : V) =>
        stable D.1 ∧ stable D.2.1 ∧ stable D.2.2 ∧
        e + M u ∈ D.1 ∧ e + M v ∈ D.2.1 ∧
        M z + cross u e + cross e v + cross u (M v) ∈ D.2.2
      let wallA := A = 0 ∧ nu 2 = 1
      let wallB := B = 0 ∧ nu 3 = 1
      let corr : V := ![0, 0, 0, 0, 0, 0, c⁻¹, 0]
      (∀ j : ℤ, j < 1 → c.coeff j = 0) → c.coeff 1 ≠ 0 →
        (∀ (m : T) (w : W) (u v z : V), valid m w →
          fits (model m w) u v z → weight m = nu ∧ model m w = model m []) →
        (∃! m : T, weight m = nu) ∧
        ((∃ (m : T) (w : W) (u v z : V), valid m w ∧ fits (model m w) u v z) ↔ cone) ∧
        (∀ (m : T) (w : W) (u v z : V), valid m w →
          fits (model m w) u v z → weight m = nu ∧ model m w = model m []) ∧
        ∀ m : T, weight m = nu → cone →
          ((fits (model m []) 0 0 0 ↔ ¬ (wallA ∨ wallB)) ∧
            fits (model m []) (if wallA then corr else 0) (if wallB then corr else 0) 0)) := by
  intro k fk ak ck c a b F V T W L A B cone weight nu valid op step block model M cross e stable fits wallA wallB corr hc hu rigid
  have huniq : ∃! m : T, weight m = nu := partialResult a b
  have hdiag := diagonal k c a b hc hu
  refine ⟨huniq, ⟨?_, ?_⟩, rigid, hdiag⟩
  · rintro ⟨m,w,u,v,z,hv,hf⟩
    obtain ⟨hm,he⟩ := rigid m w u v z hv hf
    rw [he] at hf
    have hn : nu 0 = 0 ∧ 0 ≤ nu 1 ∧ 0 ≤ nu 2 ∧ 0 ≤ nu 3 ∧ nu 1 + nu 2 + nu 3 ≤ 1 := by
      have hz : (0 : T) = ![0,0,0,0] := by funext j; fin_cases j <;> rfl
      unfold nu
      rw [hz]
      split_ifs <;> simp [Matrix.cons_val]
    obtain ⟨hn0, n1, n2, n3, ns⟩ := hn
    have hd (p q l : Fin 4) (d : ℤ) (x : V) (hx : x ∈ block m [] p q l d) :
        box (nu p) (nu q) (nu l) d x := by
      unfold block at hx
      rw [hm] at hx
      obtain ⟨y,rfl⟩ := hx
      simpa only [hn0, box, lower, List.foldr_nil] using y.property
    have hx (x : V) : (e + M x) 0 = 1 + c * (e + M x) 7 := by
      change 1 + c * x 6 = 1 + c * (0 + x 6)
      rw [zero_add]
    exact ⟨boxNec hc (hd 2 3 1 A _ hf.2.2.2.1) (hx u) (by omega) (by omega),
      boxNec hc (hd 3 2 1 B _ hf.2.2.2.2.1) (hx v) (by omega) (by omega)⟩
  · intro hcone
    obtain ⟨m,hm,_⟩ := huniq
    refine ⟨m, [], _, _, 0, ⟨?_, fun g hg => False.elim (List.not_mem_nil hg)⟩, (hdiag m hm hcone).2⟩
    intro i
    rw [hm]
    have hz : (0 : T) = ![0,0,0,0] := by funext j; fin_cases j <;> rfl
    unfold nu
    rw [hz]
    split_ifs <;> fin_cases i <;> simp [Matrix.cons_val]

end Triality

set_option maxHeartbeats 20000000 in
theorem Conjectures.LanglandsBridges.TrialityLeviDegreeCone : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (c : LaurentSeries k) (a b : ℤ),
      let F := LaurentSeries k
      let V := Fin 8 → F
      let T := Fin 4 → ℤ
      let W := List (Fin 4 × Bool × F)
      let L := Set V × Set V × Set V
      let A := 2 * a - b
      let B := 2 * b - a
      let cone := 0 ≤ A ∧ 0 ≤ B
      let weight : T → T := fun m =>
        ![2 * m 0 - m 1 - m 2 - m 3, 2 * m 1 - m 0,
          2 * m 2 - m 0 - a, 2 * m 3 - m 0 - b]
      let nu : T := if a % 2 = 0 then
        (if b % 2 = 0 then 0 else ![0, 0, 0, 1])
        else (if b % 2 = 0 then ![0, 0, 1, 0] else ![0, 1, 0, 0])
      let valid := fun (m : T) (w : W) =>
        (∀ i, 0 ≤ weight m i) ∧
        (∀ g ∈ w, ∀ j : ℤ, j < 0 → g.2.2.coeff j = 0)
      let op := fun (s : F) (v : V) (i j l m : Fin 8) (t : Fin 8) =>
        v t + (if t = i then s * v j else if t = l then s * v m else 0)
      let step := fun (p q : Fin 4) (g : Fin 4 × Bool × F) (v : V) =>
        let f := fun i j l m : Fin 8 =>
          if g.2.1 then op g.2.2 v i j l m else op g.2.2 v j i m l
        if g.1 = 0 then f 1 2 5 6
        else if g.1 = p then f 0 1 6 7
        else if g.1 = q then f 2 3 4 5
        else f 2 4 3 5
      let block := fun (m : T) (w : W) (p q l : Fin 4) (d : ℤ) =>
        let h := weight m
        let t := 2 * h 0 + h q + h l
        let wt : Fin 8 → ℤ :=
          ![t + 2 * h p, t, h q + h l, h l - h q, h q - h l, -(h q + h l), -t, -(t + 2 * h p)]
        Set.range (fun x : {v : V // ∀ (i : Fin 8) (j : ℤ),
          2 * j < wt i - d → (v i).coeff j = 0} => w.foldr (step p q) x.val)
      let model : T → W → L := fun m w =>
        (block m w 2 3 1 A, block m w 3 2 1 B, block m w 1 2 3 (A + B))
      let M : V → V := fun x =>
        ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]
      let cross : V → V → V := fun u v =>
        ![u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0,
          u 0 * v 5 + u 1 * v 4 + u 4 * v 1 + u 5 * v 0,
          u 0 * v 6 + u 2 * v 4 + u 4 * v 2 + u 6 * v 0,
          u 1 * v 6 + u 2 * v 5 + u 4 * v 3 + u 7 * v 0,
          u 0 * v 7 + u 3 * v 4 + u 5 * v 2 + u 6 * v 1,
          u 1 * v 7 + u 3 * v 5 + u 5 * v 3 + u 7 * v 1,
          u 2 * v 7 + u 3 * v 6 + u 6 * v 3 + u 7 * v 2,
          u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4]
      let e : V := ![1, 0, 0, 0, 0, 0, 0, 0]
      let stable := fun U : Set V => ∀ x ∈ U, M x ∈ U
      let fits := fun (D : L) (u v z : V) =>
        stable D.1 ∧ stable D.2.1 ∧ stable D.2.2 ∧
        e + M u ∈ D.1 ∧ e + M v ∈ D.2.1 ∧
        M z + cross u e + cross e v + cross u (M v) ∈ D.2.2
      let wallA := A = 0 ∧ nu 2 = 1
      let wallB := B = 0 ∧ nu 3 = 1
      let corr : V := ![0, 0, 0, 0, 0, 0, c⁻¹, 0]
      (∀ j : ℤ, j < 1 → c.coeff j = 0) → c.coeff 1 ≠ 0 →
        (∃! m : T, weight m = nu) ∧
        ((∃ (m : T) (w : W) (u v z : V), valid m w ∧ fits (model m w) u v z) ↔ cone) ∧
        (∀ (m : T) (w : W) (u v z : V), valid m w →
          fits (model m w) u v z → weight m = nu ∧ model m w = model m []) ∧
        ∀ m : T, weight m = nu → cone →
          ((fits (model m []) 0 0 0 ↔ ¬ (wallA ∨ wallB)) ∧
            fits (model m []) (if wallA then corr else 0) (if wallB then corr else 0) 0)) := by
  intro k fk ak ck c a b F V T W L A B cone weight nu valid op step block model M cross e stable fits wallA wallB corr hc hu
  refine Triality.reduction k c a b hc hu ?_
  intro m w u v z hv hf
  let h := weight m
  have two : (2 : LaurentSeries k) = 0 := by
    rw [← one_add_one_eq_two]
    ext j
    simp [CharTwo.add_self_eq_zero]
  have co : c.orderTop = (↑(1 : ℤ) : WithTop ℤ) := le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero hu)
    (HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hc j (WithTop.coe_lt_coe.mp hj))
  have hw : Triality.good (k := k) w := by
    intro g hg
    exact HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hv.2 g hg j (WithTop.coe_lt_coe.mp hj)
  have es (p q : Fin 4) : step p q =
      fun g => Triality.action g.1 p q g.2.1 g.2.2 := by
    funext g x t
    have ev (P : Prop) [Decidable P] (a b : V) :
        (if P then a else b) t = (if P then a t else b t) := by split <;> rfl
    simp only [step, op, Triality.action, ev]
  have er (w' : W) (p q l : Fin 4) (d : ℤ) :
      block m w' p q l d = Triality.raw w' p q (h 0) (h p) (h q) (h l) d := by
    unfold block
    rw [es]
    rfl
  have eA : 2*(m 2-b) = 2*h 0+h 3+h 1+2*h 2+A := by
    simp [h, weight, A, Matrix.cons_val]
    ring
  have eB : 2*(m 3-a) = 2*h 0+h 2+h 1+2*h 3+B := by
    simp [h, weight, B, Matrix.cons_val]
    ring
  have eC : 2*m 1 = 2*h 0+h 2+h 3+2*h 1+(A+B) := by
    simp [h, weight, A, B, Matrix.cons_val]
    ring
  have sA : stable (block m w 2 3 1 A) := hf.1
  have sB : stable (block m w 3 2 1 B) := hf.2.1
  have sC : stable (block m w 1 2 3 (A+B)) := hf.2.2.1
  rw [er] at sA sB sC
  have ha := Triality.toInv (c := c) (i := 2) (j := 3) (w := w) eA sA
  have hb := Triality.toInv (c := c) (i := 3) (j := 2) (w := w) eB sB
  have hd := Triality.toInv (c := c) (i := 1) (j := 2) (w := w) eC sC
  have n0 : 0 ≤ h 0 := hv.1 0
  have n1 : 0 ≤ h 1 := hv.1 1
  have n2 : 0 ≤ h 2 := hv.1 2
  have n3 : 0 ≤ h 3 := hv.1 3
  have ba := Triality.highLevels two co hw ha n0 n2 n3 n1
  have bb := Triality.highLevels two co hw hb n0 n3 n2 n1
  have bd := Triality.highLevels two co hw hd n0 n1 n2 n3
  have sum : 2*h 0 + h 1 + h 2 + h 3 ≤ 1 := by
    by_contra! he
    obtain ⟨a1,a2,_⟩ := ba (by omega)
    omega
  have eq : weight m = nu := by
    apply Triality.heightRigidity a b m hv.1
    intro i hi
    change 2*h 0+h 1+h 2+h 3+h i ≤ 2 ∧ (h i = 0 → 2*h 0+h 1+h 2+h 3 < 2)
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega
  refine ⟨eq, ?_⟩
  have hh : Triality.Keeps w 2 3 (Triality.levels (h 0) (h 2) (h 3) (h 1)) ∧
      Triality.Keeps w 3 2 (Triality.levels (h 0) (h 3) (h 2) (h 1)) ∧
      Triality.Keeps w 1 2 (Triality.levels (h 0) (h 1) (h 2) (h 3)) := by
    have a0 : h 0 = 0 := by omega
    by_cases a2 : h 2 = 1
    · have ha' : Triality.Axis (Triality.act 2 3 w (Triality.lastV (LaurentSeries k))) :=
        ⟨Triality.allAct hw 2 3 Triality.lastAxis.1, (ba (by omega)).2.2⟩
      rw [a0, a2, show h 1 = 0 by omega, show h 3 = 0 by omega]
      exact ⟨Triality.keepHigh hw 2 3 two ha', Triality.keepLow0 hw two ha'⟩
    by_cases a3 : h 3 = 1
    · have hb' : Triality.Axis (Triality.act 3 2 w (Triality.lastV (LaurentSeries k))) :=
        ⟨Triality.allAct hw 3 2 Triality.lastAxis.1, (bb (by omega)).2.2⟩
      rw [a0, a3, show h 1 = 0 by omega, show h 2 = 0 by omega]
      obtain ⟨x,y⟩ := Triality.keepLow1 hw two hb'
      exact ⟨x, Triality.keepHigh hw 3 2 two hb', y⟩
    by_cases a1 : h 1 = 1
    · have hd' : Triality.Axis (Triality.act 1 2 w (Triality.lastV (LaurentSeries k))) :=
        ⟨Triality.allAct hw 1 2 Triality.lastAxis.1, (bd (by omega)).2.2⟩
      rw [a0, a1, show h 3 = 0 by omega, show h 2 = 0 by omega]
      obtain ⟨x,y⟩ := Triality.keepLow2 hw two hd'
      exact ⟨x, y, Triality.keepHigh hw 1 2 two hd'⟩
    rw [a0, show h 1 = 0 by omega, show h 2 = 0 by omega, show h 3 = 0 by omega]
    exact ⟨Triality.keepZero hw 2 3, Triality.keepZero hw 3 2, Triality.keepZero hw 1 2⟩
  have aa := Triality.keepRaw eA two hw n0 n2 n3 n1 hh.1
  have ab := Triality.keepRaw eB two hw n0 n3 n2 n1 hh.2.1
  have ad := Triality.keepRaw eC two hw n0 n1 n2 n3 hh.2.2
  change model m w = model m []
  unfold model
  rw [er w 2 3 1 A, er w 3 2 1 B, er w 1 2 3 (A+B), aa, ab, ad,
      er [] 2 3 1 A, er [] 3 2 1 B, er [] 1 2 3 (A+B)]
