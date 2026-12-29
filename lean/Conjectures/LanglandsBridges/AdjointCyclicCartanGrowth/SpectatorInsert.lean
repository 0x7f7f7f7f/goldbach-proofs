import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG.Spectator

variable {A K : Type} [Field K] {N : A → A → Prop}
  {x y : A} {f : List A → K} {n : ℕ}

theorem shift (hf : graph N f) (hu : ∀ z, N y z ∨ N z y)
    (l r t : List A) :
    f (l ++ y :: (r ++ t)) = (-1 : K) ^ r.length * f (l ++ r ++ y :: t) := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
    have hs : f (l ++ y :: x :: (r ++ t)) + f (l ++ x :: y :: (r ++ t)) = 0 := by
      rcases hu x with h | h
      · exact hf l y x (r ++ t) h
      · rw [add_comm]
        exact hf l x y (r ++ t) h
    have he := ih (l ++ [x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    rw [List.cons_append, eq_neg_of_add_eq_zero_left hs, he]
    simp [pow_succ]

theorem shift_to_end (hf : graph N f) (hu : ∀ z, N y z ∨ N z y) (l r : List A) :
    f (l ++ y :: r) = (-1 : K) ^ r.length * f (l ++ r ++ [y]) := by
  simpa only [List.append_nil] using shift hf hu l r []

theorem sgn_succ (K : Type) [Field K] (hn : 0 < n) :
    sgn K (n + 1) = -sgn K n := by
  cases n with
  | zero => omega
  | succ n => simp [sgn, pow_succ]

private theorem repeated [CharZero K] (hf : graph N f) (hu : ∀ z, N y z ∨ N z y)
    {w : List A} (hw : y ∈ w) : f (y :: w) = 0 := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hw
  have he : f (l ++ y :: y :: r) = 0 := by
    have hh := hf l y y r ((hu y).elim id id)
    rw [← two_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
  simpa only [List.nil_append, he, mul_zero] using shift hf hu [] l (y :: r)

variable [DecidableEq A]

/-- Sum over deletions of y, with sign given by the length of the remaining suffix. -/
def put (y : A) : (List A → K) → List A → K
  | _, [] => 0
  | f, x :: w =>
    (if x = y then (-1 : K) ^ w.length * f w else 0) +
      put y (fun t => f (x :: t)) w

theorem put_append (y : A) (f : List A → K) (w : List A) (x : A) :
    put y f (w ++ [x]) =
      (if x = y then f w else 0) - put y (fun t => f (t ++ [x])) w := by
  induction w generalizing f with
  | nil => simp [put]
  | cons z w ih =>
    rw [List.cons_append, put, ih, put]
    simp only [List.length_append, List.length_singleton, List.cons_append, pow_succ]
    split_ifs <;> ring

theorem put_sub_mul (y : A) (c : K) (f g : List A → K) (w : List A) :
    put y (fun t => f t - c * g t) w = put y f w - c * put y g w := by
  induction w generalizing f g with
  | nil => simp [put]
  | cons z w ih =>
    simp only [put]
    rw [ih (fun t => f (z :: t)) (fun t => g (z :: t))]
    split_ifs <;> ring

private theorem put_cancel {g : List A → K} (h : ∀ t, f t + g t = 0)
    (y : A) (w : List A) :
    put y f w + put y g w = 0 := by
  induction w generalizing f g with
  | nil => simp [put]
  | cons x w ih =>
    have hh := ih (f := fun t => f (x :: t)) (g := fun t => g (x :: t))
      (fun t => h (x :: t))
    simp only [put]
    rw [eq_neg_of_add_eq_zero_left hh, eq_neg_of_add_eq_zero_left (h w)]
    split_ifs <;> ring

theorem put_graph (hf : graph N f) (y : A) : graph N (put y f) := by
  intro l a b r hab
  induction l generalizing f with
  | nil =>
    have hh := put_cancel (f := fun t => f (a :: b :: t))
      (g := fun t => f (b :: a :: t)) (fun t => hf [] a b t hab) y r
    simp only [List.nil_append, put, List.length_cons, pow_succ]
    rw [eq_neg_of_add_eq_zero_left hh]
    split_ifs <;> ring
  | cons x l ih =>
    have hx : graph N (fun t => f (x :: t)) := fun s u v t huv =>
      hf (x :: s) u v t huv
    simp only [List.cons_append, put, List.length_append, List.length_cons]
    rw [eq_neg_of_add_eq_zero_left (ih hx), eq_neg_of_add_eq_zero_left (hf l a b r hab)]
    split_ifs <;> ring

theorem del_put (hn : 0 < n) (y : A) (f : List A → K) (x : A)
    {w : List A} (hw : w.length = n) :
    del K (n + 1) (put y f) (x :: w) =
      put y (fun t => del K n f (x :: t)) w := by
  have hσ : (-1 : K) ^ w.length = sgn K (n + 1) := by simp [sgn, hw]
  simp only [del, List.rotate_cons_succ, List.rotate_zero, put, put_append, hσ]
  rw [put_sub_mul y (sgn K n) (fun t => f (x :: t)) (fun t => f (t ++ [x]))]
  rw [sgn_succ K hn]
  split_ifs <;> ring

variable [CharZero K]

theorem put_recovers (hf : graph N f) (hu : ∀ z, N y z ∨ N z y) (w : List A) :
    put y (fun t => f (t ++ [y])) w = if y ∈ w then f w else 0 := by
  induction w generalizing f with
  | nil => simp [put]
  | cons x w ih =>
    have hx : graph N (fun t => f (x :: t)) := fun s u v t huv =>
      hf (x :: s) u v t huv
    rw [put]
    simp only [List.cons_append, List.mem_cons]
    rw [ih hx]
    by_cases he : x = y
    · subst x
      have hh : f (y :: w) = (-1 : K) ^ w.length * f (w ++ [y]) :=
        shift_to_end hf hu [] w
      rw [← hh]
      by_cases hy : y ∈ w
      · simp [hy, repeated hf hu hy]
      · simp [hy]
    · simp [he, Ne.symm he]

end ACG.Spectator
