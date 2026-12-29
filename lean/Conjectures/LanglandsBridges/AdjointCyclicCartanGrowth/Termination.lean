import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical

namespace ACG

namespace CyclicOrderRank

variable {A : Type} [DecidableEq A] {N : A → A → Prop} {S : Finset A}

private def hit (a x : A) : ℕ := if a = x then 1 else 0

private theorem hit_self (x : A) : hit x x = 1 := ite_eq_left rfl

private theorem hit_mul_zero {a b x y : A} (h : ¬(a = x ∧ b = y)) :
    hit a x * hit b y = 0 := by
  by_cases ha : a = x
  · have hb : b ≠ y := fun h' => h ⟨ha, h'⟩
    simp [hit, hb]
  · simp [hit, ha]

private theorem count_cons (a x : A) (w : List A) :
    (a :: w).count x = w.count x + hit a x := by
  simp [List.count_cons, hit]

private def pairs (x y : A) : List A → ℕ
  | [] => 0
  | a :: w => pairs x y w + hit a x * w.count y

private theorem pairs_append (x y : A) (l t : List A) :
    pairs x y (l ++ t) = pairs x y l + pairs x y t + l.count x * t.count y := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
      rw [List.cons_append, pairs, ih, pairs, List.count_append, count_cons]
      ring

private theorem pairs_rotate (x y a : A) (w : List A) :
    pairs x y (a :: w) + hit a y * (a :: w).count x =
    pairs x y (w ++ [a]) + hit a x * (a :: w).count y := by
  rw [pairs_append]
  simp only [pairs, count_cons, List.count_nil]
  ring

private theorem pairs_swap (x y : A) (l : List A) (a b : A) (t : List A) :
    pairs x y (l ++ a :: b :: t) + hit b x * hit a y =
    pairs x y (l ++ b :: a :: t) + hit a x * hit b y := by
  rw [pairs_append, pairs_append]
  simp only [pairs, count_cons]
  ring

private def factor (x : A) (w : List A) : ℕ := w.length.factorial / w.count x

private theorem factor_perm {v w : List A} (h : v.Perm w) (x : A) :
    factor x v = factor x w := by
  rw [factor, factor, h.length_eq, h.count_eq x]

private theorem count_factor {x : A} {w : List A} (hx : x ∈ w) :
    w.count x * factor x w = w.length.factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (List.count_pos_iff.mpr hx) List.count_le_length)

private theorem factor_pos {x : A} {w : List A} (hx : x ∈ w) : 0 < factor x w := by
  have hp := Nat.factorial_pos w.length
  rw [← count_factor hx] at hp
  exact Nat.pos_of_mul_pos_left hp

private def score (x y : A) (w : List A) : ℕ :=
  pairs x y w * (factor x w * factor y w)

private theorem score_swap (x y : A) (l : List A) (a b : A) (t : List A)
    (h : ¬(b = x ∧ a = y)) :
    score x y (l ++ a :: b :: t) = score x y (l ++ b :: a :: t) +
      hit a x * hit b y * (factor x (l ++ a :: b :: t) * factor y (l ++ a :: b :: t)) := by
  have hp := (List.Perm.swap a b t).append_left l
  have hs := pairs_swap x y l a b t
  rw [hit_mul_zero h, add_zero] at hs
  rw [score, score, hs, add_mul, factor_perm hp, factor_perm hp]

private def defect (a x : A) (w : List A) : ℕ :=
  hit a x * factor x w * w.length.factorial

private def boundary (S : Finset A) (x y : A) (f : List A → ℕ) : Prop :=
  ∀ (a : A) (w : List A), (a :: w).toFinset = S →
    f (a :: w) + defect a y (a :: w) = f (w ++ [a]) + defect a x (a :: w)

private theorem boundary.of_score {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    boundary S x y (score x y) := by
  intro a w hw
  have hx' : x ∈ a :: w := List.mem_toFinset.mp (hw.symm ▸ hx)
  have hy' : y ∈ a :: w := List.mem_toFinset.mp (hw.symm ▸ hy)
  have hp : (w ++ [a]).Perm (a :: w) := List.perm_append_comm
  have h := congrArg (fun m => m * (factor x (a :: w) * factor y (a :: w)))
    (pairs_rotate x y a w)
  have he : hit a y * (a :: w).count x * (factor x (a :: w) * factor y (a :: w)) =
      defect a y (a :: w) := by
    rw [defect, ← count_factor hx']
    ac_rfl
  have he' : hit a x * (a :: w).count y * (factor x (a :: w) * factor y (a :: w)) =
      defect a x (a :: w) := by
    rw [defect, ← count_factor hy']
    ac_rfl
  rw [add_mul, add_mul, he, he'] at h
  rw [score, score, factor_perm hp, factor_perm hp]
  exact h

private theorem boundary.add {x y z : A} {f g : List A → ℕ}
    (hf : boundary S x y f) (hg : boundary S y z g) :
    boundary S x z (fun w => f w + g w) := by
  intro a w hw
  have h₁ := hf a w hw
  have h₂ := hg a w hw
  dsimp only
  omega

private theorem boundary.rotate {x : A} {f : List A → ℕ}
    (hf : boundary S x x f) (w : List A) (hw : w.toFinset = S) :
    f (w.rotate 1) = f w := by
  cases w with
  | nil => rfl
  | cons a w =>
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact (Nat.add_right_cancel (hf a w hw)).symm

private def neutral (N : A → A → Prop) (f : List A → ℕ) : Prop :=
  ∀ (l : List A) (a b : A) (t : List A), N a b →
    f (l ++ a :: b :: t) = f (l ++ b :: a :: t)

private theorem linked_neutral {x y : A} (h : linked N S x y) :
    neutral N (score x y) := by
  intro l a b t hab
  have h₁ : ¬(a = x ∧ b = y) := by
    rintro ⟨rfl, rfl⟩
    exact h.2.2.2.1 hab
  have h₂ : ¬(b = x ∧ a = y) := by
    rintro ⟨rfl, rfl⟩
    exact h.2.2.2.2 hab
  rw [score_swap x y l a b t h₂, hit_mul_zero h₁, zero_mul, add_zero]

private theorem along_path {x y : A} (h : Relation.ReflTransGen (linked N S) x y) :
    ∃ f, boundary S x y f ∧ neutral N f := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | @tail y z _ hyz ih =>
      obtain ⟨f, hf, hn⟩ := ih
      refine ⟨fun w => f w + score y z w, hf.add (boundary.of_score hyz.1 hyz.2.1), ?_⟩
      intro l a b t hab
      exact congrArg₂ Nat.add (hn l a b t hab) (linked_neutral hyz l a b t hab)

private theorem pair_rank (hpos : Poset N) (hconn : connected N S) (x y : A) :
    ∃ r : List A → ℕ,
      (∀ w : List A, w.toFinset = S → r (w.rotate 1) = r w) ∧
      ∀ (l : List A) (a b : A) (t : List A), N a b → a ≠ b →
        (l ++ a :: b :: t).toFinset = S →
        r (l ++ b :: a :: t) ≤ r (l ++ a :: b :: t) ∧
        (a = x → b = y → r (l ++ b :: a :: t) < r (l ++ a :: b :: t)) := by
  by_cases h : x ∈ S ∧ y ∈ S ∧ N x y
  · obtain ⟨hx, hy, hxy⟩ := h
    obtain ⟨f, hf, hn⟩ := along_path (hconn y hy x hx)
    refine ⟨fun w => score x y w + f w, ((boundary.of_score hx hy).add hf).rotate, ?_⟩
    intro l a b t hab hne _
    have hr : ¬(b = x ∧ a = y) := by
      rintro ⟨rfl, rfl⟩
      exact hne (hpos.antisymm hab hxy)
    dsimp only
    rw [hn l a b t hab, score_swap x y l a b t hr]
    constructor
    · exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    · intro ha hb
      rw [← ha, ← hb, hit_self, hit_self, one_mul, one_mul]
      have h₁ : 0 < factor a (l ++ a :: b :: t) := factor_pos (by simp)
      have h₂ : 0 < factor b (l ++ a :: b :: t) := factor_pos (by simp)
      exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (Nat.mul_pos h₁ h₂)) _
  · refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    intro l a b t hab _ hs
    refine ⟨le_rfl, ?_⟩
    intro ha hb
    apply False.elim
    apply h
    rw [← ha, ← hb, ← hs]
    exact ⟨by simp, by simp, hab⟩

end CyclicOrderRank

open CyclicOrderRank in
theorem cyclic_rank {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop}
    {S : Finset A} (hpos : Poset N) (hconn : connected N S) :
    ∃ r : List A → ℕ,
      (∀ w : List A, w.toFinset = S → r (w.rotate 1) = r w) ∧
      (∀ (l : List A) (a b : A) (t : List A), N a b → a ≠ b →
        (l ++ a :: b :: t).toFinset = S → r (l ++ b :: a :: t) < r (l ++ a :: b :: t)) := by
  choose R hR using pair_rank hpos hconn
  refine ⟨fun w => ∑ q : A × A, R q.1 q.2 w, ?_, ?_⟩
  · intro w hw
    exact Finset.sum_congr rfl fun q _ => (hR q.1 q.2).1 w hw
  · intro l a b t hab hne hs
    apply Finset.sum_lt_sum
    · intro q _
      exact ((hR q.1 q.2).2 l a b t hab hne hs).1
    · exact ⟨(a, b), Finset.mem_univ _, ((hR a b).2 l a b t hab hne hs).2 rfl rfl⟩

end ACG
