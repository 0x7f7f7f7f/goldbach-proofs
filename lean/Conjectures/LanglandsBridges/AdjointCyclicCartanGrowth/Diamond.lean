import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Field K]

theorem pair_cases {l r m s : List A} {a b c d : A}
    (h : l ++ a :: b :: r = m ++ c :: d :: s) (hle : l.length ≤ m.length) :
    (l = m ∧ a = c ∧ b = d ∧ r = s) ∨
    (m = l ++ [a] ∧ c = b ∧ r = d :: s) ∨
    ∃ t, m = l ++ a :: b :: t ∧ r = t ++ c :: d :: s := by
  rcases List.append_eq_append_iff.mp h with ⟨t, rfl, ht⟩ | ⟨t, ht, _⟩
  · rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at ht
      exact Or.inl ⟨(List.append_nil _).symm, ht⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact Or.inr (Or.inr ⟨t, rfl, rfl⟩)
  · have he : l.length = m.length := by
      rw [ht, List.length_append] at hle ⊢
      omega
    obtain ⟨hl, hr⟩ := List.append_inj h he
    simp only [List.cons.injEq] at hr
    exact Or.inl ⟨hl, hr⟩

variable [DecidableEq A]

def force (N : A → A → Prop) (f : List A → K) (w : List A) (z : K) : Prop :=
  ∃ (l : List A) (a b : A) (r : List A), N a b ∧ w = l ++ a :: b :: r ∧
    z = if a = b then 0 else -f (l ++ b :: a :: r)

private def swapVal (a b : A) (z : K) : K := if a = b then 0 else -z

private theorem swapVal_congr (a b : A) {x y : K} (h : a ≠ b → x = y) :
    swapVal a b x = swapVal a b y := by
  unfold swapVal
  split
  · rfl
  · rename_i hn
    rw [h hn]

variable [CharZero K] {N : A → A → Prop} {f : List A → K} {P : List A → Prop}

private theorem swapVal_read
    (hgraph : ∀ (l : List A) (a b : A) (r : List A), N a b → P (l ++ a :: b :: r) →
      f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0)
    (l : List A) (a b : A) (r : List A) (hab : N a b) (hp : P (l ++ a :: b :: r)) :
    f (l ++ a :: b :: r) = swapVal a b (f (l ++ b :: a :: r)) := by
  have h := hgraph l a b r hab hp
  unfold swapVal
  split
  · subst b
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · exact eq_neg_of_add_eq_zero_left h

private theorem diamond_disjoint
    (hgraph : ∀ (l : List A) (a b : A) (r : List A), N a b → P (l ++ a :: b :: r) →
      f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0)
    (l t s : List A) (a b c d : A) (hab : N a b) (hcd : N c d)
    (hl : a ≠ b → P (l ++ b :: a :: (t ++ c :: d :: s)))
    (hr : c ≠ d → P (l ++ a :: b :: (t ++ d :: c :: s))) :
    swapVal a b (f (l ++ b :: a :: (t ++ c :: d :: s))) =
    swapVal c d (f (l ++ a :: b :: (t ++ d :: c :: s))) := by
  let z := f (l ++ b :: a :: (t ++ d :: c :: s))
  have left : swapVal a b (f (l ++ b :: a :: (t ++ c :: d :: s))) =
      swapVal a b (swapVal c d z) := by
    refine swapVal_congr a b fun h ↦ ?_
    have H := swapVal_read hgraph (l ++ b :: a :: t) c d s hcd
    simp only [List.append_assoc, List.cons_append] at H
    exact H (hl h)
  have right : swapVal c d (f (l ++ a :: b :: (t ++ d :: c :: s))) =
      swapVal c d (swapVal a b z) :=
    swapVal_congr c d fun h ↦ swapVal_read hgraph l a b _ hab (hr h)
  rw [left, right]
  unfold swapVal
  split_ifs <;> simp

private theorem diamond_overlap (hpos : Poset N)
    (hP : ∀ (l : List A) (a b : A) (r : List A), N a b → a ≠ b →
      P (l ++ a :: b :: r) → P (l ++ b :: a :: r))
    (hgraph : ∀ (l : List A) (a b : A) (r : List A), N a b → P (l ++ a :: b :: r) →
      f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0)
    (l r : List A) (a b c : A) (hab : N a b) (hbc : N b c)
    (hl : a ≠ b → P (l ++ b :: a :: c :: r))
    (hr : b ≠ c → P (l ++ a :: c :: b :: r)) :
    swapVal a b (f (l ++ b :: a :: c :: r)) = swapVal b c (f (l ++ a :: c :: b :: r)) := by
  have hac := hpos.trans hab hbc
  let z := f (l ++ c :: b :: a :: r)
  have left : swapVal a b (f (l ++ b :: a :: c :: r)) =
      swapVal a b (swapVal a c (swapVal b c z)) := by
    refine swapVal_congr a b fun h ↦ ?_
    have H := swapVal_read hgraph (l ++ [b]) a c r hac
    have H' := hP (l ++ [b]) a c r hac
    simp only [List.append_assoc, List.cons_append, List.nil_append] at H H'
    rw [H (hl h)]
    exact swapVal_congr a c fun h' ↦ swapVal_read hgraph l b c _ hbc (H' h' (hl h))
  have right : swapVal b c (f (l ++ a :: c :: b :: r)) =
      swapVal b c (swapVal a c (swapVal a b z)) := by
    refine swapVal_congr b c fun h ↦ ?_
    rw [swapVal_read hgraph l a c _ hac (hr h)]
    refine swapVal_congr a c fun h' ↦ ?_
    have H := swapVal_read hgraph (l ++ [c]) a b r hab
    simp only [List.append_assoc, List.cons_append, List.nil_append] at H
    exact H (hP l a c _ hac h' (hr h))
  rw [left, right]
  unfold swapVal
  split_ifs <;> simp

private theorem diamond_ordered (hpos : Poset N)
    (hP : ∀ (l : List A) (a b : A) (r : List A), N a b → a ≠ b →
      P (l ++ a :: b :: r) → P (l ++ b :: a :: r))
    (hgraph : ∀ (l : List A) (a b : A) (r : List A), N a b → P (l ++ a :: b :: r) →
      f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0)
    {l r m s : List A} {a b c d : A}
    (h : l ++ a :: b :: r = m ++ c :: d :: s) (hle : l.length ≤ m.length)
    (hab : N a b) (hcd : N c d) (hl : a ≠ b → P (l ++ b :: a :: r))
    (hr : c ≠ d → P (m ++ d :: c :: s)) :
    swapVal a b (f (l ++ b :: a :: r)) = swapVal c d (f (m ++ d :: c :: s)) := by
  rcases pair_cases h hle with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · rfl
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at hr ⊢
    exact diamond_overlap hpos hP hgraph _ _ _ _ _ hab hcd hl hr
  · simp only [List.append_assoc, List.cons_append] at hr ⊢
    exact diamond_disjoint hgraph _ _ _ _ _ _ _ hab hcd hl hr

theorem force_unique (hpos : Poset N) {P : List A → Prop}
    (hP : ∀ (l : List A) (a b : A) (r : List A), N a b → a ≠ b →
      P (l ++ a :: b :: r) → P (l ++ b :: a :: r))
    (hgraph : ∀ (l : List A) (a b : A) (r : List A), N a b → P (l ++ a :: b :: r) →
      f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0)
    {w : List A} {z t : K}
    (hw : ∀ (l : List A) (a b : A) (r : List A), N a b → a ≠ b →
      w = l ++ a :: b :: r → P (l ++ b :: a :: r))
    (h1 : force N f w z) (h2 : force N f w t) : z = t := by
  obtain ⟨l, a, b, r, hab, hL, rfl⟩ := h1
  obtain ⟨m, c, d, s, hcd, hR, rfl⟩ := h2
  have hl := fun h ↦ hw l a b r hab h hL
  have hr := fun h ↦ hw m c d s hcd h hR
  rcases le_total l.length m.length with h | h
  · exact diamond_ordered hpos hP hgraph (hL.symm.trans hR) h hab hcd hl hr
  · exact (diamond_ordered hpos hP hgraph (hR.symm.trans hL) h hcd hab hr hl).symm

end ACG
