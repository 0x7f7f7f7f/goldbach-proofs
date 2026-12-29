import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG.CoreWords

variable {A K : Type} [Field K] {N : A → A → Prop}
variable {w : List A} {n : ℕ}

theorem rotate_one (x : A) (u : List A) : (x :: u).rotate 1 = u ++ [x] := by
  rw [List.rotate_cons_succ, List.rotate_zero]

theorem closed_rotate (h : closed N w) (i : ℕ) : closed N (w.rotate i) := by
  intro j
  rw [List.rotate_rotate]
  exact h (i + j)

theorem reducible_of_not_normal (h : ¬ normal N w) :
    ∃ (l : List A) (a b : A) (r : List A), N a b ∧ w = l ++ a :: b :: r := by
  induction w with
  | nil => exact (h List.isChain_nil).elim
  | cons a l ih =>
    cases l with
    | nil => exact (h (List.isChain_singleton a)).elim
    | cons b r =>
      by_cases hab : N a b
      · exact ⟨[], a, b, r, hab, rfl⟩
      obtain ⟨l, x, y, t, hxy, he⟩ := ih fun h' => h (List.isChain_cons_cons.mpr ⟨hab, h'⟩)
      exact ⟨a :: l, x, y, t, hxy, congrArg (List.cons a) he⟩

theorem not_normal_of_pair (l : List A) (a b : A) (r : List A) (h : N a b) :
    ¬ normal N (l ++ a :: b :: r) :=
  fun hn => (List.isChain_append_cons_cons.mp hn).2.1 h

private theorem normal_twice (h : normal N w) (h' : normal N (w.rotate 1)) :
    normal N ((w.rotate 1).rotate 1) := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact List.isChain_nil
  · simpa only [rotate_one, List.nil_append] using h
  rw [rotate_one, List.cons_append] at h'
  rw [rotate_one, List.cons_append, rotate_one, List.append_assoc]
  apply List.isChain_append_cons_cons.mpr
  exact ⟨List.IsChain.of_cons h', (List.isChain_cons_cons.mp h).1, List.isChain_singleton b⟩

theorem closed_of_normal_rotate (h : normal N w) (h' : normal N (w.rotate 1)) :
    closed N w := by
  have hall (i : ℕ) : normal N (w.rotate i) ∧ normal N ((w.rotate i).rotate 1) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using And.intro h h'
    | succ i ih =>
      rw [← List.rotate_rotate]
      exact ⟨ih.2, normal_twice ih.1 ih.2⟩
  exact fun i => (hall i).1

-- In a word with a reducible first pair but irreducible tail, every other
-- cut either yields a normal word or leaves a reducible pair in the tail.
private theorem other_cut {u v : List A} {x z : A}
    (hlen : 3 ≤ ((x :: u) ++ z :: v).length)
    (hw : ¬ normal N ((x :: u) ++ z :: v))
    (ht : normal N (((x :: u) ++ z :: v).tail)) :
    normal N ((z :: v) ++ x :: u) ∨ ¬ normal N (((z :: v) ++ x :: u).tail) := by
  cases v with
  | nil =>
    right
    cases u with
    | nil => simp at hlen
    | cons y t =>
      intro h
      have hxy : ¬ N x y := (List.isChain_cons_cons.mp h).1
      exact hw (List.isChain_cons_cons.mpr ⟨hxy, ht⟩)
  | cons y t =>
    apply or_iff_not_imp_right.mpr
    intro h
    have hzy : ¬ N z y := (List.isChain_cons_cons.mp (List.isChain_append.mp ht).2.1).1
    exact List.isChain_cons_cons.mpr ⟨hzy, not_not.mp h⟩

theorem other_rotate (hlen : 3 ≤ w.length) (hw : ¬ normal N w) (ht : normal N w.tail)
    {i : ℕ} (hi : 0 < i) (hlt : i < w.length) :
    normal N (w.rotate i) ∨ ¬ normal N (w.rotate i).tail := by
  have h1 : w.take i ≠ [] := by
    intro e
    have h := congrArg List.length e
    rw [List.length_take, List.length_nil] at h
    omega
  have h2 : w.drop i ≠ [] := by
    intro e
    have h := congrArg List.length e
    rw [List.length_drop, List.length_nil] at h
    omega
  obtain ⟨x,u,hx⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨z,v,hz⟩ := List.exists_cons_of_ne_nil h2
  have e := List.take_append_drop i w
  rw [hx,hz] at e
  rw [List.rotate_eq_drop_append_take hlt.le, hx, hz]
  rw [← e] at hlen hw ht
  exact other_cut hlen hw ht

theorem complete_cycle (hn : 3 ≤ n) {f g : List A → K}
    (hf : cycsum K n f) (hg : cycsum K n g) (hw : w.length = n)
    (heq : ∀ i, i < n → (normal N (w.rotate i) ∨ ¬ normal N (w.rotate i).tail) →
      f (w.rotate i) = g (w.rotate i)) : f w = g w := by
  by_cases h : normal N w ∨ ¬ normal N w.tail
  · simpa only [List.rotate_zero] using heq 0 (by omega) (by simpa only [List.rotate_zero] using h)
  have h1 : ¬ normal N w := fun h' => h (.inl h')
  have h2 : normal N w.tail := not_not.mp fun h' => h (.inr h')
  have hs : (∑ i ∈ Finset.range n, (sgn K n ^ i * f (w.rotate i) -
      sgn K n ^ i * g (w.rotate i))) = 0 := by
    rw [Finset.sum_sub_distrib, hf w hw, hg w hw, sub_self]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at hs
  · simpa only [pow_zero, one_mul, List.rotate_zero, sub_eq_zero] using hs
  · intro i hi hi0
    have hil := Finset.mem_range.mp hi
    rw [heq i hil (other_rotate (by omega) h1 h2 (by omega) (by omega)), sub_self]

variable [DecidableEq A] {S : Finset A}

def inSlice (n : ℕ) (S : Finset A) (w : List A) := w.length = n ∧ w.toFinset = S

theorem rotate_finset (w : List A) (i : ℕ) : (w.rotate i).toFinset = w.toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_rotate]

theorem inSlice.rotate (hw : inSlice n S w) (i : ℕ) : inSlice n S (w.rotate i) := by
  simpa only [inSlice, List.length_rotate, rotate_finset] using hw

theorem inSlice.swap {l r : List A} {a b : A} (hw : inSlice n S (l ++ a :: b :: r)) :
    inSlice n S (l ++ b :: a :: r) := by
  simpa only [inSlice, List.length_append, List.length_cons, List.toFinset_append,
    List.toFinset_cons, Finset.insert_comm b a] using hw

theorem support_zero {f : List A → K} (hf : exactSupport n S f) (hw : ¬ inSlice n S w) :
    f w = 0 := not_ne_iff.mp fun h => hw (hf w h)

end ACG.CoreWords
