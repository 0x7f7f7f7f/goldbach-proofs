import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.SpectatorInsert

noncomputable section
open scoped Classical
namespace ACG.Spectator

variable {A K : Type} [Field K] {N : A → A → Prop}
  {y : A} {f g : List A → K} {n : ℕ}

private theorem tail_turn (ht : tail N g) (hu : ∀ z, N y z ∨ N z y)
    (l r : List A) (hl : l ≠ []) :
    g (l ++ [y] ++ r) = (-1 : K) ^ r.length * g (l ++ r ++ [y]) := by
  cases l with
  | nil => contradiction
  | cons x l =>
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      shift_to_end (ht x) hu l r

private theorem append_rotate (ht : tail N g) (hu : ∀ z, N y z ∨ N z y)
    (w : List A) {i : ℕ} (hi : i < w.length) :
    g ((w ++ [y]).rotate i) = (-1 : K) ^ i * g (w.rotate i ++ [y]) := by
  have hl : w.drop i ≠ [] := by
    intro h
    have he := congrArg List.length h
    rw [List.length_drop, List.length_nil] at he
    omega
  have hi' : i ≤ (w ++ [y]).length := by simp; omega
  rw [List.rotate_eq_drop_append_take hi', List.rotate_eq_drop_append_take hi.le,
    List.take_append_of_le_length hi.le, List.drop_append_of_le_length hi.le,
    tail_turn ht hu _ _ hl, List.length_take_of_le hi.le]

theorem append_cycsum (hn : 0 < n) (ht : tail N g) (hu : ∀ z, N y z ∨ N z y)
    (hc : cycsum K (n + 1) g) (hz : ∀ w, g (y :: w) = 0) :
    cycsum K n (fun w => g (w ++ [y])) := by
  intro w hw
  have he := hc (w ++ [y]) (by simp [hw])
  have hr : (w ++ [y]).rotate n = y :: w := by
    rw [← hw, List.rotate_append_length_eq]
    rfl
  rw [Finset.sum_range_succ, hr, hz w, mul_zero, add_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) he
  have hlt : i < w.length := hw.symm ▸ Finset.mem_range.mp hi
  rw [append_rotate ht hu w hlt, ← mul_assoc, ← mul_pow, sgn_succ K hn, neg_mul_neg,
    mul_one]

theorem append_tail (ht : tail N g) (y : A) :
    tail N (fun w => g (w ++ [y])) := by
  intro x l a b r h
  simpa only [List.cons_append, List.append_assoc] using ht x l a b (r ++ [y]) h

variable [DecidableEq A] {S : Finset A}

private theorem set_swap (l : List A) (a b : A) (r : List A) :
    (l ++ a :: b :: r).toFinset = (l ++ b :: a :: r).toFinset := by
  simp only [List.toFinset_append, List.toFinset_cons, Finset.insert_comm a b]

private theorem set_rotate (w : List A) (i : ℕ) :
    (w.rotate i).toFinset = w.toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_rotate]

private theorem core_data (S : Finset A) (hd : deg n g) (ht : tail N g)
    (hc : cycsum K n g) :
    ∃ u : List A → K, exactSupport n S u ∧ tail N u ∧ cycsum K n u ∧
      ∀ w : List A, w.toFinset = S → u w = g w := by
  refine ⟨fun w => if w.toFinset = S then g w else 0, ?_, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only at hw
    split_ifs at hw with he
    · exact ⟨hd w hw, he⟩
    · contradiction
  · intro x l a b r hab
    have he := set_swap (x :: l) a b r
    simp only [List.cons_append] at he
    simp only [he]
    split_ifs
    · exact ht x l a b r hab
    · exact add_zero _
  · intro w hw
    by_cases he : w.toFinset = S
    · simp only [set_rotate, he, ite_true]
      exact hc w hw
    · simp [set_rotate, he]
  · exact fun w hw => ite_eq_left hw

/-- Separate choices on sets of occurring letters are compatible with rotations and swaps. -/
private theorem assemble (hfull : ∀ w, g w ≠ 0 → S ⊆ w.toFinset) (hd : deg n g)
    (h : ∀ U : Finset A, ∃ f : List A → K, graph N f ∧
      ∀ w : List A, w.length = n → S ⊆ w.toFinset → w.toFinset = U → del K n f w = g w) :
    ∃ f, (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ graph N f ∧ del K n f = g := by
  choose F hF hh using h
  refine ⟨fun w => if w.length = n ∧ S ⊆ w.toFinset then F w.toFinset w else 0,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only at hw
    split_ifs at hw with he
    · exact he.2
    · contradiction
  · intro w hw
    dsimp only at hw
    split_ifs at hw with he
    · exact he.1
    · contradiction
  · intro l a b r hab
    simp only [set_swap l a b r, List.length_append, List.length_cons]
    split_ifs
    · exact hF _ l a b r hab
    · exact add_zero _
  · funext w
    simp only [del, List.length_rotate, set_rotate]
    split_ifs with hw
    · exact hh _ w hw.1 hw.2 rfl
    · have hz : g w = 0 := by
        by_contra he
        exact hw ⟨hd w he, hfull w he⟩
      simp [hz]

private theorem append_data (hu : universal N S) (hy : y ∉ S) (hn : 0 < n)
    (hfull : ∀ w, g w ≠ 0 → S ⊆ w.toFinset) (hd : deg (n + 1) g)
    (ht : tail N g) (hc : cycsum K (n + 1) g)
    (hz : ∀ z, z ∉ S → ∀ w, g (z :: w) = 0) :
    let u := fun w => g (w ++ [y])
    (∀ w, u w ≠ 0 → S ⊆ w.toFinset) ∧ deg n u ∧ tail N u ∧ cycsum K n u ∧
      ∀ z, z ∉ S → ∀ w, u (z :: w) = 0 := by
  refine ⟨?_, ?_, append_tail ht y, append_cycsum hn ht (hu y hy) hc (hz y hy), ?_⟩
  · intro w hw
    have he := hfull (w ++ [y]) hw
    rw [List.toFinset_append, Finset.union_comm] at he
    simpa [Finset.subset_insert_iff_of_notMem hy] using he
  · intro w hw
    simpa using hd (w ++ [y]) hw
  · exact fun z hz' w => hz z hz' (w ++ [y])

private theorem lift_solution [CharZero K] (hn : 0 < n) (hu : ∀ z, N y z ∨ N z y)
    (ht : tail N g) (hz : ∀ w, g (y :: w) = 0)
    (he : del K n f = fun w => g (w ++ [y])) (w : List A)
    (hw : w.length = n + 1) (hy : y ∈ w) : del K (n + 1) (put y f) w = g w := by
  cases w with
  | nil => contradiction
  | cons x w =>
    have hl : w.length = n := by simpa using hw
    rw [del_put hn y f x hl, he]
    simp only [List.cons_append]
    rw [put_recovers (ht x) hu]
    by_cases h : y ∈ w
    · exact ite_eq_left h
    · have hxy := (List.mem_cons.mp hy).resolve_right h
      rw [ite_eq_right h, ← hxy, hz]

private theorem small_solution (hs : 3 ≤ S.card) (hn : n < 3)
    (hfull : ∀ w, g w ≠ 0 → S ⊆ w.toFinset) (hd : deg n g) :
    ∃ f, (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ graph N f ∧ del K n f = g := by
  refine ⟨fun _ => 0, fun _ h => False.elim (h rfl), fun _ h => False.elim (h rfl),
    fun _ _ _ _ _ => add_zero _, ?_⟩
  funext w
  have hz : g w = 0 := by
    by_contra h
    have := (Finset.card_le_card (hfull w h)).trans w.toFinset_card_le
    rw [hd w h] at this
    omega
  simp [del, hz]

theorem exact_of_core [CharZero K] (hu : universal N S) (hs : 3 ≤ S.card) (hn : 3 ≤ n)
    (hcore : ∀ (m : ℕ) (u : List A → K), 3 ≤ m →
      exactSupport m S u → tail N u → cycsum K m u →
      ∃ F : List A → K, exactSupport m S F ∧ graph N F ∧ del K m F = u)
    (hfull : ∀ w, g w ≠ 0 → S ⊆ w.toFinset) (hd : deg n g)
    (ht : tail N g) (hc : cycsum K n g)
    (hz : ∀ y, y ∉ S → ∀ w, g (y :: w) = 0) :
    ∃ f, (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ graph N f ∧ del K n f = g := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    have hn' : 0 < n := by omega
    apply assemble hfull hd
    intro U
    by_cases e : U ⊆ S
    · obtain ⟨u, hu', hut, huc, hue⟩ := core_data S hd ht hc
      obtain ⟨f, _, hf, he⟩ := hcore _ u hn hu' hut huc
      refine ⟨f, hf, ?_⟩
      intro w _ hs' hU
      rw [he]
      exact hue w (Finset.Subset.antisymm (hU.symm ▸ e) hs')
    · obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp e
      obtain ⟨huf, hud, hut, huc, huz⟩ := append_data hu hy' hn' hfull hd ht hc hz
      have hsol : ∃ f : List A → K, (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧
          deg n f ∧ graph N f ∧ del K n f = fun w => g (w ++ [y]) := by
        by_cases h : 3 ≤ n
        · exact ih h huf hud hut huc huz
        · exact small_solution hs (by omega) huf hud
      obtain ⟨f, _, _, hf, he⟩ := hsol
      refine ⟨put y f, put_graph hf y, ?_⟩
      intro w hw _ hU
      exact lift_solution hn' (hu y hy') ht (hz y hy') he w hw
        (List.mem_toFinset.mp (hU.symm ▸ hy))

end ACG.Spectator
