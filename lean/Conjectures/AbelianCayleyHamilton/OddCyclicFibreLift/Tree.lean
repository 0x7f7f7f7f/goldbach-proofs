import Mathlib

open Equiv
namespace Fibre

section
variable {Q : Type} [DecidableEq Q] {t : ℕ}
  {b : Fin t → Perm Q} {a : Fin t} {E F : Fin t → Finset Q} {S : Finset Q}

private def edgeSum (b : Fin t → Perm Q) (w : Fin t → Q → ZMod 2)
    (q : Q) (i : Fin t) (x : Q) :=
  (if x = q then w i x else 0) + (if b i x = q then w i x else 0)

private structure PartialTree (b : Fin t → Perm Q) (a : Fin t)
    (E : Fin t → Finset Q) (S : Finset Q) (F : Fin t → Finset Q) : Prop where
  inside : ∀ i, ∀ x ∈ F i, x ∈ S ∧ b i x ∈ S
  allowed : ∀ i, i ≠ a → F i ⊆ E i
  forced : ∀ i, ∀ x ∈ E i, x ∈ S → b i x ∈ S → x ∈ F i
  count : (∑ i, (F i).card) + 1 = S.card
  conn : ∀ f : Q → ℤ, (∀ i, ∀ q ∈ F i, f q = f (b i q)) →
    ∀ x ∈ S, ∀ y ∈ S, f x = f y
  free : ∀ w : Fin t → Q → ZMod 2,
    (∀ q, (∑ i, ∑ x ∈ F i, edgeSum b w q i x) = 0) →
    ∀ i, ∀ x ∈ F i, w i x = 0

private def grow (F : Fin t → Finset Q) (i : Fin t) (x : Q) (j : Fin t) :=
  if j = i then insert x (F j) else F j

private lemma grow_mem {i j : Fin t} {x z : Q} :
    z ∈ grow F i x j ↔ (j = i ∧ z = x) ∨ z ∈ F j := by
  by_cases h : j = i <;> simp [grow, h]

private lemma grow_sum {M : Type} [AddCommMonoid M] {i : Fin t} {x : Q}
    (hx : x ∉ F i) (f : Fin t → Q → M) :
    (∑ j, ∑ z ∈ grow F i x j, f j z) = f i x + ∑ j, ∑ z ∈ F j, f j z := by
  have h (j : Fin t) : (∑ z ∈ grow F i x j, f j z) =
      (if j = i then f i x else 0) + ∑ z ∈ F j, f j z := by
    by_cases hj : j = i
    · subst j
      simp [grow, Finset.sum_insert hx]
    · simp [grow, hj]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private lemma extend_tree (h : PartialTree b a E S F)
    {i : Fin t} {x y : Q} (hy : y ∉ S)
    (hc : (x ∈ S ∧ b i x = y) ∨ (x = y ∧ b i x ∈ S))
    (ha : i ≠ a → x ∈ E i)
    (hm : ∀ j, ∀ z ∈ E j, (z ∈ S ∧ b j z = y) ∨ (z = y ∧ b j z ∈ S) →
      j = i ∧ z = x)
    (hn : ∀ j z, b j z ≠ z) :
    PartialTree b a E (insert y S) (grow F i x) := by
  have hx : x ∉ F i := by
    intro hx
    obtain ⟨h1, h2⟩ := h.inside i x hx
    rcases hc with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hy h2
    · exact hy h1
  constructor
  · intro j z hz
    rcases grow_mem.mp hz with ⟨rfl, rfl⟩ | hz
    · simp only [Finset.mem_insert]
      tauto
    · exact ⟨Finset.mem_insert_of_mem (h.inside j z hz).1,
        Finset.mem_insert_of_mem (h.inside j z hz).2⟩
  · intro j hj z hz
    rcases grow_mem.mp hz with ⟨rfl, rfl⟩ | hz
    · exact ha hj
    · exact h.allowed j hj hz
  · intro j z hz h1 h2
    apply grow_mem.mpr
    rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp h2 with h2 | h2
    · exact (hn j z (h2.trans h1.symm)).elim
    · exact Or.inl (hm j z hz (.inr ⟨h1,h2⟩))
    · exact Or.inl (hm j z hz (.inl ⟨h1,h2⟩))
    · exact Or.inr (h.forced j z hz h1 h2)
  · have hh := grow_sum hx (fun _ _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hh
    rw [hh, Finset.card_insert_of_notMem hy, ← h.count, add_comm 1]
  · intro f hf
    have hold := h.conn f (fun j z hz => hf j z (grow_mem.mpr (.inr hz)))
    have hnew := hf i x (grow_mem.mpr (.inl ⟨rfl, rfl⟩))
    have hlink : ∃ r ∈ S, f y = f r := by
      rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · exact ⟨x, h1, hnew.symm⟩
      · exact ⟨b i x, h2, hnew⟩
    obtain ⟨r, hr, hr'⟩ := hlink
    have he (v) (hv : v ∈ insert y S) : f v = f r := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hr'
      · exact hold v hv r hr
    exact fun v hv u hu => (he v hv).trans (he u hu).symm
  · intro w hw
    have hw' (q : Q) := (grow_sum hx (edgeSum b w q)).symm.trans (hw q)
    have hold : (∑ j, ∑ z ∈ F j, edgeSum b w y j z) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z hz => ?_
      obtain ⟨h1, h2⟩ := h.inside j z hz
      simp [edgeSum, ne_of_mem_of_not_mem h1 hy, ne_of_mem_of_not_mem h2 hy]
    have hw0 : w i x = 0 := by
      have hw1 := hw' y
      rw [hold, add_zero] at hw1
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [edgeSum, ne_of_mem_of_not_mem h1 hy, h2] using hw1
      · simpa [edgeSum, h1, hn] using hw1
    intro j z hz
    rcases grow_mem.mp hz with ⟨rfl, rfl⟩ | hz
    · exact hw0
    · apply h.free w _ j z hz
      intro q
      simpa [edgeSum, hw0] using hw' q

end
theorem tree {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {t : ℕ} (b : Fin t → Perm Q) (a : Fin t)
    (hb : (b a).IsCycleOn Set.univ) (hn : ∀ i x, b i x ≠ x)
    (E : Fin t → Finset Q) (he : E a = ∅)
    (hm : ∀ i j x y q, x ∈ E i → y ∈ E j → (x=q ∨ b i x=q) → (y=q ∨ b j y=q) →
      i=j ∧ x=y) :
    ∃ F : Fin t → Finset Q, (∀ i, i ≠ a → F i = E i) ∧
      (∑ i, (F i).card) + 1 = Fintype.card Q ∧
      (∀ f : Q → ℤ, (∀ i, ∀ q ∈ F i, f q = f (b i q)) → ∀ x y, f x = f y) ∧
      (∀ w : Fin t → Q → ZMod 2,
        (∀ q, (∑ i, ∑ x ∈ F i,
          ((if x = q then w i x else 0) + (if b i x = q then w i x else 0))) = 0) →
        ∀ i, ∀ x ∈ F i, w i x = 0)
    := by
  classical
  let candidates := Finset.univ.filter (fun S : Finset Q => ∃ F, PartialTree b a E S F)
  obtain ⟨r⟩ := ‹Nonempty Q›
  have hstart : PartialTree b a E {r} (fun _ => ∅) := by
    constructor
    · simp
    · simp
    · intro i x hi hx hb'
      by_cases hia : i = a
      · rw [hia, he] at hi
        exact (Finset.notMem_empty _ hi).elim
      simp only [Finset.mem_singleton] at hx hb'
      exact (hn i x (hb'.trans hx.symm)).elim
    · simp
    · simp
    · simp
  have hne : candidates.Nonempty :=
    ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hstart⟩⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card hne
  obtain ⟨F, h⟩ := (Finset.mem_filter.mp hS).2
  have hext {y : Q} {F' : Fin t → Finset Q}
      (h' : PartialTree b a E (insert y S) F') : y ∈ S := by
    by_contra hy
    have hle := hmax (insert y S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h'⟩)
    rw [Finset.card_insert_of_notMem hy] at hle
    omega
  have hstable (v : Q) (hv : v ∈ S) : b a v ∈ S := by
    by_contra hy
    by_cases hc : ∃ i, ∃ x ∈ E i,
        (x ∈ S ∧ b i x = b a v) ∨ (x = b a v ∧ b i x ∈ S)
    · obtain ⟨i, x, hx, ht⟩ := hc
      apply hy
      refine hext (extend_tree h hy ht (fun _ => hx) ?_ hn)
      intro j z hz hz'
      exact hm j i z x (b a v) hz hx (hz'.elim (fun e => .inr e.2) (fun e => .inl e.1))
        (ht.elim (fun e => .inr e.2) (fun e => .inl e.1))
    · apply hy
      exact hext (extend_tree h (i := a) (x := v) hy (.inl ⟨hv, rfl⟩)
        (fun hne => (hne rfl).elim) (fun j z hz hcross => (hc ⟨j,z,hz,hcross⟩).elim) hn)
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < S.card by rw [← h.count]; omega)
  have hall (y : Q) : y ∈ S := by
    obtain ⟨n, hn'⟩ := (hb.2 (Set.mem_univ s) (Set.mem_univ y)).exists_nat_pow_eq
    rw [← hn']
    clear hn'
    induction n with
    | zero => simpa using hs
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hstable _ ih
  refine ⟨F, ?_, ?_, ?_, h.free⟩
  · intro i hi
    exact Finset.Subset.antisymm (h.allowed i hi)
      (fun x hx => h.forced i x hx (hall x) (hall _))
  · rw [h.count, show S = Finset.univ from Finset.eq_univ_of_forall hall, Finset.card_univ]
  · exact fun f hf x y => h.conn f hf x (hall x) y (hall y)

end Fibre
