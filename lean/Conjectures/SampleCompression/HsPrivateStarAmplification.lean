import Mathlib
open Finset
namespace HS4ListProof

variable {ι V : Type} [DecidableEq ι] [DecidableEq V]

/-- Groups available in the zero sample. F contains the reserved slots. -/
def Valid (F : Finset ι) (r : ℕ) (A : Finset ι) : Prop :=
  A.card ≤ r+1 ∧ (A \ F).card ≤ r ∧ A.Nonempty

/-- A sufficient private-star certificate on groups, using rejection slots. -/
def Witnesses (F : Finset ι) (K W : Finset (Finset ι)) : Prop :=
  ∀ A ∈ W, ∃ i ∈ F, (∀ B ∈ K, i ∉ B) ∧ (∀ B ∈ W, B ≠ A → i ∉ B) ∧ i ∈ A

/-- The restriction of the W6 test to the stars certified above.
An index v gets the all-zero group A right iff miss v is not in A. -/
def Pass (F : Finset ι) (r τ : ℕ) (K : Finset (Finset ι))
    (s : Finset V) (miss : V → ι) (w : V → ℝ) : Prop :=
  ∀ W : Finset (Finset ι), (∀ A ∈ W, Valid F r A) → Witnesses F K W →
    τ < W.card → ∃ A ∈ W, (3:ℝ)/4 ≤ ∑ v ∈ s, if miss v ∈ A then 0 else w v

/-- An untouched block of slots turns any core R into a private star. -/
theorem makeStar {F R : Finset ι} {K : Finset (Finset ι)} {r τ : ℕ}
    (hk : ∀ A ∈ K, Valid F r A) (hr : R.card ≤ r)
    (hF : τ + r + K.card * (r+1) < F.card) :
    ∃ W, (∀ A ∈ W, Valid F r A) ∧ Witnesses F K W ∧ τ < W.card ∧
         ∀ A ∈ W, R ⊆ A := by
  let J := F \ (R ∪ K.biUnion id)
  have hJ : τ < J.card := by
    have h₁ := card_biUnion_le_card_mul K id (r+1) (fun A hA => (hk A hA).1)
    have h₂ := card_union_le R (K.biUnion id)
    have h₃ := le_card_sdiff (R ∪ K.biUnion id) F
    unfold J
    omega
  have fresh (i : ι) (hi : i ∈ J) : i ∈ F ∧ i ∉ R ∧ i ∉ K.biUnion id := by
    simpa only [J, mem_sdiff, mem_union, not_or] using hi
  let W := J.image (fun i => insert i R)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    refine ⟨(card_insert_le i R).trans (by omega), le_trans (card_le_card ?_) hr,
      ⟨i,mem_insert_self i R⟩⟩
    intro j hj
    obtain ⟨hji,hjF⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp hji with he | he
    · exact False.elim (hjF (he.symm ▸ (fresh i hi).1))
    · exact he
  · intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    obtain ⟨hiF, hiR, hiK⟩ := fresh i hi
    refine ⟨i, hiF, ?_, ?_, mem_insert_self i R⟩
    · intro B hB hiB
      exact hiK (mem_biUnion.mpr ⟨B,hB,hiB⟩)
    · intro B hB hne hiB
      obtain ⟨j, _, rfl⟩ := mem_image.mp hB
      have h : i = j := (mem_insert.mp hiB).resolve_right hiR
      exact hne (by rw [h])
  · have hw : W.card = J.card := by
      apply card_image_of_injOn
      intro i hi j _ he
      change insert i R = insert j R at he
      have hij : i ∈ insert j R := by rw [← he]; exact mem_insert_self i R
      exact (mem_insert.mp hij).resolve_right (fresh i hi).2.1
    omega
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact subset_insert i R

omit [DecidableEq V] in
/-- Every set of at most r voters carries at most one quarter of the weight. -/
theorem massCap {F : Finset ι} {K : Finset (Finset ι)} {r τ : ℕ}
    {s : Finset V} {miss : V → ι} {w : V → ℝ}
    (hk : ∀ A ∈ K, Valid F r A) (hF : τ + r + K.card * (r+1) < F.card)
    (pos : ∀ v ∈ s, 0 ≤ w v) (norm : ∑ v ∈ s, w v = 1)
    (pass : Pass F r τ K s miss w) (t : Finset V) (ht : t ⊆ s) (hc : t.card ≤ r) :
    ∑ v ∈ t, w v ≤ 1/4 := by
  obtain ⟨W, good, cert, large, sup⟩ :=
    makeStar (R := t.image miss) hk (card_image_le.trans hc) hF
  obtain ⟨A, hA, score⟩ := pass W good cert large
  have hsub : t ⊆ s.filter (fun v => miss v ∈ A) := by
    intro v hv
    exact mem_filter.mpr ⟨ht hv, sup A hA (mem_image_of_mem miss hv)⟩
  have hbound := sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun v hv _ => pos v (mem_filter.mp hv).1)
  have split : (∑ v ∈ s.filter (fun v => miss v ∈ A), w v) +
      (∑ v ∈ s, if miss v ∈ A then 0 else w v) = 1 := by
    rw [sum_filter, ← sum_add_distrib, ← norm]
    apply sum_congr rfl
    intro v _
    split <;> simp
  linarith

/-- Four bins, with strictness when a bin is underfilled. -/
theorem fourBins {r : ℕ} {s : Finset V} {w : V → ℝ}
    (pos : ∀ v ∈ s, 0 < w v) (norm : ∑ v ∈ s, w v = 1)
    (cap : ∀ t ⊆ s, t.card ≤ r → ∑ v ∈ t, w v ≤ 1/4) :
    4*r ≤ s.card := by
  have big : r < s.card := by
    by_contra! h
    linarith [cap s (Subset.refl s) h]
  have strict (t : Finset V) (ht : t ⊆ s) (hc : t.card < r) :
      ∑ v ∈ t, w v < 1/4 := by
    obtain ⟨v,hv,hvt⟩ := exists_mem_notMem_of_card_lt_card (hc.trans big)
    have h := cap (insert v t) (insert_subset hv ht) ((card_insert_le v t).trans hc)
    rw [sum_insert hvt] at h
    linarith [pos v hv]
  have bound (n : ℕ) : ∀ t ⊆ s, t.card < n*r → ∑ v ∈ t, w v < (n:ℝ)/4 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht hc
      rw [Nat.succ_mul] at hc
      rw [Nat.cast_succ]
      by_cases small : t.card < r
      · have := strict t ht small
        linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨u, hu, eq⟩ := exists_subset_card_eq (le_of_not_gt small)
      have rest := ih (t \ u) (Subset.trans sdiff_subset ht)
        (by rw [card_sdiff_of_subset hu,eq]; omega)
      have part := cap u (hu.trans ht) eq.le
      rw [← sum_sdiff hu]
      linarith
  by_contra! h
  have := bound 4 s (Subset.refl s) h
  norm_num at this
  linarith

theorem supportLower {F : Finset ι} {K : Finset (Finset ι)} {r τ : ℕ}
    {s : Finset V} {miss : V → ι} {w : V → ℝ}
    (hk : ∀ A ∈ K, Valid F r A) (hF : τ + r + K.card * (r+1) < F.card)
    (pos : ∀ v ∈ s, 0 < w v) (norm : ∑ v ∈ s, w v = 1)
    (pass : Pass F r τ K s miss w) : 4*r ≤ s.card :=
  fourBins pos norm (massCap hk hF (fun v hv => (pos v hv).le) norm pass)


variable {X : Type} [DecidableEq X]

def Fits (h : X → Bool) (K : Finset (X × Bool)) : Prop :=
  ∀ x b, (x,b) ∈ K → h x = b

def Star (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
  ∀ p ∈ W, ∃ h ∈ G, Fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2

theorem labeledSupportLower {F : Finset ι} {K : Finset (Finset ι)} {r τ : ℕ}
    {S : Finset (X × Bool)} {G : Set (X → Bool)} {tag : Finset ι → X × Bool}
    {s : Finset V} {miss : V → ι} {w : V → ℝ} {pred : V → X → Bool}
    (hk : ∀ A ∈ K, Valid F r A) (hF : τ + r + K.card * (r+1) < F.card)
    (inject : Set.InjOn tag {A | Valid F r A})
    (hs : ∀ A, Valid F r A → tag A ∈ S)
    (realize : ∀ i ∈ F, ∃ h ∈ G, ∀ A, Valid F r A → (h (tag A).1 = (tag A).2 ↔ i ∉ A))
    (err : ∀ v ∈ s, ∀ A, Valid F r A → (pred v (tag A).1 = (tag A).2 ↔ miss v ∉ A))
    (pos : ∀ v ∈ s, 0 < w v) (norm : ∑ v ∈ s, w v = 1)
    (test : ∀ W ⊆ S, Star G (K.image tag) W → τ < W.card →
      ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ v ∈ s, if pred v p.1 = p.2 then w v else 0) :
    4*r ≤ s.card := by
  apply supportLower (miss := miss) hk hF pos norm
  intro W hw cert large
  have sub : W.image tag ⊆ S := by
    intro p hp
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
    exact hs A (hw A hA)
  have star : Star G (K.image tag) (W.image tag) := by
    intro p hp
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
    obtain ⟨i,hi,hK,hW,hiA⟩ := cert A hA
    obtain ⟨h,hG,rule⟩ := realize i hi
    refine ⟨h,hG,?_,?_,fun e => (rule A (hw A hA)).mp e hiA⟩
    · intro x b hb
      obtain ⟨B,hB,hx⟩ := mem_image.mp hb
      have := (rule B (hk B hB)).mpr (hK B hB)
      rw [hx] at this
      exact this
    · intro q hq ne
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
      exact (rule B (hw B hB)).mpr (hW B hB (fun e => ne (congrArg tag e)))
  have eq : (W.image tag).card = W.card :=
    card_image_of_injOn (inject.mono (fun A hA => hw A hA))
  obtain ⟨p,hp,score⟩ := test (W.image tag) sub star (by rw [eq]; exact large)
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
  refine ⟨A,hA,le_trans score (le_of_eq ?_)⟩
  apply sum_congr rfl
  intro v hv
  by_cases hm : miss v ∈ A <;> simp [err v hv A (hw A hA), hm]

end HS4ListProof

theorem Conjectures.SampleCompression.HsPrivateStarAmplification : (by
  classical
  let valid (ι : Type) (F : Finset ι) (r : ℕ) (A : Finset ι) :=
    A.card ≤ r+1 ∧ (A \ F).card ≤ r ∧ A.Nonempty
  let fits (X : Type) (h : X → Bool) (K : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ K → h x = b
  let star (X : Type) (G : Set (X → Bool)) (K W : Finset (X × Bool)) :=
    ∀ p ∈ W, ∃ h ∈ G, fits X h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  exact ∀ (ι X V : Type) (F : Finset ι) (K : Finset (Finset ι)) (r τ : ℕ)
    (S : Finset (X × Bool)) (G : Set (X → Bool)) (tag : Finset ι → X × Bool)
    (s : Finset V) (miss : V → ι) (w : V → ℝ) (pred : V → X → Bool),
    (∀ A ∈ K, valid ι F r A) → τ + r + K.card * (r+1) < F.card →
    Set.InjOn tag {A | valid ι F r A} →
    (∀ A, valid ι F r A → tag A ∈ S) →
    (∀ i ∈ F, ∃ h ∈ G, ∀ A, valid ι F r A → (h (tag A).1 = (tag A).2 ↔ i ∉ A)) →
    (∀ v ∈ s, ∀ A, valid ι F r A → (pred v (tag A).1 = (tag A).2 ↔ miss v ∉ A)) →
    (∀ v ∈ s, 0 < w v) → (∑ v ∈ s, w v) = 1 →
    (∀ W ⊆ S, star X G (K.image tag) W → τ < W.card →
      ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ v ∈ s, if pred v p.1 = p.2 then w v else 0) →
    4*r ≤ s.card) := by
  classical
  dsimp only
  intro ι X V F K r τ S G tag s miss w pred hk hF inj sub witness err pos norm test
  exact HS4ListProof.labeledSupportLower (F := F) (K := K) (r := r) (τ := τ) (S := S) (G := G) (tag := tag) (s := s) (miss := miss) (w := w) (pred := pred) hk hF inj sub witness err pos norm test
