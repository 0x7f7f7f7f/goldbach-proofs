import Conjectures.TriangleLogSaving.Ek04.Plentiful

/-!
Use the two diagonals of each alternating square. A corner retains
both labels, so the two diagonal sets have the same labelled margins.
-/
open Finset Real
open scoped Classical
noncomputable section
namespace EK04

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

def row (n : ℕ) (e : Edge) : ℕ × ℝ := (e.2.1, wt n e.1.1)
def col (n : ℕ) (e : Edge) : ℕ × ℝ := (e.2.2, wt n e.1.2)
def reward (n : ℕ) (e : Edge) : ℝ := wt n e.1.1 * wt n e.1.2

variable {n : ℕ} {r : Ring4}

private theorem ring_inj (hr : ok n r) : Function.Injective r := by
  obtain ⟨_,ha,hb,hp,hc,hd,hq,_⟩ := hr
  intro i j hij
  have h₁ := congrArg (fun e : Edge => e.2.1) hij
  have h₂ := congrArg (fun e : Edge => e.2.2) hij
  change (r i).2.1 = (r j).2.1 at h₁
  change (r i).2.2 = (r j).2.2 at h₂
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    first | rfl | (exfalso; omega)

def corner (A : Finset Ring4) (i : Fin 4) : Finset Edge :=
  A.image (fun r => r i)

def apart (A : Finset Ring4) : Prop :=
  ∀ r ∈ A, ∀ s ∈ A, r ≠ s → ∀ i j, r i ≠ s j

variable {A : Finset Ring4}

private theorem inj_corner (hd : apart A) (i : Fin 4) :
    Set.InjOn (fun r : Ring4 => r i) ↑A :=
  fun r hr s hs he => Classical.byContradiction fun h => hd r hr s hs h i i he

theorem separate (hd : apart A) (hr : ∀ r ∈ A, ok n r) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (corner A i) (corner A j) := by
  refine disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨r,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨s,hb,hs⟩ := mem_image.mp hj
  have he : r = s := Classical.byContradiction fun hne => hd r ha s hb hne i j hs.symm
  subst s
  exact h (ring_inj (hr r ha) hs.symm)

private theorem corner_count (hd : apart A) (f : Edge → ℕ × ℝ)
    (t : ℕ × ℝ) (i : Fin 4) :
    ((corner A i).filter fun e => f e = t).card =
      (A.filter fun r => f (r i) = t).card := by
  rw [corner, filter_image]
  exact card_image_of_injOn ((inj_corner hd i).mono (filter_subset _ _))

theorem diagonal_count (hd : apart A) (hr : ∀ r ∈ A, ok n r)
    (f : Edge → ℕ × ℝ) (t : ℕ × ℝ) {i j : Fin 4} (h : i ≠ j) :
    ((corner A i ∪ corner A j).filter fun e => f e = t).card =
      (A.filter fun r => f (r i) = t).card + (A.filter fun r => f (r j) = t).card := by
  rw [filter_union,card_union_of_disjoint ((separate hd hr h).mono
    (filter_subset _ _) (filter_subset _ _)),corner_count hd,corner_count hd]

theorem balanced (hd : apart A) (hr : ∀ r ∈ A, ok n r) (t : ℕ × ℝ) :
    ((corner A 0 ∪ corner A 3).filter fun e => row n e = t).card =
      ((corner A 1 ∪ corner A 2).filter fun e => row n e = t).card ∧
    ((corner A 0 ∪ corner A 3).filter fun e => col n e = t).card =
      ((corner A 1 ∪ corner A 2).filter fun e => col n e = t).card := by
  have matching (f : Edge → ℕ × ℝ) (i j : Fin 4)
      (h : ∀ r ∈ A, f (r i) = f (r j)) :
      (A.filter fun r => f (r i) = t).card = (A.filter fun r => f (r j) = t).card := by
    congr 1
    exact filter_congr fun r hr' => by rw [h r hr']
  constructor
  · rw [diagonal_count hd hr _ _ (by decide),diagonal_count hd hr _ _ (by decide)]
    apply congrArg₂ (· + ·)
    · apply matching
      intro r h
      obtain ⟨_,p,_,_,_,_,_,_,a,b,_⟩ := hr r h
      simp only [row,p,a,b]
    · apply matching
      intro r h
      obtain ⟨_,_,p,_,_,_,_,_,_,_,a,b,_⟩ := hr r h
      simp only [row,p,a,b]
  · rw [diagonal_count hd hr _ _ (by decide),diagonal_count hd hr _ _ (by decide),add_comm]
    apply congrArg₂ (· + ·)
    · apply matching
      intro r h
      obtain ⟨_,_,_,_,_,q,_,_,_,_,_,_,_,_,a,b⟩ := hr r h
      simp only [col,q,a,b]
    · apply matching
      intro r h
      obtain ⟨_,_,_,_,q,_,_,_,_,_,_,_,a,b,_⟩ := hr r h
      simp only [col,q,a,b]

def good (n : ℕ) (e : Edge) : Prop :=
  e ∈ edges n ∧ |wt n e.1.1| = 1 ∧ |wt n e.1.2| = 1

theorem corners (hr : ∀ r ∈ A, ok n r) :
    (∀ e ∈ corner A 0 ∪ corner A 3, good n e ∧ reward n e = 1) ∧
    (∀ e ∈ corner A 1 ∪ corner A 2, good n e ∧ reward n e = -1) := by
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨r,ha,rfl⟩ := mem_image.mp h
      obtain ⟨h,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := hr r ha
      exact ⟨⟨h 0, by norm_num [a], by norm_num [b]⟩, by norm_num [reward,a,b]⟩
    · obtain ⟨r,ha,rfl⟩ := mem_image.mp h
      obtain ⟨h,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b⟩ := hr r ha
      exact ⟨⟨h 3, by norm_num [a], by norm_num [b]⟩, by norm_num [reward,a,b]⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨r,ha,rfl⟩ := mem_image.mp h
      obtain ⟨h,_,_,_,_,_,_,_,_,a,_,_,_,_,b,_⟩ := hr r ha
      exact ⟨⟨h 1, by norm_num [a], by norm_num [b]⟩, by norm_num [reward,a,b]⟩
    · obtain ⟨r,ha,rfl⟩ := mem_image.mp h
      obtain ⟨h,_,_,_,_,_,_,_,_,_,a,_,_,b,_⟩ := hr r ha
      exact ⟨⟨h 2, by norm_num [a], by norm_num [b]⟩, by norm_num [reward,a,b]⟩

theorem complete :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
    ∃ U V : Finset Edge, U ⊆ edges n ∧ V ⊆ edges n ∧ Disjoint U V ∧
    (∀ t : ℕ × ℝ, ((U.filter fun e => row n e = t).card = (V.filter fun e => row n e = t).card) ∧
      ((U.filter fun e => col n e = t).card = (V.filter fun e => col n e = t).card)) ∧
    δ*n/(1 + log n)^2 ≤ (U.card:ℝ) ∧
    (∀ e ∈ U ∪ V, |wt n e.1.1| = 1 ∧ |wt n e.1.2| = 1) ∧
    (∀ e ∈ U, reward n e = 1) ∧ (∀ e ∈ V, reward n e = -1) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro N
  obtain ⟨n,hn,he,_,hl,A,hd,hr,hc⟩ := plentiful N
  let U := corner A 0 ∪ corner A 3
  let V := corner A 1 ∪ corner A 2
  obtain ⟨hu,hv⟩ := corners hr
  refine ⟨n,hn,he,U,V,fun e h => (hu e h).1.1, fun e h => (hv e h).1.1,?_,
    balanced hd hr,?_,?_,fun e h => (hu e h).2, fun e h => (hv e h).2⟩
  · refine disjoint_left.mpr ?_
    intro e h k
    linarith only [(hu e h).2,(hv e k).2]
  · have hcard : A.card ≤ U.card := by
      have h : (corner A 0).card = A.card := card_image_of_injOn (inj_corner hd 0)
      exact h.ge.trans (card_le_card (subset_union_left : corner A 0 ⊆ U))
    rw [one_mul,div_le_iff₀ (pow_pos (show 0 < 1 + log n by linarith) 2)]
    exact hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _))
  · intro e h
    exact (mem_union.mp h).elim (fun h => (hu e h).1.2) (fun h => (hv e h).1.2)

end EK04
