import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.PulsePair

/-!
At fixed time a row has at most one possible partner. Equal-width
interactions on the same side occur in at most one row. For the pairs
on opposite sides, at most one scale is comparable to the distance
from the reference time.
-/

namespace GS03Support.PacketAux
noncomputable section
open Finset TH TH.SeedAux
open scoped Classical

structure Wave (m N : ℕ) (Z : ℝ) where
  U : ℕ
  w : ℕ → ℕ
  a : Seq
  pos : 0 < U
  space : 64*(m+1)*U ≤ N
  width : ∀ i < m, 2 ≤ w i ∧ w i ≤ U
  amp : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1
  area : ∀ i, a i * (w i : ℝ) = Z
  gap : ∀ i j, i < j → 10000000 * w i ≤ w j

def mate (b : Key) : Key := (b.1, !b.2)

variable {m N : ℕ} {Z : ℝ} {b c d : Key}

lemma index_lt (hb : b ∈ keys m) : b.1 < m :=
  mem_range.mp (mem_product.mp hb).1

lemma mate_mem (hb : b ∈ keys m) : mate b ∈ keys m :=
  mem_product.mpr ⟨(mem_product.mp hb).1, mem_univ _⟩

namespace Wave
variable (W : Wave m N Z)

def p : Key → Pulse := blocks N W.U W.w W.a

def r (t : ℕ) (b : Key) : ℝ := row N t (keys m) W.p b

lemma layout : Layout N (keys m) W.p := peak_layout W.pos W.space W.width W.amp

lemma fit (hb : b ∈ keys m) : Fits N (W.p b) :=
  ⟨(W.layout.box b hb).1, (W.layout.box b hb).2, (W.layout.amp b hb).1,
    (W.layout.amp b hb).2⟩

lemma weight (b : Key) : (W.p b).a * ((W.p b).w : ℝ) = Z := W.area _

lemma span (hb : b ∈ keys m) : 2 ≤ (W.p b).w ∧ (W.p b).w ≤ W.U :=
  W.width _ (index_lt hb)

private lemma slot {i : ℕ} (hi : i < m) :
    8*W.U ≤ 8*(i+1)*W.U ∧ 8*(8*(i+1)*W.U) ≤ N := by
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 64*(i+1) ≤ 64*(m+1) by omega)).trans W.space

private lemma slot_unique {i j : ℕ}
    (h : Nat.dist (8*(i+1)*W.U) (8*(j+1)*W.U) ≤ 5*W.U) : i = j := by
  have hgap {u v : ℕ} (huv : u < v) : 8*(u+1)*W.U + 8*W.U ≤ 8*(v+1)*W.U := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have := W.pos
  unfold Nat.dist at h
  rcases lt_trichotomy i j with hij | hij | hij
  · have := hgap hij
    omega
  · exact hij
  · have := hgap hij
    omega

private lemma center_unique (hb : b ∈ keys m) (hc : c ∈ keys m)
    (h : Nat.dist (W.p b).c (W.p c).c ≤ 4*W.U) : b = c := by
  rcases b with ⟨i,b⟩
  rcases c with ⟨j,c⟩
  simp [keys] at hb hc
  have hi := W.slot hb
  have hj := W.slot hc
  have wi := W.width _ hb
  have wj := W.width _ hc
  have hu := W.pos
  cases b <;> cases c <;> simp [p, blocks, Nat.dist] at h ⊢
  · exact W.slot_unique (by unfold Nat.dist; omega)
  · omega
  · omega
  · exact W.slot_unique (by unfold Nat.dist; omega)

lemma align (hb : b ∈ keys m) :
    (W.p b).c + (W.p (mate b)).c = N + (W.p b).w := by
  rcases b with ⟨i,b⟩
  simp [keys] at hb
  have := W.slot hb
  cases b <;> simp [p, blocks, mate] <;> omega

lemma chosen {t : ℕ} (hb : b ∈ keys m) (hc : c ∈ keys m) (h : Touch t (W.p b) (W.p c)) :
    W.r t b = cross N t (W.p b) (W.p c) := by
  apply sum_eq_single_of_mem c hc
  intro d hd hne
  by_contra hne'
  have hd' := cross_touch (W.fit hd) hne'
  apply hne
  apply W.center_unique hd hc
  have h₁ := W.span hb
  have h₂ := W.span hc
  have h₃ := W.span hd
  unfold Touch Nat.dist at h hd'
  unfold Nat.dist
  omega

lemma reference (hb : b ∈ keys m) : W.r N b = cross N N (W.p b) (W.p (mate b)) := by
  apply W.chosen hb (mate_mem hb)
  rw [Touch, W.align hb]
  unfold Nat.dist
  omega

lemma reference_nonneg (hb : b ∈ keys m) : 0 ≤ W.r N b := by
  rw [W.reference hb]
  exact cross_peak (W.fit hb) (W.fit (mate_mem hb)) (W.align hb) rfl

lemma near {t : ℕ} (hb : b ∈ keys m) (h : Touch t (W.p b) (W.p (mate b))) :
    Nat.dist t N ≤ 3 * W.w b.1 ∧ ¬(4*t ≤ 3*N ∨ 5*N ≤ 4*t) := by
  rw [Touch, W.align hb] at h
  change Nat.dist t (N + W.w b.1) ≤ W.w b.1 + W.w b.1 at h
  have hslot := W.slot (index_lt hb)
  have hu := W.pos
  have hw := W.width _ (index_lt hb)
  unfold Nat.dist at h ⊢
  omega

def selves (t : ℕ) : Finset Key := (keys m).filter fun b => Touch t (W.p b) (W.p b)

def middle (t : ℕ) : Finset ℕ :=
  (range m).filter fun i =>
    Nat.dist t N ≤ 3 * W.w i ∧ W.w i ≤ 1000000 * Nat.dist t N

def bad (t : ℕ) : Finset Key := W.selves t ∪ (W.middle t ×ˢ (univ : Finset Bool))

lemma bad_le (t : ℕ) : (W.bad t).card ≤ 3 := by
  have hs : (W.selves t).card ≤ 1 := by
    rw [card_le_one]
    intro b hb c hc
    obtain ⟨hb, h⟩ := mem_filter.mp hb
    obtain ⟨hc, h'⟩ := mem_filter.mp hc
    apply W.center_unique hb hc
    have hb' := W.span hb
    have hc' := W.span hc
    unfold Touch Nat.dist at h h'
    unfold Nat.dist
    omega
  have hlt {i j : ℕ} (hi : i ∈ W.middle t) (hj : j ∈ W.middle t) : ¬i < j := by
    intro hij
    have hgap := W.gap _ _ hij
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    have h₂ := (mem_filter.mp hj).2
    have hw := W.width _ (mem_range.mp hi)
    omega
  have hm : (W.middle t).card ≤ 1 := by
    rw [card_le_one]
    exact fun _ hi _ hj => le_antisymm (le_of_not_gt (hlt hj hi)) (le_of_not_gt (hlt hi hj))
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  omega

end Wave
end
end GS03Support.PacketAux
