import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Local

-- SPDX-License-Identifier: Apache-2.0
/- Differences on the two sides of a jump of a half-open interval. -/
namespace TilingPlane
open Filter
open scoped Classical Topology

noncomputable section

def mark (P : Prop) : ℤ := if P then 1 else 0

@[simp] theorem mark_yes {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
@[simp] theorem mark_no {P : Prop} (h : ¬ P) : mark P = 0 := ite_eq_right h

lemma mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [mark,h]

lemma mark_sum_unique {A : Type} (s : Finset A) (p : A → Prop)
    (x : A) (hx : x ∈ s) (h : ∀ y ∈ s, p y ↔ y = x) :
    ∑ y ∈ s, mark (p y) = 1 := by
  rw [Finset.sum_eq_single_of_mem x hx]
  · exact mark_yes ((h x hx).mpr rfl)
  exact fun y hy hne => mark_no (mt (h y hy).mp hne)

lemma enter_left (x a : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, mark (a ≤ x) - mark (a ≤ x-e) = mark (x = a) := by
  rcases lt_trichotomy x a with h | h | h
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    have hu : ¬ a ≤ x-e := by linarith
    simp [mark,hu,h.not_ge,h.ne]
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    subst x
    simp [mark,he]
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with e he
  have hu : a ≤ x-e := by linarith [he.2]
  simp [mark,hu,h.le,h.ne']

lemma mark_seg {a b : ℝ} (h : a < b) (x : ℝ) :
    mark (x ∈ Set.Ico a b) = mark (a ≤ x) - mark (b ≤ x) := by
  rcases le_or_gt a x with u | u
  · by_cases k : b ≤ x
    · simp [mark, u, k, k.not_gt]
    simp [mark,u,k,lt_of_not_ge k]
  simp [mark,u.not_ge,(u.trans h).not_ge]

lemma jump_ico (x : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, mark (x ∈ Set.Ico a b) - mark (x-e ∈ Set.Ico a b)
      = mark (x = a) - mark (x = b) := by
  filter_upwards [enter_left x a, enter_left x b] with e h k
  rw [mark_seg hab, mark_seg hab, ← h, ← k]
  ring

lemma jump_shift (x p : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, mark (x-p ∈ Set.Ico a b) - mark (x-e-p ∈ Set.Ico a b)
      = mark (p = x-a) - mark (p = x-b) := by
  filter_upwards [jump_ico (x-p) hab] with e h
  rwa [sub_right_comm x e, show p = x-a ↔ x-p = a by constructor <;> intro <;> linarith,
    show p = x-b ↔ x-p = b by constructor <;> intro <;> linarith]

def center (T : Set V) (z : V) : ℤ := mark (z ∈ T)

lemma center_ne {T : Set V} {z : V} : center T z ≠ 0 ↔ z ∈ T := by
  by_cases h : z ∈ T <;> simp [center,mark,h]

lemma center_sum {T : Set V} (s : Finset T) (x y : ℝ)
    (h : ∀ p : T, p.val 0 = x → p.val 1 = y → p ∈ s) :
    (∑ p ∈ s, mark (p.val 0 = x) * mark (p.val 1 = y)) = center T (pt x y) := by
  simp only [← mark_and]
  by_cases hu : pt x y ∈ T
  · rw [center,mark_yes hu]
    let p : T := ⟨pt x y,hu⟩
    apply mark_sum_unique _ _ p (h p rfl rfl)
    intro q _
    exact ⟨fun hq => Subtype.ext (pt_ext hq.1 hq.2), fun hq => hq ▸
      (show p.val 0 = x ∧ p.val 1 = y from ⟨rfl,rfl⟩)⟩
  rw [center, mark_no hu]
  apply Finset.sum_eq_zero
  intro p _
  apply mark_no
  rintro ⟨h₁,h₂⟩
  exact hu ((pt_ext (p := p.val) (q := pt x y) h₁ h₂) ▸ p.property)

variable {I : Type} [Fintype I] {R : I → Rect} {T : Set V}

def portion (R : I → Rect) (s : Finset T) (x y : ℝ) : ℤ :=
  ∑ i, ∑ p ∈ s, mark (x - p.val 0 ∈ Set.Ico (R i).l (R i).r) *
    mark (y - p.val 1 ∈ Set.Ico (R i).b (R i).t)

lemma portion_one (h : exactCover T R) (s : Finset T) (x y : ℝ)
    (hh : ∀ q : T × I, onRect R x y q → q.1 ∈ s) :
    portion R s x y = 1 := by
  obtain ⟨⟨u,j⟩,hj,hu⟩ := h x y
  unfold portion
  rw [Finset.sum_comm, ← Finset.sum_product']
  simp only [← mark_and]
  apply mark_sum_unique _ _ (u,j) (Finset.mem_product.mpr ⟨hh _ hj,Finset.mem_univ _⟩)
  intro q _
  exact ⟨hu q, fun hq => hq.symm ▸ hj⟩

end
end TilingPlane
