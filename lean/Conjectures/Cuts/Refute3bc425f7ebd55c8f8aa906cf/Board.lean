import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Endpoints
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Corners

-- SPDX-License-Identifier: Apache-2.0
/- Vertical units have been scaled so that an uncut column has height one.
The far right column is split and a piece of it is raised by 11026. -/
namespace TilingPlane
open scoped Classical
noncomputable section

abbrev Pieces (I : Type) := I ⊕ I ⊕ Unit

def Width.slope (W : Width) : ℝ := W.a / 44100

structure Board (I : Type) where
  w : Width
  a : I → ℕ
  b : I → ℕ
  y : I → ℝ
  z : I → ℝ
  last : I
  far : b last = 66150
  low : z last = 0
  left : ∀ i, a i < 66150
  right : ∀ i, i ≠ last → b i < 66150
  stripe : ∀ i, ∃ j c : ℕ, j < 44100 ∧ y i = (j : ℝ) * w.slope + c
  block : ∀ i, ∃ j c : ℕ, j < 44100 ∧ z i = (j : ℝ) * w.slope + c
  uniform : ∀ [Fintype I], ∀ g : ℕ → ℤ, ∑ i, g (a i % 14) = 15 * ∑ j ∈ Finset.range 14, g j
  multiple : ∀ i, 14 ∣ b i

namespace Board
variable {I : Type} (D : Board I)

def base (i : I) : ℝ := if i = D.last then D.w.a else D.z i

lemma base_last : D.base D.last = D.w.a := by simp [base]
lemma base_other {i : I} (hi : i ≠ D.last) : D.base i = D.z i := by simp [base,hi]

lemma low_top (i : I) : D.base i < D.z i + 1 := by
  by_cases he : i = D.last
  · subst i
    rw [D.base_last,D.low,zero_add]
    exact D.w.lt
  rw [D.base_other he]
  linarith

def box : Pieces I → Rect
  | .inl i => ⟨D.a i + 0, D.a i + D.w.a, D.y i, D.y i + 1,
      by linarith [D.w.pos], by linarith⟩
  | .inr (.inl i) => ⟨D.b i + D.w.a, D.b i + 1, D.base i, D.z i + 1,
      by linarith [D.w.lt], D.low_top i⟩
  | .inr (.inr _) => ⟨D.b D.last + D.w.a, D.b D.last + 1, 11026, 11026 + D.w.a,
      by linarith [D.w.lt], by linarith [D.w.pos]⟩

lemma box_first (i : I) (x y : ℝ) :
    (D.box (.inl i)).In x y ↔
      x ∈ Set.Ico (D.a i : ℝ) (D.a i + D.w.a) ∧
      y ∈ Set.Ico (D.y i) (D.y i + 1) := by simp [box, Rect.In]

lemma box_second (i : I) (x y : ℝ) :
    (D.box (.inr (.inl i))).In x y ↔
      x ∈ Set.Ico (D.b i + D.w.a) (D.b i + 1) ∧
      y ∈ Set.Ico (D.base i) (D.z i + 1) := Iff.rfl

lemma box_extra (x y : ℝ) :
    (D.box (.inr (.inr ()))).In x y ↔
      x ∈ Set.Ico (D.b D.last + D.w.a) (D.b D.last + 1) ∧
      y ∈ Set.Ico 11026 (11026 + D.w.a) := Iff.rfl

variable [Fintype I] {T : Set V}

lemma short_sum (f : I → ℤ) :
    (∑ i, (f i : ℝ) * (D.z i + 1 - D.base i)) + f D.last * D.w.a =
      (∑ i, f i : ℤ) := by
  have e (i : I) : (f i : ℝ) * (D.z i + 1 - D.base i) =
      f i - (if i = D.last then (f D.last : ℝ) * D.w.a else 0) := by
    by_cases h : i = D.last
    · subst i
      rw [D.low,D.base_last,ite_eq_left rfl];ring
    rw [D.base_other h,ite_eq_right h];ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte, Int.cast_sum]
  ring

def barCount (ht : localSet T) (h x : ℝ) : ℤ :=
  (∑ i, (shadow ht h).load (D.a i + 0) (D.a i + D.w.a) x) +
    (∑ i, (shadow ht h).load (D.b i + D.w.a) (D.b i + 1) x)

lemma volume_vert (ht : localSet T) (he : exactCover T D.box)
    {h : ℝ} (hh : 0 < h) (hp : Period T (pt 0 h)) (x : ℝ) :
    (D.barCount ht h x : ℝ) = h := by
  have e := section_mass ht (u := 0) (v := 1) (by decide)
    D.box x (he x) hp hh rfl rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, box, shadow_load,
    mul_one, add_sub_cancel_left] at e
  rw [D.short_sum (fun i => (shadow ht h).load (D.b i + D.w.a) (D.b i + 1) x)] at e
  simpa only [barCount,Int.cast_add,Int.cast_sum] using e

lemma vertical_integer (ht : localSet T) (he : exactCover T D.box)
    {h : ℝ} (hh : 0 < h) (hp : Period T (pt 0 h)) :
    ∃ C : ℤ, 0 < C ∧ (C : ℝ) = h ∧ FlatBars D.w (shadow ht h) D.a D.b C := by
  refine ⟨D.barCount ht h 0,?_,D.volume_vert ht he hh hp 0,?_⟩
  · have h₀ : (0 : ℝ) < (D.barCount ht h 0 : ℝ) := (D.volume_vert ht he hh hp 0).symm ▸ hh
    exact_mod_cast h₀
  intro x
  change D.barCount ht h x = _
  exact Int.cast_injective (α := ℝ)
    ((D.volume_vert ht he hh hp x).trans (D.volume_vert ht he hh hp 0).symm)

theorem vertical_divides (ht : localSet T) (he : exactCover T D.box)
    {v : V} (hv : Period T v) (hx : 0 < v 0)
    {h : ℝ} (hh : 0 < h) (hp : Period T (pt 0 h)) :
    ∃ m : ℤ, h = 14 * (m : ℝ) := by
  have hI : Nonempty I := ⟨D.last⟩
  obtain ⟨C,hC,eq,flat⟩ := D.vertical_integer ht he hh hp
  obtain ⟨m,hm⟩ := flat.divides (shadow_repeats ht hh hp hv) hx hC D.uniform D.multiple
  exact ⟨m,by rw [← eq,hm];push_cast;rfl⟩

end Board
end
end TilingPlane
