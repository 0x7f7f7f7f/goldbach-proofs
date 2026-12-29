import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeAtoms

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Uniform averages are unchanged by translation. -/
theorem move (F : ZMod P → ℝ) (a : ZMod P) :
    (𝔼 x : ZMod P, F (x + a)) = 𝔼 x : ZMod P, F x :=
  Fintype.expect_equiv (Equiv.addRight a) (fun x => F (x+a)) F fun _ => rfl

theorem move_left (F : ZMod P → ℝ) (a : ZMod P) :
    (𝔼 x : ZMod P, F (a + x)) = 𝔼 x : ZMod P, F x :=
  Fintype.expect_equiv (Equiv.addLeft a) (fun x => F (a+x)) F fun _ => rfl

def mark (u : ℕ) (x : ZMod P) : ℝ := if x.val = 0 ∨ P ≤ x.val + u then 1 else 0

def boundary (u : ℕ) (h k x : ZMod P) : ℝ :=
  mark u x + mark u (x+h) + mark u (x+k) + mark u (x+h+k)

omit [Fact P.Prime] in
theorem mark_nonneg (u : ℕ) (x : ZMod P) : 0 ≤ mark u x := by
  unfold mark
  split <;> simp

theorem boundary_nonneg (u : ℕ) (h k x : ZMod P) : 0 ≤ boundary u h k x := by
  exact add_nonneg (add_nonneg (add_nonneg (mark_nonneg _ _) (mark_nonneg _ _))
    (mark_nonneg _ _)) (mark_nonneg _ _)

omit [Fact P.Prime] in
theorem mark_lt {u : ℕ} {x : ZMod P} (h : mark u x < 1) :
    x.val ≠ 0 ∧ x.val + u < P := by
  unfold mark at h
  split at h
  · exact False.elim (lt_irrefl _ h)
  · omega

theorem boundary_lt {u : ℕ} {h k x : ZMod P} (hb : boundary u h k x < 1) :
    mark u x < 1 ∧ mark u (x+h) < 1 ∧ mark u (x+k) < 1 ∧ mark u (x+h+k) < 1 := by
  unfold boundary at hb
  have h0 := mark_nonneg u x
  have h1 := mark_nonneg u (x+h)
  have h2 := mark_nonneg u (x+k)
  have h3 := mark_nonneg u (x+h+k)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem expect_mark (u : ℕ) : (𝔼 x : ZMod P, mark u x) ≤ (u+1:ℝ) / P := by
  let S := univ.filter (fun x : ZMod P => x.val = 0 ∨ P ≤ x.val + u)
  have hs : S.image ZMod.val ⊆ insert 0 (Ico (P-u) P) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rcases (mem_filter.mp hx).2 with he | he
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_Ico.mpr ⟨by omega,x.val_lt⟩))
  have hc : S.card ≤ u + 1 := by
    rw [← card_image_of_injective S (ZMod.val_injective P)]
    refine (card_le_card hs).trans ((card_insert_le _ _).trans ?_)
    rw [Nat.card_Ico]
    omega
  have he : (∑ x : ZMod P, mark u x) = (S.card:ℝ) := by simp [mark, S]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem expect_boundary {u : ℕ} (hu : 0 < u) (h k : ZMod P) :
    (𝔼 x : ZMod P, boundary u h k x) ≤ (8:ℝ) * u / P := by
  simp only [boundary, add_assoc, expect_add_distrib, move]
  have hh : (u+1:ℝ) ≤ 2 * (u:ℝ) := by exact_mod_cast (show u+1 ≤ 2*u by omega)
  have ha := (expect_mark (P := P) u).trans
    (div_le_div_of_nonneg_right hh (show 0 ≤ (P:ℝ) by positivity))
  rw [div_eq_mul_inv] at ha ⊢
  linarith only [ha]

end Cube
end EG02
