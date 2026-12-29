import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeWeight

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- The excluded representative zero must be omitted even at a wrap. -/
def hit (t : ℕ) (x : ZMod P) : ℝ := if x.val ≠ 0 ∧ t ∣ x.val then 1 else 0

def atom (t : ℕ) (x : ZMod P) : ℝ := hit t x - (t:ℝ)⁻¹

def combo (D : Finset ℕ) (x : ZMod P) : ℝ := ∑ t ∈ D, atom t x

omit [Fact P.Prime] in
theorem combo_eq (D : Finset ℕ) (x : ZMod P) : combo D x = mults D x - mass D := by
  simp only [combo, atom, hit, sum_sub_distrib, mults, mass]

omit [Fact P.Prime] in
theorem combo_split (D : Finset ℕ) (t : ℕ) (x : ZMod P) :
    combo D x = combo (good D t) x + combo (bad D t) x := by
  exact (sum_filter_add_sum_filter_not D (fun u => t.Coprime u) (fun u => atom u x)).symm

theorem combo_abs {Y d : ℕ} {D S : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (hs : S ⊆ D) (x : ZMod P) :
    |combo S x| ≤ 1601 := by
  have h' : Family Y d S := fun t ht => h t (hs ht)
  have h1 : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity
  have h2 : mass S ≤ 1 := le_trans (show mass S ≤ mass D from
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) hm
  have h3 : 0 ≤ mults S x := sum_nonneg fun _ _ => by split <;> simp
  have h4 := mults_le hY hP h' x
  rw [combo_eq, abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

omit [Fact P.Prime] in
theorem atom_abs {t : ℕ} (ht : 0 < t) (x : ZMod P) : |atom t x| ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
  have h1 : (t:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'
  have h2 : 0 ≤ (t:ℝ)⁻¹ := by positivity
  rw [atom, hit, abs_le]
  split <;> constructor <;> linarith

/-- A positive multiple is counted at most once among the representatives. -/
theorem expect_hit {t : ℕ} (ht : 0 < t) :
    (𝔼 x : ZMod P, hit t x) ≤ (t:ℝ)⁻¹ := by
  let S := univ.filter (fun x : ZMod P => x.val ≠ 0 ∧ t ∣ x.val)
  have hS : S.card ≤ P / t := by
    rw [← card_image_of_injective S (ZMod.val_injective P)]
    apply multiples_le ht
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨_,hx0,hd⟩ := mem_filter.mp hx
    exact ⟨Nat.pos_of_ne_zero hx0,x.val_lt.le,hd⟩
  have eq : (∑ x : ZMod P, hit t x) = (S.card:ℝ) := by simp [hit, S]
  have hp : 0 < (P:ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, eq, ← one_div, div_le_div_iff₀ hp ht', one_mul]
  exact_mod_cast (Nat.le_div_iff_mul_le ht).mp hS

theorem expect_atom_abs {t : ℕ} (ht : 0 < t) :
    (𝔼 x : ZMod P, |atom t x|) ≤ 2 * (t:ℝ)⁻¹ := by
  calc
    _ ≤ 𝔼 x : ZMod P, (hit t x + (t:ℝ)⁻¹) := by
      apply expect_le_expect
      intro x _
      have h : 0 ≤ hit t x := by unfold hit; split <;> simp
      have h' : 0 ≤ (t:ℝ)⁻¹ := by positivity
      rw [atom, abs_le]
      constructor <;> linarith
    _ ≤ 2 * (t:ℝ)⁻¹ := by
      rw [expect_add_distrib, Fintype.expect_const, two_mul]
      exact add_le_add_left (expect_hit ht) _

theorem expect_combo_abs {S : Finset ℕ} (hS : ∀ t ∈ S, 0 < t) :
    (𝔼 x : ZMod P, |combo S x|) ≤ 2 * mass S := by
  calc
    _ ≤ 𝔼 x : ZMod P, ∑ t ∈ S, |atom t x| := by
      apply expect_le_expect
      intro x _
      exact abs_sum_le_sum_abs _ _
    _ ≤ 2 * mass S := by
      rw [expect_sum_comm, mass, mul_sum]
      exact sum_le_sum fun t ht => expect_atom_abs (hS t ht)

end Cube
end EG02
