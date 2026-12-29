import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeAtoms
import Mathlib.Data.Nat.ModEq

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Coprimality makes the progression a permutation of the residues. -/
theorem period {t b : ℕ} (ht : 0 < t) (hb : t.Coprime b) (a : ℕ) :
    (𝔼 j ∈ range t, ((if t ∣ a + j*b then (1:ℝ) else 0) - (t:ℝ)⁻¹)) = 0 := by
  let v := fun j : ℕ => (a+j*b) % t
  have inj : Set.InjOn v (range t : Set ℕ) := by
    intro i hi j hj hij
    have hm : Nat.ModEq t (a+i*b) (a+j*b) := hij
    have h := Nat.ModEq.cancel_right_of_coprime hb (Nat.ModEq.add_left_cancel' a hm)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      ((show i % t = j % t from h).trans (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have he : (range t).image v = range t := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ ht)
    · rw [card_image_iff.mpr inj]
  have hs : (∑ j ∈ range t, if t ∣ a+j*b then (1:ℝ) else 0) = 1 := calc
    _ = ∑ j ∈ range t, if v j = 0 then (1:ℝ) else 0 := by
      simp only [v, Nat.dvd_iff_mod_eq_zero]
    _ = ∑ r ∈ (range t).image v, if r = 0 then (1:ℝ) else 0 :=
      (sum_image (f := fun r => if r = 0 then (1:ℝ) else 0) inj).symm
    _ = 1 := by rw [he]; simp [ht]
  rw [expect_sub_distrib, expect_const (nonempty_range_iff.mpr ht.ne'),
    expect_eq_sum_div_card, hs, card_range, one_div, sub_self]

/-- Far from the wrap, the positive representative is translated in the integers. -/
theorem atom_move {x : ZMod P} {m : ℕ} (hx : x.val ≠ 0) (h : x.val + m < P) (t : ℕ) :
    atom t (x + (m : ZMod P)) =
      (if t ∣ x.val + m then (1:ℝ) else 0) - (t:ℝ)⁻¹ := by
  have he : (m : ZMod P).val = m := ZMod.val_natCast_of_lt (by omega)
  have hv : (x + (m : ZMod P)).val = x.val + m :=
    (ZMod.val_add_of_lt (by rwa [he] : x.val + (m : ZMod P).val < P)).trans (by rw [he])
  have hn : x.val + m ≠ 0 := by omega
  simp only [atom, hit, hv, hn, ne_eq, not_false_eq_true, true_and]

theorem atom_keep {x : ZMod P} {m t : ℕ} (hx : x.val ≠ 0) (h : x.val + m < P)
    (hd : t ∣ m) : atom t (x + (m : ZMod P)) = atom t x := by
  rw [atom_move hx h]
  simp [atom, hit, hx, Nat.dvd_add_left hd]

theorem atom_period {x : ZMod P} {t b : ℕ} (ht : 0 < t) (hb : t.Coprime b)
    (hx : x.val ≠ 0) (h : x.val + t*b < P) :
    (𝔼 j ∈ range t, atom t (x + ((j*b : ℕ) : ZMod P))) = 0 := by
  refine Eq.trans ?_ (period ht hb x.val)
  apply expect_congr rfl
  intro j hj
  exact atom_move hx (Nat.lt_of_le_of_lt
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right b (mem_range.mp hj).le)) h) t

end Cube
end EG02
