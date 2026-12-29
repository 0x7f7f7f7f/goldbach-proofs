import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightRoot

noncomputable section
open scoped Classical Matrix
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

/-- The quadratic coefficient transfers the opposite root to its positive root. -/
def quad_eight (S : Type) [CommRing S] (i : Fin 120) :
    Matrix (Slot 8 120) (Slot 8 120) S :=
  Matrix.single (.inr (true, i)) (.inr (false, i)) 1

theorem quad_eight_map {T : Type} [CommRing T] (f : S →+* T) (i : Fin 120) :
    (quad_eight S i).map f = quad_eight T i := by
  rw [quad_eight, quad_eight, Matrix.map_single, map_one]

private theorem row_pos_iff (ha : Good 5 a) (i : Fin 120) (l : Slot 8 120) :
    ((.inr (true, i) : Slot 8 120) = l) ↔ root a l = a i := by
  constructor
  · rintro rfl
    rfl
  · intro he
    exact (root_unique ha (j := .inr (true, i)) he (pos_ne ha i)).symm

private theorem column_neg_iff (ha : Good 5 a) (i : Fin 120) (j : Bool × Fin 120) :
    ((.inr (false, i) : Slot 8 120) = .inr j) ↔ root a (.inr j) = -a i := by
  constructor
  · intro he
    rw [← he, root_neg]
  · intro he
    exact (root_unique ha (j := .inr (false, i)) he (neg_ne_zero.mpr (pos_ne ha i))).symm

private theorem high_row_impossible (ha : Good 5 a) (i : Fin 120) (j : Bool × Fin 120)
    (hne : root a (.inr j) ≠ -a i) (l : Slot 8 120) {d : ℕ} (hd : 2 ≤ d) :
    root a l ≠ root a (.inr j) + d • a i := by
  cases l with
  | inl q =>
    exact (no_zero_eight (rt_eight ha i) (root_eight ha j) hne (d := d) (by omega)).symm
  | inr t =>
    intro he
    exact no_higher_eight (rt_eight ha i) (root_eight ha j) hne hd
      (he ▸ root_eight ha t)

theorem step_eq_eight (ha : Good 5 a) (i : Fin 120) (t : S) :
    step a 5 i t = 1 + t • gen a S 5 i + t ^ 2 • quad_eight S i := by
  ext l j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, add_assoc, quad_eight, Matrix.single_apply]
  cases j with
  | inl q =>
    by_cases h : root a l = a i <;> simp [step, gen, h, mul_comm]
  | inr j =>
    simp only [row_pos_iff ha, column_neg_iff ha]
    by_cases h : root a (.inr j) = -a i
    · cases l with
      | inl q =>
        have hq : root a (.inl q) ≠ a i := (pos_ne ha i).symm
        simp [step, gen, h, hq, mul_comm]
      | inr t' =>
        simp [step, gen, h]
    · simp only [step, gen, Matrix.of_apply, h, and_false, ite_false,
        mul_zero, add_zero, add_right_inj]
      rw [Finset.sum_eq_single_of_mem 1 (by simp)]
      · by_cases h₁ : root a l = root a (.inr j) + (1 : ℕ) • a i
        · rw [ite_eq_left h₁, ite_eq_left h₁, pow_one, mul_comm _ t]
        · rw [ite_eq_right h₁, ite_eq_right h₁, mul_zero]
      · intro d hd hne
        have h₁ := (Finset.mem_Icc.mp hd).1
        exact ite_eq_right (high_row_impossible ha i j h l (by omega))

end ECO
