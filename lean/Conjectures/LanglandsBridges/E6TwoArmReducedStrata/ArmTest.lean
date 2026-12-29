import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Transport
import Conjectures.LanglandsBridges.MinusculeCollisionJetOrders

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a : ℕ} {u y : Pol k} {x w : Vec k}

namespace ArmTest

variable [CharP k 2]

-- On the proposed table the only residuals are in middle rows 4 and 7.
-- Row 7 is displayed as the second order test plus a multiple of row 4.
private theorem row_values (u y : Pol k) :
    arm (tx u y) (tw u y) = 0 ∧
    middle (tx u y) (tw u y) =
      ![0, 0, 0, 0, u * (y^2 + X*u^2), 0, 0,
        (y * (y^2 + X*u^2) + u^12) + u^3 * (u * (y^2 + X*u^2))] := by
  have h2 : (2 : Pol k) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : Pol k)
  have h4 : (4 : Pol k) = 0 :=
    (show (4 : Pol k) = 2 + 2 by norm_num).trans (CharTwo.add_self_eq_zero _)
  constructor
  · ext i : 1
    fin_cases i <;> simp [arm, tx, tw] <;> ring_nf
    all_goals simp only [h2, h4, mul_zero, add_zero]
  · ext i : 1
    fin_cases i <;> simp [middle, tx, tw] <;> ring_nf
    all_goals simp only [h2, h4, mul_zero, add_zero]

omit [CharP k 2] in
private theorem series_dvd (n : ℕ) (p : Pol k) :
    X^n ∣ p ↔ PowerSeries.X^n ∣ (p : PowerSeries k) := by
  simp only [Polynomial.X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff, Polynomial.coeff_coe]

private theorem test (hu : X^1 ∣ u) (hy : X^1 ∣ y) :
    (X^a ∣ u * (y^2 + X*u^2) ∧ X^a ∣ y * (y^2 + X*u^2) + u^12) ↔ ordOk a u y := by
  -- For length zero the initial vanishing supplies both order bounds.
  rcases a with _ | n
  · exact ⟨fun _ => ⟨hu, hy⟩, fun _ => by simp⟩
  · have hj := Conjectures.LanglandsBridges.MinusculeCollisionJetOrders k
      PowerSeries.X PowerSeries.order_X (n+1) (Nat.succ_pos n) u y
    have he : max 1 ((n+1+2)/3) = (n+1+2)/3 := by omega
    simp only [ordOk, he, series_dvd, Polynomial.coe_mul, Polynomial.coe_add,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact hj

private theorem table_test (hu : X^1 ∣ u) (hy : X^1 ∣ y) :
    divs a (middle (tx u y) (tw u y)) ↔ ordOk a u y := by
  rw [← test hu hy, (row_values u y).2]
  constructor
  · intro h
    refine ⟨h 4, ?_⟩
    have hs : X^a ∣ ((y * (y^2 + X*u^2) + u^12) + u^3 * (u * (y^2 + X*u^2))) -
        u^3 * (u * (y^2 + X*u^2)) := dvd_sub (h 7) (dvd_mul_of_dvd_right (h 4) (u^3))
    rwa [add_sub_cancel_right] at hs
  · rintro ⟨hp, hq⟩ i
    fin_cases i
    · exact dvd_zero _
    · exact dvd_zero _
    · exact dvd_zero _
    · exact dvd_zero _
    · exact hp
    · exact dvd_zero _
    · exact dvd_zero _
    · exact dvd_add hq (dvd_mul_of_dvd_right hp _)

omit [CharP k 2] in
private theorem right {p q p' q' : Pol k} (h : Cong a (p+q) (p'+q'))
    (hp : Cong a p p') : Cong a q q' := by
  rw [Cong, add_sub_add_comm] at h
  simpa only [Cong, add_sub_cancel_left] using dvd_sub h hp

omit [CharP k 2] in
private theorem left {p q p' q' : Pol k} (h : Cong a (p+q) (p'+q'))
    (hq : Cong a q q') : Cong a p p' := by
  rw [Cong, add_sub_add_comm] at h
  simpa only [Cong, add_sub_cancel_right] using dvd_sub h hq

-- Once the two input coordinates agree, the eight arm rows and six
-- middle rows determine every other coordinate by additive cancellation.
omit [CharP k 2] in
private theorem triangular {x' w' : Vec k}
    (x0 : Cong a (x 0) (x' 0)) (x4 : Cong a (x 4) (x' 4))
    (ha : vcong a (arm x w) (arm x' w'))
    (hm : ∀ i : Fin 8, i ≠ 4 → i ≠ 7 → Cong a (middle x w i) (middle x' w' i)) :
    vcong a x x' ∧ vcong a w w' := by
  have t := Cong.refl a (X : Pol k)
  have x1 : Cong a (x 1) (x' 1) := right (ha 0) (x0.pow 2)
  have x2 : Cong a (x 2) (x' 2) := right (ha 1) (x0.mul x1)
  have x3 : Cong a (x 3) (x' 3) := right (left (ha 2) x4) (x0.mul x2)
  have x5 : Cong a (x 5) (x' 5) := right (ha 4) (x0.mul x4)
  have w0 : Cong a (w 0) (w' 0) := left (left (ha 3) x5) (x0.mul x3)
  have w1 : Cong a (w 1) (w' 1) := right (hm 0 (by decide) (by decide)) (w0.mul x0)
  have w2 : Cong a (w 2) (w' 2) := right (hm 1 (by decide) (by decide)) (w1.mul x0)
  have x6 : Cong a (x 6) (x' 6) := right (ha 5) (w1.add (x0.mul x5))
  have x7 : Cong a (x 7) (x' 7) := right (ha 6) (((t.mul x0).add w2).add (x0.mul x6))
  have w4 : Cong a (w 4) (w' 4) :=
    right (left (left (left (ha 7) (x3.mul x4)) (x2.mul x5)) (x1.mul x6)) (t.mul x1)
  have w3 : Cong a (w 3) (w' 3) := right (left (hm 2 (by decide) (by decide)) w4) (w2.mul x0)
  have w5 : Cong a (w 5) (w' 5) := right (hm 3 (by decide) (by decide)) (w3.mul x0)
  have w6 : Cong a (w 6) (w' 6) := right (hm 5 (by decide) (by decide))
    (((w0.mul x5).add (w1.mul x3)).add (w3.mul x1))
  have w7 : Cong a (w 7) (w' 7) := right (hm 6 (by decide) (by decide))
    ((((t.mul w0).add (w0.mul x6)).add (w2.mul x3)).add (w3.mul x2))
  constructor
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption

private theorem recover (ha : divs a (arm x w)) (hm : divs a (middle x w)) :
    vcong a x (tx (x 0) (x 4)) ∧ vcong a w (tw (x 0) (x 4)) := by
  apply triangular (x' := tx (x 0) (x 4)) (Cong.refl a (x 0)) (Cong.refl a (x 4))
  · rw [(row_values (x 0) (x 4)).1]
    intro i
    simpa only [Cong, Pi.zero_apply, sub_zero] using ha i
  · intro i h4 h7
    have hz : middle (tx (x 0) (x 4)) (tw (x 0) (x 4)) i = 0 := by
      rw [(row_values (x 0) (x 4)).2]
      fin_cases i <;> first | rfl | exact (h4 rfl).elim | exact (h7 rfl).elim
    rw [hz]
    simpa only [Cong, sub_zero] using hm i

end ArmTest

variable [CharP k 2]

/-- The two order bounds give a solution before truncating the coordinates. -/
theorem arm_table (h : ordOk a u y) :
    divs a (arm (tx u y) (tw u y)) ∧ divs a (middle (tx u y) (tw u y)) := by
  have hu : X^1 ∣ u := (pow_dvd_pow X (le_max_left _ _)).trans h.1
  have hy : X^1 ∣ y := (pow_dvd_pow X (le_max_left _ _)).trans h.2
  refine ⟨?_, (ArmTest.table_test hu hy).mpr h⟩
  rw [(ArmTest.row_values u y).1]
  exact fun _ => dvd_zero _

/-- Recover a single arm from coordinates 0 and 4 and characterize its orders. -/
theorem arm_iff (a : ℕ) (x w : Vec k) (hx : divs 1 x) :
    divs a (arm x w) ∧ divs a (middle x w) ↔
      vcong a x (tx (x 0) (x 4)) ∧ vcong a w (tw (x 0) (x 4)) ∧ ordOk a (x 0) (x 4) := by
  constructor
  · rintro ⟨ha, hm⟩
    obtain ⟨px, pw⟩ := ArmTest.recover ha hm
    exact ⟨px, pw, (ArmTest.table_test (hx 0) (hx 4)).mp ((vcong_middle px pw).divs_iff.mp hm)⟩
  · rintro ⟨px, pw, h⟩
    obtain ⟨ha, hm⟩ := arm_table h
    exact ⟨(vcong_arm px pw).divs_iff.mpr ha, (vcong_middle px pw).divs_iff.mpr hm⟩

end ETS
