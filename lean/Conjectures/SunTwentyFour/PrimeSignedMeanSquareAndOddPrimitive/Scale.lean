import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

/- Uses allezgavin's S24Cone.bxDivisorBound in ConeBoxes and adapts
   the power comparison from S24.MT.expense_le in Density. -/
open Filter
open Finset S24
open scoped Classical
namespace OP

theorem scale_choice (L : ℕ) (c δ : ℝ) (hL : 1 ≤ L) (hc : 0 < c) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/24) :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → 1 ≤ P →
      ∃ Y : ℕ, 1 ≤ Y ∧ (Y:ℝ) ≤ (P:ℝ)^(3*δ) ∧ L*Y ≤ P ∧ Y^3 ≤ P ∧
        ∀ m : ℕ, 0 < m → m ≤ top P →
          (m.divisors.card:ℝ) ≤ (c/(P:ℝ)^δ) * Y / (64 * (L:ℝ)^2) := by
  have he : 0 < δ/4 := by positivity
  obtain ⟨C,hC,hτ⟩ := S24Cone.bxDivisorBound he
  let K := C * (1024:ℝ)^(δ/4)
  have hL0 : 0 < L := hL
  have ht := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (max (L:ℝ) (128*K*(L:ℝ)^2/c))))
  refine ⟨P₀, ?_⟩
  intro P hP hp
  have hp1 : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hp0 : (0:ℝ) < P := zero_lt_one.trans_le hp1
  let x := (P:ℝ)^δ
  have hx : max (L:ℝ) (128*K*(L:ℝ)^2/c) ≤ x := hP₀ P hP
  obtain ⟨hxL,hxK⟩ := max_le_iff.mp hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hp1 hδ.le
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have h3 : x^3 = (P:ℝ)^(3*δ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast hp0.le]
    push_cast
    rw [mul_comm δ]
  have h9 : x^9 ≤ (P:ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast hp0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hp1
      (show δ * (↑(9:ℕ):ℝ) ≤ 1 by push_cast; linarith)).trans_eq (Real.rpow_one _)
  let Y := ⌊x^3⌋₊
  have hy : (Y:ℝ) ≤ x^3 := Nat.floor_le (by positivity)
  have hy1 : 1 ≤ Y := Nat.le_floor (by simpa using one_le_pow₀ hx1 (n := 3))
  have hy2 : x^3 ≤ 2*(Y:ℝ) := by
    have h : x^3 < (Y:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,show (1:ℝ) ≤ Y by exact_mod_cast hy1]
  refine ⟨Y,hy1,hy.trans_eq h3,?_,?_,?_⟩
  · have h : (L:ℝ)*Y ≤ P := calc
      _ ≤ x * x^3 := mul_le_mul hxL hy (by positivity) hx0.le
      _ = x^4 := by ring
      _ ≤ x^9 := pow_le_pow_right₀ hx1 (by decide)
      _ ≤ _ := h9
    exact_mod_cast h
  · have h : (Y:ℝ)^3 ≤ P := calc
      _ ≤ (x^3)^3 := pow_le_pow_left₀ (by positivity) hy _
      _ = x^9 := by ring
      _ ≤ _ := h9
    exact_mod_cast h
  intro m hm hmP
  have hmp : m ≤ 1024*P^4 := hmP
  have hτ' : (m.divisors.card:ℝ) ≤ K*x := calc
    _ ≤ C * (m:ℝ)^(δ/4) := hτ m hm.ne'
    _ ≤ C * (1024*(P:ℝ)^4)^(δ/4) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmp) he.le) hC.le
    _ = K*x := by
      dsimp only [K,x]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      push_cast
      rw [show (4:ℝ)*(δ/4) = δ by ring, mul_assoc]
  refine hτ'.trans ?_
  change K*x ≤ c/x * (Y:ℝ) / (64*(L:ℝ)^2)
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ hx0]
  calc
    _ = (128*K*(L:ℝ)^2) * (x^2/2) := by ring
    _ ≤ (x*c) * (x^2/2) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hxK) (by positivity)
    _ = c * (x^3/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hy2]) hc.le

end OP
