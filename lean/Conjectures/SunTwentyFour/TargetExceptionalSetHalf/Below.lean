import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Compare
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Budget

-- Uses the rectangle lower bound, quartic form and signed head estimates
-- of allezgavin in Sun24ExceptionalSet11Part16.
open Finset S24
open scoped Classical
namespace HalfSun

private lemma scaled_box {P R Y L i j u : ℕ} {z : ℕ × ℕ}
    (hfit : R^2*Y ≤ P) (hu : u ≤ R) (hz : z ∈ rect L i j Y Y) :
    F0 (u*z.1) (u*z.2)*R^4 ≤ 50*P^4 := by
  have hscale (a : ℕ) (ha : a ≤ Y) : R * (u*a) ≤ P := by
    rw [← mul_assoc]
    refine le_trans ?_ hfit
    rw [sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left R hu) ha
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have ha := hscale _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1))
  have hb := hscale _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hy).1))
  refine le_trans (le_of_eq ?_) ((Fmono ha hb).trans_eq (Fmax P))
  unfold F0
  ring

private lemma keep_real {R W : ℝ} (hw : 0 < W) (hgain : W^5 ≤ R)
    {S : Finset ℕ} (hs : R / W ≤ S.card) (a b : ℕ → ℂ)
    (ha : ∀ u ∈ S, 2*(1/W^2) ≤ -(a u).re)
    (he : ‖(∑ u ∈ S, a u) - ∑ u ∈ S, b u‖ ≤ W^2) :
    R / W^3 ≤ -(∑ u ∈ S, b u).re := by
  have hhead : 2 * (R / W^3) ≤ -(∑ u ∈ S, a u).re := by
    calc
      _ = (R / W) * (2*(1/W^2)) := by ring
      _ ≤ (S.card:ℝ) * (2*(1/W^2)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ∑ _u ∈ S, 2*(1/W^2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ S, -(a u).re := sum_le_sum ha
      _ = _ := by rw [Complex.re_sum, sum_neg_distrib]
  have hsmall : W^2 ≤ R / W^3 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact hgain
  have herr := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (he.trans hsmall))
  rw [Complex.sub_re] at herr
  linarith only [hhead,herr]

private lemma below_total {E : Finset ℕ} {B : Finset (ℕ × ℕ)} {Y R W : ℝ}
    (hW : 0 < W) (hR : 0 ≤ R) (hB : Y^2 ≤ W * B.card)
    (f : ℕ → ℕ × ℕ → ℂ) (hf : ∀ n ∈ E, ∀ z ∈ B, R / W^3 ≤ -(f n z).re) :
    (E.card:ℝ)*Y^2*R / W^4 ≤ ‖∑ n ∈ E, ∑ z ∈ B, f n z‖ := by
  calc
    _ ≤ (E.card:ℝ)*(W * B.card)*R / W^4 := by gcongr
    _ = (E.card:ℝ)*((B.card:ℝ)*(R / W^3)) := by field_simp
    _ = ∑ _n ∈ E, ∑ _z ∈ B, R / W^3 := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, ∑ z ∈ B, -(f n z).re := sum_le_sum fun n hn => sum_le_sum (hf n hn)
    _ = -(∑ n ∈ E, ∑ z ∈ B, f n z).re := by simp only [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)

theorem below (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t P R Y D L x y r i j : ℕ) (W : ℝ) (S : Finset ℕ) (E : Finset ℕ),
    Budget t P W → Scale t P R Y D W → 1 ≤ t → 1 ≤ P → 1 ≤ L → 6*577 ∣ L →
    1 ≤ r → r ≤ 4 → W = (P:ℝ)^η → C ≤ W → (2*(L:ℝ))^2 ≤ W → 2*L ≤ Y →
    S ⊆ Icc 1 R → (∀ u ∈ S, Nat.Prime u) → (R:ℝ) / W ≤ S.card →
    (∀ u ∈ S, zoom u (rect L i j Y Y) ⊆ rect L x y P P) →
    (∀ n ∈ E, slab P n ∧ Across P L n x y r (1/W^2)) →
    (E.card:ℝ) * (Y:ℝ)^2 * R / W^4 ≤
      ‖∑ n ∈ E, ∑ z ∈ rect L i j Y Y, ∑ u ∈ S, short P L r u n z.1 z.2‖ := by
  obtain ⟨C,hC,hcmp⟩ := compare_short η hη
  refine ⟨C,hC,?_⟩
  intro t P R Y D L x y r i j W S E b s ht hP hL hL' hr hr' hw hc hl hy hS hp hs hz he
  have hW : 0 < W := hC.trans_le hc
  have hW₁ : 1 ≤ W := le_trans (by norm_num : (1:ℝ) ≤ 100) b.big
  have hg : W^5 ≤ (R:ℝ) := (pow_le_pow_right₀ hW₁ (by omega : 5 ≤ 100*t)).trans s.gain
  have hB : (Y:ℝ)^2 ≤ W * (rect L i j Y Y).card :=
    (heads_low hL (by omega : L ≤ Y) i j).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  refine below_total hW (by positivity : (0:ℝ) ≤ R) hB
    (fun n z => ∑ u ∈ S, short P L r u n z.1 z.2) ?_
  intro n hn z hmem
  refine keep_real hW hg hs (fun u => headError P L r n (u*z.1,u*z.2))
    (fun u => short P L r u n z.1 z.2) ?_ ?_
  · intro u hu
    exact (he n hn).2 _ (hz u hu (mem_image.mpr ⟨z,hmem,rfl⟩))
  · have hbound := hcmp P L r R n z.1 z.2 S hP hL' hr hr' s.rp hS (he n hn).1 hp
      (fun u hu => scaled_box s.fit (mem_Icc.mp (hS hu)).2 hmem)
    rw [← hw] at hbound
    exact hbound.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hc hW.le)

end HalfSun
