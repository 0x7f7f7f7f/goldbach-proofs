import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.QuadraticReturn
-- SPDX-License-Identifier: Apache-2.0

/- The two scales in the rational-frequency test of B. Pouly,
Kloosterman fractions with weights on linear forms and primes in a fixed
residue class, §5, are used here with constant increments on the two
families of pairs. We retain the full precision 1/(AB) when A and B differ. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma affine_resolution {D B : ℝ} {A s : ℕ} {z : ℕ → ℝ} {P : ℕ → Prop}
    {u v : ℝ} (hd : 16 ≤ D) (hA : D^200 ≤ A) (hB : (A:ℝ) ≤ B)
    (hs : D^24 * s ≤ A) (hm : many A D P) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (hz : ∀ a, P a → |z a| ≤ D/B)
    (hw : ∀ a, P a → near (s*z a - (a*u+v)) (D^2/B)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^4 ∧ ∃ α₀ μ₀ : ℝ, ∀ a, P a →
      |q*(s*z a) - (a*α₀ + μ₀)| ≤ 2*D^6/B := by
  have hD : 0 < D := by linarith
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  have hB0 : 0 < B := hA0.trans_le hB
  have hsD : (s:ℝ) * (D/B) ≤ 1 / D^23 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hB0 (by positivity)]
    convert hs.trans hB using 1 <;> ring
  have hD2 : D^2/B ≤ 1/D^23 := by
    rw [div_le_div_iff₀ hB0 (by positivity),← pow_add,one_mul]
    exact (absorb_pow hd (by decide)).trans (hA.trans hB)
  have hw' (a : ℕ) (ha : P a) : near (a*u+v) (2 / D^23) := by
    have hz' : near (s*z a) ((s:ℝ)*(D/B)) := by
      refine ⟨0,?_⟩
      rw [Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hz a ha) (by positivity)
    have hh := hz'.sub (hw a ha)
    rw [sub_sub_cancel] at hh
    exact hh.mono (by rw [show (2:ℝ)/D^23 = 1/D^23+1/D^23 by ring]; gcongr)
  have hT : 16*D^8*(2/D^23) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),show 16*D^8*2=32*D^8 by ring]
    exact absorb_const hd (by norm_num) (by decide)
  obtain ⟨q,hq,hqD,m,hqr⟩ :=
    linear_return hd ((absorb_pow hd (by decide)).trans hA) (by positivity) hT hm hp hw'
  let r := q*u-(m:ℝ)
  have hr : |r| ≤ 8 / (D^15 * A) := hqr.trans_eq (by field_simp; ring)
  obtain ⟨a₀,ha₀⟩ := hm.exists_pt hD
  let F := fun a : ℕ => q*(s*z a) - a*r
  have hF (a : ℕ) (ha : P a) : near (F a - q*v) (D^6/B) := by
    have h := near_add (near_mul_nat (hw a ha) q) (show near (((a:ℤ)*m:ℤ):ℝ) 0 by
      exact ⟨a*m, by simp⟩)
    simp only [Int.cast_mul,Int.cast_natCast,add_zero] at h
    rw [show F a - q*v = q*(s*z a-(a*u+v))+a*(m:ℝ) by dsimp [F,r]; ring]
    apply h.mono
    rw [← mul_div_assoc, show D^6 = D^4 * D^2 by ring]
    gcongr
  have hFs (a : ℕ) (ha : P a) : |F a| < 1/4 := by
    have ha' : (a:ℝ) ≤ 2*A := by exact_mod_cast (hp a ha).2.le
    have hq' : |(q:ℝ)*(s*z a)| ≤ 1 / D^19 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ D^4 * (1/D^23) := mul_le_mul hqD
          ((mul_le_mul_of_nonneg_left (hz a ha) (Nat.cast_nonneg _)).trans hsD)
            (by positivity) (by positivity)
        _ = _ := by field_simp
    have hr' : |(a:ℝ)*r| ≤ 16 / D^15 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul ha' hr (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
    have h16 : 256 ≤ D^15 := by
      have : 256 ≤ D^2 := by nlinarith only [hd]
      exact this.trans (absorb_pow hd (by decide))
    have h19 := h16.trans (absorb_pow hd (by decide : 15 ≤ 19))
    have e1 : 1/D^19 ≤ 1/256 := by gcongr
    have e2 : 16/D^15 ≤ 16/256 := by gcongr
    exact ((abs_sub _ _).trans (add_le_add (hq'.trans e1) (hr'.trans e2))).trans_lt (by norm_num)
  refine ⟨q,hq,hqD,r,F a₀,?_⟩
  intro a ha
  have h := (hF a ha).sub (hF a₀ ha₀)
  rw [sub_sub_sub_cancel_right] at h
  have hs' : |F a - F a₀| < 1/2 :=
    ((abs_sub _ _).trans_lt (add_lt_add (hFs a ha) (hFs a₀ ha₀))).trans_eq (by norm_num)
  rw [← sub_sub, show 2*D^6/B = D^6/B + D^6/B by ring]
  exact h.exact_of_small hs'

end Conjectures.Goldbach.Maynard11over21.Single
