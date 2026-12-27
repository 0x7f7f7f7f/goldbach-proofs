import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowAffine
-- SPDX-License-Identifier: Apache-2.0

/- Two simultaneous increments determine an affine approximation on the
rows where both increments are fixed. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma window_pair {D B : ℝ} {A h s : ℕ} {f : ℕ → ℝ} {P : ℕ → Prop}
    {u v : ℝ} (hd : 16 ≤ D) (hA : D^200 ≤ A) (hB : (A:ℝ) ≤ B)
    (hh : 0 < h) (hhD : (h:ℝ) ≤ D)
    (hs : D^24 * s ≤ A) (hs' : (A:ℝ) ≤ D^26 * s)
    (hm : many A D P) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (hw₁ : ∀ a, P a → near (h*f a + (a+h:ℝ)*u) (D/B))
    (hw₂ : ∀ a, P a → near (s*f a + (a+s:ℝ)*v) (D/B)) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ D^5 ∧ ∃ t w : ℝ, ∀ a, P a →
      near (k*f a - (a*t+w)) (D^34 / (A*B:ℝ)) := by
  have hD : 0 < D := by linarith
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  have hB0 := hA0.trans_le hB
  have hs0 : (0:ℝ) < s := pos_of_mul_pos_right (hA0.trans_le hs') (by positivity)
  unfold near at hw₁
  choose! n hn using hw₁
  let z (a : ℕ) := h*f a + (a+h:ℝ)*u - n a
  have hw (a) (ha : P a) : near (s*z a - (a*((s:ℝ)*u-h*v)+s*h*(u-v))) (D^2/B) := by
    have hl := (near_mul_nat (hw₂ a ha) h).remove_int (z:=s*n a)
    rw [Int.cast_mul,Int.cast_natCast] at hl
    refine (near.mono ?_ (show (h:ℝ)*(D/B) ≤ D^2/B by rw [← mul_div_assoc,sq]; gcongr))
    convert hl using 1
    dsimp [z]
    ring
  obtain ⟨q,hq,hqD,r,b,hR⟩ := affine_resolution hd hA hB hs hm hp (z:=z) hn hw
  refine ⟨q*h,by positivity,?_,r/s-q*u,b/s-q*h*u,?_⟩
  · rw [Nat.cast_mul,pow_succ D 4]
    gcongr
  intro a ha
  refine ⟨q*n a,?_⟩
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have he : q*h*f a - (a*(r/s-q*u)+(b/s-q*h*u)) - q*(n a:ℝ) =
      (q*(s*z a) - (a*r+b))/s := by dsimp [z]; field_simp; ring
  rw [he,abs_div,abs_of_pos hs0]
  refine (div_le_div_of_nonneg_right (hR a ha) hs0.le).trans ?_
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2*D^6 * (D^26*s*B) := by gcongr
    _ = 2*D^32*(B*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide)) (by positivity)

lemma affine_to_rational {D B : ℝ} {A k : ℕ} {f : ℕ → ℝ} {P : ℕ → Prop}
    {t w b : ℝ} (hd : 16 ≤ D) (hA : D^200 ≤ A) (hB : (A:ℝ) ≤ B)
    (hk : 0 < k) (hkD : (k:ℝ) ≤ D^5) (hm : many A D P)
    (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (hw : ∀ a, P a → near (a*f a - b) (D/B))
    (hlin : ∀ a, P a → near (k*f a - (a*t+w)) (D^34/(A*B:ℝ))) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^31 ∧ ∀ a, P a → near (q*f a) (D^124/(A*B:ℝ)) := by
  have hD : 0 < D := by linarith
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  have hB0 := hA0.trans_le hB
  have ha2 (a) (ha : P a) : (a:ℝ) ≤ 2*A := by exact_mod_cast (hp a ha).2.le
  have hw' (a) (ha : P a) : near (t*(a:ℝ)^2 + w*a + -(k*b)) (D^36/B) := by
    have hl := (near_mul_nat (hw a ha) k).sub (near_mul_nat (hlin a ha) a)
    rw [show t*(a:ℝ)^2 + w*a + -(k*b) = k*(a*f a-b)-a*(k*f a-(a*t+w)) by ring]
    apply hl.mono
    calc
      _ ≤ D^5*(D/B)+2*A*(D^34/(A*B:ℝ)) := by have := ha2 a ha; gcongr
      _ = (D^6+2*D^34)/B := by field_simp
      _ ≤ D^36/B := by
        apply div_le_div_of_nonneg_right _ hB0.le
        have h6 := absorb_pow hd (by decide : 6 ≤ 34)
        have h3 := absorb_const hd (by norm_num : (3:ℝ) ≤ 256) (by decide : 34+2 ≤ 36)
        linarith only [h6,h3]
  have he : D^100*(D^36/B) ≤ 1 := by
    rw [← mul_div_assoc,← pow_add,div_le_one hB0]
    exact (absorb_pow hd (by decide)).trans (hA.trans hB)
  obtain ⟨q,hq,hqD,ht,hw₀⟩ :=
    quadratic_return hd ((absorb_pow hd (by decide)).trans hA) (by positivity) he hm hp hw'
  refine ⟨q*k,by positivity,?_,?_⟩
  · rw [Nat.cast_mul, show D^31=D^26*D^5 by ring]; gcongr
  intro a ha
  have hn := near_add (near_mul_nat (hlin a ha) q) (near_add (near_mul_nat ht a) hw₀)
  rw [Nat.cast_mul,show q*k*f a=q*(k*f a-(a*t+w))+(a*(q*t)+q*w) by ring]
  apply hn.mono
  calc
    _ ≤ D^26 * (D^34/(A*B:ℝ)) + (2*A * (D^86*(D^36/B)/(A:ℝ)^2) + D^86*(D^36/B)/A) := by
      have := ha2 a ha
      gcongr
    _ = (D^60 + 3*D^122)/(A*B:ℝ) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h6 := absorb_pow hd (by decide : 60 ≤ 122)
      have h4 := absorb_const hd (by norm_num : (4:ℝ) ≤ 256) (by decide : 122+2 ≤ 124)
      linarith only [h6,h4]

end Conjectures.Goldbach.Maynard11over21.Single
