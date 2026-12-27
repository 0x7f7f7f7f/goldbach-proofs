import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveLift
-- SPDX-License-Identifier: Apache-2.0

/- Elementary bookkeeping with one integer scale, used to separate
the cutoffs in the phase test and in the dual-cube test. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Cubes
open scoped BigOperators Classical

structure Under (Z : ℝ) (i : ℕ) (x : ℝ) : Prop where
  lo : 0 ≤ x
  hi : x ≤ Z^i

namespace Under
variable {Z a b : ℝ} {i j : ℕ}

lemma mono (h : Under Z i a) (hz : 1 ≤ Z) (hij : i ≤ j) : Under Z j a :=
  ⟨h.lo,h.hi.trans (pow_le_pow_right₀ hz hij)⟩

lemma base (ha : 0 ≤ a) (h : a ≤ Z) : Under Z 1 a := ⟨ha, by rwa [pow_one]⟩

lemma self (hz : 0 ≤ Z) (i : ℕ) : Under Z i (Z^i) := ⟨pow_nonneg hz i,le_rfl⟩

lemma one (Z : ℝ) : Under Z 0 1 := ⟨zero_le_one,by simp⟩

lemma mul (h : Under Z i a) (g : Under Z j b) : Under Z (i+j) (a*b) :=
  ⟨mul_nonneg h.lo g.lo, by
    rw [pow_add]
    exact mul_le_mul h.hi g.hi g.lo (h.lo.trans h.hi)⟩

lemma pow (h : Under Z i a) (n : ℕ) : Under Z (i*n) (a^n) :=
  ⟨pow_nonneg h.lo _,by rw [pow_mul]; exact pow_le_pow_left₀ h.lo h.hi _⟩

lemma add (h : Under Z i a) (g : Under Z j b) (hz : 2 ≤ Z) :
    Under Z (max i j + 1) (a+b) := by
  have hz1 : 1 ≤ Z := by linarith
  refine ⟨add_nonneg h.lo g.lo,?_⟩
  rw [pow_succ]
  exact (add_le_add (h.mono hz1 (le_max_left _ j)).hi (g.mono hz1 (le_max_right i _)).hi).trans
    (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hz (by positivity))

end Under

lemma goodCost {F : Family} {U : ℕ} {Z : ℝ} (hz : 64 ≤ Z)
    (hl : 0 ≤ Real.log U) (hu : Real.log U ≤ Z)
    (ht : toll U ≤ Z) (hn : F.normMass ≤ Z^2) : Under Z 9 (F.cost U Z (Z^3)) := by
  have hz0 : 0 ≤ Z := by linarith
  have hz2 : 2 ≤ Z := by linarith
  have h2 := Under.base (by norm_num : (0:ℝ) ≤ 2) hz2
  have h3 := Under.base (by norm_num : (0:ℝ) ≤ 3) (by linarith : 3 ≤ Z)
  have h := Under.base (zero_le_one.trans (toll_one U)) ht
  have hn' : Under Z 2 F.normMass := ⟨F.normMass_nonneg,hn⟩
  have h₁ := (h2.mul (Under.base hz0 le_rfl)).mul ((h3.add h hz2).mul (Under.base hl hu))
  have h₂ := hn'.mul (h2.mul (((Under.one _).add h hz2).mul (Under.self hz0 3)))
  exact (h₁.add h₂ hz2).mono (by linarith) (by decide)

lemma goodRow {D H : ℕ} {Z C : ℝ} (hz : 64 ≤ Z) (hc : 0 < C) (hC : C ≤ Z)
    (hd : (D:ℝ) ≤ Z^16000000000) (hh : 0 < H)
    (hlog : Real.log (2*(D:ℝ)*H+2) ≤ Z) :
    rowError C (Z^3) D H ≤ Z^33000000000 * Real.sqrt H := by
  have hz0 : 0 ≤ Z := by linarith
  have hz2 : 2 ≤ Z := by linarith
  have hs : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr (by exact_mod_cast hh)
  have h0 : 0 ≤ 2*(D:ℝ)*H := by positivity
  have hl := Under.base (Real.log_nonneg (by linarith only [h0])) hlog
  have hd' : Under Z 16000000000 D := ⟨Nat.cast_nonneg _,hd⟩
  have h₁ := (Under.one Z).add (((Under.base hc.le hC).mul hd').mul (hl.pow 2)) hz2
  have h₂ := (h₁.add (Under.one _) hz2).add (hd'.mul ((Under.self hz0 3).mul hd')) hz2
  have h₃ := (h₂.mono (by linarith) (show _ ≤ 33000000000 by decide)).hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))
  unfold rowError apError
  simp only [add_mul,one_mul]
  refine add_le_add (add_le_add (add_le_add hs (le_of_eq ?_)) hs) (le_mul_of_one_le_right
    (by positivity) hs)
  exact mul_right_comm _ _ _

lemma goodMajor {F : Family} {D T N : ℕ} {Z C : ℝ} (hz : 64 ≤ Z) (hc : 0 < C) (hC : C ≤ Z)
    (hd : (D:ℝ) ≤ Z^16000000000) (ht : (T:ℝ) ≤ Z^8000000000)
    (hh : Z^1000000000000 ≤ F.high)
    (hlog : Real.log (2*(D:ℝ)*F.high+2) ≤ Z)
    (hm : F.mass * F.high ≤ Z^2 * N) :
    F.majorCost C (Z^3) (Z^400000000) D T ≤ (1/Z^300000000) * N := by
  have hz0 : 0 < Z := by linarith
  have hz2 : 2 ≤ Z := by linarith
  have hz1 : 1 ≤ Z := by linarith
  have hh' : 0 < F.high := by exact_mod_cast
    (lt_of_lt_of_le (by positivity : 0 < Z^1000000000000) hh)
  have hs : Z^500000000000 ≤ Real.sqrt F.high := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [← pow_mul]
    exact hh
  have ht' : Under Z 8000000000 T := ⟨Nat.cast_nonneg _,ht⟩
  have h2 := Under.base (by norm_num : (0:ℝ) ≤ 2) hz2
  have h₁ := (Under.one Z).add
    (((Under.base (by norm_num) hz).mul (Under.self hz0.le 400000000)).mul (ht'.pow 2)) hz2
  have h₂ := (((h₁.mul (h2.mul (Under.self hz0.le 33000000000))).mul
    (Under.self hz0.le 300000000)).mul (Under.self hz0.le 2))
  have h₃ := ((h₂.mono hz1 (show _ ≤ 500000000000 by decide)).hi.trans hs)
  have h₄ := goodRow hz hc hC hd hh' hlog
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < Z^2 by positivity)
  unfold Family.majorCost
  calc
    _ ≤ F.mass * ((1+64*Z^400000000*(T:ℝ)^2) * (2 * (Z^33000000000 * Real.sqrt F.high))) *
        Z^300000000 * Z^2 := by
      have := F.mass_nonneg
      gcongr
    _ = F.mass * (((1+64*Z^400000000*(T:ℝ)^2) * (2*Z^33000000000) * Z^300000000 * Z^2) *
        Real.sqrt F.high) := by
      exact (show ∀ a b c d e f g : ℝ, a * (b * (c * (d * e))) * f * g =
        a * ((b * (c*d) * f * g) * e) from fun _ _ _ _ _ _ _ => by ring) _ _ _ _ _ _ _
    _ ≤ F.mass * (Real.sqrt F.high * Real.sqrt F.high) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)) F.mass_nonneg
    _ ≤ _ := by rw [Real.mul_self_sqrt (by positivity),mul_comm (N:ℝ)]; exact hm

end Conjectures.Goldbach.Maynard11over21.Single
