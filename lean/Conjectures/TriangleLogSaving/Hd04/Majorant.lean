import Conjectures.TriangleLogSaving.Hd04.Scale
import Conjectures.TriangleLogSaving.Hd04.CubeNorm
import Conjectures.TriangleLogSaving.Hd04.FreqKernel
import Conjectures.TriangleLogSaving.Hd04.Packets

open Finset Filter Real
noncomputable section
namespace HD04


variable {Y Z d P : ℕ} {D : Finset ℕ}
variable (s : Scale Y Z d P) (u : Thin Y d D)

private theorem weight_inverse (hlog : 1 ≤ log Y) (hm : 0 < mass D)
    (hlo : 1/(200000000 * log Y) ≤ mass D) :
    (mass D)⁻¹ ≤ 200000000 * log Y := by
  have hl : 0 < log Y := by linarith
  rw [← one_div, div_le_iff₀ hm, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hlo

private theorem mod_ratio (y d p : ℝ) (hy : 1 ≤ y) (hd : 0 ≤ d)
    (hu : d ≤ y^126) (hp : y^2000 ≤ p) :
    d^8 / p + 1/y^52 ≤ 2 / y^52 := by
  have h : 0 < y := by linarith
  have h' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hs : d^8 * y^52 ≤ p := by
    calc
      d^8 * y^52 ≤ (y^126)^8 * y^52 := by gcongr
      _ = y^(126*8 + 52) := by rw [pow_add,pow_mul]
      _ ≤ y^2000 := pow_le_pow_right₀ hy (by decide)
      _ ≤ p := hp
  have h1 : d^8 / p ≤ 1 / y^52 :=
    (div_le_div_iff₀ h' (by positivity)).mpr (by rwa [one_mul])
  exact (add_le_add h1 le_rfl).trans_eq (by ring)

private theorem scale_error (y z : ℝ) (hy : 1 ≤ y) (_hz : 1 ≤ z)
    (he : 2 * 10^30 * z^9 * 200000000^8 ≤ y) :
    10^30 * z^9 * (200000000*y)^8 * (2/y^52) ≤ (1/y^4)^8 := by
  have h : 0 < y := by linarith
  calc
    _ = (2*10^30*z^9*200000000^8) / y^44 := by
      rw [mul_pow, show (52:ℕ) = 44 + 8 by rfl,pow_add]
      field_simp
    _ ≤ y^12 / y^44 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact he.trans (le_self_pow₀ hy (by decide))
    _ = (1/y^4)^8 := by
      rw [div_pow,one_pow,← pow_mul, show (44:ℕ) = 12+4*8 by rfl,pow_add]
      field_simp

include s u

theorem Thin.family : Cube.Family Y d D := by
  intro t ht
  obtain ⟨h1,h2,hp⟩ := u.shape t ht
  exact ⟨h1,h2,hp,u.large s.hy s.dlow t ht⟩

theorem Scale.nuBound [Fact P.Prime] (x : ZMod P) :
    0 ≤ nu D x ∧ nu D x ≤ 10^14 * log Y := by
  have hm := u.pos s.hy
  have hl := s.hlog
  refine ⟨div_nonneg (mults_nonneg D x) hm.le, (nu_le Y d D s.hy s.pupper (Thin.family s u) hm x).trans ?_⟩
  linarith [weight_inverse s.hlog hm u.lower]

theorem Scale.cubeBound [Fact P.Prime] (ρ : ZMod P → ℝ) (h : ∀ x, |ρ x| ≤ Z)
    (h' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*(Z:ℝ)^2/P) :
    cube (fun x => ρ x * (nu D x - 1)) ≤ (1/(Y:ℝ)^4)^8 := by
  have hm := u.pos s.hy
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast s.zone
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast s.ypos
  have hw : (mass D)⁻¹ ≤ 200000000 * (Y:ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ) from zero_lt_one.trans_le hy)
    linarith [weight_inverse s.hlog hm u.lower]
  have hdp := mod_ratio Y d P hy (by positivity) (by exact_mod_cast s.dup)
    (by exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans s.plow.le)
  refine (cube_nu Y d D (Z:ℝ) ρ s.hy s.dpos s.pupper (Thin.family s u) hm u.upper hz h h').trans ?_
  refine le_trans ?_ (scale_error Y Z hy hz (by exact_mod_cast s.err))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 8)
    (by positivity)) hdp (by positivity) (by positivity)

theorem Scale.cubeOne [Fact P.Prime] :
    cube (fun x : ZMod P => nu D x - 1) ≤ (1/(Y:ℝ)^4)^8 := by
  simpa using s.cubeBound u (fun _ => 1)
    (fun _ => by simpa using (show (1:ℝ) ≤ Z by exact_mod_cast s.zone))
    (fun _ => by rw [sub_self,abs_zero]; positivity)

theorem Scale.cubeKernel [Fact P.Prime] :
    cube (fun x : ZMod P => kernel Z x * (nu D x - 1)) ≤ (1/(Y:ℝ)^4)^8 :=
  s.cubeBound u (kernel Z) (fun x => (abs_of_nonneg (kernel_nonneg Z x)).trans_le
    (kernel_le Z x)) (kernel_step Z)

end HD04
