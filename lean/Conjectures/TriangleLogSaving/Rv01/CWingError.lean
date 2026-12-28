import Conjectures.TriangleLogSaving.Rv01.CScaleSum

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Complex
open scoped Classical
variable {c : Case}

namespace Room
variable (d : Room c)
include d

lemma ordinary : Nonempty (Many.Grid c.K) := by
  have he := Real.pow_div_factorial_le_exp c.H d.H_pos.le 4
  rw [show Real.exp c.H = (c.K:ℝ) from Real.exp_log (Nat.cast_pos.mpr d.K_pos)] at he
  norm_num [Nat.factorial] at he
  have h₀ : 10000 ≤ c.H ^ 2 := by nlinarith only [d.H_large]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg c.H)
  obtain ⟨g,_⟩ := Many.grid_exists (Q:=2) (K:=c.K) (M:=2*c.H) le_rfl
    ((by norm_num : (4:ℝ) ≤ 100).trans d.H_large) (by norm_num [Many.step,Nat.factorial];exact le_rfl)
    (by linarith only [d.H_large]) (by nlinarith only [h₁,he,sq_nonneg c.H])
  exact ⟨g⟩

lemma exp_small : Real.exp (2*c.Z) * (Real.exp 4 * (5*(270/c.K))) ≤
    c.b.w (-5000000000000) := by
  have hk : (0:ℝ) < c.K := Nat.cast_pos.mpr d.K_pos
  have hz : 0 ≤ c.Z := zero_le_one.trans d.zlo
  have hh : 5*c.Z ≤ c.H := (d.b.mul_le (d.rich.num (by norm_num)) d.zhi hz
    (k:=4) le_rfl).trans ((d.b.le (by decide : (4:ℤ) ≤ 5760000000000)).trans_eq d.scale.symm)
  have hu : (0:ℝ) < Real.exp (2*c.Z) * (Real.exp 4 * (5*(270/c.K))) := by positivity
  rw [← Real.log_le_log_iff hu (c.b.p _),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by norm_num) hk.ne',Real.log_exp,Real.log_exp,c.b.w_log,d.link,d.b.w_log]
  push_cast
  change 2*c.Z + (4+(Real.log 5+(Real.log 270-c.H))) ≤ _
  linarith only [d.rich_log,d.big,hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<270)]

end Room

namespace Setup
variable (e : Setup c) (x : Point c)

def exactPart (z : ℂ) (r : ℕ) (i : Index c) (s : ℂ) (k : Bool) :=
  (e.boost i:ℂ) * ((Real.sqrt r:ℂ) *
    shortWave c.G c.H (fun _ => Many.pitch (e.theta x) i) 0 (chart c.H e.center z)
      (r*Many.part i) s k)

def simplePart (z : ℂ) (r : ℕ) (i : Index c) (s : ℂ) (k : Bool) :=
  (e.boost i:ℂ) * ((Real.sqrt r:ℂ) *
    Many.flatWave c.G c.K c.p e.center (e.theta x) z r (padded i) s k)

def wing (z : ℂ) (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ i ∈ held c r, e.exactPart x z r i s k
def simple (z : ℂ) (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ i ∈ held c r, e.simplePart x z r i s k

variable (d : Room c) {z s : ℂ} {r : ℕ} {i : Index c}
include d

lemma part_error (hz : Site c.K e.center z) (hr : 0 < r) (hi : i ∈ held c r)
    (hs : s=I ∨ s= -I) (k : Bool) :
    ‖e.exactPart x z r i s k - e.simplePart x z r i s k‖ ≤
      Real.exp 4 * (5*(270/c.K)) := by
  obtain ⟨g⟩ := d.ordinary
  have h := Many.flat_err g hz e.legal.gamma (e.theta x) hr (padded_Icc hr hi) hs k
  rw [padded_part hr hi,padded_pitch hr hi] at h
  rw [exactPart,simplePart,← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (e.boost_nn _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (e.boost_nn _)).trans ?_
  have hp : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hm := e.mass_one i
  rw [e.mass_from_boost] at hm
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg r),mul_comm (Real.sqrt r) (Real.sqrt (Many.part i)),← div_div,
    mul_div_cancel₀ _ hp.ne']
  exact le_trans (le_of_eq (by ring))
    (mul_le_of_le_one_left (by positivity : 0 ≤ Real.exp 4 * (5*(270/c.K))) hm)

lemma wing_error (hz : Site c.K e.center z) (hr : 0 < r)
    (hs : s=I ∨ s= -I) (k : Bool) :
    ‖e.wing x z r s k - e.simple x z r s k‖ ≤ c.b.w (-5000000000000) := by
  rw [wing,simple,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
    e.part_error x d hz hr hi hs k).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_held d _) (by positivity)).trans d.exp_small

end Setup
end TriangleRv01.Low
