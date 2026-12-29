import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EProdStep

/-! A direct majorization of weighted coefficients. One factor costs at
most exp(2 t^j) when t ≤ 1/2. For the inverse factor the recurrence
reuses the same bound at degree n-j. Summing the costs needs only a
geometric series and a global exponential upper estimate for b. -/

noncomputable section
open scoped Classical
open PowerSeries
namespace ABEG.Passage

def Control (t B : ℝ) (f : PS) : Prop :=
  ∀ n, coeff n f * t ^ n ≤ Real.exp B

variable {t B : ℝ} {f : PS} {j : ℕ}

private theorem gain (B : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp B + Real.exp (B + 2*x) * x ≤ Real.exp (B + 2*x) := by
  have h : 1 ≤ Real.exp (2*x) * (1-x) :=
    le_trans (by nlinarith : 1 ≤ (2*x+1)*(1-x))
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos B).le
  rw [← mul_assoc,← Real.exp_add,mul_sub,mul_one,mul_one] at hh
  exact le_sub_iff_add_le.mp hh

theorem Control.step (hf : Control t B f) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hj : 0 < j) :
    Control t (B + 2*t^j) (f * block j) := by
  have hpow := pow_nonneg ht j
  have hsmall := (pow_le_of_le_one ht (by linarith) hj.ne').trans ht'
  have hle : Real.exp B ≤ Real.exp (B+2*t^j) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_step _ hj,add_mul]
    refine le_trans (add_le_add (hf n) ?_) (gain B hpow hsmall)
    split
    · rename_i h
      have hp : t ^ n = t ^ (n-j) * t ^ j := by rw [← pow_add,Nat.sub_add_cancel h]
      rw [hp,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hpow
      split
      · exact (hf _).trans hle
      · exact ih _ (by omega)
    · rw [zero_mul]
      exact mul_nonneg (Real.exp_pos _).le hpow

theorem Control.power (hf : Control t B f) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hj : 0 < j) (m : ℕ) :
    Control t (B + (m:ℝ)*(2*t^j)) (f * block j ^ m) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ,← mul_assoc f,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact ih.step ht ht' hj

theorem control_segment (e : ℕ → ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) :
    Control t (∑ j ∈ s, (e j : ℝ) * (2*t^j)) (segment e s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [segment,Finset.prod_empty,Finset.sum_empty,Real.exp_zero,coeff_one]
    split
    · subst n; simp
    · simp
  | @insert j s hj ih =>
    have hc := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj,add_comm,segment,Finset.prod_insert hj,mul_comm (block j ^ e j)]
    exact hc.power ht ht' (hs j (Finset.mem_insert_self _ _)) _

theorem rate_floor : 40 ≤ R := (ACG.rate_positive_eigen ACG.growth_data).1

theorem upper (b e : ℕ → ℕ) (g : ℕ)
    (hbe : ∀ n, 0 < n → b n ≤ e n ∧ e n ≤ g * b n)
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (b n:ℝ) ≤ C*T^n)
    {S : ℝ} (hS : R < S) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, prodCoef e n ≤ D*S^n := by
  obtain ⟨T,hT,hTS⟩ := exists_between hS
  have hTp : 0 < T := by linarith [rate_floor]
  have hSp : 0 < S := hTp.trans hTS
  obtain ⟨C,hC,hb⟩ := ha T hT
  let t := S⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hSp).le
  have ht' : t ≤ 1/2 := by
    rw [show t = 1/S by simp [t],div_le_div_iff₀ hSp (by norm_num : (0:ℝ) < 2)]
    linarith [rate_floor]
  have hq : 0 ≤ T*t := mul_nonneg hTp.le ht
  have hq' : T*t < 1 := by
    change T*S⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one hSp).mpr hTS
  let M := 2*(g:ℝ)*C
  have hm : 0 ≤ M := by unfold M; positivity
  let A := M * ∑' j : ℕ, (T*t)^j
  refine ⟨Real.exp A,Real.exp_pos _,fun n => ?_⟩
  let s := Finset.Icc 1 n
  have hsum : (∑ j ∈ s, (e j : ℝ) * (2*t^j)) ≤ A := by
    calc
      _ ≤ ∑ j ∈ s, M * (T*t)^j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h : 0 < j := (Finset.mem_Icc.mp hj).1
        have he : (e j : ℝ) ≤ (g:ℝ) * b j := by exact_mod_cast (hbe j h).2
        have hh := he.trans (mul_le_mul_of_nonneg_left (hb j h) (Nat.cast_nonneg g))
        refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2*t^j)).trans_eq ?_
        rw [mul_pow]
        unfold M
        ring
      _ ≤ A := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq hq').sum_le_tsum s (fun _ _ => pow_nonneg hq _)) hm
  have he := (control_segment e ht ht' s (fun _ h => (Finset.mem_Icc.mp h).1) n).trans
    (Real.exp_le_exp.mpr hsum)
  change prodCoef e n * S⁻¹ ^ n ≤ Real.exp A at he
  rwa [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hSp _)] at he

end ABEG.Passage
