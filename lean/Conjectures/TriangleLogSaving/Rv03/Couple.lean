import Conjectures.TriangleLogSaving.Rv03.CoupleBlock

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical

variable {K p : ℕ} {s : Finset ℕ}

def increment (p : ℕ) (s : Finset ℕ) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :=
  groupSig p s d θ z (flip p x) - groupSig p s d θ z x

lemma increment_cont (p : ℕ) (s : Finset ℕ) (d : ℕ → ℝ) (θ z : ℂ) :
    Continuous (increment (K:=K) p s d θ z) := by
  have hh : Continuous (flip (K:=K) p) := continuous_pi fun i => continuous_apply _
  have hc := group_cont (K:=K) p s d θ z
  exact (hc.comp hh).sub hc

lemma increment_bound {r : ℕ} (hr : 0 < r) (hp : p ≤ K) (hs : s ⊆ PrimeRows.I K)
    (hd : ∀ n ∈ s, r ∣ n) (d : ℕ → ℝ) (θ z : ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 K, |(θ-z*(Real.log n : ℂ)).im| ≤ 17) :
    (r:ℝ) * (∫ x, ‖increment p s d θ z x‖^2 ∂μ K) ≤ 16 * charge * (1+Real.log K) := by
  have hh : Continuous (flip (K:=K) p) := continuous_pi fun i => continuous_apply _
  have hc := group_cont (K:=K) p s d θ z
  have hi : Integrable (fun x => ‖groupSig p s d θ z x‖^2) (μ K) := on_cube (hc.norm.pow 2)
  have hu := sq_pair (fun x => groupSig p s d θ z (flip p x)) (groupSig p s d θ z)
    (increment p s d θ z) (hc.comp hh) hc (increment_cont ..) (fun x => norm_sub_le ..)
  rw [shift_mean (flip_mp K p) hi] at hu
  have hb := group_bound hr hp hs hd d θ z hz
  linarith only [hb,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) r)]

def firstSet (K p : ℕ) := (Icc 1 K).filter fun n => n.factorization p ≠ 2 ∧ n.factorization p ≠ 0
def secondSet (K p : ℕ) := (Icc 1 K).filter fun n => n.factorization p = 2

lemma first_diff (h : Switch K p) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :
    sig K (corner p d true false x) θ z - sig K (corner p d false false x) θ z =
      increment p (firstSet K p) d θ z x := by
  rw [sig,sig,increment,groupSig,groupSig,←sum_sub_distrib,←sum_sub_distrib,firstSet,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  by_cases hv : n.factorization p = 2
  · simp [corner,hv]
  by_cases h0 : n.factorization p = 0
  · simp [corner,h0,usual,h.swap_zero hn h0]
  simp [corner,hv,h0,sigAtom]

lemma second_diff (p : ℕ) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :
    sig K (corner p d false true x) θ z - sig K (corner p d false false x) θ z =
      increment p (secondSet K p) d θ z x := by
  rw [sig,sig,increment,groupSig,groupSig,←sum_sub_distrib,←sum_sub_distrib,secondSet,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  by_cases hv : n.factorization p = 2 <;> simp [corner,hv,sigAtom]

lemma first_bound (h : Switch K p) (d : ℕ → ℝ) (θ z : ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 K, |(θ-z*(Real.log n : ℂ)).im| ≤ 17) :
    (p:ℝ) * (∫ x, ‖increment p (firstSet K p) d θ z x‖^2 ∂μ K) ≤
      16 * charge * (1+Real.log K) := by
  exact increment_bound h.prime.pos h.le (filter_subset _ _)
    (fun n hn => by_contra fun hd => (mem_filter.mp hn).2.2
      (Nat.factorization_eq_zero_of_not_dvd hd)) d θ z hz

lemma second_bound (h : Switch K p) (d : ℕ → ℝ) (θ z : ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 K, |(θ-z*(Real.log n : ℂ)).im| ≤ 17) :
    (p:ℝ)^2 * (∫ x, ‖increment p (secondSet K p) d θ z x‖^2 ∂μ K) ≤
      16 * charge * (1+Real.log K) := by
  rw [←Nat.cast_pow]
  refine increment_bound (pow_pos h.prime.pos _) h.le (filter_subset _ _) ?_ d θ z hz
  intro n hn
  obtain ⟨hn,hv⟩ := mem_filter.mp hn
  exact (h.prime.pow_dvd_iff_le_factorization (show n ≠ 0 by have := (mem_Icc.mp hn).1;omega)).mpr hv.ge

theorem corner_energy :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K p : ℕ}, Switch K p → ∀ (d : ℕ → ℝ) (θ z : ℂ),
    (∀ n ∈ Finset.Icc 1 K, |(θ-z*(Real.log n : ℂ)).im| ≤ 17) →
    let f := fun (i j : Bool) (x : X K) => sig K (corner p d i j x) θ z
    (∫ x, (1 + p * ‖f true false x - f false false x‖^2 +
      (p:ℝ)^2 * ‖f false true x - f false false x‖^2) ∂μ K) ≤ C * Real.log K := by
  refine ⟨1 + 64 * charge,le_add_of_nonneg_right (mul_nonneg (by norm_num) charge_pos.le),?_⟩
  intro K p h d θ z hz
  let _ : IsProbabilityMeasure (μ K) := by rw [cube_law];infer_instance
  have h1 : Integrable (fun x => ‖increment p (firstSet K p) d θ z x‖^2) (μ K) :=
    on_cube ((increment_cont ..).norm.pow 2)
  have h2 : Integrable (fun x => ‖increment p (secondSet K p) d θ z x‖^2) (μ K) :=
    on_cube ((increment_cont ..).norm.pow 2)
  have hl : 1 ≤ Real.log K := by
    have hk : (1000:ℝ) ≤ K := by exact_mod_cast h.large
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  dsimp only
  simp_rw [first_diff h,second_diff]
  have hc : Integrable (fun x => 1 + (p:ℝ) * ‖increment p (firstSet K p) d θ z x‖^2)
      (μ K) := (integrable_const 1).add (h1.const_mul (p:ℝ))
  rw [integral_add hc (h2.const_mul ((p:ℝ)^2)),
    integral_add (integrable_const 1) (h1.const_mul (p:ℝ)),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith only [first_bound h d θ z hz,second_bound h d θ z hz,hl,
    mul_le_mul_of_nonneg_left hl charge_pos.le]

end TriangleRv03
end
