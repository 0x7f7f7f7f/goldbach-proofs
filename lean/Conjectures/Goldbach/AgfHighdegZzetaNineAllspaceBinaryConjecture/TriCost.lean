import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TameCM

/- A transverse pair always covers the nonlinear cost of the mean. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace NineCM.Beam
open Fejer

def mean (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

lemma mean_eq (x : Fin 3 → ℝ) : mean x = 𝔼 i, x i := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Fin.sum_univ_three,mean]
  norm_num

lemma mean_cyclic (x : Fin 3 → ℝ) (i : Fin 3) :
    3*mean x = x i + x (i+1) + x (i+2) := by
  unfold mean
  fin_cases i <;> norm_num <;> ring

lemma mean_bounds {x : Fin 3 → ℝ} {a b : ℝ} (h : ∀ i, x i ∈ Set.Icc a b) :
    mean x ∈ Set.Icc a b := by
  unfold mean
  exact ⟨by linarith [(h 0).1,(h 1).1,(h 2).1],by linarith [(h 0).2,(h 1).2,(h 2).2]⟩

lemma mean_error {x y : Fin 3 → ℝ} {u : ℝ} (h : ∀ i, |x i - y i| ≤ u) :
    |mean x - mean y| ≤ u := by
  unfold mean
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma perturb {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(lift x-lift y) - (x-y)| ≤ |x-y|/10000 := by
  have hid : (lift x-lift y) - (x-y) =
      (x-y)*((1-x)^2-y*((1-x)+(1-y)))/100000 := by unfold lift;ring
  have hb : |(1-x)^2-y*((1-x)+(1-y))| ≤ 10 := by
    have hl : 0 ≤ (1-x)+(1-y) := by linarith [hx.2,hy.2]
    have hu : (1-x)+(1-y) ≤ 2 := by linarith [hx.1,hy.1]
    have hh := mul_le_mul hy.2 hu hl zero_le_one
    have hs : (1-x)^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (1-x)],by linarith [mul_nonneg hy.1 hl]⟩
  rw [hid,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100000)]
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (x-y))]

lemma lift_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |lift x-lift y| ≤ 2*|x-y| := by
  have h := abs_le.mp (perturb hx hy)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (x-y),abs_nonneg (x-y)],
    by linarith [le_abs_self (x-y),abs_nonneg (x-y)]⟩

lemma lift_pair {x : Fin 3 → ℝ} (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin 3, 2 * lift (mean x) ≤ lift (x i) + lift (x (i+1)) := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ x univ_nonempty
  let i := k+1
  have hi : i+2 = k := by unfold i;omega
  have hs := mean_cyclic x i
  rw [hi] at hs
  have h1 := hk i (mem_univ i)
  have h2 := hk (i+1) (mem_univ _)
  have he1 : |mean x - x i| ≤ 2*(mean x-x k) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have he2 : |mean x - x (i+1)| ≤ 2*(mean x-x k) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 := (abs_le.mp (perturb (mean_bounds h) (h i))).2
  have h4 := (abs_le.mp (perturb (mean_bounds h) (h (i+1)))).2
  exact ⟨i,by linarith⟩

def mark (η x : ℝ) := (1-5*η)*lift x

lemma mark_range {η x : ℝ} (hη : regular η) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mark η x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr hη.2.le) (lift_nonneg hx.1),
    (mul_le_of_le_one_left (lift_nonneg hx.1) (by linarith [hη.1])).trans
      (lift_le_one hx.1 hx.2)⟩

lemma mark_lipschitz {η x y : ℝ} (hη : regular η) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : |mark η x-mark η y| ≤ 2*|x-y| := by
  rw [mark,mark,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hη.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hη.1])).trans
    (lift_lipschitz hx hy)

lemma mark_pair {η : ℝ} (hη : regular η)
    {x : Fin 3 → ℝ} (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin 3, 2 * mark η (mean x) ≤ mark η (x i) + mark η (x (i+1)) := by
  obtain ⟨i,hi⟩ := lift_pair h
  exact ⟨i,by rw [mark,mark,mark,←mul_add,mul_left_comm];exact
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hη.2.le)⟩

end NineCM.Beam
end
