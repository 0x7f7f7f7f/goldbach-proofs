import Conjectures.TriangleLogSaving.Rv01.CLowMajor

noncomputable section
namespace TriangleRv01.Low
open Finset MeasureTheory
open scoped Classical
variable {ι D : Type} [Fintype ι] [Fintype D]

def dyad (n : D → ℕ) (k : ℕ) (u : D) := n u / 2^k

def before (a : D → ℂ) (n : D → ℕ) (t : ℕ) (u : D) : ℂ :=
  if n u < t then a u else 0

lemma before_add (a : D → ℂ) (n : D → ℕ) (k t : ℕ) (u : D) :
    before a (dyad n k) t u =
      before a (dyad n (k+1)) (t/2) u +
      (if t % 2 = 1 then piece a (dyad n k) (t-1) u else 0) := by
  have hf : dyad n (k+1) u = dyad n k u / 2 := by
    rw [dyad,dyad,pow_succ,Nat.div_div_eq_div_mul]
  simp only [before,hf,piece]
  split_ifs <;> first | omega | simp

lemma before_bound (d : D → ι → ℕ) (a : D → ℂ) (n : D → ℕ) (x : ι → ℝ)
    {A : ℝ} (ha : 0 ≤ A) (k N t : ℕ) (ht : t < 2^N)
    (h : ∀ i ∈ Ico k (k+N), ∀ j, ‖poly d (piece a (dyad n i) j) x‖ ≤ A) :
    ‖poly d (before a (dyad n k) t) x‖ ≤ (N:ℝ) * A := by
  induction N generalizing k t with
  | zero =>
    rw [pow_zero] at ht
    have ht' : t = 0 := by omega
    simp [poly, before, ht']
  | succ N ih =>
    have ht' : t/2 < 2^N := by rw [pow_succ] at ht; omega
    have h₁ := ih (k+1) (t/2) ht' (fun i hi => h i (by simp only [mem_Ico] at hi ⊢; omega))
    have h₂ := h k (mem_Ico.mpr (by omega)) (t-1)
    have he : poly d (before a (dyad n k) t) x =
        poly d (before a (dyad n (k+1)) (t/2)) x +
          (if t % 2 = 1 then poly d (piece a (dyad n k) (t-1)) x else 0) := by
      by_cases hn : t % 2 = 1
      · simp only [poly,before_add a n k t,if_pos hn,add_mul,sum_add_distrib]
      simp only [poly,before_add a n k t,if_neg hn,add_zero]
    rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (norm_add_le _ _).trans (add_le_add h₁ ?_)
    split
    · exact h₂
    exact (norm_zero.trans_le ha)

def account (d : D → ι → ℕ) (a : D → ℂ) (n : D → ℕ)
    (N m : ℕ) (x : ι → ℝ) :=
  ∑ i ∈ range N, price d a m (dyad n i) x

lemma account_ct (d : D → ι → ℕ) (a : D → ℂ) (n : D → ℕ)
    (N m : ℕ) : Continuous (account d a n N m) :=
  continuous_finsetSum _ fun _ _ => price_ct _ _ _ _

lemma account_nn (d : D → ι → ℕ) (a : D → ℂ) (n : D → ℕ)
    (N m : ℕ) (x : ι → ℝ) : 0 ≤ account d a n N m x :=
  sum_nonneg fun _ _ => price_nn .. 

lemma account_int (d : D → ι → ℕ) {a : D → ℂ} {b : D → ℝ}
    (h : ∀ i, ‖a i‖ ≤ b i) (n : D → ℕ) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    (∫ x, account d a n N m x ∂Osc.cube ι) ≤
      (N:ℝ) * ∫ x, ‖poly d (fun i => (b i:ℂ)) x‖^(m*2) ∂Osc.cube ι := by
  unfold account
  rw [integral_finsetSum _ fun t _ => Osc.cube_int (price_ct d a m (dyad n t))]
  refine (sum_le_sum (fun t _ => price_int d h (dyad n t) hm)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

lemma account_bound {d : D → ι → ℕ} {a : D → ℂ} {n : D → ℕ}
    {N m : ℕ} {x : ι → ℝ} {A : ℝ} (ha : 0 ≤ A) (hm : 0 < m)
    (h : account d a n N m x ≤ A^(m*2)) {t : ℕ} (ht : t < 2^N) :
    ‖poly d (before a n t) x‖ ≤ (N:ℝ) * A := by
  have hn : dyad n 0 = n := by ext i; simp [dyad]
  conv_lhs => rw [← hn]
  apply before_bound d a n x ha 0 N t ht
  intro i hi j
  have hi' : i ∈ range N := by simp only [mem_Ico] at hi; exact mem_range.mpr (by omega)
  have hx : price d a m (dyad n i) x ≤ account d a n N m x :=
    single_le_sum (f := fun r => price d a m (dyad n r) x) (fun _ _ => price_nn ..) hi'
  by_contra! hn'
  exact (not_lt.mpr ((price_at d a hm (dyad n i) x j).trans (hx.trans h)))
    (pow_lt_pow_left₀ hn' ha (by omega))

end TriangleRv01.Low
