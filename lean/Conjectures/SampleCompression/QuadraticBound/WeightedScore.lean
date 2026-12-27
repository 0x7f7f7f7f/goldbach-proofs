import Conjectures.SampleCompression.QuadraticBound.CoinEntropy

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WeightedScore

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.CoinEntropy

variable {n : ℕ} {A : Type*} [Fintype A] {M t L : ℝ}

lemma rescale {u : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (hl : 0 ≤ L) (hg : log (2/t) ≤ L) :
    u^2 * log (2/u) ≤ t^2 * (L+1) := by
  have ht := hu.trans_le hut
  have he : log (2/u) ≤ L + t/u := by
    have hw := log_le_sub_one_of_pos (div_pos ht hu)
    rw [log_div (by norm_num) hu.ne']
    rw [log_div (by norm_num) ht.ne'] at hg
    rw [log_div ht.ne' hu.ne'] at hw
    linarith only [hg,hw]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg u)).trans ?_
  rw [mul_add,mul_add,mul_one,show u^2*(t/u) = u*t by field_simp]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hut 2) hl)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hut ht.le)

variable {R : A → ℝ} {z : Fin n → A → ℝ}

def dot (p f : A → ℝ) := ∑ a, p a * f a

theorem portion (hr : ∀ a, 0 < R a) (hp : 0 < M)
    (hz : ∀ i a, |z i a| ≤ M)
    (ht : ∀ w : Fin n → ℝ, (∑ a, R a * ∏ i, (1 + w i * z i a)) = 1)
    (hl : 0 ≤ L) (hg : log (2/t) ≤ L) {p : A → ℝ} (hn : ∀ a, 0 ≤ p a)
    (hb : ∀ a, p a ≤ 2 * R a) (hs : mass p ≤ t) :
    ∑ i, (dot p (z i))^2 ≤ 8*M^2*t^2*(L+1) := by
  rcases (mass_nonneg hn).eq_or_lt with he|hu
  · have he' (a : A) : p a = 0 := by
      exact le_antisymm ((single_le_sum (f := p) (fun i _ => hn i) (mem_univ a)).trans_eq
        he.symm) (hn a)
    simp only [dot,he',zero_mul,sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
    positivity
  let q := normalized _ hn hu
  have hq : ∀ a, q.prob a ≤ exp (log (2/mass p)) * R a := by
    intro a
    rw [exp_log (by positivity)]
    change p a / mass p ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb a) hu.le
  have hv := entropy_of_ratio q hr hq
  have hd (i : Fin n) : dot p (z i) = mass p * avg q (z i) := (weighted_sum hn _).symm
  calc
    _ = (mass p)^2 * ∑ i, (avg q (z i))^2 := by simp only [hd,mul_pow,mul_sum]
    _ ≤ (mass p)^2 * (8*M^2 * log (2/mass p)) :=
      mul_le_mul_of_nonneg_left ((squared_mean q hr hp hz ht).trans
        (mul_le_mul_of_nonneg_left hv (by positivity))) (sq_nonneg _)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (rescale hu hs hl hg)
        (show 0 ≤ 8*M^2 by positivity)]

theorem signed (hr : ∀ a, 0 < R a) (hp : 0 < M)
    (hz : ∀ i a, |z i a| ≤ M)
    (ht : ∀ w : Fin n → ℝ, (∑ a, R a * ∏ i, (1 + w i * z i a)) = 1)
    (hl : 0 ≤ L) (hg : log (2/t) ≤ L) {p : A → ℝ}
    (hb : ∀ a, |p a| ≤ 2 * R a) (hs : ∑ a, |p a| ≤ t) :
    ∑ i, (dot p (z i))^2 ≤ 32*M^2*t^2*(L+1) := by
  let u (a : A) := max (p a) 0
  let v (a : A) := max (-p a) 0
  have hh (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (he : ∀ a, w a ≤ |p a|) :
      ∑ i, (dot w (z i))^2 ≤ 8*M^2*t^2*(L+1) :=
    portion hr hp hz ht hl hg hw (fun a => (he a).trans (hb a))
      ((sum_le_sum fun a _ => he a).trans hs)
  have hu := hh u (fun _ => le_max_right _ _)
    (fun a => max_le (le_abs_self _) (abs_nonneg _))
  have hv := hh v (fun _ => le_max_right _ _)
    (fun a => max_le (neg_le_abs _) (abs_nonneg _))
  have hd (i : Fin n) : dot p (z i) = dot u (z i) - dot v (z i) := by
    rw [dot,dot,dot,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (p a) with ha|ha
    · simp [u,v,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
    · simp [u,v,max_eq_right ha,max_eq_left (neg_nonneg.mpr ha)]
  calc
    _ ≤ ∑ i, (2 * (dot u (z i))^2 + 2 * (dot v (z i))^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [hd]
      linarith only [sq_nonneg (dot u (z i) + dot v (z i))]
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith only [hu,hv]

lemma jump {z p : A → ℝ} (hp : 0 ≤ M) (hz : ∀ a, |z a| ≤ M)
    (hs : ∑ a, |p a| ≤ t) : |dot p z| ≤ M*t := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hp)
  rw [mul_sum]
  exact sum_le_sum fun a _ => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hz a) (abs_nonneg _)

end SampleCompression.WeightedScore
end
