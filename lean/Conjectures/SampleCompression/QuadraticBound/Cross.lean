import Conjectures.SampleCompression.QuadraticBound.Transfer
import Conjectures.SampleCompression.QuadraticBound.Signal
import Conjectures.SampleCompression.QuadraticBound.TraceEntropy
import Mathlib.Tactic.Positivity

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Cross

open Finset Real SampleCompression.Potential SampleCompression.Prices
open SampleCompression.Teaching.TraceEntropy
open scoped Classical

variable {A Z T Y : Type*} [Fintype A]

section Likelihood

def positive (p : Law A) : Prop := ∀ a, 0 < p.prob a

def second (p q : Law A) : ℝ := ∑ a, p.prob a ^ 2 / q.prob a

theorem exponential_bound (p q : Law A) (hq : positive q)
    (f : A → ℝ) {κ : ℝ} (h : (∑ a, q.prob a * exp (f a)) ≤ exp κ) :
    (∑ a, p.prob a * f a) ≤ kl p.prob q.prob + κ := by
  let r := fun a => q.prob a * exp (f a - κ)
  have hr : ∀ a, 0 < r a := fun a => mul_pos (hq a) (exp_pos _)
  have hm : mass r ≤ 1 := by
    simp only [mass, r, exp_sub, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    exact (mul_le_mul_of_nonneg_right h (inv_pos.mpr (exp_pos κ)).le).trans_eq
      (mul_inv_cancel₀ (exp_pos κ).ne')
  have hq' : mass p.prob = 1 := p.total
  have hlo := kl_lower p.nonneg (fun a => (hr a).le) fun a _ => hr a
  have he : kl p.prob r = kl p.prob q.prob + (∑ a, p.prob a) * κ -
      ∑ a, p.prob a * f a := by
    unfold kl
    rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold r
    rw [log_mul (hq a).ne' (exp_pos _).ne', log_exp]
    ring
  rw [p.total, one_mul] at he
  linarith only [hlo, hm, hq', he]

theorem second_identity (p q : Law A) (hp : positive p) (hq : positive q) :
    (∑ a, p.prob a * exp (log (p.prob a) - log (q.prob a))) = second p q := by
  unfold second
  refine sum_congr rfl fun a _ => ?_
  rw [exp_sub, exp_log (hp a), exp_log (hq a), ← mul_div_assoc, pow_two]

theorem kl_second (p q : Law A) (hp : positive p) (hq : positive q)
    {κ : ℝ} (h : second p q ≤ exp κ) : kl p.prob q.prob ≤ κ := by
  have hv := exponential_bound p p hp (fun a => log (p.prob a) - log (q.prob a))
    ((second_identity p q hp hq).trans_le h)
  simpa only [kl, sub_self, mul_zero, sum_const_zero, zero_add] using hv

theorem kl_bridge (p q r : Law A) (hp : positive p) (hq : positive q) (hr : positive r)
    {κ : ℝ} (forward : second p r ≤ exp κ) (reverse : second r q ≤ exp κ) :
    kl p.prob q.prob ≤ 3 * κ := by
  have hv := exponential_bound p r hr (fun a => log (r.prob a) - log (q.prob a))
    ((second_identity r q hr hq).trans_le reverse)
  have hi : kl p.prob q.prob = kl p.prob r.prob +
      ∑ a, p.prob a * (log (r.prob a) - log (q.prob a)) := by
    unfold kl
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  linarith only [hv, hi, kl_second p r hp hr forward]

end Likelihood

section Cells

variable [DecidableEq Z] [DecidableEq T] [DecidableEq Y]

def capped (p : Law A) (z : A → Z) (f : A → T) (b : ℝ) (a : A) :=
  min b (info p z f a)

theorem capped_range (p : Law A) (z : A → Z) (f : A → T) {b : ℝ} (hb : 0 ≤ b) (a : A) :
    0 ≤ capped p z f b a ∧ capped p z f b a ≤ b :=
  ⟨le_min hb (info_nonneg _ _ _ _), min_le_left _ _⟩

theorem cond_nonneg (p : Law A) (z : A → Z) (f : A → T) : 0 ≤ cond p z f := by
  rw [← info_sum]
  exact sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (info_nonneg _ _ _ _)

variable [Fintype Z] [Fintype T]

theorem crossed (p q : Law A) (hp : positive p) (hq : positive q)
    (z : A → Z) (f : A → T) (g : A → Y) (b : ℝ)
    (same : push p.prob z = push q.prob z)
    (read : determines (fun a => (z a, g a)) (fun a => (z a, f a))) :
    (∑ a, p.prob a * capped q z f b a) ≤ cond p z g + kl p.prob q.prob := by
  let F := fun a => (z a, f a)
  have he : (∑ a, p.prob a * info q z f a) = cond p z f +
      kl (push p.prob F) (push q.prob F) := by
    rw [← info_sum, kl, push_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [info, ite_eq_right (hp a).ne', ite_eq_right (hq a).ne', same, F]
    ring
  have hl : cond p z f ≤ cond p z g := sub_le_sub_right (obs_mono p read) _
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (min_le_right b (info q z f a)) (p.nonneg a)).trans ?_
  rw [he]
  exact add_le_add hl (kl_project p.nonneg hq F)

def SmallLeaves (p : Law A) (z : A → Z) (f : A → T) (b N : ℝ) : Prop :=
  ∃ E : Z → Finset T, (∀ a, b < info p z f a → f a ∈ E (z a)) ∧
    ∀ c, ((E c).card : ℝ) ≤ N * exp b

theorem excess_moment (p : Law A) (hp : positive p) (z : A → Z) (f : A → T)
    {b N : ℝ} (small : SmallLeaves p z f b N) :
    (∑ a, p.prob a * exp (info p z f a - capped p z f b a)) ≤ 1 + N := by
  obtain ⟨E, hmem, hcard⟩ := small
  let F (a : A) := (z a, f a)
  let P := push p.prob z
  let Q := push p.prob F
  let fee (u : Z × T) := if u.2 ∈ E u.1 then (P u.1 * exp (-b)) / Q u else 0
  have hP : ∀ c, 0 ≤ P c := push_nonneg p.nonneg z
  have hQ : ∀ u, 0 ≤ Q u := push_nonneg p.nonneg F
  have hfee : ∀ u, 0 ≤ fee u := by
    intro u
    unfold fee
    split
    · exact div_nonneg (mul_nonneg (hP _) (exp_pos _).le) (hQ _)
    · exact le_rfl
  have he (a : A) : exp (info p z f a - capped p z f b a) ≤ 1 + fee (F a) := by
    rcases le_or_gt (info p z f a) b with h | h
    · rw [capped, min_eq_right h, sub_self, exp_zero]
      exact le_add_of_nonneg_right (hfee _)
    apply le_add_of_nonneg_of_le zero_le_one
    rw [capped, min_eq_left h.le]
    have hx : fee (F a) = P (z a) * exp (-b) / Q (F a) := ite_eq_left (hmem a h)
    have hi : info p z f a = log (P (z a)) - log (Q (F a)) := ite_eq_right (hp a).ne'
    rw [hx, hi, sub_eq_add_neg _ b, exp_add, exp_sub, exp_log (push_pos p.nonneg z (hp a)),
      exp_log (push_pos p.nonneg F (hp a))]
    exact le_of_eq (by ring)
  have hsum : (∑ a, p.prob a * fee (F a)) ≤ N := by
    rw [← push_sum p.prob F fee, Fintype.sum_prod_type]
    have hb (c : Z) :
        (∑ t, Q (c,t) * fee (c,t)) ≤ P c * N := by
      calc
        _ ≤ ∑ t, if t ∈ E c then P c * exp (-b) else 0 := by
          refine sum_le_sum fun t _ => ?_
          by_cases ht : t ∈ E c
          · simp only [fee, ite_eq_left ht]
            by_cases hq : Q (c,t) = 0
            · rw [hq, zero_mul]
              exact mul_nonneg (hP c) (exp_pos _).le
            · rw [mul_div_cancel₀ _ hq]
          · simp [fee, ht]
        _ = ((E c).card : ℝ) * (P c * exp (-b)) := by
          rw [← sum_filter]
          simp [nsmul_eq_mul]
        _ ≤ N * exp b * (P c * exp (-b)) :=
          mul_le_mul_of_nonneg_right (hcard c) (mul_nonneg (hP c) (exp_pos _).le)
        _ = _ := by
          rw [exp_neg]
          field_simp
    have htotal : ∑ c, P c = 1 := (mass_push p.prob z).trans p.total
    exact (sum_le_sum (s := univ) fun c _ => hb c).trans_eq
      (by rw [← sum_mul, htotal, one_mul])
  calc
    _ ≤ ∑ a, p.prob a * (1 + fee (F a)) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a) (p.nonneg a)
    _ ≤ _ := by
      simp only [mul_add, mul_one, sum_add_distrib, p.total]
      exact add_le_add le_rfl hsum

theorem clipping (p : Law A) (hp : positive p) (z : A → Z) (f : A → T)
    {b N : ℝ} (hn : 0 ≤ N) (small : SmallLeaves p z f b N) :
    cond p z f - log (1 + N) ≤ ∑ a, p.prob a * capped p z f b a := by
  have hm := excess_moment p hp z f small
  have hx := exponential_bound p p hp (fun a => info p z f a - capped p z f b a)
    (κ := log (1 + N)) (by rw [exp_log (by positivity : 0 < 1 + N)]; exact hm)
  simp only [kl, sub_self, mul_zero, sum_const_zero, zero_add, mul_sub,
    sum_sub_distrib, info_sum] at hx
  linarith only [hx]

end Cells

section Mixtures

variable {W : Type*} [Fintype W]

def blend (w : Law W) (p : W → Law A) : Law A where
  prob a := ∑ i, w.prob i * (p i).prob a
  nonneg a := sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg a)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem blend_support (w : Law W) (p : W → Law A) {i : W} (hi : 0 < w.prob i)
    {a : A} (ha : 0 < (p i).prob a) : 0 < (blend w p).prob a :=
  (mul_pos hi ha).trans_le (single_le_sum (f := fun j => w.prob j * (p j).prob a)
    (fun j _ => mul_nonneg (w.nonneg j) ((p j).nonneg a)) (mem_univ i))

variable [Fintype Z] [Fintype Y] [DecidableEq Z] [DecidableEq Y]

theorem concavity (w : Law W) (p : W → Law A) (z : A → Z) (g : A → Y) :
    (∑ i, w.prob i * cond (p i) z g) ≤ cond (blend w p) z g := by
  let r := blend w p
  let L := fun a => -log (conditional r z g (z a) (g a))
  have one (i : W) : w.prob i * cond (p i) z g ≤
      w.prob i * ∑ a, (p i).prob a * L a := by
    rcases (w.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    refine mul_le_mul_of_nonneg_left (conditional_bound (p i) z g (conditional r z g)
      (conditional_nonneg _ _ _) (conditional_sum _ _ _) ?_) hi.le
    exact fun a ha => conditional_pos r z g (blend_support w p hi ha)
  refine (sum_le_sum (s := univ) fun i _ => one i).trans_eq ?_
  change _ = cond r z g
  rw [← info_sum]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul]
  change r.prob a * L a = _
  rcases (r.nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  · rw [show L a = info r z g a from conditional_info r z g ha]

end Mixtures

end SampleCompression.Cross
