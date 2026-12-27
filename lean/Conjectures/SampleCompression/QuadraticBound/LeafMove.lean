import Conjectures.SampleCompression.QuadraticBound.Prefix

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.LeafMove

open Finset SampleCompression.Potential SampleCompression.Drift SampleCompression.Prefix

variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]

def mean (p : A → ℝ) (f : A → J) (z : A → ℝ) (j : J) :=
  ∑ a, normLaw (cut p f j) a * z a

def residual (p : A → ℝ) (f : A → J) (active : J → Bool) (z : A → ℝ) (a : A) :=
  if active (f a) then z a - mean p f z (f a) else 0

omit [Fintype J] in
lemma mean_center {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) (z : A → ℝ) (j : J) :
    ∑ a, cut p f j a * (z a - mean p f z j) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  exact sub_eq_zero.mpr (weighted_sum (cut_nonneg hp f j) z).symm

omit [Fintype J] in
lemma residual_center {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) (active : J → Bool) (z : A → ℝ) (j : J) :
    ∑ a, cut p f j a * residual p f active z a = 0 := by
  calc
    _ = ∑ a, cut p f j a * (if active j then z a - mean p f z j else 0) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : f a = j <;> simp [residual,cut,ha]
    _ = 0 := by
      cases h : active j
      · simp
      · exact mean_center hp f z j

lemma total_center {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) (active : J → Bool) (z : A → ℝ) :
    ∑ a, p a * residual p f active z a = 0 := by
  have he : ∑ j, ∑ a, cut p f j a * residual p f active z a = 0 := by
    simp only [residual_center hp f active z,sum_const_zero]
  rw [sum_comm] at he
  simpa [cut] using he

omit [Fintype J] in
lemma mean_small {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) {z : A → ℝ} (hz : ∀ a, |z a| ≤ 1/4) (j : J) :
    |mean p f z j| ≤ 1/4 := by
  have hcut := cut_nonneg hp f j
  rcases (mass_nonneg hcut).eq_or_lt with he | hm
  · simp [mean,normLaw,← he]
  let q := normalized _ hcut hm
  calc
    _ ≤ ∑ a, |q.prob a * z a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, q.prob a * (1/4) := by
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul,abs_of_nonneg (q.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hz a) (q.nonneg a)
    _ = _ := by rw [← sum_mul,q.total,one_mul]

omit [Fintype J] in
lemma residual_small {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) (active : J → Bool) {z : A → ℝ} (hz : ∀ a, |z a| ≤ 1/4) (a : A) :
    |residual p f active z a| ≤ 1/2 := by
  unfold residual
  split
  · exact (abs_sub _ _).trans (by linarith only [hz a, mean_small hp f hz (f a)])
  · norm_num

omit [Fintype J] in
theorem preserve {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : A → J) (active : J → Bool) (z : A → ℝ) (j : J) (σ : ℝ) :
    push (fun a => p a * (1 + σ * residual p f active z a)) f j = push p f j := by
  unfold push mass
  calc
    _ = ∑ a, (cut p f j a + σ * (cut p f j a * residual p f active z a)) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : f a = j <;> simp [cut,ha]
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,residual_center hp,mul_zero,add_zero]

variable {H : Type*} [Fintype H] {n : ℕ} {s : State H (Mask n)}

def atoms (s : State H (Mask n)) (a : Mask n × H) := s.P a.1 a.2

lemma atoms_nonneg (s : State H (Mask n)) (a : Mask n × H) : 0 ≤ atoms s a :=
  s.P_nonneg a.1 a.2

structure Step (s : State H (Mask n)) (J : Type*) where
  P : Law (Mask n)
  a : Fin n → ℝ
  r : Fin n → ℝ
  i : Fin n
  w : ℝ
  u : Mask n → ℝ
  f : Mask n × H → J
  active : J → Bool
  localBounds : ∀ d, Local (initial P i d) (a i) (r i) (u d)
  small : |w| ≤ a i / 100
  productMask : s.μ.prob = weight (productCoins r)

namespace Step
variable (t : Step s J)

def z (b : Mask n × H) := score (initial t.P t.i b.1) (t.a t.i) (t.r t.i) t.w (b.1 t.i)

def c (d : Mask n) := ordinary (t.r t.i) t.w (d t.i)

omit [Fintype J] [DecidableEq J] in
lemma z_small (b : Mask n × H) : |t.z b| ≤ 1/4 :=
  ((t.localBounds b.1).small t.small _).2

omit [Fintype J] [DecidableEq J] in
lemma c_small (d : Mask n) : |t.c d| ≤ 1/2 :=
  (((t.localBounds d).small t.small _).1).trans (by norm_num)

def move : Move s where
  x d h := residual (atoms s) t.f t.active t.z (d,h)
  z := t.c
  xsmall d h := residual_small (atoms_nonneg s) t.f t.active t.z_small (d,h)
  zsmall := t.c_small
  center := by
    have he := total_center (atoms_nonneg s) t.f t.active t.z
    rw [Fintype.sum_prod_type] at he
    exact he
  maskCenter := by
    rw [t.productMask]
    exact ordinary_center t.r t.i t.w (t.localBounds (fun _ => false)).rate_valid

theorem leaf_mass (j : J) :
    push (atoms t.move.next) t.f j = push (atoms s) t.f j ∧
    push (atoms t.move.flip.next) t.f j = push (atoms s) t.f j := by
  have he := preserve (atoms_nonneg s) t.f t.active t.z j
  constructor
  · have h := he 1
    simp only [one_mul] at h
    unfold atoms
    rw [Move.next_P]
    exact h
  · have h := he (-1)
    simp only [neg_one_mul] at h
    unfold atoms
    rw [Move.next_P]
    exact h

theorem new_mask :
    t.move.next.μ.prob = weight (productCoins (Function.update t.r t.i (t.r t.i + t.w))) ∧
    t.move.flip.next.μ.prob =
      weight (productCoins (Function.update t.r t.i (t.r t.i - t.w))) := by
  constructor <;> funext d
  · have he := product_update t.r t.i d t.w 1 (t.localBounds d).rate_valid
    simp only [one_mul] at he
    change s.μ.prob d * (1 + t.c d) = _
    rw [t.productMask,he]
    rfl
  · have he := product_update t.r t.i d t.w (-1) (t.localBounds d).rate_valid
    simp only [neg_one_mul,← sub_eq_add_neg] at he
    change s.μ.prob d * (1 + -t.c d) = _
    rw [t.productMask,he,← sub_eq_add_neg]
    rfl

def loss (b : Mask n × H) :=
  if t.active (t.f b) then (mean (atoms s) t.f t.z (t.f b))^2 else (t.c b.1)^2

theorem atom_cost (C : ℝ) (hw : t.w^2 ≤ C * t.a t.i) (d : Mask n) (h : H) :
    (t.move.x d h - t.move.z d)^2 ≤ 2 * t.loss (d,h) + 1024 * C * t.a t.i * t.u d := by
  have hl := t.localBounds d
  have hgap : |t.z (d,h) - t.c d| ≤ 32 * |t.w| * t.u d := hl.score_gap (d t.i) t.w
  have hs := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at hs
  have hu := hl.une
  have hu' : (t.u d)^2 ≤ t.u d / 2 := by nlinarith [hl.usmall]
  have hmul := mul_le_mul hw hu' (sq_nonneg _) ((sq_nonneg _).trans hw)
  change (residual (atoms s) t.f t.active t.z (d,h) - t.c d)^2 ≤ _
  unfold residual loss
  split
  · nlinarith only [hs,hmul,sq_nonneg
      (t.z (d,h) - t.c d + mean (atoms s) t.f t.z (t.f (d,h)))]
  · have hpos := mul_nonneg ((sq_nonneg _).trans hw) hu
    dsimp
    nlinarith only [sq_nonneg (t.c d),hpos]

theorem charge_le (C : ℝ) (hw : t.w^2 ≤ C * t.a t.i) :
    t.move.charge ≤ 2 * ∑ d, ∑ h, s.P d h *
      (2 * t.loss (d,h) + 1024 * C * t.a t.i * t.u d) := by
  refine t.move.charge_bounds.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum fun d _ => sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (t.atom_cost C hw d h) (s.P_nonneg d h)

end Step

end SampleCompression.LeafMove
