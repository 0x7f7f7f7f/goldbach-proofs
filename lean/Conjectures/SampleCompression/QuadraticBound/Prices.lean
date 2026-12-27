import Conjectures.SampleCompression.QuadraticBound.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Prices

open Finset Real SampleCompression.Potential

noncomputable section

variable {I H D Y : Type*}

lemma term_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    x - y ≤ x * (log x - log y) := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he, hy]
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (hs hp) hp)) hx
  rw [log_div (hs hp).ne' hp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at h
  linarith

theorem kl_lower [Fintype I] {p r : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, 0 < p i → 0 < r i) :
    mass p - mass r ≤ kl p r := by
  rw [mass, mass, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => term_ge (hp i) (hr i) (hs i)

variable [Fintype H] [Fintype D] [DecidableEq Y]

lemma push_nonneg {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (f : H → Y) (v : Y) :
    0 ≤ push p f v := mass_nonneg (cut_nonneg hp _ _)

lemma fiber_bound {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (f : H → Y) (h : H) :
    p h ≤ push p f (f h) := by
  have hh := single_le_sum (f := cut p f (f h))
    (fun i _ => cut_nonneg hp f (f h) i) (mem_univ h)
  simpa [push, mass, cut] using hh

lemma zero_fiber {p r : H → ℝ} (hr : ∀ h, 0 < r h) (f : H → Y) {v : Y}
    (hv : push r f v = 0) : push p f v = 0 := by
  refine sum_eq_zero fun h _ => ?_
  have hne : f h ≠ v := by
    rintro rfl
    exact (push_pos (fun i => (hr i).le) f (hr h)).ne' hv
  simp [cut, hne]

variable [Fintype Y]

theorem kl_project {p r : H → ℝ} (hp : ∀ h, 0 ≤ p h) (hr : ∀ h, 0 < r h)
    (f : H → Y) : kl (push p f) (push r f) ≤ kl p r := by
  let s v := push p f v / push r f v
  have hs v : push r f v * s v = push p f v := by
    by_cases he : push r f v = 0
    · rw [zero_fiber (p := p) hr f he, he, zero_mul]
    exact mul_div_cancel₀ _ he
  have balance : (∑ i, (p i - r i * s (f i))) = 0 := by
    rw [sum_sub_distrib, ← push_sum]
    simp_rw [hs]
    exact sub_eq_zero.mpr (mass_push p f).symm
  have le_atom i :
      p i - r i * s (f i) + p i * (log (push p f (f i)) - log (push r f (f i))) ≤
      p i * (log (p i) - log (r i)) := by
    have hri := push_pos (fun j => (hr j).le) f (hr i)
    have hsi : 0 ≤ s (f i) := div_nonneg (push_nonneg hp f _) hri.le
    rcases (hp i).eq_or_lt with hz | hpi
    · simpa [← hz] using mul_nonneg (hr i).le hsi
    have hti := push_pos hp f hpi
    have sp : 0 < s (f i) := div_pos hti hri
    have h := term_ge hpi.le (mul_pos (hr i) sp).le (fun _ => mul_pos (hr i) sp)
    rw [log_mul (hr i).ne' sp.ne', show log (s (f i)) = _ from log_div hti.ne' hri.ne'] at h
    linarith
  have l := sum_le_sum (s := univ) (fun i _ => le_atom i)
  rw [sum_add_distrib, balance, zero_add] at l
  rw [kl, push_sum]
  exact l

def tilt (r : Law H) (p : H → ℝ) (h : H) : ℝ := r.prob h * exp (-p h)

def roots (r : Law H) (p : H → ℝ) (f : H → Y) : ℝ :=
  ∑ v, √(push (tilt r p) f v)

def partition (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ) : ℝ :=
  ∑ d, μ.prob d * roots r p (y d)

def Gibbs (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ)
    (Z : ℝ) (d : D) (h : H) : ℝ :=
  tilt r p h * (μ.prob d / Z / √(push (tilt r p) (y d) (y d h)))

def jointKL (P R : D → H → ℝ) : ℝ := ∑ d, kl (P d) (R d)

def readKL (P R : D → H → ℝ) (y : D → H → Y) : ℝ :=
  ∑ d, kl (push (P d) (y d)) (push (R d) (y d))

def cost (q : Law H) (p : H → ℝ) : ℝ := ∑ h, q.prob h * p h

def dual (q r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ) : ℝ :=
  cost q p + 2 * log (partition r μ y p)

variable {r q : Law H} {μ : Law D}

lemma tilt_nonneg (r : Law H) (p : H → ℝ) (h : H) :
    0 ≤ tilt r p h := mul_nonneg (r.nonneg h) (exp_pos _).le

lemma tilt_pos (hr : ∀ h, 0 < r.prob h) (p : H → ℝ) (h : H) :
    0 < tilt r p h := mul_pos (hr h) (exp_pos _)

lemma roots_bound (r : Law H) (p : H → ℝ) (f : H → Y) (h : H) :
    √(tilt r p h) ≤ roots r p f :=
  (sqrt_le_sqrt (fiber_bound (tilt_nonneg r p) f h)).trans
    (single_le_sum (f := fun v => √(push (tilt r p) f v)) (fun _ _ => sqrt_nonneg _)
      (mem_univ (f h)))

lemma partition_bound (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ) (h : H) :
    √(tilt r p h) ≤ partition r μ y p := by
  have hsum := sum_le_sum (s := univ) (fun d _ => mul_le_mul_of_nonneg_left
    (roots_bound r p (y d) h) (μ.nonneg d))
  rw [← sum_mul, μ.total, one_mul] at hsum
  exact hsum

lemma has_atom (r : Law H) : ∃ h, 0 < r.prob h := by
  by_contra! he
  have hz : ∑ h, r.prob h = 0 :=
    sum_eq_zero fun i _ => (le_antisymm (he i) (r.nonneg i))
  exact one_ne_zero (r.total.symm.trans hz)

lemma partition_pos (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ) :
    0 < partition r μ y p := by
  obtain ⟨h,hh⟩ := has_atom r
  exact (sqrt_pos_of_pos (mul_pos hh (exp_pos (-p h)))).trans_le (partition_bound r μ y p h)

omit [Fintype Y] in
lemma Gibbs_pos (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hz : 0 < Z) (d : D) (h : H) :
    0 < Gibbs r μ y p Z d h :=
  mul_pos (tilt_pos hr p h) (div_pos (div_pos (hm d) hz)
    (sqrt_pos_of_pos (push_pos (tilt_nonneg r p) (y d) (tilt_pos hr p h))))

omit [Fintype Y] in
lemma Gibbs_push (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ)
    (Z : ℝ) (d : D) (v : Y) :
    push (Gibbs r μ y p Z d) (y d) v = √(push (tilt r p) (y d) v) * (μ.prob d / Z) := by
  let a := push (tilt r p) (y d) v
  have hh : push (Gibbs r μ y p Z d) (y d) v = a * (μ.prob d / Z / √a) := by
    unfold a push mass
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : y d i = v
    · simp [cut, Gibbs, hi, push, mass]
    · simp [cut, hi]
  rw [hh]
  have ha : 0 ≤ a := push_nonneg (tilt_nonneg r p) (y d) v
  change a * _ = √a * _
  by_cases h : a = 0
  · simp [h]
  have hpos := (sqrt_ne_zero' (x := a)).mpr (ha.lt_of_ne (Ne.symm h))
  field_simp
  rw [sq_sqrt ha, mul_comm a]

theorem Gibbs_mass (r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ)
    (Z : ℝ) :
    (∑ d, mass (Gibbs r μ y p Z d)) = partition r μ y p / Z := by
  unfold partition
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← mass_push (Gibbs r μ y p Z d) (y d)]
  simp only [mass, Gibbs_push, roots, ← sum_mul, div_eq_mul_inv]
  ring

omit [Fintype Y] in
lemma Gibbs_logs (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hz : 0 < Z) (d : D) (h : H) :
    log (Gibbs r μ y p Z d h) + log (push (Gibbs r μ y p Z d) (y d) (y d h)) =
    log (r.prob h) - p h + 2 * (log (μ.prob d) - log Z) := by
  have th := tilt_pos hr p h
  have hu := div_pos (hm d) hz
  have hy := sqrt_pos_of_pos (push_pos (tilt_nonneg r p) (y d) th)
  rw [Gibbs_push, Gibbs, log_mul th.ne' (div_pos hu hy).ne', log_div hu.ne' hy.ne',
    log_mul hy.ne' hu.ne', log_div (hm d).ne' hz.ne', tilt, log_mul (hr h).ne' (exp_pos _).ne',
    log_exp]
  ring

lemma cost_sum (q : Law H) (K : Kernel H D) (p : H → ℝ) (Z : ℝ) :
    (∑ d, ∑ h, joint q.prob K d h * (p h + 2 * log Z)) = cost q p + 2 * log Z := by
  rw [sum_comm]
  simp only [← sum_mul, sum_joint, mul_add, sum_add_distrib, q.total, one_mul, cost]

theorem gap_identity (q : Law H) (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hz : 0 < Z) (K : Kernel H D) :
    cell q.prob r.prob μ K y +
      jointKL (joint q.prob K) (Gibbs r μ y p Z) +
      readKL (joint q.prob K) (Gibbs r μ y p Z) y = cost q p + 2 * log Z := by
  have hf := flat_eq q.nonneg r.prob μ K y
  have hq : mass q.prob = 1 := q.total
  have hr' : mass r.prob = 1 := r.total
  rw [hq, one_mul] at hf
  rw [hf, flat, jointKL, readKL, ← sum_add_distrib, ← sum_add_distrib, ← cost_sum q K p Z]
  refine sum_congr rfl fun d _ => ?_
  rw [entropy, entropy, kl, kl, push_sum, push_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [hr', hq, div_one, log_one]
  have hl := Gibbs_logs hr hm y p hz d h
  linear_combination - joint q.prob K d h * hl

theorem data_processing (q : Law H) (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hz : 0 < Z) (K : Kernel H D) :
    readKL (joint q.prob K) (Gibbs r μ y p Z) y ≤
    jointKL (joint q.prob K) (Gibbs r μ y p Z) := by
  exact sum_le_sum fun d _ => kl_project (joint_nonneg q.nonneg K d)
    (Gibbs_pos hr hm y p hz d) (y d)

theorem comparison (q : Law H) (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hz : 0 < Z) (K : Kernel H D) :
    cost q p + 2 * log Z - 2 * jointKL (joint q.prob K) (Gibbs r μ y p Z) ≤
    cellPotential q.prob r.prob μ y := by
  obtain ⟨L,he,hl⟩ := cell_attains q.nonneg r.prob μ y
  rw [← he]
  refine le_trans ?_ (hl K)
  linarith only [gap_identity q hr hm y p hz K, data_processing q hr hm y p hz K]

theorem weak_duality (q : Law H) (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) (p : H → ℝ) :
    cellPotential q.prob r.prob μ y ≤ dual q r μ y p := by
  let Z := partition r μ y p
  have hz : 0 < Z := partition_pos r μ y p
  obtain ⟨K,he,_⟩ := cell_attains q.nonneg r.prob μ y
  have lo (d : D) : mass (joint q.prob K d) - mass (Gibbs r μ y p Z d) ≤
      kl (push (joint q.prob K d) (y d)) (push (Gibbs r μ y p Z d) (y d)) := by
    have hg := Gibbs_pos hr hm y p hz d
    have hp := push_nonneg (fun h => (hg h).le) (y d)
    have hsup (v) (hv : 0 < push (joint q.prob K d) (y d) v) :
        0 < push (Gibbs r μ y p Z d) (y d) v := by
      exact (hp v).lt_of_ne (fun h => hv.ne' (zero_fiber hg (y d) h.symm))
    simpa only [mass_push] using kl_lower
      (push_nonneg (joint_nonneg q.nonneg K d) (y d)) hp hsup
  have hlo := sum_le_sum (s := univ) fun i _ => lo i
  have ht : (∑ d, mass (joint q.prob K d)) = 1 := (mass_masks q.prob K).trans q.total
  rw [sum_sub_distrib, ht, Gibbs_mass, div_self hz.ne', sub_self] at hlo
  change 0 ≤ readKL (joint q.prob K) (Gibbs r μ y p Z) y at hlo
  rw [← he, dual]
  change _ ≤ cost q p + 2 * log Z
  linarith only [gap_identity q hr hm y p hz K, data_processing q hr hm y p hz K, hlo]

theorem translation (q r : Law H) (μ : Law D) (y : D → H → Y) (p : H → ℝ) (a : ℝ) :
    dual q r μ y (fun h => p h - a) = dual q r μ y p := by
  let p' h := p h - a
  have hpush (f : H → Y) (v : Y) :
      push (tilt r p') f v = exp a * push (tilt r p) f v := by
    unfold push mass
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : f h = v
    · simp only [cut, ite_eq_left hh, tilt, p']
      rw [show -(p h - a) = -p h + a by ring, exp_add]
      ring
    · simp [cut, hh]
  have hpart : partition r μ y p' = exp (a/2) * partition r μ y p := by
    rw [partition, partition, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_left_comm, roots, roots]
    apply congrArg (fun x => μ.prob d * x)
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hpush, Real.sqrt_mul (exp_pos a).le, exp_half]
  have hc : cost q p' = cost q p - a := by
    simp only [cost, p', mul_sub, sum_sub_distrib, ← sum_mul, q.total, one_mul]
  change dual q r μ y p' = _
  rw [dual, dual, hc, hpart, log_mul (exp_pos _).ne' (partition_pos r μ y p).ne',
    log_exp]
  ring

theorem dual_continuous (q r : Law H) (μ : Law D) (y : D → H → Y) :
    Continuous (dual q r μ y) := by
  unfold dual
  apply Continuous.add
  · exact continuous_finsetSum _ fun h _ => continuous_const.mul (continuous_apply h)
  refine continuous_const.mul (Continuous.log ?_ (fun p => (partition_pos r μ y p).ne'))
  unfold partition
  apply continuous_finsetSum
  intro d _
  apply Continuous.const_mul
  unfold roots
  apply continuous_finsetSum
  intro v _
  apply Real.continuous_sqrt.comp
  unfold push mass
  apply continuous_finsetSum
  intro i _
  by_cases hs : y d i = v
  · simp only [cut, ite_eq_left hs, tilt]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_apply i).neg)
  · simp only [cut, ite_eq_right hs]
    exact continuous_const

theorem dual_minimizer (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    (μ : Law D) (y : D → H → Y) :
    ∃ p : H → ℝ, ∀ s, dual q r μ y p ≤ dual q r μ y s := by
  obtain ⟨h₀,_⟩ := has_atom r
  have hn : (univ : Finset H).Nonempty := ⟨h₀,mem_univ _⟩
  obtain ⟨j,_,hmin⟩ := exists_min_image (univ : Finset H) r.prob hn
  let C := dual q r μ y 0 - 2 * log (√(r.prob j))
  let bound h := max 0 (C / q.prob h)
  have hz : (0 : H → ℝ) ∈ Set.Icc 0 bound := ⟨le_rfl, fun _ => le_max_left _ _⟩
  obtain ⟨p,_,hopt⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : H → ℝ) bound).Nonempty from ⟨0,hz⟩)
    (dual_continuous q r μ y).continuousOn
  refine ⟨p,fun s => ?_⟩
  rcases le_total (dual q r μ y 0) (dual q r μ y s) with h | h
  · exact le_trans (hopt hz) h
  obtain ⟨i,_,hs⟩ := exists_min_image (univ : Finset H) s hn
  let t h := s h - s i
  have he : dual q r μ y t = dual q r μ y s := translation q r μ y s (s i)
  have ht (h : H) : 0 ≤ t h := sub_nonneg.mpr (hs h (mem_univ _))
  have hl : √(r.prob j) ≤ partition r μ y t := by
    refine le_trans (sqrt_le_sqrt (hmin i (mem_univ i))) ?_
    have hi : tilt r t i = r.prob i := by simp [tilt,t]
    exact hi ▸ partition_bound r μ y t i
  have hcost : cost q t ≤ C := by
    have hl' := log_le_log (sqrt_pos_of_pos (hr j)) hl
    unfold C
    have hc := he.trans_le h
    rw [dual] at hc
    linarith
  rw [← he]
  apply hopt
  refine ⟨ht,fun h => ?_⟩
  refine le_trans ?_ (le_max_right 0 (C / q.prob h))
  rw [le_div_iff₀ (hq h), mul_comm]
  exact le_trans (single_le_sum (f := fun i => q.prob i * t i)
    (fun i _ => mul_nonneg (q.nonneg i) (ht i)) (mem_univ h)) hcost

section Differentiation

variable [DecidableEq H]

def line (p : H → ℝ) (i : H) (t : ℝ) (h : H) : ℝ :=
  if h = i then p h + t else p h

omit [Fintype H] in
@[simp] lemma line_zero (p : H → ℝ) (i : H) : line p i 0 = p := by
  ext
  simp [line]

omit [Fintype Y] in
lemma push_derivative (r : Law H) (p : H → ℝ) (i : H) (f : H → Y) (v : Y) :
    HasDerivAt (fun t => push (tilt r (line p i t)) f v)
      (if f i = v then -tilt r p i else 0) 0 := by
  let T := if f i = v then -tilt r p i else 0
  have h (j : H) (_ : j ∈ (univ : Finset H)) :
      HasDerivAt (fun t => cut (tilt r (line p i t)) f v j)
        (if j = i then T else 0) 0 := by
    by_cases hj : j = i
    · subst j
      by_cases hv : f i = v
      · have hd := ((((hasDerivAt_id' (0 : ℝ)).const_add (p i)).neg).exp).const_mul (r.prob i)
        simpa [T, cut, hv, tilt, line] using hd
      · simp [T, cut, hv]
        exact hasDerivAt_const _ _
    · simp [line, cut, tilt, hj]
      exact hasDerivAt_const _ _
  simpa [T, push, mass] using HasDerivAt.fun_sum h

lemma deriv_sqrt_positive {g : ℝ → ℝ} {g' : ℝ} (hg : ∀ t, 0 < g t)
    (hd : HasDerivAt g g' 0) :
    HasDerivAt (fun t => √(g t)) (g' / (2 * √(g 0))) 0 := by
  have he := ((hd.log (hg 0).ne').div_const 2).exp
  have hh (t : ℝ) : exp (log (g t) / 2) = √(g t) := by
    rw [exp_half, exp_log (hg t)]
  simp_rw [hh] at he
  have hf : √(g 0) * (g' / g 0 / 2) = g' / (2 * √(g 0)) := by
    have hp := hg 0
    have hr := sqrt_pos_of_pos hp
    field_simp
    rw [sq_sqrt hp.le, mul_comm]
  rw [hf] at he
  exact he

lemma roots_derivative (hr : ∀ h, 0 < r.prob h)
    (p : H → ℝ) (i : H) (f : H → Y) :
    HasDerivAt (fun t => roots r (line p i t) f)
      (-tilt r p i / (2 * √(push (tilt r p) f (f i)))) 0 := by
  let T := -tilt r p i / (2 * √(push (tilt r p) f (f i)))
  have hh (v : Y) (_ : v ∈ (univ : Finset Y)) :
      HasDerivAt (fun t => √(push (tilt r (line p i t)) f v))
        (if v = f i then T else 0) 0 := by
    by_cases he : v = f i
    · subst v
      have hpos (t : ℝ) : 0 < push (tilt r (line p i t)) f (f i) :=
        push_pos (tilt_nonneg r _) f (tilt_pos hr _ i)
      simpa [T] using deriv_sqrt_positive hpos (push_derivative r p i f (f i))
    · have hc (t : ℝ) : push (tilt r (line p i t)) f v = push (tilt r p) f v := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simp [cut, Ne.symm he]
        · simp [cut, tilt, line, hj]
      simp_rw [hc, ite_eq_right he]
      exact hasDerivAt_const _ _
  simpa [T, roots] using HasDerivAt.fun_sum hh

lemma cost_derivative (q : Law H) (p : H → ℝ) (i : H) :
    HasDerivAt (fun t => cost q (line p i t)) (q.prob i) 0 := by
  have h (j : H) (_ : j ∈ (univ : Finset H)) :
      HasDerivAt (fun t => q.prob j * line p i t j)
        (if j = i then q.prob i else 0) 0 := by
    by_cases he : j = i
    · subst j
      simpa [line] using (((hasDerivAt_id' (0 : ℝ)).const_add (p i)).const_mul (q.prob i))
    · simp [line, he]
      exact hasDerivAt_const _ _
  simpa [cost] using HasDerivAt.fun_sum h

theorem price_derivative (q : Law H) (hr : ∀ h, 0 < r.prob h) (μ : Law D)
    (y : D → H → Y) (p : H → ℝ) (i : H) :
    HasDerivAt (fun t => dual q r μ y (line p i t))
      (q.prob i - ∑ d, Gibbs r μ y p (partition r μ y p) d i) 0 := by
  have hm (d : D) (_ : d ∈ (univ : Finset D)) :=
    (roots_derivative hr p i (y d)).const_mul (μ.prob d)
  let z := partition r μ y p
  have hd := HasDerivAt.fun_sum hm
  have hd' : HasDerivAt (fun t => partition r μ y (line p i t))
      (∑ d, μ.prob d * (-tilt r p i / (2 * √(push (tilt r p) (y d) (y d i))))) 0 := hd
  have hz : (fun t => partition r μ y (line p i t)) 0 ≠ 0 := (partition_pos r μ y _).ne'
  have he := (cost_derivative q p i).add ((hd'.log hz).const_mul 2)
  simp only [line_zero] at he
  have heq : 2 * ((∑ d, μ.prob d *
        (-tilt r p i / (2 * √(push (tilt r p) (y d) (y d i))))) / z) =
      -(∑ d, Gibbs r μ y p z d i) := by
    simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Gibbs]
    ring
  rw [heq, ← sub_eq_add_neg] at he
  exact he

end Differentiation

theorem stationary (q : Law H) (hr : ∀ h, 0 < r.prob h) (μ : Law D)
    (y : D → H → Y) {p : H → ℝ} (hp : ∀ s, dual q r μ y p ≤ dual q r μ y s) :
    ∀ h, (∑ d, Gibbs r μ y p (partition r μ y p) d h) = q.prob h := by
  classical
  intro h
  have hl : IsMinOn (fun t => dual q r μ y (line p h t)) Set.univ 0 := by
    intro t _
    simpa only [Set.mem_setOf_eq, line_zero] using hp (line p h t)
  have he := (hl.isLocalMin (Filter.univ_mem)).hasDerivAt_eq_zero (price_derivative q hr μ y p h)
  exact (sub_eq_zero.mp he).symm

theorem Gibbs_attains (q : Law H) (hr : ∀ h, 0 < r.prob h) (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) {p : H → ℝ} (hp : ∀ s, dual q r μ y p ≤ dual q r μ y s) :
    ∃ K : Kernel H D,
      joint q.prob K = Gibbs r μ y p (partition r μ y p) ∧
      cell q.prob r.prob μ K y = cellPotential q.prob r.prob μ y ∧
      cellPotential q.prob r.prob μ y = dual q r μ y p := by
  have hz := partition_pos r μ y p
  obtain ⟨K,hk⟩ := represent_joint q μ _ (fun d h => (Gibbs_pos hr hm y p hz d h).le)
    (stationary q hr μ y hp)
  have hgap := gap_identity q hr hm y p hz K
  rw [hk] at hgap
  simp only [jointKL, readKL, kl, sub_self, mul_zero, sum_const_zero, add_zero] at hgap
  have he : cell q.prob r.prob μ K y = dual q r μ y p := hgap
  have hl : cell q.prob r.prob μ K y ≤ cellPotential q.prob r.prob μ y := by
    obtain ⟨L,hL,hmax⟩ := cell_attains q.nonneg r.prob μ y
    exact (hmax K).trans_eq hL
  have hh := le_antisymm hl ((weak_duality q hr hm y p).trans_eq he.symm)
  exact ⟨K,hk,hh,hh.symm.trans he⟩

theorem strong_duality (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    (hm : ∀ d, 0 < μ.prob d) (y : D → H → Y) :
    ∃ (p : H → ℝ) (K : Kernel H D),
      (∀ s, dual q r μ y p ≤ dual q r μ y s) ∧
      joint q.prob K = Gibbs r μ y p (partition r μ y p) ∧
      cell q.prob r.prob μ K y = cellPotential q.prob r.prob μ y ∧
      cellPotential q.prob r.prob μ y = dual q r μ y p := by
  obtain ⟨p,hp⟩ := dual_minimizer hq hr μ y
  obtain ⟨K,hk,he,hgap⟩ := Gibbs_attains q hr hm y hp
  exact ⟨p,K,hp,hk,he,hgap⟩

theorem comparison_at_minimum (q : Law H) (hr : ∀ h, 0 < r.prob h)
    (hm : ∀ d, 0 < μ.prob d) (y : D → H → Y) {p : H → ℝ}
    (hp : ∀ s, dual q r μ y p ≤ dual q r μ y s)
    (q' : Law H) (ν : Law D) (hn : ∀ d, 0 < ν.prob d) (K : Kernel H D) :
    cellPotential q.prob r.prob μ y + (cost q' p - cost q p) -
      2 * jointKL (joint q'.prob K) (Gibbs r ν y p (partition r μ y p)) ≤
      cellPotential q'.prob r.prob ν y := by
  obtain ⟨_,_,_,he⟩ := Gibbs_attains q hr hm y hp
  rw [he, dual]
  linarith only [comparison q' hr hn y p (partition_pos r μ y p) K]

theorem cost_average [Fintype I] (q : Law H) (α : Law I) (Q : I → Law H)
    (hQ : ∀ h, (∑ i, α.prob i * (Q i).prob h) = q.prob h) (p : H → ℝ) :
    ∑ i, α.prob i * cost (Q i) p = cost q p := by
  simp only [cost, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, hQ]

theorem expected_comparison [Fintype I] (q : Law H) (hr : ∀ h, 0 < r.prob h)
    (hm : ∀ d, 0 < μ.prob d) (y : D → H → Y) {p : H → ℝ}
    (hp : ∀ s, dual q r μ y p ≤ dual q r μ y s)
    (α : Law I) (Q : I → Law H) (ν : I → Law D) (K : I → Kernel H D)
    (hn : ∀ i d, 0 < (ν i).prob d)
    (hQ : ∀ h, (∑ i, α.prob i * (Q i).prob h) = q.prob h) :
    cellPotential q.prob r.prob μ y -
      2 * (∑ i, α.prob i * jointKL (joint (Q i).prob (K i))
        (Gibbs r (ν i) y p (partition r μ y p))) ≤
      ∑ i, α.prob i * cellPotential (Q i).prob r.prob (ν i) y := by
  have ha := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (comparison_at_minimum q hr hm y hp (Q i) (ν i) (hn i) (K i)) (α.nonneg i))
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at ha
  rw [← sum_mul, α.total, one_mul, cost_average q α Q hQ p, ← sum_mul,
    α.total, one_mul, sub_self, add_zero] at ha
  simpa only [mul_sum, mul_left_comm (2:ℝ)] using ha

end

end SampleCompression.Prices
