import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PellGrid
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Finset
open scoped ContDiff

namespace P61.Base.Seed.Average
noncomputable section

def avg (h : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ range n, f (x + k * h)) / n

def stair (h : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ range n, ∑ i ∈ range k, f (x + i * h)) / n

def F (h : ℝ) (N : ℕ → ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | j+1 => avg h (N j) (F h N f j)

def U (h : ℝ) (N : ℕ → ℕ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range j, stair h (N i) (F h N f i) (x + h/2)

def delta (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - h/2) - f (x + h/2)

variable {h a b c α : ℝ} {n : ℕ} {N : ℕ → ℕ} {f g : ℝ → ℝ}

theorem stair_sub (hn : 0 < n) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    stair h n f x - stair h n f (x+h) = f x - avg h n f x := by
  have step (k : ℕ) :
      (∑ i ∈ range k, f (x + i * h)) - (∑ i ∈ range k, f (x+h + i * h)) =
      f x - f (x + k*h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, add_sub_add_comm, ih]
      push_cast
      rw [show x + h + k*h = x + ((k : ℝ)+1)*h by ring]
      ring
  unfold stair avg
  rw [← sub_div, ← sum_sub_distrib]
  simp only [step, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sub_div, mul_div_cancel_left₀ _ hn']

theorem telescopes (pos : ∀ i, 0 < N i) (h : ℝ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    delta h (U h N f j) x = f x - F h N f j x := by
  unfold delta U
  rw [sub_add_cancel, show x+h/2+h/2 = x+h by ring, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range j, (F h N f i x - F h N f (i+1) x) :=
      sum_congr rfl fun i _ => stair_sub (pos i) h (F h N f i) x
    _ = _ := by
      induction j with
      | zero => simp [F]
      | succ j ih => rw [sum_range_succ, ih, sub_add_sub_cancel]

def Bound (f : ℝ → ℝ) (a : ℝ) : Prop := ∀ x, |f x| ≤ a

theorem Bound.nonneg (hf : Bound f a) : 0 ≤ a := (abs_nonneg _).trans (hf 0)

private theorem sum_bound {t : ℕ → ℝ} (ht : ∀ i ∈ range n, |t i| ≤ a) :
    |∑ i ∈ range n, t i| ≤ n * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum ht

private theorem mean_bound {t : ℕ → ℝ} (hn : 0 < n) (ht : ∀ i ∈ range n, |t i| ≤ a) :
    |(∑ i ∈ range n, t i) / n| ≤ a := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm a]
  exact sum_bound ht

theorem Bound.avg (hf : Bound f a) (h : ℝ) (hn : 0 < n) :
    Bound (avg h n f) a :=
  fun x => mean_bound hn fun k _ => hf (x + k * h)

theorem Bound.stair (hf : Bound f a) (h : ℝ) (hn : 0 < n) :
    Bound (stair h n f) (n * a) := by
  intro x
  refine mean_bound hn fun k hk => (sum_bound (fun i _ => hf (x+i*h))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk).le) hf.nonneg

theorem Bound.iterate (hf : Bound f a) (h : ℝ) (pos : ∀ i, 0 < N i) (j : ℕ) :
    Bound (F h N f j) a := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ih.avg h (pos j)

structure Jet (p : ℕ → ℝ → ℝ) : Prop where
  D : ∀ l x, HasDerivAt (p l) (p (l+1) x) x
  periodic : ∀ l, Function.Periodic (p l) 1
  centered : ∀ l x, ∫ t in x..x+1, p l t = 0

variable {p : ℕ → ℝ → ℝ}

theorem jet_of_smooth (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hz : ∫ t in (0:ℝ)..1, f t = 0) : Jet (fun l => iteratedDeriv l f) := by
  have hd (l : ℕ) (x : ℝ) :
      HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hf).2 l (ENat.natCast_lt_top l) x).hasDerivAt
  have hper (l : ℕ) : Function.Periodic (iteratedDeriv l f) 1 := by
    intro x
    have he : (fun t => f (t + 1)) = f := funext hp
    have he' := iteratedDeriv_comp_add_const l f 1
    rw [he] at he'
    exact congrFun he'.symm x
  refine ⟨hd, hper, fun l x => ?_⟩
  cases l with
  | zero => rw [iteratedDeriv_zero, hp.intervalIntegral_add_eq x 0, zero_add, hz]
  | succ l =>
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd l t)
      ((hf.continuous_iteratedDeriv (l+1) (by simp)).intervalIntegrable _ _),
      hper l x, sub_self]

theorem Jet.cont (hp : Jet p) (l : ℕ) : Continuous (p l) :=
  continuous_iff_continuousAt.mpr fun x => (hp.D l x).continuousAt

theorem Jet.identify (hp : Jet p) (l : ℕ) : iteratedDeriv l (p 0) = p l := by
  induction l with
  | zero => rw [iteratedDeriv_zero]
  | succ l ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hp.D l x).deriv

theorem Jet.smooth (hp : Jet p) : ContDiff ℝ ∞ (p 0) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro i _
    rw [hp.identify]
    exact hp.cont i
  · intro i _
    rw [hp.identify]
    exact fun x => (hp.D i x).differentiableAt

theorem Jet.shift (hp : Jet p) (z : ℝ) : Jet (fun l x => p l (x+z)) := by
  refine ⟨fun l x => HasDerivAt.comp_add_const x z (hp.D l _), ?_, ?_⟩
  · intro l x
    change p l (x+1+z) = p l (x+z)
    rw [add_right_comm, hp.periodic l (x+z)]
  · intro l x
    rw [intervalIntegral.integral_comp_add_right, add_right_comm x 1 z, hp.centered]

theorem Jet.div (hp : Jet p) (z : ℝ) : Jet (fun l x => p l x / z) := by
  refine ⟨fun l x => (hp.D l x).div_const z, ?_, ?_⟩
  · intro l x
    exact congrArg (· / z) (hp.periodic l x)
  · intro l x
    rw [intervalIntegral.integral_div, hp.centered, zero_div]

theorem Jet.sum (n : ℕ) (q : ℕ → ℕ → ℝ → ℝ) (hq : ∀ i, Jet (q i)) :
    Jet (fun l x => ∑ i ∈ range n, q i l x) := by
  refine ⟨fun l x => HasDerivAt.fun_sum (fun i _ => (hq i).D l x), ?_, ?_⟩
  · intro l x
    exact sum_congr rfl fun i _ => (hq i).periodic l x
  · intro l x
    rw [intervalIntegral.integral_finsetSum (fun i _ => ((hq i).cont l).intervalIntegrable _ _)]
    exact sum_eq_zero fun i _ => (hq i).centered l x

theorem Jet.average (hp : Jet p) (h : ℝ) (n : ℕ) :
    Jet (fun l => avg h n (p l)) :=
  (Jet.sum n (fun i l x => p l (x+i*h)) (fun _ => hp.shift _)).div n

theorem Jet.staircase (hp : Jet p) (h : ℝ) (n : ℕ) :
    Jet (fun l => stair h n (p l)) :=
  (Jet.sum n (fun k l x => ∑ i ∈ range k, p l (x+i*h))
    (fun k => Jet.sum k (fun i l x => p l (x+i*h)) (fun _ => hp.shift _))).div n

theorem Jet.iterate (hp : Jet p) (h : ℝ) (N : ℕ → ℕ) (j : ℕ) :
    Jet (fun l => F h N (p l) j) := by
  induction j with
  | zero => exact hp
  | succ j ih => exact ih.average h (N j)

theorem Jet.inverse (hp : Jet p) (h : ℝ) (N : ℕ → ℕ) (j : ℕ) :
    Jet (fun l => U h N (p l) j) :=
  Jet.sum j (fun i l x => stair h (N i) (F h N (p l) i) (x+h/2))
    (fun i => ((hp.iterate h N i).staircase h (N i)).shift (h/2))

theorem Jet.lip (hp : Jet p) (l : ℕ) (hb : Bound (p (l+1)) b) (x y : ℝ) :
    |p l x - p l y| ≤ b * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := p (l+1)) (fun t _ => (hp.D l t).hasDerivWithinAt)
      (fun t _ => show ‖p (l+1) t‖ ≤ b by rw [Real.norm_eq_abs]; exact hb t)
      (Set.mem_univ y) (Set.mem_univ x)

theorem Jet.grid (hp : Jet p) (l : ℕ) (hb : Bound (p (l+1)) b) (hn : 0 < n) (x : ℝ) :
    |(∑ k ∈ range n, p l (x + (k:ℝ)/n)) / n| ≤ b/n := by
  have hn' : (0 : ℝ) < n := by positivity
  let u (k : ℕ) : ℝ := x + (k:ℝ)/n
  let I (k : ℕ) := ∫ t in u k..u (k+1), p l t
  have hI : ∑ k ∈ range n, I k = 0 := by
    unfold I
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := u)
      (fun _ _ => (hp.cont l).intervalIntegrable _ _)]
    simpa only [u, Nat.cast_zero, zero_div, add_zero, div_self hn'.ne'] using hp.centered l x
  have cell (k : ℕ) : |p l (u k) / n - I k| ≤ b/n * (1/(n:ℝ)) := by
    have width : u (k+1) - u k = 1 / (n : ℝ) := by
      unfold u
      push_cast
      ring
    have inc : u k ≤ u (k+1) := by rw [← sub_nonneg, width]; positivity
    have est : ‖∫ t in u k..u (k+1), p l (u k) - p l t‖ ≤ b/n * |u (k+1) - u k| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le inc] at ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine (hp.lip l hb t (u k)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), div_eq_mul_one_div, ← width]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hb.nonneg
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hp.cont l).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      width, abs_of_pos (by positivity : 0 < 1/(n:ℝ)), Real.norm_eq_abs,
      show (1/(n:ℝ)) * p l (u k) = p l (u k)/n by ring] at est
    exact est
  change |(∑ k ∈ range n, p l (u k)) / n| ≤ _
  rw [Finset.sum_div, ← sub_zero (∑ k ∈ range n, p l (u k) / n), ← hI, ← sum_sub_distrib]
  apply (sum_bound (fun k _ => cell k)).trans
  exact le_of_eq (by field_simp)

theorem Jet.avg_bound (hp : Jet p) (l : ℕ) (hb : Bound (p (l+1)) b)
    {m : ℕ} (hn : 0 < n) (perm : n.Coprime m)
    (herr : |h - 1 - (m:ℝ)/n| ≤ 5/(n:ℝ)^2) :
    Bound (avg h n (p l)) (6/n*b) := by
  have hn' : (0 : ℝ) < n := by positivity
  let r := 1 + (m:ℝ)/n
  intro x
  have grid : |avg r n (p l) x| ≤ b/n := by
    unfold avg r
    rw [PellGrid.sum_rational_grid hn perm (hp.periodic l) x]
    exact hp.grid l hb hn x
  have diff : |avg h n (p l) x - avg r n (p l) x| ≤ b*(5/n) := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    refine mean_bound hn fun k hk => (hp.lip l hb _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hb.nonneg
    rw [show x+k*h-(x+k*r) = (k:ℝ)*(h-1-(m:ℝ)/n) by unfold r; ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)]
    calc
      _ ≤ (n:ℝ)*(5/(n:ℝ)^2) :=
        mul_le_mul (Nat.cast_le.mpr (mem_range.mp hk).le) herr (abs_nonneg _) hn'.le
      _ = _ := by field_simp
  calc
    _ = |avg h n (p l) x - avg r n (p l) x + avg r n (p l) x| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ b*(5/n) + b/n := add_le_add diff grid
    _ = _ := by ring

open PellGrid

variable {J : ℕ} {m : ℕ → ℕ}

theorem Jet.two (hp : Jet p) (G : Grid α J h N m)
    (l : ℕ) (hc : Bound (p (l+2)) c) (j : ℕ) (hj : j+1 ≤ J) :
    Bound (F h N (p l) (j+2)) (36 / ((N (j+1):ℝ)*N j) * c) := by
  have prev := (hp.iterate h N j).avg_bound (l+1) (hc.iterate h G.pos j)
    (G.pos j) (G.coprime j) (G.error j (by omega))
  have last := (hp.iterate h N (j+1)).avg_bound l prev
    (G.pos (j+1)) (G.coprime (j+1)) (G.error (j+1) hj)
  rw [show 36 / ((N (j+1):ℝ)*N j) * c =
    6 / (N (j+1):ℝ) * (6 / (N j:ℝ) * c) by ring]
  exact last

private theorem final_factor (G : Grid α (J+1) h N m) (ha : 0 < α) :
    36 / ((N (J+1):ℝ)*N J) ≤ 17496 / α := by
  have h₀ : (0:ℝ) < N J := by exact_mod_cast G.pos J
  have h₁ : (0:ℝ) < N (J+1) := by exact_mod_cast G.pos (J+1)
  have hs : (N (J+1):ℝ) ≤ 6 * N J := by exact_mod_cast G.step J
  have he := pow_le_pow_left₀ (by positivity) G.last.le 2
  rw [div_pow, Real.sq_sqrt ha.le] at he
  rw [div_le_div_iff₀ (by positivity) ha]
  linarith only [he, mul_le_mul_of_nonneg_left hs h₁.le]

theorem Jet.remainder (hp : Jet p) (G : Grid α J h N m) (ha : 0 < α) (hJ : 1 ≤ J)
    (l : ℕ) (hc : Bound (p (l+2)) c) :
    Bound (F h N (p l) (J+1)) (17496 / α * c) := by
  cases J with
  | zero => omega
  | succ j =>
    intro x
    exact (hp.two G l hc j le_rfl x).trans
      (mul_le_mul_of_nonneg_right (final_factor G ha) hc.nonneg)

private theorem cost (G : Grid α J h N m) (j : ℕ) :
    (N (j+2):ℝ) * (36 / ((N (j+1):ℝ)*N j)) + 324 / (N (j+1):ℝ) ≤
      324 / (N j:ℝ) := by
  have h₀ : (0:ℝ) < N j := by exact_mod_cast G.pos j
  have h₁ : (0:ℝ) < N (j+1) := by exact_mod_cast G.pos (j+1)
  have hs : (N (j+2):ℝ) ≤ 6 * N (j+1) := by exact_mod_cast G.step (j+1)
  have hg : (3:ℝ)*N j ≤ N (j+1) := by exact_mod_cast G.grow j
  field_simp
  linarith only [hs,hg]

theorem Jet.inverse_reserve (hp : Jet p) (G : Grid α J h N m)
    (l : ℕ) (ha : Bound (p l) a) (hc : Bound (p (l+2)) c)
    (j : ℕ) (hj : j+1 ≤ J) (x : ℝ) :
    |U h N (p l) (j+2) x| ≤ 21*a + (162 - 324/(N j:ℝ))*c := by
  induction j with
  | zero =>
    have h₀ : (2:ℝ) ≤ N 0 := by exact_mod_cast G.first
    have hs : (N 0 : ℝ) + N 1 ≤ 21 := by exact_mod_cast G.first_two
    have hr : 324 / (N 0 : ℝ) ≤ 162 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    simp only [U, sum_range_succ, sum_range_zero, zero_add]
    refine (abs_add_le _ _).trans ((add_le_add
      ((ha.stair h (G.pos 0)) (x+h/2))
      (((ha.iterate h G.pos 1).stair h (G.pos 1)) (x+h/2))).trans ?_)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hs ha.nonneg).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) hc.nonneg))
  | succ j ih =>
    have low := ih (by omega)
    have high := ((hp.two G l hc j (by omega)).stair h (G.pos (j+2))) (x+h/2)
    unfold U at low ⊢
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans ((add_le_add low high).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (cost G j) hc.nonneg]

theorem Jet.inverse_bound (hp : Jet p) (G : Grid α J h N m) (hJ : 1 ≤ J)
    (l : ℕ) (ha : Bound (p l) a) (hc : Bound (p (l+2)) c) :
    Bound (U h N (p l) (J+1)) (21*a + 162*c) := by
  cases J with
  | zero => omega
  | succ j =>
    intro x
    refine (hp.inverse_reserve G l ha hc j le_rfl x).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) hc.nonneg)

variable {d s : ℝ} {M : ℕ → ℕ}

def combined (d s : ℝ) (N M : ℕ → ℕ) (j : ℕ) (f : ℝ → ℝ) :=
  U d N (U s M f j) j

def residual (d s : ℝ) (N M : ℕ → ℕ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - delta s (delta d (combined d s N M j f)) x

theorem F_delta (d s : ℝ) (N : ℕ → ℕ) (j : ℕ) (f : ℝ → ℝ) :
    delta s (F d N f j) = F d N (delta s f) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [F, ← ih]
    funext x
    simp only [delta, avg, ← sub_div, ← sum_sub_distrib]
    refine congrArg (· / (N j:ℝ)) (sum_congr rfl fun i _ => ?_)
    rw [show x - s/2 + i*d = x + i*d - s/2 by ring, add_right_comm x (s/2)]

theorem F_sub (h : ℝ) (N : ℕ → ℕ) (j : ℕ) (f g : ℝ → ℝ) :
    F h N (fun x => f x - g x) j = fun x => F h N f j x - F h N g j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    simp only [F, ih, avg, sum_sub_distrib, sub_div]

theorem residual_eq (posN : ∀ i, 0 < N i) (posM : ∀ i, 0 < M i)
    (d s : ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    residual d s N M j f x =
      F s M f j x + F d N f j x - F d N (F s M f j) j x := by
  have inner : delta s (U s M f j) = fun t => f t - F s M f j t :=
    funext (telescopes posM s f j)
  have outer : delta d (combined d s N M j f) =
      fun t => U s M f j t - F d N (U s M f j) j t :=
    funext (telescopes posN d (U s M f j) j)
  have split (u v : ℝ → ℝ) :
      delta s (fun t => u t - v t) x = delta s u x - delta s v x := by
    unfold delta
    ring
  unfold residual
  rw [outer, split, F_delta, inner, F_sub]
  ring

theorem Jet.sub {q : ℕ → ℝ → ℝ} (hp : Jet p) (hq : Jet q) :
    Jet (fun l x => p l x - q l x) := by
  refine ⟨fun l x => (hp.D l x).sub (hq.D l x), ?_, ?_⟩
  · intro l x
    exact congrArg₂ (· - ·) (hp.periodic l x) (hq.periodic l x)
  · intro l x
    rw [intervalIntegral.integral_sub ((hp.cont l).intervalIntegrable _ _)
      ((hq.cont l).intervalIntegrable _ _), hp.centered, hq.centered, sub_zero]

theorem Jet.difference (hp : Jet p) (h : ℝ) : Jet (fun l => delta h (p l)) := by
  change Jet (fun l x => p l (x-h/2) - p l (x+h/2))
  simpa only [sub_eq_add_neg] using (hp.shift (-(h/2))).sub (hp.shift (h/2))

theorem Jet.paired (hp : Jet p) (d s : ℝ) (N M : ℕ → ℕ) (j : ℕ) :
    Jet (fun l => combined d s N M j (p l)) :=
  (hp.inverse s M j).inverse d N j

theorem Jet.residuals (hp : Jet p) (d s : ℝ) (N M : ℕ → ℕ) (j : ℕ) :
    Jet (fun l => residual d s N M j (p l)) :=
  hp.sub (((hp.paired d s N M j).difference d).difference s)

structure PairBounds (α d s : ℝ) (N M : ℕ → ℕ) (j : ℕ) : Prop where
  size : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Function.Periodic f 1 →
    (∫ t in (0:ℝ)..1, f t) = 0 → ∀ (l : ℕ) {a b c : ℝ},
    Bound (iteratedDeriv l f) a → Bound (iteratedDeriv (l+2) f) b →
    Bound (iteratedDeriv (l+4) f) c →
    Bound (iteratedDeriv l (combined d s N M j f)) (21^2*a + 2*21*162*b + 162^2*c)
  error : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Function.Periodic f 1 →
    (∫ t in (0:ℝ)..1, f t) = 0 → ∀ (l : ℕ) {b : ℝ},
    Bound (iteratedDeriv (l+2) f) b →
    Bound (iteratedDeriv l (residual d s N M j f)) (52488/α*b)

theorem pair_bounds (Gd : Grid α J d N M) (Gs : Grid α J s M N)
    (hα : 0 < α) (hJ : 1 ≤ J) : PairBounds α d s N M (J+1) := by
  constructor
  · intro f hf hp hz l a b c ha hb hc
    have jet := jet_of_smooth hf hp hz
    have hid := (jet.paired d s N M (J+1)).identify l
    simp only [iteratedDeriv_zero] at hid
    rw [hid, show 21^2*a + 2*21*162*b + 162^2*c =
        21*(21*a + 162*b) + 162*(21*b + 162*c) by ring]
    exact (jet.inverse s M (J+1)).inverse_bound Gd hJ l
      (jet.inverse_bound Gs hJ l ha hb) (jet.inverse_bound Gs hJ (l+2) hb hc)
  · intro f hf hp hz l b hb
    have jet := jet_of_smooth hf hp hz
    have hid := (jet.residuals d s N M (J+1)).identify l
    simp only [iteratedDeriv_zero] at hid
    have hs := jet.remainder Gs hα hJ l hb
    have hd := jet.remainder Gd hα hJ l hb
    intro x
    rw [hid, residual_eq Gd.pos Gs.pos]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    exact (add_le_add (add_le_add (hs x) (hd x)) (hs.iterate d Gd.pos (J+1) x)).trans
      (le_of_eq (by ring))

theorem simultaneous (B : Base) (hB : 289 ≤ B.α) :
    ∃ j : ℕ, 2 ≤ j ∧ PairBounds B.α (1+B.q) ((1+B.q)/B.q) P Q j := by
  obtain ⟨J, hJ, Gd, Gs⟩ := grids B hB
  exact ⟨J+1, by omega, pair_bounds Gd Gs B.alpha_pos hJ⟩

def symm (f : ℝ → ℝ) (x : ℝ) := (f x + f (-x)) / 2

theorem symm_bound (hf : ContDiff ℝ ∞ f) (l : ℕ) (hb : Bound (iteratedDeriv l f) b) :
    Bound (iteratedDeriv l (symm f)) b := by
  have hn : ContDiff ℝ ∞ (fun x => f (-x)) := hf.comp contDiff_id.neg
  intro x
  change |iteratedDeriv l (fun y => (f y + f (-y))/2) x| ≤ b
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_add (hf.contDiffAt.of_le (by simp))
    (hn.contDiffAt.of_le (by simp)), iteratedDeriv_comp_neg, smul_eq_mul, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith only [hb x, hb (-x)]

theorem PairBounds.even_error (H : PairBounds α d s N M J)
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hz : ∫ t in (0:ℝ)..1, f t = 0) (he : ∀ x, f (-x) = f x)
    (l : ℕ) (hb : Bound (iteratedDeriv (l+2) f) b) :
    Bound (iteratedDeriv l (fun x => f x - symm (delta s (delta d
      (combined d s N M J f))) x)) (52488/α*b) := by
  have es : (fun x => f x - symm (delta s (delta d (combined d s N M J f))) x) =
      symm (residual d s N M J f) := by
    funext x
    unfold symm residual
    rw [he]
    ring
  rw [es]
  have hs := ((jet_of_smooth hf hp hz).residuals d s N M J).smooth
  simp only [iteratedDeriv_zero] at hs
  exact symm_bound hs l (H.error hf hp hz l hb)

end
end P61.Base.Seed.Average
