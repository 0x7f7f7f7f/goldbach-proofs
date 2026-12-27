import Conjectures.SampleCompression.QuadraticBound.FinishScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Finish

open Finset Real RecordCount History
open scoped Classical

namespace Conditional

variable {I J X : Type*} [Fintype I] [Fintype J]

def mass (p : I → ℝ) (f : I → J) (j : J) :=
  ∑ i with f i = j, p i

def given (p : I → ℝ) (f : I → J) (j : J) (i : I) :=
  if f i = j then p i / mass p f j else 0

omit [Fintype J] in
private lemma recover {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (f : I → J) (j : J)
    (a : I → ℝ) :
    mass p f j * (∑ i, given p f j i * a i) = ∑ i with f i = j, p i * a i := by
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold given
  split
  · rename_i hi
    have le : p i ≤ mass p f j :=
      single_le_sum (f := p) (fun u _ => hp u) (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rcases (hp i).eq_or_lt with he | hpos
    · rw [← he, zero_div, zero_mul, mul_zero]
    · rw [← mul_assoc,mul_div_cancel₀ _ (hpos.trans_le le).ne']
  · rw [zero_mul,mul_zero]

theorem mix {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (f : I → J) (a b : I → ℝ)
    (local_bound : ∀ j, 0 < mass p f j →
      (∑ i, given p f j i * a i) ≤ ∑ i, given p f j i * b i) :
    (∑ i, p i * a i) ≤ ∑ i, p i * b i := by
  rw [← sum_fiberwise univ f (fun i => p i * a i),
      ← sum_fiberwise univ f (fun i => p i * b i)]
  refine sum_le_sum fun j _ => ?_
  rw [← recover hp f j a, ← recover hp f j b]
  have nonneg : 0 ≤ mass p f j := sum_nonneg fun i _ => hp i
  rcases nonneg.eq_or_lt with he | hpos
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (local_bound j hpos) hpos.le

theorem merge {p : I → ℝ} {D D' : I → X → ℝ} {v v' : I → ℝ} {γ : ℝ}
    (before : Bound p D v γ) (f : I → J)
    (same : ∀ i k, f i = f k → D i = D k ∧ v i = v k)
    (step : ∀ j, 0 < mass p f j →
      Bound (given p f j) (fun i x => D' i x - D i x) (fun i => v' i - v i) γ) :
    Bound p D' v' γ := by
  refine ⟨before.nonneg, before.prob, fun x => ?_⟩
  apply le_trans _ (before.mgf x)
  apply mix before.nonneg f
  intro j hj
  obtain ⟨k,hk⟩ : ∃ k, f k = j := by
    by_contra! h
    simp [mass,h] at hj
  let c := exp (γ * D k x - γ^2 * v k)
  let u (i : I) := exp (γ*(D' i x - D i x) - γ^2*(v' i - v i))
  have old (i : I) : given p f j i * exp (γ*D i x - γ^2*v i) = given p f j i * c := by
    by_cases h : f i = j
    · obtain ⟨a,b⟩ := same i k (h.trans hk.symm)
      rw [a,b]
    · simp [given,h]
  have new (i : I) : given p f j i * exp (γ*D' i x - γ^2*v' i) =
      given p f j i * u i * c := by
    have hz : γ*D' i x - γ^2*v' i =
        γ*(D' i x-D i x) - γ^2*(v' i-v i) + (γ*D i x - γ^2*v i) := by ring
    rw [hz, exp_add, mul_left_comm, old, ← mul_assoc, mul_comm _ (given p f j i)]
  have hs := step j hj
  simp only [new, old, ← sum_mul, hs.prob, one_mul]
  exact mul_le_of_le_one_left (exp_pos _).le (hs.mgf x)

end Conditional

open Conditional

def past {A B : Type*} {n : ℕ} (w : Word A B n) (j : Fin n) : Word A B n :=
  fun k => if k < j then w k else none

variable {I A B X : Type*} [Fintype I]
  {d : ℕ} {C L t m N : ℝ}

structure Steps (I A B X : Type*) [Fintype I] (d : ℕ) (C L t m N : ℝ) where
  p : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  record : I → Word A B (d^3)
  distinct : Function.Injective record
  path : ∀ i, Account C d L (t^290) (t^880) m (record i)
  failed : I → Fin (d^3) → Bool
  potential : I → ℕ → ℝ
  score : ℕ → I → X → ℝ
  start : ∀ i x, score 0 i x = 0
  same : ∀ j i k, past (record i) j = past (record k) j →
    score j.val i = score j.val k ∧
    (path i).clock j.val - (path i).clock 0 = (path k).clock j.val - (path k).clock 0
  compare : ∀ j : Fin (d^3), let f := fun i => past (record i) j;
    ∀ w, 0 < mass p f w →
      Bound (given p f w) (fun i x => score (j.val+1) i x - score j.val i x)
        (fun i => variance C d L m / 2 * ((path i).clock (j.val+1) - (path i).clock j.val))
        (gamma d L) ∧
      (∑ i, (given p f w) i * (potential i j.val - potential i (j.val+1))) ≤
        (∑ i, (given p f w) i * (used (record i j) * fee C d L t N)) ∧
      (∑ i, if failed i j then (given p f w) i else 0) ≤ 1/(d:ℝ)^6

namespace Steps
variable (s : Steps I A B X d C L t m N)

def charge (j : ℕ) (i : I) :=
  variance C d L m / 2 * ((s.path i).clock j - (s.path i).clock 0)

variable [Fintype A] [Fintype B]

theorem cumulative (j : ℕ) (hj : j ≤ d^3) :
    Bound s.p (s.score j) (s.charge j) (gamma d L) := by
  induction j with
  | zero =>
    refine ⟨s.nonneg,s.total,fun x => ?_⟩
    simp [charge,s.start,s.total]
  | succ j ih =>
    let u : Fin (d^3) := ⟨j,hj⟩
    apply merge (ih (Nat.le_of_succ_le hj)) (fun i => past (s.record i) u)
    · intro i k same
      obtain ⟨a,b⟩ := s.same u i k same
      exact ⟨a,congrArg (variance C d L m / 2 * ·) b⟩
    intro w hw
    have hq := (s.compare u w hw).1
    have e (i : I) : s.charge (j+1) i - s.charge j i =
        variance C d L m / 2 * ((s.path i).clock (u.val+1) - (s.path i).clock u.val) := by
      simp only [charge,u]
      ring
    simp only [e]
    exact hq

theorem per_slot (j : Fin (d^3)) :
    (∑ i, s.p i * (s.potential i j.val - s.potential i (j.val+1))) ≤
      ∑ i, s.p i * (used (s.record i j) * fee C d L t N) :=
  mix s.nonneg (fun i => past (s.record i) j) _ _ (fun w hw => (s.compare j w hw).2.1)

theorem failure (j : Fin (d^3)) :
    (∑ i, if s.failed i j then s.p i else 0) ≤ 1/(d:ℝ)^6 := by
  have aux (w : Word A B (d^3)) (hw : 0 < mass s.p (fun i => past (s.record i) j) w) :
      let q := given s.p (fun i => past (s.record i) j) w
      (∑ i, q i * (if s.failed i j then 1 else 0)) ≤
        ∑ i, q i * (1/(d:ℝ)^6) := by
    obtain ⟨hb,_,hf⟩ := s.compare j w hw
    simp only [mul_ite,mul_one,mul_zero,← sum_mul,hb.prob,one_mul]
    exact hf
  have z := mix s.nonneg (fun i => past (s.record i) j)
    (fun i => if s.failed i j then 1 else 0) (fun _ => 1/(d:ℝ)^6) aux
  simpa only [mul_ite,mul_one,mul_zero,← sum_mul,s.total,one_mul] using z

variable {R : ℝ}

omit [Fintype A] [Fintype B] in
theorem budget (h : Scale C d L t R m N) (i : I) :
    s.charge (d^3) i ≤ variance C d L m := by
  have hc := h.cp
  have hl := h.lp
  have hp : 0 ≤ variance C d L m := by unfold variance; positivity
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left (s.path i).time hp]

end Steps

def assemble {I X : Type*} [Fintype I] {d N : ℕ} {C L t R m n b H : ℝ}
    (h : Scale C d L t R m N)
    (s : Steps I (Common d N) (Skeleton d N (windows t (tick d N))) X d C L t m N)
    (survive : I → ℕ)
    (tail : (∑ i, if (∀ j, s.failed i j = false) ∧ b < (survive i : ℝ) then s.p i else 0)
      ≤ 1/(d:ℝ)^3)
    (initial : ∀ i, H - C*d*log (exp 1*(N/b)) ≤ s.potential i 0)
    (upper : ∀ i, s.potential i (d^3) ≤ C*d*L)
    (entropy : 0 ≤ H ∧ H ≤ C*d*L) (input : n ≤ C*(d:ℝ)^2*R)
    (positive : 0 < b) (share : N*m ≤ b*n) :
    Experiment I (Common d N) (Skeleton d N (windows t (tick d N))) X d C L t R m N n b H
      (s.score (d^3)) where
  p := s.p
  v := s.charge (d^3)
  mgf := s.cumulative _ le_rfl
  budget := s.budget h
  common := h.common_alphabet
  extra := h.skeleton_alphabet h.count_windows
  record := s.record
  distinct := s.distinct
  path := s.path
  failed := s.failed
  survive := survive
  failure := s.failure
  survival := tail
  potential := s.potential
  initial := initial
  drift := s.per_slot
  upper := upper
  entropy := entropy
  input := input
  positive := positive
  share := share

end SampleCompression.Finish
end
