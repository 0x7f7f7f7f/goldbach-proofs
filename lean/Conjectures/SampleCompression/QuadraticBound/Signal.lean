import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section

namespace SampleCompression.Signal

universe u v w

open scoped BigOperators Classical

variable {U : Type u} {K : Type v} {X : Type w}

def ratio (p e : ℝ) : ℝ := e / p^2

theorem ratio_zero {p e : ℝ} (hp : p = 0) (he : 0 ≤ e) (hle : e ≤ p^2) :
    e = 0 ∧ ratio p e = 0 := by
  subst p
  simp only [zero_pow (by decide : 2 ≠ 0)] at hle
  exact ⟨le_antisymm hle he, by simp [ratio]⟩

theorem single_mark {p e : ℝ} (he : 0 ≤ e) (hle : e ≤ p^2) :
    p * ratio p e ≤ Real.sqrt e := by
  have r1 : ratio p e ≤ 1 := div_le_one_of_le₀ hle (sq_nonneg p)
  have id : p^2 * ratio p e = e := by
    by_cases h : p = 0
    · rw [(ratio_zero h he hle).1]
      simp [ratio]
    · exact mul_div_cancel₀ e (pow_ne_zero 2 h)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, pow_two (ratio p e), ← mul_assoc, id]
  simpa using mul_le_mul_of_nonneg_left r1 he

private theorem weighted_sqrt {I : Type*} [Fintype I] (w e : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) :
    (∑ i, w i * Real.sqrt (e i)) ≤ Real.sqrt ((∑ i, w i) * ∑ i, w i * e i) := by
  apply Real.le_sqrt_of_sq_le
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (he i)) ?_
  intro i _
  rw [mul_pow, Real.sq_sqrt (he i), pow_two, mul_assoc]

section Arrays

variable [Fintype U] [Fintype K]

def meanBad (μ : U → ℝ) (p q : U → K → ℝ) : ℝ :=
  ∑ u, μ u * ∑ k, p u k * q u k

def overHalf (μ : U → ℝ) (p q : U → K → ℝ) : ℝ :=
  ∑ u, μ u * ∑ k, if 1/2 < q u k then p u k else 0

theorem markov_half (μ : U → ℝ) (p q : U → K → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (hp : ∀ u k, 0 ≤ p u k)
    (hq : ∀ u k, 0 ≤ q u k) :
    overHalf μ p q ≤ 2 * meanBad μ p q := by
  unfold overHalf meanBad
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [mul_left_comm, Finset.mul_sum _ _ (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (hμ u)
  split
  · rename_i hk
    have h : 1 ≤ 2 * q u k := by linarith
    have mp := mul_le_mul_of_nonneg_left h (hp u k)
    linarith
  · exact mul_nonneg (by norm_num) (mul_nonneg (hp u k) (hq u k))

theorem averaged_sqrt (μ : U → ℝ) (e : U → K → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (norm : ∑ u, μ u = 1)
    (he : ∀ u k, 0 ≤ e u k) :
    (∑ u, μ u * ∑ k, Real.sqrt (e u k)) ≤
      Real.sqrt ((Fintype.card K : ℝ) * ∑ u, μ u * ∑ k, e u k) := by
  have cs := weighted_sqrt (I := U × K) (fun z => μ z.1)
    (fun z => e z.1 z.2) (fun z => hμ z.1) (fun z => he z.1 z.2)
  simp only [Fintype.sum_prod_type] at cs
  have count : (∑ u, ∑ _ : K, μ u) = (Fintype.card K : ℝ) := by
    rw [Finset.sum_comm]
    simp [norm]
  rw [count] at cs
  simpa only [Finset.mul_sum] using cs

theorem conditioning_bound (μ : U → ℝ) (p e : U → K → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (norm : ∑ u, μ u = 1)
    (he : ∀ u k, 0 ≤ e u k) (hle : ∀ u k, e u k ≤ (p u k)^2) :
    meanBad μ p (fun u k => ratio (p u k) (e u k)) ≤
      Real.sqrt ((Fintype.card K : ℝ) * ∑ u, μ u * ∑ k, e u k) := by
  refine le_trans ?_ (averaged_sqrt μ e hμ norm he)
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => single_mark (he u k) (hle u k)) (hμ u)

end Arrays

section FinitePaths

variable [Fintype X]

structure Fiber (K : Type v) (X : Type w) [Fintype X] where
  path : X → ℝ
  nonneg : ∀ x, 0 ≤ path x
  normalized : ∑ x, path x = 1
  mark : X → Option K
  bad : X → X → Bool

def pairMass (q : X → ℝ) (event : X → X → Bool) : ℝ :=
  ∑ x, ∑ y, if event x y then q x * q y else 0

theorem pair_nonneg (q : X → ℝ) (event : X → X → Bool)
    (hq : ∀ x, 0 ≤ q x) : 0 ≤ pairMass q event := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hq x) (hq y)
  · exact le_rfl

theorem pair_total (q : X → ℝ) (event : X → X → Bool) :
    pairMass q event + pairMass q (fun x y => !(event x y)) = (∑ x, q x)^2 := by
  unfold pairMass
  rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases he : event x y <;> simp [he]

theorem pair_le (q : X → ℝ) (event : X → X → Bool)
    (hq : ∀ x, 0 ≤ q x) : pairMass q event ≤ (∑ x, q x)^2 := by
  rw [← pair_total q event]
  exact le_add_of_nonneg_right (pair_nonneg _ _ hq)

theorem pair_normalize (q : X → ℝ) (event : X → X → Bool) (z : ℝ) :
    pairMass (fun x => q x / z) event = ratio z (pairMass q event) := by
  unfold ratio pairMass
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  split
  · rw [div_mul_div_comm, pow_two, div_eq_mul_inv]
  · exact (zero_mul _).symm

namespace Fiber

variable (D : Fiber K X)

def block (k : K) (x : X) : ℝ :=
  if D.mark x = some k then D.path x else 0

def p (k : K) : ℝ := ∑ x, D.block k x

def e (k : K) : ℝ := pairMass (D.block k) D.bad

def posterior (k : K) (x : X) : ℝ := D.block k x / D.p k

def conditionalBad (k : K) : ℝ := pairMass (D.posterior k) D.bad

def originalBad : ℝ := pairMass D.path D.bad

theorem block_nonneg (k : K) (x : X) : 0 ≤ D.block k x := by
  unfold block
  split
  · exact D.nonneg x
  · exact le_rfl

theorem p_nonneg (k : K) : 0 ≤ D.p k :=
  Finset.sum_nonneg fun x _ => D.block_nonneg k x

theorem e_nonneg (k : K) : 0 ≤ D.e k :=
  pair_nonneg _ _ (D.block_nonneg k)

theorem e_le_sq (k : K) : D.e k ≤ D.p k ^ 2 :=
  pair_le _ _ (D.block_nonneg k)

theorem posterior_nonneg (k : K) (x : X) : 0 ≤ D.posterior k x :=
  div_nonneg (D.block_nonneg k x) (D.p_nonneg k)

theorem posterior_sum (k : K) (hp : 0 < D.p k) : ∑ x, D.posterior k x = 1 := by
  simp only [posterior, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hp.ne'

theorem conditionalBad_eq (k : K) :
    D.conditionalBad k = ratio (D.p k) (D.e k) :=
  pair_normalize (D.block k) D.bad (D.p k)

theorem null_mark (k : K) (hp : D.p k = 0) :
    D.e k = 0 ∧ (∀ x, D.posterior k x = 0) ∧ D.conditionalBad k = 0 := by
  have h := ratio_zero hp (D.e_nonneg k) (D.e_le_sq k)
  exact ⟨h.1, fun x => by simp [posterior, hp], (D.conditionalBad_eq k).trans h.2⟩

theorem conditionalBad_nonneg (k : K) : 0 ≤ D.conditionalBad k :=
  pair_nonneg _ _ (D.posterior_nonneg k)

theorem conditionalBad_le_one (k : K) : D.conditionalBad k ≤ 1 := by
  rw [D.conditionalBad_eq]
  exact div_le_one_of_le₀ (D.e_le_sq k) (sq_nonneg _)

theorem good_pair_probability (k : K) (hp : 0 < D.p k)
    (goodSignal : ¬ 1/2 < D.conditionalBad k) :
    1/2 ≤ pairMass (D.posterior k) (fun x y => !(D.bad x y)) := by
  have h := pair_total (D.posterior k) D.bad
  rw [D.posterior_sum k hp, one_pow] at h
  change ¬ 1/2 < pairMass (D.posterior k) D.bad at goodSignal
  linarith

theorem quarter_bound (k : K) (hp : 0 < D.p k)
    (goodSignal : ¬ 1/2 < D.conditionalBad k)
    (score : X → X → ℝ) {a M : ℝ} (ha : 0 ≤ a)
    (nonneg : ∀ x y, 0 ≤ score x y)
    (comparison : ∀ x y, 0 < D.posterior k x → 0 < D.posterior k y →
      D.bad x y = false → a ≤ score x y + score y x)
    (upper : ∀ x, 0 < D.posterior k x →
      (∑ y, D.posterior k y * score x y) ≤ M) :
    a / 4 ≤ M := by
  let q := D.posterior k
  have hq (x : X) : 0 ≤ q x := D.posterior_nonneg k x
  have norm : ∑ x, q x = 1 := D.posterior_sum k hp
  let J := ∑ x, ∑ y, q x * q y * score x y
  have symmetric : (∑ x, ∑ y, q x * q y * score y x) = J := by
    rw [Finset.sum_comm]
    unfold J
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_comm (q y) (q x)]
  have lower : a * pairMass q (fun x y => !(D.bad x y)) ≤ J + J := by
    calc
      _ ≤ (∑ x, ∑ y, q x * q y * score x y) +
          (∑ x, ∑ y, q x * q y * score y x) := by
        unfold pairMass
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_add]
        have weight := mul_nonneg (hq x) (hq y)
        rcases (hq x).eq_or_lt with hx | hx
        · simp [← hx]
        rcases (hq y).eq_or_lt with hy | hy
        · simp [← hy]
        cases h : D.bad x y with
        | false =>
          simp only [h, Bool.not_false, if_true]
          rw [mul_comm a]
          exact mul_le_mul_of_nonneg_left (comparison x y hx hy h) weight
        | true =>
          simp only [h, Bool.not_true, Bool.false_eq_true, if_false, mul_zero]
          exact mul_nonneg weight (add_nonneg (nonneg x y) (nonneg y x))
      _ = J + J := by rw [symmetric]
  have higher : J ≤ M := by
    calc
      _ ≤ ∑ x, q x * M := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases (hq x).eq_or_lt with hx | hx
        · simp [← hx]
        simpa only [Finset.mul_sum, mul_assoc, q] using
          mul_le_mul_of_nonneg_left (upper x hx) (hq x)
      _ = M := by rw [← Finset.sum_mul, norm, one_mul]
  have half : a * (1/2) ≤ J + J :=
    le_trans (mul_le_mul_of_nonneg_left (D.good_pair_probability k hp goodSignal) ha) lower
  linarith

variable [Fintype K]

theorem marked_mass : ∑ k, D.p k ≤ 1 := by
  unfold p
  rw [Finset.sum_comm, ← D.normalized]
  refine Finset.sum_le_sum fun x _ => ?_
  cases h : D.mark x with
  | none => simpa [block, h] using D.nonneg x
  | some k => simp [block, h]

theorem same_mark_le : ∑ k, D.e k ≤ D.originalBad := by
  unfold e originalBad pairMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases bad : D.bad x y = true
  · simp only [bad, if_true]
    cases h : D.mark x with
    | none => simpa [block, h] using mul_nonneg (D.nonneg x) (D.nonneg y)
    | some k =>
      have hx (j : K) :
          D.block j x * D.block j y =
            if k = j then D.path x * D.block j y else 0 := by
        simp only [block, h, Option.some.injEq]
        split <;> simp_all
      simp only [hx, Fintype.sum_ite_eq]
      apply mul_le_mul_of_nonneg_left _ (D.nonneg x)
      unfold block
      split
      · exact le_rfl
      · exact D.nonneg y
  · simp [bad]

end Fiber

variable [Fintype U] [Fintype K]

def originalFailure (μ : U → ℝ) (D : U → Fiber K X) : ℝ :=
  ∑ u, μ u * (D u).originalBad

theorem paired_mean (μ : U → ℝ) (D : U → Fiber K X)
    (hμ : ∀ u, 0 ≤ μ u) (norm : ∑ u, μ u = 1) :
    meanBad μ (fun u => (D u).p) (fun u => (D u).conditionalBad) ≤
      Real.sqrt ((Fintype.card K : ℝ) * originalFailure μ D) := by
  have ratio_eq : (fun u => (D u).conditionalBad) =
      (fun u k => ratio ((D u).p k) ((D u).e k)) := by
    funext u k
    exact (D u).conditionalBad_eq k
  rw [ratio_eq]
  refine le_trans (conditioning_bound μ (fun u => (D u).p) (fun u => (D u).e)
    hμ norm (fun u => (D u).e_nonneg) (fun u => (D u).e_le_sq)) ?_
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (D u).same_mark_le (hμ u)

theorem paired_over_half (μ : U → ℝ) (D : U → Fiber K X)
    (hμ : ∀ u, 0 ≤ μ u) (norm : ∑ u, μ u = 1) :
    overHalf μ (fun u => (D u).p) (fun u => (D u).conditionalBad) ≤
      2 * Real.sqrt ((Fintype.card K : ℝ) * originalFailure μ D) := by
  refine le_trans (markov_half μ _ _ hμ (fun u => (D u).p_nonneg)
    (fun u => (D u).conditionalBad_nonneg)) ?_
  exact mul_le_mul_of_nonneg_left (paired_mean μ D hμ norm) (by norm_num)

end FinitePaths

end SampleCompression.Signal

end
