import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedMoments27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockSplit

open Finset MeasureTheory Real

namespace P61.Base.SeedDecay
noncomputable section

open Seed

variable {B : Base} {v : ℝ → ℝ} {T D H : ℝ} {L : ℕ} {i : ℕ × ℤ}

private abbrev law (B : Base) (v : ℝ → ℝ) := B.alternating v (kernel B v) 0

private theorem coeff_identity (p : Prepared B v) (L : ℕ) (i : ℕ × ℤ) :
    B.blockCoeff v (kernel B v) 0 L i =
      ∫ x, (v x : ℂ) * (law B v).tail L x (B.mu i) * e (B.lam i * x) := by
  have h := p.initial
  have c := (SmallBlocks.zero h.δpos h.κpos).correction B h.δpos h.κpos
  rw [blockCoeff, BlockKernel.coeff_eq_integral_tail (h.regular c) (h.deletes c) (h.controlled c)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul]
  change (v x : ℂ) * _ = _
  ring

private theorem tail_bound (p : Prepared B v) (hT : 0 < T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (L : ℕ) (μ : ℝ) :
    gevrey H (fun x => (law B v).tail L x μ - 1) (4*π*T * |μ|) := by
  have h := p.initial
  have c := (SmallBlocks.zero h.δpos h.κpos).correction B h.δpos h.κpos
  have s := gevrey.productBounds B (hp false).pos
  apply (h.deletes c).bound_tail s.toSumBounds hT _ hr
  intro w
  simp only [F_zero_correction B v (kernel B v) 0]
  induction w with
  | nil => simpa only [BlockKernel.path, Complex.ofReal_one, List.length_nil, pow_zero] using s.one
  | cons a w ih =>
    rw [List.length_cons, pow_succ']
    simp only [BlockKernel.path, Complex.ofReal_mul]
    exact s.mul (hp a) (s.step ih a)

private theorem pair_bound (hv : gevrey H (fun x => (v x : ℂ)) T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T) (a b : Bool) :
    gevrey H (fun x => (pair B v a b x : ℂ)) (T^3) := by
  have s := gevrey.productBounds B hv.pos
  simp only [pair, Complex.ofReal_mul, show T^3 = T*T*T by ring]
  exact (hv.mul (hp a)).mul (s.step (hp b) a)

private def remPhase (B : Base) (v : ℝ → ℝ) (L : ℕ) (μ : ℝ)
    (a b : Bool) (x : ℝ) : ℂ :=
  (law B v).tail L (B.advance b (B.advance a x)) (μ * B.α⁻¹^2) *
      e (μ * (-B.α⁻¹^2 * bit b)) - 1

private theorem phase_bound (p : Prepared B v) (hT : 0 < T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (L : ℕ) (μ : ℝ) (a b : Bool) :
    gevrey H (remPhase B v L μ a b) ((4*π*T+2*π) * |μ| * B.α⁻¹^2) := by
  have s := gevrey.productBounds B (hp false).pos
  let u := e (μ * (-B.α⁻¹^2 * bit b))
  have hu : ‖u - 1‖ ≤ 2*π * |μ| * B.α⁻¹^2 := by
    have he := e_mul_lipschitz μ (-B.α⁻¹^2 * bit b) 0
    rw [mul_zero, show e 0 = 1 by simp [e], sub_zero, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg B.α⁻¹)] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_of_le_one_right (sq_nonneg _) (by cases b <;> norm_num [bit])
  have ht := tail_bound p hT hp hr L (μ*B.α⁻¹^2)
  have hg := (s.toSumBounds.scale (s.step (s.step ht b) a) u).add (gevrey.const ht.pos (u-1))
  simp only [sub_mul, one_mul, sub_add_sub_cancel, show ‖u‖ = 1 from norm_e _, mul_one,
    abs_mul, abs_of_nonneg (sq_nonneg B.α⁻¹)] at hg
  exact hg.mono (by linarith only [hu])

private def mainPart (B : Base) (v : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  ∑ a : Bool, ∑ b : Bool, (pair B v a b x : ℂ) * e (k * offset B a b)

private def remPart (B : Base) (v : ℝ → ℝ) (L : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  ∑ a : Bool, ∑ b : Bool, (pair B v a b x : ℂ) * remPhase B v L k a b x *
    e (k * offset B a b)

private theorem split_two (B : Base) (v : ℝ → ℝ) (L : ℕ) (k : ℤ) (x : ℝ) :
    (v x : ℂ) * (law B v).tail (L+2) x k =
    mainPart B v k x + remPart B v L k x := by
  let f := fun (w : List Bool) =>
    ((law B v).F w x : ℂ) * e (k * futureList B.α⁻¹ w)
  have he : (law B v).tail (L+2) x k =
      ∑ a : Bool, ∑ b : Bool, ∑ w : Word L, f (a :: b :: List.ofFn w) := by
    simp only [BlockKernel.tail, ← futureList_ofFn, Complex.real_smul]
    rw [Word.sum_cons_list (L+1) f]
    exact sum_congr rfl fun a _ => Word.sum_cons_list L (fun w => f (a :: w))
  rw [he, mainPart, remPart, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hw (w : List Bool) : e (k * futureList B.α⁻¹ (a :: b :: w)) =
      e (k * offset B a b) * (e (k * (-B.α⁻¹^2 * bit b)) *
        e (k * B.α⁻¹^2 * futureList B.α⁻¹ w)) := by
    have hbit : e (k * bit a) = 1 := by
      cases a
      · simp [bit, e]
      · simpa [bit] using e_int k
    rw [show (k:ℝ) * futureList B.α⁻¹ (a :: b :: w) =
        k * bit a + (k * offset B a b +
          (k * (-B.α⁻¹^2 * bit b) + k * B.α⁻¹^2 * futureList B.α⁻¹ w)) by
        rw [futureList, futureList, offset]; ring,
      e_add, hbit, one_mul, e_add, e_add]
  rw [remPhase, mul_sub, mul_one, sub_mul, ← add_sub_assoc, add_sub_cancel_left]
  simp only [BlockKernel.tail, Complex.real_smul, ← futureList_ofFn, mul_sum, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  unfold f
  rw [hw]
  simp only [law, F_zero_correction B v (kernel B v) 0, BlockKernel.path, pair,
    Complex.ofReal_mul]
  change (v x : ℂ) * ((↑(kernel B v a x) * (↑(kernel B v b (B.advance a x)) * _)) * _) = _
  ring

def tailCost (T : ℝ) := 4 * T^3 * (4*π*T + 2*π)

private theorem rem_bound (p : Prepared B v) (hT : 0 < T)
    (hv : gevrey H (fun x => (v x : ℂ)) T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (L : ℕ) (k : ℤ) :
    gevrey H (remPart B v L k) (tailCost T * B.α⁻¹^2 * |(k:ℝ)|) := by
  have hs := (gevrey.productBounds B hv.pos).toSumBounds
  let c := T^3 * ((4*π*T+2*π) * |(k:ℝ)| * B.α⁻¹^2)
  let f := fun (a b : Bool) (x : ℝ) =>
    (pair B v a b x : ℂ) * remPhase B v L k a b x * e (k * offset B a b)
  have hf (a b : Bool) : gevrey H (f a b) c := by
    have h := hs.scale ((pair_bound hv hp a b).mul (phase_bound p hT hp hr L k a b))
      (e (k * offset B a b))
    rw [norm_e, mul_one] at h
    exact h
  have h := hs.sum univ (fun a x => ∑ b, f a b x) (fun _ => ∑ _ : Bool, c)
    (fun a _ => hs.sum univ (f a) (fun _ => c) (fun b _ => hf a b))
  exact h.mono (le_of_eq (by simp only [Fintype.sum_bool, c, tailCost]; ring))

private theorem rem_radius (p : Prepared B v) (L : ℕ) (k : ℤ) :
    ∀ x, remPart B v L k x ≠ 0 → |x| ≤ 3 := by
  intro x hx
  apply (p.radius.mono (show outer B ≤ 3 by linarith [outer_max B])) x
  exact fun h => hx (by simp [remPart, pair, h])

private theorem integrable_three {f : ℝ → ℂ} (hc : Continuous f)
    (hr : ∀ x, f x ≠ 0 → |x| ≤ 3) : Integrable f :=
  hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -3) (b := 3))
      (fun x hx => abs_le.mp (hr x hx)))

private theorem main_integrable (p : Prepared B v) (k : ℤ) (a b : Bool) :
    Integrable (fun x => (pair B v a b x : ℂ) * e (k * offset B a b) * e (k*x)) := by
  apply integrable_three
  · have hc := (p.pair_smooth a b).continuous
    unfold e
    fun_prop
  · intro x hx
    apply ((p.pair_radius a b).mono (show outer B ≤ 3 by linarith [outer_max B])) x
    exact fun h => hx (by simp [h])

private theorem main_fourier (p : Prepared B v) (k : ℤ) :
    (∫ x, mainPart B v k x * e (k*x)) = ∫ x, (two B v x : ℂ) * e (k*x) := by
  have hs (a b : Bool) :
      Integrable (fun x => (pair B v a b (x - offset B a b) : ℂ) * e (k*x)) := by
    apply integrable_three
    · have hc := (p.pair_smooth a b).continuous
      unfold e
      fun_prop
    · intro x hx
      exact p.pair_shift_radius a b x (fun h => hx (by simp [h]))
  simp only [mainPart, two, Complex.ofReal_sum, sum_mul]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => main_integrable p k a b)),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hs a b))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => main_integrable p k a b),
    integral_finsetSum _ (fun b _ => hs a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [← integral_add_right_eq_self (fun x => (pair B v a b (x - offset B a b) : ℂ) * e (k*x))
    (offset B a b)]
  simp only [add_sub_cancel_right, mul_add, e_add]
  exact integral_congr_ae (ae_of_all _ (fun x => by ring))

theorem two_tail (p : Prepared B v) (hT : 0 < T)
    (hv : gevrey H (fun x => (v x : ℂ)) T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (hL : 2 ≤ L) (k : ℤ) :
    ∃ f : ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (tailCost T * B.α⁻¹ ^ 2 * |(k:ℝ)|) ∧
      B.blockCoeff v (kernel B v) 0 L (0,k) =
        (∫ x, (two B v x : ℂ) * e (k*x)) + ∫ x, f x * e (k*x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hf := rem_bound p hT hv hp hr l k
  refine ⟨_, rem_radius p l k, hf, ?_⟩
  have hi : Integrable (fun x => mainPart B v k x * e (k*x)) := by
    simp only [mainPart, sum_mul]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
      main_integrable p k a b))
  have hj : Integrable (fun x => remPart B v l k x * e (k*x)) := by
    apply integrable_three
    · have hc := hf.smooth.continuous
      unfold e
      fun_prop
    · exact fun x hx => rem_radius p l k x (fun h => hx (by simp [h]))
  rw [coeff_identity p]
  simp only [lam, mu, pow_zero, one_mul, split_two, add_mul]
  rw [integral_add hi hj, main_fourier p]

def lineCost (T : ℝ) := T * (1 + 4*π*T)

theorem line_tail (p : Prepared B v) (hT : 0 < T)
    (hv : gevrey H (fun x => (v x : ℂ)) T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (L : ℕ) (i : ℕ × ℤ) :
    ∃ f : ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (lineCost T * (1 + B.mass i)) ∧
      B.blockCoeff v (kernel B v) 0 L i = ∫ x, f x * e (B.lam i*x) := by
  refine ⟨fun x => (v x : ℂ) * (law B v).tail L x (B.mu i), ?_, ?_, coeff_identity p L i⟩
  · intro x hx
    apply (p.radius.mono (show outer B ≤ 3 by linarith [outer_max B])) x
    exact fun h => hx (by simp [h])
  · have ht := (tail_bound p hT hp hr L (B.mu i)).add (gevrey.const hv.pos 1)
    simp only [sub_add_cancel, norm_one] at ht
    apply (hv.mul ht).mono
    rw [lineCost, mul_assoc T]
    apply mul_le_mul_of_nonneg_left _ hT.le
    have hm : 0 ≤ B.mass i := abs_nonneg _
    have hc : 0 ≤ 4 * π * T := by positivity
    linarith only [hm, hc, mul_le_mul_of_nonneg_left (B.abs_mu_le_mass i) hc]

def budget (T D : ℝ) := D + 8 * tailCost T + 8 * lineCost T

theorem budget_nonneg (hT : 0 ≤ T) (hD : 0 ≤ D) : 0 ≤ budget T D := by
  unfold budget lineCost tailCost
  positivity

theorem moments_of_prepared (p : Prepared B v) (hT : 1 ≤ T) (hD : 0 ≤ D)
    (hv : gevrey H (fun x => (v x : ℂ)) T)
    (hp : ∀ a, gevrey H (fun x => (kernel B v a x : ℂ)) T)
    (hg : gevrey H (fun x => (twoError B v x : ℂ)) (D * B.α⁻¹ ^ 2))
    (hr : 2*T*B.α⁻¹ ≤ 1/2) (hL : 2 ≤ L) (hi : i.2 ≠ 0) :
    Moments B H (budget T D) 2 i ‖B.blockCoeff v (kernel B v) 0 L i‖ := by
  have hT' := lt_of_lt_of_le zero_lt_one hT
  exact moments_two p hg hD (by unfold tailCost; positivity) (by unfold lineCost; positivity)
    (two_tail p hT' hv hp hr hL) (line_tail p hT' hv hp hr L i) hi

end
end P61.Base.SeedDecay
