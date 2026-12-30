import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.TorusGeometry
import Conjectures.EdgePublic.TothSubsequentialDust.TorusHeatKernel

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Hole-Walk vs. Unconstrained Random Walk Comparison & Piece (ii) Diagonal Bound

This module establishes the `ℓ¹` Duhamel comparison between the continuous-time hole-walk
propagator `contProp d l β T ω t₁ t₂` (and its transpose, and powers `contKernel ^ j`)
and the unconstrained torus simple random walk `P_RW d l (t₂ - t₁)`.

1. **Pure-permutation cycle-cut lemma**: if an inserted ring `e` at time `u` is exposed
   (touching the blocked set `segBlocked`), then after conjugating by the initial permutation
   `confPermBefore`, the uninserted configuration hits `{e.1, tip e}` without soft pins
   (`nextPinHitT` on `{e.1, tip e}`), with probability `≤ 2 * rT {e.1, tip e}` (independent of `T`!).
2. **Exact Mecke–Slivnyak formula** on `poisMeasure F β` (via `volume_preserving_piFinSuccAbove`),
   yielding the expected weighted exposed-ring count `≤ (2 * C_pair) * ∑ e, ∫_{t₁}^{t₂} w u e`.
3. **Segment-by-segment Duhamel `ℓ¹` comparison**: both `contProp t₁ t₂` and `(contProp t₁ t₂)ᵀ`
   differ from `P_RW (t₂ - t₁)` in expected `ℓ¹` norm by `≤ 16 * d * C_pair * (t₂ - t₁)`, and
   `contKernel ^ j` differs from `P_RW (j * β)` by `≤ 16 * d * C_pair * (j * β)`.
4. **Piece (ii) diagonal bound** (`diag_multiperiod_le`): half-time / single-period splitting
   yields `E[((contKernel ^ j) x x)] ≤ P_RW (j * β) 0 0 + O_d(j * C_pair * β * β^(-d/2)) + 200*(δ_reg + δ_G) + 2*exp(-c_exit * β)`.
-/

section L1AndDuhamel

/-- Coordinate delta vector `δ_x` on `X d l`. -/
def deltaX {d l : ℕ} (x : X d l) : X d l → ℝ :=
  fun w => if w = x then 1 else 0

/-- `ℓ¹` norm on `X d l → ℝ`. -/
def l1Norm {d l : ℕ} (v : X d l → ℝ) : ℝ :=
  ∑ x : X d l, |v x|

lemma l1Norm_nonneg {d l : ℕ} (v : X d l → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Norm_zero {d l : ℕ} : l1Norm (0 : X d l → ℝ) = 0 := by
  simp [l1Norm]

lemma l1Norm_neg {d l : ℕ} (v : X d l → ℝ) : l1Norm (-v) = l1Norm v := by
  unfold l1Norm; exact Finset.sum_congr rfl fun _ _ => abs_neg _

lemma l1Norm_add_le {d l : ℕ} (u v : X d l → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le (u x) (v x)

lemma l1Norm_sum_le {d l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → X d l → ℝ) :
    l1Norm (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l1Norm (f i) := by
  unfold l1Norm
  calc (∑ x : X d l, |∑ i ∈ s, f i x|)
      ≤ ∑ x : X d l, ∑ i ∈ s, |f i x| := Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ x : X d l, |f i x| := Finset.sum_comm

lemma l1Norm_smul {d l : ℕ} (c : ℝ) (v : X d l → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  unfold l1Norm; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [abs_mul]

lemma l1Norm_mulVec_le_of_isDoublyStoch {d l : ℕ} {M : Matrix (X d l) (X d l) ℝ}
    (hM : isDoublyStoch M) (v : X d l → ℝ) :
    l1Norm (M.mulVec v) ≤ l1Norm v := by
  unfold l1Norm
  calc (∑ x : X d l, |M.mulVec v x|)
      = ∑ x : X d l, |∑ y : X d l, M x y * v y| := rfl
    _ ≤ ∑ x : X d l, ∑ y : X d l, |M x y * v y| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : X d l, ∑ x : X d l, M x y * |v y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
          rw [abs_mul, abs_of_nonneg (hM.1 x y)]
    _ = ∑ y : X d l, (∑ x : X d l, M x y) * |v y| :=
        Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : X d l, |v y| := Finset.sum_congr rfl fun y _ => by rw [hM.2.2 y, one_mul]

lemma isDoublyStoch_transpose {d l : ℕ} {M : Matrix (X d l) (X d l) ℝ} (hM : isDoublyStoch M) :
    isDoublyStoch M.transpose :=
  ⟨fun i j => hM.1 j i, fun i => hM.2.2 i, fun j => hM.2.1 j⟩

lemma mulVec_deltaX {d l : ℕ} (M : Matrix (X d l) (X d l) ℝ) (x y : X d l) :
    M.mulVec (deltaX x) y = M y x := by
  simp only [Matrix.mulVec, dotProduct, deltaX]
  rw [Finset.sum_eq_single x]
  · simp
  · intro w _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma vec_eq_sum_deltaX {d l : ℕ} (v : X d l → ℝ) :
    v = fun y => ∑ z : X d l, v z * deltaX z y := by
  funext y
  rw [Finset.sum_eq_single y]
  · simp [deltaX]
  · intro z _ hne; simp [deltaX, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ y) h

lemma P_RW_diag_antitone {d l : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P_RW d l t 0 0 ≤ P_RW d l s 0 0 := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hmul : P_RW d l t = P_RW d l (t - s) * P_RW d l s := by
    rw [← P_RW_add]; congr 1; ring
  rw [hmul, Matrix.mul_apply]
  calc ∑ w : X d l, P_RW d l (t - s) 0 w * P_RW d l s w 0
      ≤ ∑ w : X d l, P_RW d l (t - s) 0 w * P_RW d l s 0 0 :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (P_RW_le_diag hs 0 w) ((isDoublyStoch_P_RW hts).1 0 w)
    _ = (∑ w : X d l, P_RW d l (t - s) 0 w) * P_RW d l s 0 0 := (Finset.sum_mul _ _ _).symm
    _ = P_RW d l s 0 0 := by rw [(isDoublyStoch_P_RW hts).2.1 0, one_mul]

/-- List-product `ℓ¹` telescoping inequality for doubly stochastic matrices. -/
lemma l1Norm_list_prod_sub_le {d l : ℕ} {ι : Type*}
    (A B : ι → Matrix (X d l) (X d l) ℝ)
    (hA : ∀ i, isDoublyStoch (A i))
    (L : List ι) (v : X d l → ℝ) (bound : ι → ℝ)
    (hstep : ∀ (a : ι) (tl : List ι), (a :: tl) <:+ L →
      l1Norm ((A a - B a).mulVec ((tl.map B).prod.mulVec v)) ≤ bound a) :
    l1Norm (((L.map A).prod - (L.map B).prod).mulVec v) ≤ (L.map bound).sum := by
  induction L with
  | nil => simp [l1Norm]
  | cons a tl ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.map_cons, List.sum_cons]
    have hsplit : (A a * (tl.map A).prod - B a * (tl.map B).prod).mulVec v =
        (A a - B a).mulVec ((tl.map B).prod.mulVec v) +
        (A a).mulVec (((tl.map A).prod - (tl.map B).prod).mulVec v) := by
      funext x
      have hmat : A a * (tl.map A).prod - B a * (tl.map B).prod =
          (A a - B a) * (tl.map B).prod + A a * ((tl.map A).prod - (tl.map B).prod) := by
        simp [Matrix.sub_mul, Matrix.mul_sub]
      rw [hmat, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hsplit]
    have h1 := l1Norm_add_le ((A a - B a).mulVec ((tl.map B).prod.mulVec v))
      ((A a).mulVec (((tl.map A).prod - (tl.map B).prod).mulVec v))
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (hA a) (((tl.map A).prod - (tl.map B).prod).mulVec v)
    have h3 := hstep a tl (List.suffix_refl (a :: tl))
    have h4 := ih fun a' tl' hsuf => hstep a' tl' (hsuf.trans (List.suffix_cons a tl))
    linarith only [h1, h2, h3, h4]

/-- `ℓ¹` bound for `(permMatX (step e) - 1) *ᵥ v` on nonneg `v`. -/
lemma l1Norm_permMatX_step_sub_one_le {d l : ℕ} (e : E d l) {v : X d l → ℝ} (hv : ∀ x, 0 ≤ v x) :
    l1Norm ((permMatX (step d l e) - 1).mulVec v) ≤ 2 * (v e.1 + v (tip e)) := by
  have hpt (z : X d l) : |(permMatX (step d l e) - 1).mulVec v z| =
      if z = e.1 ∨ z = tip e then |v (step d l e z) - v z| else 0 := by
    have heval : (permMatX (step d l e) - 1).mulVec v z = v (step d l e z) - v z := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, permMatX]
      congr 1
      have hinv : (step d l e)⁻¹ = step d l e := Equiv.swap_inv _ _
      rw [Finset.sum_eq_single (step d l e z)]
      · have hstep2 : step d l e (step d l e z) = z := by
          unfold step; exact Equiv.swap_apply_self _ _ _
        simp [hstep2]
      · intro w _ hne
        have hne' : step d l e w ≠ z := fun h => hne (by
          have h2 := congrArg (step d l e) h
          unfold step at h2; rwa [Equiv.swap_apply_self] at h2)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heval]
    by_cases hz : z = e.1 ∨ z = tip e
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      push Not at hz
      unfold step
      rw [Equiv.swap_apply_of_ne_of_ne hz.1 hz.2, sub_self, abs_zero]
  unfold l1Norm
  simp_rw [hpt]
  have hsub : (Finset.univ.filter fun z : X d l => z = e.1 ∨ z = tip e) = {e.1, tip e} := by
    ext z; simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub]
  have hle_ep (z : X d l) (hz : z ∈ ({e.1, tip e} : Finset (X d l))) :
      |v (step d l e z) - v z| ≤ v e.1 + v (tip e) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · have hst : step d l e e.1 = tip e := Equiv.swap_apply_left _ _
      rw [hst]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hv _), abs_of_nonneg (hv _)]; linarith)
    · have hst : step d l e (tip e) = e.1 := Equiv.swap_apply_right _ _
      rw [hst]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hv _), abs_of_nonneg (hv _)])
  calc (∑ z ∈ ({e.1, tip e} : Finset (X d l)), |v (step d l e z) - v z|)
      ≤ ∑ _z ∈ ({e.1, tip e} : Finset (X d l)), (v e.1 + v (tip e)) :=
        Finset.sum_le_sum fun z hz => hle_ep z hz
    _ = (({e.1, tip e} : Finset (X d l)).card : ℝ) * (v e.1 + v (tip e)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (v e.1 + v (tip e)) := by
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hv _) (hv _))
        have hc : ({e.1, tip e} : Finset (X d l)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        exact_mod_cast hc

/-- `ℓ¹` bound for `(holeLap ∅ - holeLap B) *ᵥ v` on nonneg `v`. -/
lemma l1Norm_holeLap_diff_le {d l : ℕ} (B : Finset (X d l)) {v : X d l → ℝ} (hv : ∀ x, 0 ≤ v x) :
    l1Norm ((holeLap d l ∅ - holeLap d l B).mulVec v) ≤
      ∑ e : E d l, if e.1 ∈ B ∨ tip e ∈ B then 2 * (v e.1 + v (tip e)) else 0 := by
  have hdiff : holeLap d l ∅ - holeLap d l B =
      ∑ e : E d l, if e.1 ∈ B ∨ tip e ∈ B then permMatX (step d l e) - 1 else 0 := by
    unfold holeLap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte]
    by_cases h : e.1 ∈ B ∨ tip e ∈ B
    · have hnot : ¬ (e.1 ∉ B ∧ tip e ∉ B) := by tauto
      rw [ite_eq_right hnot, ite_eq_left h, sub_zero]
    · have hok : e.1 ∉ B ∧ tip e ∉ B := by tauto
      rw [ite_eq_left hok, ite_eq_right h, sub_self]
  rw [hdiff]
  have hmul : (∑ e : E d l, if e.1 ∈ B ∨ tip e ∈ B then permMatX (step d l e) - 1 else 0).mulVec v =
      fun x => ∑ e : E d l, (if e.1 ∈ B ∨ tip e ∈ B then permMatX (step d l e) - 1 else 0).mulVec v x := by
    funext x; simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmul]
  refine (l1Norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun e _ => ?_)
  by_cases h : e.1 ∈ B ∨ tip e ∈ B
  · rw [ite_eq_left h, ite_eq_left h]
    exact l1Norm_permMatX_step_sub_one_le e hv
  · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mulVec, l1Norm_zero]

private lemma continuous_finset_sum_mer {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_mer {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | insert i t hi ih =>
    have ⟨ht_int, ht_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i t)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ht_int, by rw [intervalIntegral.integral_add hi_int ht_int, ht_eq]⟩

private lemma lintegral_finset_sum_mer {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ENNReal) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_measure_mer {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ENNReal) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

/-- Smooth single-segment Duhamel `ℓ¹` comparison between `matExp (τ • holeLap B)` and `P_RW τ`. -/
lemma l1Norm_matExp_holeLap_sub_P_RW_le {d l : ℕ} (B : Finset (X d l)) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : X d l → ℝ) :
    l1Norm ((matExp (τ • holeLap d l B) - P_RW d l τ).mulVec w) ≤
      ∫ s in (0 : ℝ)..τ, l1Norm ((holeLap d l ∅ - holeLap d l B).mulVec ((P_RW d l s).mulVec w)) := by
  let LA := holeLap d l B
  let LB := holeLap d l ∅
  let φ (s : ℝ) : X d l → ℝ := (matExp ((τ - s) • LA)).mulVec ((P_RW d l s).mulVec w)
  let ψ (s : ℝ) : X d l → ℝ :=
    (matExp ((τ - s) • LA)).mulVec ((LB - LA).mulVec ((P_RW d l s).mulVec w))
  have hcomm_LA (t : ℝ) : LA * matExp (t • LA) = matExp (t • LA) * LA := by
    have hc : Commute (matToCLM LA) (NormedSpace.exp (t • matToCLM LA)) :=
      ((Commute.refl (matToCLM LA)).smul_right t).exp_right
    have h1 : matToCLM (LA * matExp (t • LA)) = matToCLM (matExp (t • LA) * LA) := by
      rw [matToCLM_mul, matToCLM_mul, matToCLM_matExp, matToCLM_smul]
      exact hc.eq
    have h2 := congrArg clmToMat h1
    rwa [clmToMat_matToCLM, clmToMat_matToCLM] at h2
  have hderiv_entry (x y : X d l) (s : ℝ) :
      HasDerivAt (fun r : ℝ => matExp ((τ - r) • LA) x y) (-(matExp ((τ - s) • LA) * LA) x y) s := by
    have h1 := hasDerivAt_matExp_mulVec LA (deltaX y) (τ - s) x
    have h2 : HasDerivAt (fun r : ℝ => τ - r) (-1) s := by
      have hsub : HasDerivAt (fun r : ℝ => τ - r) (0 - 1) s :=
        (hasDerivAt_const s τ).sub (hasDerivAt_id s)
      simpa using hsub
    have hcomp := h1.comp s h2
    have hfn : ((fun r : ℝ => (matExp (r • LA)).mulVec (deltaX y) x) ∘ fun r => τ - r) =
        fun r : ℝ => matExp ((τ - r) • LA) x y := by
      funext r; exact mulVec_deltaX (matExp ((τ - r) • LA)) y x
    have hval : LA.mulVec ((matExp ((τ - s) • LA)).mulVec (deltaX y)) x * (-1) =
        -(matExp ((τ - s) • LA) * LA) x y := by
      rw [Matrix.mulVec_mulVec, hcomm_LA, mulVec_deltaX]; ring
    rwa [hfn, hval] at hcomp
  have hderiv_φ (x : X d l) (s : ℝ) : HasDerivAt (fun r : ℝ => φ r x) (ψ s x) s := by
    have hrew : (fun r : ℝ => φ r x) =
        fun r => ∑ y : X d l, matExp ((τ - r) • LA) x y * ((P_RW d l r).mulVec w y) := by
      funext r; rfl
    rw [hrew]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (X d l))) fun y _ =>
      (hderiv_entry x y s).mul (hasDerivAt_matExp_mulVec LB w s y)
    have hval : (∑ y : X d l,
          (-(matExp ((τ - s) • LA) * LA) x y * (matExp (s • LB)).mulVec w y +
            matExp ((τ - s) • LA) x y * LB.mulVec ((matExp (s • LB)).mulVec w) y)) = ψ s x := by
      have h1 : (∑ y : X d l, -(matExp ((τ - s) • LA) * LA) x y * (matExp (s • LB)).mulVec w y) =
          -((matExp ((τ - s) • LA)).mulVec (LA.mulVec ((matExp (s • LB)).mulVec w)) x) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        congr 1
        change ((matExp ((τ - s) • LA) * LA).mulVec ((matExp (s • LB)).mulVec w)) x = _
        rw [← Matrix.mulVec_mulVec]
      have h2 : (∑ y : X d l, matExp ((τ - s) • LA) x y * LB.mulVec ((matExp (s • LB)).mulVec w) y) =
          (matExp ((τ - s) • LA)).mulVec (LB.mulVec ((matExp (s • LB)).mulVec w)) x := rfl
      rw [Finset.sum_add_distrib, h1, h2]
      dsimp only [ψ, P_RW]
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; simp; ring
    have hsum' : HasDerivAt (fun r => ∑ y : X d l, matExp ((τ - r) • LA) x y * ((P_RW d l r).mulVec w y))
        (ψ s x) s := by
      rw [← hval]; exact hsum
    exact hsum'
  have hcont_ψ (x : X d l) : Continuous (fun s : ℝ => ψ s x) := by
    have hrew : (fun s : ℝ => ψ s x) = fun s =>
        ∑ y : X d l, matExp ((τ - s) • LA) x y * ((LB - LA).mulVec ((P_RW d l s).mulVec w) y) := by
      funext s; rfl
    rw [hrew]
    refine continuous_finset_sum_mer Finset.univ _ fun y _ => Continuous.mul ?_ ?_
    · have hc : Continuous (fun s : ℝ => (matExp ((τ - s) • LA)).mulVec (deltaX y)) :=
        (continuous_matExp_mulVec LA (deltaX y)).comp ((continuous_const (y := τ)).sub continuous_id)
      refine ((continuous_apply x).comp hc).congr fun s => ?_
      exact mulVec_deltaX (matExp ((τ - s) • LA)) y x
    · have hc := continuous_matExp_mulVec LB w
      exact continuous_finset_sum_mer Finset.univ _ fun z _ =>
        continuous_const.mul ((continuous_apply z).comp hc)
  have hcont_rhs : Continuous (fun s : ℝ => l1Norm ((LB - LA).mulVec ((P_RW d l s).mulVec w))) := by
    unfold l1Norm
    refine continuous_finset_sum_mer Finset.univ _ fun x _ => Continuous.abs ?_
    have hc := continuous_matExp_mulVec LB w
    exact continuous_finset_sum_mer Finset.univ _ fun z _ =>
      continuous_const.mul ((continuous_apply z).comp hc)
  have hftc (x : X d l) : (P_RW d l τ).mulVec w x - (matExp (τ • LA)).mulVec w x =
      ∫ s in (0 : ℝ)..τ, ψ s x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_φ x s)
      ((hcont_ψ x).intervalIntegrable 0 τ)
    have h0 : φ 0 x = (matExp (τ • LA)).mulVec w x := by
      dsimp only [φ]; rw [sub_zero, P_RW_zero, Matrix.one_mulVec]
    have hτ' : φ τ x = (P_RW d l τ).mulVec w x := by
      dsimp only [φ]; rw [sub_self, zero_smul, matExp_zero, Matrix.one_mulVec]
    rw [h0, hτ'] at h
    exact h.symm
  calc l1Norm ((matExp (τ • LA) - P_RW d l τ).mulVec w)
      = ∑ x : X d l, |((P_RW d l τ).mulVec w x - (matExp (τ • LA)).mulVec w x)| := by
        unfold l1Norm
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.sub_mulVec, Pi.sub_apply, abs_sub_comm]
    _ = ∑ x : X d l, |∫ s in (0 : ℝ)..τ, ψ s x| := Finset.sum_congr rfl fun x _ => by rw [hftc x]
    _ ≤ ∑ x : X d l, ∫ s in (0 : ℝ)..τ, |ψ s x| :=
        Finset.sum_le_sum fun x _ => intervalIntegral.abs_integral_le_integral_abs hτ
    _ = ∫ s in (0 : ℝ)..τ, ∑ x : X d l, |ψ s x| :=
        (intervalIntegral_finset_sum_mer Finset.univ _ fun x _ => (hcont_ψ x).abs.intervalIntegrable 0 τ).2.symm
    _ ≤ ∫ s in (0 : ℝ)..τ, l1Norm ((LB - LA).mulVec ((P_RW d l s).mulVec w)) := by
        refine intervalIntegral.integral_mono_on hτ
          ((continuous_finset_sum_mer Finset.univ _ fun x _ => (hcont_ψ x).abs).intervalIntegrable 0 τ)
          (hcont_rhs.intervalIntegrable 0 τ) fun s hs => ?_
        exact l1Norm_mulVec_le_of_isDoublyStoch
          (isDoublyStoch_matExp_holeLap B (sub_nonneg.mpr hs.2)) _

/-- **Pure-permutation Cycle-Cut Lemma**: if `a ∈ {e.1, tip e}` avoids soft pins under
`σ * step d l e`, then under `σ` the other endpoint `step d l e a` returns to `{e.1, tip e}`
before hitting any soft pin (`nextPinHitT d l σ ωp {e.1, tip e}`). -/
lemma cycle_cut_nextPinHitT {d l : ℕ} (σ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
    (e : E d l) {a : X d l} (ha : a = e.1 ∨ a = tip e)
    (hav : a ∈ avoidSet d l (σ * step d l e) ωp) :
    nextPinHitT d l σ ωp {e.1, tip e} e.1 ∨ nextPinHitT d l σ ωp {e.1, tip e} (tip e) := by
  let S : Finset (X d l) := {e.1, tip e}
  let b : X d l := step d l e a
  have hb_cases : b = e.1 ∨ b = tip e := by
    dsimp only [b, step]
    rcases ha with rfl | rfl
    · right; exact Equiv.swap_apply_left _ _
    · left; exact Equiv.swap_apply_right _ _
  have hbS : b ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]; exact hb_cases
  have hspec := firstHitT_spec σ S hbS
  set k := firstHitT d l σ S b
  have hiter_eq : ∀ j : ℕ, 1 ≤ j → j ≤ k → ((σ * step d l e : Equiv.Perm (X d l)) : X d l → X d l)^[j] a =
      (σ : X d l → X d l)^[j] b := by
    intro j; induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj
      cases j with
      | zero =>
        simp [b]
      | succ m =>
        conv_lhs => rw [Function.iterate_succ_apply']
        conv_rhs => rw [Function.iterate_succ_apply']
        rw [ih (by omega) (by omega), Equiv.Perm.mul_apply]
        have hnotS : (σ : X d l → X d l)^[m + 1] b ∉ S := hspec.2.2.2 (m + 1) (by omega) (by omega)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotS
        have hfix : step d l e ((σ : X d l → X d l)^[m + 1] b) = (σ : X d l → X d l)^[m + 1] b :=
          Equiv.swap_apply_of_ne_of_ne hnotS.1 hnotS.2
        rw [hfix]
  have hnext_b : nextPinHitT d l σ ωp S b := by
    intro j hj1 hjk
    rw [← hiter_eq j hj1 hjk]
    have hmem : ((σ * step d l e : Equiv.Perm (X d l)) : X d l → X d l)^[j] a ∈
        cycleSet d l (σ * step d l e) a :=
      (mem_cycleSet_iff_iterate d l (σ * step d l e) a _).mpr ⟨j, rfl⟩
    exact (Finset.mem_filter.mp hav).2 _ hmem
  dsimp only [S] at hnext_b
  rcases hb_cases with h1 | h2
  · left; convert hnext_b using 1; exact h1.symm
  · right; convert hnext_b using 1; exact h2.symm

end L1AndDuhamel

section MeckeSlivnyak

/-- Insertion index of timestamp `u` into a length-`n` timestamp vector `t`. -/
noncomputable def insIdx (n : ℕ) (t : Fin n → ℝ) (u : ℝ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => t i < u).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

/-- Insert a ring `(u, e)` at index `insIdx ωc.1 ωc.2.1 u` into `ωc`. -/
noncomputable abbrev insertConf {F : Type*} (ωc : TimedConf F) (u : ℝ) (e : F) : TimedConf F :=
  let r := insIdx ωc.1 ωc.2.1 u
  ⟨ωc.1 + 1, (r.insertNth u ωc.2.1, r.insertNth e ωc.2.2)⟩

private lemma insertConf_time_insIdx {F : Type*} (ωc : TimedConf F) (u : ℝ) (e : F) :
    (insertConf ωc u e).2.1 (insIdx ωc.1 ωc.2.1 u) = u :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) (insIdx ωc.1 ωc.2.1 u) u ωc.2.1

private lemma insertConf_edge_insIdx {F : Type*} (ωc : TimedConf F) (u : ℝ) (e : F) :
    (insertConf ωc u e).2.2 (insIdx ωc.1 ωc.2.1 u) = e :=
  Fin.insertNth_apply_same (α := fun _ => F) (insIdx ωc.1 ωc.2.1 u) e ωc.2.2

private lemma insIdx_eq_of_insertNth_mem_simplex {n : ℕ} {β u : ℝ} {t : Fin n → ℝ}
    {r : Fin (n + 1)} (hsim : r.insertNth u t ∈ simplex (n + 1) β) :
    insIdx n t u = r := by
  have hflt : (Finset.univ.filter fun i : Fin n => t i < u) =
      Finset.univ.filter fun i : Fin n => i.val < r.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_iff : t i < u ↔ r.succAbove i < r := by
      rw [← hsim.1.lt_iff_lt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [hlt_iff]
    by_cases hlt : i.val < r.val
    · have h1 : i.castSucc < r := by simpa [Fin.lt_def] using hlt
      rw [Fin.succAbove_of_castSucc_lt r i h1]
      exact ⟨fun _ => hlt, fun _ => h1⟩
    · have h1 : r ≤ i.castSucc := by simpa [Fin.le_def] using (not_lt.mp hlt)
      rw [Fin.succAbove_of_le_castSucc r i h1]
      have hgt : r < i.succ := by simp [Fin.lt_def]; omega
      exact ⟨fun h => absurd (h.trans hgt) (lt_irrefl _), fun h => absurd h hlt⟩
  have hcard : (Finset.univ.filter fun i : Fin n => i.val < r.val).card = r.val := by
    have hbij : (Finset.univ.filter fun i : Fin n => i.val < r.val).card = (Finset.range r.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hkr : k < r.val := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  apply Fin.ext
  dsimp only [insIdx]
  rw [hflt, hcard]

private lemma insertNth_mem_simplex_iff {n : ℕ} {β u : ℝ} {t : Fin n → ℝ} (r : Fin (n + 1)) :
    r.insertNth u t ∈ simplex (n + 1) β ↔
      t ∈ simplex n β ∧ u ∈ Set.Ioo 0 β ∧
      (∀ i : Fin n, i.val < r.val → t i < u) ∧ (∀ i : Fin n, r.val ≤ i.val → u < t i) := by
  constructor
  · intro h
    refine ⟨⟨fun a b hab => ?_, fun i => ?_⟩, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := h.1 ((Fin.succAbove_lt_succAbove_iff (p := r)).mpr hab)
      simpa [Fin.insertNth_apply_succAbove] using h1
    · have h1 := h.2 (r.succAbove i)
      simpa [Fin.insertNth_apply_succAbove] using h1
    · have h1 := h.2 r
      simpa [Fin.insertNth_apply_same] using h1
    · have hlt : r.succAbove i < r := by
        rw [Fin.succAbove_of_castSucc_lt r i (by simpa [Fin.lt_def] using hi)]
        simpa [Fin.lt_def] using hi
      have h1 := h.1 hlt
      simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using h1
    · have hlt : r < r.succAbove i := by
        rw [Fin.succAbove_of_le_castSucc r i (by simpa [Fin.le_def] using hi)]
        simp [Fin.lt_def]; omega
      have h1 := h.1 hlt
      simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using h1
  · rintro ⟨ht, hu, hlt_u, hgt_u⟩
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · by_cases ha : a = r
      · subst a
        have hb : b ≠ r := ne_of_gt hab
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hge : r.val ≤ j.val := by
          by_contra hlt; push Not at hlt
          rw [Fin.succAbove_of_castSucc_lt r j (by simpa [Fin.lt_def] using hlt)] at hab
          simp [Fin.lt_def] at hab; omega
        exact hgt_u j hge
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
        by_cases hb : b = r
        · subst b
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hlt : i.val < r.val := by
            by_contra hge; push Not at hge
            rw [Fin.succAbove_of_le_castSucc r i (by simpa [Fin.le_def] using hge)] at hab
            simp [Fin.lt_def] at hab; omega
          exact hlt_u i hlt
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact ht.1 ((Fin.succAbove_lt_succAbove_iff (p := r)).mp hab)
    · by_cases ha : a = r
      · subst a; simpa [Fin.insertNth_apply_same] using hu
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
        simpa [Fin.insertNth_apply_succAbove] using ht.2 i

private lemma insertNth_simplex_iUnion_ae (n : ℕ) (β : ℝ) :
    (⋃ r : Fin (n + 1), {p : ℝ × (Fin n → ℝ) | r.insertNth p.1 p.2 ∈ simplex (n + 1) β}) =ᵐ[volume.prod volume]
      Set.Ioo 0 β ×ˢ simplex n β := by
  let S_r (r : Fin (n + 1)) : Set (ℝ × (Fin n → ℝ)) := {p | r.insertNth p.1 p.2 ∈ simplex (n + 1) β}
  have hsub : (⋃ r : Fin (n + 1), S_r r) ⊆ Set.Ioo 0 β ×ˢ simplex n β := by
    rintro ⟨u, t⟩ hp
    rcases Set.mem_iUnion.mp hp with ⟨r, hr⟩
    have hiff := (insertNth_mem_simplex_iff r).mp hr
    exact ⟨hiff.2.1, hiff.1⟩
  have hdiff_sub : (Set.Ioo 0 β ×ˢ simplex n β) \ (⋃ r : Fin (n + 1), S_r r) ⊆
      ⋃ i : Fin n, {p : ℝ × (Fin n → ℝ) | p.1 = p.2 i} := by
    rintro ⟨u, t⟩ ⟨⟨hu, ht⟩, hnot⟩
    by_contra hne_all
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hne_all
    let r : Fin (n + 1) := insIdx n t u
    have hlt_iff (i : Fin n) : t i < u ↔ i.val < r.val := by
      set A : Finset (Fin n) := Finset.univ.filter fun j : Fin n => t j < u
      have hdown : ∀ a b : Fin n, a < b → b ∈ A → a ∈ A := fun a b hab hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht.1 hab).trans (Finset.mem_filter.mp hb).2⟩
      have hA_eq : A = Finset.univ.filter fun j : Fin n => j.val < A.card := by
        by_contra hne
        have hnot_sub : ¬ (A ⊆ Finset.univ.filter fun j : Fin n => j.val < A.card) := by
          intro hsubA
          have hcard_eq : (Finset.univ.filter fun j : Fin n => j.val < A.card).card = A.card := by
            have hbij : (Finset.univ.filter fun j : Fin n => j.val < A.card).card = (Finset.range A.card).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro k hk
                have hlt : k < A.card := Finset.mem_range.mp hk
                have hle : A.card ≤ n := (Finset.card_le_univ A).trans (by simp)
                exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            rw [hbij, Finset.card_range]
          exact hne (Finset.eq_of_subset_of_card_le hsubA hcard_eq.le)
        rcases Finset.not_subset.mp hnot_sub with ⟨b, hbA, hbnot⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbnot
        have hall_lt : (Finset.univ.filter fun j : Fin n => j.val ≤ b.val) ⊆ A := by
          intro a ha
          have hab : a.val ≤ b.val := (Finset.mem_filter.mp ha).2
          rcases eq_or_lt_of_le hab with heq | hlt
          · exact (Fin.ext heq) ▸ hbA
          · exact hdown a b hlt hbA
        have hcard_ge : b.val + 1 ≤ A.card := by
          have h1 := Finset.card_le_card hall_lt
          have hbij : (Finset.univ.filter fun j : Fin n => j.val ≤ b.val).card = b.val + 1 := by
            have h2 : (Finset.univ.filter fun j : Fin n => j.val ≤ b.val).card = (Finset.range (b.val + 1)).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro k hk
                have hlt : k < b.val + 1 := Finset.mem_range.mp hk
                exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (⟨k, by omega⟩ : Fin n).val ≤ b.val from by simp; omega⟩, rfl⟩
            rw [h2, Finset.card_range]
          omega
        omega
      have hmem : i ∈ A ↔ i.val < A.card := by
        conv_lhs => rw [hA_eq]
        simp
      simpa only [A, r, insIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    apply hnot
    refine Set.mem_iUnion.mpr ⟨r, (insertNth_mem_simplex_iff r).mpr ⟨ht, hu, ?_, ?_⟩⟩
    · intro i hi; exact (hlt_iff i).mpr hi
    · intro i hi
      have hnotlt : ¬ (t i < u) := mt (hlt_iff i).mp (not_lt.mpr hi)
      exact lt_of_le_of_ne (not_lt.mp hnotlt) (hne_all i)
  have hnull : (volume.prod volume : Measure (ℝ × (Fin n → ℝ)))
      (⋃ i : Fin n, {p : ℝ × (Fin n → ℝ) | p.1 = p.2 i}) = 0 := by
    refine measure_iUnion_null fun i => ?_
    have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 i} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply i).comp measurable_snd)
    rw [Measure.prod_apply_symm hm]
    have h0' (t : Fin n → ℝ) : volume ((Prod.mk · t) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 i}) = 0 := by
      have hset : ((Prod.mk · t) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 i}) = {t i} := by ext x; simp
      rw [hset]; exact Real.volume_singleton
    simp_rw [h0', lintegral_zero]
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty, measure_mono_null hdiff_sub hnull⟩

private lemma lintegral_biUnion_finset_mer {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Set α) (f : α → ENNReal)
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) = ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hdisj_u : Disjoint (t i) (⋃ j ∈ s', t j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj =>
        hdisj i (Finset.mem_insert_self i s') j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hmeas_u : MeasurableSet (⋃ j ∈ s', t j) :=
      Finset.measurableSet_biUnion s' fun j hj => ht j (Finset.mem_insert_of_mem hj)
    rw [lintegral_union hmeas_u hdisj_u,
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        (fun a ha b hb => hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))]

private lemma lintegral_rawPoisMeasure_sum_rings_n {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] {β : ℝ} (n : ℕ)
    (H : (ωc : TimedConf F) → Fin ωc.1 → ENNReal)
    (hH_meas : ∀ (r : Fin (n + 1)), Measurable fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → F) => H ⟨n + 1, p⟩ r)
    (hmeas_ins_n : ∀ (e : F) (es : Fin n → F),
      Measurable (fun p : ℝ × (Fin n → ℝ) => H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1))) :
    (∑ es' : Fin (n + 1) → F, ∫⁻ t' in simplex (n + 1) β, ∑ r : Fin (n + 1), H ⟨n + 1, (t', es')⟩ r) =
      ∑ e : F, ∑ es : Fin n → F, ∫⁻ u in Set.Ioo 0 β, ∫⁻ t in simplex n β,
        H (insertConf ⟨n, (t, es)⟩ u e) (insIdx n t u) := by
  have hLHS_n : (∑ es' : Fin (n + 1) → F, ∫⁻ t' in simplex (n + 1) β, ∑ r : Fin (n + 1), H ⟨n + 1, (t', es')⟩ r) =
      ∑ r : Fin (n + 1), ∑ es' : Fin (n + 1) → F, ∫⁻ t' in simplex (n + 1) β, H ⟨n + 1, (t', es')⟩ r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun es' _ => ?_
    exact lintegral_finset_sum_mer _ _ fun r _ => (hH_meas r).comp (measurable_id.prodMk measurable_const)
  rw [hLHS_n]
  have hterm_r (r : Fin (n + 1)) :
      (∑ es' : Fin (n + 1) → F, ∫⁻ t' in simplex (n + 1) β, H ⟨n + 1, (t', es')⟩ r) =
      ∑ e : F, ∑ es : Fin n → F,
        ∫⁻ p in {p : ℝ × (Fin n → ℝ) | r.insertNth p.1 p.2 ∈ simplex (n + 1) β},
          H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1) ∂(volume.prod volume) := by
    let eEdge : (Fin (n + 1) → F) ≃ F × (Fin n → F) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => F) r).toEquiv
    rw [← Equiv.sum_comp eEdge.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun es _ => ?_
    let eTime := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r).symm eTime
    let S_r : Set (ℝ × (Fin n → ℝ)) := {p | r.insertNth p.1 p.2 ∈ simplex (n + 1) β}
    have hSr_meas : MeasurableSet S_r := (measurableSet_simplex (n + 1) β).preimage eTime.symm.measurable
    have hpre : eTime.symm ⁻¹' simplex (n + 1) β = S_r := rfl
    have hmp_res : MeasurePreserving eTime.symm ((volume.prod volume).restrict S_r)
        (volume.restrict (simplex (n + 1) β)) := by
      have h1 := hmp.restrict_preimage (measurableSet_simplex (n + 1) β)
      rwa [hpre] at h1
    have hchange := hmp_res.lintegral_comp
      (f := fun t' : Fin (n + 1) → ℝ => H ⟨n + 1, (t', eEdge.symm (e, es))⟩ r)
      ((hH_meas r).comp (measurable_id.prodMk measurable_const))
    rw [← hchange]
    refine setLIntegral_congr_fun hSr_meas fun p hp => ?_
    have hidx : insIdx n p.2 p.1 = r := insIdx_eq_of_insertNth_mem_simplex hp
    change H ⟨n + 1, (r.insertNth p.1 p.2, r.insertNth e es)⟩ r =
      H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1)
    dsimp only [insertConf]
    rw [hidx]
  simp_rw [hterm_r]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun es _ => ?_
  let S_r (r : Fin (n + 1)) : Set (ℝ × (Fin n → ℝ)) := {p | r.insertNth p.1 p.2 ∈ simplex (n + 1) β}
  have hSr_meas (r : Fin (n + 1)) : MeasurableSet (S_r r) :=
    (measurableSet_simplex (n + 1) β).preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r).symm.measurable
  have hdisj : Pairwise fun r₁ r₂ : Fin (n + 1) => Disjoint (S_r r₁) (S_r r₂) := by
    intro r₁ r₂ hne
    refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
    exact (insIdx_eq_of_insertNth_mem_simplex h1).symm.trans (insIdx_eq_of_insertNth_mem_simplex h2)
  have hU_ae : (⋃ r : Fin (n + 1), S_r r) =ᵐ[volume.prod volume] Set.Ioo 0 β ×ˢ simplex n β :=
    insertNth_simplex_iUnion_ae n β
  have hbiU : (⋃ r ∈ (Finset.univ : Finset (Fin (n + 1))), S_r r) = ⋃ r : Fin (n + 1), S_r r := by simp
  rw [← lintegral_biUnion_finset_mer Finset.univ S_r _ (fun r _ => hSr_meas r) (fun a _ b _ hne => hdisj hne),
    hbiU, ← lintegral_indicator (MeasurableSet.iUnion hSr_meas)]
  have h1 : (∫⁻ p, (⋃ r : Fin (n + 1), S_r r).indicator
        (fun p : ℝ × (Fin n → ℝ) => H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1)) p
        ∂(volume.prod volume)) =
      ∫⁻ p in Set.Ioo 0 β ×ˢ simplex n β,
        H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1) ∂(volume.prod volume) := by
    rw [← lintegral_indicator (measurableSet_Ioo.prod (measurableSet_simplex n β))]
    refine lintegral_congr_ae ?_
    filter_upwards [hU_ae] with p hp
    have hiff : p ∈ (⋃ r : Fin (n + 1), S_r r) ↔ p ∈ Set.Ioo 0 β ×ˢ simplex n β := hp
    by_cases hmem : p ∈ Set.Ioo 0 β ×ˢ simplex n β
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  rw [h1, ← Measure.prod_restrict,
    lintegral_prod _ (hmeas_ins_n e es).aemeasurable]

private lemma measurable_insIdx_pair (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => insIdx n p.2 p.1) := by
  refine measurable_to_countable' fun r => ?_
  have hcard_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => (Finset.univ.filter fun i : Fin n => p.2 i < p.1).card) := by
    have heq : (fun p : ℝ × (Fin n → ℝ) => (Finset.univ.filter fun i : Fin n => p.2 i < p.1).card) =
        fun p => ∑ i : Fin n, if p.2 i < p.1 then 1 else 0 := by
      funext p; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.ite (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
        measurable_const measurable_const
  have hpre : (fun p : ℝ × (Fin n → ℝ) => insIdx n p.2 p.1) ⁻¹' {r} =
      (fun p : ℝ × (Fin n → ℝ) => (Finset.univ.filter fun i : Fin n => p.2 i < p.1).card) ⁻¹' {r.val} := by
    ext p; simp [insIdx, Fin.ext_iff]
  rw [hpre]; exact hcard_meas (MeasurableSet.of_discrete (s := {r.val}))

private lemma measurable_insertConf_H_n {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] (H : (ωc : TimedConf F) → Fin ωc.1 → ENNReal)
    (hH_meas : ∀ (n : ℕ) (r : Fin n), Measurable fun p : (Fin n → ℝ) × (Fin n → F) => H ⟨n, p⟩ r)
    (n : ℕ) (e : F) (es : Fin n → F) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1)) := by
  have heq : (fun p : ℝ × (Fin n → ℝ) => H (insertConf ⟨n, (p.2, es)⟩ p.1 e) (insIdx n p.2 p.1)) =
      fun p => ∑ r : Fin (n + 1), if insIdx n p.2 p.1 = r then
        H ⟨n + 1, (r.insertNth p.1 p.2, r.insertNth e es)⟩ r else 0 := by
    funext p
    rw [Finset.sum_eq_single (insIdx n p.2 p.1)]
    · simp [insertConf]
    · intro r _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun r _ => ?_
  refine Measurable.ite ((measurable_insIdx_pair n) (MeasurableSet.of_discrete (s := {r}))) ?_ measurable_const
  let eR := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r).symm
  have hfn : (fun p : ℝ × (Fin n → ℝ) => H ⟨n + 1, (r.insertNth p.1 p.2, r.insertNth e es)⟩ r) =
      (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → F) => H ⟨n + 1, q⟩ r) ∘
        fun p => (eR p, r.insertNth e es) := rfl
  rw [hfn]
  exact (hH_meas (n + 1) r).comp (eR.measurable.prodMk measurable_const)

private lemma measurable_insertConf_H_ω {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] (H : (ωc : TimedConf F) → Fin ωc.1 → ENNReal)
    (hH_meas : ∀ (n : ℕ) (r : Fin n), Measurable fun p : (Fin n → ℝ) × (Fin n → F) => H ⟨n, p⟩ r)
    (e : F) (u : ℝ) :
    Measurable (fun ωc : TimedConf F => H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u)) := by
  refine measurable_from_sigma' fun n => ?_
  have heq : (fun p : (Fin n → ℝ) × (Fin n → F) => H (insertConf ⟨n, p⟩ u e) (insIdx n p.1 u)) =
      fun p => ∑ es : Fin n → F, if p.2 = es then H (insertConf ⟨n, (p.1, es)⟩ u e) (insIdx n p.1 u) else 0 := by
    funext ⟨t, es⟩
    rw [Finset.sum_eq_single es]
    · simp
    · intro es' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun es _ => ?_
  exact Measurable.ite (measurable_snd (MeasurableSet.of_discrete (s := {es})))
    ((measurable_insertConf_H_n H hH_meas n e es).comp (measurable_const.prodMk measurable_fst)) measurable_const

private lemma measurable_lintegral_rawPoisMeasure_insertConf {F : Type*} [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (β : ℝ)
    (H : (ωc : TimedConf F) → Fin ωc.1 → ENNReal)
    (hH_meas : ∀ (n : ℕ) (r : Fin n), Measurable fun p : (Fin n → ℝ) × (Fin n → F) => H ⟨n, p⟩ r)
    (e : F) :
    Measurable (fun u : ℝ => ∫⁻ ωc, H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure F β)) := by
  have hmeas_ins_n := measurable_insertConf_H_n H hH_meas
  have hmeas_ins_ω := measurable_insertConf_H_ω H hH_meas
  have hraw_eq : (fun u : ℝ => ∫⁻ ωc, H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure F β)) =
      fun u => ∑' n : ℕ, ∑ es : Fin n → F, ∫⁻ t in simplex n β,
        H (insertConf ⟨n, (t, es)⟩ u e) (insIdx n t u) := by
    funext u; exact lintegral_rawPoisMeasure β (hmeas_ins_ω e u)
  rw [hraw_eq]
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ =>
    Finset.measurable_sum Finset.univ fun es _ => (hmeas_ins_n n e es).lintegral_prod_right'

private lemma tsum_nat_zero_add_ennreal (f : ℕ → ENNReal) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
  · cases N with
    | zero => simp
    | succ N => exact le_iSup_of_le N (by rw [Finset.sum_range_succ', add_comm])
  · exact le_iSup_of_le (N + 1) (by rw [Finset.sum_range_succ', add_comm])

private lemma tsum_finset_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ENNReal) :
    (∑ i ∈ s, ∑' n : ℕ, f i n) = ∑' n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, ih, ← tsum_add]
    exact tsum_congr fun n => (Finset.sum_insert (f := fun j => f j n) hi).symm

/-- **Exact Mecke–Slivnyak formula** on `poisMeasure F β` (in `ENNReal`). -/
theorem lintegral_poisMeasure_sum_rings {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] {β : ℝ} (_hβ : 0 < β)
    (H : (ωc : TimedConf F) → Fin ωc.1 → ENNReal)
    (hH_meas : ∀ (n : ℕ) (r : Fin n), Measurable fun p : (Fin n → ℝ) × (Fin n → F) => H ⟨n, p⟩ r) :
    (∫⁻ ωc, (∑ r : Fin ωc.1, H ωc r) ∂(poisMeasure F β)) =
      ∑ e : F, ∫⁻ u in Set.Ioo 0 β, ∫⁻ ωc,
        H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(poisMeasure F β) := by
  have hmeas_sum : Measurable (fun ωc : TimedConf F => ∑ r : Fin ωc.1, H ωc r) :=
    measurable_from_sigma' fun n => Finset.measurable_sum Finset.univ fun r _ => hH_meas n r
  have hmeas_ins_n := measurable_insertConf_H_n H hH_meas
  have hmeas_ins_ω := measurable_insertConf_H_ω H hH_meas
  have hmeas_raw (e : F) := measurable_lintegral_rawPoisMeasure_insertConf β H hH_meas e
  -- Unfold `poisMeasure` on both sides and compare `rawPoisMeasure` integrals!
  simp only [poisMeasure, lintegral_smul_measure, smul_eq_mul]
  simp_rw [lintegral_const_mul _ (hmeas_raw _)]
  rw [← Finset.mul_sum]
  congr 1
  -- Now prove the `rawPoisMeasure` identity!
  rw [lintegral_rawPoisMeasure β hmeas_sum, tsum_nat_zero_add_ennreal]
  have hzero : (∑ e : Fin 0 → F, ∫⁻ t in simplex 0 β, ∑ r : Fin 0, H ⟨0, (t, e)⟩ r) = 0 := by simp
  rw [hzero, zero_add]
  -- Expand RHS via `lintegral_rawPoisMeasure` + Tonelli
  have hRHS_rew : (∑ e : F, ∫⁻ u in Set.Ioo 0 β,
      ∫⁻ ωc, H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure F β)) =
      ∑' n : ℕ, ∑ e : F, ∑ es : Fin n → F,
        ∫⁻ u in Set.Ioo 0 β, ∫⁻ t in simplex n β,
          H (insertConf ⟨n, (t, es)⟩ u e) (insIdx n t u) := by
    have hinner (e : F) : (∫⁻ u in Set.Ioo 0 β,
          ∫⁻ ωc, H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure F β)) =
        ∑' n : ℕ, ∑ es : Fin n → F, ∫⁻ u in Set.Ioo 0 β, ∫⁻ t in simplex n β,
          H (insertConf ⟨n, (t, es)⟩ u e) (insIdx n t u) := by
      have heq (u : ℝ) : (∫⁻ ωc, H (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure F β)) =
          ∑' n : ℕ, ∑ es : Fin n → F, ∫⁻ t in simplex n β,
            H (insertConf ⟨n, (t, es)⟩ u e) (insIdx n t u) :=
        lintegral_rawPoisMeasure β (hmeas_ins_ω e u)
      simp_rw [heq]
      rw [lintegral_tsum fun n => (Finset.measurable_sum Finset.univ fun es _ =>
        (hmeas_ins_n n e es).lintegral_prod_right').aemeasurable]
      refine tsum_congr fun n => ?_
      exact lintegral_finset_sum_mer _ _ fun es _ => (hmeas_ins_n n e es).lintegral_prod_right'
    simp_rw [hinner]
    rw [tsum_finset_sum_ennreal]
  rw [hRHS_rew]
  exact tsum_congr fun n => lintegral_rawPoisMeasure_sum_rings_n n H (hH_meas (n + 1)) (hmeas_ins_n n)

/-- Prefix-inserted configuration probability of `isExposedRing`: `≤ 2 * rT d l β q {e.1, tip e}`
(completely independent of `T`!). -/
lemma prob_isExposedRing_insert_le {d l : ℕ} {β q u : ℝ} (hu0 : 0 < u) (huβ : u < β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : Finset (X d l)) (e : E d l) :
    (jointMeasure d l β q
      {ω | isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)}).toReal ≤
      2 * rT d l β q {e.1, tip e} := by
  have hβ0 : 0 ≤ β := (hu0.trans huβ).le
  have : IsProbabilityMeasure (poisMeasure (E d l) u) := isProbabilityMeasure_poisMeasure hu0.le
  have : IsProbabilityMeasure (poisMeasure (E d l) (β - u)) :=
    isProbabilityMeasure_poisMeasure (sub_nonneg.mpr huβ.le)
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ0
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ0 hq0 hq1
  -- Bound pointwise by the `T`-independent event `∃ a ∈ {e.1, tip e}, pre⁻¹ a ∈ avoidSet (confPerm (insertConf ...)) ωp`
  let sA : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)}
  let sB : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | let ωi := insertConf ω.1 u e
         let r := insIdx ω.1.1 ω.1.2.1 u
         (confPermPrefix d l ωi r.val)⁻¹ e.1 ∈ avoidSet d l (confPerm ωi) ω.2 ∨
         (confPermPrefix d l ωi r.val)⁻¹ (tip e) ∈ avoidSet d l (confPerm ωi) ω.2}
  have hsub : sA ⊆ sB := by
    rintro ⟨ωc, ωp⟩ h
    change isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u) at h
    have he_eq : (insertConf ωc u e).2.2 (insIdx ωc.1 ωc.2.1 u) = e :=
      insertConf_edge_insIdx ωc u e
    set ωi := insertConf ωc u e
    set r := insIdx ωc.1 ωc.2.1 u
    unfold isExposedRing at h
    rw [he_eq] at h
    change (confPermPrefix d l ωi r.val)⁻¹ e.1 ∈ avoidSet d l (confPerm ωi) ωp ∨
      (confPermPrefix d l ωi r.val)⁻¹ (tip e) ∈ avoidSet d l (confPerm ωi) ωp
    rcases h with h1 | h2
    · unfold segBlocked at h1
      exact Or.inl (contBlocked0_subset_avoidSet d l T (ωi, ωp) (Finset.mem_filter.mp h1).2)
    · unfold segBlocked at h2
      exact Or.inr (contBlocked0_subset_avoidSet d l T (ωi, ωp) (Finset.mem_filter.mp h2).2)
  have hmeas_ins_idx (n : ℕ) : Measurable (fun t : Fin n → ℝ => insIdx n t u) := by
    refine measurable_to_countable' fun r => ?_
    have hcard_meas : Measurable (fun t : Fin n → ℝ => (Finset.univ.filter fun i : Fin n => t i < u).card) := by
      have heq : (fun t : Fin n → ℝ => (Finset.univ.filter fun i : Fin n => t i < u).card) =
          fun t => ∑ i : Fin n, if t i < u then 1 else 0 := by
        funext t; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const measurable_const
    have hpre : (fun t : Fin n → ℝ => insIdx n t u) ⁻¹' {r} =
        (fun t : Fin n → ℝ => (Finset.univ.filter fun i : Fin n => t i < u).card) ⁻¹' {r.val} := by
      ext t; simp [insIdx, Fin.ext_iff]
    rw [hpre]; exact hcard_meas (MeasurableSet.of_discrete (s := {r.val}))
  let : MeasurableSpace (Equiv.Perm (X d l)) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm (X d l)) := ⟨fun _ => trivial⟩
  have h1 : Measurable (fun ωc : TimedConf (E d l) =>
      (confPermPrefix d l (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u).val,
       confPerm (insertConf ωc u e))) := by
    refine measurable_from_sigma' fun n => ?_
    let eval : Fin (n + 1) × (Fin n → E d l) → Equiv.Perm (X d l) × Equiv.Perm (X d l) := fun q =>
      (confPermPrefix d l ⟨n + 1, (q.1.insertNth u (fun _ => 0), q.1.insertNth e q.2)⟩ q.1.val,
       netFwd d l (n + 1) (q.1.insertNth e q.2))
    have hcomp : (fun p : (Fin n → ℝ) × (Fin n → E d l) =>
        (confPermPrefix d l (insertConf ⟨n, p⟩ u e) (insIdx n p.1 u).val,
         confPerm (insertConf ⟨n, p⟩ u e))) =
        eval ∘ fun p => (insIdx n p.1 u, p.2) := by
      funext ⟨t, es⟩; rfl
    rw [hcomp]
    exact (measurable_of_finite eval).comp (((hmeas_ins_idx n).comp measurable_fst).prodMk measurable_snd)
  have hmeas_sB : MeasurableSet sB := by
    let S_pair : Set ((Equiv.Perm (X d l) × Equiv.Perm (X d l)) × (X d l → Bool)) :=
      {p | p.1.1⁻¹ e.1 ∈ avoidSet d l p.1.2 p.2 ∨ p.1.1⁻¹ (tip e) ∈ avoidSet d l p.1.2 p.2}
    have hpre : sB = (fun ω : TimedConf (E d l) × (X d l → Bool) =>
        ((confPermPrefix d l (insertConf ω.1 u e) (insIdx ω.1.1 ω.1.2.1 u).val,
          confPerm (insertConf ω.1 u e)), ω.2)) ⁻¹' S_pair := rfl
    rw [hpre]
    exact ((h1.comp measurable_fst).prodMk measurable_snd) MeasurableSet.of_discrete
  have hle_sB : (jointMeasure d l β q sA).toReal ≤ (jointMeasure d l β q sB).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  -- Express `(jointMeasure sB).toReal` as a `poisMeasure` integral and time-shift via `concatTime u`!
  let f_u : TimedConf (E d l) → ℝ := fun ωc =>
    ∑ ωp : X d l → Bool, if (ωc, ωp) ∈ sB then pinMass d l q ωp else 0
  have hf_meas : Measurable f_u := by
    let evalR : Equiv.Perm (X d l) × Equiv.Perm (X d l) → ℝ := fun pq =>
      ∑ ωp : X d l → Bool,
        if pq.1⁻¹ e.1 ∈ avoidSet d l pq.2 ωp ∨ pq.1⁻¹ (tip e) ∈ avoidSet d l pq.2 ωp
        then pinMass d l q ωp else 0
    have heq : f_u = evalR ∘ fun ωc =>
        (confPermPrefix d l (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u).val,
         confPerm (insertConf ωc u e)) := rfl
    rw [heq]
    exact (measurable_of_finite evalR).comp h1
  have hsB_eq : (jointMeasure d l β q sB).toReal = ∫ ωc, f_u ωc ∂(poisMeasure (E d l) β) := by
    have hind : (jointMeasure d l β q sB).toReal =
        ∫ ω, sB.indicator (fun _ => (1 : ℝ)) ω ∂(jointMeasure d l β q) := by
      rw [integral_indicator_const _ hmeas_sB, smul_eq_mul, mul_one, Measure.real]
    rw [hind]
    unfold jointMeasure
    rw [integral_prod (fun ω => sB.indicator (fun _ => (1 : ℝ)) ω) ((integrable_const (1 : ℝ)).indicator hmeas_sB)]
    simp_rw [integral_pinMeasure hq0 hq1]
    refine integral_congr_ae (Eventually.of_forall fun ωc => Finset.sum_congr rfl fun ωp _ => ?_)
    by_cases h : (ωc, ωp) ∈ sB
    · rw [Set.indicator_of_mem h, mul_one, ite_eq_left h]
    · rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right h]
  rw [hsB_eq] at hle_sB
  have hmp1 := measurePreserving_concatTime_pois (F := E d l) hu0.le huβ.le
  rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hf_meas.aestronglyMeasurable] at hle_sB
  -- On `simplex u × simplex (β - u)`: compute `insIdx`, `confPermPrefix`, `confPerm` of `insertConf (concatTime u (ω₁, ω₂)) u e`!
  have hprod_ae : ∀ᵐ p : TimedConf (E d l) × TimedConf (E d l)
      ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))),
      p.1.2.1 ∈ simplex p.1.1 u ∧ p.2.2.1 ∈ simplex p.2.1 (β - u) :=
    (Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hu0.le)).and
      (Measure.quasiMeasurePreserving_snd.ae (simplex_ae_pois (sub_nonneg.mpr huβ.le)))
  let g_hit : Equiv.Perm (X d l) → ℝ := fun σ =>
    ∑ ωp : X d l → Bool,
      if nextPinHitT d l σ ωp {e.1, tip e} e.1 ∨ nextPinHitT d l σ ωp {e.1, tip e} (tip e)
      then pinMass d l q ωp else 0
  have hpt_ae : ∀ᵐ p : TimedConf (E d l) × TimedConf (E d l)
      ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))),
      f_u (concatTime u p) ≤ g_hit (confPerm p.1 * confPerm p.2) := by
    filter_upwards [hprod_ae] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
    let ω := concatTime u (ω₁, ω₂)
    have hidx : insIdx ω.1 ω.2.1 u = ⟨ω₁.1, by simp [ω, concatTime]⟩ := by
      apply Fin.ext
      change (Finset.univ.filter fun i : Fin (ω₁.1 + ω₂.1) =>
        Fin.append ω₁.2.1 (fun j => u + ω₂.2.1 j) i < u).card = ω₁.1
      have hflt : (Finset.univ.filter fun i : Fin (ω₁.1 + ω₂.1) =>
          Fin.append ω₁.2.1 (fun j => u + ω₂.2.1 j) i < u) =
          Finset.univ.image (Fin.castAdd ω₂.1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi
          have hlt : i.val < ω₁.1 := by
            by_contra hge; push Not at hge
            let j2 : Fin ω₂.1 := ⟨i.val - ω₁.1, by have := i.isLt; omega⟩
            have hadd : i = Fin.natAdd ω₁.1 j2 := by ext; simp [j2]; omega
            rw [hadd, Fin.append_right] at hi
            linarith [(h2.2 j2).1]
          exact ⟨⟨i.val, hlt⟩, by ext; rfl⟩
        · rintro ⟨a, rfl⟩
          rw [Fin.append_left]
          exact (h1.2 a).2
      rw [hflt, Finset.card_image_of_injective _ (Fin.castAdd_injective ω₁.1 ω₂.1),
        Finset.card_univ, Fintype.card_fin]
    have hpref_eq : confPermPrefix d l (insertConf ω u e) (insIdx ω.1 ω.2.1 u).val = confPerm ω₁ := by
      unfold confPermPrefix insertConf
      rw [hidx]
      have hmin : min ω₁.1 (ω.1 + 1) = ω₁.1 := min_eq_left (by simp [ω, concatTime]; omega)
      have hmap_eq : ∀ (h_le : ω₁.1 ≤ ω.1 + 1),
          ((List.finRange ω₁.1).reverse.map fun j : Fin ω₁.1 =>
            step d l ((⟨ω₁.1, by simp [ω, concatTime]⟩ : Fin (ω.1 + 1)).insertNth (α := fun _ => E d l) e ω.2.2
              ⟨j.val, lt_of_lt_of_le j.isLt h_le⟩)) =
          (List.finRange ω₁.1).reverse.map fun j : Fin ω₁.1 => step d l (ω₁.2.2 j) := by
        intro h_le
        refine List.map_congr_left fun j _ => ?_
        congr 1
        have hlt : (⟨j.val, by simp [ω, concatTime]; omega⟩ : Fin ω.1).castSucc <
            (⟨ω₁.1, by simp [ω, concatTime]⟩ : Fin (ω.1 + 1)) := by
          change j.val < ω₁.1; exact j.isLt
        have harg : (⟨j.val, lt_of_lt_of_le j.isLt h_le⟩ : Fin (ω.1 + 1)) =
            (⟨ω₁.1, by simp [ω, concatTime]⟩ : Fin (ω.1 + 1)).succAbove ⟨j.val, by simp [ω, concatTime]; omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
        rw [harg, Fin.insertNth_apply_succAbove]
        change Fin.append ω₁.2.2 ω₂.2.2 (Fin.castAdd ω₂.1 j) = ω₁.2.2 j
        exact Fin.append_left ω₁.2.2 ω₂.2.2 j
      have hgen : ∀ (k : ℕ) (hk : k = ω₁.1) (hle : k ≤ ω.1 + 1),
          ((List.finRange k).reverse.map fun j : Fin k =>
            step d l ((⟨ω₁.1, by simp [ω, concatTime]⟩ : Fin (ω.1 + 1)).insertNth (α := fun _ => E d l) e ω.2.2
              ⟨j.val, lt_of_lt_of_le j.isLt hle⟩)).prod = confPerm ω₁ := by
        rintro _ rfl hle
        rw [hmap_eq hle, list_reverse_finRange, List.map_map]; rfl
      exact hgen (min ω₁.1 (ω.1 + 1)) hmin (min_le_right _ _)
    have hperm_eq : confPerm (insertConf ω u e) = confPerm ω₂ * step d l e * confPerm ω₁ := by
      unfold confPerm insertConf
      rw [hidx]
      let r : Fin (ω.1 + 1) := ⟨ω₁.1, by simp [ω, concatTime]⟩
      let es' : Fin (ω.1 + 1) → E d l := r.insertNth (α := fun _ => E d l) e ω.2.2
      have hsplit_eq : netFwd d l (ω.1 + 1) es' = netFwd d l (ω₁.1 + (1 + ω₂.1))
          (Fin.append ω₁.2.2 (Fin.append (fun _ : Fin 1 => e) ω₂.2.2)) := by
        have hlen : ω.1 + 1 = ω₁.1 + (1 + ω₂.1) := by simp [ω, concatTime]; omega
        have hgen : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (f₁ : Fin n₁ → E d l) (f₂ : Fin n₂ → E d l),
            (∀ i : Fin n₁, f₁ i = f₂ (i.cast h)) → netFwd d l n₁ f₁ = netFwd d l n₂ f₂ := by
          intro n₁ n₂ h f₁ f₂ hf; subst h; congr 1; funext i; exact hf i
        refine hgen _ _ hlen es' _ fun i => ?_
        by_cases h1i : i.val < ω₁.1
        · have harg : i = r.succAbove ⟨i.val, by simp [ω, concatTime]; omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt r _ (by simpa [r, Fin.lt_def] using h1i)]; rfl
          have hL : es' i = ω₁.2.2 ⟨i.val, h1i⟩ := by
            dsimp only [es']; conv_lhs => rw [harg]
            rw [Fin.insertNth_apply_succAbove]
            change Fin.append ω₁.2.2 ω₂.2.2 (Fin.castAdd ω₂.1 ⟨i.val, h1i⟩) = _
            exact Fin.append_left _ _ _
          have hR : Fin.append ω₁.2.2 (Fin.append (fun _ : Fin 1 => e) ω₂.2.2) (i.cast hlen) = ω₁.2.2 ⟨i.val, h1i⟩ := by
            have hc : i.cast hlen = Fin.castAdd (1 + ω₂.1) ⟨i.val, h1i⟩ := by ext; rfl
            rw [hc, Fin.append_left]
          rw [hL, hR]
        · by_cases h2i : i.val = ω₁.1
          · have hir : i = r := Fin.ext h2i
            have hL : es' i = e := by dsimp only [es']; rw [hir, Fin.insertNth_apply_same]
            have hR : Fin.append ω₁.2.2 (Fin.append (fun _ : Fin 1 => e) ω₂.2.2) (i.cast hlen) = e := by
              have hc : i.cast hlen = Fin.natAdd ω₁.1 (Fin.castAdd ω₂.1 ⟨0, Nat.zero_lt_one⟩) := by
                ext; simp [h2i]
              rw [hc, Fin.append_right, Fin.append_left]
            rw [hL, hR]
          · have hgt : ω₁.1 < i.val := by omega
            have harg : i = r.succAbove ⟨i.val - 1, by simp [ω, concatTime]; omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc r _ (by simp [r, Fin.le_def]; omega)]
              ext; simp; omega
            have hL : es' i = ω₂.2.2 ⟨i.val - ω₁.1 - 1, by have := i.isLt; simp [ω, concatTime] at this; omega⟩ := by
              dsimp only [es']; conv_lhs => rw [harg]
              rw [Fin.insertNth_apply_succAbove]
              have hc : (⟨i.val - 1, by simp [ω, concatTime]; omega⟩ : Fin (ω₁.1 + ω₂.1)) =
                  Fin.natAdd ω₁.1 ⟨i.val - ω₁.1 - 1, by have := i.isLt; simp [ω, concatTime] at this; omega⟩ := by
                ext; simp; omega
              change Fin.append ω₁.2.2 ω₂.2.2 ⟨i.val - 1, _⟩ = _
              rw [hc, Fin.append_right]
            have hR : Fin.append ω₁.2.2 (Fin.append (fun _ : Fin 1 => e) ω₂.2.2) (i.cast hlen) =
                ω₂.2.2 ⟨i.val - ω₁.1 - 1, by have := i.isLt; simp [ω, concatTime] at this; omega⟩ := by
              have hc : i.cast hlen = Fin.natAdd ω₁.1 (Fin.natAdd 1 ⟨i.val - ω₁.1 - 1, by have := i.isLt; simp [ω, concatTime] at this; omega⟩) := by
                ext; simp; omega
              rw [hc, Fin.append_right, Fin.append_right]
            rw [hL, hR]
      rw [hsplit_eq, netFwd_append, netFwd_append]
      have h1e : netFwd d l 1 (fun _ : Fin 1 => e) = step d l e := by simp [netFwd, net]
      rw [h1e, mul_assoc]
    -- Conjugate by `τ := confPerm ω₁` and apply `cycle_cut_nextPinHitT`!
    let τ : Equiv.Perm (X d l) := confPerm ω₁
    let σ_u : Equiv.Perm (X d l) := τ * confPerm ω₂
    have hconj : τ * (confPerm ω₂ * step d l e * τ) * τ⁻¹ = σ_u * step d l e := by
      dsimp only [σ_u]; group
    let reidx : (X d l → Bool) ≃ (X d l → Bool) := Equiv.arrowCongr τ.symm (Equiv.refl Bool)
    dsimp only [f_u, g_hit]
    rw [← Equiv.sum_comp reidx]
    refine Finset.sum_le_sum fun ωp _ => ?_
    have hpm : pinMass d l q (reidx ωp) = pinMass d l q ωp := by
      unfold pinMass; exact Equiv.prod_comp τ (fun x => if ωp x then q else 1 - q)
    rw [hpm]
    split_ifs with hL hR
    · exact le_rfl
    · exfalso; apply hR
      simp only [sB, Set.mem_ofPred_eq] at hL
      change (confPermPrefix d l (insertConf ω u e) (insIdx ω.1 ω.2.1 u).val)⁻¹ e.1 ∈
          avoidSet d l (confPerm (insertConf ω u e)) (reidx ωp) ∨
        (confPermPrefix d l (insertConf ω u e) (insIdx ω.1 ω.2.1 u).val)⁻¹ (tip e) ∈
          avoidSet d l (confPerm (insertConf ω u e)) (reidx ωp) at hL
      rw [hpref_eq, hperm_eq] at hL
      have hconv (a : X d l) (ha : τ⁻¹ a ∈ avoidSet d l (confPerm ω₂ * step d l e * τ) (reidx ωp)) :
          a ∈ avoidSet d l (σ_u * step d l e) ωp := by
        simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, reidx,
          Equiv.arrowCongr_apply, Equiv.symm_symm] at ha ⊢
        have hcyc : cycleSet d l (σ_u * step d l e) a =
            (cycleSet d l (confPerm ω₂ * step d l e * τ) (τ⁻¹ a)).image τ := by
          have := cycleSet_conj d l (confPerm ω₂ * step d l e * τ) τ (τ⁻¹ a)
          simpa [hconj] using this
        rw [hcyc]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        exact ha z hz
      rcases hL with hL1 | hL2
      · exact cycle_cut_nextPinHitT σ_u ωp e (Or.inl rfl) (hconv e.1 hL1)
      · exact cycle_cut_nextPinHitT σ_u ωp e (Or.inr rfl) (hconv (tip e) hL2)
    · exact pinMass_nonneg hq0 hq1 ωp
    · exact le_rfl
  -- Integrate `hpt_ae` and time-shift back via `Prod.swap` + `concatTime (β - u)`!
  have hf_int : Integrable (fun p : TimedConf (E d l) × TimedConf (E d l) => f_u (concatTime u p))
      ((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))) :=
    Integrable.of_bound (hf_meas.comp (measurable_concatTime u)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        have h0 : 0 ≤ f_u (concatTime u p) :=
          Finset.sum_nonneg fun ωp _ => by split_ifs <;> [exact pinMass_nonneg hq0 hq1 ωp; exact le_rfl]
        have h1 : f_u (concatTime u p) ≤ 1 := by
          calc f_u (concatTime u p) ≤ ∑ ωp : X d l → Bool, pinMass d l q ωp :=
                Finset.sum_le_sum fun ωp _ => by split_ifs <;> [exact le_rfl; exact pinMass_nonneg hq0 hq1 ωp]
            _ = 1 := sum_pinMass d l q
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hg_meas : Measurable fun p : TimedConf (E d l) × TimedConf (E d l) =>
      g_hit (confPerm p.1 * confPerm p.2) := by
    have : (fun p : TimedConf (E d l) × TimedConf (E d l) => g_hit (confPerm p.1 * confPerm p.2)) =
        (fun ω => g_hit (confPerm ω)) ∘ concatTime (β - u) ∘ Prod.swap := by
      funext ⟨ω₁, ω₂⟩; simp [confPerm_concatTime]
    rw [this]
    exact (measurable_comp_confPerm g_hit).comp ((measurable_concatTime (β - u)).comp measurable_swap)
  have hg_int : Integrable (fun p : TimedConf (E d l) × TimedConf (E d l) => g_hit (confPerm p.1 * confPerm p.2))
      ((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      have h0 : 0 ≤ g_hit (confPerm p.1 * confPerm p.2) :=
        Finset.sum_nonneg fun ωp _ => by split_ifs <;> [exact pinMass_nonneg hq0 hq1 ωp; exact le_rfl]
      have h1 : g_hit (confPerm p.1 * confPerm p.2) ≤ 1 := by
        calc g_hit (confPerm p.1 * confPerm p.2) ≤ ∑ ωp : X d l → Bool, pinMass d l q ωp :=
              Finset.sum_le_sum fun ωp _ => by split_ifs <;> [exact le_rfl; exact pinMass_nonneg hq0 hq1 ωp]
          _ = 1 := sum_pinMass d l q
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hint_le := integral_mono_ae hf_int hg_int hpt_ae
  have hswap : MeasurePreserving Prod.swap
      ((poisMeasure (E d l) (β - u)).prod (poisMeasure (E d l) u))
      ((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))) :=
    Measure.measurePreserving_swap
  have hmp2 := measurePreserving_concatTime_pois (F := E d l) (sub_nonneg.mpr huβ.le) (sub_le_self β hu0.le)
  have hβeq : β - (β - u) = u := by ring
  rw [hβeq] at hmp2
  have hg_avg : (∫ p, g_hit (confPerm p.1 * confPerm p.2)
      ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u)))) = avg d l β g_hit := by
    rw [← hswap.map_eq, integral_map hswap.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    have hcomp : (fun p : TimedConf (E d l) × TimedConf (E d l) => g_hit (confPerm (Prod.swap p).1 * confPerm (Prod.swap p).2)) =
        fun p => g_hit (confPerm (concatTime (β - u) p)) := by
      funext ⟨ω₂, ω₁⟩; simp [confPerm_concatTime]
    rw [hcomp, ← integral_map hmp2.measurable.aemeasurable (measurable_comp_confPerm g_hit).aestronglyMeasurable,
      hmp2.map_eq, integral_poisMeasure_perm_eq_avg hβ0]
  have havg_le : avg d l β g_hit ≤ 2 * rT d l β q {e.1, tip e} := by
    let S : Finset (X d l) := {e.1, tip e}
    have hpt_σ (σ : Equiv.Perm (X d l)) : g_hit σ ≤
        ∑ x ∈ S, ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp S x then pinMass d l q ωp else 0 := by
      dsimp only [g_hit]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ωp _ => ?_
      have hnn : 0 ≤ pinMass d l q ωp := pinMass_nonneg hq0 hq1 ωp
      by_cases h : nextPinHitT d l σ ωp S e.1 ∨ nextPinHitT d l σ ωp S (tip e)
      · rw [ite_eq_left h]
        rcases h with h1 | h2
        · refine (Finset.single_le_sum (f := fun x => if nextPinHitT d l σ ωp S x then pinMass d l q ωp else 0)
            (fun x _ => by split_ifs <;> [exact hnn; exact le_rfl])
            (Finset.mem_insert_self e.1 {tip e})).trans_eq' (by simp [h1])
        · refine (Finset.single_le_sum (f := fun x => if nextPinHitT d l σ ωp S x then pinMass d l q ωp else 0)
            (fun x _ => by split_ifs <;> [exact hnn; exact le_rfl])
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self (tip e)))).trans_eq' (by simp [h2])
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hnn; exact le_rfl]
    have h1 := (avg_mono hβ0 hpt_σ).trans_eq (avg_sum S d l β _)
    have hrT_eq : (∑ x ∈ S, avg d l β fun σ =>
          ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp S x then pinMass d l q ωp else 0) =
        (S.card : ℝ) * rT d l β q S := by
      unfold rT
      have hpos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨e.1, Finset.mem_insert_self _ _⟩
      field_simp [hpos.ne']
    rw [hrT_eq] at h1
    have hrT_nn : 0 ≤ rT d l β q S := by
      unfold rT
      refine div_nonneg (Finset.sum_nonneg fun x _ => avg_nonneg hβ0 fun σ =>
        Finset.sum_nonneg fun ωp _ => by
          split_ifs
          · exact pinMass_nonneg hq0 hq1 ωp
          · exact le_rfl)
        (Nat.cast_nonneg _)
    have hcard_le : (S.card : ℝ) ≤ 2 := by
      have hc : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      exact_mod_cast hc
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_le hrT_nn)
  exact hle_sB.trans (hint_le.trans (hg_avg.le.trans havg_le))

private lemma isExposedRing_time_indep {d l : ℕ} (T : Finset (X d l)) {n : ℕ}
    (t₁ t₂ : Fin n → ℝ) (es : Fin n → E d l) (ωp : X d l → Bool) (r : Fin n) :
    isExposedRing d l T (⟨n, (t₁, es)⟩, ωp) r ↔ isExposedRing d l T (⟨n, (t₂, es)⟩, ωp) r :=
  Iff.rfl

private lemma measurableSet_isExposedRing_insert {d l : ℕ} (T : Finset (X d l)) (u : ℝ) (e : E d l) :
    MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) |
      isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)} := by
  have heq' : {ω : TimedConf (E d l) × (X d l → Bool) |
      isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)} =
      ⋃ ωp : X d l → Bool,
        {ωc : TimedConf (E d l) | isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} ×ˢ {ωp} := by
    ext ⟨ωc, ωp⟩; simp
  rw [heq']
  refine MeasurableSet.iUnion fun ωp => MeasurableSet.prod ?_ MeasurableSet.of_discrete
  rw [measurableSet_sigma_iff']; intro n
  have heq'' : Sigma.mk n ⁻¹' {ωc : TimedConf (E d l) |
      isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} =
      ⋃ r : Fin (n + 1), {p : (Fin n → ℝ) × (Fin n → E d l) | insIdx n p.1 u = r} ∩
        Prod.snd ⁻¹' {es : Fin n → E d l |
          isExposedRing d l T (⟨n + 1, (fun _ => 0, r.insertNth e es)⟩, ωp) r} := by
    ext ⟨t, es⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨insIdx n t u, rfl, ?_⟩
      exact (isExposedRing_time_indep T _ _ _ _ _).mp h
    · rintro ⟨r, hr, h⟩
      subst hr
      exact (isExposedRing_time_indep T _ _ _ _ _).mpr h
  rw [heq'']
  refine MeasurableSet.iUnion fun r => MeasurableSet.inter ?_ (measurable_snd MeasurableSet.of_discrete)
  exact ((measurable_insIdx_pair n).comp (measurable_const.prodMk measurable_fst))
    (MeasurableSet.of_discrete (s := {r}))

/-- Expected weighted count of exposed rings in `(t₁, t₂]`, bounded via Mecke–Slivnyak + cycle-cut. -/
theorem integral_exposed_rings_le {d l : ℕ} {β q t₁ t₂ C_r : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCr : 0 ≤ C_r) (T : Finset (X d l))
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_r)
    (w : ℝ → E d l → ℝ) (hw_cont : ∀ e : E d l, Continuous (fun u => w u e))
    (hw_nn : ∀ u e, 0 ≤ w u e) :
    let F (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
      ∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then w (ω.1.2.1 r) (ω.1.2.2 r) else 0
    Integrable F (jointMeasure d l β q) ∧
    (∫ ω, F ω ∂(jointMeasure d l β q)) ≤ (2 * C_r) * ∑ e : E d l, ∫ u in t₁..t₂, w u e := by
  intro F
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ.le
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  -- Fiber-wise measurability of the summand `H ωp ωc r`
  have hH_meas (ωp : X d l → Bool) (n : ℕ) (r : Fin n) :
      Measurable (fun p : (Fin n → ℝ) × (Fin n → E d l) =>
        ENNReal.ofReal (if t₁ < p.1 r ∧ p.1 r ≤ t₂ ∧ isExposedRing d l T (⟨n, p⟩, ωp) r
          then w (p.1 r) (p.2 r) else 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | t₁ < p.1 r} :=
      measurableSet_lt measurable_const ((measurable_pi_apply r).comp measurable_fst)
    have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | p.1 r ≤ t₂} :=
      measurableSet_le ((measurable_pi_apply r).comp measurable_fst) measurable_const
    have h3 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | isExposedRing d l T (⟨n, p⟩, ωp) r} := by
      -- Depends only on the finite tuple `p.2 : Fin n → E d l`!
      have heq : {p : (Fin n → ℝ) × (Fin n → E d l) | isExposedRing d l T (⟨n, p⟩, ωp) r} =
          Prod.snd ⁻¹' {es : Fin n → E d l | isExposedRing d l T (⟨n, (fun _ => 0, es)⟩, ωp) r} := by
        ext ⟨t, es⟩; rfl
      rw [heq]; exact measurable_snd MeasurableSet.of_discrete
    have hw_m : Measurable (fun p : (Fin n → ℝ) × (Fin n → E d l) => w (p.1 r) (p.2 r)) := by
      have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => w (p.1 r) (p.2 r)) =
          fun p => ∑ e : E d l, if p.2 r = e then w (p.1 r) e else 0 := by
        funext p
        rw [Finset.sum_eq_single (p.2 r)]
        · simp
        · intro e _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun e _ =>
        Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const)
          ((hw_cont e).measurable.comp ((measurable_pi_apply r).comp measurable_fst)) measurable_const
    exact Measurable.ite (h1.inter (h2.inter h3)) hw_m measurable_const
  have hF_meas : Measurable F := by
    have heq : F = fun ω => ∑ ωp : X d l → Bool, if ω.2 = ωp then F (ω.1, ωp) else 0 := by
      funext ⟨ωc, ωp⟩
      rw [Finset.sum_eq_single ωp]
      · simp
      · intro ωp' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun ωp _ => ?_
    refine Measurable.ite (measurable_snd (MeasurableSet.of_discrete (s := {ωp}))) ?_ measurable_const
    have hmeas_ωp : Measurable (fun ωc : TimedConf (E d l) => F (ωc, ωp)) := by
      refine measurable_from_sigma' fun n => ?_
      change Measurable (fun p : (Fin n → ℝ) × (Fin n → E d l) =>
        ∑ r : Fin n, if t₁ < p.1 r ∧ p.1 r ≤ t₂ ∧ isExposedRing d l T (⟨n, p⟩, ωp) r
          then w (p.1 r) (p.2 r) else 0)
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | t₁ < p.1 r} :=
        measurableSet_lt measurable_const ((measurable_pi_apply r).comp measurable_fst)
      have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | p.1 r ≤ t₂} :=
        measurableSet_le ((measurable_pi_apply r).comp measurable_fst) measurable_const
      have h3 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | isExposedRing d l T (⟨n, p⟩, ωp) r} := by
        have heq' : {p : (Fin n → ℝ) × (Fin n → E d l) | isExposedRing d l T (⟨n, p⟩, ωp) r} =
            Prod.snd ⁻¹' {es : Fin n → E d l | isExposedRing d l T (⟨n, (fun _ => 0, es)⟩, ωp) r} := by
          ext ⟨t, es⟩; rfl
        rw [heq']; exact measurable_snd MeasurableSet.of_discrete
      have hw_m : Measurable (fun p : (Fin n → ℝ) × (Fin n → E d l) => w (p.1 r) (p.2 r)) := by
        have heq' : (fun p : (Fin n → ℝ) × (Fin n → E d l) => w (p.1 r) (p.2 r)) =
            fun p => ∑ e : E d l, if p.2 r = e then w (p.1 r) e else 0 := by
          funext p
          rw [Finset.sum_eq_single (p.2 r)]
          · simp
          · intro e _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq']
        exact Finset.measurable_sum Finset.univ fun e _ =>
          Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_snd) measurable_const)
            ((hw_cont e).measurable.comp ((measurable_pi_apply r).comp measurable_fst)) measurable_const
      exact Measurable.ite (h1.inter (h2.inter h3)) hw_m measurable_const
    exact hmeas_ωp.comp measurable_fst
  have hF_nn (ω : TimedConf (E d l) × (X d l → Bool)) : 0 ≤ F ω :=
    Finset.sum_nonneg fun r _ => by split_ifs <;> [exact hw_nn _ _; exact le_rfl]
  -- Bound `∫⁻ ω, ENNReal.ofReal (F ω) ∂μ` via Mecke–Slivnyak!
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤
      ENNReal.ofReal ((2 * C_r) * ∑ e : E d l, ∫ u in t₁..t₂, w u e) := by
    have hprod_eq : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) =
        ∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
          ∫⁻ ωc, (∑ r : Fin ωc.1, ENNReal.ofReal (if t₁ < ωc.2.1 r ∧ ωc.2.1 r ≤ t₂ ∧ isExposedRing d l T (ωc, ωp) r
            then w (ωc.2.1 r) (ωc.2.2 r) else 0)) ∂(poisMeasure (E d l) β) := by
      unfold μ jointMeasure
      rw [lintegral_prod_symm (fun ω => ENNReal.ofReal (F ω)) (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
      unfold pinMeasure
      rw [lintegral_finset_sum_measure_mer]
      refine Finset.sum_congr rfl fun ωp _ => ?_
      have hmeas_dir : Measurable (fun y : X d l → Bool =>
          ∫⁻ x : TimedConf (E d l), ENNReal.ofReal (F (x, y)) ∂(poisMeasure (E d l) β)) :=
        (show Measurable (fun ω => ENNReal.ofReal (F ω)) from ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left'
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_dir]
      simp only [smul_eq_mul]
      congr 1
      refine lintegral_congr fun ωc => ?_
      dsimp only [F]
      exact ENNReal.ofReal_sum_of_nonneg fun r _ => by split_ifs <;> [exact hw_nn _ _; exact le_rfl]
    rw [hprod_eq]
    have hmecke (ωp : X d l → Bool) :=
      lintegral_poisMeasure_sum_rings (F := E d l) hβ
        (fun ωc r => ENNReal.ofReal (if t₁ < ωc.2.1 r ∧ ωc.2.1 r ≤ t₂ ∧ isExposedRing d l T (ωc, ωp) r
          then w (ωc.2.1 r) (ωc.2.2 r) else 0))
        (hH_meas ωp)
    have hLHS_rew : (∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
          ∫⁻ ωc, (∑ r : Fin ωc.1, ENNReal.ofReal (if t₁ < ωc.2.1 r ∧ ωc.2.1 r ≤ t₂ ∧ isExposedRing d l T (ωc, ωp) r
            then w (ωc.2.1 r) (ωc.2.2 r) else 0)) ∂(poisMeasure (E d l) β)) =
        ∑ e : E d l, ∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
          ∫⁻ u in Set.Ioo 0 β, ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
            isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
            then w u e else 0) ∂(poisMeasure (E d l) β) := by
      simp_rw [hmecke, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ωp _ => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => lintegral_congr fun ωc => ?_
      simp only [Fin.insertNth_apply_same]
    have hRHS_eq : ENNReal.ofReal ((2 * C_r) * ∑ e : E d l, ∫ u in t₁..t₂, w u e) =
        ∑ e : E d l, ENNReal.ofReal (2 * C_r) * ∫⁻ u in Set.Ioo t₁ t₂, ENNReal.ofReal (w u e) := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sum_of_nonneg fun e _ =>
        intervalIntegral.integral_nonneg h12 fun u _ => hw_nn u e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      rw [intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal
          ((hw_cont e).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Eventually.of_forall fun u => hw_nn u e)]
    rw [hLHS_rew, hRHS_eq]
    refine Finset.sum_le_sum fun e _ => ?_
    -- Pull `∑ ωp` inside `∫⁻ u in Ioo 0 β`!
    have hmeas_u (ωp : X d l → Bool) : Measurable (fun u : ℝ =>
        ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
          isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
          then w u e else 0) ∂(poisMeasure (E d l) β)) := by
      let H_ωp : (ωc : TimedConf (E d l)) → Fin ωc.1 → ENNReal := fun ωc r =>
        ENNReal.ofReal (if t₁ < ωc.2.1 r ∧ ωc.2.1 r ≤ t₂ ∧ isExposedRing d l T (ωc, ωp) r
          then w (ωc.2.1 r) (ωc.2.2 r) else 0)
      have heq_u : (fun u : ℝ =>
          ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
            isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
            then w u e else 0) ∂(poisMeasure (E d l) β)) =
          fun u => ENNReal.ofReal (Real.exp (-(Fintype.card (E d l) : ℝ) * β)) *
            ∫⁻ ωc, H_ωp (insertConf ωc u e) (insIdx ωc.1 ωc.2.1 u) ∂(rawPoisMeasure (E d l) β) := by
        funext u
        simp only [poisMeasure, lintegral_smul_measure, smul_eq_mul]
        congr 1
        refine lintegral_congr fun ωc => ?_
        dsimp only [H_ωp]
        simp only [Fin.insertNth_apply_same]
      rw [heq_u]
      exact measurable_const.mul (measurable_lintegral_rawPoisMeasure_insertConf β H_ωp (hH_meas ωp) e)
    simp_rw [← lintegral_const_mul _ (hmeas_u _)]
    rw [← lintegral_finset_sum_mer Finset.univ
      (fun ωp u => ENNReal.ofReal (pinMass d l q ωp) *
        ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
          isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
          then w u e else 0) ∂(poisMeasure (E d l) β))
      (fun ωp _ => measurable_const.mul (hmeas_u ωp))]
    rw [← lintegral_const_mul _ (show Measurable (fun u => ENNReal.ofReal (w u e)) from
      ENNReal.measurable_ofReal.comp (hw_cont e).measurable)]
    -- Restrict from `Ioo 0 β` to `Ioo t₁ t₂` (since the integrand vanishes outside `(t₁, t₂]`, and `{t₂}` has measure `0`!)
    have hae_le : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 β)),
        (∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
          ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
            isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
            then w u e else 0) ∂(poisMeasure (E d l) β)) ≤
        (Set.Ioo t₁ t₂).indicator (fun u => ENNReal.ofReal (2 * C_r) * ENNReal.ofReal (w u e)) u := by
      have hne_t2 : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 β)), u ≠ t₂ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact Real.volume_singleton)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_t2] with u hu hne2
      by_cases hu12 : u ∈ Set.Ioo t₁ t₂
      · rw [Set.indicator_of_mem hu12]
        have hcond : t₁ < u ∧ u ≤ t₂ := ⟨hu12.1, hu12.2.le⟩
        have hsum_eq : (∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
              ∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
                isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
                then w u e else 0) ∂(poisMeasure (E d l) β)) =
            ENNReal.ofReal (w u e) *
              μ {ω | isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)} := by
          let S_ex : Set (TimedConf (E d l) × (X d l → Bool)) :=
            {ω | isExposedRing d l T (insertConf ω.1 u e, ω.2) (insIdx ω.1.1 ω.1.2.1 u)}
          have hS_meas : MeasurableSet S_ex := measurableSet_isExposedRing_insert T u e
          have hμ_eq : μ S_ex = ∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) *
              poisMeasure (E d l) β {ωc | isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} := by
            unfold μ jointMeasure
            rw [Measure.prod_apply_symm hS_meas]
            unfold pinMeasure
            rw [lintegral_finset_sum_measure_mer]
            refine Finset.sum_congr rfl fun ωp _ => ?_
            rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_measure_prodMk_right hS_meas)]
            rfl
          rw [hμ_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ωp _ => ?_
          have hmeas_ex : MeasurableSet {ωc : TimedConf (E d l) |
              isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} := by
            have hpre : {ωc : TimedConf (E d l) |
                isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} =
                (fun ωc => (ωc, ωp)) ⁻¹' S_ex := by
              ext ωc; simp only [Set.mem_preimage, S_ex, Set.mem_ofPred_eq]
            rw [hpre]
            exact hS_meas.preimage (measurable_id.prodMk measurable_const)
          have hinner_eq : (∫⁻ ωc, ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
                isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
                then w u e else 0) ∂(poisMeasure (E d l) β)) =
              ENNReal.ofReal (w u e) *
                poisMeasure (E d l) β {ωc | isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} := by
            have hpt (ωc : TimedConf (E d l)) :
                ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
                  isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
                  then w u e else 0) =
                ENNReal.ofReal (w u e) *
                  ({ωc : TimedConf (E d l) | isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)}).indicator
                    (fun _ => (1 : ENNReal)) ωc := by
              set P := isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
              by_cases hex : P
              · have hmem : ωc ∈ {ωc : TimedConf (E d l) |
                    isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} := hex
                rw [Set.indicator_of_mem hmem, mul_one, ite_eq_left ⟨hcond.1, hcond.2, hex⟩]
              · have hnot : ωc ∉ {ωc : TimedConf (E d l) |
                    isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)} := hex
                rw [Set.indicator_of_notMem hnot, mul_zero,
                  ite_eq_right (fun h => hex h.2.2), ENNReal.ofReal_zero]
            simp_rw [hpt]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const hmeas_ex 1, one_mul]
          rw [hinner_eq]; ring
        rw [hsum_eq, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hprob := (prob_isExposedRing_insert_le hu.1 hu.2 hq0 hq1 T e).trans
          (mul_le_mul_of_nonneg_left (hrT_bd e) zero_le_two)
        exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hprob)
      · rw [Set.indicator_of_notMem hu12]
        have hnot : ¬ (t₁ < u ∧ u ≤ t₂) := by
          intro h; apply hu12; exact ⟨h.1, lt_of_le_of_ne h.2 hne2⟩
        refine le_of_eq (Finset.sum_eq_zero fun ωp _ => ?_)
        have h0 (ωc : TimedConf (E d l)) :
            ENNReal.ofReal (if t₁ < u ∧ u ≤ t₂ ∧
              isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)
              then w u e else 0) = 0 := by
          have hnf : ¬ (t₁ < u ∧ u ≤ t₂ ∧ isExposedRing d l T (insertConf ωc u e, ωp) (insIdx ωc.1 ωc.2.1 u)) :=
            fun h => hnot ⟨h.1, h.2.1⟩
          rw [ite_eq_right hnf, ENNReal.ofReal_zero]
        simp_rw [h0, lintegral_zero, mul_zero]
    refine (lintegral_mono_ae hae_le).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hsub : Set.Ioo t₁ t₂ ∩ Set.Ioo 0 β = Set.Ioo t₁ t₂ :=
      Set.inter_eq_left.mpr fun u hu => ⟨lt_of_le_of_lt ht1 hu.1, lt_of_lt_of_le hu.2 ht2⟩
    rw [hsub]
  -- Extract BOTH `Integrable F μ` and `∫ F ≤ RHS` from `hlint_le`!
  have hF_int : Integrable F μ := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ :=
      lintegral_congr fun ω => by rw [Real.eNorm_eq_ofReal (hF_nn ω)]
    rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn) hF_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans
    (ENNReal.toReal_ofReal (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun e _ => intervalIntegral.integral_nonneg h12 fun u _ => hw_nn u e))).le

end MeckeSlivnyak


end TothSubDust
