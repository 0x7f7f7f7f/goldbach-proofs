import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_Sync
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_C08_Split_SyncMeasure
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_SyncAve
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/C08/Split
Ported SyncProof.lean and the accompanying lemmas of
SyncQuad.lean and SyncInit.lean. Uses the verified Goldbach modules in place
of the original averaging and exchangeability imports. The conclusion is
the full alignment statement. Local aliases were expanded and measurable
threshold functions spelled out for the pinned toolchain.
See https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter
open scoped Topology

variable {A : Type*} [NormedRing A]

theorem via {x y z : A} {a b : ℝ}
    (h : ‖x - y‖ ≤ a) (h' : ‖y - z‖ ≤ b) : ‖x - z‖ ≤ a + b :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h h')

variable [StarRing A] [CStarRing A]

theorem norm_unit (u : unitary A) : ‖(u:A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (u:A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

theorem norm_id : ‖(1:A)‖ ≤ 1 := norm_unit 1

variable [NormedAlgebra ℝ A] [StarModule ℝ A]
  {g : ℕ → Bool}



namespace HasAvgOn
variable {f : ℕ → A} {x : A}

theorem left (a : A) (h : HasAvgOn g f x) :
    HasAvgOn g (fun i => a * f i) (a * x) :=
  h.map (ContinuousLinearMap.mul ℝ A a)

theorem right (h : HasAvgOn g f x) (a : A) :
    HasAvgOn g (fun i => f i * a) (x * a) :=
  h.map ((ContinuousLinearMap.mul ℝ A).flip a)

theorem map_star (h : HasAvgOn g f x) :
    HasAvgOn g (fun i => star (f i)) (star x) :=
  h.map (starL' ℝ).toContinuousLinearMap
end HasAvgOn

structure Near (g : ℕ → Bool) (x : ℕ → ℕ → A) (d : ℝ) : Prop where
  pos : ∀ {i}, g i → 0 < density g
  nonneg : 0 ≤ d
  small : d ≤ 1/512
  herm : ∀ {i j}, g i → g j → star (x i j) = x j i
  diag : ∀ {i}, g i → ‖x i i - 1‖ ≤ d
  defect : ∀ {i j k}, g i → g j → g k → ‖x i k - x i j * x j k‖ ≤ d

def gram (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  avgOn g (fun p => x i p * x p j)

def whitening (a : A) : A := 1 - (1/2 : ℝ) • (a - 1)

def step (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  let y := gram g x
  if g i ∧ g j then whitening (y i i) * y i j * whitening (y j j) else 1

theorem whitening_sq (a : A) :
    whitening a * whitening a = (1 + 1 - a) + (whitening a - 1) * (whitening a - 1) := by
  let b := whitening a
  have he : b + b = 1 + 1 - (a - 1) := by
    dsimp [b, whitening]
    rw [sub_add_sub_comm, ← add_smul]
    norm_num
  change b*b = _ + (b-1)*(b-1)
  calc
    _ = (b+b-1)+(b-1)*(b-1) := by noncomm_ring
    _ = _ := by rw [he]; noncomm_ring

variable [FiniteDimensional ℝ A]

namespace Near
variable {x : ℕ → ℕ → A} {d : ℝ} (h : Near g x d) {i j k : ℕ}
include h

theorem norm (hi : g i) (hj : g j) : ‖x i j‖ ≤ 2 := by
  have hdev : ‖x i j * x j i - 1‖ ≤ d + d :=
    via (by rw [norm_sub_rev]; exact h.defect hi hj hi) (h.diag hi)
  have hh := norm_le_norm_sub_add (x i j * x j i) 1
  rw [← h.herm hi hj, CStarRing.norm_self_mul_star, h.herm hi hj] at hh
  nlinarith only [hdev, hh, h.small, (norm_id (A := A))]

theorem has_gram (hi : g i) (hj : g j) :
    HasAvgOn g (fun p => x i p * x p j) ((gram g x) i j) :=
  HasAvgOn.of_bound (r := 2*2) (by norm_num) (h.pos hi)
    (fun _ hp => norm_mul_le_of_le (h.norm hi hp) (h.norm hp hj))

theorem gram_close (hi : g i) (hj : g j) : ‖(gram g x) i j - x i j‖ ≤ d := by
  rw [norm_sub_rev]
  exact ((HasAvgOn.const _).sub (h.has_gram hi hj)).norm_le_on
    (HasAvgOn.const d) (h.pos hi) (fun _ hp => h.defect hi hp hj)

theorem gram_norm (hi : g i) (hj : g j) : ‖(gram g x) i j‖ ≤ 3 := by
  linarith only [norm_le_norm_sub_add ((gram g x) i j) (x i j), h.norm hi hj,
    h.gram_close hi hj, h.small]

theorem gram_herm (hi : g i) (hj : g j) : star ((gram g x) i j) = (gram g x) j i := by
  refine HasAvgOn.uniq ((h.has_gram hi hj).map_star.congr ?_) (h.has_gram hj hi) (h.pos hi)
  intro p hp
  rw [star_mul, h.herm hi hp, h.herm hp hj]

theorem step_herm (hi : g i) (hj : g j) : star ((step g x) i j) = (step g x) j i := by
  simp only [step, ite_eq_left (And.intro hi hj), ite_eq_left (And.intro hj hi),
    whitening, star_mul, star_sub, star_one, star_smul, star_trivial,
    h.gram_herm hi hi, h.gram_herm hi hj, h.gram_herm hj hj, mul_assoc]

theorem white_close (hi : g i) : ‖whitening ((gram g x) i i) - 1‖ ≤ d := by
  rw [whitening, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [via (h.gram_close hi hi) (h.diag hi)]

theorem white_norm (hi : g i) : ‖whitening ((gram g x) i i)‖ ≤ 2 := by
  linarith only [norm_le_norm_sub_add (whitening ((gram g x) i i)) 1, norm_id (A := A),
    h.white_close hi, h.small]

theorem movement (hi : g i) (hj : g j) : ‖(step g x) i j - x i j‖ ≤ 10*d := by
  let l := whitening ((gram g x) i i)
  let r := whitening ((gram g x) j j)
  have h₁ : ‖(step g x) i j - l * (gram g x) i j‖ ≤ (2*3)*d := by
    have he : (step g x) i j - l * (gram g x) i j = l * (gram g x) i j * (r-1) := by
      simp only [step, ite_eq_left (And.intro hi hj), l, r, mul_sub, mul_one]
    rw [he]
    exact norm_mul_le_of_le (norm_mul_le_of_le (h.white_norm hi) (h.gram_norm hi hj))
      (h.white_close hj)
  have h₂ : ‖l * (gram g x) i j - (gram g x) i j‖ ≤ d*3 := by
    rw [show l * (gram g x) i j - (gram g x) i j = (l-1) * (gram g x) i j by rw [sub_mul, one_mul]]
    exact norm_mul_le_of_le (h.white_close hi) (h.gram_norm hi hj)
  exact (via (via h₁ h₂) (h.gram_close hi hj)).trans_eq (by ring)

theorem resid_left (hi : g i) (hj : g j) (hk : g k) :
    ‖x i k - (gram g x) i j * x j k‖ ≤ 3*d := by
  have hh : ‖x i j * x j k - (gram g x) i j * x j k‖ ≤ d*2 := by
    rw [norm_sub_rev, ← sub_mul]
    exact norm_mul_le_of_le (h.gram_close hi hj) (h.norm hj hk)
  exact (via (h.defect hi hj hk) hh).trans_eq (by ring)

theorem resid_right (hi : g i) (hj : g j) (hk : g k) :
    ‖x i k - x i j * (gram g x) j k‖ ≤ 3*d := by
  rw [← norm_star, star_sub, star_mul, h.herm hi hk, h.herm hi hj, h.gram_herm hj hk]
  exact h.resid_left hk hj hi

/-- Covariance/Schur complement calculation: the left-hand defect
is a mean of products of two small errors. -/
theorem schur (hi : g i) (hj : g j) (hk : g k) :
    ‖(gram g x) i k - (gram g x) i j * (1 + 1 - (gram g x) j j) * (gram g x) j k‖ ≤ 9*d^2 := by
  have ha : HasAvgOn g
      (fun p => (x i p - (gram g x) i j * x j p) * (x p k - x p j * (gram g x) j k))
      ((gram g x) i k - (gram g x) i j * (1 + 1 - (gram g x) j j) * (gram g x) j k) := by
    rw [mul_sub, mul_add, mul_one, sub_mul, add_mul, ← sub_add, ← sub_sub]
    refine ((((h.has_gram hi hk).sub ((h.has_gram hi hj).right ((gram g x) j k))).sub
      ((h.has_gram hj hk).left ((gram g x) i j))).add
      (((h.has_gram hj hj).left ((gram g x) i j)).right ((gram g x) j k))).congr ?_
    intro p _
    noncomm_ring
  exact ha.norm_le_on (HasAvgOn.const _) (h.pos hi) fun _ hp =>
    (norm_mul_le_of_le (h.resid_left hi hj hp) (h.resid_right hp hj hk)).trans_eq (by ring)

theorem step_defect (hi : g i) (hj : g j) (hk : g k) :
    ‖(step g x) i k - (step g x) i j * (step g x) j k‖ ≤ 72*d^2 := by
  let b l := whitening ((gram g x) l l)
  have aux : ‖(gram g x) i k - (gram g x) i j * (b j * b j) * (gram g x) j k‖ ≤ 18*d^2 := by
    rw [whitening_sq, mul_add, add_mul, ← sub_sub]
    exact (norm_sub_le ..).trans (add_le_add (h.schur hi hj hk)
      (norm_mul_le_of_le (norm_mul_le_of_le (h.gram_norm hi hj)
        (norm_mul_le_of_le (h.white_close hj) (h.white_close hj))) (h.gram_norm hj hk))
      |>.trans_eq (by ring))
  rw [show (step g x) i k - (step g x) i j * (step g x) j k =
      b i * ((gram g x) i k - (gram g x) i j * (b j * b j) * (gram g x) j k) * b k by
    simp only [step, ite_eq_left (And.intro hi hk), ite_eq_left (And.intro hi hj),
      ite_eq_left (And.intro hj hk), b, mul_sub, sub_mul, mul_assoc]]
  exact (norm_mul_le_of_le (norm_mul_le_of_le (h.white_norm hi) aux)
    (h.white_norm hk)).trans_eq (by ring)

theorem next : Near g (step g x) (d/2) := by
  have hd2 : 72*d^2 ≤ d/4 := by
    nlinarith only [h.nonneg, h.small]
  refine ⟨h.pos, by linarith only [h.nonneg], by linarith only [h.small],
    fun hi hj => h.step_herm hi hj, ?_, fun hi hj hk =>
      (h.step_defect hi hj hk).trans (by linarith only [h.nonneg, hd2])⟩
  intro i hi
  have small : ‖(step g x) i i - 1‖ ≤ 1/2 :=
    (via (h.movement hi hi) (h.diag hi)).trans (by linarith only [h.small])
  have err : ‖(step g x) i i - 1‖ ≤ 72*d^2 + 1/2 * ‖(step g x) i i - 1‖ := by
    conv_lhs =>
      rw [norm_sub_rev, show 1 - (step g x) i i =
        ((step g x) i i - (step g x) i i * (step g x) i i) + ((step g x) i i - 1) * ((step g x) i i - 1) by noncomm_ring]
    exact (norm_add_le ..).trans
      (add_le_add (h.step_defect hi hi hi) (norm_mul_le_of_le small le_rfl))
  linarith only [hd2, err]

end Near

def iter (g : ℕ → Bool) (x : ℕ → ℕ → A) : ℕ → ℕ → ℕ → A
  | 0 => x
  | n+1 => step g (iter g x n)

def fixed (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  limUnder atTop fun n => iter g x n i j

variable {x : ℕ → ℕ → A} {i j k : ℕ}

theorem iter_out (h : ¬(g i ∧ g j)) (n : ℕ) :
    iter g x (n+1) i j = 1 := by
  rw [iter, step]
  exact ite_eq_right h

theorem tendsto_iter_out (h : ¬(g i ∧ g j)) :
    Tendsto (fun n => iter g x n i j) atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp (by simp [iter_out h])

namespace Near
variable {d : ℝ} (h : Near g x d)
include h

theorem iter_near (n : ℕ) : Near g (iter g x n) (d*(1/2)^n) := by
  induction n with
  | zero => simpa [iter]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_one_div, iter]
    exact ih.next

theorem iter_bound (hx : ‖x i j‖ ≤ 2) (n : ℕ) :
    ‖iter g x n i j‖ ≤ 2 := by
  by_cases hij : g i ∧ g j
  · exact (h.iter_near _).norm hij.1 hij.2
  cases n with
  | zero => exact hx
  | succ n =>
    rw [iter_out hij]
    exact norm_id.trans (by norm_num)

theorem moves (hi : g i) (hj : g j) (n : ℕ) :
    dist (iter g x n i j) (iter g x (n+1) i j) ≤ 10*d * (1/2)^n := by
  rw [dist_comm, dist_eq_norm, iter, mul_assoc]
  exact (h.iter_near n).movement hi hj

theorem tendsto_iter (i j : ℕ) : Tendsto (fun n => iter g x n i j) atTop
    (𝓝 (fixed g x i j)) := by
  have hc : ∃ a, Tendsto (fun n => iter g x n i j) atTop (𝓝 a) := by
    by_cases hij : g i ∧ g j
    · let := FiniteDimensional.proper ℝ A
      exact cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric _ _ (by norm_num) (h.moves hij.1 hij.2))
    · exact ⟨1,tendsto_iter_out hij⟩
  obtain ⟨a,ha⟩ := hc
  rw [fixed, ha.limUnder_eq]
  exact ha

theorem fixed_close (hi : g i) (hj : g j) :
    ‖fixed g x i j - x i j‖ ≤ 20*d := by
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num)
    (h.moves hi hj) (h.tendsto_iter i j)).trans_eq (by ring)

theorem fixed_star (hi : g i) (hj : g j) :
    star (fixed g x i j) = fixed g x j i :=
  tendsto_nhds_unique ((h.tendsto_iter i j).star.congr
    (fun n => (h.iter_near n).herm hi hj)) (h.tendsto_iter j i)

omit h in
private theorem tendsto_err :
    Tendsto (fun n : ℕ => d*(1/2)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul d

theorem fixed_diag (hi : g i) : fixed g x i i = 1 := by
  have hd := le_of_tendsto_of_tendsto'
    ((h.tendsto_iter i i).sub tendsto_const_nhds).norm tendsto_err
    (fun n => (h.iter_near n).diag hi)
  simpa [sub_eq_zero] using hd

theorem fixed_cocycle (hi : g i) (hj : g j) (hk : g k) :
    fixed g x i k = fixed g x i j * fixed g x j k := by
  have hd := le_of_tendsto_of_tendsto'
    ((h.tendsto_iter i k).sub ((h.tendsto_iter i j).mul (h.tendsto_iter j k))).norm
    tendsto_err (fun n => (h.iter_near n).defect hi hj hk)
  simpa [sub_eq_zero] using hd

theorem fixed_unitary (i j : ℕ) : fixed g x i j ∈ unitary A := by
  by_cases hij : g i ∧ g j
  · obtain ⟨hi,hj⟩ := hij
    constructor <;> rw [h.fixed_star hi hj]
    · rw [← h.fixed_cocycle hj hi hj, h.fixed_diag hj]
    · rw [← h.fixed_cocycle hi hj hi, h.fixed_diag hi]
  · rw [fixed, (tendsto_iter_out hij).limUnder_eq]
    exact (unitary A).one_mem

end Near


/-! ### Equivariance -/

variable {g' : ℕ → Bool} {x' : ℕ → ℕ → A} {π : ℕ → ℕ}

theorem gram_eq (hp : π =ᶠ[atTop] id)
    (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j)) (i j : ℕ) :
    gram g' x' i j = gram g x (π i) (π j) := by
  have hd : density g' = density g :=
    avg_congr (by filter_upwards [hp] with p hp; rw [hg, hp]; rfl)
  unfold gram avgOn
  rw [hd]
  congr 1
  exact avg_congr (by filter_upwards [hp] with p hp; rw [hg, hx, hx, hp]; rfl)

theorem iter_eq (hp : π =ᶠ[atTop] id)
    (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j)) (n i j : ℕ) :
    iter g' x' n i j = iter g x n (π i) (π j) := by
  induction n generalizing i j with
  | zero => exact hx i j
  | succ n ih =>
    rw [iter, iter]
    simp only [step, hg, gram_eq hp hg ih]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
end
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter

/-- Threshold for eligible rows. -/
structure Threshold where
  val : ℝ
  pos : 0 < val
  small : 2*val ≤ 1/512

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]


/-! ### The rectangle defect and scores -/

def rect (i j k l : ℕ) (t : Grid (unitary A)) : ℝ :=
  dist (link i j k t) (link i j l t)

def row1 (i j k : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun l => rect i j k l t

def row2 (i j : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun k => row1 i j k t

def score (i : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun j => row2 i j t

theorem dist_unit_le (a b : unitary A) : dist a b ≤ 2 := by
  change dist (a:A) b ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add (norm_unit a) (norm_unit b)).trans (by norm_num))

theorem u_dist_left (a b c : unitary A) : dist (a*b) (a*c) = dist b c := by
  change dist ((a:A) * b) ((a:A) * c) = dist (b:A) c
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, CStarRing.norm_coe_unitary_mul]

theorem u_dist_right (a b c : unitary A) : dist (a*c) (b*c) = dist a b := by
  change dist ((a:A) * c) ((b:A) * c) = dist (a:A) b
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_coe_unitary]

theorem rect_eq (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l t = dist ((t (i,k))⁻¹ * t (i,l)) ((t (j,k))⁻¹ * t (j,l)) := by
  unfold rect link
  rw [← u_dist_left ((t (i,k))⁻¹), ← u_dist_right _ _ (t (j,l))]
  simp [mul_assoc, dist_comm]

section
variable (t : Grid (unitary A))

theorem norm_rect (i j k l : ℕ) : ‖rect i j k l t‖ ≤ 2 := by
  rw [rect, Real.norm_of_nonneg dist_nonneg]
  exact dist_unit_le ..

theorem norm_row1 (i j k : ℕ) : ‖row1 i j k t‖ ≤ 2 :=
  norm_avg_le (norm_rect t i j k)

theorem norm_row2 (i j : ℕ) : ‖row2 i j t‖ ≤ 2 :=
  norm_avg_le (norm_row1 t i j)

theorem norm_score (i : ℕ) : ‖score i t‖ ≤ 2 :=
  norm_avg_le (norm_row2 t i)

theorem has_row1 (i j k : ℕ) : HasAvg (fun l => rect i j k l t) (row1 i j k t) :=
  hasAvg (norm_rect t i j k)

theorem has_row2 (i j : ℕ) : HasAvg (fun k => row1 i j k t) (row2 i j t) :=
  hasAvg (norm_row1 t i j)

theorem has_score (i : ℕ) : HasAvg (fun j => row2 i j t) (score i t) :=
  hasAvg (norm_row2 t i)

theorem row1_nonneg (i j k : ℕ) : 0 ≤ row1 i j k t :=
  (hasAvg_const 0).le (has_row1 ..) (fun _ => dist_nonneg)

theorem score_nonneg (i : ℕ) : 0 ≤ score i t :=
  (hasAvg_const 0).le (has_score ..) fun _ =>
    (hasAvg_const 0).le (has_row2 ..) (fun _ => row1_nonneg ..)

theorem row2_le (i j : ℕ) : row2 i j t ≤ score i t + score j t := by
  refine (hasAvg_const _).le ((has_score t i).add (has_score t j)) fun p => ?_
  refine (has_row2 ..).le ((has_row2 ..).add (has_row2 ..)) fun k => ?_
  refine (has_row1 ..).le ((has_row1 ..).add (has_row1 ..)) fun l => ?_
  rw [rect_eq, rect_eq, rect_eq]
  exact dist_triangle_right _ _ _

end

/-! ### The initial kernel -/

def initial (t : Grid (unitary A)) (i j : ℕ) : A :=
  avg fun k => (link i j k t).val

section
variable (t : Grid (unitary A))

theorem norm_initial (i j : ℕ) : ‖initial t i j‖ ≤ 1 :=
  norm_avg_le (fun _ => norm_unit _)

theorem has_initial (i j : ℕ) :
    HasAvg (fun k => (link i j k t).val) (initial t i j) :=
  hasAvg (fun _ => norm_unit _)

theorem initial_star (i j : ℕ) : star (initial t i j) = initial t j i := by
  refine HasAvgOn.unique ((has_initial t i j).map_star.congr ?_) (has_initial ..)
  intro k _
  change ((link i j k t)⁻¹ : unitary A).val = _
  rw [link, mul_inv_rev, inv_inv]
  rfl

theorem initial_diag (i : ℕ) : initial t i i = 1 := by
  simpa [initial, link] using avg_const (1:A)

theorem initial_close (i j k : ℕ) : ‖(link i j k t).val - initial t i j‖ ≤ row1 i j k t :=
  ((hasAvg_const _).sub (has_initial ..)).norm_le (has_row1 ..)
    (fun _ => by rw [← dist_eq_norm]; exact le_rfl)

theorem initial_defect (i j k : ℕ) :
    ‖initial t i k - initial t i j * initial t j k‖ ≤ row2 i j t := by
  refine ((has_initial ..).sub ((has_initial ..).left _)).norm_le (has_row2 ..) fun p => ?_
  have he : (link i k p t).val = (link i j p t).val * (link j k p t).val :=
    congrArg Subtype.val (by simp [link, mul_assoc] :
      link i k p t = link i j p t * link j k p t)
  rw [he, ← sub_mul, CStarRing.norm_mul_coe_unitary]
  exact initial_close ..

end

/-! ### Eligible/good rows and corrected cocycle -/

variable (r : Threshold)

def eligible (i : ℕ) (t : Grid (unitary A)) : Bool :=
  decide (score i t ≤ r.val)

def freq (t : Grid (unitary A)) : ℝ :=
  density (eligible r · t)

def good (t : Grid (unitary A)) (i : ℕ) : Bool :=
  if 0 < freq r t then eligible r i t else false

section
variable (t : Grid (unitary A))

theorem good_iff (i : ℕ) : good r t i ↔ 0 < freq r t ∧ score i t ≤ r.val := by
  simp [good, eligible]

theorem initial_near : Near (good r t) (initial t) (2*r.val) := by
  have hd : 0 ≤ 2*r.val := mul_nonneg (by norm_num) r.pos.le
  refine ⟨?_, hd, r.small, fun _ _ => initial_star .., fun _ => ?_, ?_⟩
  · intro i hi
    have hf := ((good_iff ..).mp hi).1
    rw [show good r t = (eligible r · t) from funext fun j => ite_eq_left hf]
    exact hf
  · rwa [initial_diag, sub_self, norm_zero]
  · intro i j k hi hj _
    rw [two_mul]
    exact (initial_defect ..).trans ((row2_le ..).trans
      (add_le_add ((good_iff ..).mp hi).2 ((good_iff ..).mp hj).2))

theorem norm_freq : ‖freq r t‖ ≤ 1 :=
  norm_avg_le (fun _ => norm_bit _)

theorem fail_bound (i : ℕ) : 1 - bit (eligible r i t) ≤ score i t / r.val := by
  apply (le_div_iff₀ r.pos).mpr
  by_cases hi : score i t ≤ r.val
  · simpa [bit, eligible, hi] using score_nonneg t i
  · simpa [bit, eligible, hi] using le_of_not_ge hi

theorem bad_bound (i : ℕ) :
    1 - bit (good r t i) ≤ (1 - bit (eligible r i t)) + (1 - freq r t) := by
  by_cases hf : 0 < freq r t
  · rw [good, ite_eq_left hf]
    have hu : freq r t ≤ 1 := (le_abs_self _).trans (norm_freq ..)
    linarith
  · linarith only [hf, (bit_mem (good r t i)).1, (bit_mem (eligible r i t)).2]
end

def corrected (i j : ℕ) (t : Grid (unitary A)) : unitary A :=
  ⟨fixed (good r t) (initial t) i j, (initial_near ..).fixed_unitary ..⟩

section
variable (t : Grid (unitary A))

theorem corrected_cocycle {i j k : ℕ}
    (hi : good r t i) (hj : good r t j) (hk : good r t k) :
    corrected r i j t * corrected r j k t = corrected r i k t :=
  Subtype.ext ((initial_near ..).fixed_cocycle hi hj hk).symm

theorem corrected_off {i j : ℕ} (h : ¬ (good r t i ∧ good r t j)) :
    corrected r i j t = 1 :=
  Subtype.ext (tendsto_iter_out h).limUnder_eq

theorem corrected_close (i j k : ℕ) :
    dist (corrected r i j t) (link i j k t) ≤
      40*r.val + row1 i j k t + 2*((1-bit (good r t i))+(1-bit (good r t j))) := by
  by_cases h : good r t i ∧ good r t j
  · change dist (fixed _ _ _ _) _ ≤ _
    rw [dist_eq_norm]
    exact (via ((initial_near ..).fixed_close h.1 h.2)
      ((norm_sub_rev ..).trans_le (initial_close ..))).trans_eq (by
        rw [h.1, h.2]; change _ = _ + 2*((1-1)+(1-1)); ring)
  · refine (dist_unit_le ..).trans ?_
    have ho (b c : Bool) (h : ¬ (b ∧ c)) : 1 ≤ (1-bit b)+(1-bit c) := by
      cases b <;> cases c <;> norm_num [bit] at *
    linarith only [ho _ _ h, r.pos, row1_nonneg t i j k]

end

/-! ### Equivariance under finitary permutations -/

variable {p q : Equiv.Perm ℕ}

theorem link_shift (t : Grid (unitary A)) (i j k : ℕ) :
    link i j k (shift p q t) = link (p i) (p j) (q k) t := rfl

theorem rect_shift (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l (shift p q t) = rect (p i) (p j) (q k) (q l) t := rfl

theorem row1_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j k : ℕ) :
    row1 i j k (shift p q t) = row1 (p i) (p j) (q k) t :=
  avg_congr (by filter_upwards [hq] with l hl; rw [rect_shift, hl]; rfl)

theorem row2_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j : ℕ) :
    row2 i j (shift p q t) = row2 (p i) (p j) t :=
  avg_congr (by filter_upwards [hq] with k hk; rw [row1_shift hq, hk]; rfl)

theorem initial_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j : ℕ) :
    initial (shift p q t) i j = initial t (p i) (p j) :=
  avg_congr (by filter_upwards [hq] with k hk; rw [link_shift, hk]; rfl)

variable (hp : FinPerm p) (hq : FinPerm q) (t : Grid (unitary A))
include hp hq

theorem score_shift (i : ℕ) : score i (shift p q t) = score (p i) t :=
  avg_congr (by filter_upwards [hp] with j hj; rw [row2_shift hq, hj]; rfl)

theorem eligible_shift (i : ℕ) :
    eligible r i (shift p q t) = eligible r (p i) t := by
  rw [eligible, eligible, score_shift hp hq]

theorem freq_shift : freq r (shift p q t) = freq r t :=
  avg_congr (by filter_upwards [hp] with i hi; rw [eligible_shift r hp hq, hi]; rfl)

theorem good_shift (i : ℕ) : good r (shift p q t) i = good r t (p i) := by
  rw [good, good, freq_shift r hp hq, eligible_shift r hp hq]

theorem iter_shift (n i j : ℕ) :
    iter (good r (shift p q t)) (initial (shift p q t)) n i j =
      iter (good r t) (initial t) n (p i) (p j) :=
  iter_eq hp (good_shift r hp hq t) (initial_shift hq t) n i j

theorem corrected_shift (i j : ℕ) :
    corrected r i j (shift p q t) = corrected r (p i) (p j) t := by
  apply Subtype.ext
  simp only [corrected, fixed, iter_shift r hp hq]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
end
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset MeasureTheory

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]


theorem measurable_link (i j k : ℕ) :
    Measurable (link (K := unitary A) i j k) :=
  (measurable_pi_apply (i, k)).mul (measurable_pi_apply (j, k)).inv

theorem meas_bit : Measurable bit := measurable_of_finite _

theorem fp_one : FinPerm 1 := EventuallyEq.rfl

theorem fp_swap (i j : ℕ) : FinPerm (Equiv.swap i j) := by
  unfold FinPerm
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with _ hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

theorem fix_swap {s : Finset ℕ} {a b : ℕ} (ha : a ∉ s) (hb : b ∉ s) :
    ∀ i ∈ s, Equiv.swap a b i = i := by
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne
    (fun he => ha (he ▸ hi)) (fun he => hb (he ▸ hi))

namespace SymGrid
variable {μ : Measure (Grid (unitary A))} (hm : SymGrid μ)
include hm

theorem rows {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ p : Equiv.Perm ℕ, FinPerm p → (∀ i ∈ s, p i = i) →
      ∀ j t, f j (shift p 1 t) = f (p j) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ (fp_swap ..) fp_one, hf _ (fp_swap ..) (fix_swap ha hb)⟩

theorem cols {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ q : Equiv.Perm ℕ, FinPerm q → (∀ k ∈ s, q k = k) →
      ∀ l t, f l (shift 1 q t) = f (q l) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ fp_one (fp_swap ..), hf _ (fp_swap ..) (fix_swap ha hb)⟩

variable [IsProbabilityMeasure μ]

theorem sym_rect (i j k : ℕ) : SymSeq μ {k} 2 (rect i j k) := by
  refine ⟨fun _ _ => norm_rect .., fun _ =>
    ((measurable_link ..).dist (measurable_link ..)).aemeasurable,
    hm.cols (fun q _ hfix l t => ?_)⟩
  rw [rect_shift, hfix k (by simp)]
  rfl

theorem sym_row1 (i j : ℕ) : SymSeq μ ∅ 2 (row1 i j) :=
  ⟨fun _ _ => norm_row1 .., fun k => (hm.sym_rect i j k).meas_avg_real,
    hm.cols (fun _ hq _ _ _ => row1_shift hq ..)⟩

theorem sym_row2 (i : ℕ) : SymSeq μ {i} 2 (row2 i) := by
  refine ⟨fun _ _ => norm_row2 .., fun j => (hm.sym_row1 i j).meas_avg_real,
    hm.rows (fun p _ hfix j t => ?_)⟩
  rw [row2_shift fp_one, hfix i (by simp)]

theorem sym_score : SymSeq μ ∅ 2 score :=
  ⟨fun _ _ => norm_score .., fun i => (hm.sym_row2 i).meas_avg_real,
    hm.rows (fun _ hp _ _ _ => score_shift hp fp_one ..)⟩

theorem integral_row1 : ∫ t, row1 0 1 0 t ∂μ = defect μ :=
  (hm.sym_rect 0 1 0).integral_avg 1 (by decide)

theorem integral_score (i : ℕ) : ∫ t, score i t ∂μ = defect μ := by
  calc
    _ = ∫ t, score 0 t ∂μ := hm.sym_score.integral_eq (by simp) (by simp)
    _ = ∫ t, row2 0 1 t ∂μ := (hm.sym_row2 0).integral_avg 1 (by decide)
    _ = ∫ t, row1 0 1 0 t ∂μ := (hm.sym_row1 0 1).integral_avg 0 (by simp)
    _ = _ := hm.integral_row1

variable (r : Threshold)

theorem meas_eligible (i : ℕ) : AEMeasurable (eligible r i) μ := by
  have : Measurable fun x : ℝ => decide (x ≤ r.val) :=
    by
      have hh : Measurable (fun x : ℝ => if x ≤ r.val then true else false) :=
        measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
      simpa using hh
  exact this.comp_aemeasurable (hm.sym_score.meas i)

theorem sym_eligible : SymSeq μ ∅ 1 (fun i t => bit (eligible r i t)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_eligible r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (eligible_shift r hp fp_one ..))⟩

theorem meas_freq : AEMeasurable (freq r) μ :=
  (hm.sym_eligible r).meas_avg_real

theorem meas_good (i : ℕ) : AEMeasurable (fun t => good r t i) μ := by
  have h : Measurable fun x : ℝ × Bool => if 0 < x.1 then x.2 else false :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  exact h.comp_aemeasurable ((hm.meas_freq r).prodMk (hm.meas_eligible r i))

theorem sym_good : SymSeq μ ∅ 1 (fun i t => bit (good r t i)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_good r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (good_shift r hp fp_one ..))⟩

theorem int_bad (i : ℕ) : Integrable (fun t => 1 - bit (good r t i)) μ :=
  (integrable_const _).sub ((hm.sym_good r).int i)

theorem integral_bad (i : ℕ) :
    ∫ t, 1 - bit (good r t i) ∂μ ≤ 2*(defect μ / r.val) := by
  have ic : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have ie := (hm.sym_eligible r).int i
  have id : Integrable (freq r) μ :=
    .of_bound (hm.meas_freq r).aestronglyMeasurable _
      (.of_forall (fun _ => norm_freq ..))
  have he : ∫ t, freq r t ∂μ = ∫ t, bit (eligible r i t) ∂μ :=
    (hm.sym_eligible r).integral_avg i (by simp)
  have le : ∫ t, 1 - bit (eligible r i t) ∂μ ≤ defect μ / r.val := by
    rw [← hm.integral_score i, ← integral_div]
    exact integral_mono (ic.sub ie) ((hm.sym_score.int i).div_const _)
      (fun _ => fail_bound ..)
  calc
    _ ≤ ∫ t, (1 - bit (eligible r i t)) + (1 - freq r t) ∂μ :=
      integral_mono (hm.int_bad r i) ((ic.sub ie).add (ic.sub id))
        (fun _ => bad_bound ..)
    _ ≤ _ := by
      rw [integral_add (ic.sub' ie) (ic.sub' id), integral_sub ic id, he,
          ← integral_sub ic ie, two_mul]
      exact add_le_add le le

theorem sym_link (i j : ℕ) :
    SymSeq μ ∅ 1 (fun k t => (link i j k t).val) :=
  ⟨fun _ _ => norm_unit _, fun _ =>
    (measurable_subtype_coe.comp (measurable_link ..)).aemeasurable,
    hm.cols (fun _ _ _ _ _ => rfl)⟩

theorem meas_iter (n i j : ℕ) :
    AEMeasurable (fun t => iter (good r t) (initial t) n i j) μ := by
  induction n generalizing i j with
  | zero => exact (hm.sym_link i j).meas_avg
  | succ n ih =>
    let x i j (t : Grid (unitary A)) := iter (good r t) (initial t) n i j
    have bx (i j : ℕ) (t) : ‖x i j t‖ ≤ 2 :=
      (initial_near r t).iter_bound ((norm_initial ..).trans (by norm_num)) n
    have sym (i j : ℕ) : SymSeq μ {i,j} (1*(2*2))
        (fun k t => bit (good r t k) • (x i k t * x k j t)) := by
      refine ⟨?_, fun k => ((hm.sym_good r).meas k).smul ((ih i k).mul (ih k j)), ?_⟩
      · intro k t
        rw [norm_smul]
        exact mul_le_mul (norm_bit _) (norm_mul_le_of_le (bx ..) (bx ..))
          (norm_nonneg _) zero_le_one
      · refine hm.rows (fun p hp hfix k t => ?_)
        dsimp only [x]
        rw [good_shift r hp fp_one, iter_shift r hp fp_one, iter_shift r hp fp_one,
          hfix i (by simp), hfix j (by simp)]
    let y i j (t : Grid (unitary A)) :=
      gram (good r t) (iter (good r t) (initial t) n) i j
    have my (i j : ℕ) : AEMeasurable (y i j) μ :=
      (hm.sym_good r).meas_avg_real.inv.smul (sym i j).meas_avg
    have mw (i : ℕ) : AEMeasurable (fun t => whitening (y i i t)) μ :=
      aemeasurable_const.sub (((my i i).sub aemeasurable_const).const_smul (1/2:ℝ))
    have h : Measurable fun z : (Bool × Bool) × A =>
        if z.1.1 ∧ z.1.2 then z.2 else 1 :=
      measurable_snd.ite
        ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
          (measurableSet_eq_fun measurable_fst.snd measurable_const)) measurable_const
    exact h.comp_aemeasurable
      (((hm.meas_good r i).prodMk (hm.meas_good r j)).prodMk
        (((mw i).mul (my i j)).mul (mw j)))

theorem meas_corrected (i j : ℕ) :
    AEMeasurable (corrected r i j) μ := by
  have h : AEMeasurable (fun t => fixed (good r t) (initial t) i j) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hm.meas_iter r n i j)
      (.of_forall fun _ => (initial_near ..).tendsto_iter i j)
  exact h.subtype_mk

theorem integral_close :
    ∫ t, dist (corrected r 0 1 t) (link 0 1 0 t) ∂μ ≤
      40*r.val + defect μ + 8*(defect μ / r.val) := by
  have ia : Integrable (fun t => 40*r.val + row1 0 1 0 t) μ :=
    (integrable_const (40*r.val)).add ((hm.sym_row1 0 1).int 0)
  have ib : Integrable (fun t => 2*((1-bit (good r t 0))+(1-bit (good r t 1)))) μ :=
    ((hm.int_bad r 0).add (hm.int_bad r 1)).const_mul 2
  calc
    _ ≤ ∫ t, 40*r.val + row1 0 1 0 t + 2*((1-bit (good r t 0))+(1-bit (good r t 1))) ∂μ := by
      apply integral_mono _ (ia.add ib) (fun _ => corrected_close ..)
      exact .of_bound
        (((hm.meas_corrected r ..).dist (measurable_link ..).aemeasurable).aestronglyMeasurable)
        2 (.of_forall fun _ => by rw [Real.norm_of_nonneg dist_nonneg]; exact dist_unit_le ..)
    _ ≤ _ := by
      rw [integral_add ia ib, integral_add (integrable_const _) ((hm.sym_row1 0 1).int 0),
          integral_const, probReal_univ, one_smul, hm.integral_row1, integral_const_mul,
          integral_add (hm.int_bad r 0) (hm.int_bad r 1)]
      linarith only [hm.integral_bad r 0, hm.integral_bad r 1]


theorem alignment {ε : ℝ} (hr : r.val ≤ ε/64)
    (hdef : defect μ ≤ r.val ^ 2) : Nonempty (Alignment μ ε) := by
  have h1 : defect μ / r.val ≤ r.val :=
    (div_le_iff₀ r.pos).mpr (by simpa [sq] using hdef)
  have h2 : defect μ ≤ r.val := by nlinarith only [r.pos, r.small, hdef]
  -- Borel representatives
  let g (i : ℕ) := (hm.meas_good r i).mk _
  let z (i j : ℕ) := (hm.meas_corrected r i j).mk _
  have eg i : g i =ᵐ[μ] (fun t => good r t i) := (hm.meas_good r i).ae_eq_mk.symm
  have ez i j : z i j =ᵐ[μ] corrected r i j := (hm.meas_corrected r i j).ae_eq_mk.symm
  have mg i : Measurable (g i) := (hm.meas_good r i).measurable_mk
  refine ⟨⟨g, z, mg, fun i j => (hm.meas_corrected r i j).measurable_mk, ?_,?_,?_,?_,?_,?_⟩⟩
  · intro p q hp hq i
    filter_upwards [(hm p q hp hq).quasiMeasurePreserving.ae (eg i),
      eg (p i)] with t h h'
    rw [h,h',good_shift r hp hq]
  · intro p q hp hq i j
    filter_upwards [(hm p q hp hq).quasiMeasurePreserving.ae (ez i j),
      ez (p i) (p j)] with t h h'
    rw [h,h',corrected_shift r hp hq]
  · intro i j k
    filter_upwards [eg i,eg j,eg k,ez i j,ez j k,ez i k] with t hi hj hk hij hjk hik
    rw [hi,hj,hk,hij,hjk,hik]
    exact corrected_cocycle r t
  · intro i j
    filter_upwards [eg i,eg j,ez i j] with t hi hj hij
    rw [hi,hj,hij]
    exact corrected_off r t
  · let s := {t | g 0 t = false}
    have hs : MeasurableSet s := measurableSet_eq_fun (mg 0) measurable_const
    calc
      μ.real s = ∫ t, s.indicator (fun _ => (1:ℝ)) t ∂μ := by
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ t, 1 - bit (good r t 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [eg 0] with t ht
        rw [← ht]
        cases hf : g 0 t <;> simp [s, Set.indicator, hf, bit]
      _ ≤ ε := by linarith only [hm.integral_bad r 0, h1, hr, r.pos]
  · calc
      _ = ∫ t, dist (corrected r 0 1 t) (link 0 1 0 t) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ez 0 1] with t ht
        rw [ht]
      _ ≤ _ := by linarith only [hm.integral_close r, h1, h2, hr, r.pos]

end SymGrid

theorem unitary_alignable : Alignable (unitary A) := by
  intro ε hε
  let r : Threshold := ⟨min (1/1024) (ε/64), by positivity, by
    linarith [min_le_left (1/1024) (ε/64)]⟩
  refine ⟨r.val^2, pow_pos r.pos _, ?_⟩
  intro μ _ hm hdef
  exact hm.alignment r (min_le_right _ _) hdef

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
end

theorem Conjectures.Bsd.PortUnitaryAlignment : (by
  classical
  exact ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A], OAI.NumberTheory.BSD.RADCOM.Split.Exchange.Alignable (unitary A)) := by
  intro A _ _ _ _ _ _ _ _
  exact OAI.NumberTheory.BSD.RADCOM.Split.Exchange.unitary_alignable
