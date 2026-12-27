import Mathlib
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_Sync
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_C08_Split_SyncMeasure

/- Adapted from OpenAI openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD RADCOM C08 Split SyncQuad, SyncInit and SyncProof, Apache-2.0.
   Restrict the argument to row measurability and expectation bounds. -/
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange
section
variable {A : Type*} [NormedRing A]


variable [StarRing A] [CStarRing A]
private theorem norm_unit (u : unitary A) : ‖(u:A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (u:A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le


end
section
open Filter

/-- Threshold for eligible rows. -/
private structure Threshold where
  val : ℝ
  pos : 0 < val
  small : 2*val ≤ 1/512

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]



/-! ### The rectangle defect and scores -/

private def rect (i j k l : ℕ) (t : Grid (unitary A)) : ℝ :=
  dist (link i j k t) (link i j l t)

private def row1 (i j k : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun l => rect i j k l t

private def row2 (i j : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun k => row1 i j k t

private def score (i : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun j => row2 i j t

private theorem dist_unit_le (a b : unitary A) : dist a b ≤ 2 := by
  change dist (a:A) b ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add (norm_unit a) (norm_unit b)).trans (by norm_num))

private theorem u_dist_left (a b c : unitary A) : dist (a*b) (a*c) = dist b c := by
  change dist ((a:A) * b) ((a:A) * c) = dist (b:A) c
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, CStarRing.norm_coe_unitary_mul]

private theorem u_dist_right (a b c : unitary A) : dist (a*c) (b*c) = dist a b := by
  change dist ((a:A) * c) ((b:A) * c) = dist (a:A) b
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_coe_unitary]

private theorem rect_eq (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l t = dist ((t (i,k))⁻¹ * t (i,l)) ((t (j,k))⁻¹ * t (j,l)) := by
  unfold rect link
  rw [← u_dist_left ((t (i,k))⁻¹), ← u_dist_right _ _ (t (j,l))]
  simp [mul_assoc, dist_comm]

section
variable (t : Grid (unitary A))

private theorem norm_rect (i j k l : ℕ) : ‖rect i j k l t‖ ≤ 2 := by
  rw [rect, Real.norm_of_nonneg dist_nonneg]
  exact dist_unit_le ..

private theorem norm_row1 (i j k : ℕ) : ‖row1 i j k t‖ ≤ 2 :=
  norm_avg_le (norm_rect t i j k)

private theorem norm_row2 (i j : ℕ) : ‖row2 i j t‖ ≤ 2 :=
  norm_avg_le (norm_row1 t i j)

private theorem norm_score (i : ℕ) : ‖score i t‖ ≤ 2 :=
  norm_avg_le (norm_row2 t i)

private theorem has_row1 (i j k : ℕ) : HasAvg (fun l => rect i j k l t) (row1 i j k t) :=
  hasAvg (norm_rect t i j k)

private theorem has_row2 (i j : ℕ) : HasAvg (fun k => row1 i j k t) (row2 i j t) :=
  hasAvg (norm_row1 t i j)

private theorem has_score (i : ℕ) : HasAvg (fun j => row2 i j t) (score i t) :=
  hasAvg (norm_row2 t i)

private theorem row1_nonneg (i j k : ℕ) : 0 ≤ row1 i j k t :=
  (hasAvg_const 0).le (has_row1 ..) (fun _ => dist_nonneg)

private theorem score_nonneg (i : ℕ) : 0 ≤ score i t :=
  (hasAvg_const 0).le (has_score ..) fun _ =>
    (hasAvg_const 0).le (has_row2 ..) (fun _ => row1_nonneg ..)


end
variable (r : Threshold)

private def eligible (i : ℕ) (t : Grid (unitary A)) : Bool :=
  decide (score i t ≤ r.val)

private def freq (t : Grid (unitary A)) : ℝ :=
  density (eligible r · t)

private def good (t : Grid (unitary A)) (i : ℕ) : Bool :=
  if 0 < freq r t then eligible r i t else false

section
variable (t : Grid (unitary A))


private theorem norm_freq : ‖freq r t‖ ≤ 1 :=
  norm_avg_le (fun _ => norm_bit _)

private theorem fail_bound (i : ℕ) : 1 - bit (eligible r i t) ≤ score i t / r.val := by
  apply (le_div_iff₀ r.pos).mpr
  by_cases hi : score i t ≤ r.val
  · simpa [bit, eligible, hi] using score_nonneg t i
  · simpa [bit, eligible, hi] using le_of_not_ge hi

private theorem bad_bound (i : ℕ) :
    1 - bit (good r t i) ≤ (1 - bit (eligible r i t)) + (1 - freq r t) := by
  by_cases hf : 0 < freq r t
  · rw [good, ite_eq_left hf]
    have hu : freq r t ≤ 1 := (le_abs_self _).trans (norm_freq ..)
    linarith
  · linarith only [hf, (bit_mem (good r t i)).1, (bit_mem (eligible r i t)).2]
end


variable {p q : Equiv.Perm ℕ}

private theorem link_shift (t : Grid (unitary A)) (i j k : ℕ) :
    link i j k (shift p q t) = link (p i) (p j) (q k) t := rfl

private theorem rect_shift (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l (shift p q t) = rect (p i) (p j) (q k) (q l) t := rfl

private theorem row1_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j k : ℕ) :
    row1 i j k (shift p q t) = row1 (p i) (p j) (q k) t :=
  avg_congr (by filter_upwards [hq] with l hl; rw [rect_shift, hl]; rfl)

private theorem row2_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j : ℕ) :
    row2 i j (shift p q t) = row2 (p i) (p j) t :=
  avg_congr (by filter_upwards [hq] with k hk; rw [row1_shift hq, hk]; rfl)


variable (hp : FinPerm p) (hq : FinPerm q) (t : Grid (unitary A))
include hp hq

private theorem score_shift (i : ℕ) : score i (shift p q t) = score (p i) t :=
  avg_congr (by filter_upwards [hp] with j hj; rw [row2_shift hq, hj]; rfl)

private theorem eligible_shift (i : ℕ) :
    eligible r i (shift p q t) = eligible r (p i) t := by
  rw [eligible, eligible, score_shift hp hq]

private theorem freq_shift : freq r (shift p q t) = freq r t :=
  avg_congr (by filter_upwards [hp] with i hi; rw [eligible_shift r hp hq, hi]; rfl)

private theorem good_shift (i : ℕ) : good r (shift p q t) i = good r t (p i) := by
  rw [good, good, freq_shift r hp hq, eligible_shift r hp hq]


end
open Filter Finset MeasureTheory

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]



private theorem measurable_link (i j k : ℕ) :
    Measurable (link (K := unitary A) i j k) :=
  (measurable_pi_apply (i, k)).mul (measurable_pi_apply (j, k)).inv

private theorem meas_bit : Measurable bit := measurable_of_finite _

private theorem fp_one : FinPerm 1 := EventuallyEq.rfl

private theorem fp_swap (i j : ℕ) : FinPerm (Equiv.swap i j) := by
  unfold FinPerm
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with _ hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

private theorem fix_swap {s : Finset ℕ} {a b : ℕ} (ha : a ∉ s) (hb : b ∉ s) :
    ∀ i ∈ s, Equiv.swap a b i = i := by
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne
    (fun he => ha (he ▸ hi)) (fun he => hb (he ▸ hi))

namespace SymGrid
variable {μ : Measure (Grid (unitary A))} (hm : SymGrid μ)
include hm

private theorem rows {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ p : Equiv.Perm ℕ, FinPerm p → (∀ i ∈ s, p i = i) →
      ∀ j t, f j (shift p 1 t) = f (p j) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ (fp_swap ..) fp_one, hf _ (fp_swap ..) (fix_swap ha hb)⟩

private theorem cols {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ q : Equiv.Perm ℕ, FinPerm q → (∀ k ∈ s, q k = k) →
      ∀ l t, f l (shift 1 q t) = f (q l) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ fp_one (fp_swap ..), hf _ (fp_swap ..) (fix_swap ha hb)⟩

variable [IsProbabilityMeasure μ]

private theorem sym_rect (i j k : ℕ) : SymSeq μ {k} 2 (rect i j k) := by
  refine ⟨fun _ _ => norm_rect .., fun _ =>
    ((measurable_link ..).dist (measurable_link ..)).aemeasurable,
    hm.cols (fun q _ hfix l t => ?_)⟩
  rw [rect_shift, hfix k (by simp)]
  rfl

private theorem sym_row1 (i j : ℕ) : SymSeq μ ∅ 2 (row1 i j) :=
  ⟨fun _ _ => norm_row1 .., fun k => (hm.sym_rect i j k).meas_avg_real,
    hm.cols (fun _ hq _ _ _ => row1_shift hq ..)⟩

private theorem sym_row2 (i : ℕ) : SymSeq μ {i} 2 (row2 i) := by
  refine ⟨fun _ _ => norm_row2 .., fun j => (hm.sym_row1 i j).meas_avg_real,
    hm.rows (fun p _ hfix j t => ?_)⟩
  rw [row2_shift fp_one, hfix i (by simp)]

private theorem sym_score : SymSeq μ ∅ 2 score :=
  ⟨fun _ _ => norm_score .., fun i => (hm.sym_row2 i).meas_avg_real,
    hm.rows (fun _ hp _ _ _ => score_shift hp fp_one ..)⟩

private theorem integral_row1 : ∫ t, row1 0 1 0 t ∂μ = defect μ :=
  (hm.sym_rect 0 1 0).integral_avg 1 (by decide)

private theorem integral_score (i : ℕ) : ∫ t, score i t ∂μ = defect μ := by
  calc
    _ = ∫ t, score 0 t ∂μ := hm.sym_score.integral_eq (by simp) (by simp)
    _ = ∫ t, row2 0 1 t ∂μ := (hm.sym_row2 0).integral_avg 1 (by decide)
    _ = ∫ t, row1 0 1 0 t ∂μ := (hm.sym_row1 0 1).integral_avg 0 (by simp)
    _ = _ := hm.integral_row1

variable (r : Threshold)

private theorem meas_eligible (i : ℕ) : AEMeasurable (eligible r i) μ := by
  have : Measurable fun x : ℝ => decide (x ≤ r.val) := by
    rw [show (fun x : ℝ => decide (x ≤ r.val)) =
        (fun x : ℝ => if x ≤ r.val then true else false) by
      funext x
      by_cases hx : x ≤ r.val <;> simp [hx]]
    exact measurable_const.ite (measurableSet_le measurable_id measurable_const)
      measurable_const
  exact this.comp_aemeasurable (hm.sym_score.meas i)

private theorem sym_eligible : SymSeq μ ∅ 1 (fun i t => bit (eligible r i t)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_eligible r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (eligible_shift r hp fp_one ..))⟩

private theorem meas_freq : AEMeasurable (freq r) μ :=
  (hm.sym_eligible r).meas_avg_real

private theorem meas_good (i : ℕ) : AEMeasurable (fun t => good r t i) μ := by
  have h : Measurable fun x : ℝ × Bool => if 0 < x.1 then x.2 else false :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  exact h.comp_aemeasurable ((hm.meas_freq r).prodMk (hm.meas_eligible r i))

private theorem sym_good : SymSeq μ ∅ 1 (fun i t => bit (good r t i)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_good r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (good_shift r hp fp_one ..))⟩

private theorem int_bad (i : ℕ) : Integrable (fun t => 1 - bit (good r t i)) μ :=
  (integrable_const _).sub ((hm.sym_good r).int i)

private theorem integral_bad (i : ℕ) :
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


end SymGrid
end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
open OAI.NumberTheory.BSD.RADCOM.Split.Exchange

theorem Conjectures.Bsd.PortSyncExpectation : (by
  classical
  exact ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A], let T := OAI.NumberTheory.BSD.RADCOM.Split.Exchange.Grid (unitary A); let row := fun (t : T) (i j k : ℕ) => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun l => dist (OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j k t) (OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j l t)); let score := fun (t : T) (i : ℕ) => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun j => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun k => row t i j k)); let sel := fun (r : ℝ) (t : T) (i : ℕ) => decide (score t i ≤ r); let good := fun (r : ℝ) (t : T) (i : ℕ) => if 0 < OAI.NumberTheory.BSD.RADCOM.Split.Exchange.density (sel r t) then sel r t i else false; ∀ (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ], OAI.NumberTheory.BSD.RADCOM.Split.Exchange.SymGrid μ → ∀ r : ℝ, 0 < r → 2*r ≤ 1/512 → (∫ t, row t 0 1 0 ∂μ) = OAI.NumberTheory.BSD.RADCOM.Split.Exchange.defect μ ∧ ∀ i, AEMeasurable (fun t => good r t i) μ ∧ (∫ t, score t i ∂μ) = OAI.NumberTheory.BSD.RADCOM.Split.Exchange.defect μ ∧ (∫ t, 1 - OAI.NumberTheory.BSD.RADCOM.Split.Exchange.bit (good r t i) ∂μ) ≤ 2*(OAI.NumberTheory.BSD.RADCOM.Split.Exchange.defect μ / r)) := by
  classical
  intro A _ _ _ _ _ _ _ _ T row score sel good μ _ hm r hr hs
  let u : Threshold := ⟨r, hr, hs⟩
  exact ⟨hm.integral_row1, fun i => ⟨hm.meas_good u i, hm.integral_score i, hm.integral_bad u i⟩⟩
end
