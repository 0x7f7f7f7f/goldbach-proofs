import Mathlib
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_Sync
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_SyncAve

/- Adapted from OpenAI openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD RADCOM C08 Split SyncQuad and SyncInit, Apache-2.0.
   Only the initial kernel and the averaging estimates are needed here. -/
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange
section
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


end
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


end
end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
open OAI.NumberTheory.BSD.RADCOM.Split.Exchange

theorem Conjectures.Bsd.PortSyncInitial : (by
  classical
  exact ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A], let near := fun (g : ℕ → Bool) (x : ℕ → ℕ → A) (d : ℝ) => (∀ i, g i = true → 0 < OAI.NumberTheory.BSD.RADCOM.Split.Exchange.density g) ∧ 0 ≤ d ∧ d ≤ 1/512 ∧ (∀ i j, g i = true → g j = true → star (x i j) = x j i) ∧ (∀ i, g i = true → ‖x i i - 1‖ ≤ d) ∧ ∀ i j k, g i = true → g j = true → g k = true → ‖x i k - x i j * x j k‖ ≤ d; let T := OAI.NumberTheory.BSD.RADCOM.Split.Exchange.Grid (unitary A); let row := fun (t : T) (i j k : ℕ) => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun l => dist (OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j k t) (OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j l t)); let score := fun (t : T) (i : ℕ) => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun j => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun k => row t i j k)); let sel := fun (r : ℝ) (t : T) (i : ℕ) => decide (score t i ≤ r); let good := fun (r : ℝ) (t : T) (i : ℕ) => if 0 < OAI.NumberTheory.BSD.RADCOM.Split.Exchange.density (sel r t) then sel r t i else false; let x := fun (t : T) (i j : ℕ) => OAI.NumberTheory.BSD.RADCOM.Split.Exchange.avg (fun k => (OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j k t).val); ∀ (r : ℝ), 0 < r → 2*r ≤ 1/512 → ∀ t : T, near (good r t) (x t) (2*r) ∧ ∀ i j k, ‖(OAI.NumberTheory.BSD.RADCOM.Split.Exchange.link i j k t).val - x t i j‖ ≤ row t i j k) := by
  classical
  intro A _ _ _ _ _ _ near T row score sel good x r hr hs t
  let u : Threshold := ⟨r, hr, hs⟩
  have p := initial_near u t
  exact ⟨⟨fun i hi => p.pos hi, p.nonneg, p.small, fun i j hi hj => p.herm hi hj,
    fun i hi => p.diag hi, fun i j k hi hj hk => p.defect hi hj hk⟩, initial_close t⟩
end
