import Conjectures.SampleCompression.QuadraticBound.ColumnStep

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GlobalStep

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy SampleCompression.LeafMove
  SampleCompression.LeafAncestry SampleCompression.StepTails SampleCompression.Drift
  SampleCompression.ColumnStep

abbrev Space {Z : Type*} (n : ℕ) (H : Z → Type*) := Σ c, Atom n (H c)

variable {n : ℕ} {Z J : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  {g : Z → Base n} {C : ℝ} {s : ∀ c, State (H c) (Mask n)} {M L θ b B : ℝ}

def mix (w : Law Z) (s : ∀ c, State (H c) (Mask n)) : Law (Space n H) where
  prob a := w.prob a.1 * atoms (s a.1) a.2
  nonneg a := mul_nonneg (w.nonneg _) (atoms_nonneg _ _)
  total := by
    rw [Fintype.sum_sigma]
    simpa only [← mul_sum,show ∀ c, ∑ i, atoms (s c) i = 1 from fun c => (law (s c)).total,
      mul_one] using w.total

variable (w : Law Z) (F : ∀ c, Frame (g c) J C (s c))
  (X : Space n H → Bool) (K : ∀ c, Kernel (Mask n) (H c))

def reference (x : Space n H) := w.prob x.1 * refAt (F x.1) (K x.1) x.2

def scoreAt (i : Fin n) (x : Space n H) := ((F x.1).step i).z x.2

lemma normalizes (t : Fin n → ℝ) :
    ∑ x, reference w F K x * ∏ i, (1 + t i * scoreAt F i x) = 1 := by
  rw [Fintype.sum_sigma]
  apply Eq.trans _ w.total
  refine sum_congr rfl fun c _ => ?_
  simp only [reference,scoreAt,mul_assoc,← mul_sum]
  rw [score_normalizes,mul_one]

def portion (c : Z) (i : Atom n (H c)) := X ⟨c,i⟩

variable [DecidableEq J]

def massAt (x : Space n H) := w.prob x.1 * weightAt (F x.1) (portion X x.1) x.2

def totalGain : ℝ :=
  ∑ c, w.prob c * Query.gain (law (s c)) (F c).f (F c).active (portion X c)

lemma density (guards : ∀ c, Guarded (F c) (K c) b) (x : Space n H) :
    |massAt w F X x| ≤ 2 * reference w F K x := by
  rw [massAt,abs_mul,abs_of_nonneg (w.nonneg _),reference,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bounded _ _ (guards _) _) (w.nonneg _)

lemma total_mass : ∑ x, |massAt w F X x| ≤ totalGain w F X := by
  rw [Fintype.sum_sigma,totalGain]
  refine sum_le_sum fun c _ => ?_
  simp only [massAt,abs_mul,abs_of_nonneg (w.nonneg _),← mul_sum]
  exact mul_le_mul_of_nonneg_left (small_mass _ _ le_rfl) (w.nonneg c)

variable [Fintype J]

def moveAll (i : Fin n) (side : Bool) (c : Z) := (branch (F c) i side).next

def change (i : Fin n) (side : Bool) :=
  ∑ c, w.prob c * increment (F c) (portion X c) i side

theorem actual (i : Fin n) (side : Bool) :
    change w F X i side =
      (∑ x, (mix w (moveAll F i side)).prob x * Query.bit X x) -
      (∑ x, (mix w s).prob x * Query.bit X x) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [mix,moveAll,ColumnStep.increment,ColumnStep.value,mul_assoc,← mul_sum,← mul_sub]
  rfl

theorem change_eq (i : Fin n) (side : Bool) :
    change w F X i side =
      sign side (WeightedScore.dot (massAt w F X) (scoreAt F i)) := by
  rw [change,WeightedScore.dot,Fintype.sum_sigma]
  cases side <;> simp only [massAt,scoreAt,increment_eq,sign,Bool.false_eq_true,
    if_false,if_true,← sum_neg_distrib,coeff,WeightedScore.dot,mul_assoc,← mul_sum]
  all_goals simp [sum_neg_distrib]

lemma fair (i : Fin n) : (change w F X i true + change w F X i false)/2 = 0 := by
  simp [change_eq,sign]

def variance := (n:ℝ)⁻¹ * ∑ i, ((change w F X i true)^2 + (change w F X i false)^2)/2

theorem bounds (hw : ∀ c, 0 < w.prob c) (guards : ∀ c, Guarded (F c) (K c) b)
    (hp : 0 < M) (hz : ∀ c i a, |((F c).step i).z a| ≤ M)
    (hl : 0 ≤ L) (hL : log (2/θ) ≤ L) (hg : totalGain w F X ≤ θ) :
    (∀ i side, |change w F X i side| ≤ M*θ) ∧
    variance w F X ≤ (n:ℝ)⁻¹ * (32*M^2*θ^2*(L+1)) := by
  have hr (a : Space n H) : 0 < reference w F K a :=
    mul_pos (hw _) (positive _ _ (guards _).positive _)
  have hs := (total_mass w F X).trans hg
  have hb (i : Fin n) (a : Space n H) : |scoreAt F i a| ≤ M := hz _ _ _
  constructor
  · intro i side
    rw [change_eq,abs_sign]
    exact WeightedScore.jump hp.le (hb i) hs
  · have hv := WeightedScore.signed hr hp hb (normalizes w F K)
      hl hL (density w F X K guards) hs
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hv) (by positivity)
    refine sum_le_sum fun i _ => ?_
    rw [change_eq,change_eq]
    apply le_of_eq
    simp [sign]

theorem settled (hw : ∀ c, 0 < w.prob c)
    (good : ∀ c, FrozenBudget.Good (F c) b B) (hp : 0 < B)
    (hl : 0 ≤ L) (hL : log (2/θ) ≤ L) (hg : totalGain w F X ≤ θ) :
    (∀ i side, |change w F X i side| ≤ 12*B*θ) ∧
    variance w F X ≤ (n:ℝ)⁻¹ * (32*(12*B)^2*θ^2*(L+1)) := by
  choose K guards using fun c => (good c).2
  have hz (c : Z) (i : Fin n) (a : Atom n (H c)) : |((F c).step i).z a| ≤ 12*B :=
    (FrozenBudget.score_size ((g c).local_valid (F c).close i a.1) hp
      ((good c).1 i) (a.1 i)).2
  exact bounds w F X K hw guards (by positivity) hz hl hL hg

end SampleCompression.GlobalStep
end
