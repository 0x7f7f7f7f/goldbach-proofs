import Conjectures.SampleCompression.QuadraticBound.Query
import Conjectures.SampleCompression.QuadraticBound.WeightedScore
import Conjectures.SampleCompression.QuadraticBound.LeafAncestry

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ColumnStep

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy SampleCompression.LeafMove
  SampleCompression.Query SampleCompression.LeafAncestry SampleCompression.StepTails
  SampleCompression.Drift

variable {H J : Type*} [Fintype H] {n : ℕ} {g : Base n} {C : ℝ}
  {s : State H (Mask n)} {M L θ b B : ℝ}

def law (s : State H (Mask n)) : Law (Atom n H) where
  prob := atoms s
  nonneg := atoms_nonneg s
  total := by rw [Fintype.sum_prod_type]; exact s.total

def value (s : State H (Mask n)) (X : Atom n H → Bool) :=
  ∑ a, atoms s a * bit X a

variable [DecidableEq J] (F : Frame g J C s) (X : Atom n H → Bool)

def weightAt (a : Atom n H) :=
  atoms s a * LeafMove.residual (atoms s) F.f F.active (bit X) a

lemma small_mass (hg : gain (law s) F.f F.active X ≤ θ) :
    ∑ a, |weightAt F X a| ≤ θ := by
  simp only [weightAt,abs_mul,abs_of_nonneg (atoms_nonneg s _)]
  exact (deviation (law s) F.f F.active X).trans hg

lemma bounded {K : Kernel (Mask n) H} (guards : Guarded F K b) (a : Atom n H) :
    |weightAt F X a| ≤ 2 * refAt F K a := by
  rw [weightAt,abs_mul,abs_of_nonneg (atoms_nonneg s _)]
  by_cases h : F.active (F.f a) = true
  · exact (mul_le_of_le_one_right (atoms_nonneg s _)
      (centered_le (law s) F.f F.active X a)).trans (guards.upper a h)
  · rw [LeafMove.residual,ite_eq_right h,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) (positive F K guards.positive a).le

variable [Fintype J]

def increment (i : Fin n) (side : Bool) :=
  value (branch F i side).next X - value s X

def coeff (i : Fin n) := WeightedScore.dot (weightAt F X) (F.step i).z

theorem increment_eq (i : Fin n) (side : Bool) :
    increment F X i side = sign side (coeff F X i) := by
  have he : coeff F X i =
      ∑ a, atoms s a * (bit X a * (F.move i).x a.1 a.2) := by
    simp only [coeff,WeightedScore.dot,weightAt,mul_assoc]
    exact (interchange (law s) F.f F.active (bit X) (F.step i).z).symm
  rw [increment,value,value,← sum_sub_distrib,he]
  cases side
  · simp only [sign,Bool.false_eq_true,if_false,← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by rw [updated]; simp [sign]; ring
  · simp only [sign,if_true]
    exact sum_congr rfl fun a _ => by rw [updated]; simp [sign]; ring

lemma fair (i : Fin n) : (increment F X i true + increment F X i false)/2 = 0 := by
  simp [increment_eq,sign]

lemma jump (hp : 0 ≤ M) (hz : ∀ i a, |(F.step i).z a| ≤ M)
    (hg : gain (law s) F.f F.active X ≤ θ) (i : Fin n) (side : Bool) :
    |increment F X i side| ≤ M*θ := by
  rw [increment_eq,abs_sign]
  exact WeightedScore.jump hp (hz i) (small_mass F X hg)

def secondMoment := ∑ i, F.α.prob i *
  ((increment F X i true)^2 + (increment F X i false)^2)/2

theorem variance {K : Kernel (Mask n) H} (guards : Guarded F K b)
    (hp : 0 < M) (hz : ∀ i a, |(F.step i).z a| ≤ M)
    (hl : 0 ≤ L) (hL : log (2/θ) ≤ L) (hg : gain (law s) F.f F.active X ≤ θ) :
    secondMoment F X ≤ (n:ℝ)⁻¹ * (32*M^2*θ^2*(L+1)) := by
  have hv := WeightedScore.signed (positive F K guards.positive) hp hz
    (score_normalizes F K) hl hL (bounded F X guards) (small_mass F X hg)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (n:ℝ)⁻¹))
  rw [secondMoment,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [F.uniform,increment_eq,increment_eq]
  apply le_of_eq
  simp [sign,coeff]
  ring

theorem settled (good : FrozenBudget.Good F b B) (hp : 0 < B)
    (hl : 0 ≤ L) (hL : log (2/θ) ≤ L) (hg : gain (law s) F.f F.active X ≤ θ) :
    (∀ i, (increment F X i true + increment F X i false)/2 = 0) ∧
    (∀ i side, |increment F X i side| ≤ 12*B*θ) ∧
    secondMoment F X ≤ (n:ℝ)⁻¹ * (32*(12*B)^2*θ^2*(L+1)) := by
  obtain ⟨hw,K,guards⟩ := good
  have hz (i : Fin n) (a : Atom n H) : |(F.step i).z a| ≤ 12*B :=
    (FrozenBudget.score_size (g.local_valid F.close i a.1) hp (hw i) (a.1 i)).2
  exact ⟨fair F X,jump F X (by positivity) hz hg,variance F X guards (by positivity) hz hl hL hg⟩

theorem set_variance (good : FrozenBudget.Good F b B) (hp : 0 < B) :
    secondMoment F X ≤ (n:ℝ)⁻¹ * (64*(12*B)^2) := by
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hv := (settled F X good hp zero_le_one (by simpa using hl : log (2/1) ≤ 1)
    ((gain_le _ _ _ _).trans hl)).2.2
  linarith only [hv]

end SampleCompression.ColumnStep
end
