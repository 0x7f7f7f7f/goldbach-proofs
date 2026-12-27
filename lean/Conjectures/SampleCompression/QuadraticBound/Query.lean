import Conjectures.SampleCompression.QuadraticBound.LeafMove
import Conjectures.SampleCompression.QuadraticBound.TraceEntropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Query

open SampleCompression.Potential SampleCompression.Prices SampleCompression.LeafMove
  SampleCompression.Teaching.TraceEntropy Finset Real

variable {A J : Type*} [Fintype A] [DecidableEq J]

def bit (X : A → Bool) (a : A) : ℝ := if X a then 1 else 0

def probe (f : A → J) (active : J → Bool) (X : A → Bool) (a : A) : Bool :=
  if active (f a) then X a else false

def split (f : A → J) (active : J → Bool) (X : A → Bool) (a : A) :=
  (f a, probe f active X a)

def gain (p : Law A) (f : A → J) (active : J → Bool) (X : A → Bool) :=
  cond p f (probe f active X)

variable (p : Law A) (f : A → J) (active : J → Bool) (X : A → Bool)

lemma entropy_step :
    obs p (split f active X) = obs p f + gain p f active X := by
  unfold split gain Teaching.TraceEntropy.cond
  ring

lemma bit_mean (j : J) :
    mean p.prob f (bit X) j = conditional p f X j true := by
  rw [conditional,push_pair]
  simp only [mean,bit,normLaw,push,mass,cut,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun a _ => by cases X a <;> simp

lemma prob_sum {j : J} (hj : 0 < push p.prob f j) :
    conditional p f X j true + conditional p f X j false = 1 := by
  have he : ∑ b, conditional p f X j b = 1 := by
    simp only [conditional,push_pair,div_eq_mul_inv,← sum_mul]
    change mass (push (cut p.prob f j) X) / push p.prob f j = 1
    rw [mass_push]
    exact div_self hj.ne'
  simpa only [Fintype.sum_bool] using he

lemma bit_bounds (j : J) : 0 ≤ mean p.prob f (bit X) j ∧ mean p.prob f (bit X) j ≤ 1 := by
  rw [bit_mean]
  have h := conditional_sum p f X j
  rw [Fintype.sum_bool] at h
  exact ⟨conditional_nonneg _ _ _ _ _, le_trans
    (le_add_of_nonneg_right (conditional_nonneg p f X j false)) h⟩

lemma centered_le (a : A) : |residual p.prob f active (bit X) a| ≤ 1 := by
  obtain ⟨h,h'⟩ := bit_bounds p f X (f a)
  rw [LeafMove.residual]
  split
  · rw [bit]
    split <;> rw [abs_le] <;> constructor <;> linarith
  · simp

lemma active_coin {j : J} (hj : active j = true) (b : Bool) :
    conditional p f (probe f active X) j b = conditional p f X j b := by
  rw [conditional,conditional,push_pair,push_pair]
  congr 1
  exact sum_congr rfl fun a _ => by
    by_cases ha : f a = j <;> simp [cut,probe,ha,hj]

lemma frozen_coin {j : J} (hj : active j = false) :
    conditional p f (probe f active X) j true = 0 := by
  rw [conditional,push_pair]
  have h : push (cut p.prob f j) (probe f active X) true = 0 := by
    exact sum_eq_zero fun a _ => by
      by_cases ha : f a = j <;> simp [cut,probe,ha,hj]
  rw [h, zero_div]

lemma pointwise (a : A) (ha : 0 < p.prob a) :
    |residual p.prob f active (bit X) a| ≤ info p f (probe f active X) a := by
  rw [LeafMove.residual]
  split
  · next hj =>
      rw [← conditional_info _ _ _ ha,active_coin _ _ _ _ hj,
        show probe f active X a = X a by simp [probe,hj],bit_mean]
      have he := log_le_sub_one_of_pos (conditional_pos p f X ha)
      have hu := prob_sum p f X (push_pos p.nonneg f ha)
      have hp := conditional_nonneg p f X (f a) true
      have hn := conditional_nonneg p f X (f a) false
      cases e : X a <;> simp only [bit,e,Bool.false_eq_true,↓reduceIte] at he ⊢ <;>
        rw [abs_le] <;> constructor <;> linarith
  · rw [abs_zero]
    exact info_nonneg _ _ _ _

theorem deviation :
    ∑ a, p.prob a * |residual p.prob f active (bit X) a| ≤ gain p f active X := by
  rw [gain,← info_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (p.nonneg a).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (pointwise p f active X a h) h.le

variable [Fintype J]

theorem gain_eq :
    gain p f active X =
      ∑ j, push p.prob f j *
        (if active j then binEntropy (mean p.prob f (bit X) j) else 0) := by
  let Y := probe f active X
  have he : gain p f active X = ∑ j, push p.prob f j *
      ∑ b, conditional p f Y j b * (-log (conditional p f Y j b)) := by
    rw [gain, ← info_sum]
    have hf : (∑ a, p.prob a * info p f Y a) =
        ∑ a, p.prob a * (-log (conditional p f Y (f a) (Y a))) := by
      refine sum_congr rfl fun a _ => ?_
      rcases (p.nonneg a).eq_or_lt with h|h
      · simp [← h]
      rw [conditional_info _ _ _ h]
    rw [hf,← push_sum p.prob (fun a => (f a,Y a))
      (fun jb => -log (conditional p f Y jb.1 jb.2)),Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [conditional,push_pair]
    have hb := mass_mul_normLaw (push_nonneg (cut_nonneg p.nonneg f j) Y) b
    rw [normLaw,mass_push] at hb
    exact hb.symm
  rw [he]
  refine sum_congr rfl fun j _ => ?_
  rcases (push_nonneg p.nonneg f j).eq_or_lt with h|h
  · simp [← h]
  have ht := prob_sum p f Y h
  rw [Fintype.sum_bool,show conditional p f Y j false = 1 - conditional p f Y j true
    by linarith only [ht]]
  cases hj : active j
  · simp [Y,frozen_coin p f active X hj]
  · simp [Y,active_coin p f active X hj,bit_mean,binEntropy]

theorem gain_le : gain p f active X ≤ log 2 := by
  rw [gain_eq]
  calc
    _ ≤ ∑ j, push p.prob f j * log 2 := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (push_nonneg p.nonneg _ _)
      split
      · exact binEntropy_le_log_two
      · exact log_nonneg (by norm_num)
    _ = _ := by rw [push_sum,← sum_mul,p.total,one_mul]

lemma orthogonal (u : J → ℝ) (v : A → ℝ) :
    ∑ a, p.prob a * (u (f a) * LeafMove.residual p.prob f active v a) = 0 := by
  have h : ∑ j, u j * ∑ a, cut p.prob f j a * LeafMove.residual p.prob f active v a = 0 := by
    simp only [residual_center p.nonneg f active v,mul_zero,sum_const_zero]
  simp only [mul_sum] at h
  rw [sum_comm] at h
  simpa [cut,mul_left_comm] using h

lemma remove_mean (u v : A → ℝ) :
    ∑ a, p.prob a * (u a * LeafMove.residual p.prob f active v a) =
    ∑ a, p.prob a * (LeafMove.residual p.prob f active u a *
      LeafMove.residual p.prob f active v a) := by
  rw [← sub_eq_zero,← sum_sub_distrib,← orthogonal p f active (mean p.prob f u) v]
  refine sum_congr rfl fun a _ => ?_
  cases h : active (f a) <;> simp [LeafMove.residual,h]
  ring

lemma interchange (u v : A → ℝ) :
    ∑ a, p.prob a * (u a * LeafMove.residual p.prob f active v a) =
    ∑ a, p.prob a * (LeafMove.residual p.prob f active u a * v a) := by
  rw [remove_mean]
  simp_rw [mul_comm (LeafMove.residual p.prob f active u _)]
  rw [← remove_mean]

end SampleCompression.Query
end
