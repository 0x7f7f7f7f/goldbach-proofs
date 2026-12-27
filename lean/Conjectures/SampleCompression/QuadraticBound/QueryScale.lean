import Conjectures.SampleCompression.QuadraticBound.GlobalQueries
import Conjectures.SampleCompression.QuadraticBound.FinishScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryScale

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.LeafMove SampleCompression.LeafAncestry
  SampleCompression.Drift SampleCompression.ColumnStep SampleCompression.GlobalStep
  SampleCompression.QueryBatch SampleCompression.GlobalQueries SampleCompression.Finish
  SampleCompression.StepTails

variable {n : ℕ} {Z J Y : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  {g : Z → Base n} {C₀ : ℝ} {s : ∀ c, State (H c) (Mask n)} {a b : ℝ}
  {C d L t R m : ℝ}

def prob (_ω : Fin n × Bool) := (n:ℝ)⁻¹ / 2

lemma nonneg (ω : Fin n × Bool) : 0 ≤ prob ω := by unfold prob; positivity

lemma total (hn : 0 < (n:ℝ)) : ∑ ω : Fin n × Bool, prob ω = 1 := by
  simp only [prob,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

variable (w : Law Z) (F : ∀ c, Frame (g c) J C₀ (s c)) (X : Space n H → Bool)
  [Fintype J] [DecidableEq J]

def output (side : Bool) (ω : Fin n × Bool) :=
  sign side (GlobalStep.change w F X ω.1 ω.2)

lemma center (side : Bool) : ∑ ω, prob ω * output w F X side ω = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [prob,output,change_eq,sign]
  cases side <;> simp

lemma variance_eq (side : Bool) :
    WalkTail.var prob (output w F X side) = GlobalStep.variance w F X := by
  rw [WalkTail.var,Fintype.sum_prod_type,GlobalStep.variance,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases side <;> simp [prob,output,sign] <;> ring

def scaleB (d L : ℝ) := 20 * (1/d^20) * L

section Numbers
variable (h : Scale C d L t R m n)

include h

lemma width_log (hm : m ≤ 2*d^2) : log (2 / theta d L m) ≤ 4*L := by
  have hd := h.dp
  have hl := h.lp
  have hw := h.mp
  have hv : 2 / theta d L m ≤ 4*d := by
    rw [theta,div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ hw]
    linarith only [hm,mul_le_mul_of_nonneg_left h.l1 (sq_nonneg d)]
  have he := log_le_log (by unfold theta; positivity) hv
  rw [log_mul (by norm_num) hd.ne'] at he
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h.log_le,h.l1]

omit h in
lemma rounded (d : ℕ) (hd : 1 ≤ d) (hR : 1 ≤ R) :
    (targetWidth d R : ℝ) ≤ 2*(d:ℝ)^2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := div_le_self (sq_nonneg (d:ℝ))
    (one_le_rpow hR (by norm_num : (0:ℝ) ≤ 1/10))
  have h₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ (d:ℝ)^2 / R^((1:ℝ)/10))
  rw [targetWidth]
  linarith only [h₁,h₂,one_le_pow₀ (n := 2) hd']

lemma variance_tick (hc : 20000000 ≤ C) :
    (n:ℝ)⁻¹ * (32*(12*scaleB d L)^2*(theta d L m)^2*(4*L+1)) ≤
      Finish.variance C d L m / 2 * tick d n := by
  have hn := h.np
  have hd := h.dp
  have hl := h.lp
  unfold Finish.variance scaleB tick
  field_simp
  have he : 2*32*(12*20:ℝ)^2*(4*L+1) ≤ C*L := by
    linarith only [h.l1,mul_le_mul_of_nonneg_right hc hl.le]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (theta d L m))]

lemma tickMoment (hc : 20000000 ≤ C)
    (jumps : ∀ i side, |GlobalStep.change w F X i side| ≤ 12*scaleB d L*theta d L m)
    (variance : GlobalStep.variance w F X ≤
      (n:ℝ)⁻¹ * (32*(12*scaleB d L)^2*(theta d L m)^2*(4*L+1))) (side : Bool) :
    ∑ ω, prob ω * exp (gamma d L * output w F X side ω -
        (gamma d L)^2 * (Finish.variance C d L m / 2 * tick d n)) ≤ 1 := by
  have hd := h.dp
  have hl := h.lp
  have hm := h.mp
  have ht : 0 < theta d L m := by unfold theta; positivity
  have hs : WalkTail.Step prob (output w F X side)
      (C*(1/d^20)*L*theta d L m) := by
    refine ⟨nonneg,total h.np,center _ _ _ _,?_⟩
    intro ω
    rw [output,abs_sign]
    apply (jumps _ _).trans
    unfold scaleB
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/d^20)*L*theta d L m),
      show 0 ≤ (1/d^20)*L*theta d L m by positivity]
  have hj : |gamma d L| * (C*(1/d^20)*L*theta d L m) ≤ 1 := by
    rw [abs_of_nonneg (by unfold gamma; positivity : 0 ≤ gamma d L)]
    exact h.jump
  have hv := hs.compensate hj 0 0
  simp only [zero_add,zero_sub,mul_zero,exp_zero,mul_neg,← sub_eq_add_neg] at hv
  refine le_trans ?_ hv
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (nonneg ω)
  rw [variance_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (variance.trans (variance_tick h hc))
    (sq_nonneg _)) _
end Numbers

section Synchronized
variable {u v : Frontier (Space n H) Y}
  {read : Y → Space n H → Bool} {rank : Y → ℕ} [DecidableEq Z] [DecidableEq (Space n H)]

omit [Fintype J] [DecidableEq J] in

theorem single_tick (h : Scale C d L t R m n) (hc : 20000000 ≤ C) (hm : m ≤ 2*d^2)
    (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read a b (theta d L m) u)
    (run : Batch rank (mix w s) Sigma.fst read a b (theta d L m) u v)
    (K : ∀ c, Kernel (Mask n) (H c)) (hk : ∀ c i j, 0 < (K c i).prob j)
    (step : ∀ c i, |(F c).w i| ≤ scaleB d L * (g c).a i)
    (checked : ∀ c x, u.act (inside u.f c x) = true →
      atoms (s c) x ≤ 2 * CoinEntropy.refAt (F c) (K c) x) :
    History.Bound prob
      (fun ω (y : Y × Bool) => output w (install F v) (read y.1) y.2 ω)
      (fun _ => Finish.variance C d L m / 2 * tick d n) (gamma d L) := by
  have hd := h.dp
  have hl := h.lp
  have hp := h.mp
  refine ⟨nonneg,total h.np,?_⟩
  intro y
  obtain ⟨hj,hv⟩ := step_bounds w F hw hs hu run (by unfold theta; positivity)
    (by unfold scaleB; positivity) (by positivity) (width_log h hm) K hk step checked y.1
  exact tickMoment w _ _ h hc hj hv _

theorem list_cost (h : Scale C d L t R m n)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read (t^290) b (theta d L m) u) :
    (u.E.length:ℝ)*(d*L) ≤ 2*t^290*m := by
  have hd := h.dp
  have hl := h.lp
  have hp := h.mp
  exact h.list_width (hu.cert.length (by unfold theta; positivity))

end Synchronized

end SampleCompression.QueryScale
end
