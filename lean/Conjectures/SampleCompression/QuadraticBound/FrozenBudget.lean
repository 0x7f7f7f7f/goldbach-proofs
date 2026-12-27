import Conjectures.SampleCompression.QuadraticBound.CoinEntropy

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.FrozenBudget

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges SampleCompression.GibbsBudget
  SampleCompression.Drift SampleCompression.InitialCost SampleCompression.LeafMove
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy

variable {n m k : ℕ} {H J : Type*} {b B C : ℝ}

lemma speed {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : x * (4 + log (1/x))^2 ≤ 16 := by
  have hs := sqrt_pos_of_pos hx
  have ht : √x ≤ 1 := by nlinarith [sq_sqrt hx.le]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hx.le] at hl
  have hlog : 0 ≤ 4 + log (1/x) := by
    rw [one_div,log_inv]
    linarith [log_nonpos hx.le hx']
  have he : 4 + log (1/x) ≤ 4 / √x := by
    rw [one_div,log_inv,div_eq_mul_inv]
    linarith only [hl,one_le_inv₀ hs |>.mpr ht]
  have hsq := pow_le_pow_left₀ hlog he 2
  rw [div_pow,sq_sqrt hx.le] at hsq
  nlinarith only [(le_div_iff₀ hx).mp hsq]

lemma grid_bounds {a x w ε L : ℝ} (ha : 0 < a) (hx : 0 < x) (hx' : x ≤ 1)
    (hr : x ≤ (11/10)*a) (hε : 0 ≤ ε)
    (hw : |w| ≤ ε * (x * (4 + log (1/x)))) (hl : 4 + log (1/x) ≤ L) :
    w^2 ≤ 18 * ε^2 * a ∧ |w| ≤ 2 * ε * L * a := by
  have hlog : 0 ≤ 4 + log (1/x) := by
    rw [one_div,log_inv]
    linarith [log_nonpos hx.le hx']
  constructor
  · have ht := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs,mul_pow,mul_pow] at ht
    have hs : x^2 * (4+log (1/x))^2 ≤ 18*a := by
      nlinarith only [mul_le_mul_of_nonneg_left (speed hx hx') hx.le,hr,ha]
    refine ht.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ε)]
  · refine hw.trans ?_
    have hm := mul_le_mul (show x ≤ 2*a by linarith) hl hlog (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hm hε]

lemma score_size {s a r u w : ℝ} (hc : Local s a r u) (hb : 0 < B) (hw : |w| ≤ B * a)
    (bit : Bool) : |ordinary r w bit| ≤ 2*B ∧ |score s a r w bit| ≤ 12*B := by
  have hr := hc.r_bounds
  have ht : |ordinary r w bit| ≤ 2*B := by
    cases bit with
    | true =>
      have hp := hc.rate_valid.1
      simp only [ordinary,if_true,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      nlinarith [hc.apos]
    | false =>
      have hp := sub_pos.mpr hc.rate_valid.2
      simp only [ordinary,Bool.false_eq_true,if_false,abs_neg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      have hu : a ≤ 2*(1-r) := by linarith [hc.upper]
      nlinarith
  have ha := abs_sub_le (score s a r w bit) (ordinary r w bit) 0
  simp only [sub_zero] at ha
  refine ⟨ht,?_⟩
  nlinarith [hc.score_gap bit w,hc.upper,mul_le_mul_of_nonneg_left hc.usmall (abs_nonneg w)]

variable [Fintype H] {g : Base n} {s : State H (Mask n)}

def frozen (F : Frame g J C s) : ℝ :=
  ∑ d, ∑ h, s.P d h * (if F.active (F.f (d,h)) then 0 else 1)

def activeCost (n : ℕ) (b B : ℝ) := (n:ℝ)⁻¹ * (8*(12*B)^2 * (b + log 2))

variable [DecidableEq J]

def Good (F : Frame g J C s) (b B : ℝ) : Prop :=
  (∀ i, |F.w i| ≤ B * g.a i) ∧ ∃ K, Guarded F K b

lemma frame_loss (F : Frame g J C s) (hb : 0 ≤ b) (hB : 0 < B) (hF : Good F b B) :
    F.loss ≤ activeCost n b B + (2*B)^2 * frozen F := by
  obtain ⟨hw,K,guard⟩ := hF
  have hm (i : Fin n) (d : Mask n) :=
    score_size (g.local_valid F.close i d) hB (hw i) (d i)
  have hz (i : Fin n) (x : Mask n × H) : |(F.step i).z x| ≤ 12*B :=
    (hm i x.1).2
  have hpos : 0 ≤ activeCost n b B :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg hb (log_nonneg (by norm_num))))
  have hatom (d : Mask n) (h : H) :
      ∑ i, F.α.prob i * (F.step i).loss (d,h) ≤
        activeCost n b B + (2*B)^2 * (if F.active (F.f (d,h)) then 0 else 1) := by
    by_cases hg : F.active (F.f (d,h)) = true
    · have he := leaf_mean F K hb guard (show 0 < 12*B by positivity) hz hg
      simp only [Step.loss,Frame.step,hg,if_true,F.uniform,← mul_sum,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · have he : ∑ i, F.α.prob i * (F.step i).loss (d,h) ≤ ∑ i, F.α.prob i * (2*B)^2 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
        have ht := pow_le_pow_left₀ (abs_nonneg _) (hm i d).1 2
        rw [sq_abs] at ht
        simp only [Step.loss,Frame.step,hg]
        exact ht
      rw [← sum_mul,F.α.total,one_mul] at he
      simp only [ite_eq_right hg,mul_one]
      linarith only [he,hpos]
  calc
    _ = ∑ d, ∑ h, s.P d h * ∑ i, F.α.prob i * (F.step i).loss (d,h) := by
      simp only [Frame.loss,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ d, ∑ h, s.P d h * (activeCost n b B + (2*B)^2 *
        (if F.active (F.f (d,h)) then 0 else 1)) :=
        sum_le_sum fun d _ => sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hatom d h) (s.P_nonneg d h)
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [show (∑ d, ∑ h, s.P d h * activeCost n b B) = activeCost n b B by
        simp only [← sum_mul,s.total,one_mul]]
      simp only [frozen,mul_sum,mul_left_comm ((2*B)^2)]

variable [Fintype J]

def safe (b B : ℝ) : {m : ℕ} → {s : State H (Mask n)} → Segment g J H C m s → Prop
  | _, _, .stop => True
  | _, _, .node F a c => Good F b B ∧ ∀ i, safe b B (a i) ∧ safe b B (c i)

def frozenTime : {m : ℕ} → {s : State H (Mask n)} → Segment g J H C m s → ℝ
  | _, _, .stop => 0
  | _, _, .node F a c =>
    frozen F + ∑ i, F.α.prob i * ((frozenTime (a i) + frozenTime (c i))/2)

theorem total_loss (T : Segment g J H C m s) (hb : 0 ≤ b) (hB : 0 < B)
    (ht : safe b B T) :
    T.loss ≤ m * activeCost n b B + (2*B)^2 * frozenTime T := by
  induction T with
  | @stop m s =>
    have hpos : 0 ≤ activeCost n b B :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg hb (log_nonneg (by norm_num))))
    simp only [Segment.loss,frozenTime,mul_zero,add_zero]
    positivity
  | @node m s F a c ha hc =>
    rw [safe] at ht
    obtain ⟨hf,hnext⟩ := ht
    have hs : ∑ i, F.α.prob i * (((a i).loss + (c i).loss)/2) ≤
        m * activeCost n b B + (2*B)^2 * ∑ i, F.α.prob i *
          ((frozenTime (a i) + frozenTime (c i))/2) := by
      have he : m * activeCost n b B = ∑ i, F.α.prob i * (m * activeCost n b B) := by
        rw [← sum_mul,F.α.total,one_mul]
      conv_rhs => lhs; rw [he]
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm ((2*B)^2),← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
      linarith only [ha i (hnext i).1,hc i (hnext i).2]
    rw [Segment.loss,frozenTime,Nat.cast_add,Nat.cast_one]
    linarith only [frame_loss F hb hB hf,hs]

variable {q r : Law H} {Y : H → Mask n} {a : Fin n → ℝ}

def costBound (n m k : ℕ) (b B C W : ℝ) :=
  8 * (m * activeCost n b B + (2*B)^2 * W) + 2 * rate C n * m * k

theorem stopped (J : Type*) [Fintype J] [DecidableEq J]
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hs : ∀ i, a i ≤ 51/100)
    (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h) (hv : VC Y k) :
    ∃ (p : H → ℝ) (K : Kernel H (Mask n)), ∀ (C b B : ℝ) (_ : 0 ≤ C) (_ : 0 ≤ b)
      (_ : 0 < B) (m : ℕ) (T : Segment (gibbsBase ha hs hr Y p) J H C m (start q ha K)),
      safe b B T →
      cellPotential q.prob r.prob (product a ha) (read Y) -
        costBound n m k b B C (frozenTime T) ≤ Tree.finish (Tree.value r (read Y)) T.tree := by
  obtain ⟨p,K,_,_,_,ht⟩ := segment_start J ha hs hq hr hv
  refine ⟨p,K,?_⟩
  intro C b B hC hb hB m T hT
  unfold costBound
  linarith only [ht C hC m T,total_loss T hb hB hT]

theorem first_stopped (J : Type*) [Fintype J] [DecidableEq J] (hr : ∀ h, 0 < r.prob h)
    (hc : VC Y k) {v : ℝ} (hv : 0 < v) (hv' : v < 1) (hs : v ≤ 51/100) :
    let ha : ∀ i, 0 < scalar n v i ∧ scalar n v i < 1 := fun _ => ⟨hv,hv'⟩
    ∃ (p : H → ℝ) (K : Kernel H (Mask n)), ∀ (C b B : ℝ) (_ : 0 ≤ C) (_ : 0 ≤ b)
      (_ : 0 < B) (m : ℕ) (T : Segment (gibbsBase ha (fun _ => hs) hr Y p) J H C m (start r ha K)),
      safe b B T →
      entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) -
        costBound n m k b B C (frozenTime T) ≤ Tree.finish (Tree.value r (read Y)) T.tree := by
  intro ha
  obtain ⟨p,K,ht⟩ := first_segment J hr hc hv hv' hs
  refine ⟨p,K,?_⟩
  intro C b B hC hb hB m T hT
  unfold costBound
  linarith only [ht C hC m T,total_loss T hb hB hT]

end SampleCompression.FrozenBudget
