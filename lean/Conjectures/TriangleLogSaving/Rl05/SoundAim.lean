import Conjectures.TriangleLogSaving.Rl05.Core

/- Adapted from Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z28Away,
   Z29WallMove and Z30RimCost for the smaller normalization of RL05. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {b : Base} {p : Ray} {z : ℂ} {R : Ruler b}

section
open Complex
variable {j : ℤ}

lemma Pointwise.alpha_ne (hs : Pointwise S b j) : (S.alpha j:ℂ) ≠ 0 := by
  have hh : 0 < S.alpha j := by
    have := S.g.scale_pos;have := S.g.logpos;have := hs.pos
    unfold Many.Spec.alpha
    positivity
  exact ofReal_ne_zero.mpr hh.ne'

lemma norm_order (h : Many.Bench S b j) (hs : Pointwise S b j) (x : X K) (hz : z ∈ tile j 4) :
    analyticOrderNatAt (tuned S j x) z = analyticOrderNatAt (S.bright x) z := by
  have hu : AnalyticAt ℂ (S.subject x) z := Many.localF_an S.hg S.d x (h.cell.close z hz).zone
  exact (analyticOrderNatAt_const_mul hu hs.alpha_ne).trans
    (analyticOrderNatAt_const_mul hu (Many.step_ne S.g.Q)).symm


lemma scope (h : Many.Bench S b j) (hs : Pointwise S b j) (x : X K) :
    Ruler.Scope (tickets S j x) (tuned S j x) j := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [mem_tickets h]
    apply and_congr_right
    intro hi
    rw [HasOcc,HasOcc,norm_order h hs x hi]
  · intro z hz he
    rw [norm_order h hs x hz]
    apply h.cell.table.order x z
    exact ⟨hz,by rw [S.scale_up,mul_eq_zero.mp he |>.resolve_left hs.alpha_ne,mul_zero]⟩
  intro z hz he
  rw [tune_conj h x hz,he,map_zero]

end

variable {j c q w : ℝ}

lemma get_sight (h : Many.Bench S b j) (hs : Pointwise S b j)
    (hz : p.1 ∈ tile j 4) (ha : ‖Osc.arrow p‖ ≤ 1) :
    ∃ q, Sight S b j p q := by
  obtain ⟨q,hq⟩ := single_cost (p := p) hz
  have hh : Many.Spec.loadRow p ≤ b.w 1000000000000 := by
    apply le_trans _ (b.le (by decide : (1:ℤ) ≤ 1000000000000))
    apply le_trans _ (h.fund.num (by norm_num : (3:ℝ) ≤ 10^80))
    unfold Many.Spec.loadRow;linarith
  obtain ⟨v,hv,he⟩ := hq.peak.attained
  exact ⟨q,⟨h.armed,hs.level,h.site _ hz,hz,hh,hq⟩,
    (show 1+q ≤ 163 by linarith [signal_le hz ha hv]).trans (h.fund.num (by norm_num)),ha⟩

lemma sight_row (h : Sight S b j p q) (hs : Pointwise S b j) (hr : r ∈ S.g.body) :
    ‖(trueCol S j p - basicCol S j p) r‖ ≤ b.w (-1199000) := by
  have hu := (S.aligned h.tip.site j).fit hs.ready.wide (h.tip.port h.small)
    (Many.axes_mem.mp (S.g.body_sub hr)).1.le (S.g.body_mem.mp hr).2.1
  have he := hu.trans (hs.ready.err h.tip.cheap' (by decide : (0:ℤ) ≤ 4))
  rw [glass_w] at he
  have ht : ‖S.leftCol j p r - rot S j j r • Osc.port j p (rho K r)‖ ≤ b.w (-1199000) := by
    rw [Many.Spec.leftCol,Many.Spec.col,rot,twistAt,Many.Spec.unitC,
      show S.η r*cis (j*rho K r) = S.spin j r by rfl,
      mul_left_comm (S.spin j r),mul_smul ((S.amp j:ℂ)⁻¹),← smul_sub,norm_smul,
      norm_inv,Many.Spec.amp_cast,inv_mul_eq_div]
    apply (div_le_div₀ (b.nn _) he (b.p _) hs.amp).trans
    rw [b.div];exact b.le (by decide)
  have hy := (norm_fst_le (S.leftCol j p r - rot S j j r • Osc.port j p (rho K r))).trans ht
  rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul] at hy
  exact hy

lemma Pointwise.bias_many (hs : Pointwise S b j) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096) :
    Mom (law K) m (S.bias b j) (b.w 41) := by
  let f := fun r => (S.peg b j r).1
  have he : ∀ r ∈ S.g.right, ‖f r‖ ≤ b.w 1200037 := fun r _ =>
    (norm_fst_le _).trans (hs.peg r)
  have hv := whirl_var he (mass_right hs.ready) (a := 40) (by decide)
  have hh := spoke_mom hw hm hl S.g.right_sub hv
  rw [show S.bias b j = spoke S.g S.g.right f from funext (stream_spoke S.g S.g.right (S.peg b j))]
  exact hh

lemma focus_main (hs : Pointwise S b j) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096)
    (c : ℝ) {u : Trio} (hu : ‖u‖ ≤ 1) :
    Mom (law K) m (fun x => pairing u (focus S j c x)) (b.w 3) := by
  let f := fun r => (scopeAt S j c u r).1
  have he : ∀ r ∈ S.g.body, ‖f r‖ ≤ b.w 1 := by
    intro r hr
    apply (norm_fst_le (scopeAt S j c u r)).trans
    rw [scopeAt,norm_smul,rot_norm hs.pos,one_mul]
    apply ((arrow_tame u).val _ (S.g.body_freq hr)).trans
    exact le_trans (show cap u ≤ 16 by unfold cap;linarith) (hs.rich.num (by norm_num))
  have hh := body_mom hw hm hl he
  simp_rw [focus_stream,stream_spoke]
  exact hh

lemma sight_aim (h : Sight S b j p q) (hs : Pointwise S b j) (hw : Weather b)
    (hm : 1 ≤ m) (hl : m ≤ 4096) :
    Mom (law K) m (Twist.aim S b j p) (b.w 43) := by
  have hh : ‖horiz p‖ ≤ b.w 1 := by
    rw [Real.norm_eq_abs]
    have he : 1+q ≤ b.w 1 := h.small
    exact (Osc.signal_horiz h.tip.cost.peak).trans (by linarith)
  exact (((hs.bias_many hw hm hl).const_mul (horiz p)).add
    (body_mom hw hm hl (fun _ hr => h.basic hr))).weak
    (b.add_le (b.mul_le hh le_rfl (b.nn 41) (k := 42) (by decide)) le_rfl (by decide) (by decide))

lemma sight_delta (h : Sight S b j p q) (hs : Pointwise S b j) (hw : Weather b) :
    Mom (law K) 8 (fun x => shot S j p x - Twist.aim S b j p x) (b.w (-1189998)) := by
  have he := h.tip.errX h.small
  rw [glass_w] at he
  have ht := body_mom hw (by decide : 1 ≤ 8) (by decide) (fun _ hr => sight_row h hs hr)
  refine mom_as ((he.add ht).weak (b.add (k := -1189998) (by decide) (by decide))) fun x => ?_
  rw [shot_eq S j p h.tip.site,Twist.aim,Many.Spec.prediction,← spoke_minus]
  change (S.shiftX j p x - horiz p * S.bias b j x) + _ = _
  ring

lemma arc_delta (hs : Pointwise S b j) (R : Ruler b) (c : ℝ) (hw : |w| ≤ R.q) (hr : r ∈ S.g.body) :
    ‖(basicCol S j (along ((c+w:ℝ):ℂ)) - bent S j c w) r‖ ≤ b.w (-176999) := by
  have hv : rho K r ∈ Osc.interval := S.g.body_freq hr
  have hh : |w*rho K r| ≤ R.q := by
    rw [abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hw
  rw [Pi.sub_apply,along_basic,bent,← mul_sub,norm_mul,norm_mul,Complex.norm_ofNat,rot_norm hs.pos,mul_one]
  refine (mul_le_mul_of_nonneg_left ((cis_cube (hh.trans R.q1)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hh 3)) zero_le_two).trans ?_
  rw [R.step,b.pow]
  exact b.mul_le b.w2 le_rfl (b.nn _) (by decide)
lemma arc_mom (hs : Pointwise S b j) (R : Ruler b) (c : ℝ) (hw : |w| ≤ R.q) :
    Mom (law K) 4096 (fun x => aim S b j (along ((c+w:ℝ):ℂ)) x - stretch (trio S b j c x) w)
      (b.w (-176997)) := by
  simp_rw [aim_minus]
  have he := body_mom (i := -176999) R.weather (by decide : 1 ≤ 4096) le_rfl (g := S.g)
    (f := basicCol S j (along ((c+w:ℝ):ℂ)) - bent S j c w) (fun _ hr => arc_delta hs R c hw hr)
  norm_num only [show (-176999:ℤ)+1+1 = -176997 by decide] at he
  exact he

lemma trio_main (h : Pointwise S b j) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096) (c : ℝ) :
    Mom (law K) m (trio S b j c) (b.w 46) := by
  have he := components (focus_ct S j c) (fun u hu => focus_main h hw hm hl c hu)
  have hh : Mom (law K) m (fun x => offset3 (S.bias b j x)) (b.w 41) := by
    refine (h.bias_many hw hm hl).via
      (((S.bias_ct b j).prodMk (continuous_const.prodMk continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
    simp [offset3,Prod.norm_def]
  exact (hh.add he).weak (b.add (by decide) (by decide))

lemma aim_main (h : Many.Bench S b j) (hs : Pointwise S b j) (hw : Weather b) (hz : z ∈ tile j 4) :
    Mom (law K) 4096 (aimCost S b j z) (b.w 46) ∧
      Mom (law K) 8 (missCost S b j z) (b.w (-1189997)) := by
  obtain ⟨s,h1⟩ := get_sight h hs hz (along_ok z)
  obtain ⟨t,h2⟩ := get_sight h hs hz (atop_ok z)
  exact ⟨(((sight_aim h1 hs hw (by decide : 1 ≤ 4096) le_rfl).to_norm).add
    (sight_aim h2 hs hw (by decide) le_rfl).to_norm).weak (b.add (by decide) (by decide)),
    ((sight_delta h1 hs hw).to_norm.add (sight_delta h2 hs hw).to_norm).weak (b.add (by decide) (by decide))⟩

end Twist.RL
end
