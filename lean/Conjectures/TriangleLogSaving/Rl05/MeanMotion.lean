import Conjectures.TriangleLogSaving.Rl05.MeanShift

/- The lower bound on the amplitude is used at both arguments of the
   reciprocal. Compare Am15.Z12Gates and Am15.Z18AimLip. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j k l L T : ℝ}

lemma Pointwise.mid (hj : Pointwise S b j) : Many.Level S b j 1200035 := by
  refine ⟨by decide,by decide,(b.le (by decide)).trans hj.amp,?_⟩
  apply ((S.D_le _).trans hj.ready.cap).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hj.amp (b.nn _))
  rw [b.prod];exact b.le (by decide)

lemma Pointwise.gap (hj : Pointwise S b j) (hk : Pointwise S b k) (h : |j-k| ≤ 10) :
    ‖(S.amp j:ℂ)⁻¹ - (S.amp k:ℂ)⁻¹‖ ≤ b.w 73 := by
  rw [inv_cost hj.pos hk.pos]
  have hh := (div_le_iff₀ hj.pos).mpr (hj.mid.amp_gap hj.ready h)
  exact (div_le_div₀ (b.nn _) hh (b.p _) hk.amp).trans_eq
    (by rw [b.div];congr 1)

lemma Pointwise.peg_diff (hj : Pointwise S b j) (hk : Pointwise S b k) (h : |j-k| ≤ 10)
    {r : ℕ} (he : r ∈ S.g.right) :
    ‖(S.peg b j - S.peg b k) r‖ ≤ b.w 77 := by
  have hr := hj.ready
  simp only [Pi.sub_apply,Many.Spec.peg,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_le_iff,
    Many.Spec.den_eq hj.mid,Many.Spec.den_eq hk.mid]
  have h₁ := hj.gap hk h
  have h₂ : ‖(S.amp k:ℂ)⁻¹‖ ≤ b.w 1200035 := by
    rw [norm_inv,Many.Spec.amp_cast]
    exact ((inv_le_inv₀ hk.pos (b.p _)).mpr hk.amp).trans_eq (by rw [b.inv,neg_neg])
  have h₃ := (S.tag_lip he h).trans (b.mul_le (show 10*pot S.g.Q ≤ b.w 1 from
    le_trans (by linarith [pot_pos S.g.Q]) hr.cap)
    hr.rate hr.debt_nn (k := -2399998) (by decide))
  have h₄ := (S.tag_bound j r).trans hr.budget
  refine ⟨?_,b.nn _⟩
  rw [← sub_mul,show (S.amp j:ℂ)⁻¹*S.upperTag j r - (S.amp k:ℂ)⁻¹*S.upperTag k r =
    ((S.amp j:ℂ)⁻¹-(S.amp k:ℂ)⁻¹)*S.upperTag j r +
      (S.amp k:ℂ)⁻¹*(S.upperTag j r-S.upperTag k r) by ring]
  have h₅ := b.lift_mul h₁ h₄ (k := 74) (by decide)
  have h₆ := b.lift_mul h₂ h₃ (k := 74) (by decide)
  exact b.lift_mul (b.lift_add h₅ h₆ (k := 75) (by decide) (by decide))
    ((show ‖(2:ℂ)‖ = 2 by norm_num).trans_le b.w2) (by decide)

lemma Pointwise.bias_diff (hj : Pointwise S b j) (hk : Pointwise S b k) (h : |j-k| ≤ 10) :
    Mom (law K) 8 (fun x => S.bias b j x - S.bias b k x) (b.w (-1199900)) := by
  have hr := hj.ready
  let s : Scale := ⟨b,1,le_rfl⟩
  have ht := hr.stream (z := s) S.g.right_sub S.g.right_cost (f := S.peg b j-S.peg b k)
    (fun _ he => s.cast (hj.peg_diff hk h he))
  rw [show stream S.g S.g.right (S.peg b j-S.peg b k) = _ from
    funext (stream_sub S.g.right (S.peg b j) (S.peg b k) (q := S.g))] at ht
  exact ht.fst.weak ((s.w0 _).trans_le (b.le (by decide)))

variable {a i e : ℤ}

lemma flat_half (h : Many.Bench S b j) (h' : Many.Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (hb : b.w 2300000 ≤ T)
    (hj : Many.Level S b j a) (hk : Many.Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    let k := j+halfStep l
    Mom (law K) 2 (fun x => S.focus b j j (flatWave j T l L) x + S.focus b k k (flatWave k T l L) x)
      (b.w (e+30)) := by
  let k := j+halfStep l
  let m := move (halfStep l)
  let f := flatWave j T l L
  let g := flatWave k T l L
  have hf := weigh_wave j ht hl ha
  have hg := weigh_wave k ht hl ha
  have hm := move_mp j (horizon b) (halfStep l)
  have hleft := h.cell.jump hf b
  have hc := (h'.cell.jump hg b).shift hm
  have hh : Mom (law K) 2 (fun x =>
      (S.focus b j j f x+S.focus b j j f x)+(S.focus b k k g x+S.focus b k k g x))
      (b.w (e+30)) := by
    refine (h.fund.single (hl.trans ha) j).apply (hleft.plus hc) (by decide) (i := e+3) ?_ (by omega)
    filter_upwards [h.ae,hm.quasiMeasurePreserving.ae h'.ae] with p hp hp'
    have hw := hp.1.jump_move hp'.1 hj hk hp.2 hr he hi
    have hs := hp'.1.jump_size hk hp'.2
    rw [soft_move] at hs
    have h₁ := hw.face (h.fund.front hf p) (soft_basic L p)
    have h₂ := hs.face (fund_front h.fund ht hl ha j p hb) (soft_basic L p)
    exact (h₁.join_faces h₂).weak (b.pair (alone_nn (zero_le_two.trans (hl.trans ha)) _ _) (by omega) (by omega))
  dsimp only
  apply Mom.halve
  convert hh using 1
  funext x
  exact add_add_add_comm _ _ _ _

def flatAlign (S : Many.Spec K) (j T l L : ℝ) (x : X K) :=
    let k := j+halfStep l
    S.mean j (flatWave j T l L) x + S.mean k (flatWave k T l L) x

lemma flat_align (h : Many.Bench S b j) (h' : Many.Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (hb : b.w 2300000 ≤ T) (hu : L ≤ b.w 3000000)
    (hj : Many.Level S b j a) (hk : Many.Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    Mom (law K) 2 (flatAlign S j T l L) (b.w (e+40)) := by
  have hm := flat_half h h' ht hl ha hb hj hk hr he hi he'
  have hx := (h.mean_error (weigh_wave j ht hl ha) hu hj).short
  have hy := (h'.mean_error (weigh_wave _ ht hl ha) hu hk).short
  have hw := hx.add hy
  simp only [sub_add_sub_comm] at hw
  exact (hm.via_diff hw).weak
    (b.add_le le_rfl (b.add (k := -390000000) (by decide) (by decide)) (by omega) (by omega))

lemma flat_align_small (h : Many.Bench S b j) (h' : Many.Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (hb : b.w 2300000 ≤ T) (hu : L ≤ b.w 3000000)
    (hj : Pointwise S b j) (hk : Pointwise S b (j+halfStep l)) :
    Mom (law K) 2 (flatAlign S j T l L) (b.w (-999960)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := flat_align h h' ht hl ha hb hu hj.mid hk.mid (hj.bias_diff hk he)
    (e := -1000000) (by decide) (by decide) (by decide)
  exact he₁.weak (b.le (by decide))

end Twist.RL
end
