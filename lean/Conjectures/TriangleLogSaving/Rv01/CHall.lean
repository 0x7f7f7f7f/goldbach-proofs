import Conjectures.TriangleLogSaving.Rv01.CFlag

section PartAimLip
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j k q : ℝ} {a i : ℤ}

lemma Tip.slope (h : Tip S b j a p q) :
    ‖Osc.plain j p‖*(1+|horiz p|) ≤ b.w 250*slow (horiz p) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  have hh := (normal_box (s.one_le (by decide)) hb.norm le_rfl).lt
  have hg := Scale.alone_gain (s := s) h.cost.peak he.ge
  have hp : 1+|horiz p| ≤ s.y := (add_le_add le_rfl (signal_horiz h.cost.peak)).trans_eq he.symm
  have ht := s.timesL b.w2 (s.timesPow le_rfl (s.nn 20 2) 2) (sq_nonneg _)
  apply (mul_le_mul hh hp (by positivity) ((norm_nonneg _).trans hh)).trans
  rw [mul_right_comm]
  exact hb.left.absorb.save h.armed.toRich (s.times ht s.w1.ge s.y_pos.le) hg
    (mul_nonneg (by positivity) s.y_pos.le) (by decide) (by decide)

lemma Tip.aim_move (h : Tip S b j a p q)
    (hh : Mom (law K) 8 (fun x => S.bias b j x-S.bias b k x) (b.w i)) :
    Mom (law K) 2 (fun x => Osc.aim j p (S.bias b j x)-Osc.aim j p (S.bias b k x))
      (b.w (i+251)*soft p) := by
  have he (k : ℝ) : Continuous (fun x => Osc.aim j p (S.bias b k x)) := by
    simp only [aim_eq]
    exact ((cis_cont.comp (continuous_const.mul (S.bias_ct b k))).add
      (cis_cont.comp (continuous_const.mul (S.bias_ct b k)).neg)).mul continuous_const
  have hx := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show |horiz p| ≤ 1+|horiz p| from le_add_of_nonneg_left zero_le_one) (norm_nonneg (Osc.plain j p)))
    (by norm_num : (0:ℝ) ≤ 2))
  have hu : 2*(‖Osc.plain j p‖*|horiz p|) ≤ b.w 251*soft p := by
    apply hx.trans
    apply (mul_le_mul b.w2 h.slope (by positivity) (b.nn _)).trans
    rw [← mul_assoc,b.prod]
    exact mul_le_mul_of_nonneg_left (soft_ge _) (b.nn _)
  apply ((hh.smaller (by decide : 1 ≤ 2) (by decide)).to_norm.scale_major
    (by positivity : 0 ≤ 2*(‖Osc.plain j p‖*|horiz p|))
    ((he j).sub (he k)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => aim_lip j p _ _))).weak
  exact (mul_le_mul_of_nonneg_right hu (b.nn _)).trans_eq
    (by rw [mul_comm _ (b.w i),← mul_assoc,b.prod])
end TriangleRv01.Rising
end
end PartAimLip

section PartShiftPrice
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j t : ℝ} {a i e : ℤ}


lemma Point.jump_size (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (S.jump j p) (b.w 256*soft p) := by
  have hh := h.flip.size hl ht
  rw [soft_flip] at hh
  exact ((h.size hl ht).sub hh).weak (b.pair (soft_pos _).le le_rfl le_rfl)

lemma Point.jump_move (h : Point S b p) (h' : Point S b (move t p))
    (hl : Level S b j a) (hl' : Level S b (j+t) a)
    (ht : p.1 ∈ tile j 4) (hr : Mom (law K) 8
      (fun x => S.bias b j x - S.bias b (j+t) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) :
    Mom (law K) 2 (fun x => S.jump j p x - S.jump (j+t) (move t p) x)
      (b.w e * soft p) := by
  by_cases hp : Lite b p
  · have ha := h.aim hl ht hp
    have hb := h'.aim hl' ((move_tile t j p.1).mpr ht) hp
    simp only [move_aim,soft_move] at hb
    obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
    have hc := hq.aim_move hr
    exact (ha.link hc (soft_pos _).le (k := e-1) (by omega) (by omega)).parallel hb
      (soft_pos _).le (by omega) (by omega)
  have hx : 0 ≤ biasCost a := by unfold biasCost;split <;> omega
  exact ((h.jump_tail hl hp).sub (h'.jump_tail hl' hp)).weak
    (b.pair (soft_pos _).le (by omega) (by omega))
end TriangleRv01.Rising
end
end PartShiftPrice

section PartShifted
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j T l : ℝ} {a i e : ℤ}

lemma Bench.half (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    let k := j+halfStep l
    Mom (law K) 2 (fun x => S.focus b j j (piece j T l) x + S.focus b k k (piece k T l) x)
      (b.w (e+30)) := by
  let k := j+halfStep l
  let m := move (halfStep l)
  let f := piece j T l
  let g := piece k T l
  have hf := weigh_piece j ht hl
  have hg := weigh_piece k ht hl
  have hm := move_mp j (horizon b) (halfStep l)
  have ha := h.cell.jump hf b
  have hc := (h'.cell.jump hg b).shift hm
  have hh : Mom (law K) 2 (fun x =>
      (S.focus b j j f x+S.focus b j j f x)+(S.focus b k k g x+S.focus b k k g x))
      (b.w (e+30)) := by
    refine (h.fund.single hl j).apply (ha.plus hc) (by decide) (i := e+3) ?_ (by omega)
    filter_upwards [h.ae,hm.quasiMeasurePreserving.ae h'.ae] with p hp hp'
    have hw := hp.1.jump_move hp'.1 hj hk hp.2 hr he hi
    have hs := hp'.1.jump_size hk hp'.2
    rw [soft_move] at hs
    have h₁ := hw.face (h.fund.front hf p) (soft_basic l p)
    have h₂ := hs.face (h.fund.move_front ht hl j p hb) (soft_basic l p)
    exact (h₁.join_faces h₂).weak (b.pair (alone_nn (zero_le_two.trans hl) _ _) (by omega) (by omega))
  dsimp only
  apply Mom.halve
  convert hh using 1
  funext x
  exact add_add_add_comm _ _ _ _
end TriangleRv01.Rising
end
end PartShifted

section PartTrueMean
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j l T : ℝ} {a i e : ℤ}

def Spec.alignMean (S : Spec K) (j T l : ℝ) (x : X K) :=
    let k := j+halfStep l
    S.mean j (piece j T l) x + S.mean k (piece k T l) x

lemma Bench.align (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (e+40)) := by
  have ha := h.half h' ht hl hb hj hk hr he hi he'
  have hx := (h.mean_error (weigh_piece j ht hl) hu hj).short
  have hy := (h'.mean_error (weigh_piece _ ht hl) hu hk).short
  have hw := hx.add hy
  simp only [sub_add_sub_comm] at hw
  exact (ha.via_diff hw).weak
    (b.add_le le_rfl (b.add (k := -390000000) (by decide) (by decide)) (by omega) (by omega))

lemma Bench.align_good (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j 100000) (hk : Level S b (j+halfStep l) 100000) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (-1799960)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move h.armed.toReady he hj hk)
    (e := -1800000) (by decide) (by decide) (by decide)
  exact he₁.weak (b.le (by decide))

lemma Bench.align_rest (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (ha : 100000 < a) (hj : Level S b j a) (hk : Level S b (j+halfStep l) a) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (a-1259950)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move h.armed.toReady he hj hk)
    (e := a-1259990) (by unfold biasCost;split <;> omega)
    (by have := weight_le a;omega) (by omega)
  exact he₁.weak (b.le (by omega))

lemma Bench.align_size (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) :
    Mom (law K) 2 (S.alignMean j T l) (b.w 4) :=
  ((h.mean (weigh_piece j ht hl)).short.add
    (h'.mean (weigh_piece _ ht hl)).short).weak (b.add le_rfl le_rfl)
end TriangleRv01.Rising
end
end PartTrueMean

section PartHall
noncomputable section
namespace TriangleRv01.Rising
open Osc
open Finset
variable {K : ℕ}

structure Hall (S : Spec K) (b : Base) (T l : ℝ) : Prop where
  armed : Armed S b
  fund : Fund b
  reserve : Reserve S.g b
  low : b.w 2300000 ≤ T
  high : T ≤ 16*Real.log K
  freq : 2 ≤ l
  cap : l ≤ b.w 3000000
  atCell : ∀ j ∈ indices T, ∀ t : ℝ, |t| ≤ 2 → Bench S b (j+t)

variable {S : Spec K} {b : Base} {T l t : ℝ} {j k a : ℤ} {s : Finset ℤ}

namespace Hall
lemma large (h : Hall S b T l) : 1 ≤ T := (b.ge (by decide)).trans h.low

lemma bench (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b j := by
  simpa only [add_zero] using h.atCell j hj 0 (by norm_num)

lemma step (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b (j + halfStep l) :=
  h.atCell j hj _ (half_le h.freq)

lemma size (h : Hall S b T l) (hj : j ∈ indices T) : |(j:ℝ)| ≤ 20*Real.log K := by
  linarith [indices_bound hj,h.high,(h.bench hj).cell.log]

lemma diff (h : Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T) :
    distAt j k ≤ 40*Real.log K :=
  (abs_sub _ _).trans (by linarith [h.size hj,h.size hk])

lemma count (h : Hall S b T l) : ((indices T).card:ℝ) ≤ b.w 2400002 := by
  have hh := S.g.logpos
  have hc := card_diam (s := indices T) (M := 40*Real.log K) (by positivity)
    (fun _ hi _ hj => h.diff hj hi)
  have hw := b.mul_le (h.fund.num (show (40:ℝ) ≤ 10^80 by norm_num)) h.armed.log.le hh.le
    (k := 2400001) le_rfl
  exact hc.trans (b.add_le hw b.w0.ge le_rfl (by decide))
end Hall
end TriangleRv01.Rising
end
end PartHall

section PartPriceCount
noncomputable section
namespace TriangleRv01.Rising
open Osc Finset
variable {K : ℕ} {S U : Spec K} {b : Base} {T l t : ℝ} {a j : ℤ} {s : Finset ℤ}

lemma Hall.few (h : Hall S b T l) (hs : s ⊆ indices T) (ha : 0 ≤ a) (hc : a ≤ 2280000)
    (t : ℝ) (hp : ∀ j ∈ s, ¬ Many.Safe S.target S.d (b.w (-a)) (S.arg (j+t))) :
    (s.card:ℝ) ≤ b.w (2400001-a) := by
  have hw : 1 ≤ b.w (-a)*Real.log K := by
    rw [h.armed.log,b.prod];exact b.ge (by omega)
  have hh := Many.poor_count (s := s) (d := S.d) (c := S.c) (t := t)
    S.g.logpos (b.p (-a)) (b.small (by omega)) hw (fun i hi => h.size (hs hi)) hp
  rw [h.armed.log,b.prod] at hh
  exact hh.trans (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by omega))

lemma Hall.at_safe (h : Hall S b T l) (ha : 0 ≤ a) (hc : a ≤ 2280000)
    (ht : |t| ≤ 40*Real.log K) (hp : Many.Safe S.target S.d (b.w (-a)) (S.arg t))
    (hx : 3*a+1 ≤ weight a ∨ Level S b t 2280000 ∧ 100000 < a) :
    Level S b t a := by
  refine ⟨ha,hc,?_,?_⟩
  · rcases hx with hx|⟨hx,he⟩
    · have hl := (S.guard t ht _ hp).1.trans
        (mul_le_mul_of_nonneg_right h.armed.cap (norm_nonneg _))
      rw [b.pow] at hl
      exact b.left_reduce ((b.prod _ _).trans_le ((b.le (by omega)).trans hl))
    simpa only [weight,ite_eq_right (not_le.mpr he)] using hx.main
  have hs := (S.guard t ht _ hp).2
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right h.armed.cap (b.nn _)).trans
      ((b.div _ _).trans_le (b.le (by omega)))) (norm_nonneg _))

lemma Hall.center (h : Hall S b T l) (hj : j ∈ indices T) (ht : |t| ≤ 2) :
    |(j:ℝ)+t| ≤ 40*Real.log K :=
  (abs_add_le _ _).trans (by linarith [h.size hj,S.g.log])

lemma Hall.few_bad (h : Hall S b T l) (hs : s ⊆ indices T) (ha : 100000 ≤ a) (hc : a ≤ 2280000)
    (t : ℝ) (ht : |t| ≤ 2) (hp : ∀ j ∈ s, ¬ Level S b (j+t) a)
    (hx : ∀ j ∈ s, a = 100000 ∨ Level S b (j+t) 2280000) :
    (s.card:ℝ) ≤ b.w (2400001-a) := by
  apply h.few hs (by omega : 0 ≤ a) hc t
  intro j hj H
  apply hp j hj
  apply h.at_safe (by omega) hc (h.center (hs hj) ht) H
  by_cases he : a = 100000
  · subst a;left;decide
  exact .inr ⟨(hx j hj).resolve_left he,by omega⟩

lemma Hall.few_tiny (h : Hall S b T l) (hs : s ⊆ indices T) (t : ℝ) (ht : |t| ≤ 2)
    (hp : ∀ j ∈ s, ¬ Level S b (j+t) 2280000) :
    (s.card:ℝ) ≤ b.w 1640002 := by
  refine (h.few hs (a := 759999) (by decide) (by decide) t ?_).trans (b.le (by decide))
  intro j hj H
  exact hp j hj ((h.at_safe (by decide) (by decide) (h.center (hs hj) ht) H (Or.inl (by decide))).loosen (by decide) le_rfl)
end TriangleRv01.Rising
end
end PartPriceCount
