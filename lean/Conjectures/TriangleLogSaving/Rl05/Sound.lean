import Conjectures.TriangleLogSaving.Rl05.SoundAim

/- Adapted from Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z28Away,
   Z29WallMove and Z30RimCost for the smaller normalization of RL05. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {b : Base} {p : Ray} {z : ℂ} {R : Ruler b}

variable {j c w : ℝ} {k : ℤ}

private lemma rim_tail {t u : ℤ} (h : Many.Bench S b k) (hs : Pointwise S b k) (R : Ruler b)
    (haim : 47*4096 ≤ u + t*4096) (hmiss : (-1189996)*8 ≤ u + t*8) :
    Nearly (law K) b (u+1)
      (fun x => ∀ z ∈ Metric.closedBall (k:ℂ) (7/2), ‖tuned S k x z‖ ≤ b.w (1+(t+1))) := by
  have hh := rim_pair h
  have ha := contour_mom (F := aimCost S b k) hs.rich (by decide : 1 ≤ 4096)
    (by decide : (46:ℤ)+1 ≤ 47) hh.1 (fun _ hz => (aim_main h hs R.weather hz).1)
  have hd := contour_mom (F := missCost S b k) hs.rich (by decide : 1 ≤ 8)
    (by decide : (-1189997:ℤ)+1 ≤ -1189996) hh.2 (fun _ hz => (aim_main h hs R.weather hz).2)
  apply ((Nearly.moment ha (k := u) (j := t) haim).both
    (Nearly.moment hd (k := u) (j := t) hmiss) le_rfl le_rfl).imply
  rintro x ⟨hx,hy⟩ z hz
  apply (from_rim (fun y h' => tune_an h x h') hz).trans
  exact b.mul_le (hs.rich.num (by norm_num)) ((bound_rim h x).trans
    (b.add_le ((Real.le_norm_self _).trans hx) ((Real.le_norm_self _).trans hy)
      (k := t+1) le_rfl le_rfl)) (rim_nn ..) le_rfl

lemma rim_safe (h : Many.Bench S b k) (hs : Pointwise S b k) (R : Ruler b) :
    Nearly (law K) b (-3000000)
      (fun x => ∀ z ∈ Metric.closedBall (k:ℂ) (7/2), ‖tuned S k x z‖ ≤ b.w 10000) := by
  have htail := rim_tail h hs R (u := -3000001) (t := 9998) (by decide) (by decide)
  rw [show (-3000001:ℤ)+1 = -3000000 by decide, show (1:ℤ)+(9998+1) = 10000 by decide] at htail
  exact htail

private lemma steady_main (h : Many.Bench S b k) (hs : Pointwise S b k) (R : Ruler b) :
    Nearly (law K) b (-609999) (steady S R k) := by
  unfold steady
  rw [R.bound]
  have htail := rim_tail h hs R (u := -610000) (t := 198) (by decide) (by decide)
  rw [show (-610000:ℤ)+1 = -609999 by decide, show (1:ℤ)+(198+1) = 200 by decide] at htail
  exact htail

lemma fit_axis (h : Many.Bench S b k) (hs : Pointwise S b k) (hc : |c-k| ≤ 21/10)
    (hw : |w| ≤ R.q) :
    Nearly (law K) b (-609999) (fun x =>
       ‖tuned S k x ((c+w:ℝ):ℂ) - (stretch (trio S b k c x) w:ℂ)‖ ≤ b.w (-176819)) := by
  have hu := hw.trans R.q1
  have hz : ((c+w:ℝ):ℂ) ∈ tile k 4 := chart_tile hc
    (by rw [Complex.ofReal_add,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs];exact hu)
  obtain ⟨q,hq⟩ := get_sight h hs hz (along_ok _)
  have hd := Nearly.eight (sight_delta hq hs R.weather) (j := -176820) (by decide)
  have he := Nearly.many (arc_mom hs R c hw) (j := -176820) (by decide)
  apply (hd.both he (k := -609999) (by decide) (by decide)).imply
  rintro x ⟨hx,hy⟩
  rw [real_shot h hc hu,← Complex.ofReal_sub,Complex.norm_real]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (b.add_le hx hy (by decide) (by decide))

lemma jet_main (R : Ruler b) (hs : Pointwise S b j) (c : ℝ) :
    Nearly (skyLaw K) b (-609999) (fun y => ‖localJet S b j c R.s y‖ ≤ R.M) := by
  have hp := Nearly.many (trio_main hs R.weather (by decide : 1 ≤ 4096) le_rfl c)
    (j := 198) (by decide)
  have hu := hp.pull (measurePreserving_fst (μ := law K) (ν := noise))
  apply (hu.both (dust_rare R) (k := -609999) (by decide) (by decide)).imply
  rintro p ⟨ha,hb⟩
  rw [localJet,dust,R.bound]
  exact (norm_add_le ..).trans (b.add_le ha hb (by decide) (by decide))

lemma dust_main (h : Many.Bench S b k) (hs : Pointwise S b k) (hc : |c-k| ≤ 21/10)
    (hw : |w| ≤ R.q) :
    Nearly (skyLaw K) b (-609998) (fun p =>
      ‖tuned S k p.1 ((c+w:ℝ):ℂ) - jetP (localJet S b k c R.s p) c ((c+w:ℝ):ℂ)‖ ≤ R.M*R.q^3) := by
  have he := (fit_axis h hs hc hw).pull (measurePreserving_fst (μ := law K) (ν := noise))
  apply (he.both (dust_rare R) (k := -609998) (by decide) (by decide)).imply
  rintro p ⟨ha,hd⟩
  have hz : ‖((c+w:ℝ):ℂ)-c‖ ≤ 1 := by
    rw [Complex.ofReal_add,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    exact hw.trans R.q1
  rw [localJet,dust,jetP_step,← sub_sub,R.step,R.bound,b.pow,b.prod]
  exact (norm_sub_le ..).trans (b.add_le ha ((jetP_bound hd hz).trans
    (b.mul_le (hs.rich.num (by norm_num)) le_rfl (b.nn _) (k := -199999) (by decide)))
    (by decide) (by decide))

lemma approx_main (h : Many.Bench S b k) (hs : Pointwise S b k)
    (R : Ruler b) (hc : |c-k| ≤ 21/10) :
    Nearly (skyLaw K) b (-609990) (fun p =>
      Approx (tuned S k p.1) c R.q R.M (localJet S b k c R.s p)) := by
  have hs' := (steady_main h hs R).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have ht := hs'.both (jet_main R hs c) (k := -609998) (by decide) (by decide)
  have hu := dust_main h hs hc (w := 0) (by simpa using R.qp.le)
  have hp := dust_main h hs hc (w := R.q) (abs_of_pos R.qp).le
  have hm := dust_main h hs hc (w := -R.q) (by rw [abs_neg,abs_of_pos R.qp])
  have h1 := ht.both hu (k := -609997) (by decide) (by decide)
  have h2 := hp.both hm (k := -609997) (by decide) (by decide)
  apply (h1.both h2 (k := -609990) (by decide) (by decide)).imply
  rintro p ⟨⟨⟨hx,hy⟩,hz⟩,h₁,h₂⟩
  refine approximation R.qp R.q_half (dome_at h hx hc) hy ?_ ?_ ?_
  · rwa [add_zero] at hz
  · rwa [Complex.ofReal_add] at h₁
  rwa [← sub_eq_add_neg,Complex.ofReal_sub] at h₂

lemma sound (h : Many.Bench S b k) (hs : Pointwise S b k) (R : Ruler b) :
    Nearly (skyLaw K) b (-550000) (fun p => R.Sound (tuned S k p.1) k (train S R k p)) :=
  by
    unfold Ruler.Sound
    have hu (n : ℤ) (hn : n ∈ R.nodes) := approx_main h hs R (Ruler.point_bound hn k)
    unfold train
    exact Nearly.all (μ := skyLaw K) (b := b) (s := R.nodes)
      (F := fun n (p : X K × Trio) =>
        Approx (tuned S k p.1) (R.point k n) R.q R.M (localJet S b k (R.point k n) R.s p))
      (i := 59001) (j := -609990) (k := -550000) R.nodes_num hu (by decide)

end Twist.RL
end
