import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z08Linearize
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z07Increment
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z06Profile

section PartOutside
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


structure Outside (S : Many.Spec K) (b : Base) (j : ℝ) (a : ℤ) : Prop where
  bench : Many.Bench S b j
  lo : 0 ≤ a
  hi : a ≤ 1110001
  hw : b.w (-a) ≤ S.amp j

namespace Outside
lemma full (h : Outside S b j a) : Many.Level S b j 2280000 :=
  Many.Level.full h.bench.armed.toReady ((b.le (by have := h.hi;omega)).trans h.hw)

lemma solo (h : Outside S b j a) (hp : Many.Point S b p) (ht : p.1 ∈ tile j 4) (hl : Lite b p) :
    Tracks (S.avgNote j p) (plain j p) (b.w (toll a+4601)*soft p) := by
  obtain ⟨q,hq⟩ := (hp.spot hl).tip h.full ht
  exact ((single hq h.lo h.hi h.hw).extend (hp.nearNote h.full hl)).weak
    (b.pair (soft_pos _).le (by unfold toll;omega) (by omega))

lemma duet (h : Outside S b j a) (hp : Many.Point S b p) (hr : Many.Point S b r)
    (ht : p.1 ∈ tile j 4) (hv : r.1 ∈ tile k 4) (hk : Many.Level S b k 2280000)
    (hd : |k-j| ≤ b.w 280000) (hl : Lite b p ∧ Lite b r) :
    Tracks (S.avgTwo j j p r) (twin j p r) (b.w (toll a+4601)*blend j p r) := by
  obtain ⟨q,hq⟩ := (hp.spot hl.1).tip h.full ht
  obtain ⟨v,hu⟩ := (hr.spot hl.2).tip hk hv
  have he := ((hp.spot hl.1).two (hr.spot hl.2) h.full h.full).weak
    (b.weight ((hp.double_lb hr).trans (blend_ge j p r)) (k := -300000000000) (by decide))
  exact ((joint hq hu h.lo h.hi h.hw hd).extend he).weak
    (b.pair (blend_pos _ _ _).le (by unfold toll;omega) (by omega))
end Outside
end Twist
end
end PartOutside

section PartTwinCost
noncomputable section
namespace Twist.Outside
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


lemma one_ray (h : Outside S b j a) (u : Outside U b j a)
    (hp : Many.Point S b p) (hp' : Many.Point U b p) (ht : p.1 ∈ tile j 4) :
    ‖ev (S.avgNote j p) - ev (U.avgNote j p)‖ ≤ b.w (toll a+4602)*soft p := by
  by_cases hl : Lite b p
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h.solo hp ht hl).cost ((norm_sub_rev ..).trans_le (u.solo hp' ht hl).cost)).trans
        (b.pair (soft_pos _).le (by omega) (by omega)))
  exact (norm_sub_le ..).trans ((add_le_add (hp.tail h.full hl).mean (hp'.tail u.full hl).mean).trans
    (b.pair (soft_pos _).le (by unfold toll;omega) (by unfold toll;omega)))

lemma two_ray (h : Outside S b j a) (u : Outside U b j a)
    (hp : Many.Point S b p) (hr : Many.Point S b r)
    (hp' : Many.Point U b p) (hr' : Many.Point U b r)
    (ht : p.1 ∈ tile j 4) (hv : r.1 ∈ tile k 4) (hk : Many.Level S b k 2280000)
    (hk' : Many.Level U b k 2280000) (hd : |k-j| ≤ b.w 280000) :
    ‖ev (S.avgTwo j j p r) - ev (U.avgTwo j j p r)‖ ≤ b.w (toll a+4602)*blend j p r := by
  by_cases hl : Lite b p ∧ Lite b r
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h.duet hp hr ht hv hk hd hl).cost
        ((norm_sub_rev ..).trans_le (u.duet hp' hr' ht hv hk' hd hl).cost)).trans
        (b.pair (blend_pos ..).le (by omega) (by omega)))
  exact (norm_sub_le ..).trans ((add_le_add (hp.two hr h.full h.full).mean
    (hp'.two hr' u.full u.full).mean).trans ((b.add (k := 8000001) le_rfl le_rfl).trans
      (b.weight ((hp.large_pair hr hl).trans (blend_ge ..)) (by unfold toll;omega))))
end Twist.Outside
end
end PartTwinCost

section PartFocusCost
noncomputable section
namespace Twist.Outside
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

lemma one_mean (h : Outside S b j a) (u : Outside U b j a)
    (hf : Weigh j l f) :
    ‖ev (S.focus b j j f)-ev (U.focus b j j f)‖ ≤ b.w (toll a+4630) := by
  apply form_diff (h.bench.fund.single hf.freq j) (h.bench.cell.focus hf b j).form
    (u.bench.cell.focus hf b j).form (i := 1+(toll a+4602)) _ (by omega)
  filter_upwards [h.bench.ae,u.bench.ae] with p hp hp'
  exact pay_face (h.one_ray u hp.1 hp'.1 hp.2) (h.bench.fund.front hf p) (soft_basic l p)

lemma two_mean (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Bench S b k) (ht : Many.Bench U b k)
    (hk : Many.Level S b k 2280000) (hk' : Many.Level U b k 2280000)
    (hd : |k-j| ≤ b.w 280000) (hf : Weigh j l f) (hg : Weigh k l g) :
    ‖ev (project S.g.body (paired (S.smooth b j j f) (S.smooth b k j g))) -
      ev (project U.g.body (paired (U.smooth b j j f) (U.smooth b k j g)))‖ ≤ b.w (toll a+4630) := by
  apply form_diff (h.bench.fund.combo hf.freq j k) (h.bench.cell.focusTwo hs.cell hf hg b j j)
    (u.bench.cell.focusTwo ht.cell hf hg b j j) (i := 2+(toll a+4602)) _ (by omega)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.bench.ae,
    Measure.quasiMeasurePreserving_snd.ae hs.ae,
    Measure.quasiMeasurePreserving_fst.ae u.bench.ae,
    Measure.quasiMeasurePreserving_snd.ae ht.ae] with w hp hr hp' hr'
  exact pay_face (h.two_ray u hp.1 hr.1 hp'.1 hr'.1 hp.2 hr.2 hk hk' hd)
    (h.bench.fund.pair hf hg w) (blend_basic l j w)
end Twist.Outside
end
end PartFocusCost

section PartOuterBound
noncomputable section
namespace Twist.Outside
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

lemma one (h : Outside S b j a) (u : Outside U b j a)
    (hf : Weigh j l f) (hl : l ≤ b.w 3000000) :
    ‖ev (S.reader j f)-ev (U.reader j f)‖ ≤ b.w (toll a+4640) := by
  rw [ev,ev,project_mean S.g.body (h.bench.reader hf).int,project_mean U.g.body (u.bench.reader hf).int]
  have hs := (h.bench.mean hf).ev_sub ((h.bench.smooth hf hl h.full).reduce S.g.body)
    (h.bench.mean_error hf hl h.full)
  have ht := (u.bench.mean hf).ev_sub ((u.bench.smooth hf hl u.full).reduce U.g.body)
    (u.bench.mean_error hf hl u.full)
  exact b.thru hs (h.one_mean u hf) ht (by unfold toll;omega) (by omega) (by unfold toll;omega)

lemma two (h : Outside S b j a) (u : Outside U b j a)
    (hs : Many.Bench S b k) (ht : Many.Bench U b k)
    (hk : Many.Level S b k 2280000) (hk' : Many.Level U b k 2280000)
    (hd : |k-j| ≤ b.w 280000) (hf : Weigh j l f) (hg : Weigh k l g)
    (hl : l ≤ b.w 3000000) :
    ‖ip (S.reader j f) (S.reader k g) - ip (U.reader j f) (U.reader k g)‖ ≤
      b.w (toll a+4640) := by
  refine b.thru (h.bench.ip_error hs hf hg hl h.full h.full) ?_
    (u.bench.ip_error ht hf hg hl u.full u.full) (j := toll a+4630)
    (by unfold toll;omega) (by omega) (by unfold toll;omega)
  have h₁ := (h.bench.smooth hf hl h.full).mul_one (hs.smooth hg hl h.full).conj
  have h₂ := (u.bench.smooth hf hl u.full).mul_one (ht.smooth hg hl u.full).conj
  rw [ip,ip,ev,ev,project_mean S.g.body (show Integrable (paired _ _) _ from h₁.int),
    project_mean U.g.body (show Integrable (paired _ _) _ from h₂.int)]
  exact h.two_mean u hs ht hk hk' hd hf hg
end Twist.Outside
end
end PartOuterBound

section PartAntiphase
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

open scoped ComplexConjugate
open Complex
variable {d T : ℝ}

lemma delta_reader (hs : Many.Bench S b j) (hd : 0 < d) (T l : ℝ) (x : X K) :
    cis (-(d*j))*S.reader j (piece j T (l+d)) x =
      S.reader j (piece j T l) x + d*S.reader j (delta j T l d) x := by
  simp only [Many.Spec.reader,hs.cell.table.eq,trace,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  unfold delta
  have hh : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  field_simp
  ring

lemma antiphase (hd : d*|k-j| = Real.pi) : cis (-(d*j))*conj (cis (-(d*k))) = -1 := by
  rw [← cis_neg,← cis_add,neg_neg,neg_add_eq_sub,← mul_sub]
  have hp : cis Real.pi = -1 := Complex.exp_pi_mul_I
  rcases le_total 0 (k-j) with hh|hh
  · rw [abs_of_nonneg hh] at hd;rw [hd,hp]
  rw [abs_of_nonpos hh,mul_neg] at hd
  rw [neg_eq_iff_eq_neg.mp hd,cis_neg,hp,map_neg,map_one]

lemma phase_rule {P Q U V Z W : ℂ} (hp : cis (-(d*j))*P = U + d*Z)
    (hq : cis (-(d*k))*Q = V + d*W) (hd : d*|k-j| = Real.pi) :
    P*conj Q = -(U*conj V + d*(Z*conj V + U*conj W + d*(Z*conj W))) := by
  have he := congrArg₂ (fun x y : ℂ => x * conj y) hp hq
  rw [map_mul,mul_mul_mul_comm,antiphase hd,neg_one_mul,map_add,map_mul,conj_ofReal] at he
  rw [neg_eq_iff_eq_neg.mp he]
  ring
end Twist
end
end PartAntiphase

section PartLink
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

open scoped ComplexConjugate
variable {d T : ℝ}

def link (S : Many.Spec K) (j k : ℝ) (f g : ℂ → ℂ) := ip (S.reader j f) (S.reader k g)
def duetValue (S : Many.Spec K) (j k T l : ℝ) := link S j k (piece j T l) (piece k T l)
def spreadValue (S U : Many.Spec K) (j k T l : ℝ) :=
  duetValue S j k T l - duetValue U j k T l

lemma link_int (h : Many.Bench S b j) (hs : Many.Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) :
    Integrable (paired (S.reader j f) (S.reader k g)) (law K) :=
  ((h.reader hf).mul_one (hs.reader hg).conj).int

lemma four_terms {P Q R W H : X K → ℂ} {d : ℂ}
    (hi : Integrable P (law K)) (hj : Integrable Q (law K))
    (hk : Integrable R (law K)) (hm : Integrable W (law K))
    (hz : H = fun x => -(P x + d*(Q x+R x+d*W x))) :
    ev H = -(ev P + d*(ev Q+ev R+d*ev W)) := by
  rw [hz,ev,integral_neg]
  erw [integral_add hi (((hj.add hk).add (hm.const_mul d)).const_mul d),
    integral_const_mul,integral_add (hj.add hk) (hm.const_mul d),integral_const_mul,integral_add hj hk]
  rfl

lemma link_shift (h : Many.Bench S b j) (hs : Many.Bench S b k) (ht : 1 ≤ T)
    (hl : 2 ≤ l) (hd : 0 < d) (hu : d ≤ 1/2) (he : d⁻¹ ≤ l^5)
    (hp : d*|k-j| = Real.pi) :
    let p := piece j T l
    let r := piece k T l
    let u := delta j T l d
    let v := delta k T l d
    duetValue S j k T (l+d) =
      -(duetValue S j k T l+d*(link S j k u r + link S j k p v + d*link S j k u v)) := by
  have hi := link_int h hs (weigh_piece j ht hl) (weigh_piece k ht hl)
  have hj := link_int h hs (delta_weigh j ht hl hd hu he) (weigh_piece k ht hl)
  have hk := link_int h hs (weigh_piece j ht hl) (delta_weigh k ht hl hd hu he)
  have hm := link_int h hs (delta_weigh j ht hl hd hu he) (delta_weigh k ht hl hd hu he)
  let R (f g : ℂ → ℂ) := paired (S.reader j f) (S.reader k g)
  have hz : R (piece j T (l+d)) (piece k T (l+d)) = fun x =>
      -(R (piece j T l) (piece k T l) x + d * (R (delta j T l d) (piece k T l) x +
        R (piece j T l) (delta k T l d) x + d*R (delta j T l d) (delta k T l d) x)) :=
    funext fun x => phase_rule (delta_reader h hd T l x) (delta_reader hs hd T l x) hp
  exact four_terms hi hj hk hm hz
end Twist
end
end PartLink

section PartSample
noncomputable section
namespace Twist
open Osc Many MeasureTheory Set
open PrimeRows (X coord)
variable {b : Base} {u w l d h T j k : ℝ} {a : ℤ} {F H : ℝ → ℂ}

def bump : ContDiffBump (3/2:ℝ) :=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

def feel (v : ℝ) : ℂ := bump v
def sample (F : ℝ → ℂ) : ℂ := ∫ v, feel v * F v

lemma feel_ct : Continuous feel := Complex.continuous_ofReal.comp bump.continuous
lemma feel_sup : tsupport feel ⊆ Icc (5/4) (7/4) := by
  have he : tsupport feel ⊆ tsupport bump :=
    closure_mono (fun v hv h => hv (by simp [feel,h]))
  rw [bump.tsupport_eq] at he
  intro v hv
  have h := he hv
  rw [Metric.mem_closedBall,Real.dist_eq] at h
  change |v-3/2| ≤ 1/4 at h
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

lemma feel_on (hv : feel u ≠ 0) : u ∈ Icc (5/4) (7/4) := feel_sup (subset_tsupport _ hv)
lemma feel_le (v : ℝ) : ‖feel v‖ ≤ 1 := by
  rw [feel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bump.nonneg];exact bump.le_one

lemma feel_cpt : HasCompactSupport feel :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) feel_sup

lemma feel_lipschitz : ∃ C : ℝ, ∀ u v, ‖feel u-feel v‖ ≤ C*|u-v| := by
  obtain ⟨c,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport bump.hasCompactSupport
    (show ContDiff ℝ 1 bump from bump.contDiff) one_ne_zero
  refine ⟨c,fun u v => ?_⟩
  simpa [feel,← Complex.ofReal_sub,Real.dist_eq] using hc.dist_le_mul u v

lemma sample_int (hf : Continuous F) : Integrable (fun v => feel v * F v) :=
  (feel_ct.mul hf).integrable_of_hasCompactSupport (feel_cpt.mul_right)

lemma sample_sub (hf : Continuous F) (hg : Continuous H) :
    sample (fun x => F x-H x) = sample F-sample H := by
  unfold sample;simp_rw [mul_sub];exact integral_sub (sample_int hf) (sample_int hg)

structure Pulse (b : Base) (L : ℝ) : Prop where
  rate : L = b.w 60000
  lip : ∀ u v, ‖feel u-feel v‖ ≤ L*|u-v|
variable {L : ℝ}
lemma Pulse.big (hl : Pulse b L) : 2 ≤ L := b.w2.trans ((b.le (by decide)).trans_eq hl.rate.symm)
lemma Pulse.pos (hl : Pulse b L) : 0 < L := zero_lt_two.trans_le hl.big
end Twist
end
end PartSample

section PartLinkCont
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

variable {l : ℝ} {f g : ℂ → ℂ}

open Set Filter
open scoped ComplexConjugate
variable {T L : ℝ} {F : ℝ → ℂ → ℂ}

lemma cut_ct : Continuous cut := by
  rw [show cut = _ from funext cut_eq]
  exact (bell_smooth.continuous.add (bell_smooth.continuous.comp
    (continuous_id'.sub continuous_const))).add
      (bell_smooth.continuous.comp (continuous_id'.add continuous_const))

lemma piece_ct (j T L : ℝ) (z : ℂ) : Continuous (fun v : ℝ => piece j T (L*v) z) := by
  have ht := cut_ct
  unfold piece flat tone
  fun_prop

lemma diag_ct (j T L : ℝ) (z : ℂ) : Continuous (fun v : ℝ => diag j T (L*v) z) := by
  have ht := cut_ct
  unfold diag tone
  fun_prop

lemma read_ct (h : Many.Bench S b j) (hf : ∀ z, Continuous (fun v => F v z)) (x : X K) :
    Continuous (fun v => S.reader j (F v) x) := by
  simp only [Many.Spec.reader,h.cell.table.eq,trace]
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (hf z)

lemma duet_ct (h : Many.Bench S b j) (hs : Many.Bench S b k) (ht : 1 ≤ T)
    (hl : 2 ≤ L) : ContinuousOn (fun v => duetValue S j k T (L*v)) (Icc 1 2) := by
  have he (v) (hv : v ∈ Icc (1:ℝ) 2) : 2 ≤ L*v :=
    hl.trans (le_mul_of_one_le_right (by linarith) hv.1)
  have hp := ((h.count.to_norm.mul (p := 2) hs.count.to_norm).int.const_mul ((10:ℝ)^12*10^12))
  apply continuousOn_of_dominated (F := fun v =>
    paired (S.reader j (piece j T (L*v))) (S.reader k (piece k T (L*v))))
    (fun v hv => (link_int h hs (weigh_piece j ht (he v hv)) (weigh_piece k ht (he v hv))).aestronglyMeasurable)
    _ hp
  · refine Eventually.of_forall fun x => Continuous.continuousOn ?_
    exact (read_ct h (piece_ct j T L) x).mul (continuous_star.comp (read_ct hs (piece_ct k T L) x))
  intro v hv
  refine Eventually.of_forall fun x => ?_
  have ha := h.cell.table.dominated (by positivity) (fun z _ => (weigh_piece j ht (he v hv)).dom z) x
  have hb := hs.cell.table.dominated (by positivity) (fun z _ => (weigh_piece k ht (he v hv)).dom z) x
  rw [paired,norm_mul,Complex.norm_conj]
  exact (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq (mul_mul_mul_comm ..)
end Twist
end
end PartLinkCont

section PartInterchange
noncomputable section
namespace Twist
open Osc Many MeasureTheory Filter Finset
open PrimeRows (X coord)

open scoped Topology
variable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {H : ℝ → A → ℂ}

lemma ae_param (hc : ∀ x, Continuous (fun v => H v x)) (hm : ∀ v, AEStronglyMeasurable (H v) μ) :
    AEStronglyMeasurable (Function.uncurry H) (volume.prod μ) := by
  have hs : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  let g := hs.approx
  let D (n : ℕ) (p : ℝ × A) := H (g n p.1) p.2
  refine aestronglyMeasurable_of_tendsto_ae (f := D) atTop (fun n => ?_)
    (Eventually.of_forall fun p => ((hc p.2).tendsto p.1).comp (hs.tendsto_approx p.1))
  have he : D n = ∑ t ∈ (g n).range,
      {q : ℝ × A | g n q.1 = t}.indicator (fun q => H t q.2) := by
    ext1 p
    simp [D,Finset.sum_apply,Set.indicator]
  rw [he]
  apply Finset.aestronglyMeasurable_sum
  intro t _
  exact ((hm t).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
      (measurableSet_eq_fun ((g n).measurable.comp measurable_fst) measurable_const)

lemma feel_joint (hc : ∀ x, Continuous (fun v => H v x))
    (hm : ∀ v ∈ Set.Icc (1:ℝ) 2, AEStronglyMeasurable (H v) μ) :
    AEStronglyMeasurable (Function.uncurry (fun v x => feel v * H v x)) (volume.prod μ) := by
  apply ae_param (H := fun v x => feel v * H v x) (fun x => feel_ct.mul (hc x))
  intro v
  change AEStronglyMeasurable (fun x => feel v*H v x) μ
  by_cases h : feel v = 0
  · simp only [h,zero_mul];exact aestronglyMeasurable_const
  have hh := feel_on h
  exact aestronglyMeasurable_const.mul (hm v ⟨by linarith [hh.1],by linarith [hh.2]⟩)
end Twist
end
end PartInterchange

section PartSwap
noncomputable section
namespace Twist
open Osc Many MeasureTheory Filter Finset
open PrimeRows (X coord)

variable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {H : ℝ → A → ℂ} {B : A → ℝ}

lemma feel_swap (hc : ∀ x, Continuous (fun v => H v x))
    (hm : ∀ v ∈ Set.Icc (1:ℝ) 2, AEStronglyMeasurable (H v) μ)
    (hi : Integrable B μ) (hb : ∀ v ∈ Set.Icc (1:ℝ) 2, ∀ x, ‖H v x‖ ≤ B x) :
    sample (fun v => ∫ x, H v x ∂μ) = ∫ x, sample (fun v => H v x) ∂μ ∧
    Integrable (fun x => sample (fun v => H v x)) μ := by
  have hh := feel_joint hc hm
  have ht : Integrable (Function.uncurry (fun v x => feel v * H v x)) (volume.prod μ) := by
    apply (((feel_ct.integrable_of_hasCompactSupport feel_cpt).norm).mul_prod hi).mono' hh
    refine Eventually.of_forall fun p => ?_
    simp only [Function.uncurry,norm_mul]
    by_cases hp : feel p.1 = 0
    · simp [hp]
    have h := feel_on hp
    exact mul_le_mul_of_nonneg_left (hb p.1 ⟨by linarith [h.1],by linarith [h.2]⟩ p.2)
      (norm_nonneg _)
  refine ⟨?_,ht.integral_prod_right⟩
  unfold sample
  simp_rw [← integral_const_mul (μ := μ)]
  exact integral_integral_swap ht
end Twist
end
end PartSwap
