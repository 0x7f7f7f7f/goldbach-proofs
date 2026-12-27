import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z27Reflect
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z23MidError

section PartAway
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

lemma kernel_real (R : Ruler b) (hx : x.im=0) (hy : y.im=0) (hd : R.q ≤ |x.re-y.re|) :
    |(kernel R.L x y).re| ≤ b.w (-199999) := by
  have he := R.decay.real (R.L*(x.re-y.re))
  have ht : b.w 1000 ≤ |R.L*(x.re-y.re)| := by
    rw [abs_mul,abs_of_pos R.Lp,← R.prod]
    exact mul_le_mul_of_nonneg_left hd R.Lp.le
  have hi := pow_le_pow_left₀ (b.nn _) ht 200
  rw [b.pow] at hi
  have hu : sky 0 0 (R.L*(x.re-y.re)) = fun v => cis (R.L*(x.re-y.re)*v) := funext (sky_plain _)
  rw [kernel,hx,hy,mul_zero,hu]
  exact (Complex.abs_re_le_norm _).trans
    (waive b ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he) (by decide))

lemma kernel_middle (R : Ruler b) (hd : R.d ≤ |x.re-y.re|) :
    |(kernel R.L x y).re| ≤ b.w (-62999) := by
  have he := R.decay.drop R.pulse x y
  have hi := pow_le_pow_left₀ R.dp.le hd 3
  rw [R.radius,b.pow] at hi
  exact (Complex.abs_re_le_norm _).trans
    (waive b ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he) (by decide))

lemma kernel_far (R : Ruler b) (hd : 1/2 ≤ |x.re-y.re|) :
    |(kernel R.L x y).re| ≤ b.w (-179998) := by
  have he := R.decay.drop R.pulse x y
  have hi := pow_le_pow_left₀ (by norm_num) hd 3
  have hu := (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he
  exact (Complex.abs_re_le_norm _).trans
    ((show ‖kernel R.L x y‖ ≤ 8*b.w (-179999) by linarith).trans
      (b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)))
end Twist.Ruler
end
end PartAway

section PartMissed
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}
variable {J : ℤ → Trio} {n : ℤ}

def bill (R : Ruler b) (J : ℤ → Trio) := (b.w (-179975) + R.hazard J)/b.w 20
lemma bill_nn (R : Ruler b) (J : ℤ → Trio) : 0 ≤ R.bill J :=
  div_nonneg (add_nonneg (b.nn _) (R.hazard_nn J)) (b.nn _)

lemma Scope.missed (h : Scope O f j) (hs : R.Sound f j J) (hp : p ∈ O.offDiag)
    (hx : |p.1.1.re-j| ≤ 1) (hu : |p.1.1.im| ≤ R.q) (hv : |p.2.1.im| ≤ R.q)
    (hd : R.q < |p.1.1.re-p.2.1.re|) :
    |(kernel R.L p.1.1 p.2.1).re| ≤ R.bill J := by
  apply (le_div_iff₀ (b.p 20)).mpr
  have ht : b.w (-179998)*b.w 20 ≤ b.w (-179975) + R.hazard J :=
    (b.mul_le le_rfl le_rfl (b.nn _) (k := -179975) (by decide)).trans
      (le_add_of_nonneg_right (R.hazard_nn J))
  by_cases hf : 1/2 ≤ |p.1.1.re-p.2.1.re|
  · exact (mul_le_mul_of_nonneg_right (R.kernel_far hf) (b.nn _)).trans ht
  by_cases hr : p.1.1.im = 0 ∧ p.2.1.im = 0
  · exact (mul_le_mul_of_nonneg_right ((R.kernel_real hr.1 hr.2 hd.le).trans
      (b.le (by decide))) (b.nn _)).trans ht
  obtain ⟨hi,hk,_⟩ := mem_offDiag.mp hp
  have he : b.w (-62900) ≤ R.hazard J ∧
      (|p.1.1.re-p.2.1.re| ≤ R.d → b.w 30 ≤ R.hazard J) := by
    by_cases hh : p.1.1.im=0
    · rw [abs_sub_comm] at hd hf ⊢
      exact h.charge hs hk hi (by linarith [abs_sub_le p.2.1.re p.1.1.re j])
        hv hu (fun hy => hr ⟨hh,hy⟩) hd
    exact h.charge hs hi hk (by linarith) hu hv hh hd
  apply le_trans _ (le_add_of_nonneg_left (b.nn _))
  rcases le_total R.d |p.1.1.re-p.2.1.re| with hl|hl
  · exact (b.mul_le (R.kernel_middle hl) le_rfl (b.nn _) (by decide)).trans he.1
  exact (b.mul_le ((kernel_bound ..).trans (R.rich.num (by norm_num))) le_rfl
    (b.nn _) (by decide)).trans (he.2 hl)
end Twist.Ruler
end
end PartMissed

section PartMissSum
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}
variable {J : ℤ → Trio} {n : ℤ}

def scenes (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) :=
  ∑ n ∈ R.nodes, R.stage j T O (R.point j n)

lemma Scope.miss_bound (h : Scope O f j) (hs : R.Sound f j J)
    (hj : j ∈ indices T) (hp : p ∈ O.offDiag) :
    |R.entryAt j T p - R.ribbon j p * R.entryAt j T p| ≤ fuel j T p * R.bill J := by
  by_cases hz : R.entryAt j T p = 0
  · rw [hz,mul_zero,sub_zero,abs_zero];exact mul_nonneg (fuel_nn ..) (R.bill_nn _)
  have hn : (kernel R.L p.1.1 p.2.1).re ≠ 0 := right_ne_zero_of_mul hz
  have hi := R.tiny (kernel_on hn).1
  have hk := R.tiny (kernel_on hn).2
  have hx := (spot_on (left_ne_zero_of_mul (left_ne_zero_of_mul hz))).le
  rcases le_or_gt |p.1.1.re-p.2.1.re| R.q with hd|hd
  · rw [ribbon_full hx hi hk hd,one_mul,sub_self,abs_zero]
    exact mul_nonneg (fuel_nn ..) (R.bill_nn _)
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (R.ribbon_le ..))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (R.ribbon_nn ..))).trans
    ((entry_paid hj R p).trans (mul_le_mul_of_nonneg_left
      (h.missed hs hp hx hi hk hd) (fuel_nn ..)))

lemma Scope.miss_sum (h : Scope O f j) (hs : R.Sound f j J) (hj : j ∈ indices T)
    (hc : funds j T O ≤ b.w 20) :
    |R.actual j T O - R.scenes j T O| ≤ b.w (-179975) + R.hazard J := by
  have he : R.scenes j T O = ∑ p ∈ O.offDiag, R.ribbon j p * R.entryAt j T p := by
    unfold scenes stage
    rw [sum_comm]
    exact sum_congr rfl fun p _ => (sum_mul ..).symm
  rw [he,actual,← sum_sub_distrib]
  apply (sum_cost fun p hp => h.miss_bound hs hj hp).trans
  apply (mul_le_mul_of_nonneg_right hc (R.bill_nn J)).trans_eq
  exact mul_div_cancel₀ _ (b.p 20).ne'
end Twist.Ruler
end
end PartMissSum

section PartDeterministic
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}
variable {J : ℤ → Trio} {n : ℤ}

def prospect (R : Ruler b) (j : ℤ) (T : ℝ) (J : ℤ → Trio) :=
  ∑ n ∈ R.nodes, R.guess j T (R.point j n) (J n)
lemma prospect_le (R : Ruler b) (j : ℤ) (T : ℝ) (J : ℤ → Trio) :
    |R.prospect j T J| ≤ b.w 59002 := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun n _ => R.guess_le j T (R.point j n) (J n))).trans
  rw [sum_const,nsmul_eq_mul]
  exact b.mul_le R.nodes_num b.w2 zero_le_two (by decide)

lemma Scope.deterministic (h : Scope O f j) (hs : R.Sound f j J)
    (hj : j ∈ indices T) (hT : b.w 59000 ≤ T) (hc : funds j T O ≤ b.w 20) :
    |R.actual j T O - R.prospect j T J| ≤ b.w (-179975)+R.hazard J + R.hazard J := by
  apply (abs_sub_le _ (R.scenes j T O) _).trans
  apply add_le_add (h.miss_sum hs hj hc)
  rw [scenes,prospect,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun n hn => h.stage_price hj hT hc (point_bound hn j) (hs n hn))
end Twist.Ruler
end
end PartDeterministic

section PartNormalized
noncomputable section
namespace Twist
open Osc Many MeasureTheory Complex Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j a : ℤ} {z : ℂ}

def tuned (S : Many.Spec K) (j : ℤ) (x : X K) (z : ℂ) :=
  (S.alpha j:ℂ)*S.subject x z
lemma tune_an (h : Many.Bench S b j) (x : X K) (hz : z ∈ tile j 4) :
    AnalyticAt ℂ (tuned S j x) z :=
  analyticAt_const.mul (Many.localF_an S.hg S.d x (h.cell.close z hz).zone)
lemma tune_conj (h : Many.Bench S b j) (x : X K) (hz : z ∈ tile j 4) :
    tuned S j x (conj z) = conj (tuned S j x z) := by
  have ht : chart (Real.log K) S.c (conj z) = conj (chart (Real.log K) S.c z) := by
    simp only [chart,map_add,map_div₀,conj_ofReal]
  simp only [tuned,Many.Spec.subject,Many.localF,Function.comp_apply,Many.rnd,ht,map_mul,
    conj_ofReal,reflect_field S.hg (h.cell.close z hz).zone]

lemma Spot.alpha_ne (hs : Spot S b j a) : (S.alpha j:ℂ) ≠ 0 := by
  have hh : 0 < S.alpha j := by
    have := S.g.scale_pos;have := S.g.logpos;have := hs.pos
    unfold Many.Spec.alpha
    positivity
  exact ofReal_ne_zero.mpr hh.ne'

lemma tune_order (h : Many.Bench S b j) (hs : Spot S b j a) (x : X K) (hz : z ∈ tile j 4) :
    analyticOrderNatAt (tuned S j x) z = analyticOrderNatAt (S.bright x) z := by
  have hu : AnalyticAt ℂ (S.subject x) z := Many.localF_an S.hg S.d x (h.cell.close z hz).zone
  exact (analyticOrderNatAt_const_mul hu hs.alpha_ne).trans
    (analyticOrderNatAt_const_mul hu (Many.step_ne S.g.Q)).symm


lemma tune_scope (h : Many.Bench S b j) (hs : Spot S b j a) (x : X K) :
    Ruler.Scope (tickets S j x) (tuned S j x) j := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [mem_tickets h]
    apply and_congr_right
    intro hi
    rw [HasOcc,HasOcc,tune_order h hs x hi]
  · intro z hz he
    rw [tune_order h hs x hz]
    apply h.cell.table.order x z
    exact ⟨hz,by rw [S.scale_up,mul_eq_zero.mp he |>.resolve_left hs.alpha_ne,mul_zero]⟩
  intro z hz he
  rw [tune_conj h x hz,he,map_zero]
end Twist
end
end PartNormalized

section PartWhirl
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def whirl (g : Many.Grid K) (s : Finset ℕ) (f : ℕ → ℂ) (x : X K) :=
  ∑ r ∈ s, ((Many.costAt g r:ℂ)*f r) * turn (coord x r)
def spoke (g : Many.Grid K) (s : Finset ℕ) (f : ℕ → ℂ) (x : X K) := (whirl g s f x).re

lemma cost_square (g : Many.Grid K) (r : ℕ) : ‖(Many.costAt g r:ℂ)‖^2 = g.mass r := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Many.costAt,mul_pow,mul_pow,g.scale_sq,inv_pow,inv_pow,
    Real.sq_sqrt g.logpos.le,Real.sq_sqrt (Nat.cast_nonneg _),Many.Grid.mass,mul_inv];ring

lemma stream_spoke (g : Many.Grid K) (s : Finset ℕ) (F : ℕ → Vec) (x : X K) :
    (Many.stream g s F x).1 = spoke g s (fun r => (F r).1) x := by
  rw [Many.stream_sum,Prod.fst_sum,spoke,whirl,Complex.re_sum]
  rfl

lemma spoke_ct (g : Many.Grid K) (s : Finset ℕ) (f : ℕ → ℂ) : Continuous (spoke g s f) := by
  unfold spoke whirl turn coord;fun_prop

lemma spoke_minus (g : Many.Grid K) (s : Finset ℕ) (f h : ℕ → ℂ) (x : X K) :
    spoke g s f x-spoke g s h x=spoke g s (f-h) x := by
  simp only [spoke,whirl,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,Complex.sub_re]

lemma whirl_var {s : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ r ∈ s, ‖f r‖ ≤ b.w i)
    (hh : ∑ r ∈ s, g.mass r ≤ b.w l) (hm : l+i*2 ≤ a*2) :
    (∑ r ∈ s, ‖(Many.costAt g r:ℂ)*f r‖^2) ≤ b.w a ^ 2 := by
  apply le_trans (b := ∑ r ∈ s, g.mass r*b.w i^2)
  · refine sum_le_sum fun r hr => ?_
    rw [norm_mul,mul_pow,cost_square]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf r hr) _) (g.mass_nn _)
  rw [← sum_mul,b.pow,b.pow]
  exact b.mul_le hh le_rfl (b.nn _) (by simpa using hm)
end Twist
end
end PartWhirl

section PartRim
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

lemma mass_right (h : Many.Ready g b) : ∑ r ∈ g.right, g.mass r ≤ b.w (-2399997) := by
  have he : (∑ r ∈ g.right, g.mass r) = g.factor*((∑ r ∈ g.right, (r:ℝ)⁻¹) / Real.log K) := by
    rw [Finset.sum_div,mul_sum]
    exact sum_congr rfl fun r _ => by rw [Many.Grid.mass,mul_inv,div_eq_mul_inv]
  have ht := (pow_le_pow_left₀ g.scale_pos.le h.scale 2)
  rw [g.scale_sq,b.pow] at ht
  rw [he]
  exact b.mul_le ht ((div_le_div_of_nonneg_right g.right_cost g.logpos.le).trans h.rate)
    (div_nonneg (sum_nonneg fun _ _ => by positivity) g.logpos.le) (by decide)

lemma spoke_mom (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096)
    {s : Finset ℕ} {f : ℕ → ℂ} (hs : s ⊆ Many.axes g.Q K)
    (hv : ∑ r ∈ s, ‖(Many.costAt g r:ℂ)*f r‖^2 ≤ b.w a ^ 2) :
    Mom (law K) m (spoke g s f) (b.w (a+1)) := by
  have hj : Set.InjOn (ix K) (s:Set ℕ) := ix_inj.mono (by exact hs.trans (Many.axes_odd g.lo))
  let F (r : ℕ) (t : ℝ) := ((Many.costAt g r:ℂ)*f r)*turn t
  have he : Mom (law K) m (whirl g s f) (kh m * b.w a) :=
    khin (G := F) hj (fun i _ => by unfold F turn;fun_prop)
      (fun i _ t => by unfold F;rw [turn_half,mul_neg])
      (fun i _ t => by unfold F;rw [norm_mul,turn_one,mul_one]) hv hm (b.p a)
  refine (he.weak (b.mul_le (hw.khcost m hl) le_rfl (b.nn _) (by omega))).via
    (spoke_ct ..).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

lemma body_mom (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096)
    {f : ℕ → ℂ} (hf : ∀ r ∈ g.body, ‖f r‖ ≤ b.w i) :
    Mom (law K) m (spoke g g.body f) (b.w (i+1+1)) :=
  spoke_mom hw hm hl g.body_sub (whirl_var hf (g.mass_sum.trans b.w2) (by omega))
end Twist
end
end PartRim

section PartNearly
noncomputable section
namespace Twist
open Osc MeasureTheory Finset
open PrimeRows (X coord)
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {b : Base} {i j k : ℤ} {m : ℕ} {P Q : Ω → Prop} {f : Ω → E}

def Nearly {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (b : Base) (i : ℤ) (P : Ω → Prop) :=
  μ.real {x | ¬P x} ≤ b.w i

namespace Nearly
lemma weak (h : Nearly μ b i P) (hi : i ≤ j) : Nearly μ b j P := le_trans h (b.le hi)
lemma imply (h : Nearly μ b i P) (he : ∀ x, P x → Q x) : Nearly μ b i Q :=
  (measureReal_mono (μ := μ) (s₁ := {x | ¬ Q x}) (s₂ := {x | ¬ P x}) (fun x hx hp => hx (he x hp))).trans h

lemma both (hp : Nearly μ b i P) (hq : Nearly μ b j Q) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    Nearly μ b k (fun x => P x ∧ Q x) := by
  apply le_trans _ ((measureReal_union_le (μ := μ) {x | ¬P x} {x | ¬Q x}).trans
    (b.add_le hp hq hi hj))
  exact measureReal_mono (fun _ hx => or_iff_not_imp_left.mpr fun h hn => hx ⟨of_not_not h,hn⟩)

lemma all {ι : Type} {s : Finset ι} {F : ι → Ω → Prop}
    (hs : (s.card:ℝ) ≤ b.w i) (h : ∀ r ∈ s, Nearly μ b j (F r)) (hi : i+j ≤ k) :
    Nearly μ b k (fun x => ∀ r ∈ s, F r x) := by
  refine le_trans (b := μ.real (⋃ r ∈ s, {x | ¬ F r x})) (measureReal_mono ?_ (measure_ne_top μ _)) ?_
  · intro x hx
    by_contra hn
    exact hx fun r hr => of_not_not fun hh => hn (Set.mem_biUnion hr hh)
  apply (measureReal_biUnion_finset_le s _).trans
  apply (sum_le_sum (fun r hr => show μ.real {x | ¬F r x} ≤ b.w j from h r hr)).trans
  rw [sum_const,nsmul_eq_mul]
  exact b.mul_le hs le_rfl (b.nn _) hi

lemma pull {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsFiniteMeasure ν]
    {u : Ω' → Ω} (h : Nearly μ b i P) (hm : MeasurePreserving u ν μ) :
    Nearly ν b i (fun x => P (u x)) := by
  let s := {x | ¬P x}
  apply le_trans (b := ν.real (u ⁻¹' toMeasurable μ s))
  · exact measureReal_mono (fun x hx => subset_toMeasurable μ s hx)
  rw [Measure.real,hm.measure_preimage (measurableSet_toMeasurable μ s).nullMeasurableSet,
    measure_toMeasurable]
  exact h
end Nearly
end Twist
end
end PartNearly

section PartMarkov
noncomputable section
namespace Twist.Nearly
open Osc MeasureTheory Finset
open PrimeRows (X coord)
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {b : Base} {i j k : ℤ} {m : ℕ} {P Q : Ω → Prop} {f : Ω → E}

lemma markov (hi : Integrable (fun x => ‖f x‖^m) μ)
    (hp : (∫ x, ‖f x‖^m ∂μ) ≤ b.w i) (he : i ≤ k + j*m) :
    Nearly μ b k (fun x => ‖f x‖ ≤ b.w j) := by
  have hn := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun x => by
    change 0 ≤ ‖f x‖^m;positivity)) hi (b.w j ^ m)
  have ht : {x | ¬‖f x‖ ≤ b.w j} ⊆ {x | b.w j ^ m ≤ ‖f x‖^m} :=
    fun x hx => pow_le_pow_left₀ (b.nn _) (not_le.mp hx).le _
  apply le_trans (measureReal_mono ht (measure_ne_top μ _))
  rw [b.pow] at hn
  simpa only [b.pow] using Ruler.waive b ((mul_comm ..).trans_le (hn.trans hp)) he

lemma moment (hf : Mom μ m f (b.w i)) (he : i*m ≤ k + j*m) :
    Nearly μ b k (fun x => ‖f x‖ ≤ b.w j) :=
  markov hf.power_int (hf.power.trans_eq (b.pow i m)) he

lemma many (hf : Mom μ 4096 f (b.w i)) (he : i+150 ≤ j) :
    Nearly μ b (-610000) (fun x => ‖f x‖ ≤ b.w j) := moment hf (by omega)
lemma eight (hf : Mom μ 8 f (b.w i)) (he : i+80000 ≤ j) :
    Nearly μ b (-610000) (fun x => ‖f x‖ ≤ b.w j) := moment hf (by omega)
end Twist.Nearly
end
end PartMarkov

section PartWallLow
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def calm (S : Many.Spec K) (j r : ℝ) := regular (tile j 4) (fun _ => 1) (cover j) S.bright r
lemma wall_high (h : Many.Bench S b j) :
    Mom (law K) 4 (fun x => S.reader j (cover j) x - calm S j (horizon b) x)
      (b.w (-400000000)) := by
  have ht := (cover_test j).weak (show (10000:ℝ) ≤ b.w 27000000 from
    (h.fund.num (by norm_num)).trans (b.le (by decide)))
  have hr := h.cell.table.rooted (ht.sub.trans interior_subset)
  exact (h.cell.pack.error_ge (unit_gain ht.one) ht hr
    (horizon_ge b)).weak (h.fund.regular_error j)

lemma wall_low (h : Many.Bench S b j) :
    Mom (law K) 4 (calm S j (b.w (-5000000))) (b.w (-2500000)) := by
  have ht := cover_test j
  have ha : (Many.step S.g.Q:ℝ)*Many.fieldRate S.g.Q S.g.lo*Real.log K ≤ b.w 2400002 :=
    b.mul_le (b.mul_le h.armed.period h.reserve.rate
      (zero_le_one.trans (Many.field_one _ S.g.lo)) (k := 2) le_rfl)
      h.armed.log.le S.g.logpos.le (by decide)
  have he := h.cell.pack.reg_mom (unit_gain ht.one) ht (b.nn (-5000000)) (b.nn 2400002)
    (fun z hz => by
      simp only [Real.sqrt_one,one_mul]
      exact (h.cell.derivative _ hz).to_norm.weak ha)
  refine he.weak ?_
  rw [div_eq_mul_inv]
  exact b.mul_le (b.mul_le
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (k := -4999999) (by decide))
    h.fund.invmass (inv_nonneg.mpr mass_pos.le) (k := -4999998) (by decide))
    (b.mul_le le_rfl ((tile_vol j).trans h.fund.area) measureReal_nonneg (k := 2400003) (by decide))
    (mul_nonneg (b.nn _) measureReal_nonneg) (by decide)
end Twist
end
end PartWallLow
