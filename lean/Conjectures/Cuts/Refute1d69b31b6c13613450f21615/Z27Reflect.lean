import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z26GaussianSquare
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z24ShapeErr
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z25TransitSample

section PartReflect
noncomputable section
namespace Twist
open Osc Complex RSWindow
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K : ℕ} {G : ℂ → ℂ} {z : ℂ}

lemma reflect_gamma (hg : Rsv.IsLogGamma G) (hz : 0 < z.re) :
    conj (G z) = G (conj z) := by
  have hj : Rsv.IsLogGamma (conj ∘ G ∘ conj) := by
    constructor
    · simp only [Function.comp_apply,map_div₀,map_one,map_ofNat,hg.1,conj_ofReal]
    intro w hw
    obtain ⟨hd,he⟩ := hg.2 (conj w) (by simpa using hw)
    refine ⟨differentiableAt_conj_conj_iff.mpr hd,?_⟩
    change Complex.exp (conj (G (conj w))) = _
    rw [Complex.exp_conj,he,Complex.Gamma_conj,starRingEnd_self_apply]
  simpa only [Function.comp_apply,starRingEnd_self_apply] using
    Rsv.uniqueG _ _ hj hg (conj z) (by simpa using hz)

lemma reflect_th (hg : Rsv.IsLogGamma G) (hz : |z.im| < 1/2) :
    conj (Rsv.th G z) = Rsv.th G (conj z) := by
  have hp : 0 < (1/4+I*z/2).re := by norm_num;linarith [abs_lt.mp hz]
  have hm : 0 < (1/4-I*z/2).re := by norm_num;linarith [abs_lt.mp hz]
  unfold Rsv.th
  rw [map_sub,map_div₀,map_sub,reflect_gamma hg hp,reflect_gamma hg hm]
  simp only [map_mul,map_add,map_sub,map_div₀,map_one,map_ofNat,conj_I,conj_ofReal,
    neg_mul,neg_div,sub_neg_eq_add,← sub_eq_add_neg]
  rw [mul_neg,div_neg,← neg_div,neg_sub]
end Twist
end
end PartReflect

section PartReflectField
noncomputable section
namespace Twist
open Osc Complex RSWindow
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K : ℕ} {G : ℂ → ℂ} {z : ℂ}

lemma reflect_C (p : ℂ) : C (conj p) = conj (C p) := by
  have hi : conj p = 1/4 ∨ conj p = 3/4 ↔ p = 1/4 ∨ p = 3/4 := by
    constructor <;> rintro (he|he)
    · left;simpa only [starRingEnd_self_apply,map_div₀,map_one,map_ofNat] using congrArg conj he
    · right;simpa only [starRingEnd_self_apply,map_div₀,map_one,map_ofNat] using congrArg conj he
    · left;rw [he,map_div₀,map_one,map_ofNat]
    right;rw [he,map_div₀,map_ofNat,map_ofNat]
  simp only [C,hi]
  split
  · rw [map_div₀,map_one,map_ofNat]
  simp only [N,D,map_div₀,← cos_conj,map_mul,map_sub,map_pow,map_one,map_ofNat,conj_ofReal]

lemma reflect_rem (hz : Zone K z) : remTerm K (conj z) = conj (remTerm K z) := by
  have hy : Y (conj z) = conj (Y z) := by simp only [Y,map_div₀,map_mul,map_ofNat,conj_ofReal]
  have hn : (Y z).arg ≠ Real.pi := by
    have he := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz.ypos)
    linarith [Real.pi_pos,abs_lt.mp he]
  have hh : P K (conj z) = conj (P K z) := by
    rw [P,P,hy,conj_cpow _ _ hn,map_sub,map_natCast,map_div₀,map_one,map_ofNat]
  rw [remTerm,remTerm,hh,reflect_C,hy,conj_cpow _ _ hn]
  simp only [map_mul,map_pow,map_neg,map_one,map_div₀,map_ofNat]

lemma reflect_field (hg : Rsv.IsLogGamma G) (hz : Zone K z) (a : ℕ → ℝ) :
    field G K a (conj z) = conj (field G K a z) := by
  rw [field,field,map_add,reflect_rem hz,map_sum]
  apply congrArg (fun t => conj (remTerm K z)+t)
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [term,map_div₀,map_mul,map_ofNat,← cos_conj,map_add,map_sub,conj_ofReal,reflect_th hg hz.thin]
end Twist
end
end PartReflectField

section PartAdmitPair
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

lemma Double.tags (h : Double f x y) (hx : 0 < analyticOrderNatAt f x)
    (hy : 0 < analyticOrderNatAt f y) :
    ∃ a d : Occ, a ≠ d ∧ HasOcc f a ∧ HasOcc f d ∧ a.1=x ∧ d.1=y := by
  by_cases he : x = y
  · subst y
    have ha : AnalyticAt ℂ f x := by
      by_contra hn
      have he := analyticOrderAt_eq_zero.mpr (Or.inl hn)
      simp [analyticOrderNatAt,he] at hx
    have ho := drop_order h.left ha (order_finite hx)
    have ht : analyticOrderAt (dslope f x) x ≠ ⊤ := by
      intro he
      have hd : analyticOrderAt f x = ⊤ := by
        have heq : (fun z => z-x)*dslope f x = f := funext (drop_zero h.left)
        have hh := analyticOrderAt_mul (show AnalyticAt ℂ (fun z => z-x) x by fun_prop) (ha.dslope x)
        rwa [heq,he,add_top] at hh
      exact order_finite hx hd
    have hu := order_pos (ha.dslope x) h.right ht
    rw [ite_eq_left rfl] at ho
    exact ⟨(x,0),(x,1),by simp,hx,show 1 < analyticOrderNatAt f x by omega,rfl,rfl⟩
  exact ⟨(x,0),(y,0),fun hn => he (congrArg Prod.fst hn),hx,hy,rfl,rfl⟩
end Twist
end
end PartAdmitPair

section PartMatchNear
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

open scoped ComplexConjugate
lemma conj_not (h : i.1.im ≠ 0) : i ≠ (conj i.1,0) := by
  intro he
  have hu := congrArg (fun k : Occ => k.1.im) he
  simp only [Complex.conj_im] at hu
  exact h (by linarith)

lemma Scope.real_or (h : Scope O f j) (hn : ¬R.alert f w)
    (hi : i ∈ O) (hd : d ∈ O) (he : i ≠ d) (hx : R.near w i.1) (hy : R.near w d.1) :
    i.1.im=0 ∨ d.1=conj i.1 := by
  by_cases hr : i.1.im = 0
  · exact Or.inl hr
  have hh := only_two hn (h.has hi) (h.has hd) (h.flip hi) he (near_alert hx)
    (near_alert hy) (near_alert (near_flip hx))
  exact Or.inr (congrArg Prod.fst (hh.resolve_left (conj_not hr).symm).symm)

lemma Scope.matched (h : Scope O f j) (hn : ¬R.alert f w)
    (hp : p ∈ O.offDiag) (hx : R.near w p.1.1) (hy : R.near w p.2.1) :
    Matched p.1.1 p.2.1 := by
  obtain ⟨hi,hd,he⟩ := mem_offDiag.mp hp
  rcases h.real_or hn hi hd he hx hy with hr|hr
  · refine ⟨?_,Or.inl hr⟩
    rcases h.real_or hn hd hi he.symm hy hx with hh|hh
    · rw [hh,hr,neg_zero]
    rw [hh,Complex.conj_im,neg_neg]
  rw [hr];exact ⟨Complex.conj_im _,Or.inr rfl⟩

lemma Scope.twins (h : Scope O f j) (hw : |w-j| ≤ 21/10)
    (ha : Approx f w R.q R.M u) (hp : Active R u) (hc : R.m ≤ |u.2.2|) :
    ∃ p ∈ O.offDiag, R.near w p.1.1 ∧ R.near w p.2.1 := by
  obtain ⟨x,y,hp,hx,hy⟩ := hp.force ha hc
  have xx := near_inside hx hw
  have yy := near_inside hy hw
  obtain ⟨i,d,he,hi,hd,rfl,rfl⟩ :=
    hp.tags (h.pos _ xx hp.left) (h.pos _ yy hp.other)
  exact ⟨(i,d),mem_offDiag.mpr ⟨(h.mem _).mpr ⟨xx,hi⟩,(h.mem _).mpr ⟨yy,hd⟩,he⟩,hx,hy⟩
end Twist.Ruler
end
end PartMatchNear

section PartFuel
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

variable {a : ℝ}

lemma entry_paid (hj : j ∈ indices T) (R : Ruler b) (p : Duel) :
    |R.entryAt j T p| ≤ fuel j T p * |(kernel R.L p.1.1 p.2.1).re| := by
  rw [entryAt,item,abs_mul,abs_of_nonneg (mul_nonneg (spot_nn ..) (mixed_nn ..))]
  by_cases h : (kernel R.L p.1.1 p.2.1).re = 0
  · rw [h,abs_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (paid hj h) (abs_nonneg _)

lemma sum_cost {H : Duel → ℝ} (hs : ∀ p ∈ O.offDiag, |H p| ≤ fuel j T p * a) :
    |∑ p ∈ O.offDiag, H p| ≤ funds j T O * a := by
  rw [funds,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hs)
lemma sum_crude (hj : j ∈ indices T) {H : Duel → ℝ}
    (hs : ∀ p ∈ O.offDiag, |H p| ≤ |R.entryAt j T p|) :
    |∑ p ∈ O.offDiag, H p| ≤ funds j T O * 81 :=
  sum_cost fun p hp => (hs p hp).trans ((entry_paid hj R p).trans
    (mul_le_mul_of_nonneg_left (kernel_bound ..) (fuel_nn ..)))
lemma actual_le (hj : j ∈ indices T) (R : Ruler b) (O : Finset Occ) :
    |R.actual j T O| ≤ funds j T O * 81 :=
  sum_crude hj (R := R) fun _ _ => le_rfl
end Twist.Ruler
end
end PartFuel

section PartStage
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

open scoped Classical
def close (R : Ruler b) (w : ℝ) (p : Duel) := R.near w p.1.1 ∧ R.near w p.2.1
def tape (R : Ruler b) (w : ℝ) (p : Duel) :=
  if R.close w p then R.window w p.1.1 p.2.1 else 0
def stage (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) (w : ℝ) :=
  ∑ p ∈ O.offDiag, R.tape w p * R.entryAt j T p

lemma tape_nn (R : Ruler b) (w : ℝ) (p : Duel) : 0 ≤ R.tape w p := by
  unfold tape;split;exact bell_nonneg _
  exact le_rfl
lemma tape_le (R : Ruler b) (w : ℝ) (p : Duel) : R.tape w p ≤ R.window w p.1.1 p.2.1 := by
  unfold tape;split;exact le_rfl
  exact bell_nonneg _
lemma stage_bound (hj : j ∈ indices T) (R : Ruler b) (O : Finset Occ) (w : ℝ) :
    |R.stage j T O w| ≤ funds j T O * 81 := by
  apply sum_crude hj (R := R)
  intro p hp
  rw [abs_mul,abs_of_nonneg (R.tape_nn ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((R.tape_le ..).trans (bell_le _))

lemma small_stage (hj : j ∈ indices T) (hc : funds j T O ≤ b.w 20) (R : Ruler b) (w : ℝ) (u : Trio) :
    |R.stage j T O w - R.guess j T w u| ≤ b.w 30 :=
  (abs_sub ..).trans (b.add_le ((stage_bound hj R O w).trans
    (b.mul_le hc (R.rich.num (by norm_num)) (by norm_num) (k := 21) le_rfl))
    ((R.guess_le ..).trans b.w2) (by decide) (by decide))
end Twist.Ruler
end
end PartStage

section PartMainPair
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

open scoped Classical
lemma Scope.same (h : Scope O f j) (hn : ¬R.alert f w) (hp : p ∈ O.offDiag)
    (hx : R.close w p) {s : Duel} (hs : s ∈ O.offDiag) (hy : R.close w s) :
    s=p ∨ s=p.swap := by
  obtain ⟨hi,hk,he⟩ := mem_offDiag.mp hp
  obtain ⟨ha,hb,hc⟩ := mem_offDiag.mp hs
  have hu := only_two hn (h.has hi) (h.has hk) (h.has ha) he
    (near_alert hx.1) (near_alert hx.2) (near_alert hy.1)
  have hv := only_two hn (h.has hi) (h.has hk) (h.has hb) he
    (near_alert hx.1) (near_alert hx.2) (near_alert hy.2)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact False.elim (hc (hu.trans hv.symm))
  · exact Or.inl (Prod.ext hu hv)
  · exact Or.inr (Prod.ext hu hv)
  exact False.elim (hc (hu.trans hv.symm))

lemma Scope.duo (h : Scope O f j) (hn : ¬R.alert f w) (hp : p ∈ O.offDiag)
    (hx : R.close w p) (T : ℝ) :
    R.stage j T O w = R.window w p.1.1 p.2.1 * R.item j T p.1.1 p.2.1 +
      R.window w p.2.1 p.1.1 * R.item j T p.2.1 p.1.1 := by
  obtain ⟨hi,hk,he⟩ := mem_offDiag.mp hp
  have hn' : p ≠ p.swap := fun hh => he (congrArg Prod.fst hh)
  have hu : ({p,p.swap} : Finset Duel) ⊆ O.offDiag := by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact hp
    exact mem_offDiag.mpr ⟨hk,hi,he.symm⟩
  rw [stage,← sum_subset hu]
  · rw [sum_pair hn',tape,ite_eq_left hx,tape,ite_eq_left (show R.close w p.swap from ⟨hx.2,hx.1⟩)]
    rfl
  intro s hs he
  have hc : ¬R.close w s := fun hy => he (by simpa using h.same hn hp hx hs hy)
  rw [tape,ite_eq_right hc,zero_mul]
end Twist.Ruler
end
end PartMainPair

section PartStagePrice
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

open scoped Classical
lemma Scope.stage_price (h : Scope O f j) (hj : j ∈ indices T) (hT : b.w 59000 ≤ T)
    (hc : funds j T O ≤ b.w 20) (hw : |w-j| ≤ 21/10) (ha : Approx f w R.q R.M u) :
    |R.stage j T O w - R.guess j T w u| ≤ R.peril u := by
  have hp := small_stage hj hc R w u
  by_cases hn : R.alert f w
  · exact hp.trans (peril_alarm ha hn)
  by_cases he : ∃ p ∈ O.offDiag, R.close w p
  · obtain ⟨p,hp',hx⟩ := he
    have hd := h.pair hp'
    rcases le_total R.m |u.2.2| with hl|hl
    · rw [h.duo hn hp' hx T]
      exact compare ha hd hx.1 hx.2 (h.matched hn hp' hx.1 hx.2) hl hT j
    exact hp.trans ((known ha hd hx.1 hx.2).seen.peril_flat hl)
  by_cases hg : R.pred u = 0
  · have hh : R.stage j T O w = 0 := by
      apply sum_eq_zero
      intro p hp
      rw [tape,ite_eq_right (show ¬R.close w p from fun hy => he ⟨p,hp,hy⟩),zero_mul]
    rw [hh,guess,hg,mul_zero,sub_zero,abs_zero]
    exact R.peril_nn _
  have ht := R.active hg
  rcases le_total R.m |u.2.2| with hl|hl
  · exact False.elim (he (h.twins hw ha ht hl))
  exact hp.trans (ht.seen.peril_flat hl)
end Twist.Ruler
end
end PartStagePrice

section PartRibbon
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

variable {v : ℝ}
def ribbon (R : Ruler b) (j : ℤ) (p : Duel) :=
  ∑ n ∈ R.nodes, R.tape (R.point j n) p
lemma ribbon_nn (R : Ruler b) (j : ℤ) (p : Duel) : 0 ≤ R.ribbon j p :=
  sum_nonneg fun _ _ => R.tape_nn ..

lemma strip_le (w v : ℝ) :
    (∑ n ∈ cells v, bell (w-n)) ≤ 1 := by
  have hu : cells v ⊆ cells (max |w| v) := by
    intro i hi
    have ht := Int.ceil_mono (le_max_right |w| v)
    rw [cells,mem_Icc] at hi ⊢
    constructor <;> omega
  exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => bell_nonneg _)).trans_eq
    (partition (le_max_left ..))
lemma ribbon_le (R : Ruler b) (j : ℤ) (p : Duel) : R.ribbon j p ≤ 1 := by
  apply le_trans _ (strip_le ((mid p.1.1 p.2.1-j)/R.q) (2/R.q+2))
  refine sum_le_sum fun n _ => (R.tape_le ..).trans_eq ?_
  rw [window,loc,point]
  congr 1;field_simp [R.qp.ne'];ring

lemma near_suff (hv : |x.re-w| ≤ 3*R.q) (hi : |x.im| ≤ R.q) : R.near w x := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  linarith [R.qp]

lemma ribbon_full (hx : |p.1.1.re-j| ≤ 1) (hi : |p.1.1.im| ≤ R.q) (hi' : |p.2.1.im| ≤ R.q)
    (hd : |p.1.1.re - p.2.1.re| ≤ R.q) : R.ribbon j p = 1 := by
  have he : |mid p.1.1 p.2.1 - j| ≤ 2 := by
    unfold mid
    exact abs_le.mpr ⟨by linarith [abs_le.mp hd,abs_le.mp hx,R.q1],
      by linarith [abs_le.mp hd,abs_le.mp hx,R.q1]⟩
  rw [← R.point_sum he]
  refine sum_congr rfl fun n hn => ?_
  rw [tape]
  by_cases hh : 1 ≤ |(mid p.1.1 p.2.1-R.point j n)/R.q|
  · split
    · rfl
    exact (bell_off hh).symm
  have ht := (not_le.mp hh).le
  rw [abs_div,abs_of_pos R.qp,div_le_iff₀ R.qp,one_mul,mid] at ht
  refine ite_eq_left ?_
  exact ⟨near_suff (abs_le.mpr ⟨by linarith [abs_le.mp ht,abs_le.mp hd,R.qp],
    by linarith [abs_le.mp ht,abs_le.mp hd,R.qp]⟩) hi,
    near_suff (abs_le.mpr ⟨by linarith [abs_le.mp ht,abs_le.mp hd,R.qp],
    by linarith [abs_le.mp ht,abs_le.mp hd,R.qp]⟩) hi'⟩
end Twist.Ruler
end
end PartRibbon

section PartHazard
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}
variable {J : ℤ → Trio} {n : ℤ}

open scoped ComplexConjugate
def hazard (R : Ruler b) (J : ℤ → Trio) := ∑ n ∈ R.nodes, R.peril (J n)
def Sound (R : Ruler b) (f : ℂ → ℂ) (j : ℤ) (J : ℤ → Trio) :=
  ∀ n ∈ R.nodes, Approx f (R.point j n) R.q R.M (J n)
lemma hazard_nn (R : Ruler b) (J : ℤ → Trio) : 0 ≤ R.hazard J :=
  sum_nonneg fun _ _ => R.peril_nn _
lemma peril_hazard (hn : n ∈ R.nodes) (J : ℤ → Trio) : R.peril (J n) ≤ R.hazard J :=
  single_le_sum (f := fun n => R.peril (J n)) (fun _ _ => R.peril_nn _) hn

lemma Scope.charge (h : Scope O f j) (hs : R.Sound f j J)
    (hi : i ∈ O) (hd : d ∈ O) (hx : |i.1.re-j| ≤ 2)
    (hu : |i.1.im| ≤ R.q) (hv : |d.1.im| ≤ R.q) (hy : i.1.im ≠ 0)
    (hr : R.q < |i.1.re-d.1.re|) :
    b.w (-62900) ≤ R.hazard J ∧ (|i.1.re-d.1.re| ≤ R.d → b.w 30 ≤ R.hazard J) := by
  obtain ⟨n,hn,hc⟩ := R.point_exists hx
  have ha := hs n hn
  have h1 := h.has hi
  have h2 := h.flip hi
  have h3 := h.has hd
  have hn' := conj_not hy
  have ht : R.near (R.point j n) i.1 := near_suff (by linarith [R.qp]) hu
  have hf := near_flip ht
  refine ⟨(known ha (h1.double h2 hn') ht hf).seen.peril_broad.trans (peril_hazard hn J),fun he => ?_⟩
  apply le_trans _ (peril_hazard hn J)
  apply peril_alarm ha
  have hn'' : i.1.re ≠ d.1.re := sub_ne_zero.mp (abs_pos.mp (R.qp.trans hr))
  exact ⟨_,_,_,h1.triple h2 h3 hn' (fun hh => hn'' (congrArg (fun a : Occ => a.1.re) hh))
    (fun hh => hn'' (by simpa using congrArg (fun a : Occ => a.1.re) hh)),
    near_alert ht,near_alert hf,by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
      have hh := abs_sub_le d.1.re i.1.re (R.point j n)
      rw [abs_sub_comm d.1.re i.1.re] at hh
      linarith [R.qd,R.dp]⟩
end Twist.Ruler
end
end PartHazard
