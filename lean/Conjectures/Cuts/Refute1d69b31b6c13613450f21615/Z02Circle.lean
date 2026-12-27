import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z01Greedy

section PartCircle
noncomputable section
namespace Twist.Angles
open Many Osc Complex Filter Topology Finset
variable (A : Angles)

def germ (n : ℕ) := (A.unit n).arg
lemma germ_eq (n : ℕ) : cis (A.germ n) = A.unit n := by
  have he := Complex.norm_mul_exp_arg_mul_I (A.unit n)
  rw [A.unit_norm,ofReal_one,one_mul] at he
  exact he

def turn (t : ℝ) (n : ℕ) := A.z n * cis (-t*n)
def sum (k : ℕ) (t : ℝ) := ∑' n, A.turn t n * (n:ℂ)^k
def ringAt (K : ℕ) := Many.note 2 K (fun _ n => A.germ n)

lemma turn_norm (t : ℝ) (n : ℕ) : ‖A.turn t n‖ = decay 2 ^ n := by
  rw [turn,norm_mul,cis_norm,mul_one,A.z_norm]

lemma sums (k : ℕ) (t : ℝ) :
    HasSum (fun n => A.turn t n * (n:ℂ)^k) (A.sum k t) := by
  refine (Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖decay 2‖ < 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (decay_nn _)];linarith [decay_bound.2])) (fun n => ?_)).hasSum
  rw [norm_mul,norm_pow,turn_norm,norm_natCast,mul_comm]

lemma zero : A.sum 0 0 = 0 := by
  refine ((A.sums 0 0).unique ?_)
  simpa only [turn,neg_zero,zero_mul,cis_zero,pow_zero,mul_one] using A.balance
lemma stationary : A.sum 1 0 = 0 := by
  refine ((A.sums 1 0).unique ?_)
  simpa only [turn,neg_zero,zero_mul,cis_zero,pow_one,mul_one] using A.moment

lemma term (K : ℕ) (t : ℝ) (i : Fin (K+1)) :
    (A.ringAt K).term t i = A.turn t i := by
  simp only [ringAt,Sound.term,Many.note,turn,z,A.germ_eq]

lemma cost (K : ℕ) : (A.ringAt K).cost ≤ 100000 := prime_cost _ Nat.prime_two _ K
end Twist.Angles
end
end PartCircle

section PartLimit
noncomputable section
namespace Twist.Angles
open Many Osc Complex Filter Topology Finset
variable (A : Angles)

lemma conv (t : ℝ) (k : ℕ) :
    Tendsto (fun K : ℕ => ∑ i : Fin (K+1), A.turn t i * (i.val:ℂ)^k)
      atTop (𝓝 (A.sum k t)) := by
  simp_rw [Fin.sum_univ_eq_sum_range (fun i => A.turn t i * (i:ℂ)^k)]
  exact (A.sums k t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma val_conv (t : ℝ) :
    Tendsto (fun K => (A.ringAt K).val t) atTop (𝓝 (A.sum 0 t)) := by
  simpa only [pow_zero,mul_one,Sound.val,A.term] using A.conv t 0

lemma first_conv (t : ℝ) :
    Tendsto (fun K => (A.ringAt K).first t) atTop (𝓝 (A.sum 1 t)) := by
  simp only [Sound.first,term]
  simpa only [pow_one,ringAt,Many.note,ofReal_natCast] using A.conv t 1

lemma second_conv (t : ℝ) :
    Tendsto (fun K => (A.ringAt K).second t) atTop (𝓝 (A.sum 2 t)) := by
  simp only [Sound.second,term]
  simpa only [ringAt,Many.note,ofReal_natCast] using A.conv t 2

lemma nonflat (t : ℝ) : 1/20 ≤ ‖A.sum 0 t‖ + ‖A.sum 1 t‖ + ‖A.sum 2 t‖ :=
  ge_of_tendsto' (((A.val_conv t).norm.add (A.first_conv t).norm).add (A.second_conv t).norm)
    fun K => Many.two K (fun _ => A.germ) t

lemma lip (t u : ℝ) : ‖A.sum 0 u-A.sum 0 t‖ ≤ 100000*|u-t| :=
  le_of_tendsto' (((A.val_conv u).sub (A.val_conv t)).norm) fun K =>
    ((A.ringAt K).one t u).trans (mul_le_mul_of_nonneg_right (A.cost K) (abs_nonneg _))

lemma ct : Continuous (A.sum 0) := by
  refine (LipschitzWith.of_dist_le_mul (K := 100000) fun x y => ?_).continuous
  simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_ofNat] using A.lip y x
end Twist.Angles
end
end PartLimit

section PartLead
noncomputable section
namespace Twist.Angles
open Many Osc Complex Filter Topology
variable (A : Angles)

lemma second (t u : ℝ) :
    ‖A.sum 0 u-A.sum 0 t+A.sum 1 t*I*((u-t:ℝ):ℂ)‖ ≤ 100000*|u-t|^2 := by
  exact le_of_tendsto' (((A.val_conv u).sub (A.val_conv t)).add
    (((A.first_conv t).mul_const I).mul_const ((u-t:ℝ):ℂ))).norm fun K =>
    ((A.ringAt K).two t u).trans (mul_le_mul_of_nonneg_right (A.cost K) (sq_nonneg _))

lemma third (t u : ℝ) :
    ‖A.sum 0 u-A.sum 0 t+A.sum 1 t*I*((u-t:ℝ):ℂ) + A.sum 2 t*((u-t:ℝ):ℂ)^2/2‖ ≤
      100000*|u-t|^3 := by
  exact le_of_tendsto' ((((A.val_conv u).sub (A.val_conv t)).add
    (((A.first_conv t).mul_const I).mul_const ((u-t:ℝ):ℂ))).add
    (((A.second_conv t).mul_const (((u-t:ℝ):ℂ)^2)).div_const 2)).norm fun K =>
    ((A.ringAt K).three t u).trans (mul_le_mul_of_nonneg_right (A.cost K) (by positivity))

lemma quadratic (t : ℝ) : ‖A.sum 0 t‖ ≤ 100000*|t|^2 := by
  simpa only [A.zero,A.stationary,sub_zero,zero_mul,add_zero] using A.second 0 t

def vec (t : ℝ) := if A.sum 1 t = 0 then -(A.sum 2 t)/2 else -(A.sum 1 t)*I
def order (t : ℝ) := if A.sum 1 t = 0 then 2 else (1:ℕ)

variable {A} {t : ℝ}
lemma vec_ne (h : A.sum 0 t = 0) : A.vec t ≠ 0 := by
  unfold vec;split
  next ht =>
    have hv : A.sum 2 t ≠ 0 := by
      intro hh;have he := A.nonflat t;rw [h,ht,hh,norm_zero] at he;norm_num at he
    exact div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero
  next ht => exact mul_ne_zero (neg_ne_zero.mpr ht) I_ne_zero

lemma expansion (h : A.sum 0 t = 0) (u : ℝ) :
    ‖A.sum 0 u-A.vec t*((u-t:ℝ):ℂ)^A.order t‖ ≤ 100000*|u-t| * |u-t|^A.order t := by
  unfold vec order
  by_cases ht : A.sum 1 t = 0
  · simp only [ht,ite_true]
    convert A.third t u using 1
    · rw [h,ht];ring_nf
    ring
  simp only [ht,ite_false];convert A.second t u using 1
  · rw [h];ring_nf
  ring
end Twist.Angles
end
end PartLead

section PartFinite
noncomputable section
namespace Twist.Angles
open Many Osc Complex Filter Topology Set
variable {A : Angles} {t u : ℝ}

lemma power_norm (a : ℂ) (x : ℝ) (n : ℕ) : ‖a*(x:ℂ)^n‖=‖a‖*|x|^n := by
  rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs]

lemma iso (h : A.sum 0 t = 0) (h' : A.sum 0 u = 0)
    (hu : 100000*|u-t| < ‖A.vec t‖) : u=t := by
  by_contra he
  have ha := expansion h u
  rw [h',zero_sub,norm_neg,power_norm] at ha
  exact hu.not_ge (le_of_mul_le_mul_right ha (pow_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _))

def locus (A : Angles) := Icc (-10:ℝ) 10 ∩ {u | A.sum 0 u = 0}

lemma finite (A : Angles) : A.locus.Finite := by
  have hc : IsCompact A.locus := isCompact_Icc.inter_right (isClosed_eq A.ct continuous_const)
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr (fun t ht => ?_))
  refine ⟨{u | 100000*|u-t| < ‖A.vec t‖},isOpen_lt (by fun_prop) continuous_const,?_⟩
  ext1 u
  refine ⟨fun hu => mem_singleton_iff.mpr (iso ht.2 hu.2.2 hu.1), fun hu => ?_⟩
  rw [mem_singleton_iff.mp hu]
  exact ⟨by simp [norm_pos_iff.mpr (vec_ne ht.2)],ht⟩
end Twist.Angles
end
end PartFinite

section PartLower
noncomputable section
namespace Twist
open Complex
variable {v d : ℂ}

lemma cross_lower (hv : v ≠ 0) (hd : (d/v).im ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, c*(|x|+|y|) ≤ ‖v*x + y*d‖ := by
  let a := |(d/v).im| * ‖v‖
  have ha : 0 < a := mul_pos (abs_pos.mpr hd) (norm_pos_iff.mpr hv)
  have hn := norm_pos_iff.mpr hv
  let b := (1+‖d‖/a)/‖v‖ + 1/a
  have hb : 0 < b := by unfold b;positivity
  refine ⟨b⁻¹,inv_pos.mpr hb,fun x y => ?_⟩
  let r := ‖v*x + y*d‖
  have hy : |y| ≤ r/a := by
    rw [le_div_iff₀ ha]
    have he := abs_im_le_norm ((v*x+y*d)/v)
    rw [norm_div,add_div,mul_div_cancel_left₀ _ hv,mul_div_assoc,add_im,ofReal_im,zero_add,
      mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,abs_mul,le_div_iff₀ hn,mul_assoc] at he
    exact he
  have hx : |x| ≤ (r + r/a*‖d‖)/‖v‖ := by
    rw [le_div_iff₀ hn,mul_comm]
    have he := norm_sub_le (v*x + y*d) ((y:ℂ)*d)
    rw [add_sub_cancel_right,norm_mul,norm_mul,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
  rw [inv_mul_le_iff₀ hb]
  exact (add_le_add hx hy).trans_eq (by unfold b r;ring)
end Twist
end
end PartLower

section PartPlane
noncomputable section
namespace Twist.Angles
open Complex Osc Many
variable (A : Angles)

lemma relation (t : ℝ) :
    (A.turn t 3)^2 = -A.B^2 * (A.turn t 2 * A.turn t 4) := by
  have hh : cis (-t*3) ^ 2 = cis (-t*2)*cis (-t*4) := by
    rw [pow_two,← cis_add,← cis_add];congr 1;ring
  norm_num only [turn,z,unit,Nat.cast_ofNat]
  rw [mul_pow (A.B*_) (cis _),hh];ring

lemma turn_ne (t : ℝ) (n : ℕ) : A.turn t n ≠ 0 := by
  have he : 0 < decay 2 := by linarith [decay_bound.1]
  rw [← norm_pos_iff,A.turn_norm];positivity

lemma not_real (a b c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hr : b^2 = -A.B^2 * (a*c)) (ha' : a.im = 0) (hb' : b.im = 0) (hc' : c.im = 0) :
    False := by
  have he := congrArg Complex.im hr
  simp only [pow_two,mul_im,neg_im,mul_re,neg_re,ha',hb',hc',mul_zero,zero_mul,zero_add,add_zero] at he
  have h₁ : a.re ≠ 0 := fun h => ha (Complex.ext h ha')
  have h₂ : c.re ≠ 0 := fun h => hc (Complex.ext h hc')
  apply (mul_ne_zero (mul_ne_zero A.reB A.imB) (mul_ne_zero h₁ h₂))
  linear_combination he/2

lemma span (t : ℝ) (v : ℂ) (hv : v ≠ 0) :
    (A.turn t 2*I/v).im ≠ 0 ∨ (A.turn t 3*I/v).im ≠ 0 ∨ (A.turn t 4*I/v).im ≠ 0 := by
  by_contra! h
  refine A.not_real _ _ _
    (div_ne_zero (mul_ne_zero (A.turn_ne _ _) I_ne_zero) hv)
    (div_ne_zero (mul_ne_zero (A.turn_ne _ _) I_ne_zero) hv) ?_ h.1 h.2.1 h.2.2
  rw [div_pow,mul_pow,A.relation];ring
end Twist.Angles
end
end PartPlane

section PartDirect
noncomputable section
namespace Twist.Angles
open Complex Filter Topology Set
variable (A : Angles)

lemma choose_line {s : Set ℝ} (hs : s.Finite) (f g : ℝ → ℝ) :
    ∃ v : ℝ, ∀ t ∈ s, f t ≠ 0 ∨ g t ≠ 0 → f t + v*g t ≠ 0 := by
  suffices ∀ᶠ v : ℝ in atTop, ∀ t ∈ s, f t ≠ 0 ∨ g t ≠ 0 → f t + v*g t ≠ 0 from this.exists
  refine hs.eventually_all.mpr fun t ht => ?_
  filter_upwards [eventually_gt_atTop (-(f t)/g t)] with v hv h he
  by_cases hg : g t = 0
  · exact (h.resolve_right (by simp [hg])) (by simpa [hg] using he)
  exact hv.ne ((div_eq_iff hg).mpr (by linarith))

def steer (p q : ℝ) (t : ℝ) :=
  A.turn t 2*I + (p:ℂ)*(A.turn t 3*I) + (q:ℂ)*(A.turn t 4*I)

def axis (n : ℕ) (t : ℝ) := (A.turn t n*I/A.vec t).im

lemma transverse : ∃ p q : ℝ, ∀ t ∈ A.locus, (A.steer p q t/A.vec t).im ≠ 0 := by
  obtain ⟨p,hp⟩ := choose_line A.finite (A.axis 2) (A.axis 3)
  obtain ⟨q,hq⟩ := choose_line A.finite (fun t => A.axis 2 t+p*A.axis 3 t) (A.axis 4)
  refine ⟨p,q,?_⟩
  intro t ht
  have he : A.axis 2 t ≠ 0 ∨ A.axis 3 t ≠ 0 ∨ A.axis 4 t ≠ 0 := A.span t _ (vec_ne ht.2)
  have hh := hq t ht ((or_assoc.mpr he).imp (hp t ht) id)
  simpa only [axis,steer,add_div,mul_div_assoc,add_im,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero] using hh

lemma continuous_steer (p q : ℝ) : Continuous (A.steer p q) := by
  unfold steer turn Osc.cis;fun_prop
end Twist.Angles
end
end PartDirect

section PartBounded
noncomputable section
namespace Twist
open Complex Filter Topology Set
variable {f d : ℝ → ℂ} {s : Set ℝ}

def Safe (f d : ℝ → ℂ) (s : Set ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ t ∈ s, ∀ y : ℝ, 0 ≤ y → y ≤ c → c*y ≤ ‖f t + y*d t‖

lemma safe_compact (hs : IsCompact s) (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, Safe f d u) :
    Safe f d s := by
  refine hs.induction_on ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro u v hu ⟨c,hc,he⟩
    exact ⟨c,hc,fun x hx => he x (hu hx)⟩
  · rintro u v ⟨c,hc,he⟩ ⟨b,hb,hj⟩
    refine ⟨min c b,lt_min hc hb,fun x hx y hy h₁ => ?_⟩
    rcases hx with hx|hx
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hy).trans (he _ hx _ hy (h₁.trans (min_le_left _ _)))
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hy).trans (hj _ hx _ hy (h₁.trans (min_le_right _ _)))
  intro x hx
  obtain ⟨u,hu,he⟩ := h x hx
  exact ⟨u,mem_nhdsWithin_of_mem_nhds hu,he⟩

lemma safe_nonzero {t : ℝ} (hf : Continuous f) (hd : Continuous d) (he : f t ≠ 0) :
    ∃ u ∈ 𝓝 t, Safe f d u := by
  let c := ‖f t‖ / (2+‖d t‖)
  have hc : 0 < c := div_pos (norm_pos_iff.mpr he) (by positivity)
  have hh : c*(1+‖d t‖) < ‖f t‖ := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (by linarith : 1+‖d t‖<2+‖d t‖) hc)
    exact div_mul_cancel₀ _ (by positivity)
  have hv : ∀ᶠ v in 𝓝 t, c*(1+‖d v‖) < ‖f v‖ :=
    ((continuous_const.mul (continuous_const.add hd.norm)).continuousAt.eventually_lt
      hf.norm.continuousAt hh)
  refine ⟨{v | c*(1+‖d v‖) < ‖f v‖},hv,min c 1,lt_min hc zero_lt_one, fun v hv y hy hyc => ?_⟩
  obtain ⟨hyc,hy₁⟩ := le_min_iff.mp hyc
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hy).trans ?_
  change c*(1+‖d v‖) < ‖f v‖ at hv
  have ha := norm_sub_le (f v+(y:ℂ)*d v) ((y:ℂ)*d v)
  rw [add_sub_cancel_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hy] at ha
  nlinarith [norm_nonneg (d v)]
end Twist
end
end PartBounded
