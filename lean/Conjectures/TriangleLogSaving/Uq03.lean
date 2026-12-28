import Mathlib

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

def F (r : ℝ) := ((1+r)*log (1+r)+(1-r)*log (1-r))/2
def D (r : ℝ) := (log (1+r)-log (1-r))/2
def J (c t : ℝ) := F ((c-t)/2)
def dy (t : ℝ) := |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t=(j:ℝ)/2^l
def dom (d : ℝ) := 0 < d ∧ d ≤ 1/100
def curve (u : ℝ) := u*(1-u^2)/(1+u^2)
def root (d u : ℝ) := d < u ∧ u < 3*d/2 ∧ d=curve u
def gap (d t : ℝ) := J d (-t)/4-J d t/2
def threshold (d u : ℝ) := gap d (d+2*u)

lemma F_even (r : ℝ) : F (-r) = F r := by
  unfold F
  rw [sub_neg_eq_add,←sub_eq_add_neg,add_comm (_*_)]

lemma F_abs (r : ℝ) : F |r| = F r := by
  rcases le_or_gt 0 r with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_neg h,F_even]

lemma F_zero : F 0 = 0 := by simp [F]
lemma D_zero : D 0 = 0 := by simp [D]

lemma cont_F : Continuous F :=
  ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const _

lemma cont_J : Continuous (fun p : ℝ × ℝ => J p.1 p.2) :=
  cont_F.comp ((continuous_fst.sub continuous_snd).div_const _)

lemma diff_F (hx : -1 < x) (hx' : x < 1) : HasDerivAt F (D x) x := by
  have h1 := (hasDerivAt_id' x).const_add (1:ℝ)
  have h2 := (hasDerivAt_id' x).const_sub (1:ℝ)
  have ha : 1+x ≠ 0 := by linarith
  have hb : 1-x ≠ 0 := by linarith
  have he := ((h1.mul (h1.log ha)).add (h2.mul (h2.log hb))).div_const 2
  unfold F D
  convert he using 1
  field_simp
  ring

lemma diff_D (hx : -1 < x) (hx' : x < 1) : HasDerivAt D (1/(1-x^2)) x := by
  have h1 := (hasDerivAt_id' x).const_add (1:ℝ)
  have h2 := (hasDerivAt_id' x).const_sub (1:ℝ)
  have ha : 1+x ≠ 0 := by linarith
  have hb : 1-x ≠ 0 := by linarith
  have he := ((h1.log ha).sub (h2.log hb)).div_const 2
  unfold D
  convert he using 1
  rw [show 1-x^2=(1+x)*(1-x) by ring]
  field_simp
  ring

lemma strict_F : StrictMonoOn F (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont_F.continuousOn
  rw [interior_Icc]
  rintro x ⟨h1,h2⟩
  rw [(diff_F (by linarith) h2).deriv,D]
  exact div_pos (sub_pos.mpr (log_lt_log (by linarith) (by linarith))) (by norm_num)
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma deriv_compare {f g : ℝ → ℝ} (hf : f 0 ≤ g 0) (hx : 0 ≤ x)
    (hd : ∀ t ∈ Icc 0 x, ∃ p q, HasDerivAt f p t ∧ HasDerivAt g q t ∧ p ≤ q) :
    f x ≤ g x := by
  let H := fun t => g t-f t
  have hh (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt H (deriv H t) t ∧ 0 ≤ deriv H t := by
    obtain ⟨p,q,h1,h2,h3⟩ := hd t ht
    have he : HasDerivAt H (q-p) t := h2.sub h1
    rw [he.deriv]
    exact ⟨he,sub_nonneg.mpr h3⟩
  have h0 : ContinuousOn H (Icc 0 x) := fun t ht => (hh t ht).1.continuousAt.continuousWithinAt
  have hm : MonotoneOn H (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) h0
      (fun t ht => (hh t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hh t (interior_subset ht)).2)
  have hq := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  unfold H at hq
  linarith

def approx (a t : ℝ) := t^2/2+t^4/12+a*t^6
def slope (a t : ℝ) := t+t^3/3+6*a*t^5
lemma approx_deriv (a t : ℝ) : HasDerivAt (approx a) (slope a t) t := by
  have h := hasDerivAt_id' t
  unfold approx slope
  convert (((h.pow 2).div_const 2).add ((h.pow 4).div_const 12)).add
    ((h.pow 6).const_mul a) using 1
  norm_num;ring

lemma slope_deriv (a t : ℝ) : HasDerivAt (slope a) (1+t^2+30*a*t^4) t := by
  have h := hasDerivAt_id' t
  unfold slope
  convert (h.add ((h.pow 3).div_const 3)).add ((h.pow 5).const_mul (6*a)) using 1
  norm_num;ring

lemma slope_bound (hx : 0 ≤ x) (hx' : x ≤ 3/5) :
    slope 0 x ≤ D x ∧ D x ≤ slope (1/10) x := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < 1-t^2 := by
    obtain ⟨h1,h2⟩ := ht
    nlinarith
  constructor
  · apply deriv_compare (by simp [D_zero,slope]) hx
    rintro t ⟨h1,h2⟩
    refine ⟨_,_,slope_deriv _ _,diff_D (by linarith) (by linarith),?_⟩
    rw [le_div_iff₀ (hh _ ⟨h1,h2⟩)]
    linarith [show 0 ≤ t^4 by positivity]
  apply deriv_compare (by simp [D_zero,slope]) hx
  rintro t ⟨h1,h2⟩
  refine ⟨_,_,diff_D (by linarith) (by linarith),slope_deriv _ _,?_⟩
  rw [div_le_iff₀ (hh _ ⟨h1,h2⟩)]
  have h3 : 0 ≤ 2-3*t^2 := by nlinarith
  linarith [mul_nonneg h3 (show 0 ≤ t^4 by positivity)]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma taylor (hx : 0 ≤ x) (hx' : x ≤ 3/5) :
    x^2/2+x^4/12 ≤ F x ∧ F x ≤ x^2/2+x^4/12+x^6/10 := by
  have h1 : approx 0 x ≤ F x := by
    apply deriv_compare (by simp [F_zero,approx]) hx
    rintro t ⟨h1,h2⟩
    exact ⟨_,_,approx_deriv _ _,diff_F (by linarith) (by linarith),
      (slope_bound h1 (by linarith)).1⟩
  have h2 : F x ≤ approx (1/10) x := by
    apply deriv_compare (by simp [F_zero,approx]) hx
    rintro t ⟨h1,h2⟩
    exact ⟨_,_,diff_F (by linarith) (by linarith),approx_deriv _ _,
      (slope_bound h1 (by linarith)).2⟩
  unfold approx at *
  constructor <;> linarith

lemma F_bounds (hx : 0 ≤ x) (hx' : x ≤ 6/5) :
    x^2/8 ≤ F (x/2) ∧ F (x/2) ≤ x^2/6 := by
  obtain ⟨h1,h2⟩ := taylor (x:=x/2) (by positivity) (by linarith)
  have h3 : x^2 ≤ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg x)
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x^4 by positivity)
  constructor <;> linarith [show 0 ≤ x^4 by positivity,sq_nonneg x]

lemma J_abs (c t : ℝ) : J c t = F (|c-t|/2) := by
  rw [J,←F_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma F_le (hx : 0 ≤ x) (hy : y ≤ 2) (h : x ≤ y) : F (x/2) ≤ F (y/2) :=
  strict_F.monotoneOn ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

lemma F_lt (hx : 0 ≤ x) (hy : y ≤ 2) (h : x < y) : F (x/2) < F (y/2) :=
  strict_F ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

lemma J_upper (hh : |c-t| ≤ x) (hx : x ≤ 6/5) : J c t ≤ x^2/6 := by
  rw [J_abs]
  have hx' := (abs_nonneg _).trans hh
  exact (F_le (abs_nonneg _) (by linarith) hh).trans (F_bounds hx' hx).2

lemma J_lower (hh : x ≤ |c-t|) (hm : |c-t| ≤ 2) (hx : 0 ≤ x) (hx' : x ≤ 6/5) :
    x^2/8 ≤ J c t := by
  rw [J_abs]
  exact (F_bounds hx hx').1.trans (F_le hx hm hh)

lemma J_nonneg (hc : |c| ≤ 1) (ht : |t| ≤ 1) : 0 ≤ J c t := by
  rw [J_abs,←F_zero]
  exact strict_F.monotoneOn ⟨le_rfl,by norm_num⟩ ⟨by positivity,by
    linarith [abs_sub c t]⟩ (by positivity)
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma curve_diff (v u : ℝ) : curve v-curve u =
    (v-u)*(1-(u+v)^2-v^2*u^2)/((1+v^2)*(1+u^2)) := by
  unfold curve
  field_simp
  ring

lemma curve_sign (hv : -1/2 ≤ v) (hv' : v ≤ 1/2) (hu : 0 < u) (hu' : u ≤ 1/5) :
    0 < 1-(u+v)^2-v^2*u^2 := by
  have h1 : (u+v)^2 ≤ (7/10)^2 := by nlinarith
  have h2 : v^2 ≤ 1/4 := by nlinarith
  have h3 : u^2 ≤ 1/25 := by nlinarith
  nlinarith [mul_le_mul h2 h3 (sq_nonneg _) (by norm_num)]

lemma curve_lt (hv : -1/2 ≤ v) (hv' : v ≤ 1/2) (hu : 0 < u) (hu' : u ≤ 1/5)
    (h : v < u) : curve v < curve u := by
  rw [←sub_neg,curve_diff]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr h) (curve_sign hv hv' hu hu')) (by positivity)

lemma curve_gt (hv : -1/2 ≤ v) (hv' : v ≤ 1/2) (hu : 0 < u) (hu' : u ≤ 1/5)
    (h : u < v) : curve u < curve v := by
  rw [←sub_pos,curve_diff]
  exact div_pos (mul_pos (sub_pos.mpr h) (curve_sign hv hv' hu hu')) (by positivity)

lemma root_unique (hd : dom d) (hu : root d u) (hv : root d v) : v=u := by
  obtain ⟨h1,h2⟩ := hd
  obtain ⟨h3,h4,h5⟩ := hu
  obtain ⟨h6,h7,h8⟩ := hv
  have hv' : -1/2 ≤ v := by linarith
  have hv'' : v ≤ 1/2 := by linarith
  have hu' : 0 < u := by linarith
  have hu'' : u ≤ 1/5 := by linarith
  rcases lt_trichotomy v u with h|h|h
  · linarith [curve_lt hv' hv'' hu' hu'' h]
  · exact h
  linarith [curve_gt hv' hv'' hu' hu'' h]

lemma roots (d : ℝ) (hd : dom d) : ∃! u, root d u := by
  have h0 := hd.1
  have h1 := hd.2
  have hc : Continuous curve := by unfold curve;fun_prop (disch := intro x;positivity)
  have hl : curve d < d := by
    rw [curve,div_lt_iff₀ (by positivity)]
    linarith [show 0 < d^3 by positivity]
  have hr : d < curve (3*d/2) := by
    rw [curve,lt_div_iff₀ (by positivity)]
    have hh : d^2 < 1/100 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hh h0]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by linarith : d ≤ 3*d/2) hc.continuousOn
    (show d ∈ Set.Icc (curve d) (curve (3*d/2)) from ⟨hl.le,hr.le⟩)
  have h : root d u := ⟨lt_of_le_of_ne hu.1 (by intro h;rw [←h] at he;linarith),
    lt_of_le_of_ne hu.2 (by intro h;rw [h] at he;linarith),he.symm⟩
  exact ⟨u,h,fun _ => root_unique hd h⟩
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

def score (d v : ℝ) := F (v+d)/4 - F v/2
lemma gap_score (d t : ℝ) : gap d t = score d ((t-d)/2) := by
  unfold gap J score
  rw [show (d- -t)/2=(t-d)/2+d by ring,show (d-t)/2= -((t-d)/2) by ring,F_even]

lemma threshold_eq (d u : ℝ) : threshold d u=score d u := by
  rw [threshold,gap_score,show (d+2*u-d)/2=u by ring]

lemma score_cont (d : ℝ) : Continuous (score d) :=
  ((cont_F.comp (continuous_id.add continuous_const)).div_const _).sub (cont_F.div_const _)

lemma score_deriv (hd : dom d) (h1 : -1/2 ≤ v) (h2 : v ≤ 1/2) :
    HasDerivAt (score d) ((D (v+d)-2*D v)/4) v := by
  obtain ⟨hd,hd'⟩ := hd
  have hh := (diff_F (x:=v+d) (by linarith) (by linarith)).comp v
    ((hasDerivAt_id' v).add_const d)
  have he := diff_F (x:=v) (by linarith) (by linarith)
  unfold score
  convert (hh.div_const 4).sub (he.div_const 2) using 1
  · rfl
  ring

def ratio (x : ℝ) := (1+x)/(1-x)
lemma log_ratio (h1 : -1 < x) (h2 : x < 1) : log (ratio x)=2*D x := by
  rw [ratio,log_div (by linarith) (by linarith),D];ring

lemma ratio_diff (hd : dom d) (_h1 : -1/2 ≤ v) (h2 : v ≤ 1/2) :
    ratio (v+d)-(ratio v)^2=(d-curve v)*(2*(1+v^2)/((1-(v+d))*(1-v)^2)) := by
  obtain ⟨hd,hd'⟩ := hd
  have hv : 0 < 1-v := by linarith
  have h : 0 < 1-(v+d) := by linarith
  unfold ratio curve
  field_simp
  ring

lemma score_sign (hd : dom d) (h1 : -1/2 ≤ v) (h2 : v ≤ 1/2) :
    (curve v < d → 0 < deriv (score d) v) ∧
    (d < curve v → deriv (score d) v < 0) := by
  have he := ratio_diff hd h1 h2
  rw [(score_deriv hd h1 h2).deriv]
  obtain ⟨hd,hd'⟩ := hd
  have hv : 0 < 1-v := by linarith
  have h : 0 < 1-(v+d) := by linarith
  have hp : 0 < 2*(1+v^2)/((1-(v+d))*(1-v)^2) := by positivity
  have hl : 0 < ratio v := div_pos (by linarith) hv
  have hr : 0 < ratio (v+d) := div_pos (by linarith) h
  have h3 := log_ratio (x:=v+d) (by linarith) (by linarith)
  have h4 := log_ratio (x:=v) (by linarith) (by linarith)
  have h5 := log_pow (ratio v) 2
  rw [Nat.cast_ofNat] at h5
  constructor
  · intro hh
    have hc : ratio v ^2 < ratio (v+d) := by linarith [mul_pos (sub_pos.mpr hh) hp]
    linarith [log_lt_log (by positivity) hc]
  intro hh
  have hc : ratio (v+d) < ratio v ^2 := by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hh) hp]
  linarith [log_lt_log hr hc]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma score_max (hd : dom d) (hu : root d u) (h1 : -1/2 ≤ v) (h2 : v ≤ 1/2) (hne : v ≠ u) :
    score d v < score d u := by
  obtain ⟨h3,h4,he⟩ := hu
  have h5 := hd.1
  have h6 := hd.2
  have h7 : 0 < u := by linarith
  have h8 : u ≤ 1/5 := by linarith
  rcases lt_or_gt_of_ne hne with h|h
  · have hmono : StrictMonoOn (score d) (Icc v u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (score_cont _).continuousOn
      rw [interior_Icc]
      rintro w ⟨hw,hw'⟩
      have hw1 : -1/2 ≤ w := h1.trans hw.le
      have hw2 : w ≤ 1/2 := by linarith
      exact (score_sign hd hw1 hw2).1 ((curve_lt hw1 hw2 h7 h8 hw').trans_eq he.symm)
    exact hmono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  have hmono : StrictAntiOn (score d) (Icc u v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (score_cont _).continuousOn
    rw [interior_Icc]
    rintro w ⟨hw,hw'⟩
    have hw1 : -1/2 ≤ w := by linarith
    have hw2 : w ≤ 1/2 := hw'.le.trans h2
    exact (score_sign hd hw1 hw2).2 (he.trans_lt (curve_gt hw1 hw2 h7 h8 hw))
  exact hmono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

lemma gap_strict (hd : dom d) (hu : root d u) (h1 : 0 ≤ t) (h2 : t ≤ 1) (hne : t ≠ d+2*u) :
    gap d t < threshold d u := by
  rw [gap_score,threshold_eq]
  have h := hd.1
  have h' := hd.2
  apply score_max hd hu (by linarith) (by linarith)
  intro he;apply hne;linarith

lemma gap_max (hd : dom d) (hu : root d u) (h1 : 0 ≤ t) (h2 : t ≤ 1) :
    gap d t ≤ threshold d u := by
  by_cases h : t=d+2*u
  · rw [h];exact le_rfl
  exact (gap_strict hd hu h1 h2 h).le

lemma root_near (hd : dom d) (hu : root d u) : u-d ≤ 7*d^3 := by
  obtain ⟨h1,h2,h3⟩ := hu
  have h0 := hd.1
  have hh : u-d = 2*u^3/(1+u^2) := by
    rw [h3,curve];field_simp;ring
  rw [hh]
  have hp : 0 < u := by linarith
  apply le_trans (div_le_self (by positivity) (by nlinarith : 1 ≤ 1+u^2))
  linarith [pow_le_pow_left₀ hp.le h2.le 3,show 0 ≤ d^3 by positivity]

lemma quart (hd : dom d) (hu : root d u) (h1 : 0 ≤ x) (h2 : y-x=u-d) (h3 : y ≤ 3*d) :
    x^4 ≤ y^4 ∧ y^4 ≤ x^4+756*d^6 := by
  have hh := hu.1
  have hy : x ≤ y := by linarith
  have hp : 0 ≤ y := h1.trans hy
  have h4 := pow_le_pow_left₀ hp h3 3
  refine ⟨pow_le_pow_left₀ h1 hy 4,?_⟩
  have hs : (y+x)*(y^2+x^2) ≤ 4*y^3 := by
    have hm := mul_le_mul (by linarith : y+x ≤ 2*y)
      (by nlinarith : y^2+x^2 ≤ 2*y^2) (by positivity) (by positivity)
    linarith
  have h5 : y-x ≤ 7*d^3 := h2.le.trans (root_near hd hu)
  have h0 := hd.1
  have hg := mul_le_mul h5 (hs.trans (by linarith : 4*y^3 ≤ 108*d^3))
    (by positivity) (by positivity)
  linarith
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma expansion (hd : dom d) (hu : root d u) :
    |threshold d u-d^2/4-7*d^4/24| ≤ 100*d^6 := by
  have h0 := hd.1
  have h1 := hd.2
  have h2 := hu.1
  have h3 := hu.2.1
  have hp : 0 < u := by linarith
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr h2.le) (root_near hd hu) 2
  obtain ⟨h4,h5⟩ := quart hd hu (x:=2*d) (y:=u+d) (by positivity) (by ring) (by linarith)
  obtain ⟨h6,h7⟩ := quart hd hu (x:=d) (y:=u) h0.le rfl (by linarith)
  obtain ⟨h8,h9⟩ := taylor (x:=u+d) (by positivity) (by linarith)
  obtain ⟨h10,h11⟩ := taylor (x:=u) hp.le (by linarith)
  have hh1 := pow_le_pow_left₀ (by positivity) (by linarith : u+d ≤ 3*d) 6
  have hh2 := pow_le_pow_left₀ hp.le (by linarith : u ≤ 3*d) 6
  have hh3 : 0 ≤ d^6 := by positivity
  rw [threshold_eq,score,abs_le]
  constructor <;> linarith [sq_nonneg (u-d)]

lemma threshold_small (hd : dom d) (hu : root d u) :
    0 ≤ threshold d u ∧ threshold d u ≤ 27/100*d^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (expansion hd hu)
  obtain ⟨h3,h4⟩ := hd
  have h5 : d^2 ≤ 1/10000 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg d)
  have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ d^4 by positivity)
  constructor <;> linarith [sq_nonneg d]

lemma threshold_pos (hd : dom d) (hu : root d u) : 0 < threshold d u := by
  have h1 := hd.1
  have h2 := hd.2
  have h3 := gap_max hd hu (t:=d) h1.le (by linarith)
  have hh := strict_F (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show d ∈ Set.Icc 0 1 from ⟨h1.le,by linarith⟩) h1
  rw [gap,J,J,show (d- -d)/2=d by ring,sub_self,zero_div,F_zero] at h3
  linarith [F_zero]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

def hist := ℕ → ℝ
def reply (c t η y : ℝ) := J c t/2-η ≤ y ∧ y ≤ J c t+η
def valid (d c : ℝ) := dy c ∧ d ≤ |c|
def allowed (K : ℕ → hist → Option ℝ) (η c : ℝ) (h : hist) :=
  ∀ j t, (∀ i, i < j → K i h ≠ none) → K j h = some t → reply c t η (h j)
def done (K : ℕ → hist → Option ℝ) (h : hist) (m : ℕ) :=
  K m h = none ∧ ∀ i, i < m → K i h ≠ none
def ok (d η : ℝ) (limit : Option ℕ) :=
  ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
    (∀ j h t, K j h = some t → dy t) ∧
    (∀ j h g, (∀ i, i < j → h i = g i) →
      K j h = K j g ∧ ans j h = ans j g) ∧
    ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist, allowed K η c h →
      ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
        (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)
def test (d η y t b : ℝ) :=
  dy t ∧ ∀ c, valid d c → reply c 0 η y → ∀ z, reply c t η z → (z ≤ b ↔ 0 < c)

lemma dy_zero : dy 0 := ⟨by norm_num,0,0,by norm_num⟩
lemma dy_one : dy 1 := ⟨by norm_num,1,0,by norm_num⟩

lemma dy_between (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) : ∃ t, dy t ∧ a < t ∧ t < b := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(b-a)) (by norm_num : (1:ℝ)<2)
  have hp : 0 < (2:ℝ)^n := by positivity
  rw [div_lt_iff₀ (by linarith : 0 < b-a)] at hn
  let j := ⌊a*2^n⌋+1
  have h1 : a < (j:ℝ)/2^n := by
    rw [lt_div_iff₀ hp]
    unfold j
    push_cast
    exact Int.lt_floor_add_one _
  have h2 : (j:ℝ)/2^n < b := by
    rw [div_lt_iff₀ hp]
    unfold j
    push_cast
    linarith [Int.floor_le (a*2^n)]
  exact ⟨_,⟨abs_le.mpr ⟨ha.trans h1.le,h2.le.trans hb⟩,j,n,rfl⟩,h1,h2⟩

lemma two_steps (h : ∀ y, ∃ t b, test d η y t b) : ok d η (some 2) := by
  choose t b ht using h
  let K := fun (j : ℕ) (g : hist) =>
    if j=0 then some (0:ℝ) else if j=1 then some (t (g 0)) else none
  let ans := fun (j : ℕ) (g : hist) => if j=2 then decide (g 1 ≤ b (g 0)) else false
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j g r hr
    unfold K at hr
    split_ifs at hr
    · rw [←Option.some.inj hr]; exact dy_zero
    · rw [←Option.some.inj hr]; exact (ht _).1
  · intro j g f hg
    unfold K ans
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | rw [hg 0 (by omega),hg 1 (by omega)];exact ⟨rfl,rfl⟩ |
      rw [hg 0 (by omega)];exact ⟨rfl,rfl⟩
  intro c hc hd g hg
  have hk : ∀ i, i < 2 → K i g ≠ none := by
    intro i hi;interval_cases i <;> simp [K]
  have h0 := hg 0 0 (fun i hi => hk i (by omega)) rfl
  have h1 := hg 1 (t (g 0)) (fun i hi => hk i (by omega)) rfl
  refine ⟨2,rfl,hk,fun l hl => (Option.some.inj hl).le,?_⟩
  simpa [ans] using (ht _).2 c ⟨hc,hd⟩ h0 (g 1) h1
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

def amp (η y : ℝ) := Real.sqrt (6*(y-η))

lemma estimate (hc : valid d c) (hr : reply c 0 η y) :
    amp η y ≤ |c| ∧ |c|^2 ≤ (8/3)*(amp η y)^2+32*η := by
  obtain ⟨h1,h2⟩ := hr
  rw [J_abs,sub_zero] at h1 h2
  obtain ⟨hl,hu⟩ := F_bounds (abs_nonneg c) (hc.1.1.trans (by norm_num))
  constructor
  · rw [amp,sqrt_le_iff]
    exact ⟨abs_nonneg _,by linarith⟩
  have hs : 6*(y-η) ≤ (amp η y)^2 := by
    unfold amp
    by_cases h : 0 ≤ 6*(y-η)
    · rw [sq_sqrt h]
    exact le_trans (by linarith) (sq_nonneg _)
  linarith

lemma small_amp (hd : dom d) (hc : valid d c) (hr : reply c 0 η y)
    (he : η ≤ 27/100*d^2) (hm : amp η y ≤ 7*d/5) : |c| ≤ 4*d := by
  have h0 := hd.1
  have hp : 0 ≤ amp η y := sqrt_nonneg _
  have ht := pow_le_pow_left₀ hp hm 2
  have hb := (estimate hc hr).2
  nlinarith [abs_nonneg c]

lemma big_amp (hd : dom d) (hc : valid d c) (hr : reply c 0 η y)
    (he : η ≤ 27/100*d^2) (hm : 7*d/5 < amp η y) : |c| ≤ (14/5)*amp η y := by
  have h0 := hd.1
  have ht := pow_le_pow_left₀ (by positivity) hm.le 2
  have hb := (estimate hc hr).2
  nlinarith [abs_nonneg c]

lemma high_test (hd : dom d) (he : η ≤ 27/100*d^2) (hm : 2/5 ≤ amp η y) :
    test d η y 1 (3/50+η) := by
  have h0 := hd.1
  have h1 := hd.2
  have hs : η ≤ 1/1000 := by nlinarith
  refine ⟨dy_one,?_⟩
  rintro c hc hr z ⟨hz,hz'⟩
  have hp := (estimate hc hr).1
  obtain ⟨hl,hu⟩ := abs_le.mp hc.1.1
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos hn] at hp
    have hl' := J_lower (x:=6/5) (c:=c) (t:=1) (by rw [abs_of_neg (by linarith)];linarith)
      (by rw [abs_le];constructor <;> linarith) (by norm_num) le_rfl
    linarith
  intro h
  rw [abs_of_pos h] at hp
  have hh := J_upper (c:=c) (t:=1) (x:=3/5) (by rw [abs_le];constructor <;> linarith)
    (by norm_num)
  linarith
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma big_test (hd : dom d) (he : η ≤ 27/100*d^2) (hm : 7*d/5 < amp η y) :
    ∃ t b, test d η y t b := by
  rcases le_or_gt (2/5) (amp η y) with h|h
  · exact ⟨_,_,high_test hd he h⟩
  have h0 := hd.1
  have hp : 0 < amp η y := by linarith
  obtain ⟨t,ht,h1,h2⟩ := dy_between (a:=19/10*amp η y) (b:=2*amp η y)
    (by linarith) (by linarith) (by linarith)
  refine ⟨t,(amp η y)^2/6+η,ht,?_⟩
  rintro c hc hr z ⟨hz,hz'⟩
  have hu := big_amp hd hc hr he hm
  have hl := (estimate hc hr).1
  constructor
  · intro hf
    by_contra! hn
    rw [abs_of_nonpos hn] at hl hu
    have hh := J_lower (x:=29/10*amp η y) (c:=c) (t:=t)
      (by rw [abs_of_neg (by linarith)];linarith) (by rw [abs_le];constructor <;> linarith)
      (by positivity) (by linarith)
    linarith [pow_le_pow_left₀ (by positivity) hm.le 2,sq_pos_of_pos h0]
  intro hh
  rw [abs_of_pos hh] at hl hu
  exact hz'.trans (add_le_add_left (J_upper (x:=amp η y) (c:=c) (t:=t)
    (by rw [abs_le];constructor <;> linarith) (by linarith)) _)

lemma pos_case (hd : dom d) (hc : c ≤ 4*d) (hc' : d < c)
    (ht : 3*d ≤ t) (ht' : t ≤ 1) : J c t < J d t := by
  have h0 := hd.1
  rw [J_abs,J_abs d,abs_of_neg (show d-t < 0 by linarith)]
  apply F_lt (abs_nonneg _) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

lemma neg_case (hd : dom d) (hc : -1 ≤ c) (hc' : c < -d)
    (ht : 3*d ≤ t) (ht' : t ≤ 1) : J d (-t) < J c t := by
  have h0 := hd.1
  rw [J_abs,J_abs c,abs_of_pos (show 0 < d- -t by linarith),abs_of_neg (show c-t < 0 by linarith)]
  exact F_lt (by linarith) (by linarith) (by linarith)

lemma low_test (hd : dom d) (he : η ≤ 27/100*d^2) (hm : amp η y ≤ 7*d/5)
    (ht : dy t) (ht' : 3*d ≤ t) (hg : η ≤ gap d t) (hs : η < gap d t ∨ ¬dy d) :
    test d η y t (J d t+η) := by
  have h0 := hd.1
  have ht1 := (abs_le.mp ht.1).2
  refine ⟨ht,?_⟩
  rintro c hc hr z ⟨hz,hz'⟩
  have hh := small_amp hd hc hr he hm
  have hl := hc.2
  unfold gap at *
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos hn] at hl
    rcases lt_or_eq_of_le (by linarith : c ≤ -d) with h1|h1
    · linarith [neg_case hd (abs_le.mp hc.1.1).1 h1 ht' ht1]
    have hu : dy d := by
      obtain ⟨ha,j,l,hj⟩ := hc.1
      refine ⟨by rwa [h1,abs_neg] at ha,-j,l,?_⟩
      rw [h1] at hj
      rw [Int.cast_neg,neg_div,←hj,neg_neg]
    have hj : J c t = J d (-t) := by
      rw [h1,J,J,show (-d-t)/2= -((d- -t)/2) by ring,F_even]
    linarith [hs.resolve_right (not_not.mpr hu)]
  intro hp
  rw [abs_of_pos hp] at hl hh
  rcases lt_or_eq_of_le hl with h1|h1
  · linarith [pos_case hd hh h1 ht' ht1]
  rwa [h1]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

open Filter Topology

lemma choose_right {P : ℝ → Prop} (ha : -1 ≤ a) (ha' : a < 1) (h : ∀ᶠ b in 𝓝 a, P b) :
    ∃ b, dy b ∧ a < b ∧ P b := by
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨b,hb,h1,h2⟩ := dy_between ha (min_le_left 1 (a+ε))
    (lt_min ha' (by linarith))
  refine ⟨b,hb,h1,hε' ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(lt_min_iff.mp h2).2]

lemma cont_gap (d : ℝ) : Continuous (gap d) := by
  have he : gap d = fun t => score d ((t-d)/2) := funext (gap_score d)
  rw [he]
  exact (score_cont d).comp ((continuous_id.sub continuous_const).div_const _)

lemma threshold_probe (hd : dom d) (hu : root d u) (he : η < threshold d u) :
    ∃ t, dy t ∧ 3*d ≤ t ∧ η < gap d t := by
  have h0 := hd.1
  have h1 := hd.2
  have h2 := hu.1
  have h3 := hu.2.1
  have hh : ∀ᶠ b in 𝓝 (d+2*u), η < gap d b :=
    (cont_gap d).continuousAt.eventually (lt_mem_nhds (show η < gap d (d+2*u) from he))
  obtain ⟨b,hb,hb',hgap⟩ := choose_right (by linarith) (by linarith) hh
  exact ⟨_,hb,by linarith,hgap⟩

lemma achieve (hd : dom d) (hu : root d u)
    (h : η < threshold d u ∨ (η = threshold d u ∧ ¬dy d ∧ dy (d+2*u))) :
    ok d η (some 2) := by
  have he : η ≤ 27/100*d^2 := by
    have ht := (threshold_small hd hu).2
    rcases h with h|⟨h,_,_⟩ <;> linarith
  apply two_steps
  intro y
  rcases le_or_gt (amp η y) (7*d/5) with h0|h0
  · rcases h with h|⟨rfl,h1,h2⟩
    · obtain ⟨t,ht,ht',hg⟩ := threshold_probe hd hu h
      exact ⟨_,_,low_test hd he h0 ht ht' hg.le (.inl hg)⟩
    exact ⟨_,_,low_test hd he h0 h2 (by linarith [hu.1]) le_rfl (.inr h1)⟩
  exact big_test hd he h0
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

structure Strategy (d η : ℝ) (L : Option ℕ) (K : ℕ → hist → Option ℝ) (B : ℕ → hist → Bool) : Prop where
  good : ∀ j h t, K j h = some t → dy t
  past : ∀ j h g, (∀ i, i < j → h i = g i) → K j h=K j g ∧ B j h=B j g
  correct : ∀ c, valid d c → ∀ h, allowed K η c h → ∃ m,
    done K h m ∧ (∀ l, L=some l → m ≤ l) ∧ (B m h=true ↔ 0 < c)

lemma obtain_strategy (ho : ok d η L) : ∃ K B, Strategy d η L K B := by
  obtain ⟨K,B,hg,hp,hf⟩ := ho
  refine ⟨K,B,hg,hp,?_⟩
  intro c hc h hh
  obtain ⟨m,h1,h2,h3,h4⟩ := hf c hc.1 hc.2 h hh
  exact ⟨m,⟨h1,h2⟩,h3,h4⟩

def stage (K : ℕ → hist → Option ℝ) (W : ℕ → Option ℝ → ℝ) : ℕ → hist
  | 0 => fun _ => 0
  | n+1 => fun j => if j=n then W n (K n (stage K W n)) else stage K W n j

def run (K : ℕ → hist → Option ℝ) (W : ℕ → Option ℝ → ℝ) : hist :=
  fun n => stage K W (n+1) n

lemma stable (K : ℕ → hist → Option ℝ) (W : ℕ → Option ℝ → ℝ) (hi : i < n) :
    run K W i=stage K W n i := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp only [stage,ite_eq_right (by omega : i ≠ n),ih]

namespace Strategy
variable (S : Strategy d η L K B)
include S

lemma read (W : ℕ → Option ℝ → ℝ) (j : ℕ) : run K W j=W j (K j (run K W)) := by
  have he := (S.past j (run K W) (stage K W j) (fun i hi => stable _ _ hi)).1
  rw [he]
  change stage K W (j+1) j=_
  simp [stage]

lemma extend (hη : 0 ≤ η) (hc : valid d c)
    (hh : ∀ j < n, ∀ t, K j f=some t → reply c t η (f j)) :
    ∃ g : hist, (∀ j < n, g j=f j) ∧ allowed K η c g := by
  let W := fun (j : ℕ) (o : Option ℝ) => if j<n then f j else J c (o.getD 0)
  let g := run K W
  have he (j : ℕ) (hj : j < n) : g j=f j := by
    rw [show g j=W j (K j g) from S.read W j]
    simp [W,hj]
  refine ⟨g,he,?_⟩
  intro j t _ ht
  by_cases hj : j<n
  · rw [he _ hj]
    have eq := (S.past j g f (fun i hi => he i (by omega))).1
    exact hh _ hj t (eq.symm.trans ht)
  have hp := J_nonneg hc.1.1 (S.good j g t ht).1
  rw [show g j=W j (K j g) from S.read W j,ht]
  simp only [W,ite_eq_right hj,Option.getD_some,reply]
  constructor <;> linarith

end Strategy
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

namespace Strategy
variable (S : Strategy d η L K B)
include S
lemma shared (hc : done K f m) (hc' : done K g n)
    (hh : ∀ i, i < min m n → f i=g i) : B m f=B n g := by
  rcases lt_trichotomy m n with h|h|h
  · have he := (S.past m f g (fun i hi => hh i (by omega))).1
    exact (hc'.2 m h (he.symm.trans hc.1)).elim
  · subst n
    exact (S.past m f g (fun i hi => hh i (by omega))).2
  have he := (S.past n f g (fun i hi => hh i (by omega))).1
  exact (hc.2 n h (he.trans hc'.1)).elim

lemma impossible (h1 : 0 < a) (h2 : b < 0) (ha : valid d a) (hb : valid d b)
    (hf : allowed K η a f) (hg : allowed K η b g)
    (hh : ∀ m n, (∀ l, L=some l → m ≤ l) → (∀ l, L=some l → n ≤ l) →
      ∀ i, i < min m n → f i=g i) : False := by
  obtain ⟨m,hm,hm',hm''⟩ := S.correct a ha f hf
  obtain ⟨n,hn,hn',hn''⟩ := S.correct b hb g hg
  have he := S.shared hm hn (hh m n hm' hn')
  exact h2.not_gt (hn''.mp (he.symm.trans (hm''.mpr h1)))

lemma forever (h1 : 0 < a) (h2 : b < 0) (ha : valid d a) (hb : valid d b)
    (hh : ∀ j t, K j f=some t → reply a t η (f j) ∧ reply b t η (f j)) : False :=
  S.impossible h1 h2 ha hb (f:=f) (g:=f)
    (fun j t _ h => (hh j t h).1) (fun j t _ h => (hh j t h).2)
    (fun _ _ _ _ _ _ => rfl)

lemma bounded (hl : L=some n) (hη : 0 ≤ η) (h1 : 0 < a) (h2 : b < 0)
    (ha : valid d a) (hb : valid d b)
    (hh : ∀ j < n, ∀ t, K j f=some t → reply a t η (f j) ∧ reply b t η (f j)) : False := by
  obtain ⟨g,hg,hg'⟩ := S.extend (f:=f) (n:=n) hη ha (fun j hj t h => (hh j hj t h).1)
  obtain ⟨g',hk,hk'⟩ := S.extend (f:=f) (n:=n) hη hb (fun j hj t h => (hh j hj t h).2)
  exact S.impossible h1 h2 ha hb hg' hk' (fun m _ hm _ i hi =>
    (hg _ ((lt_min_iff.mp hi).1.trans_le (hm _ hl))).trans
      (hk _ ((lt_min_iff.mp hi).1.trans_le (hm _ hl))).symm)
end Strategy
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma dy_neg (h : dy t) : dy (-t) := by
  obtain ⟨ha,j,l,hj⟩ := h
  exact ⟨by rwa [abs_neg],-j,l,by rw [Int.cast_neg,neg_div,hj]⟩

lemma J_sym (c t : ℝ) : J (-c) (-t) = J c t := by
  rw [J,J,show (-c- -t)/2= -((c-t)/2) by ring,F_even]

lemma J_sign (c t : ℝ) : J (-c) t = J c (-t) := by
  simpa using J_sym c (-t)

lemma valid_neg (hc : valid d c) : valid d (-c) :=
  ⟨dy_neg hc.1,by rw [abs_neg];exact hc.2⟩

lemma dy_shift (ht : dy t) (h1 : 0 ≤ t) (h2 : t ≤ 1/4) : dy (2*t+1/8) := by
  obtain ⟨_,j,l,hj⟩ := ht
  refine ⟨by rw [abs_le];constructor <;> linarith,16*j+2^l,l+3,?_⟩
  push_cast
  rw [hj,pow_add]
  field_simp
  ring

lemma one_small (hd : dom d) (ht : dy t) (h1 : 0 ≤ t) (h2 : t ≤ 1/4) (hη : 0 ≤ η) :
    ∃ a b y, 0 < a ∧ b < 0 ∧ valid d a ∧ valid d b ∧ reply a t η y ∧ reply b t η y := by
  have ha := dy_shift ht h1 h2
  have hb : dy (1/8) := ⟨by norm_num,1,3,by norm_num⟩
  have h := hd.2
  have h3 := J_nonneg ha.1 ht.1
  have he : J (-(1/8)) t = J (2*t+1/8) t := by
    rw [J_sign,J,J,show ((1:ℝ)/8- -t)/2=(2*t+1/8-t)/2 by ring]
  refine ⟨_,_,J (2*t+1/8) t,by linarith,by norm_num,
    ⟨ha,by rw [abs_of_pos (by linarith)];linarith⟩,
    valid_neg ⟨hb,by norm_num;linarith⟩,?_,?_⟩
  · constructor <;> linarith
  constructor <;> linarith

lemma one_large (hd : dom d) (ht : dy t) (h1 : 1/4 ≤ t) (hη : 0 ≤ η) :
    ∃ a b y, 0 < a ∧ b < 0 ∧ valid d a ∧ valid d b ∧ reply a t η y ∧ reply b t η y := by
  have h2 := (abs_le.mp ht.1).2
  have hv : valid d (1/64) :=
    ⟨⟨by norm_num,1,6,by norm_num⟩,by norm_num;linarith [hd.2]⟩
  have hu := J_upper (c:= -(1/64)) (t:=t) (x:=17/16*t)
    (by rw [abs_le];constructor <;> linarith) (by linarith)
  have hl := J_lower (c:=1/64) (t:=t) (x:=15/16*t)
    (by rw [abs_of_neg (by linarith)];linarith)
    (by rw [abs_le];constructor <;> linarith) (by linarith) (by linarith)
  have hm : J (1/64) t ≤ J (-(1/64)) t := by
    rw [J_abs,J_abs,abs_of_neg (show (1:ℝ)/64-t < 0 by linarith),
      abs_of_neg (show -(1/64:ℝ)-t < 0 by linarith)]
    exact F_le (by linarith) (by linarith) (by linarith)
  refine ⟨_,_,J (1/64) t,by norm_num,by norm_num,hv,valid_neg hv,?_,?_⟩
  all_goals constructor <;> linarith [sq_nonneg t]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma one_ambiguous (hd : dom d) (ht : dy t) (hη : 0 ≤ η) :
    ∃ a b y, 0 < a ∧ b < 0 ∧ valid d a ∧ valid d b ∧ reply a t η y ∧ reply b t η y := by
  have h0 (s : ℝ) (hs : dy s) (hl : 0 ≤ s) :
      ∃ a b y, 0 < a ∧ b < 0 ∧ valid d a ∧ valid d b ∧ reply a s η y ∧ reply b s η y := by
    rcases le_total s (1/4) with h|h
    · exact one_small hd hs hl h hη
    exact one_large hd hs h hη
  rcases le_total 0 t with h|h
  · exact h0 t ht h
  obtain ⟨a,b,y,ha,hb,h1,h2,h3,h4⟩ := h0 (-t) (dy_neg ht) (by linarith)
  refine ⟨-b,-a,y,by linarith,by linarith,valid_neg h2,valid_neg h1,?_,?_⟩
  · rwa [reply,J_sign]
  rwa [reply,J_sign]

lemma no_one (hd : dom d) (hη : 0 ≤ η) : ¬ok d η (some 1) := by
  intro ho
  obtain ⟨K,B,S⟩ := obtain_strategy ho
  let f : hist := fun _ => 0
  let r := (K 0 f).getD 0
  have ht : dy r := by
    unfold r
    cases hh : K 0 f with
    | none => exact dy_zero
    | some t => exact S.good 0 f t hh
  obtain ⟨a,b,y,ha,hb,h1,h2,h3,h4⟩ := one_ambiguous hd ht hη
  let g : hist := fun _ => y
  apply S.bounded (f:=g) rfl hη ha hb h1 h2
  intro j hj t h
  rw [show j=0 by omega] at h ⊢
  have he := (S.past 0 f g (fun i hi => by omega)).1.trans h
  have hr : r=t := by unfold r;rw [he];rfl
  rw [←hr]
  exact ⟨h3,h4⟩

def mid (d t : ℝ) := (J d (-|t|)/2 + J d |t|)/2

lemma overlap (hd : 0 < d) (hd' : d ≤ 1) (ht : dy t) (he : gap d |t| ≤ η) :
    reply d t η (mid d t) ∧ reply (-d) t η (mid d t) := by
  have hh : J d |t| ≤ J d (-|t|) := by
    rw [J_abs,J_abs d (-|t|),abs_of_pos (show 0 < d- -|t| by linarith [abs_nonneg t])]
    apply F_le (abs_nonneg _) (by linarith [ht.1])
    rw [abs_le];constructor <;> linarith [abs_nonneg t]
  unfold reply mid gap at *
  rw [J_sign]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at *
    constructor <;> constructor <;> linarith
  rw [abs_of_nonpos h,neg_neg] at *
  constructor <;> constructor <;> linarith
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma no_strategy (hc : valid d c) (hc' : 0 < c) (hh : ∀ t, dy t → gap c |t| ≤ η) :
    ¬ok d η L := by
  intro ho
  obtain ⟨K,B,S⟩ := obtain_strategy ho
  let W := fun (_ : ℕ) (o : Option ℝ) => mid c (o.getD 0)
  apply S.forever (f:=run K W) hc' (neg_neg_of_pos hc') hc (valid_neg hc)
  intro j t ht
  have hp := S.good j _ _ ht
  rw [S.read,ht]
  exact overlap hc' (abs_le.mp hc.1.1).2 hp (hh _ hp)

lemma joint_gap : Continuous (fun p : ℝ × ℝ => gap p.1 p.2) := by
  have hc := cont_J.comp (continuous_fst.prodMk continuous_snd.neg)
  exact (hc.div_const 4).sub (cont_J.div_const 2)

lemma above (hd : dom d) (hu : root d u) (he : threshold d u < η) : ¬ok d η L := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h := hs.uniformContinuousOn_of_continuous joint_gap.continuousOn
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp h _ (sub_pos.mpr he)
  have h0 := hd.1
  have h1 := hd.2
  obtain ⟨c,hc,hc',hc''⟩ := dy_between (by linarith : -1 ≤ d) (min_le_left 1 (d+δ))
    (lt_min (by linarith) (by linarith))
  have hp : 0 < c := by linarith
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hc''
  apply no_strategy (c:=c) ⟨hc,by rw [abs_of_pos hp];exact hc'.le⟩ hp
  intro t ht
  have ht' : |t| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,ht.1⟩
  have ha : dist (c,|t|) (d,|t|) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self,Real.dist_eq,max_lt_iff,abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,hδ⟩
  have hb := hδ' (c,|t|) ⟨⟨hp.le,hl.le⟩,ht'⟩ (d,|t|) ⟨⟨h0.le,by linarith⟩,ht'⟩ ha
  change dist (gap c |t|) (gap d |t|) < _ at hb
  rw [Real.dist_eq,abs_lt] at hb
  linarith [gap_max hd hu ht'.1 ht'.2]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}


def step (n : ℕ) := 1/(2:ℝ)^n
lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
def grid (h t : ℝ) := dy t ∧ ∃ z : ℤ, t = z*h
lemma grid_one (n : ℕ) : grid (step n) 1 :=
  ⟨dy_one,2^n,by unfold step; push_cast; field_simp⟩

lemma grid_of (j : ℤ) (ht : |t| ≤ 1) (h : t = j * step n) : grid (step n) t :=
  ⟨⟨ht,j,n,by rw [h,step];ring⟩,j,h⟩

lemma grid_between (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a + step n < b) :
    ∃ t, grid (step n) t ∧ a < t ∧ t < b := by
  let j := ⌊a/step n⌋+1
  have hp := step_pos n
  have h1 : a < (j:ℝ)*step n := by
    rw [←div_lt_iff₀ hp]
    unfold j; push_cast; exact Int.lt_floor_add_one _
  have h2 : (j:ℝ)*step n < b := by
    unfold j; push_cast
    linarith [(le_div_iff₀ hp).mp (Int.floor_le (a/step n))]
  exact ⟨_,grid_of j (abs_le.mpr ⟨ha.trans h1.le,h2.le.trans hb⟩) rfl,h1,h2⟩

def okG (step : ℝ) (d η : ℝ) (limit : Option ℕ) :=
  ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
    (∀ j h t, K j h = some t → grid step t) ∧
    (∀ j h g, (∀ i, i < j → h i = g i) →
      K j h = K j g ∧ ans j h = ans j g) ∧
    ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist, allowed K η c h →
      ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
        (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)
lemma two_grid (h : ∀ y, ∃ t b, grid (step n) t ∧ test d η y t b) : okG (step n) d η (some 2) := by
  choose t b ht using h
  let K := fun (j : ℕ) (g : hist) =>
    if j=0 then some (0:ℝ) else if j=1 then some (t (g 0)) else none
  let ans := fun (j : ℕ) (g : hist) => if j=2 then decide (g 1 ≤ b (g 0)) else false
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j g r hr
    unfold K at hr
    split_ifs at hr
    · rw [←Option.some.inj hr]; exact ⟨dy_zero,0,by simp⟩
    · rw [←Option.some.inj hr]; exact (ht _).1
  · intro j g f hg
    unfold K ans
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | rw [hg 0 (by omega),hg 1 (by omega)];exact ⟨rfl,rfl⟩ |
      rw [hg 0 (by omega)];exact ⟨rfl,rfl⟩
  intro c hc hd g hg
  have hk : ∀ i, i < 2 → K i g ≠ none := by
    intro i hi;interval_cases i <;> simp [K]
  have h0 := hg 0 0 (fun i hi => hk i (by omega)) rfl
  have h1 := hg 1 (t (g 0)) (fun i hi => hk i (by omega)) rfl
  refine ⟨2,rfl,hk,fun l hl => (Option.some.inj hl).le,?_⟩
  simpa [ans] using (ht _).2.2 c ⟨hc,hd⟩ h0 (g 1) h1
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}

lemma big_grid (hs : step n ≤ d/10) (hd : dom d) (he : η ≤ 27/100*d^2) (hm : 7*d/5 < amp η y) :
    ∃ t b, grid (step n) t ∧ test d η y t b := by
  rcases le_or_gt (2/5) (amp η y) with h|h
  · exact ⟨_,_,grid_one _,high_test hd he h⟩
  have h0 := hd.1
  have hp : 0 < amp η y := by linarith
  obtain ⟨t,ht,h1,h2⟩ := grid_between (n:=n) (a:=19/10*amp η y) (b:=2*amp η y)
    (by linarith) (by linarith) (by linarith)
  refine ⟨t,(amp η y)^2/6+η,ht,ht.1,?_⟩
  rintro c hc hr z ⟨hz,hz'⟩
  have hu := big_amp hd hc hr he hm
  have hl := (estimate hc hr).1
  constructor
  · intro hf
    by_contra! hn
    rw [abs_of_nonpos hn] at hl hu
    have hh := J_lower (x:=29/10*amp η y) (c:=c) (t:=t)
      (by rw [abs_of_neg (by linarith)];linarith) (by rw [abs_le];constructor <;> linarith)
      (by positivity) (by linarith)
    linarith [pow_le_pow_left₀ (by positivity) hm.le 2,sq_pos_of_pos h0]
  intro hh
  rw [abs_of_pos hh] at hl hu
  exact hz'.trans (add_le_add_left (J_upper (x:=amp η y) (c:=c) (t:=t)
    (by rw [abs_le];constructor <;> linarith) (by linarith)) _)

lemma pos_g (hd : dom d) (hc : c ≤ 4*d) (hc' : d < c)
    (ht : 13*d/5 ≤ t) (ht' : t ≤ 1) : J c t < J d t := by
  have h0 := hd.1
  rw [J_abs,J_abs d,abs_of_neg (show d-t < 0 by linarith)]
  apply F_lt (abs_nonneg _) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

lemma neg_g (hd : dom d) (hc : -1 ≤ c) (hc' : c < -d)
    (ht : 13*d/5 ≤ t) (ht' : t ≤ 1) : J d (-t) < J c t := by
  have h0 := hd.1
  rw [J_abs,J_abs c,abs_of_pos (show 0 < d- -t by linarith),abs_of_neg (show c-t < 0 by linarith)]
  exact F_lt (by linarith) (by linarith) (by linarith)

lemma low_g (hd : dom d) (he : η ≤ 27/100*d^2) (hm : amp η y ≤ 7*d/5)
    (ht : dy t) (ht' : 13*d/5 ≤ t) (hg : η ≤ gap d t) (hs : η < gap d t ∨ ¬dy d) :
    test d η y t (J d t+η) := by
  have h0 := hd.1
  have ht1 := (abs_le.mp ht.1).2
  refine ⟨ht,?_⟩
  rintro c hc hr z ⟨hz,hz'⟩
  have hh := small_amp hd hc hr he hm
  have hl := hc.2
  unfold gap at *
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos hn] at hl
    rcases lt_or_eq_of_le (by linarith : c ≤ -d) with h1|h1
    · linarith [neg_g hd (abs_le.mp hc.1.1).1 h1 ht' ht1]
    have hu : dy d := by
      obtain ⟨ha,j,l,hj⟩ := hc.1
      refine ⟨by rwa [h1,abs_neg] at ha,-j,l,?_⟩
      rw [h1] at hj
      rw [Int.cast_neg,neg_div,←hj,neg_neg]
    have hj : J c t = J d (-t) := by
      rw [h1,J,J,show (-d-t)/2= -((d- -t)/2) by ring,F_even]
    linarith [hs.resolve_right (not_not.mpr hu)]
  intro hp
  rw [abs_of_pos hp] at hl hh
  rcases lt_or_eq_of_le hl with h1|h1
  · linarith [pos_g hd hh h1 ht' ht1]
  rwa [h1]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma sufficientG (hd : dom d) (hs : step n ≤ d/10)
    (ht : grid (step n) t) (ht' : 13*d/5 ≤ t)
    (hg : d^2/4 ≤ gap d t) (hs' : d^2/4 < gap d t ∨ ¬dy d) :
    okG (step n) d (d^2/4) (some 2) := by
  apply two_grid
  intro y
  have he : d^2/4 ≤ 27/100*d^2 := by linarith [sq_nonneg d]
  rcases le_or_gt (amp (d^2/4) y) (7*d/5) with hm|hm
  · exact ⟨_,_,ht,low_g hd he hm ht.1 ht' hg hs'⟩
  exact big_grid hs hd he hm

lemma necessaryG (hd : dom d) (hs : 0 < s) (ho : okG s d η L) :
    ∃ t, grid s t ∧ 0 ≤ t ∧ η ≤ gap d t := by
  by_contra! hn
  let A := {t | grid s t ∧ 0 ≤ t}
  have ha : A.Finite := by
    refine ((Set.finite_Icc 0 ⌊1/s⌋).image (fun i : ℤ => (i:ℝ)*s)).subset ?_
    rintro t ⟨⟨ht,j,rfl⟩,hp⟩
    have hj := nonneg_of_mul_nonneg_left hp hs
    refine ⟨j,⟨by exact_mod_cast hj,Int.le_floor.mpr ((le_div_iff₀ hs).mpr ?_)⟩,rfl⟩
    exact (abs_le.mp ht.1).2
  have he : ∀ᶠ c in 𝓝 d, ∀ t ∈ A, gap c t < η := by
    rw [Filter.eventually_all_finite ha]
    intro t ht
    exact ((joint_gap.comp (continuous_id.prodMk (continuous_const (y:=t)))).continuousAt).eventually
      (gt_mem_nhds (hn t ht.1 ht.2))
  obtain ⟨c,hc,hc',hh⟩ := choose_right (by linarith [hd.1]) (by linarith [hd.2]) he
  have hp := hd.1.trans hc'
  have hv : valid d c := ⟨hc,by rw [abs_of_pos hp]; exact hc'.le⟩
  obtain ⟨K,B,hg,hpast,hf⟩ := ho
  have S : Strategy d η L K B := by
    refine ⟨fun j h t h' => (hg j h t h').1,hpast,?_⟩
    intro c hc h hh
    obtain ⟨m,h1,h2,h3,h4⟩ := hf c hc.1 hc.2 h hh
    exact ⟨m,⟨h1,h2⟩,h3,h4⟩
  let W := fun (_ : ℕ) (o : Option ℝ) => mid c (o.getD 0)
  apply S.forever (f:=run K W) hp (neg_neg_of_pos hp) hv (valid_neg hv)
  intro j t ht
  rw [S.read,ht]
  apply overlap hp (abs_le.mp hc.1).2 (S.good j _ _ ht)
  apply (hh |t| ?_).le
  obtain ⟨ht',i,hi⟩ := hg j _ _ ht
  refine ⟨?_,abs_nonneg _⟩
  rcases le_total 0 t with ht0|ht0
  · rw [abs_of_nonneg ht0]; exact ⟨ht',i,hi⟩
  rw [abs_of_nonpos ht0]
  exact ⟨dy_neg ht',-i,by rw [Int.cast_neg,neg_mul,hi]⟩
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma coarsen (hd : dom d) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : d^2/4 ≤ gap d t) :
    |t-3*d| ≤ 60*d^2 := by
  have h := hd.1
  have h' := hd.2
  have h1 := J_upper (x:=d+t) (t:=-t) (c:=d) (by rw [sub_neg_eq_add,abs_of_pos (by linarith)]) (by linarith)
  have h2 := J_lower (x:=|d-t|) (c:=d) (t:=t) le_rfl
    (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    (by rw [abs_le]; constructor <;> linarith)
  rw [sq_abs] at h2
  unfold gap at hg
  have hu : t ≤ 10*d := by
    by_contra! hn
    linarith [mul_pos (sub_pos.mpr hn) (by linarith : 0 < t),sq_nonneg d]
  let r := (d+t)/2
  have hr : 0 ≤ r := by unfold r; linarith
  have hr' : r ≤ 6*d := by unfold r;linarith
  have ha := (taylor hr (by linarith)).2
  rw [J,sub_neg_eq_add] at hg
  have hb := pow_le_pow_left₀ hr hr' 4
  have hc : r^6 ≤ r^4 := pow_le_pow_of_le_one hr (by linarith) (by decide)
  have he : (t-3*d)^2 ≤ (60*d^2)^2 := by
    change F r/4 - _ ≥ _ at hg
    unfold r at *
    linarith [show 0 ≤ d^4 by positivity]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

lemma quartG (hd : dom d) (hx : 0 ≤ x) (hx' : x ≤ 3*d)
    (hy : 0 ≤ y) (hy' : y ≤ 3*d) (he : |x-y| ≤ 30*d^2) :
    |x^4-y^4| ≤ 3240*d^5 := by
  have h := hd.1
  rw [show x^4-y^4=(x-y)*(x+y)*(x^2+y^2) by ring,abs_mul,abs_mul,
    abs_of_nonneg (add_nonneg hx hy),abs_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  calc
    _ ≤ (30*d^2)*(6*d)*(18*d^2) := by
      gcongr
      · linarith
      · linarith [pow_le_pow_left₀ hx hx' 2,pow_le_pow_left₀ hy hy' 2]
    _ = _ := by ring
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma expansionG (hd : dom d) (he : |t-3*d| ≤ 60*d^2) :
    |32*(gap d t-d^2/4)+(t-3*d)^2-(28/3)*d^4| ≤ 20000*d^5 := by
  have h := hd.1
  have h' := hd.2
  have hs : 60*d^2 ≤ 3*d/5 := by nlinarith
  obtain ⟨ha,hb⟩ := abs_le.mp he
  have hx : 0 ≤ (t+d)/2 := by linarith
  have hx' : (t+d)/2 ≤ 3*d := by linarith
  have hy : 0 ≤ (t-d)/2 := by linarith
  have hy' : (t-d)/2 ≤ 3*d := by linarith
  obtain ⟨hx1,hx2⟩ := taylor hx (by linarith)
  obtain ⟨hy1,hy2⟩ := taylor hy (by linarith)
  obtain ⟨hx3,hx4⟩ := abs_le.mp (quartG hd hx hx' (y:=2*d) (by positivity)
    (by linarith) (by rw [abs_le]; constructor <;> linarith))
  obtain ⟨hy3,hy4⟩ := abs_le.mp (quartG hd hy hy' h.le (by linarith)
    (by rw [abs_le]; constructor <;> linarith))
  have hx5 := pow_le_pow_left₀ hx hx' 6
  have hy5 := pow_le_pow_left₀ hy hy' 6
  have hd6 : d^6 ≤ d^5 := pow_le_pow_of_le_one h.le (by linarith) (by decide)
  rw [gap_score,score,show (t-d)/2+d=(t+d)/2 by ring,abs_le]
  constructor <;> linarith [show 0 ≤ d^5 by positivity]

def κ := Real.sqrt (28/3)
lemma κ_bounds : 3 ≤ κ ∧ κ ≤ 4 := by
  unfold κ
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 28/3)
  have hp := Real.sqrt_nonneg (28/3)
  constructor <;> nlinarith

lemma κ_sq : κ^2 = 28/3 := Real.sq_sqrt (by norm_num)

lemma enoughG (hd : dom d) (ht : |t-3*d| < κ*d^2 - 10000*d^3) :
    d^2/4 < gap d t := by
  have hp := hd.1
  have hm := mul_le_mul_of_nonneg_right κ_bounds.2 (sq_nonneg d)
  have hl := mul_le_mul_of_nonneg_right κ_bounds.1 (sq_nonneg d)
  have he := (abs_le.mp (expansionG hd (t:=t) (by linarith [show 0 ≤ d^3 by positivity,sq_nonneg d]))).1
  have h := mul_lt_mul_of_pos_right (show 10000*d^3 < κ*d^2 - |t-3*d| by linarith)
    (show 0 < κ*d^2 + |t-3*d| by linarith [abs_nonneg (t-3*d),sq_pos_of_pos hp])
  have hf := mul_le_mul_of_nonneg_left
    (show 3*d^2 ≤ κ*d^2 + |t-3*d| by linarith [abs_nonneg (t-3*d)]) (show 0 ≤ 10000*d^3 by positivity)
  have hk := congrArg (fun z => z*d^4) κ_sq
  linarith [sq_abs (t-3*d),show 0 ≤ d^5 by positivity]

lemma narrowG (hd : dom d) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : d^2/4 ≤ gap d t) :
    |t-3*d| ≤ κ*d^2 + 10000*d^3 := by
  have hp := hd.1
  have hl := mul_le_mul_of_nonneg_right κ_bounds.1 (sq_nonneg d)
  have he := (abs_le.mp (expansionG hd (coarsen hd ht ht' hg))).2
  by_contra! hn
  have h := mul_lt_mul_of_pos_right (show 10000*d^3 < |t-3*d| - κ*d^2 by linarith)
    (show 0 < κ*d^2 + |t-3*d| by linarith [abs_nonneg (t-3*d),sq_pos_of_pos hp])
  have hf := mul_le_mul_of_nonneg_left
    (show 3*d^2 ≤ κ*d^2 + |t-3*d| by linarith [abs_nonneg (t-3*d)]) (show 0 ≤ 10000*d^3 by positivity)
  have hk := congrArg (fun z => z*d^4) κ_sq
  linarith [sq_abs (t-3*d),show 0 ≤ d^5 by positivity]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

def rad (n : ℕ) := Real.sqrt (step n)
def mesh (n : ℕ) := rad n / 3
def base := Icc (1/4 : ℝ) (1/2)
def small (n : ℕ) := rad n ≤ 1/1000000
def Sg (n : ℕ) := {x ∈ base | okG (step n) (x*rad n) ((x*rad n)^2/4) (some 2)}
def G (n : ℕ) := {x ∈ base | ∃ t, grid (step n) t ∧ 0 ≤ t ∧
  (x*rad n)^2/4 ≤ gap (x*rad n) t}
def width (x : ℝ) := κ*x^2
def target (x : ℝ) := min 1 (2*width x)
lemma rad_pos (n : ℕ) : 0 < rad n := Real.sqrt_pos.2 (step_pos n)
lemma rad_sq (n : ℕ) : rad n ^ 2 = step n := Real.sq_sqrt (step_pos n).le
lemma mesh_pos (n : ℕ) : 0 < mesh n := div_pos (rad_pos n) (by norm_num)
lemma params (hn : small n) (hx : x ∈ base) :
    dom (x*rad n) ∧ step n ≤ x*rad n/10 ∧ x*rad n ≤ 1/1000 := by
  obtain ⟨h,h'⟩ := hx
  have hp := rad_pos n
  unfold small at hn
  rw [←rad_sq]
  unfold dom
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith

lemma proxy_sub (hn : small n) : Sg n ⊆ G n := by
  intro x hx
  exact ⟨hx.1,necessaryG (params hn hx.1).1 (step_pos n) hx.2⟩

lemma prox_to (hn : small n) (hx : x ∈ G n) (hd : ¬dy (x*rad n)) : x ∈ Sg n := by
  obtain ⟨hx,t,ht,ht',hg⟩ := hx
  obtain ⟨h1,h2,h3⟩ := params hn hx
  have hc := (abs_le.mp (coarsen h1 ht' (abs_le.mp ht.1.1).2 hg)).1
  exact ⟨hx,sufficientG h1 h2 ht (by nlinarith [h1.1]) hg (.inr hd)⟩

lemma g_meas (n : ℕ) : MeasurableSet (G n) := by
  have h : G n = base ∩ ⋃ j : ℤ, { x | (grid (step n) (j*step n) ∧ 0 ≤ (j:ℝ)*step n) ∧
      (x*rad n)^2/4 ≤ gap (x*rad n) (j*step n)} := by
    ext x
    rw [mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨h1,t,⟨ht,j,rfl⟩,h2,h3⟩
      exact ⟨h1,j,⟨⟨ht,j,rfl⟩,h2⟩,h3⟩
    rintro ⟨h1,j,⟨ht,h2⟩,h3⟩
    exact ⟨h1,_,ht,h2,h3⟩
  rw [h]
  apply measurableSet_Icc.inter
  apply MeasurableSet.iUnion
  intro j
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter (isClosed_le (by fun_prop) ?_).measurableSet
  unfold gap J F
  fun_prop

lemma proxy_eq (hn : small n) : G n =ᵐ[volume] Sg n := by
  rw [ae_eq_set,sdiff_eq_empty.mpr (proxy_sub hn),measure_empty]
  refine ⟨?_,rfl⟩
  let f := fun p : ℤ × ℕ => (p.1:ℝ)/2^p.2/rad n
  refine measure_mono_null (t:=Set.range f) ?_ ((Set.countable_range f).measure_zero _)
  intro x hx
  have hd : dy (x*rad n) := by
    by_contra hn'
    exact hx.2 (prox_to hn hx.1 hn')
  obtain ⟨-,j,l,h⟩ := hd
  exact ⟨(j,l),(div_eq_iff (rad_pos n).ne').mpr h.symm⟩

lemma sg_meas (hn : small n) : NullMeasurableSet (Sg n) volume :=
  (g_meas n).nullMeasurableSet.congr (proxy_eq hn)

end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma scaling (n : ℕ) (x z a : ℝ) :
    |z*step n-3*(x*rad n)| - (κ*(x*rad n)^2 + a*(x*rad n)^3) =
      3*rad n*(|x-z*mesh n| - mesh n*(width x + a*x^3*rad n)) := by
  rw [←rad_sq,show z*rad n^2-3*(x*rad n) = -(3*rad n*(x-z*mesh n)) by unfold mesh;ring,
    abs_neg,abs_mul,abs_of_pos (mul_pos (by norm_num) (rad_pos n))]
  unfold mesh width;ring

lemma g_bound (hn : small n) (hx : x ∈ G n) :
    ∃ z : ℤ, |x-z*mesh n| ≤ mesh n*(width x + 10000*rad n) := by
  obtain ⟨hx,t,⟨ht,z,rfl⟩,ht',hg⟩ := hx
  have h := narrowG (params hn hx).1 ht' (abs_le.mp ht.1).2 hg
  have hp := rad_pos n
  have hm := mesh_pos n
  have he := scaling n x z 10000
  have ha := nonpos_of_mul_nonpos_right (show 3*rad n*(|x-z*mesh n| -
    mesh n*(width x + 10000*x^3*rad n)) ≤ 0 by rw [←he];exact sub_nonpos.mpr h)
    (by positivity : 0 < 3*rad n)
  obtain ⟨hl,hu⟩ := hx
  have h3 : x^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine ⟨z,(sub_nonpos.mp ha).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hm.le
  linarith [mul_le_mul_of_nonneg_right h3 hp.le]

lemma g_inside (hn : small n) (hx : x ∈ base) (z : ℤ)
    (hz : |x-z*mesh n| < mesh n*(width x - 10000*rad n)) : x ∈ G n := by
  obtain ⟨hd,-,h1⟩ := params hn hx
  have hp := rad_pos n
  have hm := mesh_pos n
  have he := scaling n x z (-10000)
  obtain ⟨hl,hu⟩ := hx
  have h3 : x^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ha := hz.trans_le (mul_le_mul_of_nonneg_left
    (show width x-10000*rad n ≤ width x + -10000*x^3*rad n by
      linarith [mul_le_mul_of_nonneg_right h3 hp.le]) hm.le)
  have hh : |z*step n-3*(x*rad n)| < κ*(x*rad n)^2 - 10000*(x*rad n)^3 := by
    linarith [mul_neg_of_pos_of_neg (show 0 < 3*rad n by positivity) (sub_neg.mpr ha)]
  have hg := enoughG hd hh
  have hk := mul_le_mul_of_nonneg_right κ_bounds.2 (sq_nonneg (x*rad n))
  have hd0 := hd.1
  have hh' : |z*step n-3*(x*rad n)| ≤ x*rad n := by
    nlinarith [show 0 ≤ (x*rad n)^3 by positivity]
  obtain ⟨hhl,hhu⟩ := abs_le.mp hh'
  exact ⟨⟨hl,hu⟩,_,grid_of z (by rw [abs_le];constructor <;> linarith) rfl,
    by linarith,hg.le⟩
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

def mass (n : ℕ) (a b : ℝ) := volume.real (Ioc a b ∩ G n)
def err (n : ℕ) (a b : ℝ) := mass n a b - ∫ x in a..b, target x
lemma target_cont : Continuous target := by unfold target width; fun_prop

lemma mass_finite (n : ℕ) (a b : ℝ) : volume (Ioc a b ∩ G n) ≠ ⊤ :=
  ne_of_lt ((measure_mono inter_subset_left).trans_lt (measure_Ioc_lt_top))

lemma err_add (n : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    err n a c = err n a b + err n b c := by
  have hd : Disjoint (Ioc a b ∩ G n) (Ioc b c ∩ G n) :=
    (Ioc_disjoint_Ioc_of_le (le_refl b)).mono inter_subset_left inter_subset_left
  have hm : mass n a c = mass n a b + mass n b c := by
    unfold mass
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,union_inter_distrib_right,
      measureReal_union hd (measurableSet_Ioc.inter (g_meas n)) (mass_finite _ _ _) (mass_finite _ _ _)]
  unfold err
  rw [hm,←intervalIntegral.integral_add_adjacent_intervals
    (target_cont.intervalIntegrable a b) (target_cont.intervalIntegrable b c)]
  ring

lemma mass_total (n : ℕ) : mass n (1/4) (1/2) = volume.real (G n) := by
  unfold mass Measure.real
  apply congrArg ENNReal.toReal
  have h : Icc (1/4:ℝ) (1/2) ∩ G n = G n := inter_eq_self_of_subset_right (fun _ hx => hx.1)
  exact (measure_congr (Ioc_ae_eq_Icc.inter (show G n =ᵐ[volume] G n from EventuallyEqSet.rfl))).trans (congrArg _ h)

lemma target_between (hab : a ≤ b) (h : ∀ x ∈ Icc a b, u ≤ target x ∧ target x ≤ v) :
    (b-a)*u ≤ (∫ x in a..b, target x) ∧ (∫ x in a..b, target x) ≤ (b-a)*v := by
  have hi := target_cont.intervalIntegrable a b (μ:=volume)
  constructor
  · simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (f:=fun _ => u) hab intervalIntegrable_const hi
        (fun x hx => (h x hx).1)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (g:=fun _ => v) hab hi intervalIntegrable_const
      (fun x hx => (h x hx).2)

lemma err_crude (n : ℕ) (hab : a ≤ b) : |err n a b| ≤ b-a := by
  have h : 0 ≤ κ := by linarith [κ_bounds.1]
  have hu := target_between (u:=0) (v:=1) hab fun x _ =>
    ⟨le_min zero_le_one (by unfold width; positivity),min_le_left _ _⟩
  have hm : mass n a b ≤ volume.real (Ioc a b) :=
    measureReal_mono inter_subset_left measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab)] at hm
  unfold err
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ mass n a b from measureReal_nonneg]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma width_lip (ha : a ∈ base) (hb : b ∈ base) (h : |a-b| ≤ rad n) :
    |width a - width b| ≤ 4*rad n := by
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  have hk : 0 ≤ κ := by linarith [κ_bounds.1]
  rw [width,width,←mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg hk,
    abs_of_nonneg (by linarith : 0 ≤ a+b)]
  calc
    _ ≤ 4*(1*rad n) := by
      have hp := rad_pos n
      gcongr
      · exact κ_bounds.2
      · linarith
    _ = _ := by ring

lemma target_lip (ha : a ∈ base) (hb : b ∈ base) (h : |a-b| ≤ rad n) :
    |target a-target b| ≤ 8*rad n := by
  have he := abs_le.mp (width_lip ha hb h)
  have hp := rad_pos n
  unfold target
  rw [abs_le]
  constructor <;> simp only [min_def] <;> split_ifs <;> linarith

lemma closest (j i : ℤ) (h : |x-j*mesh n| ≤ mesh n/2) :
    |x-j*mesh n| ≤ |x-i*mesh n| := by
  have hm := mesh_pos n
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases lt_trichotomy i j with h1|h1|h1
  · have hj : (i:ℝ)+1 ≤ j := by exact_mod_cast (by omega : i+1 ≤ j)
    linarith [mul_le_mul_of_nonneg_right hj hm.le,le_abs_self (x-i*mesh n)]
  · rw [h1]
  have hj : (j:ℝ)+1 ≤ i := by exact_mod_cast (by omega : j+1 ≤ i)
  linarith [mul_le_mul_of_nonneg_right hj hm.le,neg_le_abs (x-i*mesh n)]

lemma mesh_half : mesh n/2 ≤ rad n := by unfold mesh; linarith [rad_pos n]

lemma half_inner (hn : small n) (j : ℤ) (hc : c = j * mesh n) (hb : c ∈ base)
    (hx : x ∈ base) (h : |x-c| < mesh n*((target c - 30000*rad n)/2)) : x ∈ G n := by
  have hp := rad_pos n
  have hm := mesh_pos n
  have h1 := min_le_left (1:ℝ) (2*width c)
  have h2 := min_le_right (1:ℝ) (2*width c)
  unfold target at h
  have hh := h.trans_le (mul_le_mul_of_nonneg_left
    (show (min 1 (2*width c) - 30000*rad n)/2 ≤ 1/2 by linarith) hm.le)
  have he := abs_le.mp (width_lip hx hb (n:=n) (by linarith [mesh_half (n:=n)]))
  apply g_inside hn hx j
  rw [←hc]
  apply h.trans_le
  apply mul_le_mul_of_nonneg_left _ hm.le
  linarith

lemma half_outer (hn : small n) (j : ℤ) (hc : c = j * mesh n) (hb : c ∈ base)
    (hx : x ∈ G n) (h : |x-c| ≤ mesh n/2) :
    |x-c| ≤ mesh n*((target c + 30000*rad n)/2) := by
  have he := abs_le.mp (width_lip hx.1 hb (h.trans mesh_half))
  have hp := rad_pos n
  have hm := mesh_pos n
  obtain ⟨i,hi⟩ := g_bound hn hx
  unfold target
  rw [min_def]
  split
  · linarith [mul_pos hm hp]
  have hh : |x-c| ≤ |x-i*mesh n| := by rw [hc] at *;exact closest j i h
  apply (hh.trans hi).trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  linarith
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma mass_cell (hn : small n) (j : ℤ) (hc : c = j*mesh n)
    (ha : a = c - mesh n/2) (hb : b = c + mesh n/2)
    (hl : 1/4 ≤ a) (hu : b ≤ 1/2) :
    mesh n*(target c - 30000*rad n) ≤ mass n a b ∧
    mass n a b ≤ mesh n*(target c + 30000*rad n) := by
  have hp := rad_pos n
  have hm := mesh_pos n
  have hcc : c ∈ base := ⟨by linarith,by linarith⟩
  have h1 : target c ≤ 1 := min_le_left _ _
  constructor
  · let r := mesh n*((target c - 30000*rad n)/2)
    have hr : r ≤ mesh n/2 := by unfold r; nlinarith
    have hs : Ioo (c-r) (c+r) ⊆ Ioc a b ∩ G n := by
      rintro x ⟨h1',h2'⟩
      exact ⟨⟨by linarith,by linarith⟩,half_inner hn j hc hcc
        ⟨by linarith,by linarith⟩ (show |x-c| < r by rw [abs_lt];constructor <;> linarith)⟩
    refine le_trans ?_ (measureReal_mono hs (mass_finite _ _ _))
    rw [Real.volume_real_Ioo]
    apply le_max_of_le_left
    unfold r
    linarith
  let r := mesh n*((target c + 30000*rad n)/2)
  have hs : Ioc a b ∩ G n ⊆ Icc (c-r) (c+r) := by
    rintro x ⟨⟨h1',h2'⟩,hx⟩
    have hh : |x-c| ≤ r := half_outer hn j hc hcc hx
      (by rw [abs_le];constructor <;> linarith)
    rw [abs_le] at hh
    exact ⟨by linarith,by linarith⟩
  refine le_trans (measureReal_mono hs measure_Icc_lt_top.ne) ?_
  rw [Real.volume_real_Icc]
  apply max_le
  · unfold r;linarith
  have hk : 0 ≤ κ := by linarith [κ_bounds.1]
  have ht : 0 ≤ target c := le_min zero_le_one (by unfold width; positivity)
  positivity

lemma err_cell (hn : small n) (j : ℤ) (hc : c = j*mesh n)
    (ha : a = c - mesh n/2) (hb : b = c + mesh n/2)
    (hl : 1/4 ≤ a) (hu : b ≤ 1/2) :
    |err n a b| ≤ (b-a)*(31000*rad n) := by
  have hp := rad_pos n
  have hm := mesh_pos n
  have hm' : b-a = mesh n := by linarith
  have hcc : c ∈ base := ⟨by linarith,by linarith⟩
  have h := mass_cell hn j hc ha hb hl hu
  have hi := target_between (a:=a) (b:=b) (u:=target c-8*rad n) (v:=target c+8*rad n)
    (by linarith) (by
      rintro x ⟨hx,hx'⟩
      have he := abs_le.mp (target_lip (a:=x) ⟨by linarith,by linarith⟩ hcc
        (n:=n) (by rw [abs_le];constructor <;> linarith [mesh_half (n:=n)]))
      constructor <;> linarith)
  rw [hm'] at hi
  rw [err,abs_le,hm']
  constructor <;> linarith [mul_pos hm hp]
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma err_tail (hn : small n) (j : ℤ) (ha : a = j*mesh n - mesh n/2)
    (hl : 1/4 ≤ a) (hu : b ≤ 1/2) (hab : a ≤ b) (hi : b-a ≤ i*mesh n) :
    |err n a b| ≤ (b-a)*(31000*rad n) + mesh n := by
  have hm := mesh_pos n
  have hp := rad_pos n
  have hh := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 31000*rad n by positivity)
  induction i generalizing j a with
  | zero =>
    push_cast at hi
    exact (err_crude n hab).trans (by linarith)
  | succ i ih =>
    push_cast at hi
    rcases le_or_gt b (a+mesh n) with h|h
    · exact (err_crude n hab).trans (by linarith)
    have hc := err_cell hn j (c:=(j:ℝ)*mesh n) rfl ha
      (b:=a+mesh n) (by linarith) hl (by linarith)
    have ht := ih (a:=a+mesh n) (j+1) (by push_cast;linarith) (by linarith)
      h.le (by linarith) (by nlinarith)
    rw [err_add n (show a ≤ a+mesh n by linarith) h.le]
    exact (abs_add_le _ _).trans (by linarith)

lemma err_final (hn : small n) : |err n (1/4) (1/2)| ≤ 10000*rad n := by
  let j := ⌈((1/4 : ℝ)+mesh n/2)/mesh n⌉
  let a := (j:ℝ)*mesh n - mesh n/2
  have hm := mesh_pos n
  have hp := rad_pos n
  have h1 : (1/4:ℝ) ≤ a := by
    unfold a j; linarith [(div_le_iff₀ hm).mp (Int.le_ceil (((1/4:ℝ)+mesh n/2)/mesh n))]
  have h2 : a ≤ 1/4+mesh n := by
    have h := Int.ceil_lt_add_one (((1/4:ℝ)+mesh n/2)/mesh n)
    have h' := (lt_div_iff₀ hm).mp
      (show (j:ℝ)-1 < ((1/4:ℝ)+mesh n/2)/mesh n by unfold j;linarith)
    unfold a; linarith
  have hm' : mesh n = rad n/3 := rfl
  have h3 : a ≤ 1/2 := by unfold small at hn;linarith
  have ht := err_tail hn j (a:=a) rfl h1 le_rfl h3
    ((div_le_iff₀ hm).mp (Nat.le_ceil ((1/2-a)/mesh n)))
  rw [err_add n h1 h3]
  exact (abs_add_le _ _).trans (by linarith [err_crude n h1,mul_le_mul_of_nonneg_right h1 hp.le])
end NoisyQuery
end

noncomputable section
namespace NoisyQuery
open Real Set MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {a b c d e h t u v w x y z η ε r s p q : ℝ} {m n i j k l : ℕ}
variable {K : ℕ → hist → Option ℝ} {B : ℕ → hist → Bool} {L : Option ℕ} {f g : hist}

lemma rad_lim : Tendsto rad atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  unfold rad step
  simpa [rad,step,div_pow,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h

lemma eventually_small : ∀ᶠ n in atTop, small n :=
  (rad_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000000))).mono
    (fun _ h => le_of_lt h)

lemma mass_limit : Tendsto (fun n => 4*(volume (Sg n)).toReal) atTop
    (𝓝 (4*(∫ x in (1/4:ℝ)..(1/2:ℝ), min 1 (2*Real.sqrt (28/3)*x^2)))) := by
  have ht : (fun x : ℝ => min 1 (2*Real.sqrt (28/3)*x^2)) = target := by
    ext x;unfold target width κ;rw [mul_assoc]
  rw [ht,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_small,rad_lim.eventually (gt_mem_nhds
    (show 0 < ε / 40000 by positivity))] with n hn h
  have he := err_final hn
  rw [err,mass_total,Measure.real,measure_congr (proxy_eq hn),abs_le] at he
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end NoisyQuery
end


theorem Conjectures.TriangleLogSaving.Uq03 : (open scoped Classical in
open MeasureTheory in
let dy := fun t : ℝ => |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
let J := fun c t : ℝ =>
 let r := (c-t)/2
 ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
let hist := ℕ → ℝ
let ok := fun (step : ℝ) (d η : ℝ) (limit : Option ℕ) =>
 ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
  (∀ j h t, K j h = some t → dy t ∧ ∃ z : ℤ, t = z*step) ∧
  (∀ j h g, (∀ i, i < j → h i = g i) →
    K j h = K j g ∧ ans j h = ans j g) ∧
  ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist,
   (∀ j t, (∀ i, i < j → K i h ≠ none) → K j h = some t →
     J c t/2 - η ≤ h j ∧ h j ≤ J c t + η) →
   ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
    (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)
let S := fun B : ℕ =>
 let h := 1/(2:ℝ)^B
 {x : ℝ | x ∈ Set.Icc (1/4:ℝ) (1/2) ∧
   let d := x * Real.sqrt h
   ok h d (d^2/4) (some 2)}
(∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → NullMeasurableSet (S B) volume) ∧
Filter.Tendsto (fun B : ℕ => 4*(volume (S B)).toReal) Filter.atTop
 (nhds (4*(∫ x in (1/4:ℝ)..(1/2:ℝ), min 1 (2*Real.sqrt (28/3)*x^2))))) := by
  intro _ _ _ _ _
  refine ⟨?_,NoisyQuery.mass_limit⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 NoisyQuery.eventually_small
  exact ⟨N,fun n hn => NoisyQuery.sg_meas (hN n hn)⟩

