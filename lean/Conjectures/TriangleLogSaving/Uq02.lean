import Mathlib

open Set Filter Topology
namespace Noise
noncomputable section
open scoped Classical
def dy (t : ℝ) := |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
def F (r : ℝ) := ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
def J (c t : ℝ) := F ((c-t)/2)
abbrev hist := ℕ → ℝ
def ok (d η : ℝ) (limit : Option ℕ) :=
 ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
  (∀ j h t, K j h = some t → dy t) ∧
  (∀ j h g, (∀ i, i < j → h i = g i) →
    K j h = K j g ∧ ans j h = ans j g) ∧
  ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist,
   (∀ j t, (∀ i, i < j → K i h ≠ none) → K j h = some t →
     J c t/2 - η ≤ h j ∧ h j ≤ J c t + η) →
   ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
    (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)

def dom (d : ℝ) := 0 < d ∧ d ≤ 1/100
def root (d u : ℝ) := d < u ∧ u < 3*d/2 ∧ d = u*(1-u^2)/(1+u^2)
def gap (d t : ℝ) := J d (-t)/4 - J d t/2
def E (d u : ℝ) := gap d (d+2*u)

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

theorem F_even (x : ℝ) : F (-x) = F x := by
  simp only [F, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm ((1-x)*Real.log (1-x))]

theorem F_zero : F 0 = 0 := by simp [F]

theorem F_cont : Continuous F := by
  exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))).div_const _

theorem F_deriv {x : ℝ} (hm : -1 < x) (hp : x < 1) :
    HasDerivAt F ((Real.log (1+x) - Real.log (1-x))/2) x := by
  have h1 := (Real.hasDerivAt_mul_log (show 1+x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have h2 := (Real.hasDerivAt_mul_log (show 1-x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  have h := (h1.add h2).div_const 2
  rw [show ((Real.log (1+x)+1)*1 + (Real.log (1-x)+1)*(-1))/2 =
    (Real.log (1+x) - Real.log (1-x))/2 by ring] at h
  exact h

theorem F_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : F x < F y := by
  obtain ⟨c, ⟨hc,hc'⟩, h⟩ := exists_hasDerivAt_eq_slope F
    (fun t => (Real.log (1+t) - Real.log (1-t))/2) hxy F_cont.continuousOn
    (fun t ht => F_deriv (by linarith [ht.1]) (by linarith [ht.2]))
  have hp := Real.log_lt_log (show 0 < 1-c by linarith) (show 1-c < 1+c by linarith)
  have he : 0 < (F y - F x)/(y-x) := by rw [← h]; linarith
  exact sub_pos.mp ((div_pos_iff_of_pos_right (by linarith : 0 < y-x)).mp he)

theorem gap_cont (d : ℝ) : Continuous (gap d) := by
  have h1 : Continuous (fun t : ℝ => J d (-t)) := F_cont.comp (by fun_prop : Continuous (fun t : ℝ => (d - -t)/2))
  have h2 : Continuous (J d) := F_cont.comp (by fun_prop : Continuous (fun t : ℝ => (d - t)/2))
  exact (h1.div_const 4).sub (h2.div_const 2)

private def pder (d t : ℝ) :=
  (Real.log (1+(d+t)/2) - Real.log (1-(d+t)/2)
    + 2*(Real.log (1+(d-t)/2) - Real.log (1-(d-t)/2)))/16

private theorem deriv_gap_plus {d t : ℝ} (h₁ : -1 < (d- -t)/2) (h₂ : (d- -t)/2 < 1) :
    HasDerivAt (fun x => J d (-x)) ((Real.log (1+(d- -t)/2) - Real.log (1-(d- -t)/2))/2 * (- -1/2)) t := by
  have ht : HasDerivAt (fun x : ℝ => (d- -x)/2) (- -1/2) t :=
    ((hasDerivAt_id' t).neg.const_sub d).div_const 2
  exact (F_deriv h₁ h₂).comp t ht

private theorem deriv_gap_minus {d t : ℝ} (h₁ : -1 < (d-t)/2) (h₂ : (d-t)/2 < 1) :
    HasDerivAt (J d) ((Real.log (1+(d-t)/2) - Real.log (1-(d-t)/2))/2 * (-1/2)) t := by
  have ht : HasDerivAt (fun x : ℝ => (d-x)/2) (-1/2) t :=
    ((hasDerivAt_id' t).const_sub d).div_const 2
  exact (F_deriv h₁ h₂).comp t ht

private theorem deriv_gap {d t : ℝ} (hd : dom d) (ht : |t| ≤ 1) :
    HasDerivAt (gap d) (pder d t) t := by
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  have h1 := deriv_gap_plus (d:=d) (t:=t) (by linarith) (by linarith)
  have h2 := deriv_gap_minus (d:=d) (t:=t) (by linarith) (by linarith)
  have h := (h1.div_const 4).sub (h2.div_const 2)
  have hh : (Real.log (1+(d- -t)/2) - Real.log (1-(d- -t)/2))/2 * (- -1/2)/4 -
      (Real.log (1+(d-t)/2) - Real.log (1-(d-t)/2))/2 * (-1/2)/2 = pder d t := by
    unfold pder
    rw [sub_neg_eq_add]
    ring
  rw [hh] at h
  exact h

private theorem pder_log {d t : ℝ} (hd : dom d) (ht : |t| ≤ 1) :
    16 * pder d t =
      Real.log ((1+(d+t)/2)*(1+(d-t)/2)^2) -
      Real.log ((1-(d+t)/2)*(1-(d-t)/2)^2) := by
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  rw [Real.log_mul (show 1+(d+t)/2 ≠ 0 by linarith) (pow_ne_zero 2 (by linarith)),
    Real.log_mul (show 1-(d+t)/2 ≠ 0 by linarith) (pow_ne_zero 2 (by linarith)),
    Real.log_pow, Real.log_pow]
  norm_num [pder]
  ring

private theorem pder_alg {d u t : ℝ} (hu : root d u) :
    (1+(d+t)/2)*(1+(d-t)/2)^2 - (1-(d+t)/2)*(1-(d-t)/2)^2 =
    (d+2*u-t) * (1-u^2-u*((t-d)/2)-((t-d)/2)^2-d*(u+(t-d)/2)) := by
  have h := (eq_div_iff (by positivity : (1:ℝ)+u^2 ≠ 0)).mp hu.2.2
  linear_combination 2*h

private theorem pder_pos_factor {d u t : ℝ} (hd : dom d) (hu : root d u) (ht : |t| ≤ 1) :
    0 < 1-u^2-u*((t-d)/2)-((t-d)/2)^2-d*(u+(t-d)/2) := by
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨hu1,hu2,_⟩ := hu
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  let r := (t-d)/2
  change 0 < 1-u^2-u*r-r^2-d*(u+r)
  have hr1 : -(3/5:ℝ) ≤ r := by unfold r; linarith
  have hr2 : r ≤ 3/5 := by unfold r; linarith
  have hu3 : u ≤ 1/10 := by linarith
  have hu4 : 0 < u := by linarith
  have hr3 : r^2 ≤ (3/5:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (show 0 ≤ 3/5+r by linarith)]
  have hu5 : u^2 ≤ (1/10:ℝ)^2 := pow_le_pow_left₀ hu4.le hu3 2
  have hur : u*r ≤ (1/10:ℝ)*(3/5) := mul_le_mul_of_nonneg_left hr2 hu4.le |>.trans
    (mul_le_mul_of_nonneg_right hu3 (by norm_num))
  have hdr : d*(u+r) ≤ (1/100:ℝ)*(7/10) :=
    (mul_le_mul_of_nonneg_left (show u+r ≤ 7/10 by linarith) hd1.le).trans
      (mul_le_mul_of_nonneg_right hd2 (by norm_num))
  linarith

private theorem pder_sign {d u t : ℝ} (hd : dom d) (hu : root d u) (ht : |t| ≤ 1) :
    (t < d+2*u → 0 < pder d t) ∧ (d+2*u < t → pder d t < 0) := by
  have hlog := pder_log hd ht
  have he := pder_alg (t:=t) hu
  have hp := pder_pos_factor hd hu ht
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  have hA : 0 < (1+(d+t)/2)*(1+(d-t)/2)^2 :=
    mul_pos (by linarith) (pow_pos (by linarith) _)
  have hB : 0 < (1-(d+t)/2)*(1-(d-t)/2)^2 :=
    mul_pos (by linarith) (pow_pos (by linarith) _)
  constructor
  · intro h
    have hj := mul_pos (sub_pos.mpr h) hp
    rw [← he] at hj
    linarith only [hlog,Real.log_lt_log hB (sub_pos.mp hj)]
  · intro h
    have hj := mul_neg_of_neg_of_pos (sub_neg.mpr h) hp
    rw [← he] at hj
    linarith only [hlog,Real.log_lt_log hA (sub_neg.mp hj)]

theorem peak {d u : ℝ} (hd : dom d) (hu : root d u) {t : ℝ} (ht : |t| ≤ 1)
    (hne : t ≠ d+2*u) : gap d t < E d u := by
  have hm : -1 ≤ d+2*u := by linarith [hd.1, hu.1]
  have hp : d+2*u ≤ 1 := by linarith [hd.2, hu.2.1]
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  unfold E
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨c,⟨hc,hc'⟩,h⟩ := exists_hasDerivAt_eq_slope (gap d) (pder d) hlt
      (gap_cont d).continuousOn (fun x hx => deriv_gap hd
        (abs_le.mpr ⟨ht1.trans hx.1.le,hx.2.le.trans hp⟩))
    have hsign := (pder_sign hd hu (abs_le.mpr ⟨ht1.trans hc.le,hc'.le.trans hp⟩)).1 hc'
    rw [h] at hsign
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hsign)
  · obtain ⟨c,⟨hc,hc'⟩,h⟩ := exists_hasDerivAt_eq_slope (gap d) (pder d) hgt
      (gap_cont d).continuousOn (fun x hx => deriv_gap hd
        (abs_le.mpr ⟨hm.trans hx.1.le,hx.2.le.trans ht2⟩))
    have hsign := (pder_sign hd hu (abs_le.mpr ⟨hm.trans hc.le,hc'.le.trans ht2⟩)).2 hc
    rw [h] at hsign
    by_contra! hn
    exact hsign.not_ge (div_nonneg (sub_nonneg.mpr hn) (sub_pos.mpr hgt).le)

end
end Noise

open Set Filter Topology
namespace Noise

theorem unique_root (d : ℝ) (hd : dom d) : ∃! u, root d u := by
  have h0 := hd.1
  have h1 := hd.2
  let g (v : ℝ) := v*(1-v^2)-d*(1+v^2)
  have hc : Continuous g := by unfold g; fun_prop
  have hleft : g d < 0 := by
    unfold g
    linarith only [show 0 < d^3 by positivity]
  have hright : 0 < g (3*d/2) := by
    have hsq := pow_le_pow_left₀ h0.le h1 2
    have hpos : 0 < 1/2 - (45/8)*d^2 := by linarith
    rw [show g (3*d/2) = d*(1/2 - (45/8)*d^2) by unfold g; ring]
    exact mul_pos h0 hpos
  have hmono : StrictMonoOn g (Icc d (3*d/2)) := by
    intro u hu v hv huv
    have hu0 := h0.trans_le hu.1
    have hv0 := h0.trans_le hv.1
    have hu1 : u ≤ 1/10 := by linarith [hu.2]
    have hv1 : v ≤ 1/10 := by linarith [hv.2]
    have hd1 : d ≤ 1/10 := by linarith
    have hb : 0 < 1 - (v^2 + v*u + u^2 + d*(v+u)) := by
      have hsum : v^2 + v*u + u^2 + d*(v+u) ≤
          (1/10:ℝ)^2 + (1/10)*(1/10) + (1/10)^2 + (1/10)*(1/10+1/10) := by gcongr
      linarith
    apply sub_pos.mp
    rw [show g v - g u = (v-u)*(1 - (v^2 + v*u + u^2 + d*(v+u))) by unfold g; ring]
    exact mul_pos (sub_pos.mpr huv) hb
  obtain ⟨u,hu,hg⟩ := intermediate_value_Icc (show d ≤ 3*d/2 by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g d) (g (3*d/2)) from ⟨hleft.le,hright.le⟩)
  have heq (v : ℝ) : d = v*(1-v^2)/(1+v^2) ↔ g v = 0 := by
    rw [eq_div_iff (by positivity : (1:ℝ)+v^2 ≠ 0)]
    exact eq_comm.trans sub_eq_zero.symm
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_,(heq u).mpr hg⟩,?_⟩
  · intro h
    exact hleft.ne ((congrArg g h).trans hg)
  · intro h
    exact hright.ne (hg.symm.trans (congrArg g h))
  · intro v hv
    exact hmono.injOn ⟨hv.1.le,hv.2.1.le⟩ hu (((heq v).mp hv.2.2).trans hg.symm)

theorem tau_bounds {d u : ℝ} (hd : dom d) (hu : root d u) :
    3*d < d+2*u ∧ d+2*u ≤ 31*d/10 := by
  have h0 := hd.1
  have h1 := hd.2
  have hu0 := h0.trans hu.1
  have hu1 : u ≤ 1/10 := by linarith [hu.2.1]
  have hsq := pow_le_pow_left₀ hu0.le hu1 2
  have he := (eq_div_iff (by positivity : (1:ℝ)+u^2 ≠ 0)).mp hu.2.2
  have hδ : u-d ≤ d/20 := by
    linarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ d+u by positivity), hu.2.1]
  constructor <;> linarith [hu.1]

end Noise

open Set Filter Topology
namespace Noise

private theorem qaTaylor (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    |F r - r^2/2 - r^4/12| ≤ 3*r^6 := by
  have hs : r^2 ≤ 1/2 := by nlinarith
  have hd : 0 < 1-r^2 := by linarith
  have h1 := Real.abs_log_sub_add_sum_range_le (x := r^2)
    (by rw [abs_of_nonneg (sq_nonneg _)]; linarith) 2
  have h2 := Real.sum_range_sub_log_div_le (x := r)
    (by rw [abs_of_nonneg hr]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg hr, abs_of_nonneg (sq_nonneg r)] at h1 h2
  have hden (t : ℝ) (ht : 0 ≤ t) : t / (1-r^2) ≤ 2*t := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hs ht]
  have h3 := h1.trans (hden _ (by positivity))
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (hden _ (by positivity))) hr
  rw [← abs_of_nonneg hr, ← abs_mul] at h4
  simp only [abs_of_nonneg hr] at h4
  have ha : 1+r ≠ 0 := by linarith
  have hb : 1-r ≠ 0 := by linarith
  rw [show 1-r^2 = (1+r)*(1-r) by ring, Real.log_mul ha hb] at h3
  rw [Real.log_div ha hb] at h4
  obtain ⟨ha1,ha2⟩ := abs_le.mp h3
  obtain ⟨hb1,hb2⟩ := abs_le.mp h4
  unfold F
  rw [abs_le]
  constructor <;> linarith


private theorem qaDelta (d u : ℝ) (hd : 0 < d) (hr : root d u) :
    u-d ≤ 16*d^3 := by
  have hu : 0 < u := hd.trans hr.1
  have hud : u ≤ 2*d := by linarith [hr.2.1]
  calc
    u-d = 2*u^3/(1+u^2) := by
      rw [hr.2.2]
      field_simp
      ring
    _ ≤ 2*u^3 := div_le_self (by positivity) (by nlinarith)
    _ ≤ 2*(2*d)^3 := by gcongr
    _ = _ := by ring

private theorem qaPoly (d u : ℝ) (hd : 0 < d) (hr : root d u) :
    |((d+u)^2/2 + (d+u)^4/12)/4 - (u^2/2 + u^4/12)/2 - d^2/4 - 7*d^4/24| ≤ 49*d^6 := by
  have hu : 0 < u := hd.trans hr.1
  have hud : u ≤ 2*d := by linarith [hr.2.1]
  have hδ := qaDelta d u hd hr
  have hδ' : 0 ≤ u-d := sub_nonneg.mpr hr.1.le
  have hp : |13*d^3 + 9*d^2*u + 3*d*u^2 - u^3| ≤ 51*d^3 := by
    calc
      _ ≤ |13*d^3 + 9*d^2*u + 3*d*u^2| + |u^3| := abs_sub _ _
      _ = 13*d^3 + 9*d^2*u + 3*d*u^2 + u^3 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 13*d^3 + 9*d^2*(2*d) + 3*d*(2*d)^2 + (2*d)^3 := by gcongr
      _ = _ := by ring
  have hs := pow_le_pow_left₀ hδ' hδ 2
  have hm := mul_le_mul hδ hp (abs_nonneg _) (by positivity)
  rw [show ((d+u)^2/2 + (d+u)^4/12)/4 - (u^2/2 + u^4/12)/2 - d^2/4 - 7*d^4/24 =
        (u-d)*(13*d^3 + 9*d^2*u + 3*d*u^2 - u^3)/48 - (u-d)^2/8 by ring]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_of_nonneg hδ', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 48),
    abs_of_nonneg (by positivity : 0 ≤ (u-d)^2/8)]
  linarith only [hm, hs]


private theorem qaBound {d u : ℝ} (hd : dom d) (hr : root d u) :
    |E d u - d^2/4 - 7*d^4/24| ≤ 1000*d^6 := by
  have hd0 := hd.1
  have hd1 := hd.2
  have hu := hd0.trans hr.1
  have hud : u ≤ 2*d := by linarith [hr.2.1]
  have hdu : d+u ≤ 3*d := by linarith
  have h₁ := qaTaylor (d+u) (by positivity) (by linarith)
  have h₂ := qaTaylor u hu.le (by linarith)
  have h₃ := qaPoly d u hd0 hr
  have h₄ := pow_le_pow_left₀ (show 0 ≤ d+u by positivity) hdu 6
  have h₅ := pow_le_pow_left₀ hu.le hud 6
  have h₆ : 0 ≤ d^6 := by positivity
  have he : E d u = F (d+u)/4 - F u/2 := by
    unfold E gap J
    rw [show (d - -(d+2*u))/2 = d+u by ring,
      show (d - (d+2*u))/2 = -u by ring, show F (-u) = F u by
        unfold F; rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]]
  rw [he, abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅,h₆]

theorem asymp : ∃ C h : ℝ, 0 < C ∧ 0 < h ∧ ∀ d u, dom d → d ≤ h → root d u →
    |E d u - d^2/4 - 7*d^4/24| ≤ C*d^6 := by
  exact ⟨1000, 1/100, by norm_num, by norm_num, fun _ _ hd _ hr => qaBound hd hr⟩

theorem E_bounds {d u : ℝ} (hd : dom d) (hu : root d u) :
    0 ≤ E d u ∧ E d u ≤ d^2/3 := by
  obtain ⟨hl,hh⟩ := abs_le.mp (qaBound hd hu)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.1.le hd.2 2) (sq_nonneg d)
  have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.1.le hd.2 4) (sq_nonneg d)
  constructor <;> linarith only [hl,hh,h4,h6,sq_nonneg d,show 0 ≤ d^4 by positivity]

end Noise

open Set Filter Topology
namespace Noise
noncomputable section

theorem dy_between {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    ∃ t, dy t ∧ x < t ∧ t < y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/(y-x)) (show (1:ℝ) < 2 by norm_num)
  have hn' := (div_lt_iff₀ (by linarith : 0 < y-x)).mp hn
  let j : ℤ := ⌊x*2^n⌋ + 1
  have ha : x < (j:ℝ)/2^n := by
    rw [lt_div_iff₀ (by positivity)]
    simp [j]
  have hb : (j:ℝ)/2^n < y := by
    rw [div_lt_iff₀ (by positivity)]
    dsimp [j]
    push_cast
    nlinarith [Int.floor_le (x*2^n)]
  exact ⟨_,⟨by rw [abs_of_nonneg (hx.trans ha.le)]; exact hb.le.trans hy, j, n, rfl⟩,ha,hb⟩

theorem dy_zero : dy 0 := ⟨by norm_num,0,0,by norm_num⟩
theorem dy_one : dy 1 := ⟨by norm_num,1,0,by norm_num⟩

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

private theorem slope_cmp {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (k : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x < r ∧
      (Real.log (1+x) - Real.log (1-x))/2 - k*x =
      (F r - k*r^2/2) / r := by
  let f := fun t : ℝ => F t - k*t^2/2
  have hc : Continuous f := F_cont.sub (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 r) :
      HasDerivAt f ((Real.log (1+t) - Real.log (1-t))/2 - k*t) t := by
    have h := (F_deriv (x := t) (by linarith [ht.1]) (by linarith [ht.2])).sub
      ((((hasDerivAt_id' t).pow 2).const_mul k).div_const 2)
    convert h using 1
    norm_num
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f _ hr hc.continuousOn hd
  exact ⟨x,hx.1,hx.2,by simpa [f, F_zero] using he⟩

theorem F_abs (r : ℝ) : F |r| = F r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, F_even]

theorem F_low {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : r^2/2 ≤ F r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,F_zero]; norm_num
  obtain ⟨x,hx,hxr,he⟩ := slope_cmp h hu 1
  have hl := Real.sum_range_le_log_div hx.le (hxr.trans_le hu) 1
  rw [Real.log_div (by linarith) (by linarith)] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hn : 0 ≤ (F r - 1*r^2/2) / r := by rw [← he]; linarith
  rw [le_div_iff₀ h] at hn
  linarith

theorem F_bounds {r : ℝ} (h : |r| ≤ 3/5) : r^2/2 ≤ F r ∧ F r ≤ 3/4*r^2 := by
  rw [← F_abs r, ← sq_abs]
  have hu : |r| ≤ 1 := by linarith
  refine ⟨F_low (abs_nonneg _) hu,?_⟩
  rcases (abs_nonneg r).eq_or_lt with h0|h0
  · rw [← h0,F_zero]; norm_num
  obtain ⟨x,hx,hxr,he⟩ := slope_cmp h0 hu (3/2)
  have hl := Real.log_div_le_sum_range_add hx.le (hxr.trans_le hu) 2
  rw [Real.log_div (by linarith) (by linarith)] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hx2 : x^2 ≤ 9/25 := by nlinarith
  have hx3 : x^3 ≤ (9/25)*x := by nlinarith [mul_le_mul_of_nonneg_right hx2 hx.le]
  have h5 : x^5/(1-x^2) ≤ x/4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul hx2 hx3 (by positivity) (by norm_num)]
  have hn : (F |r| - 3/2*|r|^2/2) / |r| ≤ 0 := by rw [← he]; linarith
  rw [div_le_iff₀ h0] at hn
  linarith

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section
open scoped Classical

private theorem q_neg {t : ℝ} (ht : dy t) : dy (-t) := by
  obtain ⟨h,j,l,hj⟩ := ht
  refine ⟨by rwa [abs_neg],-j,l,?_⟩
  rw [hj, Int.cast_neg, neg_div]

private theorem qJneg (c t : ℝ) : J (-c) (-t) = J c t := by
  unfold J
  rw [show (-c - -t) / 2 = -((c-t)/2) by ring]
  unfold F
  simp only [← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private theorem qJpos {c t : ℝ} (hc : dy c) (ht : dy t) : 0 ≤ J c t := by
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc.1
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht.1
  have h := Real.convexOn_mul_log.2
    (show 1 + (c-t)/2 ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith)
    (show 1 - (c-t)/2 ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2 * (1+(c-t)/2) + 1/2 * (1-(c-t)/2) = 1 by ring, Real.log_one] at h
  unfold J F
  linarith

private def stratOK (K : ℕ → hist → Option ℝ) (ans : ℕ → hist → Bool) :=
  ∀ j h g, (∀ i, i < j → h i = g i) → K j h = K j g ∧ ans j h = ans j g

private theorem qhist (K : ℕ → hist → Option ℝ) (ans : ℕ → hist → Bool) (hk : stratOK K ans)
    (R : ℕ → Option ℝ → ℝ) :
    ∃ h : hist, ∀ j, h j = R j (K j h) := by
  let recStep : (j : ℕ) → ((i : ℕ) → i < j → ℝ) → ℝ :=
    fun j recs => R j (K j (fun i => if hi : i < j then recs i hi else 0))
  let h : hist := fun j => Nat.strongRecOn (motive := fun _ => ℝ) j recStep
  refine ⟨h,fun j => ?_⟩
  change Nat.strongRecOn (motive := fun _ => ℝ) j recStep = _
  rw [Nat.strongRecOn_eq]
  change R j (K j (fun i => if i < j then h i else 0)) = R j (K j h)
  exact congrArg (R j) (hk j _ _ (by intro i hi; simp [hi])).1

private def done (K : ℕ → hist → Option ℝ) (ans : ℕ → hist → Bool)
    (limit : Option ℕ) (c : ℝ) (h : hist) :=
  ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
    (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)

private theorem qcollide {K : ℕ → hist → Option ℝ} {ans : ℕ → hist → Bool} {l : Option ℕ}
    {c b : ℝ} {h g : hist} (hk : stratOK K ans) (hc : 0 < c) (hb : b < 0)
    (hh : done K ans l c h) (hg : done K ans l b g)
    (he : ∀ m : ℕ, (∀ n, l = some n → m ≤ n) → ∀ i, i < m → h i = g i) : False := by
  obtain ⟨m,hm,hm',hml,hmc⟩ := hh
  obtain ⟨n,hn,hn',hnl,hnb⟩ := hg
  have hmn : m = n := by
    rcases lt_trichotomy m n with hlt|heq|hgt
    · exact False.elim (hn' m hlt ((hk m h g (he m hml)).1.symm.trans hm))
    · exact heq
    · exact False.elim (hm' n hgt ((hk n h g (he n hnl)).1.trans hn))
  subst n
  rw [← (hk m h g (he m hml)).2] at hnb
  exact (not_lt_of_ge hb.le) (hnb.mp (hmc.mpr hc))

theorem block {d η c : ℝ} (hc : dy c) (hd : d ≤ c) (hp : 0 < c) (hη : 0 ≤ η)
    (h : ∀ t, dy t → gap c t ≤ η) : ¬ok d η none := by
  rintro ⟨K,ans,hdy,hk,hgood⟩
  obtain ⟨g,hg⟩ := qhist K ans hk (fun _ z =>
    match z with
    | none => 0
    | some t => max (J c t/2-η) (J (-c) t/2-η))
  have hub (j : ℕ) (t : ℝ) (he : K j g = some t) :
      (J c t/2-η ≤ g j ∧ g j ≤ J c t+η) ∧ (J (-c) t/2-η ≤ g j ∧ g j ≤ J (-c) t+η) := by
    have ht := hdy j g t he
    have h1 := h t ht
    have h2 := h (-t) (q_neg ht)
    unfold gap at h1 h2
    rw [neg_neg] at h2
    have hn : J c (-t) = J (-c) t := by simpa using (qJneg c (-t)).symm
    rw [hn] at h1 h2
    have hz := qJpos hc ht
    have hz' := qJpos (q_neg hc) ht
    rw [hg j,he]
    exact ⟨⟨le_max_left _ _, max_le (by linarith only [hz,hη]) (by linarith)⟩,
      ⟨le_max_right _ _, max_le (by linarith [hη]) (by linarith)⟩⟩
  exact qcollide (l := none) (K := K) (ans := ans) (h := g) (g := g)
    hk hp (neg_neg_of_pos hp)
    (hgood c hc (by rwa [abs_of_pos hp]) g (fun j t _ he => (hub j t he).1))
    (hgood (-c) (q_neg hc) (by rwa [abs_neg,abs_of_pos hp]) g (fun j t _ he => (hub j t he).2))
    (by intros; rfl)

private theorem q_pair_pos (bounds : ∀ {r : ℝ}, |r| ≤ 3/5 → r^2/2 ≤ F r ∧ F r ≤ 3/4*r^2)
    {d t : ℝ} (hd : dom d) (ht : dy t) (h0 : 0 ≤ t) :
    ∃ a b : ℝ, dy a ∧ d ≤ a ∧ dy b ∧ d ≤ b ∧
      J a t/2 ≤ J (-b) t ∧ J (-b) t/2 ≤ J a t := by
  have hd' := hd.2
  by_cases h : t ≤ 7/16
  · have hu : dy (2*t+1/8) := by
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,?_⟩
      obtain ⟨j,l,hl⟩ := ht.2
      refine ⟨16*j+2^l,l+3,?_⟩
      rw [hl,pow_add]
      push_cast
      field_simp
      ring
    have he : J (2*t+1/8) t = J (-(1/8)) t := by
      rw [show J (-(1/8)) t = J (1/8) (-t) by simpa using qJneg (1/8) (-t)]
      unfold J
      congr 1
      ring
    have he' : J (2*t+1/8) t/2 ≤ J (2*t+1/8) t := by linarith [qJpos hu ht]
    refine ⟨2*t+1/8,1/8,hu,by linarith,⟨by norm_num,1,3,by norm_num⟩,by linarith,?_⟩
    rw [← he]
    exact ⟨he',he'⟩
  · have ht' := le_trans (le_abs_self t) ht.1
    have hc : dy (1/64) := ⟨by norm_num,1,6,by norm_num⟩
    refine ⟨1/64,1/64,hc,by linarith,hc,by linarith,?_⟩
    have h1 := bounds (r := (1/64-t)/2) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have h2 := bounds (r := (-(1/64)-t)/2) (abs_le.mpr ⟨by linarith,by linarith⟩)
    unfold J
    constructor <;> nlinarith [sq_nonneg (t-7/16)]

private theorem q_pair (bounds : ∀ {r : ℝ}, |r| ≤ 3/5 → r^2/2 ≤ F r ∧ F r ≤ 3/4*r^2)
    {d t : ℝ} (hd : dom d) (ht : dy t) :
    ∃ a b v : ℝ, dy a ∧ d ≤ a ∧ dy b ∧ d ≤ b ∧
      (J a t/2 ≤ v ∧ v ≤ J a t) ∧ (J (-b) t/2 ≤ v ∧ v ≤ J (-b) t) := by
  obtain ⟨a,b,ha,hda,hb,hdb,h₁,h₂⟩ :
      ∃ a b : ℝ, dy a ∧ d ≤ a ∧ dy b ∧ d ≤ b ∧ J a t/2 ≤ J (-b) t ∧ J (-b) t/2 ≤ J a t := by
    rcases le_total 0 t with h | h
    · exact q_pair_pos bounds hd ht h
    · obtain ⟨b,a,hb,hdb,ha,hda,h₁,h₂⟩ := q_pair_pos bounds hd (q_neg ht) (by linarith)
      rw [qJneg] at h₁ h₂
      have he : J b (-t) = J (-b) t := by simpa using (qJneg b (-t)).symm
      rw [he] at h₁ h₂
      exact ⟨a,b,ha,hda,hb,hdb,h₂,h₁⟩
  refine ⟨a,b,max (J a t/2) (J (-b) t/2),ha,hda,hb,hdb,?_,?_⟩
  · exact ⟨le_max_left _ _, max_le (by linarith [qJpos ha ht]) h₂⟩
  · exact ⟨le_max_right _ _, max_le h₁ (by linarith [qJpos (q_neg hb) ht])⟩

private theorem q_one (bounds : ∀ {r : ℝ}, |r| ≤ 3/5 → r^2/2 ≤ F r ∧ F r ≤ 3/4*r^2)
    {d η : ℝ} (hd : dom d) (hη : 0 ≤ η) : ¬ok d η (some 1) := by
  rintro ⟨K,ans,hdy,hk,hgood⟩
  let t := (K 0 (fun _ => 0)).getD 0
  have ht : dy t := by
    unfold t
    cases he : K 0 (fun _ => 0) with
    | none => exact ⟨by norm_num,0,0,by norm_num⟩
    | some t => exact hdy _ _ _ he
  obtain ⟨a,b,v,ha,hda,hb,hdb,h₁,h₂⟩ := q_pair bounds hd ht
  have make (c : ℝ) (hc : dy c) (hc' : d ≤ |c|) (hv : J c t/2 ≤ v ∧ v ≤ J c t) :
      ∃ h : hist, h 0 = v ∧ done K ans (some 1) c h := by
    obtain ⟨g,hg⟩ := qhist K ans hk (fun j z => if j = 0 then v else J c (z.getD 0))
    refine ⟨g, by simpa using hg 0, hgood c hc hc' g ?_⟩
    intro j u _ he
    rw [hg j,he]
    by_cases hj : j = 0
    · subst j
      have hu : t = u := by
        unfold t
        rw [(hk 0 _ g (by intro i hi; omega)).1,he]
        rfl
      subst u
      simp only [↓reduceIte]
      constructor <;> linarith
    · have hz := qJpos hc (hdy j g u he)
      simp only [hj, ↓reduceIte, Option.getD_some]
      constructor <;> linarith
  have ha' := hd.1.trans_le hda
  have hb' := hd.1.trans_le hdb
  obtain ⟨g,hg,hg'⟩ := make a ha (by rwa [abs_of_pos ha']) h₁
  obtain ⟨k,hk0,hk'⟩ := make (-b) (q_neg hb) (by rwa [abs_neg,abs_of_pos hb']) h₂
  apply qcollide hk ha' (neg_neg_of_pos hb') hg' hk'
  intro m hm i hi
  have hml := hm 1 rfl
  have hi' : i = 0 := by omega
  rw [hi',hg,hk0]

theorem one_impossible {d η : ℝ} (hd : dom d) (hη : 0 ≤ η) : ¬ok d η (some 1) :=
  q_one @F_bounds hd hη

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

def feasible (d η y c : ℝ) := d ≤ |c| ∧ |c| ≤ 1 ∧
   J c 0 / 2 - η ≤ y ∧ y ≤ J c 0 + η

theorem radius_bounds {d η y c : ℝ} (h : feasible d η y c) :
    |c|^2 ≤ 16*(y+η) ∧ 16*(y-η) ≤ 3*|c|^2 := by
  have hb := F_bounds (r := c/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                                     linarith [h.2.1])
  obtain ⟨_,_,hl,hu⟩ := h
  simp only [J, sub_zero] at hl hu
  rw [sq_abs]
  constructor <;> linarith

theorem big_choice {d η y : ℝ} (hd : dom d) (he : η ≤ d^2/3)
    (hy : 25*d^2 < 16*(y+η)) (hc : ∃ c, feasible d η y c) :
    ∃ s t : ℝ, dy t ∧ 0 < s ∧ s ≤ t ∧ η < gap s t ∧
      ∀ c, feasible d η y c → s ≤ |c| ∧ |c| ≤ 2*t-s := by
  let s := Real.sqrt (16*(y-η)/3)
  have hd0 := hd.1
  have hsq : s^2 = 16*(y-η)/3 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsd : 4*d^2 < s^2 := by linarith [sq_nonneg d]
  have le (c : ℝ) (h : feasible d η y c) : s ≤ |c| := by
    have hh := (radius_bounds h).2
    nlinarith [abs_nonneg c]
  obtain ⟨c₀,hc₀⟩ := hc
  have hs1 := (le c₀ hc₀).trans hc₀.2.1
  have ex : ∃ t : ℝ, dy t ∧ s ≤ t ∧ t ≤ 2*s ∧ (t=1 ∨ 19*s/10 ≤ t) := by
    by_cases h : 1 ≤ 2*s
    · exact ⟨1,dy_one,hs1,h,Or.inl rfl⟩
    obtain ⟨t,ht,hl,hu⟩ := dy_between (show 0 ≤ 19*s/10 by positivity)
      (le_of_not_ge h) (by linarith)
    exact ⟨t,ht,by linarith,hu.le,Or.inr hl.le⟩
  obtain ⟨t,ht,hl,hu,hw⟩ := ex
  have ht1 : t ≤ 1 := (le_abs_self _).trans ht.1
  refine ⟨s,t,ht,hs0,hl,?_,?_⟩
  · have h1 := F_low (r := (s+t)/2) (by linarith) (by linarith)
    have h2 := (F_bounds (r := (s-t)/2) (abs_le.mpr ⟨by linarith, by linarith⟩)).2
    unfold gap J
    rw [sub_neg_eq_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3*s-t by linarith)]
  · intro c hc
    refine ⟨le c hc,?_⟩
    rcases hw with rfl|hw
    · linarith [hc.2.1]
    have h3 : |c|^2 < (14*s/5)^2 := by linarith [(radius_bounds hc).1, sq_nonneg d]
    have h4 : |c| < 14*s/5 := by nlinarith
    linarith

theorem read_sep {s t η c : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : dy t)
    (he : η ≤ gap s t) (hl : s ≤ |c|) (hu : |c| ≤ 2*t-s) (hc : |c| ≤ 1)
    (hstrict : η < gap s t ∨ s < |c|) (z : ℝ)
    (hz : J c t/2-η ≤ z ∧ z ≤ J c t+η) : (z ≤ J s t+η ↔ 0 < c) := by
  have ht1 := (le_abs_self _).trans ht.1
  by_cases h : 0 < c
  · rw [abs_of_pos h] at hl hu
    have h1 : |(c-t)/2| ≤ |(s-t)/2| := by
      rw [abs_of_nonpos (show (s-t)/2 ≤ 0 by linarith)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have h2 : |(s-t)/2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hj : J c t ≤ J s t := by
      unfold J
      rw [← F_abs ((c-t)/2),← F_abs ((s-t)/2)]
      exact h1.eq_or_lt.elim (fun e => le_of_eq (congrArg F e)) (fun e => (F_mono (abs_nonneg _) e h2).le)
    exact iff_of_true (by linarith [hz.2]) h
  · have hneg := le_of_not_gt h
    rw [abs_of_nonpos hneg] at hl hc hstrict
    have eq : J c t = F ((t-c)/2) := by
      unfold J
      rw [show (c-t)/2 = -((t-c)/2) by ring,F_even]
    have eq' : J s (-t) = F ((s+t)/2) := by simp [J]
    have comp (h' : s < -c) : J s (-t) < J c t := by
      rw [eq,eq']
      exact F_mono (by linarith) (by linarith) (by linarith)
    refine iff_of_false (not_le.mpr ?_) h
    unfold gap at he hstrict
    rcases hl.eq_or_lt with h₁|h₁
    · have h₂ : J c t = J s (-t) := by rw [eq,eq',h₁]; congr 2; ring
      rcases hstrict with hstrict|hstrict <;> linarith [hz.1]
    · linarith [hz.1,comp h₁]

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

theorem small_rad {d η y c : ℝ} (hd : dom d) (hy : 16*(y+η) ≤ 25*d^2)
    (h : feasible d η y c) : |c| ≤ 5*d := by
  have := hd.1
  nlinarith [(radius_bounds h).1]

theorem ask_two {d η t : ℝ} (hd : dom d) (hb : η ≤ d^2/3) (ht : dy t) (ht₀ : 3*d ≤ t)
    (hgap : η ≤ gap d t) (hstrict : η < gap d t ∨ ¬dy d) : ok d η (some 2) := by
  classical
  have choice (y : ℝ) : ∃ q z : ℝ, dy q ∧ ∀ c : ℝ, dy c → feasible d η y c →
      ∀ v : ℝ, J c q/2-η ≤ v ∧ v ≤ J c q+η → (v ≤ z ↔ 0 < c) := by
    rcases le_or_gt (16*(y+η)) (25*d^2) with h|h
    · refine ⟨t,J d t+η,ht,?_⟩
      intro c hc hf v hv
      have hd0 := hd.1
      refine read_sep hd0 (by linarith) ht hgap hf.1 (by linarith [small_rad hd h hf])
        hc.1 ?_ v hv
      rcases hstrict with h'|h'
      · exact Or.inl h'
      right
      refine lt_of_le_of_ne hf.1 ?_
      intro he
      apply h'
      rw [he]
      rcases le_total 0 c with hc'|hc'
      · rwa [abs_of_nonneg hc']
      rw [abs_of_nonpos hc']
      obtain ⟨hl,j,n,hj⟩ := hc
      exact ⟨by rwa [abs_neg],-j,n,by rw [Int.cast_neg,neg_div,← hj]⟩
    · by_cases hx : ∃ c, feasible d η y c
      · obtain ⟨s,q,hq,hs,hsq,he,hc⟩ := big_choice hd hb h hx
        exact ⟨q,J s q+η,hq,fun c hdc hf => read_sep hs hsq hq he.le (hc c hf).1
          (hc c hf).2 hdc.1 (Or.inl he)⟩
      exact ⟨0,0,dy_zero,fun c _ hf => (hx ⟨c,hf⟩).elim⟩
  choose q z hq using choice
  let K : ℕ → hist → Option ℝ := fun i h =>
    if i = 0 then some 0 else if i = 1 then some (q (h 0)) else none
  let ans : ℕ → hist → Bool := fun i h => decide (i = 2 ∧ h 1 ≤ z (h 0))
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j h r hr
    unfold K at hr
    split at hr
    · cases hr; exact dy_zero
    split at hr
    · cases hr; exact (hq (h 0)).1
    contradiction
  · intro j f g he
    rcases j with _|_|j
    · simp [K,ans]
    · simp [K,ans,he 0 (by omega)]
    · simp [K,ans,he 0 (by omega),he 1 (by omega)]
  · intro c hc hd' h hv
    have h0 := hv 0 0 (by simp) rfl
    have h1 := hv 1 (q (h 0)) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simp [K]) rfl
    refine ⟨2,rfl,?_,by simp,?_⟩
    · intro i hi
      interval_cases i <;> simp [K]
    · simpa [ans] using (hq (h 0)).2 c hc ⟨hd',hc.1,h0⟩ (h 1) h1

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section
open scoped Classical

private def qlo (d η t : ℝ) := max (J d t/2-η) (J (-d) t/2-η)
private def qhi (d η t : ℝ) := min (J d t+η) (J (-d) t+η)

private theorem qJ_nonneg {d t : ℝ} (hd : |d| ≤ 1) (ht : dy t) : 0 ≤ J d t := by
  have h : |(d-t)/2| ≤ 1 := by
    have h1 := abs_le.mp hd
    have h2 := abs_le.mp ht.1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [J, ← F_abs]
  exact (by positivity : 0 ≤ |(d-t)/2|^2/2).trans (F_low (abs_nonneg _) h)

private theorem qspread {d η t : ℝ} (hd : dom d) (hη : 0 < η)
    (h : ∀ t, dy t → gap d t < η) (ht : dy t) : qlo d η t < qhi d η t := by
  have h1 := h t ht
  have h2 := h (-t) (q_neg ht)
  unfold gap at h1 h2
  rw [neg_neg] at h2
  have hn : J d (-t) = J (-d) t := by simpa using (qJneg d (-t)).symm
  rw [hn] at h1 h2
  have hu : |d| ≤ 1 := by rw [abs_of_pos hd.1]; linarith [hd.2]
  have hz := qJ_nonneg hu ht
  have hz' := qJ_nonneg (d := -d) (by rwa [abs_neg]) ht
  exact max_lt (lt_min (by linarith [hη]) (by linarith))
    (lt_min (by linarith) (by linarith [hη]))

private theorem q_near {d η t v : ℝ} (h₁ : qlo d η t < v) (h₂ : v < qhi d η t) :
    ∀ᶠ c in 𝓝 d, qlo c η t < v ∧ v < qhi c η t := by
  have h1 : Continuous (fun c => J c t) := F_cont.comp (by fun_prop : Continuous (fun c => (c-t)/2))
  have h2 : Continuous (fun c => J (-c) t) := h1.comp continuous_neg
  have h3 : Continuous (fun c => qlo c η t) := by unfold qlo; fun_prop
  have h4 : Continuous (fun c => qhi c η t) := by unfold qhi; fun_prop
  exact (h3.continuousAt.eventually_lt continuousAt_const h₁).and
    (continuousAt_const.eventually_lt h4.continuousAt h₂)

private theorem finite_block_aux (between : ∀ {x y : ℝ}, 0 ≤ x → y ≤ 1 → x < y →
    ∃ t, dy t ∧ x < t ∧ t < y)
    {d η : ℝ} (hd : dom d) (hη : 0 < η) (h : ∀ t, dy t → gap d t < η)
    (m : ℕ) : ¬ok d η (some m) := by
  rintro ⟨K,ans,hdy,hk,hgood⟩
  obtain ⟨g,hg⟩ := qhist K ans hk (fun _ z =>
    (qlo d η (z.getD 0) + qhi d η (z.getD 0))/2)
  have hall : ∀ᶠ c in 𝓝 d, ∀ i ∈ Finset.range m, ∀ t, K i g = some t →
      qlo c η t < g i ∧ g i < qhi c η t := by
    rw [Finset.eventually_all]
    intro i _
    cases hi : K i g with
    | none => simp
    | some t =>
      have hs := qspread hd hη h (hdy i g t hi)
      have hg' : g i = (qlo d η t + qhi d η t)/2 := by rw [hg i,hi]; rfl
      have he := q_near (d := d) (η := η) (t := t) (v := g i)
        (by linarith) (by linarith)
      simpa using he
  obtain ⟨ε,hε,hcl⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨c,hc,hdc,hc'⟩ := between hd.1.le (min_le_right (d+ε) 1)
    (lt_min (by linarith) (by linarith [hd.2]))
  have hp := hd.1.trans hdc
  have hclose := hcl (y := c) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hdc)]
    linarith [(lt_min_iff.mp hc').1])
  have make (z : ℝ) (hz : dy z) (hz' : d ≤ |z|) (hsgn : z = c ∨ z = -c) :
      ∃ g' : hist, (∀ j, j < m → g' j = g j) ∧ done K ans (some m) z g' := by
    obtain ⟨g',hg'⟩ := qhist K ans hk (fun j w => if j < m then g j else J z (w.getD 0))
    have hag (j : ℕ) (hj : j < m) : g' j = g j := by simpa [hj] using hg' j
    refine ⟨g',hag,hgood z hz hz' g' ?_⟩
    intro j t _ he
    by_cases hj : j < m
    · have hkg := (hk j g' g (fun i hi => hag i (hi.trans hj))).1
      obtain ⟨hlo,hhi⟩ := hclose j (Finset.mem_range.mpr hj) t (hkg.symm.trans he)
      rw [hag j hj]
      rw [qlo,max_lt_iff] at hlo
      rw [qhi,lt_min_iff] at hhi
      rcases hsgn with rfl|rfl
      · exact ⟨hlo.1.le,hhi.1.le⟩
      · exact ⟨hlo.2.le,hhi.2.le⟩
    · have hz0 := qJpos hz (hdy j g' t he)
      rw [hg' j,he]
      simp only [hj,↓reduceIte,Option.getD_some]
      constructor <;> linarith
  obtain ⟨g₁,hg₁,hg₁'⟩ := make c hc (by rw [abs_of_pos hp]; exact hdc.le) (.inl rfl)
  obtain ⟨g₂,hg₂,hg₂'⟩ := make (-c) (q_neg hc)
    (by rw [abs_neg,abs_of_pos hp]; exact hdc.le) (.inr rfl)
  apply qcollide hk hp (neg_neg_of_pos hp) hg₁' hg₂'
  intro n hn i hi
  have him := hi.trans_le (hn m rfl)
  exact (hg₁ i him).trans (hg₂ i him).symm

theorem finite_block {d η : ℝ} (hd : dom d) (hη : 0 < η)
    (h : ∀ t, dy t → gap d t < η) (m : ℕ) : ¬ok d η (some m) :=
  finite_block_aux @dy_between hd hη h m

end
end Noise

open Set Filter Topology
namespace Noise

private def qBin (t : ℝ) := ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l

private theorem qSub {s t : ℝ} (hs : qBin s) (ht : qBin t) : qBin (s-t) := by
  obtain ⟨j,l,rfl⟩ := hs
  obtain ⟨k,m,rfl⟩ := ht
  refine ⟨j*2^m-k*2^l, l+m, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

private theorem qScale (j : ℤ) {s : ℝ} (hs : qBin s) : qBin ((j:ℝ)*s) := by
  obtain ⟨k,m,rfl⟩ := hs
  exact ⟨j*k,m,by rw [Int.cast_mul, mul_div_assoc]⟩

private theorem qHalf {s : ℝ} (hs : qBin s) : qBin (s/2) := by
  obtain ⟨k,m,rfl⟩ := hs
  exact ⟨k,m+1,by rw [pow_succ]; field_simp⟩

private theorem qOddLead (a b c e : ℤ) (ha : Odd a)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (he : (a:ℝ)*s^3 = (b:ℝ)*s^2 + (c:ℝ)*s + (e:ℝ)) : ¬ qBin s := by
  rintro ⟨j,l,hj⟩
  induction l generalizing j with
  | zero =>
    simp only [pow_zero, div_one] at hj
    rw [hj] at hs hs'
    have hp : 0 < j := by exact_mod_cast hs
    have hl : j < 1 := by exact_mod_cast hs'
    omega
  | succ l ih =>
    have hq : a * j^3 = (2:ℤ)^(l+1) *
        (b*j^2 + c*j*2^(l+1) + e*(2^(l+1))^2) := by
      have hh : (a:ℝ)*j^3 = (2:ℝ)^(l+1) *
          ((b:ℝ)*j^2 + (c:ℝ)*j*2^(l+1) + (e:ℝ)*(2^(l+1))^2) := by
        rw [hj] at he
        field_simp at he
        linarith only [he]
      exact_mod_cast hh
    have hj' : Even j := by
      by_contra h
      have heven : Even (a*j^3) := by
        rw [hq]
        exact (even_two.pow_of_ne_zero (Nat.succ_ne_zero _)).mul_right _
      exact Int.not_even_iff_odd.mpr (ha.mul ((Int.not_even_iff_odd.mp h).pow)) heven
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hj'
    apply ih k
    rw [hj,hk,pow_succ]
    push_cast
    field_simp

private theorem qDom (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/100) :
    let d := u*(1-u^2)/(1+u^2)
    dom d ∧ root d u := by
  have hsq := pow_le_pow_left₀ hu.le hu' 2
  have hp : 0 < 1-u^2 := by linarith
  have hd : u*(1-u^2)/(1+u^2) < u := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show 0 < u^3 by positivity]
  refine ⟨⟨by positivity,hd.le.trans hu'⟩,hd,?_,rfl⟩
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2), ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hsq hu.le]


private theorem qTime (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/100) :
    ∃ d u, dom d ∧ root d u ∧ d+2*u = t := by
  let g (u : ℝ) := u*(1-u^2)/(1+u^2) + 2*u
  have hc : Continuous g := by unfold g; fun_prop (disch := intro x; positivity)
  have h0 : g 0 ≤ t := by simpa [g] using ht.le
  have h1 : t ≤ g t := by
    have hd := (qDom t ht ht').1.1
    unfold g
    linarith
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show t ∈ Icc (g 0) (g t) from ⟨h0,h1⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
    intro h; subst u; simp [g] at he; linarith)
  obtain ⟨hd,hr⟩ := qDom u hu0 (hu.2.trans ht')
  exact ⟨_,u,hd,hr,he⟩

private theorem qFirst {d u : ℝ} (hd : dom d) (hu : root d u)
    (q : ℤ) (hq : 0 < (q:ℝ)) (ht : d+2*u = 1/(q:ℝ)) (hb : qBin (1/(q:ℝ))) : ¬ dy d := by
  intro hh
  have hub : qBin u := by
    rw [show u = (1/(q:ℝ) - d)/2 by linarith]
    exact qHalf (qSub hb hh.2)
  have hu0 := hd.1.trans hu.1
  have hq1 : (d+2*u)*(q:ℝ) = 1 := (eq_div_iff hq.ne').mp ht
  have hq2 : (q:ℝ)*u < 1 := by nlinarith [mul_pos hq hd.1]
  refine qOddLead 1 1 (-(3*q^2)) (q^2) (by decide) ((q:ℝ)*u)
    (by positivity) hq2 ?_ (qScale q hub)
  push_cast
  have hr := (eq_div_iff (by positivity : (1:ℝ)+u^2 ≠ 0)).mp hu.2.2
  linear_combination ((q:ℝ)^2*(1+u^2)) * hq1 - ((q:ℝ)^3)*hr

private theorem qSecond {d u : ℝ} (hd : dom d) (hu : root d u)
    (q : ℤ) (hq : 0 < (q:ℝ)) (he : Even q) (ht : u = 1/(q:ℝ)) :
    ¬ qBin d := by
  intro hh
  have hq1 : u*(q:ℝ) = 1 := (eq_div_iff hq.ne').mp ht
  have hq2 : (q:ℝ)*d < 1 := by nlinarith [mul_lt_mul_of_pos_left hu.1 hq]
  have ho : Odd (q^2+1) := (he.pow_of_ne_zero (by decide)).add_odd (by decide)
  refine qOddLead (q^2+1) (q^2-1) 0 0 ho ((q:ℝ)*d)
    (mul_pos hq hd.1) hq2 ?_ (qScale q hh)
  push_cast
  have haux : ((q:ℝ)^2 + 1) * ((q:ℝ)*d) = (q:ℝ)^2 - 1 := by
    have hr := hu.2.2
    rw [ht] at hr
    rw [hr]
    field_simp
  linear_combination ((q:ℝ)*d)^2 * haux

theorem types (ε : ℝ) (hε : 0 < ε) :
    (∃ d u, dom d ∧ d < ε ∧ root d u ∧ dy d) ∧
    (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ dy (d+2*u)) ∧
    (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ ¬ dy (d+2*u)) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < min ε (1/100) by positivity)
    (show (1:ℝ)/2 < 1 by norm_num)
  rw [div_pow,one_pow] at hk
  have he := (lt_min_iff.mp hk).1
  have hsmall := (lt_min_iff.mp hk).2
  have hk' : k ≠ 0 := by intro h; subst k; norm_num at hsmall
  let q : ℤ := 2^k
  let t : ℝ := 1/(q:ℝ)
  have hq : 0 < (q:ℝ) := by unfold q; positivity
  have hev : Even q := even_two.pow_of_ne_zero hk'
  have ht : t = 1/2^k := by simp [t,q]
  have ht0 : 0 < t := by unfold t; positivity
  have hte : t < ε := ht.trans_lt he
  have ht1 : t ≤ 1/100 := (ht.trans_lt hsmall).le
  have hdy : dy t := ⟨by rw [abs_of_pos ht0]; linarith,1,k,by simpa using ht⟩
  refine ⟨?_,?_,?_⟩
  · have hd : dom t := ⟨ht0,ht1⟩
    obtain ⟨u,hu,_⟩ := unique_root t hd
    exact ⟨t,u,hd,hte,hu,hdy⟩
  · obtain ⟨d,u,hd,hu,h⟩ := qTime t ht0 ht1
    exact ⟨d,u,hd,by linarith [hu.1,hd.1],hu,qFirst hd hu q hq h hdy.2,h.symm ▸ hdy⟩
  · obtain ⟨hd,hu⟩ := qDom t ht0 ht1
    have hnot := qSecond hd hu q hq hev rfl
    refine ⟨_,t,hd,hu.1.trans hte,hu,fun h => hnot h.2,?_⟩
    intro h
    apply hnot
    have ht2 := qScale 2 hdy.2
    norm_num at ht2
    simpa using qSub h.2 ht2

end Noise

open Set Filter Topology
namespace Noise
noncomputable section
open scoped Classical

theorem search {d η : ℝ} (h : ∀ y : ℝ, ∃ t : ℕ → ℝ, (∀ i, dy (t i)) ∧
    ∀ c : ℝ, dy c → d ≤ |c| → (J c 0 / 2 - η ≤ y ∧ y ≤ J c 0 + η) →
    ∃ i : ℕ, ∀ c' : ℝ, dy c' → d ≤ |c'| → (J c' 0 / 2 - η ≤ y ∧ y ≤ J c' 0 + η) →
    (J c (t i)/2 - η ≤ J c' (t i)+η ∧ J c' (t i)/2 - η ≤ J c (t i)+η) →
      (0 < c ↔ 0 < c')) : ok d η none := by
  choose t ht using h
  let q : ℕ → hist → ℝ := fun j g => if j = 0 then 0 else t (g 0) (j-1)
  let left : ℕ → hist → ℝ → Prop := fun j g c =>
    dy c ∧ d ≤ |c| ∧ ∀ i < j, J c (q i g)/2 - η ≤ g i ∧ g i ≤ J c (q i g)+η
  let stop : ℕ → hist → Prop := fun j g =>
    ∀ c, left j g c → ∀ b, left j g b → (0 < c ↔ 0 < b)
  let K : ℕ → hist → Option ℝ := fun j g => if stop j g then none else some (q j g)
  let ans : ℕ → hist → Bool := fun j g => decide (∃ c, left j g c ∧ 0 < c)
  have query_eq (j : ℕ) (g f : hist) (he : ∀ i, i < j → g i = f i) :
      q j g = q j f := by
    by_cases hj : j = 0
    · simp [q,hj]
    · simp [q,hj,he 0 (Nat.pos_of_ne_zero hj)]
  have none_iff (j : ℕ) (g : hist) : K j g = none ↔ stop j g := by simp [K]
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j g u he
    have hq : dy (q j g) := by
      unfold q
      split
      · exact dy_zero
      · exact (ht _).1 _
    unfold K at he
    split at he
    · contradiction
    · exact Option.some.inj he ▸ hq
  · intro j g f he
    have hleft : left j g = left j f := by
      funext c
      unfold left
      apply propext
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [he i hi,query_eq i g f (fun n hn => he n (hn.trans hi))]
    have hs : stop j g = stop j f := by unfold stop; rw [hleft]
    unfold K ans
    rw [hs,query_eq j g f he,hleft]
    exact ⟨rfl,rfl⟩
  · intro c hc hdc g hg
    have hleft (m : ℕ) (hm : ∀ j, j < m → K j g ≠ none) : left m g c := by
      refine ⟨hc,hdc,?_⟩
      intro j hj
      apply hg j _ (fun i hi => hm i (hi.trans hj))
      have hn : ¬stop j g := mt (none_iff j g).mpr (hm j hj)
      simp [K,hn]
    have halt : ∃ m, K m g = none := by
      by_contra! hno
      have hL (n : ℕ) := hleft n (fun j _ => hno j)
      have hfirst : J c 0 / 2 - η ≤ g 0 ∧ g 0 ≤ J c 0 + η := by
        simpa [q] using (hL 1).2.2 0 (by decide)
      obtain ⟨i,hit⟩ := (ht (g 0)).2 c hc hdc hfirst
      have hagree (b : ℝ) (hb : left (i+2) g b) : 0 < c ↔ 0 < b := by
        apply hit b hb.1 hb.2.1 (by simpa [q] using hb.2.2 0 (by omega))
        have h1 := (hL (i+2)).2.2 (i+1) (by omega)
        have h2 := hb.2.2 (i+1) (by omega)
        simp only [q,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at h1 h2
        exact ⟨h1.1.trans h2.2,h2.1.trans h1.2⟩
      apply hno (i+2)
      apply (none_iff _ _).mpr
      intro b hb b' hb'
      exact (hagree b hb).symm.trans (hagree b' hb')
    let m := Nat.find halt
    have hm : K m g = none := Nat.find_spec halt
    have hmin : ∀ i, i < m → K i g ≠ none := fun _ hi => Nat.find_min halt hi
    refine ⟨m,hm,hmin,by simp,?_⟩
    change decide (∃ b, left m g b ∧ 0 < b) = true ↔ 0 < c
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,hp⟩
      exact ((none_iff m g).mp hm b hb c (hleft m hmin)).mp hp
    · exact fun hp => ⟨c,hleft m hmin,hp⟩

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

private theorem qnear_pos {d t c : ℝ} (hd : dom d) (ht : 3*d < t) (ht1 : t ≤ 1)
    (hc : dy c) (hl : d ≤ |c|) (hu : |c| ≤ 5*d) (hnd : ¬ dy d) (hp : 0 < c) :
    J c t < J d t := by
  rw [abs_of_pos hp] at hl hu
  have hdc : d < c := lt_of_le_of_ne hl (by intro he; exact hnd (he.symm ▸ hc))
  have he : |(c-t)/2| < (t-d)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have he' : (t-d)/2 ≤ 1 := by linarith only [hd.1,ht1]
  have ha : F |(c-t)/2| = F ((c-t)/2) := by
    rcases le_total 0 ((c-t)/2) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, F_even]
  unfold J
  rw [← ha,show (d-t)/2 = -((t-d)/2) by ring,F_even]
  exact F_mono (abs_nonneg _) he he'

private theorem qnear_neg {d t c : ℝ} (hd : dom d) (ht : 3*d < t) (ht1 : t ≤ 1)
    (hc : dy c) (hl : d ≤ |c|) (hnd : ¬ dy d) (hp : ¬ 0 < c) :
    J d (-t) < J c t := by
  rw [abs_of_nonpos (le_of_not_gt hp)] at hl
  have hdc : d < -c := by
    refine lt_of_le_of_ne hl ?_
    intro he
    apply hnd
    rw [he]
    obtain ⟨hc1,j,l,hj⟩ := hc
    refine ⟨by rwa [abs_neg],-j,l,?_⟩
    rw [hj,Int.cast_neg,neg_div]
  have h1 : -1 ≤ c := (abs_le.mp hc.1).1
  unfold J
  rw [sub_neg_eq_add,show (c-t)/2 = -((t-c)/2) by ring,F_even]
  exact F_mono (by linarith [hd.1]) (by linarith) (by linarith)

private theorem qnear_exists {d u : ℝ} (hd : dom d) (hu : root d u) :
    ∃ t : ℕ → ℝ, (∀ i, dy (t i) ∧ d+2*u < t i) ∧ Tendsto t atTop (𝓝 (d+2*u)) := by
  apply (mem_closure_iff_seq_limit (s := {x | dy x ∧ d+2*u < x})).mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp : 0 ≤ d+2*u := by linarith [hd.1,hu.1]
  have h1 : d+2*u < 1 := by linarith [hd.2,hu.2.1]
  obtain ⟨t,ht,htl,hth⟩ := dy_between hp (min_le_left 1 (d+2*u+ε)) (lt_min h1 (by linarith))
  refine ⟨t,⟨ht,htl⟩,?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr htl)]
  linarith [(lt_min_iff.mp hth).2]

private theorem qnear_cont (c : ℝ) : Continuous (J c) :=
  F_cont.comp (by fun_prop : Continuous (fun t : ℝ => (c-t)/2))

theorem near_sequence {d u : ℝ} (hd : dom d) (hu : root d u) (hnd : ¬ dy d) :
    ∃ t : ℕ → ℝ, (∀ i, dy (t i)) ∧ ∀ c : ℝ, dy c → d ≤ |c| → |c| ≤ 5*d →
      ∃ i : ℕ, ∀ c' : ℝ, dy c' → d ≤ |c'| → |c'| ≤ 5*d →
       (J c (t i)/2 - E d u ≤ J c' (t i)+E d u ∧
        J c' (t i)/2 - E d u ≤ J c (t i)+E d u) → (0 < c ↔ 0 < c') := by
  obtain ⟨t,hdy,hlim⟩ := qnear_exists hd hu
  refine ⟨t,fun i => (hdy i).1,fun c hc hl hh => ?_⟩
  have h3 : 3*d < d+2*u := by linarith [hu.1]
  have h1 : d+2*u ≤ 1 := by linarith [hd.2,hu.2.1]
  have ht1 (i : ℕ) := (le_abs_self _).trans (hdy i).1.1
  have ht3 (i : ℕ) := h3.trans (hdy i).2
  have hj (x : ℝ) : Tendsto (fun i => J x (t i)) atTop (𝓝 (J x (d+2*u))) :=
    (qnear_cont x).continuousAt.tendsto.comp hlim
  by_cases hp : 0 < c
  · have ho : J c (d+2*u) + E d u < J d (-(d+2*u))/2 - E d u := by
      have hz := qnear_pos hd h3 h1 hc hl hh hnd hp
      unfold E gap
      linarith
    have hjn : Tendsto (fun i => J d (-(t i))) atTop (𝓝 (J d (-(d+2*u)))) :=
      (qnear_cont d).continuousAt.tendsto.comp hlim.neg
    obtain ⟨i,hi⟩ := ((hj c).add_const (E d u)).eventually_lt
      ((hjn.div_const 2).sub_const (E d u)) ho |>.exists
    refine ⟨i,fun b hb hb1 _ hpair => iff_of_true hp ?_⟩
    by_contra hb'
    linarith only [hi, hpair.2, qnear_neg hd (ht3 i) (ht1 i) hb hb1 hnd hb']
  · have ho : J d (d+2*u) + E d u < J c (d+2*u)/2 - E d u := by
      have hz := qnear_neg hd h3 h1 hc hl hnd hp
      unfold E gap
      linarith
    obtain ⟨i,hi⟩ := ((hj d).add_const (E d u)).eventually_lt
      (((hj c).div_const 2).sub_const (E d u)) ho |>.exists
    refine ⟨i,fun b hb hb1 hb2 hpair => iff_of_false hp ?_⟩
    intro hb'
    linarith only [hi, hpair.1, qnear_pos hd (ht3 i) (ht1 i) hb hb1 hb2 hnd hb']

end
end Noise

open Set Filter Topology
namespace Noise
noncomputable section

private theorem qlink_side {η c t : ℝ} (hη : 0 ≤ η) (hc : dy c) (ht : dy t) :
    J c t/2 - η ≤ J c t + η := by
  have h1 := abs_le.mp hc.1
  have h2 := abs_le.mp ht.1
  have h3 : |(c-t)/2| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have h4 := F_low (abs_nonneg _) h3
  rw [F_abs] at h4
  unfold J
  linarith [sq_nonneg |(c-t)/2|]

theorem search_finish {d u : ℝ} (hd : dom d) (hu : root d u) (hnd : ¬dy d)
    (hη : 0 ≤ E d u) (hb : E d u ≤ d^2/3) : ok d (E d u) none := by
  apply search
  intro y
  rcases le_or_gt (16*(y+E d u)) (25*d^2) with h|h
  · obtain ⟨t,ht,hs⟩ := near_sequence hd hu hnd
    refine ⟨t,ht,fun c hc hl hy => ?_⟩
    obtain ⟨i,hi⟩ := hs c hc hl (small_rad hd h ⟨hl,hc.1,hy⟩)
    exact ⟨i,fun b hb' hbl hby => hi b hb' hbl (small_rad hd h ⟨hbl,hb'.1,hby⟩)⟩
  by_cases hx : ∃ c, feasible d (E d u) y c
  · obtain ⟨s,t,ht,hs,hst,he,hr⟩ := big_choice hd hb h hx
    refine ⟨fun _ => t,fun _ => ht,fun c hc hl hy => ⟨0,?_⟩⟩
    intro b hb' hbl hby hp
    have hfc : feasible d (E d u) y c := ⟨hl,hc.1,hy⟩
    have hfb : feasible d (E d u) y b := ⟨hbl,hb'.1,hby⟩
    let z := max (J c t/2 - E d u) (J b t/2 - E d u)
    have hzc : J c t/2 - E d u ≤ z ∧ z ≤ J c t + E d u :=
      ⟨le_max_left _ _,max_le (qlink_side hη hc ht) hp.2⟩
    have hzb : J b t/2 - E d u ≤ z ∧ z ≤ J b t + E d u :=
      ⟨le_max_right _ _,max_le hp.1 (qlink_side hη hb' ht)⟩
    exact (read_sep hs hst ht he.le (hr _ hfc).1 (hr _ hfc).2 hc.1 (.inl he) z hzc).symm.trans
      (read_sep hs hst ht he.le (hr _ hfb).1 (hr _ hfb).2 hb'.1 (.inl he) z hzb)
  exact ⟨fun _ => 0,fun _ => dy_zero,fun c hc hl hy => (hx ⟨c,hl,hc.1,hy⟩).elim⟩

end
end Noise

open Noise Set Filter Topology

private theorem qStrictE {d u : ℝ} (hd : dom d) (hu : root d u) : 0 < E d u := by
  have hd1 : d ≤ 1 := by linarith [hd.2]
  have hp := peak hd hu (t := d) (by rwa [abs_of_pos hd.1]) (by linarith [hu.1,hd.1])
  have hj := F_mono le_rfl hd.1 hd1
  rw [F_zero] at hj
  unfold gap J at hp
  rw [sub_neg_eq_add,show (d+d)/2=d by ring,sub_self,zero_div,F_zero] at hp
  linarith

theorem Conjectures.TriangleLogSaving.Uq02 :
open scoped Classical in
let dy := fun t : ℝ => |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
let J := fun c t : ℝ =>
 let r := (c-t)/2
 ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
let hist := ℕ → ℝ
let ok := fun (d η : ℝ) (limit : Option ℕ) =>
 ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
  (∀ j h t, K j h = some t → dy t) ∧
  (∀ j h g, (∀ i, i < j → h i = g i) →
    K j h = K j g ∧ ans j h = ans j g) ∧
  ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist,
   (∀ j t, (∀ i, i < j → K i h ≠ none) → K j h = some t →
     J c t/2 - η ≤ h j ∧ h j ≤ J c t + η) →
   ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
    (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)
let dom := fun d : ℝ => 0 < d ∧ d ≤ 1/100
let root := fun d u : ℝ => d < u ∧ u < 3*d/2 ∧ d = u*(1-u^2)/(1+u^2)
let E := fun d u : ℝ => J d (-(d+2*u))/4 - J d (d+2*u)/2
(∀ d, dom d → ∃! u, root d u) ∧
(∀ d u, dom d → root d u →
 let η := E d u
 0 ≤ η ∧ (dy d → ¬ ok d η none) ∧
 (¬ dy d → dy (d+2*u) → ok d η (some 2) ∧ ¬ ok d η (some 1)) ∧
 (¬ dy d → ¬ dy (d+2*u) → ok d η none ∧ ∀ m : ℕ, ¬ ok d η (some m))) ∧
(∀ ε : ℝ, 0 < ε →
 (∃ d u, dom d ∧ d < ε ∧ root d u ∧ dy d) ∧
 (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ dy (d+2*u)) ∧
 (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ ¬ dy (d+2*u))) := by
  change (∀ d, dom d → ∃! u, root d u) ∧
    (∀ d u, dom d → root d u →
      0 ≤ E d u ∧ (dy d → ¬ ok d (E d u) none) ∧
      (¬ dy d → dy (d+2*u) → ok d (E d u) (some 2) ∧ ¬ ok d (E d u) (some 1)) ∧
      (¬ dy d → ¬ dy (d+2*u) → ok d (E d u) none ∧ ∀ m : ℕ, ¬ ok d (E d u) (some m))) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ d u, dom d ∧ d < ε ∧ root d u ∧ dy d) ∧
      (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ dy (d+2*u)) ∧
      (∃ d u, dom d ∧ d < ε ∧ root d u ∧ ¬ dy d ∧ ¬ dy (d+2*u)))
  refine ⟨unique_root,?_,Noise.types⟩
  intro d u hd hu
  obtain ⟨hη,hb⟩ := E_bounds hd hu
  refine ⟨hη,?_,?_,?_⟩
  · intro hc
    apply block hc le_rfl hd.1 hη
    intro t ht
    by_cases h : t = d+2*u
    · subst t
      exact le_rfl
    · exact (peak hd hu ht.1 h).le
  · intro hnd ht
    exact ⟨ask_two hd hb ht (tau_bounds hd hu).1.le le_rfl (.inr hnd),
      one_impossible hd hη⟩
  · intro hnd hnt
    refine ⟨search_finish hd hu hnd hη hb,finite_block hd (qStrictE hd hu) ?_⟩
    intro t ht
    exact peak hd hu ht.1 (fun h => hnt (h ▸ ht))
