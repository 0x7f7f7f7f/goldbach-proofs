import Mathlib

private def TI.dy := fun t : ℝ => |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
namespace TI
open scoped Classical
private noncomputable def J := fun c t : ℝ =>
 let r := (c-t)/2
 ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
private abbrev hist := ℕ → ℝ
private def ok := fun (d η : ℝ) (limit : Option ℕ) =>
 ∃ K : ℕ → hist → Option ℝ, ∃ ans : ℕ → hist → Bool,
  (∀ j h t, K j h = some t → dy t) ∧
  (∀ j h g, (∀ i, i < j → h i = g i) →
    K j h = K j g ∧ ans j h = ans j g) ∧
  ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : hist,
   (∀ j t, (∀ i, i < j → K i h ≠ none) → K j h = some t →
     J c t/2 - η ≤ h j ∧ h j ≤ J c t + η) →
   ∃ m : ℕ, K m h = none ∧ (∀ i, i < m → K i h ≠ none) ∧
    (∀ l, limit = some l → m ≤ l) ∧ (ans m h = true ↔ 0 < c)

end TI

namespace TI
open Set

private noncomputable def ent (r : ℝ) :=
  ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2

private noncomputable def Gd (s a r : ℝ) :=
  s * ((Real.log (1+r)-Real.log (1-r))/2-r-a*r^3/3)

private lemma Gd_pos (s a x : ℝ) (h0 : 0 ≤ x) (hx : x < 1)
    (ha : ∀ y : ℝ, 0 ≤ y → y ≤ x → 0 ≤ s*(1-a*(1-y^2))) :
    0 ≤ Gd s a x := by
  let D := fun y : ℝ => s*(1-a*(1-y^2))*y^2/((1+y)*(1-y))
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt (Gd s a) (D y) y := by
    have h1 : 1+y ≠ 0 := by linarith [hy.1]
    have h2 : 1-y ≠ 0 := by linarith [hy.2]
    have h := hasDerivAt_id' y
    have hp := (h.const_add (1:ℝ)).log h1
    have hm := (h.const_sub (1:ℝ)).log h2
    unfold Gd D
    convert! (((((hp.sub hm).div_const 2).sub h).sub
      (((h.pow 3).const_mul a).div_const 3)).const_mul s) using 1
    norm_num
    field_simp
    ring
  have hmono : MonotoneOn (Gd s a) (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc 0 x)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have h : y ∈ Icc 0 x := interior_subset hy
    exact div_nonneg (mul_nonneg (ha y h.1 h.2) (sq_nonneg y))
      (mul_nonneg (by linarith [h.1]) (by linarith [h.2]))
  simpa [Gd] using hmono ⟨le_rfl,h0⟩ ⟨h0,le_rfl⟩ h0

private lemma ent_bound (s a x : ℝ) (h0 : 0 ≤ x) (hx : x ≤ 1)
    (ha : ∀ y : ℝ, 0 ≤ y → y ≤ x → 0 ≤ s*(1-a*(1-y^2))) :
    0 ≤ s*(ent x-x^2/2-a*x^4/12) := by
  let F := fun y : ℝ => s*(ent y-y^2/2-a*y^4/12)
  have hc : Continuous F := by
    unfold F ent
    fun_prop
  have hd (y : ℝ) (hy : y ∈ interior (Icc 0 x)) :
      HasDerivWithinAt F (Gd s a y) (interior (Icc 0 x)) y := by
    rw [interior_Icc,mem_Ioo] at hy
    have h1 : 1+y ≠ 0 := by linarith [hy.1]
    have h2 : 1-y ≠ 0 := by linarith [hy.2]
    have h := hasDerivAt_id' y
    have hp := (Real.hasDerivAt_mul_log h1).comp y (h.const_add (1:ℝ))
    have hm := (Real.hasDerivAt_mul_log h2).comp y (h.const_sub (1:ℝ))
    apply HasDerivAt.hasDerivWithinAt
    unfold F ent Gd
    convert! (((((hp.add hm).div_const 2).sub ((h.pow 2).div_const 2)).sub
      (((h.pow 4).const_mul a).div_const 12)).const_mul s) using 1
    norm_num only [Nat.reduceSub, Nat.cast_ofNat] <;> ring
  have hmono : MonotoneOn F (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc.continuousOn hd ?_
    intro y hy
    rw [interior_Icc,mem_Ioo] at hy
    exact Gd_pos s a y hy.1.le (hy.2.trans_le hx) (fun z hz hz' =>
      ha z hz (hz'.trans hy.2.le))
  simpa [F,ent] using hmono ⟨le_rfl,h0⟩ ⟨h0,le_rfl⟩ h0

private lemma ent_abs (x : ℝ) : ent |x| = ent x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  unfold ent
  rw [sub_neg_eq_add,← sub_eq_add_neg 1 x,add_comm ((1-x)*Real.log (1-x))]

private lemma low (c t : ℝ) (h : |c-t| ≤ 2) :
    (c-t)^2/8+(c-t)^4/192 ≤ J c t := by
  have hh : |(c-t)/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have he := ent_bound 1 1 _ (abs_nonneg _) hh (by intro y _ _; nlinarith [sq_nonneg y])
  rw [ent_abs,sq_abs,show |(c-t)/2|^4 = ((c-t)/2)^4 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at he
  change _ ≤ ent ((c-t)/2)
  linarith only [he]

private lemma high (c t : ℝ) (h : |c-t| ≤ 6/5) :
    J c t ≤ (c-t)^2/8+(c-t)^4/96 := by
  have hh : |(c-t)/2| ≤ 3/5 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have he := ent_bound (-1) 2 _ (abs_nonneg ((c-t)/2)) (by linarith) (by
    intro y hy hy'
    have hys : y ≤ 3/5 := hy'.trans hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hys) (show 0 ≤ 3/5+y by linarith)])
  rw [ent_abs,sq_abs,show |(c-t)/2|^4 = ((c-t)/2)^4 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at he
  change ent ((c-t)/2) ≤ _
  linarith only [he]

end TI

namespace TI

private lemma between (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t, dy t ∧ x < t ∧ t < y := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/(y-x)) (show (1:ℝ) < 2 by norm_num)
  have hp : (0:ℝ) < 2^l := by positivity
  have hw := (div_lt_iff₀ (by linarith : 0 < y-x)).mp hl
  let j := ⌊x*2^l⌋ + 1
  have h₁ : x < (j:ℝ)/2^l := by
    apply (lt_div_iff₀ hp).mpr
    simpa only [j,Int.cast_add,Int.cast_one] using Int.lt_floor_add_one (x*2^l)
  have h₂ : (j:ℝ)/2^l < y := by
    apply (div_lt_iff₀ hp).mpr
    dsimp [j]
    push_cast
    nlinarith only [Int.floor_le (x*2^l),hw]
  exact ⟨_,⟨by rw [abs_of_pos (hx.trans_lt h₁)]; exact h₂.le.trans hy, j,l,rfl⟩,h₁,h₂⟩

private noncomputable def scale (d η z : ℝ) := max d (Real.sqrt (6*(z-η)))

private lemma bound (c d η z : ℝ) (hc : |c| ≤ 1) (hd : 0 < d) (hcd : d ≤ |c|)
    (he : η ≤ d^2/4) (hz : J c 0/2-η ≤ z ∧ z ≤ J c 0+η) :
    scale d η z ≤ |c| ∧ |c| ≤ 4 * scale d η z := by
  have h1 := high c 0 (by rw [sub_zero]; linarith)
  have h2 := low c 0 (by rw [sub_zero]; linarith)
  rw [sub_zero] at h1 h2
  have heq := sq_abs c
  have hc2 : c^2 ≤ 1 := by nlinarith [abs_nonneg c]
  have hu : c^4 ≤ c^2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 (sq_nonneg c)]
  unfold scale
  refine ⟨max_le hcd ((Real.sqrt_le_iff).mpr ⟨abs_nonneg c, by linarith [hz.2]⟩),?_⟩
  set a := max d (Real.sqrt (6*(z-η))) with ha
  have had : d ≤ a := le_max_left _ _
  have haz : 6*(z-η) ≤ a^2 :=
    by
      by_cases hn : 0 ≤ 6*(z-η)
      · exact le_trans (Real.sq_sqrt hn).symm.le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
      · exact (le_of_not_ge hn).trans (sq_nonneg _)
  have ha2 := pow_le_pow_left₀ hd.le had 2
  have hcs : c^2 ≤ 16*a^2 := by linarith [hz.1,show 0 ≤ c^4 by positivity]
  nlinarith [abs_nonneg c]

end TI

namespace TI

private lemma separate (ρ d a : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/4)
    (hd : 0 < d) (hd' : d < 1/10) (hda : d ≤ a) (ha : a ≤ 1) :
    ∃ t, dy t ∧ ∀ x y : ℝ, a ≤ x → x ≤ 1 → x ≤ 4*a → a ≤ y → y ≤ 1 →
      J x t + (1/4-ρ)*d^2 < J (-y) t/2 - (1/4-ρ)*d^2 := by
  let b := min a (1/3 : ℝ)
  have hdb : d ≤ b := le_min hda (by linarith)
  have hb : 0 < b := lt_of_lt_of_le hd hdb
  have hba : b ≤ a := min_le_left _ _
  have hb3 : 3*b ≤ 1 := by linarith [show b ≤ 1/3 from min_le_right _ _]
  have ht0 : 0 ≤ (3-ρ)*b := mul_nonneg (by linarith) hb.le
  have hlt : (3-ρ)*b < 3*b := mul_lt_mul_of_pos_right (by linarith) hb
  obtain ⟨t,ht,hlo,hhi⟩ := between _ _ ht0 hlt hb3
  have htpos : 0 < t := lt_of_le_of_lt ht0 hlo
  have ht2 : 2*b ≤ t := (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 3-ρ) hb.le).trans hlo.le
  refine ⟨t,ht,?_⟩
  intro x y hax hx hx4 hay hy
  have hxb : x ≤ 4*b := by
    by_cases h : a ≤ 1/3
    · simpa only [b,min_eq_left h] using hx4
    · rw [show b = 1/3 from min_eq_right (le_of_not_ge h)]
      linarith
  have hu : |x-t| ≤ 2*b := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : 3*b ≤ y+t := by linarith
  have hv' : (4-ρ)*b ≤ y+t := by linarith
  have hxx := high x t (hu.trans (by linarith))
  have hyy := low (-y) t (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hu2 : (x-t)^2 ≤ (2*b)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hu4 : (x-t)^4 ≤ (2*b)^4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hu2 2
  have hv4 : (3*b)^4 ≤ (y+t)^4 := pow_le_pow_left₀ (by positivity) hv 4
  have hv2 : (16-8*ρ)*b^2 ≤ (y+t)^2 := by
    nlinarith only [sq_nonneg (y+t-4*b), mul_le_mul_of_nonneg_right hv' hb.le]
  have hgap : (1/4-ρ)*d^2 ≤ (1/4-ρ)*b^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdb 2) (by linarith)
  have he : 0 < ρ*b^2 := by positivity
  linarith only [hxx,hyy,hu2,hu4,hv2,hv4,hgap,he,show 0 ≤ b^4 by positivity]

end TI

namespace TI
private lemma upper (ρ d : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/4)
    (hd : 0 < d) (hd' : d < 1/10) : ok d ((1/4-ρ)*d^2) (some 2) := by
  classical
  let η := (1/4-ρ)*d^2
  let a := scale d η
  have zero : dy 0 := ⟨by norm_num, 0,0,by norm_num⟩
  have step (z : ℝ) : ∃ t, dy t ∧ (a z ≤ 1 → ∀ x y : ℝ,
      a z ≤ x → x ≤ 1 → x ≤ 4*a z → a z ≤ y → y ≤ 1 →
      J x t + η < J (-y) t/2 - η) := by
    by_cases h : a z ≤ 1
    · obtain ⟨t,ht,he⟩ := separate ρ d (a z) hr hr' hd hd' (le_max_left _ _) h
      exact ⟨t,ht,fun _ => he⟩
    · exact ⟨0,zero,fun hu => (h hu).elim⟩
  choose t ht using step
  let K : ℕ → hist → Option ℝ := fun j h =>
    if j = 0 then some 0 else if j = 1 then some (t (h 0)) else none
  let yes := fun (z v : ℝ) => ∃ x : ℝ, a z ≤ x ∧ x ≤ 1 ∧ x ≤ 4*a z ∧ v ≤ J x (t z) + η
  let ans : ℕ → hist → Bool := fun j h => if j = 2 then decide (yes (h 0) (h 1)) else false
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j h u hu
    by_cases h0 : j = 0
    · simp [K,h0] at hu
      subst u
      exact zero
    by_cases h1 : j = 1
    · simp [K,h1] at hu
      subst u
      exact (ht _).1
    simp [K,h0,h1] at hu
  · intro j h g hj
    by_cases h0 : j = 0
    · simp [K,ans,h0]
    by_cases h1 : j = 1
    · simp [K,ans,h1,hj 0 (by omega)]
    simp [K,ans,h0,h1,hj 0 (by omega),hj 1 (by omega)]
  intro c hc hcd h hh
  have h0 := hh 0 0 (by simp) rfl
  have h1 := hh 1 (t (h 0)) (by intro i hi; simp [K,show i=0 by omega]) rfl
  have he : η ≤ d^2/4 := by dsimp only [η]; nlinarith [mul_nonneg hr.le (sq_nonneg d)]
  have hbound : a (h 0) ≤ |c| ∧ |c| ≤ 4*a (h 0) := bound c d η (h 0) hc.1 hd hcd he h0
  refine ⟨2,rfl,?_,?_,?_⟩
  · intro i hi
    interval_cases i <;> simp [K]
  · intro l hl
    exact (Option.some.inj hl).le
  · simp only [ans, if_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x,hax,hx,hx',hv⟩
      by_contra! hn
      have hneg := abs_of_nonpos hn
      have hdif := (ht (h 0)).2 (hbound.1.trans hc.1) x |c| hax hx hx' hbound.1 hc.1
      rw [show -|c| = c by rw [hneg,neg_neg]] at hdif
      exact (not_le_of_gt hdif) (h1.1.trans hv)
    · intro hp
      rw [abs_of_pos hp] at hbound
      exact ⟨c,hbound.1,(le_abs_self _).trans hc.1,hbound.2,h1.2⟩

end TI

namespace TI

private lemma cross_bound (c t : ℝ) (hc : |c| ≤ 1/10) (ht : |t| ≤ 1) :
    J c t/2 - J (-c) t ≤ c^2/2 + 6*c^4 := by
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hx : |c-t| ≤ 6/5 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hy : |-c-t| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : (c-t)^2 ≤ 2 := by
    nlinarith only [sq_abs (c-t),pow_le_pow_left₀ (abs_nonneg _) hx 2]
  have h1 : (c-t)^2 ≤ 2*(t+3*c)^2 + 32*c^2 := by
    nlinarith only [sq_nonneg (t+7*c)]
  have h4 : (c-t)^4 ≤ 8*(t+3*c)^2 + 1024*c^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (c-t)),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg (t+3*c)),sq_nonneg ((c-t)^2-32*c^2)]
  nlinarith only [high c t hx,low (-c) t hy,h4,sq_nonneg (t+3*c),
    show 0 ≤ c^4 by positivity,show 0 ≤ (-c-t)^4 by positivity]

private lemma joint_history (K : ℕ → hist → Option ℝ)
    (hk : ∀ j h g, (∀ i, i < j → h i = g i) → K j h = K j g)
    (r : ℝ → ℝ) : ∃ h : hist, ∀ j t, K j h = some t → h j = r t := by
  let wf : WellFounded (fun i j : ℕ => i < j) := wellFounded_lt
  let step : ∀ j : ℕ, (∀ i : ℕ, i < j → ℝ) → ℝ :=
    fun j v => r ((K j (fun i => if e : i < j then v i e else 0)).getD 0)
  let h : hist := wf.fix step
  refine ⟨h,?_⟩
  intro j t ht
  have hfix : h j = step j (fun i _ => h i) := WellFounded.fix_eq wf step j
  have hs : K j (fun i => if _e : i < j then h i else 0) = some t :=
    (hk j _ h (fun i hi => dif_pos hi)).trans ht
  change h j = r ((K j (fun i => if _e : i < j then h i else 0)).getD 0) at hfix
  rw [hfix,hs] <;> rfl

private lemma lower (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/4) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ¬ ok d ((1/4+ρ)*d^2) none := by
  refine ⟨ρ/100,by positivity,?_⟩
  intro d hd hd'
  have hlt : d < (1+ρ)*d := by nlinarith only [mul_pos hr hd]
  have hu : (1+ρ)*d ≤ 2*d := by nlinarith only [hd, mul_lt_mul_of_pos_right hr' hd]
  obtain ⟨c,hc,hcd,hcu⟩ := between d ((1+ρ)*d) hd.le hlt (by linarith)
  have hc0 : 0 < c := hd.trans hcd
  have hcm : dy (-c) := by
    obtain ⟨hb,j,l,hj⟩ := hc
    exact ⟨by rw [abs_neg]; exact hb,-j,l,by rw [Int.cast_neg,neg_div,← hj]⟩
  have hcsmall : |c| ≤ 1/10 := by rw [abs_of_pos hc0]; linarith
  let η := (1/4+ρ)*d^2
  have hs : c^2/2+6*c^4 ≤ 2*η := by
    have hc2 : c^2 ≤ (1+3*ρ)*d^2 := by
      refine (pow_le_pow_left₀ hc0.le hcu.le 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hc4 := pow_le_pow_left₀ hc0.le (hcu.le.trans hu) 4
    have hd2 : 192*d^2 ≤ ρ := by
      nlinarith only [hd',hd,mul_lt_mul_of_pos_left hr' hd,mul_lt_mul_of_pos_left hd' hd]
    dsimp only [η]
    nlinarith only [hc2,hc4,mul_le_mul_of_nonneg_right hd2 (sq_nonneg d)]
  rintro ⟨K,ans,hdy,hcausal,hsol⟩
  let r (t : ℝ) := max (J c t/2-η) (J (-c) t/2-η)
  obtain ⟨h,hh⟩ := joint_history K (fun j x y he => (hcausal j x y he).1) r
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hj (j : ℕ) (t : ℝ) (hjt : K j h = some t) :
      (J c t/2-η ≤ h j ∧ h j ≤ J c t+η) ∧
      (J (-c) t/2-η ≤ h j ∧ h j ≤ J (-c) t+η) := by
    have ht := (hdy j h t hjt).1
    have h1 := cross_bound c t hcsmall ht
    have h2 := cross_bound (-c) t (by rwa [abs_neg]) ht
    have hnn (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ J x t :=
      le_trans (by positivity) (low x t (by
        have h1' := abs_le.mp hx
        have h2' := abs_le.mp ht
        exact abs_le.mpr ⟨by linarith,by linarith⟩))
    have h3 := hnn c hc.1
    have h4 := hnn (-c) hcm.1
    rw [hh j t hjt]
    unfold r
    rw [neg_neg, neg_sq, show (-c)^4=c^4 by ring] at h2
    exact ⟨⟨le_max_left _ _, max_le (by linarith) (by nlinarith)⟩,
      ⟨le_max_right _ _, max_le (by nlinarith) (by linarith)⟩⟩
  obtain ⟨i,hi,hprev,_,hai⟩ := hsol c hc (by rw [abs_of_pos hc0]; exact hcd.le) h
    (fun j t _ hjt => (hj j t hjt).1)
  obtain ⟨j,hj',hprev',_,haj⟩ := hsol (-c) hcm (by rw [abs_neg,abs_of_pos hc0]; exact hcd.le) h
    (fun j t _ hjt => (hj j t hjt).2)
  have he : i = j := le_antisymm
    (le_of_not_gt (fun hji => hprev j hji hj')) (le_of_not_gt (fun hij => hprev' i hij hi))
  subst j
  exact (not_lt_of_ge (neg_nonpos.mpr hc0.le)) (haj.mp (hai.mpr hc0))

end TI

theorem Conjectures.TriangleLogSaving.Ti02 : (open scoped Classical in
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
∀ ρ : ℝ, 0 < ρ → ρ < 1/4 → ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧
 ∀ d : ℝ, 0 < d → d < d₀ →
 ok d ((1/4-ρ)*d^2) (some 2) ∧ ¬ ok d ((1/4+ρ)*d^2) none) := by
  classical
  change ∀ ρ : ℝ, 0 < ρ → ρ < 1/4 → ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧
    ∀ d : ℝ, 0 < d → d < d₀ → TI.ok d ((1/4-ρ)*d^2) (some 2) ∧ ¬ TI.ok d ((1/4+ρ)*d^2) none
  intro ρ hr hr'
  obtain ⟨b,hb,h⟩ := TI.lower ρ hr hr'
  refine ⟨min b (1/10),lt_min hb (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro d hd hd'
  exact ⟨TI.upper ρ d hr hr' hd (lt_min_iff.mp hd').2,h d hd (lt_min_iff.mp hd').1⟩
