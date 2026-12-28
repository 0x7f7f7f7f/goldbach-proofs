import Mathlib

-- Based on the first observation at zero and common histories from zsyty,
-- TriangleLogSaving.Ti02, Goldbach Proofs (Apache 2.0).
-- Here the query is tuned to the exact entropy maximum near the threshold.
namespace SharpQuery
noncomputable section
open Real Set Filter Topology
open scoped Classical

def dy (t : ℝ) := |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
def F (x : ℝ) := ((1+x)*log (1+x)+(1-x)*log (1-x))/2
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
def E (d u : ℝ) := J d (-(d+2*u))/4 - J d (d+2*u)/2
def poly (d x : ℝ) := d-x+(d+x)*x^2
variable {d u x y t η : ℝ}

theorem decr (hd : dom d) : StrictAntiOn (poly d) (Icc (-11/20) (11/20)) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ h
  have up : |x| ≤ 11/20 := abs_le.mpr ⟨by linarith,hx'⟩
  have vp : |y| ≤ 11/20 := abs_le.mpr ⟨by linarith,hy'⟩
  have u2 : x^2 ≤ (11/20:ℝ)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have v2 : y^2 ≤ (11/20:ℝ)^2 := by nlinarith [sq_abs y,abs_nonneg y]
  have fac : 0 < 1-(x^2+x*y+y^2+d*(x+y)) := by
    nlinarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_left (show x+y ≤ 11/10 by linarith) hd.1.le,hd.2]
  unfold poly
  nlinarith [mul_pos (sub_pos.mpr h) fac]

theorem rootI (hd : dom d) (h : root d u) : u ∈ Icc (-11/20:ℝ) (11/20) := by
  constructor <;> linarith [h.1,h.2.1,hd.1,hd.2]

theorem zeroPoly (h : root d u) : poly d u = 0 := by
  have he := (eq_div_iff (show 1+u^2 ≠ 0 by positivity)).mp h.2.2
  dsimp [poly]
  linarith

theorem unique (d : ℝ) (hd : dom d) : ∃! u, root d u := by
  have h1 := hd.1
  have h2 := hd.2
  have h : poly d d > 0 := by unfold poly;rw [sub_self,zero_add];positivity
  have he : poly d (3*d/2) < 0 := by
    have r : d^2 ≤ (1/100:ℝ)^2 := by nlinarith
    unfold poly
    nlinarith [mul_le_mul_of_nonneg_left r h1.le]
  have cont : Continuous (poly d) := by unfold poly;fun_prop
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' (show d ≤ 3*d/2 by linarith)
    cont.continuousOn (show (0:ℝ) ∈ Icc (poly d (3*d/2)) (poly d d) from ⟨he.le,h.le⟩)
  have r : root d u := by
    refine ⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_,(eq_div_iff (by positivity)).mpr ?_⟩
    · rintro rfl
      linarith
    · intro e
      rw [e] at eq
      linarith
    · unfold poly at eq
      linarith
  refine ⟨u,r,fun y hy => (decr hd).injOn (rootI hd hy) (rootI hd r) ?_⟩
  rw [zeroPoly hy,eq]

def L (x : ℝ) := (log (1+x) - log (1-x))/2

theorem cF : Continuous F :=
  ((continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (continuous_mul_log.comp (continuous_const.sub continuous_id'))).div_const 2

theorem derF (h : -1 < x) (h' : x < 1) : HasDerivAt F (L x) x := by
  have h₁ := (hasDerivAt_mul_log (show 1+x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have h₂ := (hasDerivAt_mul_log (show 1-x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  convert (h₁.add h₂).div_const (2:ℝ) using 1
  · rfl
  · unfold L
    ring

theorem derL (h : -1 < x) (h' : x < 1) : HasDerivAt L (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1-x := by linarith
  have hr : 0 < 1-x^2 := by nlinarith
  have h₁ := ((hasDerivAt_id' x).const_add 1).log hp.ne'
  have h₂ := ((hasDerivAt_id' x).const_sub 1).log hq.ne'
  convert (h₁.sub h₂).div_const (2:ℝ) using 1
  · rfl
  · field_simp
    ring

theorem rise {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ t : ℝ, a < t → t < b → ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f a ≤ f b := by
  have aux (t : ℝ) (ht : t ∈ interior (Icc a b)) : ∃ v, HasDerivAt f v t ∧ 0 ≤ v := by
    rw [interior_Icc] at ht
    exact h t ht.1 ht.2
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc _ _ (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab
  · intro t ht
    obtain ⟨v,hv,_⟩ := aux t ht
    exact hv.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨v,hv,h0⟩ := aux t ht
    rwa [hv.deriv]

theorem Fneg (x : ℝ) : F (-x) = F x := by
  simp only [F,sub_neg_eq_add,← sub_eq_add_neg]
  rw [add_comm ((1-x)*_)]

theorem Fabs (x : ℝ) : F |x| = F x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Fneg]

theorem Fmono (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : F x ≤ F y := by
  refine rise h cF.continuousOn ?_
  intro t ht ht'
  refine ⟨L t,derF (by linarith) (by linarith),?_⟩
  exact div_nonneg (sub_nonneg.mpr (log_le_log (by linarith) (by linarith))) (by norm_num)

def Q (x : ℝ) := x^2/2+x^4/12
def P (x : ℝ) := x+x^3/3
theorem derQ (x : ℝ) : HasDerivAt Q (P x) x := by
  convert (((hasDerivAt_id' x).pow 2).div_const 2).add
    (((hasDerivAt_id' x).pow 4).div_const 12) using 1
  · rfl
  · unfold P
    ring
theorem derP (x : ℝ) : HasDerivAt P (1+x^2) x := by
  convert (hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 3).div_const 3) using 1
  · rfl
  · ring

theorem cL {a : ℝ} (ha : a < 1) : ContinuousOn L (Icc 0 a) := by
  intro t ht
  exact (derL (by linarith [ht.1] : -1<t) (ht.2.trans_lt ha)).continuousAt.continuousWithinAt

theorem lowerF (hx : 0 ≤ x) (hx1 : x ≤ 1) : Q x ≤ F x := by
  have lo (y : ℝ) (hy : 0 ≤ y) (hy1 : y < 1) : P y ≤ L y := by
    have c : Continuous P := by unfold P;fun_prop
    have r := rise hy ((cL hy1).sub c.continuousOn) (by
      intro t h k
      have ht : 0 < 1-t^2 := by nlinarith
      refine ⟨_, (derL (by linarith) (by linarith : t<1)).sub (derP t), sub_nonneg.mpr ?_⟩
      rw [le_div_iff₀ ht]
      nlinarith [sq_nonneg (t^2)])
    simpa [L,P] using r
  have c : Continuous Q := by unfold Q;fun_prop
  have r := rise hx (cF.continuousOn.sub c.continuousOn) (by
    intro t h k
    exact ⟨_,(derF (by linarith) (by linarith : t<1)).sub (derQ t),
      sub_nonneg.mpr (lo t h.le (by linarith))⟩)
  simpa [F,Q] using r

theorem upperF (hx : 0 ≤ x) (hx1 : x ≤ 3/5) : F x ≤ Q x + x^6/10 := by
  have up (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 3/5) : L y ≤ P y + 3*y^5/5 := by
    have c : Continuous (fun t => P t + 3*t^5/5) := by unfold P;fun_prop
    have r := rise hy (c.continuousOn.sub (cL (by linarith))) (by
      intro t h k
      have ht : 0 < 1-t^2 := by nlinarith
      have hp : HasDerivAt (fun z => P z + 3*z^5/5) (1+t^2+3*t^4) t := by
        convert (derP t).add ((((hasDerivAt_id' t).pow 5).const_mul 3).div_const 5) using 1
        ring
      refine ⟨_, hp.sub (derL (by linarith) (by linarith)), sub_nonneg.mpr ?_⟩
      rw [div_le_iff₀ ht]
      have ht' : 0 ≤ 2-3*t^2 := by nlinarith
      nlinarith [mul_nonneg ht' (show 0 ≤ t^4 by positivity)])
    simpa [L,P] using r
  have c : Continuous (fun t => Q t + t^6/10) := by unfold Q;fun_prop
  have r := rise hx (c.continuousOn.sub cF.continuousOn) (by
    intro t h k
    have hp : HasDerivAt (fun z => Q z + z^6/10) (P t + 3*t^5/5) t := by
      convert (derQ t).add (((hasDerivAt_id' t).pow 6).div_const 10) using 1
      ring
    exact ⟨_,hp.sub (derF (by linarith) (by linarith)),sub_nonneg.mpr (up t h.le (by linarith))⟩)
  simpa [F,Q] using r

theorem coarseLo (hx : |x| ≤ 1) : x^2/2 ≤ F x := by
  have h := lowerF (abs_nonneg x) hx
  unfold Q at h
  rw [Fabs,sq_abs] at h
  linarith [show 0 ≤ |x|^4 by positivity]

theorem coarseHi (hx : |x| ≤ 3/5) : F x ≤ 7/12*x^2 := by
  have h := upperF (abs_nonneg x) hx
  unfold Q at h
  rw [Fabs] at h
  rw [←sq_abs x]
  have h₂ := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg x) hx 4
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg |x|),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg |x|)]

theorem Eformula (d u : ℝ) : E d u = F (d+u)/4 - F u/2 := by
  unfold E J
  rw [show (d - -(d+2*u))/2 = d+u by ring,show (d-(d+2*u))/2 = -u by ring,Fneg]

theorem quartic (hd : dom d) {v w : ℝ} (hw : 0 ≤ w) (h : w ≤ v)
    (h' : v ≤ 3*d) (he : v-w ≤ 6*d^3) :
    |F v - v^2/2 - w^4/12| ≤ 200*d^6 := by
  have hn := hd.1
  have hv := hw.trans h
  have l := lowerF hv (by linarith [hd.2])
  have b := upperF hv (by linarith [hd.2])
  unfold Q at l b
  have hw3 := h.trans h'
  have d4 : v^4-w^4 ≤ 6*d^3 * (4*(3*d)^3) := by
    rw [show v^4-w^4 = (v-w)*(v^3+v^2*w+v*w^2+w^3) by ring]
    refine mul_le_mul he ?_ (by positivity) (by positivity)
    have c : v^3 ≤ (3*d)^3 := by gcongr
    have r : v^2*w ≤ (3*d)^3 := by
      rw [pow_succ (3*d) 2]
      gcongr
    have s : v*w^2 ≤ (3*d)^3 := by
      rw [pow_succ' (3*d) 2]
      gcongr
    have p : w^3 ≤ (3*d)^3 := by gcongr
    linarith
  rw [abs_le]
  constructor
  · linarith [pow_le_pow_left₀ hw h 4,show 0 ≤ d^6 by positivity]
  · linarith [pow_le_pow_left₀ hv h' 6,show 0 ≤ d^6 by positivity]

theorem expansion (hd : dom d) (h : root d u) :
    |E d u - d^2/4 - 7*d^4/24| ≤ 200*d^6 := by
  have hp := hd.1
  have hu := h.1
  have hv := h.2.1
  have u0 : 0 < u := by linarith
  have he : u-d ≤ 6*d^3 := by
    have e := zeroPoly h
    unfold poly at e
    have up : (d+u)*u^2 ≤ (5*d/2)*(3*d/2)^2 := by
      gcongr <;> linarith
    linarith [show 0 ≤ d^3 by positivity]
  have e2 : (u-d)^2 ≤ 36*d^6 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hu.le) he 2]
  have h1 := abs_le.mp (quartic hd (v:=u) hp.le hu.le (by linarith) he)
  have h2 := abs_le.mp (quartic hd (v:=d+u) (w:=2*d) (by positivity) (by linarith)
    (by linarith) (by linarith))
  rw [Eformula,abs_le]
  constructor <;> linarith [sq_nonneg (u-d),show 0 ≤ d^6 by positivity]

theorem noiseBound (hd : dom d) (h : root d u) (he : η < E d u) : η ≤ 3*d^2/10 := by
  have h1 := hd.1
  have h2 := hd.2
  have h3 : d^2 ≤ (1/100:ℝ)^2 := by gcongr
  have h4 : d^4 ≤ (1/100:ℝ)^4 := by gcongr
  nlinarith [le_abs_self (E d u - d^2/4 - 7*d^4/24), expansion hd h,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg d),mul_le_mul_of_nonneg_left h4 (sq_nonneg d)]

def B (d x : ℝ) := F (d+x)/4 - F x/2
def ratio (d x : ℝ) := ((1+(d+x))*(1-x)^2)/((1-(d+x))*(1+x)^2)

theorem cB (d : ℝ) : Continuous (B d) :=
  ((cF.comp (continuous_const.add continuous_id')).div_const 4).sub (cF.div_const 2)

theorem derB (hd : dom d) (hx : x ∈ Icc (-11/20:ℝ) (11/20)) :
    HasDerivAt (B d) (log (ratio d x)/8) x ∧
    (0 ≤ poly d x → 0 ≤ log (ratio d x)/8) ∧
    (poly d x ≤ 0 → log (ratio d x)/8 ≤ 0) := by
  obtain ⟨h1,h2⟩ := hd
  obtain ⟨h3,h4⟩ := hx
  have ha : 0 < 1+(d+x) := by linarith
  have hb : 0 < 1-(d+x) := by linarith
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1-x := by linarith
  have hden : 0 < (1-(d+x))*(1+x)^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · have hh := (derF (by linarith) (show d+x < 1 by linarith)).comp x
      ((hasDerivAt_id' x).const_add d)
    have he := derF (by linarith) (show x < 1 by linarith)
    convert (hh.div_const 4).sub (he.div_const 2) using 1
    · rfl
    · unfold ratio L
      rw [log_div (by positivity) hden.ne',log_mul ha.ne' (by positivity),
        log_mul hb.ne' (by positivity),log_pow,log_pow]
      push_cast
      ring
  · intro h
    apply div_nonneg _ (by norm_num)
    apply log_nonneg
    rw [ratio,le_div_iff₀ hden]
    unfold poly at h
    linarith
  · intro h
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply log_nonpos (by unfold ratio;positivity)
    rw [ratio,div_le_iff₀ hden]
    unfold poly at h
    linarith

theorem best (hd : dom d) (hu : root d u) (ht : |t| ≤ 1) :
    J d (-t)/4 - J d t/2 ≤ E d u := by
  let v := (t-d)/2
  have hv : v ∈ Icc (-11/20:ℝ) (11/20) := by
    obtain ⟨h1,h2⟩ := abs_le.mp ht
    dsimp [v]
    constructor <;> linarith [hd.1,hd.2]
  have h0 := rootI hd hu
  have he := zeroPoly hu
  have h : J d (-t)/4 - J d t/2 = B d v := by
    unfold B J
    rw [show (d - -t)/2=d+v by dsimp [v];ring,show (d-t)/2 = -v by dsimp [v];ring,Fneg]
  rw [h,Eformula]
  change B d v ≤ B d u
  rcases le_total v u with e|e
  · refine rise e (cB d).continuousOn ?_
    intro w hwe hwu
    have hw := Set.mem_Icc.mpr ⟨hv.1.trans hwe.le,hwu.le.trans h0.2⟩
    have hs := (decr hd) hw h0 hwu
    exact ⟨_,(derB hd hw).1,(derB hd hw).2.1 (by linarith)⟩
  · apply neg_le_neg_iff.mp
    refine rise (f:=fun x => -B d x) e (cB d).neg.continuousOn ?_
    intro w huw hwv
    have hw := Set.mem_Icc.mpr ⟨h0.1.trans huw.le,hwv.le.trans hv.2⟩
    have hs := (decr hd) h0 hw huw
    exact ⟨_,(derB hd hw).1.neg, neg_nonneg.mpr ((derB hd hw).2.2 (by linarith))⟩

theorem dy0 : dy 0 := ⟨by norm_num,0,0,by norm_num⟩
theorem dy.neg (hc : dy x) : dy (-x) := by
  obtain ⟨e,k,l,rfl⟩ := hc
  exact ⟨by rwa [abs_neg],-k,l,by rw [Int.cast_neg,neg_div]⟩

theorem mesh (hp : 0 ≤ x) (h : x < y) (hy : y ≤ 1) : ∃ q, dy q ∧ x < q ∧ q < y := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/(y-x)) (show (1:ℝ)<2 by norm_num)
  have hm : 1 < 2^l*(y-x) := (div_lt_iff₀ (sub_pos.mpr h)).mp hl
  let k : ℤ := ⌈y*2^l⌉-1
  have hw : 0 < (2:ℝ)^l := by positivity
  have a : x < (k:ℝ)/2^l := by
    rw [lt_div_iff₀ hw]
    unfold k
    push_cast
    linarith only [Int.le_ceil (y*2^l),hm]
  have b : (k:ℝ)/2^l < y := by
    rw [div_lt_iff₀ hw]
    unfold k
    push_cast
    linarith only [Int.ceil_lt_add_one (y*2^l)]
  exact ⟨_,⟨by rw [abs_of_pos (hp.trans_lt a)];exact b.le.trans hy,k,l,rfl⟩,a,b⟩

theorem Jneg (c t : ℝ) : J (-c) t = J c (-t) := by
  unfold J
  rw [show (-c-t)/2 = -((c - -t)/2) by ring,Fneg]

theorem Jpos (hc : |x| ≤ 1) (ht : |t| ≤ 1) : 0 ≤ J x t := by
  obtain ⟨u,v⟩ := abs_le.mp hc
  obtain ⟨w,z⟩ := abs_le.mp ht
  exact le_trans (by positivity) (coarseLo (show |(x-t)/2| ≤ 1 from
    abs_le.mpr ⟨by linarith,by linarith⟩))

def overlap (c w η : ℝ) : Prop :=
  J c w/2 - η ≤ J (-c) w + η ∧ J (-c) w/2 - η ≤ J c w + η

theorem answerStream (K : ℕ → hist → Option ℝ)
    (g : ∀ j h q, (∀ i, i < j → h i = q i) → K j h = K j q)
    (answer : ℝ → ℝ) :
    ∃ h : hist, ∀ n w, K n h = some w → h n = answer w := by
  let reply : ∀ n : ℕ, (∀ i : ℕ, i < n → ℝ) → ℝ := fun n ih =>
    let past := fun i => if h : i < n then ih i h else 0
    answer ((K n past).getD 0)
  let out (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℝ) n reply
  refine ⟨out,?_⟩
  intro n w hw
  let past := fun i => if i < n then out i else 0
  have he : K n past = some w := (g n past out (fun i hi => if_pos hi)).trans hw
  have step : out n = reply n (fun i _ => out i) := by
    unfold out
    rw [Nat.strongRecOn_eq]
  rw [step]
  simp only [reply,dite_eq_ite]
  change answer ((K n past).getD 0) = answer w
  rw [he]
  rfl

theorem block {lim : Option ℕ} (hd : dom d) (hη : 0 ≤ η)
    (hlim : lim = none ∨ lim = some 1)
    (hall : ∀ t, dy t → ∃ c, dy c ∧ d ≤ c ∧ ∀ w, dy w → (w=t ∨ lim=none) → overlap c w η) :
    ¬ok d η lim := by
  rintro ⟨K,ans,q,dep,win⟩
  let base : hist := fun _ => 0
  let t := (K 0 base).getD 0
  have ht : dy t := by
    dsimp [t]
    cases e : K 0 base with
    | none => exact dy0
    | some a => exact q _ _ _ e
  obtain ⟨c,hc,hcd,hboth⟩ := hall t ht
  have hcp := hd.1.trans_le hcd
  let pick (v w : ℝ) := if w=t ∨ lim=none then min (J c w) (J (-c) w) + η else J v w + η
  have kdep := fun j h g e => (dep j h g e).1
  obtain ⟨f,hf⟩ := answerStream K kdep (pick c)
  obtain ⟨g,hg⟩ := answerStream K kdep (pick (-c))
  obtain ⟨n,hn,hbefore,hend,hyes⟩ := win c hc (by rwa [abs_of_pos hcp]) f (by
    intro j w _ e
    rw [hf j w e]
    have hw := q _ _ _ e
    have nn := Jpos hc.1 hw.1
    unfold pick
    split
    · next h =>
      have r := (hboth w hw h).1
      rcases le_total (J c w) (J (-c) w) with p|p
      · rw [min_eq_left p]; constructor <;> linarith
      · rw [min_eq_right p]; constructor <;> linarith
    · constructor <;> linarith)
  obtain ⟨m,hm,hbefore',_,hno⟩ := win (-c) hc.neg (by rwa [abs_neg,abs_of_pos hcp]) g (by
    intro j w _ e
    rw [hg j w e]
    have hw := q _ _ _ e
    have nn := Jpos hc.neg.1 hw.1
    unfold pick
    split
    · next h =>
      have r := (hboth w hw h).2
      rcases le_total (J c w) (J (-c) w) with p|p
      · rw [min_eq_left p]; constructor <;> linarith
      · rw [min_eq_right p]; constructor <;> linarith
    · constructor <;> linarith)
  have same : ∀ j, j < n → f j = g j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (hbefore j hj)
      have hk := kdep j f g (fun i hi => ih i hi (hi.trans hj))
      have why : w=t ∨ lim=none := by
        rcases hlim with e|e
        · exact Or.inr e
        have h1 := hend 1 e
        have : j = 0 := by omega
        subst j
        have hh := kdep 0 f base (by simp)
        left
        simp [t,←hh,hw]
      rw [hf _ _ hw,hg _ _ (hk.symm.trans hw)]
      simp [pick,why]
  have hstop : m = n := by
    rcases lt_trichotomy m n with h|h|h
    · exact False.elim (hbefore m h ((kdep m f g (fun i hi => same i (hi.trans h))).trans hm))
    · exact h
    · exact False.elim (hbefore' n h ((kdep n f g same).symm.trans hn))
  subst m
  have no := hno.mp (((dep n f g same).2.symm).trans (hyes.mpr hcp))
  linarith

theorem weakTie (h : |x-t| ≤ 6/5) (h' : |y-t| ≤ 2)
    (e : 7*|x-t| ≤ 9*|y-t|) : J x t / 2 ≤ J y t := by
  have l := coarseHi (show |(x-t)/2| ≤ 3/5 by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  have r := coarseLo (show |(y-t)/2| ≤ 1 by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  have q := pow_le_pow_left₀ (by positivity) e 2
  simp only [mul_pow,sq_abs] at q
  unfold J
  linarith [sq_nonneg (y-t)]

theorem tying (hη : 0 ≤ η) (ht : |x-t| ≤ 6/5) (hs : |-x-t| ≤ 6/5)
    (p : 7*|x-t| ≤ 9*|-x-t|) (q : 7*|-x-t| ≤ 9*|x-t|) : overlap x t η := by
  have f := weakTie ht (by linarith : |-x-t| ≤ 2) p
  have g := weakTie hs (by linarith : |x-t| ≤ 2) q
  constructor <;> linarith

theorem notOne (hd : dom d) (hη : 0 ≤ η) : ¬ok d η (some 1) := by
  refine block hd hη (Or.inr rfl) ?_
  intro v hv
  rcases le_total |v| (1/8:ℝ) with h|h
  · refine ⟨1, ⟨by norm_num,1,0,by norm_num⟩, by linarith [hd.2],?_⟩
    rintro w _ (rfl|hzero)
    · have ⟨h1,h2⟩ := abs_le.mp h
      apply tying hη <;> simp only [abs_of_nonneg (show 0 ≤ 1-w by linarith),abs_of_nonpos (show -1-w ≤ 0 by linarith)]
      all_goals linarith
    · contradiction
  · refine ⟨1/64, ⟨by norm_num,1,6,by norm_num⟩, by linarith [hd.2],?_⟩
    rintro w _ (rfl|hzero)
    · obtain ⟨h1,h2⟩ := abs_le.mp hv.1
      have h3 := le_abs.mp h
      rcases h3 with h3|h3
      · apply tying hη <;> simp only [abs_of_nonpos (show 1/64-w ≤ 0 by linarith),
          abs_of_nonpos (show -(1/64)-w ≤ 0 by linarith)] <;> linarith
      · apply tying hη <;> simp only [abs_of_nonneg (show 0 ≤ 1/64-w by linarith),
          abs_of_nonneg (show 0 ≤ -(1/64)-w by linarith)] <;> linarith
    · contradiction

theorem tooNoisy (hd : dom d) (hu : root d u) (hη : 0 ≤ η) (high : E d u < η) :
    ¬ok d η none := by
  have hucont := isCompact_Icc.uniformContinuousOn_of_continuous
    (show ContinuousOn F (Icc (-1:ℝ) 1) from cF.continuousOn)
  obtain ⟨r,hr,he⟩ := Metric.uniformContinuousOn_iff.mp hucont _ (sub_pos.mpr high)
  obtain ⟨c,hc,hcd,hlt⟩ := mesh hd.1.le (show d < min 1 (d+r) by
    rw [lt_min_iff]; constructor <;> linarith [hd.2]) (min_le_left _ _)
  have near (w : ℝ) (hw : |w| ≤ 1) : |J c w - J d w| < η - E d u := by
    obtain ⟨h1,h2⟩ := abs_le.mp hw
    obtain ⟨h3,h4⟩ := lt_min_iff.mp hlt
    have h5 := hd.1
    have h6 := hd.2
    have g := he ((c-w)/2) ⟨by linarith,by linarith⟩ ((d-w)/2) ⟨by linarith,by linarith⟩
      (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
    rwa [Real.dist_eq] at g
  refine block hd hη (Or.inl rfl) (fun _ _ => ⟨c,hc,hcd.le,?_⟩)
  intro w hw _
  have z := hw.1
  have z' := hw.neg.1
  have hl := abs_lt.mp (near w z)
  have hr' := abs_lt.mp (near (-w) z')
  have ht := best hd hu z
  have ht' := best hd hu z'
  rw [neg_neg] at ht'
  unfold overlap
  rw [Jneg]
  constructor <;> linarith

def size (d η z : ℝ) := max d (min 1 (√(6*(z-η))))
theorem sizeD (z : ℝ) : d ≤ size d η z := le_max_left .. 
theorem size1 (hd : dom d) (z : ℝ) : size d η z ≤ 1 :=
  max_le (by linarith [hd.2]) (min_le_left ..)

theorem estimate {z : ℝ} (hd : dom d) (hc : dy x) (hxd : d ≤ |x|) (hη : η ≤ 3*d^2/10)
    (hz : J x 0/2 - η ≤ z ∧ z ≤ J x 0 + η) :
    size d η z ≤ |x| ∧ |x| ≤ 4*size d η z := by
  have h := hc.1
  have ha : |(x-0)/2| ≤ 3/5 := by
    rw [sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have u := coarseHi ha
  have l := coarseLo (show |(x-0)/2| ≤ 1 by linarith)
  unfold J at hz
  have e := sq_abs x
  have h1 := hd.1
  have h2 := hd.2
  have hu : √(6*(z-η)) ≤ |x| := Real.sqrt_le_iff.mpr
    ⟨abs_nonneg x,by linarith [hz.2,sq_nonneg x]⟩
  unfold size
  rw [min_eq_right (hu.trans h)]
  refine ⟨max_le hxd hu,?_⟩
  set a := max d (√(6*(z-η)))
  have hd' : d ≤ a := le_max_left ..
  have hull : 6*(z-η) ≤ a^2 := (Real.sqrt_le_iff.mp (show √(6*(z-η)) ≤ a from le_max_right ..)).2
  have e2 := pow_le_pow_left₀ h1.le hd' 2
  have hx2 : x^2 ≤ 16*a^2 := by linarith [hz.1,sq_nonneg a]
  rw [abs_le]
  constructor <;> nlinarith

theorem jLeft {a v : ℝ} (ha : 0 ≤ a) (hv : v ≤ -a) (hv' : -1 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : J (-a) t ≤ J v t := by
  unfold J
  rw [←Fabs ((-a-t)/2),←Fabs ((v-t)/2),
    abs_of_nonpos (by linarith : (-a-t)/2 ≤ 0), abs_of_nonpos (by linarith : (v-t)/2 ≤ 0)]
  apply Fmono <;> linarith

theorem nearChoice (hd : dom d) (hu : root d u) (he : η < E d u) :
    ∃ t, dy t ∧ 3*d < t ∧ J d t + η < J (-d) t/2 - η := by
  let g (w : ℝ) := J (-d) w/2 - η - (J d w + η)
  have hj (v) : Continuous (J v) := cF.comp ((continuous_const.sub continuous_id').div_const 2)
  have hg : Continuous g := (((hj _).div_const 2).sub continuous_const).sub
    ((hj _).add continuous_const)
  have h0 : 0 < g (d+2*u) := by
    unfold g
    rw [Jneg]
    unfold E at he
    linarith
  obtain ⟨δ,hδ,b⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x:=d+2*u)) _ h0
  have h1 := hd.1
  have h2 := hd.2
  have h3 := hu.1
  have h4 := hu.2.1
  obtain ⟨w,hw,lo,hi⟩ := mesh (show 0 ≤ d+2*u by linarith)
    (show d+2*u < min 1 (d+2*u+δ) by rw [lt_min_iff];constructor <;>linarith) (min_le_left ..)
  have hdist : dist w (d+2*u) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(lt_min_iff.mp hi).2]
  have hr := b hdist
  rw [Real.dist_eq,abs_lt] at hr
  refine ⟨w,hw,by linarith,?_⟩
  apply sub_pos.mp 
  exact (by linarith [hr.1] : 0 < g w)

theorem separate (hd : dom d) (hu : root d u) (he : η < E d u)
    (a : ℝ) (ha : d ≤ a) (ha1 : a ≤ 1) :
    ∃ t, dy t ∧ 0 ≤ t ∧ ∀ x : ℝ, a ≤ x → x ≤ 1 → x ≤ 4*a →
      J x t + η < J (-a) t/2 - η := by
  have h1 := hd.1
  have h2 := hd.2
  rcases le_total a (5*d/4) with h|h
  · obtain ⟨t,ht,htd,hgap⟩ := nearChoice hd hu he
    have ht0 : 0 ≤ t := by linarith
    have ht1 := (abs_le.mp ht.1).2
    refine ⟨t,ht,ht0,?_⟩
    intro v hv hv1 hv4
    have hlow := jLeft h1.le (show -a ≤ -d by linarith) (by linarith) ht0 ht1
    have hi : J v t ≤ J d t := by
      unfold J
      rw [←Fabs ((v-t)/2),←Fabs ((d-t)/2),abs_of_nonpos (show (d-t)/2 ≤ 0 by linarith)]
      apply Fmono (abs_nonneg _)
      · rw [abs_le];constructor <;> linarith
      · linarith
    linarith
  · let b := min a (1/3:ℝ)
    have hb : 5*d/4 ≤ b := le_min h (by linarith)
    have hba : b ≤ a := min_le_left ..
    have h3 : b ≤ 1/3 := min_le_right ..
    have b0 : 0 < b := by linarith
    obtain ⟨t,ht,l,r⟩ := mesh (show 0 ≤ 297*b/100 by positivity)
      (show 297*b/100 < 3*b by linarith) (by linarith)
    refine ⟨t,ht,by linarith,?_⟩
    intro v hv hv1 hv4
    have h4 : v ≤ 4*b := by
      unfold b
      rcases le_total a (1/3:ℝ) with g|g
      · rwa [min_eq_left g]
      · rw [min_eq_right g];linarith
    have hdist : |(v-t)/2| ≤ b := abs_le.mpr ⟨by linarith,by linarith⟩
    have hdist' : 397*b/200 ≤ (a+t)/2 := by linarith
    have hUpper := coarseHi (show |(v-t)/2| ≤ 3/5 by linarith)
    have hLower := coarseLo (show |(-a-t)/2| ≤ 1 by rw [abs_le];constructor <;> linarith)
    have sqv := pow_le_pow_left₀ (abs_nonneg _) hdist 2
    rw [sq_abs] at sqv
    have sqa := pow_le_pow_left₀ (by positivity) hdist' 2
    have sqb := pow_le_pow_left₀ (by positivity) hb 2
    have e := noiseBound hd hu he
    unfold J
    linarith only [hUpper,hLower,sqv,sqa,sqb,e,show 0 < d^2 by positivity]

theorem strategy (hd : dom d) (hu : root d u) (he : η < E d u) : ok d η (some 2) := by
  have h (z : ℝ) := separate hd hu he (size d η z) (sizeD z) (size1 hd z)
  choose q hq using h
  let K (j : ℕ) (f : hist) : Option ℝ :=
    if j=0 then some 0 else if j=1 then some (q (f 0)) else none
  let cut (z : ℝ) := J (-(size d η z)) (q z) / 2 - η
  let ans (j : ℕ) (f : hist) := if j=2 then decide (f 1 < cut (f 0)) else false
  refine ⟨K,ans,?_,?_,?_⟩
  · intro j f t h
    by_cases h0 : j = 0
    · simp [K,h0] at h
      exact h ▸ dy0
    by_cases h1 : j = 1
    · simp [K,h0,h1] at h
      exact h ▸ (hq (f 0)).1
    · simp [K,h0,h1] at h
  · intro j f g pref
    by_cases j0 : j = 0
    · simp [K,ans,j0]
    have e := pref 0 (by omega)
    by_cases j2 : j = 2
    · simp [K,ans,j2,e,pref 1 (by omega)]
    · simp [K,ans,j2,e]
  · intro c hc hcd f hf
    have h0 := hf 0 0 (by simp) rfl
    have h1 := hf 1 (q (f 0)) (by intro j hj; interval_cases j; simp [K]) rfl
    have hsize := estimate hd hc hcd (noiseBound hd hu he) h0
    obtain ⟨hdy,hp,hsep⟩ := hq (f 0)
    refine ⟨2,rfl,?_,?_,?_⟩
    · intro j hj
      interval_cases j <;> simp [K]
    · rintro l hl
      exact (Option.some.inj hl).le
    · simp only [ans,if_pos rfl,decide_eq_true_eq,cut]
      constructor
      · intro lt
        by_contra! nonpos
        rw [abs_of_nonpos nonpos] at hsize
        have hle := jLeft (hd.1.le.trans (sizeD (η:=η) (f 0)))
          (show c ≤ -(size d η (f 0)) by linarith [hsize.1]) (abs_le.mp hc.1).1 hp
          (abs_le.mp hdy.1).2
        linarith [h1.1]
      · intro pos
        rw [abs_of_pos pos] at hsize
        exact h1.2.trans_lt (hsep c hsize.1 (abs_le.mp hc.1).2 hsize.2)

end
end SharpQuery

open SharpQuery

theorem Conjectures.TriangleLogSaving.Uq01 : (open scoped Classical in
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
(∀ d u η : ℝ, dom d → root d u → 0 ≤ η →
 ((η < E d u → ok d η (some 2) ∧ ¬ ok d η (some 1)) ∧
  (E d u < η → ¬ ok d η none))) ∧
(∃ C h : ℝ, 0 < C ∧ 0 < h ∧ ∀ d u, dom d → d ≤ h → root d u →
 |E d u - d^2/4 - 7*d^4/24| ≤ C*d^6)) := by
  refine ⟨unique, ?_, ?_⟩
  · intro d u η hd hu hη
    exact ⟨fun h => ⟨strategy hd hu h, notOne hd hη⟩, tooNoisy hd hu hη⟩
  · exact ⟨200,1,by norm_num,by norm_num,fun _ _ hd _ hu => expansion hd hu⟩
