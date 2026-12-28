import Mathlib

/-!
A dilation test for locally finite weighted arrays.  The scale equation
for logarithmic increments is inverted using a geometric contraction.
All compact approximation is in the variable 1 / (1 + x^2).
-/
noncomputable section
open Finset Filter Topology
namespace GapDilation

structure ArrayLaw where
  n : ℕ → ℕ
  x : ℕ → ℕ → ℝ
  w : ℕ → ℕ → ℝ
  pos : ∀ i j, j < n i → 0 < x i j ∧ 0 ≤ w i j

def ArrayLaw.apply (D : ArrayLaw) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (D.n i), D.w i j * f (D.x i j)

def ArrayLaw.dist (D : ArrayLaw) (r : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ (range (D.n i)).filter (fun j => D.x i j ≤ r), D.w i j

def ArrayLaw.tail (D : ArrayLaw) (r : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ (range (D.n i)).filter (fun j => r < D.x i j), D.w i j / (D.x i j)^4

def ArrayLaw.tight (D : ArrayLaw) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, D.tail r i ≤ ε

def mainTerm (r : ℝ) := r^3 / (36 * Real.pi)

def ArrayLaw.law (D : ArrayLaw) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (D.dist r) atTop (𝓝 (mainTerm r))

def K (a x : ℝ) : ℝ :=
  (5 * Real.log (x^2 + 4*a^2) - 4 * Real.log (x^2 + a^2) -
    Real.log (x^2 + 16*a^2)) / 2

def ArrayLaw.transform (D : ArrayLaw) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (D.apply (K a)) atTop (𝓝 (7/18*a^3))

def U (a x : ℝ) := a^2 / (x^2 + a^2)

lemma unit_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) : U a x ∈ Set.Icc (0:ℝ) 1 := by
  unfold U
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg x])⟩

lemma evalKernel {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.log (((x/a)^2+4)^5 / (((x/a)^2+1)^4*((x/a)^2+16))) / 2 = K a x := by
  have h (b : ℝ) (hb : 0 < b) :
      Real.log ((x/a)^2+b) = Real.log (x^2+b*a^2) - Real.log (a^2) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  unfold K
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, h 4 (by norm_num), h 1 (by norm_num), h 16 (by norm_num), one_mul]
  push_cast
  ring

lemma log_form {a : ℝ} (ha : 0 < a) (x : ℝ) :
    K a x = Real.log ((1 + 3*U a x)^5 / (1 + 15*U a x)) / 2 := by
  rw [← evalKernel ha x]
  congr 2
  have h (b : ℝ) :
      1 + b * U a x = ((x/a)^2 + (1+b)) / ((x/a)^2+1) := by
    unfold U
    field_simp
    ring
  rw [h 3, h 15]
  norm_num
  field_simp

lemma sizeK {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (U a x)^2 ≤ 32 * K a x ∧ K a x ≤ 512 * (U a x)^2 := by
  rw [log_form ha]
  generalize hu : U a x = u
  have hu' := hu ▸ unit_bounds ha x
  have h0 : 0 ≤ u := hu'.1
  have h1 : u ≤ 1 := hu'.2
  have top : (1+3*u)^5 ≤ (1024:ℝ) := by
    calc
      _ ≤ (4:ℝ)^5 := by gcongr; linarith
      _ = _ := by norm_num
  have ex : (1+3*u)^5 - (1+15*u) =
      u^2 * (90+270*u+405*u^2+243*u^3) := by ring
  have pp : 0 < (1+3*u)^5 := by positivity
  have qq : 0 < 1+15*u := by positivity
  constructor
  · have hl := Real.one_sub_inv_le_log_of_pos (div_pos pp qq)
    rw [inv_div] at hl
    suffices (u^2/16 ≤ 1 - (1+15*u)/(1+3*u)^5) by linarith
    rw [one_sub_div pp.ne', div_le_div_iff₀ (by norm_num) pp]
    rw [ex]
    have ht := mul_le_mul_of_nonneg_left top (sq_nonneg u)
    nlinarith only [ht, sq_nonneg u, show 0 ≤ u^2*(270*u+405*u^2+243*u^3) by positivity]
  · have hupp := Real.log_le_sub_one_of_pos (div_pos pp qq)
    suffices (1+3*u)^5/(1+15*u) - 1 ≤ 1024*u^2 by linarith
    rw [div_sub_one qq.ne', ex]
    have h : 90+270*u+405*u^2+243*u^3 ≤ 1024 := by
      have h2 : u^2 ≤ 1 := by nlinarith
      have h3 : u^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
      linarith
    apply (div_le_iff₀ qq).2
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg u), show 0 ≤ u^2*u by positivity]

lemma K_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ K a x := by
  nlinarith only [(sizeK ha x).1, sq_nonneg (U a x)]

lemma decay {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    K a x ≤ 512 * a^4 / x^4 := by
  apply (sizeK ha x).2.trans
  calc
    _ ≤ 512 * (a^2 / x^2)^2 := by
      unfold U
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg a)
    _ = _ := by ring

/-! The cubic model has an elementary primitive. -/

def arc (b r : ℝ) :=
  r^3 * Real.log (r^2 + b^2) - 2/3 * r^3 + 2*b^2*r - 2*b^3 * Real.arctan (r/b)

lemma arc_deriv {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (arc b) (3*r^2 * Real.log (r^2 + b^2)) r := by
  have d : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id' _
  have p : HasDerivAt (fun x : ℝ => x^3) (3*r^2) r := by
    simpa using d.fun_pow 3
  have q : HasDerivAt (fun x : ℝ => x^2+b^2) (2*r) r := by
    simpa using (d.fun_pow 2).add_const (b^2)
  have h := (((p.mul (q.log (by positivity))).sub (p.const_mul (2/3))).add
    (d.const_mul (2*b^2))).sub ((d.div_const b).arctan.const_mul (2*b^3))
  convert h using 1
  · rfl
  rw [show 1 + (r/b)^2 = (r^2+b^2)/b^2 by field_simp; ring]
  field_simp
  ring

def prim (a r : ℝ) :=
  (5 * arc (2*a) r - 4 * arc a r - arc (4*a) r) / 2 / (36*Real.pi)

lemma prim_deriv {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (prim a) (3*r^2/(36*Real.pi) * K a r) r := by
  have d := ((((arc_deriv (show 0 < 2*a by positivity) r).const_mul 5).sub
    ((arc_deriv ha r).const_mul 4)).sub
    (arc_deriv (show 0 < 4*a by positivity) r)).div_const 2
  convert d.div_const (36*Real.pi) using 1
  · rfl
  unfold K
  rw [show (2*a)^2 = 4*a^2 by ring, show (4*a)^2 = 16*a^2 by ring]
  ring

lemma prim_top {a : ℝ} (ha : 0 < a) :
    Tendsto (prim a) atTop (𝓝 (7/18*a^3)) := by
  have tail : Tendsto (fun r => r^3 * K a r) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun r : ℝ => 512*a^4/r) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact mul_nonneg (by positivity) (K_nonneg ha r)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      calc
        _ ≤ r^3 * (512*a^4/r^4) := mul_le_mul_of_nonneg_left (decay ha hr) (by positivity)
        _ = _ := by field_simp
  have ar {b : ℝ} (hb : 0 < b) :
      Tendsto (fun r => Real.arctan (r/b)) atTop (𝓝 (Real.pi/2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hb)
  have c := (ar ha).const_mul (4*a^3)
  have d := (ar (show 0 < 2*a by positivity)).const_mul (40*a^3)
  have e := (ar (show 0 < 4*a by positivity)).const_mul (64*a^3)
  convert (((tail.add c).sub d).add e).div_const (36*Real.pi) using 2
  · unfold prim arc K
    rw [show (2*a)^2 = 4*a^2 by ring, show (4*a)^2 = 16*a^2 by ring]
    ring
  · have := Real.pi_pos
    field_simp
    ring

def ArrayLaw.trunc (D : ArrayLaw) (f : ℝ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ (range (D.n i)).filter (fun j => D.x i j ≤ r), D.w i j * f (D.x i j)

variable {D F : ArrayLaw} {a : ℝ}

lemma first_deriv (x : ℝ) : HasDerivAt mainTerm (3*x^2/(36*Real.pi)) x := by
  have d : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' _
  unfold mainTerm
  simpa using (d.fun_pow 3).div_const (36*Real.pi)

lemma cell_value (ha : 0 < a) {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) :
    ∃ y ∈ Set.Ioo r t, prim a t - prim a r = K a y * (mainTerm t - mainTerm r) := by
  obtain ⟨y,hy,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (prim a) (fun x => 3*x^2/(36*Real.pi) * K a x) ht
    (fun x _ => (prim_deriv ha x).continuousAt.continuousWithinAt)
    (fun x _ => prim_deriv ha x)
    mainTerm (fun x => 3*x^2/(36*Real.pi))
    (fun x _ => (first_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => first_deriv x)
  have hpos : 0 < y := lt_of_le_of_lt hr hy.1
  refine ⟨y, hy, mul_right_cancel₀ (show 3*y^2/(36*Real.pi) ≠ 0 by positivity) ?_⟩
  rw [← h]
  ring

lemma cell_sum (D : ArrayLaw) (f : ℝ → ℝ) (i : ℕ) {r t b η : ℝ}
    (hrt : r ≤ t) (hb : ∀ x ∈ Set.Ioc r t, |f x - b| ≤ η) :
    |D.trunc f t i - D.trunc f r i - b * (D.dist t i - D.dist r i)| ≤
      η * (D.dist t i - D.dist r i) := by
  have e (g : ℕ → ℝ) :
      (∑ j ∈ (range (D.n i)).filter (fun j => D.x i j ≤ t), g j) -
      (∑ j ∈ (range (D.n i)).filter (fun j => D.x i j ≤ r), g j) =
      ∑ j ∈ (range (D.n i)).filter (fun j => D.x i j ∈ Set.Ioc r t), g j := by
    simp only [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : D.x i j ≤ r
    · simp [h,h.trans hrt,Set.mem_Ioc,not_lt_of_ge h]
    · simp [h, Set.mem_Ioc,lt_of_not_ge h]
  unfold ArrayLaw.trunc ArrayLaw.dist
  rw [e, e, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  have hw := (D.pos i j (mem_range.mp hj)).2
  rw [mul_comm b, ← mul_sub, abs_mul, abs_of_nonneg hw, mul_comm η]
  exact mul_le_mul_of_nonneg_left (hb _ hx) hw

lemma left_zero (D : ArrayLaw) (i : ℕ) :
    (range (D.n i)).filter (fun j => D.x i j ≤ 0) = ∅ := by
  ext j
  simp only [mem_filter,mem_range,notMem_empty,iff_false]
  exact fun h => not_lt_of_ge h.2 (D.pos i j h.1).1

lemma law_zero (h : D.law) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (D.dist r) atTop (𝓝 (mainTerm r)) := by
  rcases hr.eq_or_lt with h0 | hp
  · subst r
    unfold ArrayLaw.dist
    simp [mainTerm,left_zero]
  · exact h r hp

lemma mesh_estimate (ha : 0 < a) (hl : D.law) {η d : ℝ} (hd : 0 < d)
    (k : ℕ) (osc : ∀ x ∈ Set.Icc 0 (k*d), ∀ y ∈ Set.Icc 0 (k*d),
      |x-y| ≤ d → |K a x - K a y| ≤ η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      |D.trunc (K a) (k*d) i - prim a (k*d)| ≤ η * D.dist (k*d) i + e := by
  induction k with
  | zero =>
    intro e he
    simp [prim, arc, ArrayLaw.trunc, ArrayLaw.dist, left_zero, he.le]
  | succ k ih =>
    let r : ℝ := k*d
    let t : ℝ := (↑(k+1 : ℕ):ℝ)*d
    have hr : 0 ≤ r := by unfold r; positivity
    have ht : t = r+d := by unfold t r; push_cast; ring
    have hrt : r < t := by linarith
    have hi : Set.Icc 0 r ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hrt.le
    obtain ⟨y,⟨hy,hy'⟩,heq⟩ := cell_value ha hr hrt
    have hc (x : ℝ) (hx : x ∈ Set.Ioc r t) : |K a x - K a y| ≤ η := by
      obtain ⟨h1,h2⟩ := hx
      apply osc x ⟨by linarith,h2⟩ y ⟨by linarith,hy'.le⟩
      rw [abs_le]
      constructor <;> linarith
    have hm : Tendsto (fun i => K a y * (D.dist t i - D.dist r i))
        atTop (𝓝 (prim a t - prim a r)) := by
      rw [heq]
      exact ((law_zero hl (hr.trans hrt.le)).sub (law_zero hl hr)).const_mul _
    intro e he
    have e2 : 0 < e/2 := by positivity
    filter_upwards [ih (fun x hx y hy => osc x (hi hx) y (hi hy)) _ e2,
      Metric.tendsto_nhds.mp hm _ e2] with i hi' hm'
    rw [Real.dist_eq] at hm'
    change |D.trunc (K a) r i - prim a r| ≤ η * D.dist r i + e/2 at hi'
    change |D.trunc (K a) t i - prim a t| ≤ η * D.dist t i + e
    have hh := cell_sum D (K a) i hrt.le hc
    rw [abs_le] at hi' hh ⊢
    rw [abs_lt] at hm'
    constructor <;> linarith only [hi'.1,hi'.2,hm'.1,hm'.2,hh.1,hh.2]

lemma local_limit (ha : 0 < a) (hl : D.law) {r : ℝ} (hr : 0 < r) :
    Tendsto (D.trunc (K a) r) atTop (𝓝 (prim a r)) := by
  have hu : UniformContinuousOn (K a) (Set.Icc 0 r) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    apply Continuous.continuousOn
    unfold K
    fun_prop (disch := intros; positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < mainTerm r + 1 := by unfold mainTerm; positivity
  let η := ε / 2 / (mainTerm r + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨k,hk⟩ := exists_nat_gt (r/δ)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hd : 0 < r/(k:ℝ) := by positivity
  have hlt : r/(k:ℝ) < δ := by
    rw [div_lt_iff₀ hk',mul_comm]
    exact (div_lt_iff₀ hδ).mp hk
  have hm := mesh_estimate ha hl (η := η) hd k
  rw [mul_div_cancel₀ r hk'.ne'] at hm
  have hc : ∀ᶠ i in atTop, D.dist r i < mainTerm r + 1 :=
    (hl r hr).eventually_lt_const (by linarith)
  filter_upwards [hc, hm (fun x hx y hy h => by
    rw [← Real.dist_eq]
    exact (H x hx y hy (by rw [Real.dist_eq]; exact h.trans_lt hlt)).le) (ε/2)
      (by positivity)] with i hi hj
  rw [Real.dist_eq]
  have he : η * (mainTerm r + 1) = ε/2 := div_mul_cancel₀ _ hp.ne'
  linarith only [hj, he, mul_lt_mul_of_pos_left hi hη]

lemma tail_mono (D : ArrayLaw) {r s : ℝ} (h : r ≤ s) (i : ℕ) :
    D.tail s i ≤ D.tail r i := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, h.trans_lt hj'⟩
  · intro j hj _
    have hw := (D.pos i j (mem_range.mp (mem_filter.mp hj).1)).2
    exact div_nonneg hw (by positivity)

lemma trunc_error (D : ArrayLaw) (ha : 0 < a) (r : ℝ) (i : ℕ) :
    |D.apply (K a) i - D.trunc (K a) r i| ≤ 512*a^4 * D.tail r i := by
  unfold ArrayLaw.apply ArrayLaw.trunc ArrayLaw.tail
  rw [← sum_filter_add_sum_filter_not (range (D.n i)) (fun j => D.x i j ≤ r)
    (fun j => D.w i j * K a (D.x i j)), add_sub_cancel_left, mul_sum]
  simp only [not_le]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  obtain ⟨hx,hw⟩ := D.pos i j (mem_range.mp (mem_filter.mp hj).1)
  rw [abs_of_nonneg (mul_nonneg hw (K_nonneg ha _))]
  calc
    _ ≤ D.w i j * (512*a^4 / D.x i j ^ 4) :=
      mul_le_mul_of_nonneg_left (decay ha hx) hw
    _ = _ := by ring

theorem transform_of_law (hl : D.law) (ht : D.tight) : D.transform := by
  intro a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hc : 0 < 512*a^4 := by positivity
  obtain ⟨r,hr,h⟩ := ht (ε/3/(512*a^4)) (by positivity)
  obtain ⟨s,hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (prim_top ha) _ he)
  let R := max r s
  have hR : 0 < R := hr.trans_le (le_max_left _ _)
  have hp := hs R (le_max_right _ _)
  filter_upwards [h, Metric.tendsto_nhds.mp (local_limit ha hl hR) _ he] with i hi hj
  have e := (trunc_error D ha R i).trans
    (mul_le_mul_of_nonneg_left ((tail_mono D (le_max_left r s) i).trans hi) hc.le)
  rw [mul_div_cancel₀ _ hc.ne'] at e
  rw [Real.dist_eq,abs_lt] at hp hj ⊢
  rw [abs_le] at e
  constructor <;> linarith only [hp.1,hp.2,hj.1,hj.2,e.1,e.2]

lemma tight_of_transform (ht : D.transform) : D.tight := by
  intro ε hε
  let a := 256/ε
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [(ht a ha).eventually_lt_const (show 7/18*a^3 < a^3 by
    linarith [show 0 < a^3 by positivity])] with i hi
  have b : a^4 * D.tail a i ≤ 128 * D.apply (K a) i := by
    unfold ArrayLaw.tail ArrayLaw.apply
    rw [mul_sum,mul_sum]
    refine le_trans (b := ∑ j ∈ (range (D.n i)).filter (fun j => a < D.x i j),
      128 * (D.w i j * K a (D.x i j))) (sum_le_sum ?_) ?_
    · intro j hj
      obtain ⟨hj,hx⟩ := mem_filter.mp hj
      obtain ⟨hx',hw⟩ := D.pos i j (mem_range.mp hj)
      have hsq : a^2 / D.x i j^2 ≤ 2 * U a (D.x i j) := by
        unfold U
        field_simp
        nlinarith
      calc
        _ = D.w i j * (a^2 / D.x i j^2)^2 := by ring
        _ ≤ D.w i j * (2 * U a (D.x i j))^2 := by gcongr
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_left (sizeK ha (D.x i j)).1 hw]
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j hj _
      exact mul_nonneg (by norm_num) (mul_nonneg (D.pos i j (mem_range.mp hj)).2 (K_nonneg ha _))
  have e : a * ε = 256 := div_mul_cancel₀ _ hε.ne'
  apply le_of_mul_le_mul_left _ (show 0 < a^4 by positivity)
  exact b.trans (by nlinarith only [hi,congrArg (fun t => a^3*t) e,show 0 < a^3 by positivity])

/-! A single reference array suffices. Its weights telescope exactly. -/

def point (i j : ℕ) : ℝ := j / ((i:ℝ)+1)

lemma point_step (i j : ℕ) : 0 ≤ point i j ∧ point i j < point i (j+1) := by
  unfold point
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).2 (by simp)⟩

def grid : ArrayLaw where
  n i := (i+1)^2
  x i j := point i (j+1)
  w i j := mainTerm (point i (j+1)) - mainTerm (point i j)
  pos i j _ := by
    obtain ⟨hl,hu⟩ := point_step i j
    refine ⟨hl.trans_lt hu, sub_nonneg.mpr ?_⟩
    unfold mainTerm
    gcongr

lemma grid_law : grid.law := by
  intro r hr
  let p (i : ℕ) := ⌊r * ((i:ℝ)+1)⌋₊
  have m : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have b : Tendsto (fun i => point i (p i)) atTop (𝓝 r) := by
    have h : Tendsto (fun i : ℕ => r - 1/((i:ℝ)+1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
    · intro i
      unfold point p
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      linarith [Nat.lt_floor_add_one (r * ((i:ℝ)+1))]
    · intro i
      exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))
  have hc : Continuous mainTerm := by unfold mainTerm; fun_prop
  apply (hc.continuousAt.tendsto.comp b).congr'
  filter_upwards [m.eventually (eventually_ge_atTop r)] with i hi
  have hp : p i ≤ (i+1)^2 := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    refine (Nat.floor_le (show 0 ≤ r*((i:ℝ)+1) by positivity)).trans ?_
    rw [sq]
    gcongr
  have hs : ((range ((i+1)^2)).filter (fun j => point i (j+1) ≤ r)) = range (p i) := by
    ext j
    simp only [mem_filter,mem_range,point,div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)]
    rw [← Nat.le_floor_iff (by positivity)]
    change (j < (i+1)^2 ∧ j+1 ≤ p i) ↔ j < p i
    omega
  change mainTerm (point i (p i)) =
    ∑ j ∈ (range ((i+1)^2)).filter (fun j => point i (j+1) ≤ r),
      (mainTerm (point i (j+1)) - mainTerm (point i j))
  rw [hs, sum_range_sub (fun j => mainTerm (point i j))]
  simp [mainTerm,point]

lemma point_tail {x y r : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hr : 0 < r) (hy : r < y) :
    (mainTerm y - mainTerm x) / y^4 ≤ 4/(r+x) - 4/(r+y) := by
  have hy' := hr.trans hy
  calc
    _ ≤ (y-x) / y^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have le : mainTerm y - mainTerm x ≤ (y-x)*y^2 := by
        unfold mainTerm
        rw [← sub_div,div_le_iff₀ (by positivity)]
        calc
          y^3 - x^3 = (y-x)*(x^2+x*y+y^2) := by ring
          _ ≤ (y-x)*(3*y^2) := by
            apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
            nlinarith
          _ ≤ _ := by
            nlinarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le
              (show 0 ≤ (y-x)*y^2 from mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)),
              mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]
      nlinarith only [mul_le_mul_of_nonneg_right le (sq_nonneg y)]
    _ ≤ _ := by
      have hh : (r+x)*(r+y) ≤ (2*y)*(2*y) := by gcongr <;> linarith
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

lemma grid_tight : grid.tight := by
  intro ε hε
  let r := 4/ε
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,Eventually.of_forall fun i => ?_⟩
  let f := fun j => 4/(r+point i j)
  have mono (j : ℕ) : 0 ≤ f j - f (j+1) := by
    obtain ⟨l,u⟩ := point_step i j
    unfold f
    rw [sub_nonneg]
    gcongr
  calc
    grid.tail r i ≤ ∑ j ∈ (range (grid.n i)).filter (fun j => r < grid.x i j),
        (f j - f (j+1)) := by
      apply sum_le_sum
      intro j hj
      exact point_tail (point_step i j).1 (point_step i j).2.le hr (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range (grid.n i), (f j - f (j+1)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => mono j)
    _ = f 0 - f (grid.n i) := sum_range_sub' f _
    _ ≤ f 0 := sub_le_self _ (by have := (point_step i (grid.n i)).1; unfold f; positivity)
    _ = ε := by simp [f,r,point]

lemma reference : grid.transform := transform_of_law grid_law grid_tight

/-! Equality in the limit is tested on functions, without a uniform
bound on total mass. -/

def gap (D F : ArrayLaw) (f : ℝ → ℝ) (i : ℕ) := D.apply f i - F.apply f i

def Match (D F : ArrayLaw) (f : ℝ → ℝ) := Tendsto (gap D F f) atTop (𝓝 0)

variable {f g : ℝ → ℝ}

lemma gap_sub (D F : ArrayLaw) (f g : ℝ → ℝ) (i : ℕ) :
    gap D F (fun x => f x - g x) i = gap D F f i - gap D F g i := by
  simp only [gap, ArrayLaw.apply,mul_sub,sum_sub_distrib]
  ring

lemma gap_add (D F : ArrayLaw) (f g : ℝ → ℝ) (i : ℕ) :
    gap D F (fun x => f x + g x) i = gap D F f i + gap D F g i := by
  simp only [gap, ArrayLaw.apply,mul_add,sum_add_distrib]
  ring

lemma gap_mul (D F : ArrayLaw) (f : ℝ → ℝ) (c : ℝ) (i : ℕ) :
    gap D F (fun x => c * f x) i = c * gap D F f i := by
  unfold gap ArrayLaw.apply
  rw [mul_sub,mul_sum,mul_sum]
  simp only [mul_left_comm c]

lemma Match.add (hf : Match D F f) (hg : Match D F g) :
    Match D F (fun x => f x + g x) := by
  unfold Match
  rw [show gap D F (fun x => f x + g x) =
    (fun i => gap D F f i + gap D F g i) from funext (gap_add D F f g)]
  simpa only [zero_add] using Tendsto.add hf hg

lemma Match.sub (hf : Match D F f) (hg : Match D F g) :
    Match D F (fun x => f x - g x) := by
  unfold Match
  rw [show gap D F (fun x => f x - g x) =
    (fun i => gap D F f i - gap D F g i) from funext (gap_sub D F f g)]
  simpa only [sub_zero] using Tendsto.sub hf hg

lemma Match.smul (hf : Match D F f) (c : ℝ) :
    Match D F (fun x => c * f x) := by
  unfold Match
  rw [show gap D F (fun x => c * f x) =
    (fun i => c * gap D F f i) from funext (gap_mul D F f c)]
  simpa only [mul_zero] using Tendsto.const_mul c hf

lemma Match.of_eq (hf : Match D F f) (h : ∀ x : ℝ, f x = g x) : Match D F g :=
  funext h ▸ hf

lemma matchK (h : D.transform) (k : F.transform) (ha : 0 < a) : Match D F (K a) := by
  unfold Match gap
  simpa only [sub_self] using (h a ha).sub (k a ha)

/-! Centered second differences in squared scale. -/

def J (z a x : ℝ) : ℝ := -Real.log (1 - z^2 * U a x ^ 2)

variable {z : ℝ}

lemma log_estimate {t : ℝ} (h : t ≤ 1/2) :
    t ≤ -Real.log (1-t) ∧ -Real.log (1-t) ≤ t + 2*t^2 := by
  have hp : 0 < 1-t := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos hp]
  · have h' : (1-t)⁻¹ ≤ 1 + t + 2*t^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
    linarith [Real.one_sub_inv_le_log_of_pos hp]

lemma J_bounds (ha : 0 < a) (hz : 0 < z) (hu : z ≤ 1/2) (x : ℝ) :
    0 ≤ J z a x ∧ J z a x ≤ 32*K a x ∧
      |U a x ^ 2 - z⁻¹ ^ 2 * J z a x| ≤ 64*z^2 * K a x := by
  have hx := unit_bounds ha x
  have h1 : U a x ^ 2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have h2 : z^2 * U a x ^ 2 ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg z)]
  have h3 := log_estimate h2
  have h0 := (sizeK ha x).1
  unfold J
  refine ⟨le_trans (by positivity) h3.1,?_,?_⟩
  · have h4 : 2*z^2 ≤ 1 := by nlinarith
    nlinarith only [h0, h3.2, mul_le_mul_of_nonneg_left h2 (show 0 ≤ z^2 * U a x ^ 2 by positivity),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg (U a x))]
  · have e : (z^2*U a x^2)^2 ≤ z^4*(32*K a x) := by
      calc
        _ = z^4 * (U a x^2 * U a x^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (sq_nonneg _) h1).trans h0) (by positivity)
    rw [abs_le, inv_pow, inv_mul_eq_div]
    constructor
    · rw [le_sub_comm,div_le_iff₀ (by positivity)]
      linarith only [h3.2, e]
    · have h5 : U a x^2 ≤ -Real.log (1-z^2*U a x^2) / z^2 := by
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact h3.1
      exact (sub_nonpos.mpr h5).trans (mul_nonneg (by positivity) (K_nonneg ha _))

lemma J_split (ha : 0 < a) (hz : 0 < z) (hu : z ≤ 1/2) (x : ℝ) :
    J z a x = 2 * Real.log (x^2+a^2) -
      Real.log (x^2+(a*Real.sqrt (1+z))^2) - Real.log (x^2+(a*Real.sqrt (1-z))^2) := by
  have hm : 0 < 1-z := by linarith
  have e : 1 - z^2 * U a x^2 =
      ((x^2+(a*Real.sqrt (1+z))^2)*(x^2+(a*Real.sqrt (1-z))^2))/(x^2+a^2)^2 := by
    unfold U
    rw [mul_pow a, mul_pow a,Real.sq_sqrt hm.le,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  unfold J
  rw [e, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

lemma residual_match (h : D.transform) (k : F.transform)
    (ha : 0 < a) (hz : 0 < z) (hu : z ≤ 1/2) :
    Match D F (fun x => J z (4*a) x - (5 * J z (2*a) x - 4 * J z a x)) := by
  have hm : 0 < 1-z := by linarith
  have hp := matchK h k (show 0 < a * Real.sqrt (1+z) by positivity)
  have hq := matchK h k (show 0 < a * Real.sqrt (1-z) by positivity)
  refine (((hp.add hq).sub ((matchK h k ha).smul 2)).smul 2).of_eq ?_
  intro x
  rw [J_split (by positivity) hz hu, J_split (by positivity) hz hu, J_split ha hz hu]
  unfold K
  ring_nf

lemma sum_bounds (h : D.transform) (ha : 0 < a) (c : ℝ)
    (hb : ∀ x : ℝ, |f x| ≤ c * K a x) (hc : 0 ≤ c) :
    ∀ᶠ i in atTop, |D.apply f i| ≤ c * a^3 := by
  filter_upwards [(h a ha).eventually_lt_const (show 7/18*a^3 < a^3 by
    linarith [show 0 < a^3 by positivity])] with i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi.le hc)
  unfold ArrayLaw.apply
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hw := (D.pos i j (mem_range.mp hj)).2
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hb _) hw

lemma gap_bounds (h : D.transform) (k : F.transform) (ha : 0 < a) (c : ℝ)
    (hb : ∀ x : ℝ, |f x| ≤ c * K a x) (hc : 0 ≤ c) :
    ∀ᶠ i in atTop, |gap D F f i| ≤ 2*c*a^3 := by
  filter_upwards [sum_bounds h ha c hb hc,sum_bounds k ha c hb hc] with i hi hj
  unfold gap
  linarith only [abs_sub (D.apply f i) (F.apply f i), hi, hj]

lemma invert (h : D.transform) (k : F.transform) (hz : 0 < z) (hu : z ≤ 1/2) :
    ∀ a : ℝ, 0 < a → Match D F (J z a) := by
  have b (m : ℕ) (a : ℝ) (ha : 0 < a) :
      ∀ᶠ i in atTop, |gap D F (J z a) i| ≤ 64 * (3/4:ℝ)^m * a^3 := by
    induction m generalizing a with
    | zero =>
      have bb (x : ℝ) : |J z a x| ≤ 32 * K a x := by
        obtain ⟨hn,hl,_⟩ := J_bounds ha hz hu x
        rwa [abs_of_nonneg hn]
      simpa only [pow_zero, mul_one, show (2:ℝ)*32=64 by norm_num] using
        gap_bounds h k ha 32 bb (by norm_num)
    | succ m ih =>
      have hc := residual_match h k (show 0 < a/4 by positivity) hz hu
      rw [show 4*(a/4) = a by ring, show 2*(a/4) = a/2 by ring] at hc
      have ep : 0 < 4*(3/4:ℝ)^m*a^3 := by positivity
      filter_upwards [ih (a/2) (by positivity),ih (a/4) (by positivity),
        Metric.tendsto_nhds.mp hc _ ep] with i h1 h2 h3
      rw [Real.dist_eq,sub_zero,gap_sub, gap_sub,gap_mul,gap_mul,abs_lt] at h3
      rw [abs_le] at h1 h2 ⊢
      rw [pow_succ]
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  intro a ha
  have hh : Tendsto (fun m : ℕ => 64 * (3/4:ℝ)^m * a^3) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 64).mul_const (a^3)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (hh.eventually_lt_const hε).exists
  filter_upwards [b m a ha] with i hi
  rw [Real.dist_eq, sub_zero]
  exact hi.trans_lt hm

lemma close_match (h : D.transform) (k : F.transform) (ha : 0 < a)
    (hc : ∀ e : ℝ, 0 < e → ∃ g : ℝ → ℝ, Match D F g ∧
      ∀ x, |f x - g x| ≤ e * K a x) :
    Match D F f := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / 4 / a^3
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨g,hg,hb⟩ := hc e ep
  filter_upwards [gap_bounds h k ha e (f := fun x => f x - g x) hb ep.le,
    Metric.tendsto_nhds.mp hg (ε/2) (by positivity)] with i h1 h2
  rw [gap_sub, abs_le] at h1
  rw [Real.dist_eq, sub_zero, abs_lt] at h2 ⊢
  have e4 : e * a^3 = ε/4 := div_mul_cancel₀ _ (by positivity)
  constructor <;> linarith only [e4,h1.1,h1.2,h2.1,h2.2]

lemma unit_match (h : D.transform) (k : F.transform) (ha : 0 < a) :
    Match D F (fun x => U a x ^ 2) := by
  apply close_match h k ha
  intro e he
  let z := min (e/64) (1/2)
  have hpos : 0 < z := by unfold z; positivity
  have hu : z ≤ 1/2 := min_le_right _ _
  have he' : 64*z^2 ≤ e := by nlinarith [show z ≤ e/64 from min_le_left _ _]
  refine ⟨_,(invert h k hpos hu a ha).smul (z⁻¹^2),fun x => ?_⟩
  exact (J_bounds ha hpos hu x).2.2.trans
    (mul_le_mul_of_nonneg_right he' (K_nonneg ha x))

def coord (x : ℝ) := U 1 x

lemma coord_bounds (x : ℝ) : coord x ∈ Set.Icc (0:ℝ) 1 := unit_bounds one_pos x

lemma coord_pos (x : ℝ) : 0 < coord x := by unfold coord U; positivity

def Tests (D F : ArrayLaw) (f : ℝ → ℝ) :=
  Match D F (fun x => coord x ^ 2 * f (coord x))

lemma Tests.add (hf : Tests D F f) (hg : Tests D F g) :
    Tests D F (fun t => f t + g t) := by
  unfold Tests at *
  exact (hf.add hg).of_eq fun _ => (mul_add _ _ _).symm

lemma Tests.sub (hf : Tests D F f) (hg : Tests D F g) :
    Tests D F (fun t => f t - g t) := by
  unfold Tests at *
  exact (hf.sub hg).of_eq fun _ => (mul_sub _ _ _).symm

lemma Tests.smul (hf : Tests D F f) (c : ℝ) :
    Tests D F (fun t => c * f t) := by
  unfold Tests at *
  exact (hf.smul c).of_eq fun _ => mul_left_comm _ _ _

lemma Tests.of_eq (hf : Tests D F f) (h : ∀ t ∈ Set.Icc (0:ℝ) 1, f t = g t) :
    Tests D F g := by
  unfold Tests at *
  refine hf.of_eq (fun x => ?_)
  rw [h _ (coord_bounds x)]

lemma tests_approx (h : D.transform) (k : F.transform)
    (he : ∀ e : ℝ, 0 < e → ∃ g : ℝ → ℝ, Tests D F g ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, |f t - g t| ≤ e) :
    Tests D F f := by
  apply close_match h k one_pos
  intro ε hε
  obtain ⟨g,hg,hb⟩ := he (ε/32) (by positivity)
  refine ⟨_, hg, fun x => ?_⟩
  rw [← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (32 * K 1 x) * (ε/32) := by
      exact mul_le_mul (sizeK one_pos x).1 (hb _ (coord_bounds x))
        (abs_nonneg _) (mul_nonneg (by norm_num) (K_nonneg one_pos x))
    _ = _ := by ring

/-! A difference quotient that recovers every monomial with a uniform
error and uses only positive increments in the scale. -/
def q (n : ℕ) (b t : ℝ) : ℝ :=
  ((n:ℝ) + 1 + n*b*t) * t^n / (1+b*t)^2

lemma q_step {t b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (n : ℕ) :
    ((n:ℝ)+1)*t^n - q n b t = b * q (n+1) b t := by
  have : 0 ≤ t := ht.1
  unfold q
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma q_bound {t b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (n : ℕ) :
    0 ≤ q n b t ∧ q n b t ≤ (n:ℝ)+1 := by
  have hh : ∀ m, 0 ≤ q m b t := by
    intro m
    have := ht.1
    unfold q
    positivity
  have hl := q_step ht hb n
  have hp := pow_le_one₀ ht.1 ht.2 (n := n)
  exact ⟨hh n, by linarith only [hl, mul_nonneg hb.le (hh (n+1)),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ (n:ℝ)+1 by positivity)]⟩

lemma q_zero (h : D.transform) (k : F.transform) {b : ℝ} (hb : 0 < b) :
    Tests D F (q 0 b) := by
  have ha : 0 < Real.sqrt (1+b) := by positivity
  unfold Tests
  refine ((unit_match h k ha).smul ((1+b)⁻¹^2)).of_eq (fun x => ?_)
  unfold q coord U
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

lemma monomial (h : D.transform) (k : F.transform) (n : ℕ) :
    Tests D F (fun t => t^n) := by
  have close (l : ℕ) (H : ∀ b : ℝ, 0 < b → Tests D F (q l b)) :
      Tests D F (fun t => ((l:ℝ)+1)*t^l) := by
    apply tests_approx h k
    intro ε hε
    let b := ε/((↑(l+1 : ℕ):ℝ)+1)
    have hb : 0 < b := by unfold b; positivity
    refine ⟨_,H b hb,fun t ht => ?_⟩
    obtain ⟨h0,h1⟩ := q_bound ht hb (l+1)
    rw [q_step ht hb, abs_of_nonneg (mul_nonneg hb.le h0)]
    exact (mul_le_mul_of_nonneg_left h1 hb.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have all_q (m : ℕ) : ∀ b : ℝ, 0 < b → Tests D F (q m b) := by
    induction m with
    | zero => exact fun _ hb => q_zero h k hb
    | succ m ih =>
      intro b hb
      refine (((close m ih).sub (ih b hb)).smul b⁻¹).of_eq ?_
      intro t ht
      rw [q_step ht hb, inv_mul_cancel_left₀ hb.ne']
  exact ((close n (all_q n)).smul ((n:ℝ)+1)⁻¹).of_eq
    fun t _ => inv_mul_cancel_left₀ (by positivity) _

lemma test_continuous (h : D.transform) (k : F.transform)
    (hf : ContinuousOn f (Set.Icc 0 1)) : Tests D F f := by
  apply tests_approx h k
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf ε hε
  refine ⟨fun t => p.eval t,?_,fun t ht => by rw [abs_sub_comm]; exact (hp t ht).le⟩
  clear hp
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    exact (hp.add hr).of_eq fun t _ => (Polynomial.eval_add (x := t)).symm
  | monomial n c =>
    exact ((monomial h k n).smul c).of_eq fun t _ => by rw [Polynomial.eval_monomial]

/-! Transfer counts across a small buffer at the endpoint. -/

lemma coord_lt {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) : coord s < coord r := by
  unfold coord U
  rw [one_pow]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

def ramp (r s t : ℝ) :=
  min 1 (max 0 ((t - coord s) / (coord r - coord s))) / (max (coord s) t)^2

def cutoff (r s x : ℝ) := coord x^2 * ramp r s (coord x)

lemma bounds_cut {r s : ℝ} (hr : 0 < r) (hs : r < s) {x : ℝ} (hx : 0 < x) :
    (if x ≤ r then (1:ℝ) else 0) ≤ cutoff r s x ∧
    cutoff r s x ≤ (if x ≤ s then 1 else 0) := by
  have hp : 0 < coord r - coord s := sub_pos.mpr (coord_lt hr.le hs)
  by_cases h : x ≤ r
  · have ht : coord r ≤ coord x := by
      rcases h.eq_or_lt with e|e
      · exact e ▸ le_rfl
      · exact (coord_lt hx.le e).le
    have ht' : coord s ≤ coord x := (coord_lt hr.le hs).le.trans ht
    have ha : 1 ≤ (coord x - coord s) / (coord r - coord s) :=
      (one_le_div hp).2 (by linarith)
    have hb := ha.trans (le_max_right (0:ℝ) _)
    rw [ite_eq_left h, ite_eq_left (h.trans hs.le)]
    unfold cutoff ramp
    rw [min_eq_left hb, max_eq_right ht', mul_one_div, div_self (pow_ne_zero 2 (coord_pos x).ne')]
    exact ⟨le_rfl,le_rfl⟩
  rw [ite_eq_right h]
  by_cases h' : x ≤ s
  · rw [ite_eq_left h']
    have hp' : 0 < (max (coord s) (coord x))^2 :=
      pow_pos ((coord_pos s).trans_le (le_max_left _ _)) 2
    unfold cutoff ramp
    constructor
    · exact mul_nonneg (sq_nonneg _) (div_nonneg (le_min zero_le_one (le_max_left _ _)) hp'.le)
    · rw [← mul_div_assoc, div_le_one hp']
      refine (mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)).trans ?_
      exact pow_le_pow_left₀ (coord_pos _).le (le_max_right _ _) _
  · have hv := coord_lt (hr.trans hs).le (lt_of_not_ge h')
    have h0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.le) hp.le
    simp [h', cutoff, ramp, max_eq_left h0]

lemma compare_dist (h : D.transform) (k : F.transform)
    {r s ε : ℝ} (hr : 0 < r) (hs : r < s) (he : 0 < ε) :
    ∀ᶠ i in atTop, D.dist r i < F.dist s i + ε := by
  have hc : Continuous (ramp r s) := by
    unfold ramp
    have hp := coord_pos s
    fun_prop (disch := intros; positivity)
  have h0 : Match D F (cutoff r s) := test_continuous h k hc.continuousOn
  filter_upwards [Tendsto.eventually_lt_const he h0] with i hi
  apply sub_lt_iff_lt_add'.mp
  unfold gap at hi
  refine lt_of_le_of_lt (sub_le_sub ?_ ?_) hi
  · unfold ArrayLaw.dist ArrayLaw.apply
    rw [sum_filter]
    apply sum_le_sum
    intro j hj
    obtain ⟨hx,hw⟩ := D.pos i j (mem_range.mp hj)
    simpa [mul_ite] using mul_le_mul_of_nonneg_left (bounds_cut hr hs hx).1 hw
  · unfold ArrayLaw.dist ArrayLaw.apply
    rw [sum_filter]
    apply sum_le_sum
    intro j hj
    obtain ⟨hx,hw⟩ := F.pos i j (mem_range.mp hj)
    simpa [mul_ite] using mul_le_mul_of_nonneg_left (bounds_cut hr hs hx).2 hw

theorem law_of_transform (h : D.transform) : D.law := by
  intro r hr
  have hc : ContinuousAt mainTerm r := (first_deriv r).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hl : Tendsto mainTerm (𝓝[<] r) (𝓝 (mainTerm r)) := hc.continuousWithinAt
    obtain ⟨t,ht,htr,hbt⟩ := ((hl.eventually_const_lt hb).and
      (eventually_mem_nhdsWithin.and
        (show ∀ᶠ x in 𝓝[<] r, (0:ℝ) < x from
          (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨d,hd,hd'⟩ := exists_between ht
    filter_upwards [(grid_law t hbt).eventually_const_lt hd',
      compare_dist reference h hbt htr (sub_pos.mpr hd)] with i h1 h2
    linarith
  · intro b hb
    have hl : Tendsto mainTerm (𝓝[>] r) (𝓝 (mainTerm r)) := hc.continuousWithinAt
    obtain ⟨t,ht,htr⟩ := ((hl.eventually_lt_const hb).and
      (show ∀ᶠ x in 𝓝[>] r, r < x from eventually_mem_nhdsWithin)).exists
    obtain ⟨d,hd,hd'⟩ := exists_between ht
    filter_upwards [(grid_law t (hr.trans htr)).eventually_lt_const hd,
      compare_dist h reference hr htr (sub_pos.mpr hd')] with i h1 h2
    linarith

theorem criterion (D : ArrayLaw) : D.transform ↔ D.law ∧ D.tight :=
  ⟨fun h => ⟨law_of_transform h,tight_of_transform h⟩,
    fun h => transform_of_law h.1 h.2⟩

end GapDilation
end

theorem Conjectures.TriangleLogSaving.Gt04 : (open scoped Classical in
let K := fun x : ℝ => Real.log ((x^2+4)^5/((x^2+1)^4*(x^2+16)))/2
∀ n : ℕ → ℕ, ∀ x w : ℕ → ℕ → ℝ,
 (∀ i : ℕ, ∀ j < n i, 0 < x i j ∧ 0 ≤ w i j) →
 ((∀ a : ℝ, 0 < a → Filter.Tendsto
    (fun i => ∑ j ∈ Finset.range (n i), w i j*K (x i j/a)) Filter.atTop (nhds (7/18*a^3))) ↔
  (∀ r : ℝ, 0 < r → Filter.Tendsto
    (fun i => ∑ j ∈ (Finset.range (n i)).filter (fun j => x i j ≤ r), w i j)
    Filter.atTop (nhds (r^3/(36*Real.pi)))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
    (∑ j ∈ (Finset.range (n i)).filter (fun j => R < x i j), w i j/(x i j)^4) ≤ ε))) := by
  intro ker n x w h
  let D : GapDilation.ArrayLaw := ⟨n,x,w,h⟩
  have eq : (∀ a : ℝ, 0 < a → Filter.Tendsto
      (fun i => ∑ j ∈ Finset.range (n i), w i j * ker (x i j/a)) Filter.atTop
      (nhds (7/18*a^3))) ↔ D.transform := by
    unfold GapDilation.ArrayLaw.transform
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    have he (i : ℕ) :
        (∑ j ∈ Finset.range (n i), w i j * ker (x i j/a)) = D.apply (GapDilation.K a) i := by
      unfold GapDilation.ArrayLaw.apply
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (w i j * ·) (GapDilation.evalKernel ha (x i j))
    simp_rw [he]
  rw [eq, GapDilation.criterion]
  exact and_congr Iff.rfl (forall_congr' (fun _ => forall_congr' (fun _ =>
    exists_congr (fun _ => and_congr Iff.rfl Filter.eventually_atTop))))
