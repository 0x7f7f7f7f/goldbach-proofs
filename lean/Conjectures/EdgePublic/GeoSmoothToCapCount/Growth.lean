import Conjectures.EdgePublic.GeoSmoothToCapCount.Scales

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


def expo (p : ℝ) : ℝ := if 0 < p then 0 else 1 / 4 - p
def degree (p : ℝ) : ℝ := 2*(p+expo p)

lemma expo_nn (p : ℝ) : 0 ≤ expo p := by unfold expo;split_ifs <;> linarith
lemma deg_nn (p : ℝ) : 0 ≤ degree p := by unfold degree expo;split_ifs <;> linarith
lemma deg_lt (hd : 2 ≤ d) (hp : 2*p < d) : degree p < d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold degree expo
  split_ifs <;> linarith

lemma negBound (hl : -1 < p) (hp : p < 0) (hb : 0 < B)
    (x y : S d) (hr : 0 ≤ r) (h : r ≤ 2*B + dist x y) :
    r^(-(2*p)) ≤ 10 * radiusU p B * W (-(expo p)) B x y := by
  have h1 : r / B ≤ 2 + dist x y / B := by
    rw [div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne']
    exact h
  have h2 : 0 ≤ r / B := by positivity
  have he : (r / B)^2 ≤ 10 * bracket (dist x y / B) := by
    unfold bracket
    nlinarith [pow_le_pow_left₀ h2 h1 2,sq_nonneg (dist x y / B-1)]
  have h3 := Real.rpow_le_rpow (sq_nonneg _) he (neg_nonneg.mpr hp.le)
  rw [← Real.rpow_natCast_mul h2,Real.mul_rpow (by norm_num) (bracket_pos _).le,
    Nat.cast_ofNat,mul_neg,Real.div_rpow hr hb.le,div_le_iff₀ (Real.rpow_pos_of_pos hb _)] at h3
  have h4 : (10:ℝ)^(-p) ≤ 10 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
      (show -p ≤ 1 by linarith)
  have h5 := Real.rpow_le_rpow_of_exponent_le (bracket_ge (dist x y / B))
    (show -p ≤ expo p by unfold expo;rw [ite_eq_right (not_lt.mpr hp.le)];linarith)
  unfold radiusU W weightR
  rw [neg_neg,mul_right_comm]
  exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul h4 h5
    (Real.rpow_pos_of_pos (bracket_pos _) _).le (by norm_num)) (by positivity))

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


def drift (p B : ℝ) (x y : S d) := 10 * radiusU p B * W (-(expo p)) B x y
lemma driftPos (p : ℝ) (hb : 0 < B) (x y : S d) : 0 < drift p B x y :=
  mul_pos (mul_pos (by norm_num) (radPos p hb)) (Wpos _ _ _ _)

lemma logBound (hb : 0 < B) (x y : S d) (ha : 0 < a) (hb' : B ≤ b) (h : a ≤ b + dist x y) :
    Real.log a - Real.log b ≤ drift 0 B x y := by
  have h1 := hb.trans_le hb'
  have h3 : a / b ≤ 1 + dist x y / B := by
    apply (div_le_div_of_nonneg_right h h1.le).trans
    rw [add_div,div_self h1.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left dist_nonneg hb hb') _
  have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos ha h1))
  rw [Real.log_sqrt (div_pos ha h1).le,Real.log_div ha.ne' h1.ne'] at h4
  let w := bracket (dist x y / B)
  have hw : 0 < w := bracket_pos _
  have h5 : a / b ≤ 2 * Real.sqrt w := by
    have h6 : dist x y / B ≤ Real.sqrt w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have h7 : 1 ≤ Real.sqrt w := Real.le_sqrt_of_sq_le (by rw [one_pow];exact bracket_ge _)
    linarith
  have h8 := Real.sqrt_le_sqrt h5
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h8
  have he : W (-(expo 0)) B x y = Real.sqrt (Real.sqrt w) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hw.le]
    unfold W weightR expo
    rw [neg_neg,ite_eq_right (lt_irrefl _),sub_zero,show (1:ℝ) / 4 = 1 / 2 * (1 / 2) by norm_num]
  rw [drift,he,radiusU,mul_zero,neg_zero,Real.rpow_zero]
  nlinarith [Real.sqrt_nonneg (Real.sqrt w),Real.sqrt_le_iff.mpr
    (show (0:ℝ) ≤ 2 ∧ (2:ℝ) ≤ 2^2 by norm_num)]

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]

lemma slowMove (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (w z : S d) :
    anchor x p B w ≤ anchor x p B z + drift p B w z := by
  by_cases hp : p < 0
  · have hh := rowBelow ho (nearPt x w) (x (nearPt x z)) (fun hh => by linarith)
    rw [rowNeg hp] at hh
    have h := negBound hl hp hb w z (dist_nonneg (x:=x (nearPt x z)) (y:=x (nearPt x w))) (by
      have ha := dist_triangle (x (nearPt x z)) z w
      rw [dist_comm (x (nearPt x z)) z,dist_comm z w] at ha
      linarith [dist_triangle (x (nearPt x z)) w (x (nearPt x w)),near_bound hc w,near_bound hc z])
    simp only [CapScale.K,show ¬0 < 2*p by linarith,show 2*p ≠ 0 by linarith,ite_false] at hh
    rw [anchorLow hp,anchorLow hp]
    unfold drift
    linarith
  have hh := anchorHigh (not_lt.mp hp) B z (x:=x) (tagPt x p B w)
  unfold anchor at *
  by_cases h0 : p = 0
  · subst p
    let i := tagPt x 0 B w
    have hs := logBound hb w z (show 0 < B+dist z (x i) by positivity)
      (le_add_of_nonneg_right (dist_nonneg (x:=w) (y:=x i))) (by
        rw [dist_comm w z];linarith [dist_triangle z w (x i)])
    dsimp [i] at hs
    simp only [penalty,ite_true] at hh ⊢
    linarith
  simp only [penalty,h0,ite_false] at hh ⊢
  linarith [driftPos p hb w z]

lemma slowField (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (w z y : S d) :
    |fieldF x p B w y| ≤ |fieldF x p B z y| + drift p B z w := by
  have h := slowMove hl ho hb hc w z
  unfold drift at *
  rw [Wcomm _ _ w z] at h
  have h' := slowMove hl ho hb hc z w
  unfold drift at h'
  unfold fieldF
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Utotal p x y - anchor x p B z),
    neg_le_abs (Utotal p x y - anchor x p B z)]


lemma slowFar (h : Params d p (growth p) m 2) (ho : Opt (2*p) x)
    (hs : Stage x p m η B) (hm : 10 ≤ η * countB d N B) (z v : S d) :
    weightedMass m B (fieldF x p B z) v ≤
      (1+moment d m) * B^d * levelB d N p η B * W (-(expo p)) B v z := by
  have hh := fieldInt h.hd h.hi x B
  have hb := hs.pos
  have h1 := (mass_mono (hh z) (hh v) (slowField h.lo ho hb hs.cover z v) m B v)
  have h2 : 10 * radiusU p B ≤ levelB d N p η B :=
    mul_le_mul_of_nonneg_right hm (radPos p hb).le
  have hv : 0 ≤ levelB d N p η B := by linarith [radPos p hb]
  have h3 := mul_le_mul (Wupper h.hd (show (d:ℝ)<2*m by linarith [h.wide,h.hd']) hb v)
    (mul_le_mul_of_nonneg_right h2 (Wpos (-(expo p)) B v z).le)
    (driftPos p hb v z).le (mul_pos (moment_pos h.hd _) (pow_pos hb d)).le
  apply h1.trans
  apply (add_le_add (hs.mass v) h3).trans
  linarith only [mul_le_mul_of_nonneg_left (Wge (t:=B) (expo_nn p) v z)
    (mul_nonneg hv (pow_pos hb d).le)]

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


lemma Wlarger (ha : 0 ≤ a) (hb : 0 < B) (ht : B ≤ t) (x y : S d) :
    W a B x y ≤ W a t x y := by
  have h := hb.trans_le ht
  simpa only [div_mul_cancel₀ _ h.ne'] using
    Wscale h ha (div_pos hb h) ((div_le_one h).mpr ht) x y

lemma Wmix (hd : 2 ≤ d) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hb : 0 < B) (hu : B ≤ 2) (ht : B ≤ t) (x y : S d) :
    overlap d a m * B^d * W a t y x ≤ ∫ v, W a t v x * W m B y v ∂sigma d := by
  have hp : 0 < (2:ℝ)^a := by positivity
  have hh := mul_le_mul_of_nonneg_right (Wlow hd (add_nonneg ha hm) hb hu y) (Wpos a t y x).le
  apply le_of_mul_le_mul_left _ hp
  unfold overlap
  rw [show (2:ℝ)^a * (lowMoment d (a+m) / (2:ℝ)^a * B^d * W a t y x) =
      lowMoment d (a+m) * B^d * W a t y x by field_simp]
  apply hh.trans
  rw [← integral_mul_const, ← integral_const_mul]
  have hc := (frozeRight (Wcont a t) x).mul (frozeRight (Wcont m B) y)
  simp_rw [Wcomm m B y]
  apply integral_mono ((Wint _ _ _ _).mul_const _) ((cont_int hc).const_mul _)
  intro v
  dsimp only [Pi.mul_apply]
  rw [← Wmul]
  have he := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Wlarger ha hb ht v y) (Wpos a t y x).le).trans
      (Wtriangle ha (hb.trans_le ht) v y x)) (Wpos m B v y).le
  linarith only [he]
lemma WmixF (a m t B : ℝ) (x : S d) {f : S d → ℝ} (hf : Integrable f (sigma d)) :
    (∫ y, (∫ v, W a t v x * W m B y v ∂sigma d) * f y ∂sigma d) =
      ∫ v, W a t v x * (∫ y, W m B y v * f y ∂sigma d) ∂sigma d := by
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  apply integral_integral_swap
  have hc : Continuous (fun q : S d × S d => W a t q.2 x * W m B q.1 q.2) :=
    ((frozeRight (Wcont a t) x).comp continuous_snd).mul (Wcont m B)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hf.comp_fst (ν:=sigma d)
  simp_rw [← mul_assoc]
  exact hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun q => hC q (Set.mem_univ _))
lemma WmixI (a m t B : ℝ) (x : S d) {f : S d → ℝ} (hf : Integrable f (sigma d)) :
    Integrable (fun y => (∫ v, W a t v x * W m B y v ∂sigma d) * f y) (sigma d) := by
  have hc : Continuous (fun q : S d × S d => W a t q.2 x * W m B q.1 q.2) :=
    ((frozeRight (Wcont a t) x).comp continuous_snd).mul (Wcont m B)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hf.comp_fst (ν:=sigma d)
  simp_rw [← integral_mul_const]
  exact (hi.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun q => hC q (Set.mem_univ _))).integral_prod_left

lemma massMix (hd : 2 ≤ d) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hb : 0 < B) (hu : B ≤ 2) (ht : B ≤ t) {f : S d → ℝ} (hf : Integrable f (sigma d)) (x : S d) :
    overlap d a m * B^d * weightedMass a t f x ≤
      ∫ v, W a t v x * weightedMass m B f v ∂sigma d := by
  unfold weightedMass
  rw [← WmixF a m t B x hf.abs, ← integral_const_mul]
  apply integral_mono ((continuousTimes (frozeRight (Wcont a t) x) hf.abs).const_mul _) (WmixI _ _ _ _ _ hf.abs)
  intro y
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Wmix hd ha hm hb hu ht x y) (abs_nonneg _)


end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


lemma rescale (hq : 0 ≤ q) (hb : 0 < B) (ht : B ≤ t) (x y : S d) :
    W (-q) B x y ≤ (t / B)^(2*q) * W (-q) t x y := by
  have ht' := hb.trans_le ht
  unfold W weightR
  rw [neg_neg,Real.rpow_mul (by positivity),Real.rpow_two,← Real.mul_rpow (sq_nonneg _) (bracket_pos _).le]
  apply Real.rpow_le_rpow (bracket_pos _).le _ hq
  unfold bracket
  rw [mul_add,mul_one,← mul_pow,show t / B * (dist x y / t) = dist x y / B by field_simp]
  exact add_le_add_left (one_le_pow₀ ((one_le_div hb).mpr ht)) _

lemma upMass (h : Params d p (growth p) m 2) (ho : Opt (2*p) x)
    (hs : Stage x p m η B) (hm : 10 ≤ η * countB d N B) (ht : B ≤ t)
    (ha : (d:ℝ) < 2*(a-expo p)) (z : S d) :
    weightedMass a t (fieldF x p B z) z ≤
    extendC d a m (expo p) * levelB d N p η B * t^d * (t / B)^(2*expo p) := by
  have hb := hs.pos
  have ht' := hb.trans_le ht
  have ha' : 0 ≤ a := by linarith [expo_nn p,h.hd']
  have hv : 0 ≤ levelB d N p η B := mul_nonneg (le_trans (by norm_num) hm) (radPos p hb).le
  let K := (1+moment d m) * B^d * levelB d N p η B
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (add_pos one_pos (moment_pos h.hd _)).le
    (pow_pos hb _).le) hv
  have he : 0 < (t / B)^(2*expo p) := by positivity
  have hx := overlap_pos h.hd a m
  apply le_of_mul_le_mul_left _ (mul_pos hx (pow_pos hb d))
  apply (massMix h.hd ha' h.hm hb hs.small ht (fieldInt h.hd h.hi x B z) z).trans
  calc
    _ ≤ ∫ v, (K*(t / B)^(2*expo p)) * W (a-expo p) t v z ∂sigma d := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun v =>
        mul_nonneg (Wpos _ _ _ _).le (weightedNN _ _ _ _)) ((Wint _ _ _ _).const_mul _)
      refine Eventually.of_forall fun v => ?_
      have hh := (slowFar h ho hs hm z v).trans
        (mul_le_mul_of_nonneg_left (rescale (expo_nn p) hb ht v z) hK)
      apply (mul_le_mul_of_nonneg_left hh (Wpos _ _ _ _).le).trans
      dsimp only [K]
      rw [sub_eq_add_neg,← Wmul]
      exact le_of_eq (by ring)
    _ ≤ (K*(t / B)^(2*expo p)) * (moment d (a-expo p) * t^d) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Wupper h.hd ha ht' z) (mul_nonneg hK he.le)
    _ = _ := by unfold extendC K; field_simp

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


lemma upAvg (h : Params d p (growth p) m 2) (ho : Opt (2*p) x)
    (hs : Stage x p m η B) (hm : 10 ≤ η * countB d N B) (ht : B ≤ t) (ht' : t ≤ 2) (z : S d) :
    A p t (fieldF x p B z) z ≤ maxP d p * extendC d (d-p) m (expo p) *
      levelB d N p η B * (t / B)^(2*expo p) := by
  have hb := hs.pos
  have hu := hb.trans_le ht
  have ha : (d:ℝ) < 2*(d-p-expo p) := by
    have hh := deg_lt h.hd h.hi
    unfold degree at hh
    linarith
  rw [asWeighted p hu]
  have hh := upMass h ho hs hm ht ha z
  apply (mul_le_mul (div_le_div_of_nonneg_right (normalP_le h.hd h.hi hu ht') (pow_pos hu d).le)
    hh (weightedNN _ _ _ _) (div_pos (maxP_pos h.hd h.hi) (pow_pos hu d)).le).trans
  exact le_of_eq (by field_simp)

lemma meanFromMass (hd : 2 ≤ d) (hp : 2*p < d) (ha : 0 ≤ a) (B : ℝ)
    (x : Fin N → S d) (z : S d) :
    (2:ℝ)^(-a) * |N*meanK d p - anchor x p B z| ≤ weightedMass a 2 (fieldF x p B z) z := by
  have hi := fieldInt hd hp x B z
  rw [← fieldAverage hd hp]
  apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.rpow_pos_of_pos two_pos (-a)).le).trans
  rw [← integral_const_mul]
  exact integral_mono (hi.abs.const_mul _) (continuousTimes (frozeRight (Wcont a 2) z) hi.abs)
    fun v => mul_le_mul_of_nonneg_right (Wlarge ha two_pos (sphere_dist_le_two v z)) (abs_nonneg _)

lemma upMean (h : Params d p (growth p) m 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {η B R c : ℝ}, Opt (2*p) x →
      Stage x p m η B → 10 ≤ η * countB d N B → 0 < R → Adjusted (particles x) (flat d R) p c →
      ∀ z, anchor x p B z = R*meanK d p - c →
      |R - N| ≤ C * levelB d N p η B * (2 / B)^(2*expo p) := by
  by_cases hp : p = 0
  · refine ⟨1,one_pos,?_⟩
    intro N _ x η B R c _ hs hm hr ha _ _
    have h1 := ha.1 hp
    rw [particlesReal,flatReal hr.le] at h1
    rw [← h1,sub_self,abs_zero,one_mul]
    have hb := hs.pos
    exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hm) (radPos p hb).le) (by positivity)
  have hI := abs_pos.mpr (meanKne h.hd h.hi hp)
  have hu : 0 < (2:ℝ)^(-m) := by positivity
  have he := extendC_pos h.hd m m (expo p)
  refine ⟨extendC d m m (expo p) * 2^d / ((2:ℝ)^(-m)*|meanK d p|),by positivity,?_⟩
  intro N _ x η B R c ho hs hm _ ha z hz
  have h1 := meanFromMass h.hd h.hi h.hm B x z
  have hh : (d:ℝ) < 2*(m-expo p) := by
    unfold expo
    split_ifs <;> linarith [h.hd',h.wide,h.lo]
  have h2 := h1.trans (upMass h ho hs hm hs.small hh z)
  rw [hz,ha.2 hp,sub_zero,← sub_mul,abs_mul,abs_sub_comm] at h2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hu hI)]
  linarith only [h2]

end CapSmooth
end
