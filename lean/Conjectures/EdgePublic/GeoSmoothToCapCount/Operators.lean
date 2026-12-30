import Conjectures.EdgePublic.GeoSmoothToCapCount.Density

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


open scoped InnerProductSpace
lemma commuteK (a t u : ℝ) (x y : S d) :
    (∫ v, W a t v x * W a u y v ∂sigma d) =
    ∫ v, W a u v x * W a t y v ∂sigma d := by
  let T := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have h1 : T x.val = y.val := Submodule.reflection_sub ((unit x).trans (unit y).symm)
  have h2 : T y.val = x.val := by rw [← h1]; exact Submodule.reflection_reflection _ _
  have hm := measurePreserving_sphereIsoEquiv_sigma T
  rw [← hm.integral_comp (sphereIsoEquiv T).measurableEmbedding
    (fun v => W a t v x * W a u y v)]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  have he : dist (T v.val) x.val = dist y.val v.val := by
    rw [← h2,T.isometry.dist_eq,dist_comm]
  have hf : dist y.val (T v.val) = dist v.val x.val := by
    rw [← h1,T.isometry.dist_eq,dist_comm]
  change weightR a t (dist (T v.val) x.val) * weightR a u (dist y.val (T v.val)) =
    weightR a u (dist v.val x.val) * weightR a t (dist y.val v.val)
  rw [he,hf,mul_comm]

def convolution (a t : ℝ) (g : S d → ℝ) (z : S d) :=
  ∫ y, W a t y z * g y ∂sigma d

lemma commute (a t u : ℝ) (hg : Integrable g (sigma d)) (x : S d) :
    convolution a t (convolution a u g) x = convolution a u (convolution a t g) x := by
  unfold convolution
  rw [← WmixF a a t u x hg,← WmixF a a u t x hg]
  simp_rw [commuteK a t u x]

lemma convolutionInt (a t : ℝ) (hg : Integrable g (sigma d)) :
    Integrable (convolution a t g) (sigma d) := by
  have h : Integrable (fun q : S d × S d => W a t q.1 q.2 * g q.1)
      ((sigma d).prod (sigma d)) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Wcont (d:=d) a t).continuousOn
    exact (hg.comp_fst (ν:=sigma d)).bdd_mul (Wcont a t).aestronglyMeasurable
      (Eventually.of_forall fun q => hC q (Set.mem_univ _))
  exact h.integral_prod_right


lemma convolutionMean (a t : ℝ) (hg : Integrable g (sigma d)) :
    (∫ z, convolution a t g z ∂sigma d) = w0 d a t * (∫ y, g y ∂sigma d) := by
  have h : Integrable (fun q : S d × S d => W a t q.1 q.2 * g q.1)
      ((sigma d).prod (sigma d)) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Wcont (d:=d) a t).continuousOn
    exact (hg.comp_fst (ν:=sigma d)).bdd_mul (Wcont a t).aestronglyMeasurable
      (Eventually.of_forall fun q => hC q (Set.mem_univ _))
  unfold convolution
  rw [← integral_integral_swap h,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp
  rw [integral_mul_const,← diskEq a t y,disk]
  simp_rw [Wcomm a t y]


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


def Qavg (a t : ℝ) (g : S d → ℝ) (z : S d) := convolution a t g z / w0 d a t
def raw (x : Fin N → S d) (g : S d → ℝ) :=
  (∑ i, g (x i)) - N * (∫ y, g y ∂sigma d)
def obs (x : Fin N → S d) (a t : ℝ) (g : S d → ℝ) :=
  raw x (Qavg a t g)

lemma denLow (hd : 2 ≤ d) (ha : 0 ≤ a) (ht : 0 < t) (ht' : t ≤ 2) :
    lowMoment d a * t^d ≤ w0 d a t := Wlow hd ha ht ht' (e0 d)
lemma denPos (hd : 2 ≤ d) (ha : 0 ≤ a) (ht : 0 < t) (ht' : t ≤ 2) :
    0 < w0 d a t :=
  (mul_pos (lowMoment_pos hd a) (pow_pos ht d)).trans_le (denLow hd ha ht ht')

lemma avgInt (a t : ℝ) (hg : Integrable g (sigma d)) :
    Integrable (Qavg a t g) (sigma d) := (convolutionInt a t hg).div_const _
lemma avgMean (hw : 0 < w0 d a t) (hg : Integrable g (sigma d)) :
    (∫ y, Qavg a t g y ∂sigma d) = ∫ y, g y ∂sigma d := by
  unfold Qavg
  rw [integral_div,convolutionMean a t hg,mul_div_cancel_left₀ _ hw.ne']

lemma avgComp (a t u : ℝ) (g : S d → ℝ) (z : S d) :
    Qavg a t (Qavg a u g) z = convolution a t (convolution a u g) z / w0 d a u / w0 d a t := by
  unfold Qavg convolution
  simp_rw [← mul_div_assoc,integral_div]

lemma avgCommute (a t u : ℝ) (hg : Integrable g (sigma d)) :
    Qavg a t (Qavg a u g) = Qavg a u (Qavg a t g) := by
  funext z
  rw [avgComp,avgComp,commute a t u hg,div_right_comm]

lemma avgSub (a t : ℝ) {g' : S d → ℝ} (hg : Integrable g (sigma d)) (hg' : Integrable g' (sigma d))
    (z : S d) : Qavg a t (g - g') z = Qavg a t g z - Qavg a t g' z := by
  unfold Qavg convolution
  simp_rw [Pi.sub_apply,mul_sub]
  rw [integral_sub (continuousTimes (frozeRight (Wcont a t) z) hg)
    (continuousTimes (frozeRight (Wcont a t) z) hg'),sub_div]

omit [NeZero N] in
lemma obsSub (x : Fin N → S d) (a t : ℝ) {g' : S d → ℝ}
    (hg : Integrable g (sigma d)) (hg' : Integrable g' (sigma d)) :
    obs x a t (g-g') = obs x a t g - obs x a t g' := by
  unfold obs raw
  simp_rw [avgSub a t hg hg']
  rw [Finset.sum_sub_distrib,integral_sub (avgInt a t hg) (avgInt a t hg')]
  ring

omit [NeZero N] in
lemma obsStep (x : Fin N → S d) (a t u : ℝ) (hg : Integrable g (sigma d)) :
    obs x a t g - obs x a u g =
    obs x a t (g-Qavg a u g) - obs x a u (g-Qavg a t g) := by
  rw [obsSub x a t hg (avgInt a u hg),obsSub x a u hg (avgInt a t hg)]
  have he : obs x a t (Qavg a u g) = obs x a u (Qavg a t g) := by
    unfold obs;rw [avgCommute a t u hg]
  rw [he]
  ring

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


omit [NeZero N] in
lemma obsFormula (x : Fin N → S d) (hw : 0 < w0 d a t) (hg : Integrable g (sigma d)) :
    obs x a t g * w0 d a t =
    ∫ y, (disk (particles x) a t y - N * w0 d a t) * g y ∂sigma d := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := continuousTimes (frozeRight (Wcont a t) (x i)) hg
  rw [obs,raw,avgMean hw hg,sub_mul,Finset.sum_mul]
  simp_rw [Qavg,div_mul_cancel₀ _ hw.ne',disk,particlesInt,sub_mul,Finset.sum_mul]
  have he (y : S d) : (∑ i, W a t (x i) y * g y) = ∑ i, W a t y (x i) * g y :=
    Finset.sum_congr rfl fun i _ => by rw [Wcomm]
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ hi) (hg.const_mul _),integral_finsetSum _ hi,integral_const_mul]
  unfold convolution
  ring

omit [NeZero N] in
lemma obsBound (hd : 2 ≤ d) (ha : 0 ≤ a) (hx : DiskAccuracy x a B s L)
    (hb : 0 < B) (ht : B ≤ t) (ht' : t ≤ 2) (hg : Integrable g (sigma d)) :
    |obs x a t g| * (lowMoment d a * t^d) ≤ L * (t / B)^s * ∫ y, |g y| ∂sigma d := by
  have ht0 := hb.trans_le ht
  have hw := denPos hd ha ht0 ht'
  apply (mul_le_mul_of_nonneg_left (denLow hd ha ht0 ht') (abs_nonneg (obs x a t g))).trans
  rw [← abs_of_pos hw,← abs_mul,obsFormula x hw hg,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hg.abs.const_mul _)
  refine Eventually.of_forall fun y => ?_
  dsimp
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx y t ht ht') (abs_nonneg _)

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
variable {cl : Bool}


def region (z : S d) (r : ℝ) (cl : Bool) : Set (S d) :=
  {y | if cl then dist y z ≤ r else dist y z < r}
def flag (z : S d) (r : ℝ) (cl : Bool) :=
  (region z r cl).indicator (fun _ => (1:ℝ))

lemma regionMeas (z : S d) (r : ℝ) (cl : Bool) : MeasurableSet (region z r cl) := by
  have h : Measurable (fun y => dist y z) := (continuous_id.dist continuous_const).measurable
  cases cl
  · exact measurableSet_lt h measurable_const
  exact measurableSet_le h measurable_const

lemma flagInt (z : S d) (r : ℝ) (cl : Bool) : Integrable (flag z r cl) (sigma d) :=
  (integrable_const _).indicator (regionMeas z r cl)
lemma flagNonneg (z : S d) (r : ℝ) (cl : Bool) (y : S d) : 0 ≤ flag z r cl y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _
lemma flagLe (z : S d) (r : ℝ) (cl : Bool) (y : S d) : flag z r cl y ≤ 1 := by
  simp only [flag,Set.indicator]
  split_ifs <;> norm_num

lemma flagMean (hd : 2 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 2) (z : S d) (cl : Bool) :
    (∫ y, flag z r cl y ∂sigma d) = Afunc d r / Afunc d 2 := by
  have he : sigma d (region z r cl) = ENNReal.ofReal (Afunc d r / Afunc d 2) := by
    cases cl
    · exact sigma_openCap hd z hr hr'
    exact sigma_closedCap hd z hr hr'
  have hu : 0 ≤ Afunc d r := by
    simpa [Afunc] using Afunc_mono hd le_rfl hr hr'
  rw [flag,integral_indicator (regionMeas z r cl),setIntegral_const,Measure.real,he,
    ENNReal.toReal_ofReal (div_nonneg hu (Afunc_pos hd two_pos le_rfl).le),smul_eq_mul,mul_one]

lemma flagL1 (hd : 2 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 2) (z : S d) (cl : Bool) :
    (∫ y, |flag z r cl y| ∂sigma d) ≤ r^d / Afunc d 2 := by
  simp_rw [abs_of_nonneg (flagNonneg z r cl _)]
  rw [flagMean hd hr hr']
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  exact div_le_div_of_nonneg_right ((Afunc_le_pow_div hd hr hr').trans
    (div_le_self (pow_nonneg hr _) hd')) (Afunc_pos hd two_pos le_rfl).le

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
variable {cl : Bool}


lemma crossWeight (a : ℝ) (ht : 0 < t) (z x y : S d) (r : ℝ) (cl : Bool) :
    W a t y x * |flag z r cl x - flag z r cl y| ≤
      rim t r z x * W (a-d) t y x := by
  by_cases h : flag z r cl x = flag z r cl y
  · rw [h,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (rimPos _ _ _ _).le (Wpos _ _ _ _).le
  have hr : |dist x z - r| ≤ dist y x := by
    rw [abs_le]
    have h1 := dist_triangle x y z
    rw [dist_comm x y] at h1
    have h2 := dist_triangle y x z
    cases cl <;> simp [flag,region,Set.indicator] at h <;> split_ifs at h <;> grind
  have h1 : |flag z r cl x - flag z r cl y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [flagNonneg z r cl x,flagNonneg z r cl y,flagLe z r cl x,flagLe z r cl y]
  have he : W d t y x ≤ rim t r z x := by
    unfold W rim weightR
    apply Real.rpow_le_rpow_of_nonpos (bracket_pos _) _ (neg_nonpos.mpr (Nat.cast_nonneg _))
    unfold bracket
    have hh := div_le_div_of_nonneg_right hr ht.le
    rw [show |dist x z - r| / t = |(dist x z - r) / t| by rw [abs_div,abs_of_pos ht]] at hh
    exact add_le_add_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2) _
  apply (mul_le_of_le_one_right (Wpos a t y x).le h1).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he (Wpos (a-d) t y x).le)
  rw [Wmul,add_sub_cancel]
  
def crossC (d : ℕ) (a : ℝ) := moment d (a-d) / lowMoment d a
lemma crossPos (hd : 2 ≤ d) (a : ℝ) : 0 < crossC d a :=
  div_pos (moment_pos hd _) (lowMoment_pos hd _)

lemma crossAvg (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (ht : 0 < t) (ht' : t ≤ 2)
    (z x : S d) (r : ℝ) (cl : Bool) :
    |flag z r cl x - Qavg a t (flag z r cl) x| ≤ crossC d a * rim t r z x := by
  have ha' : 0 ≤ a := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hw := denPos hd ha' ht ht'
  apply le_of_mul_le_mul_right _ hw
  rw [← abs_of_pos hw,← abs_mul,abs_of_pos hw,sub_mul,Qavg,div_mul_cancel₀ _ hw.ne',mul_comm (flag z r cl x),
    ← diskEq a t x,disk,← integral_mul_const,convolution,
    ← integral_sub ((Wint _ _ _ _).mul_const _)
      (continuousTimes (frozeRight (Wcont a t) x) (flagInt z r cl))]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ y, rim t r z x * W (a-d) t y x ∂sigma d := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((Wint _ _ _ _).const_mul _)
      refine Eventually.of_forall fun y => ?_
      dsimp
      rw [← mul_sub,abs_mul,abs_of_pos (Wpos _ _ _ _)]
      exact crossWeight a ht z x y r cl
    _ ≤ _ := by
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (Wupper hd ha ht x) (rimPos _ _ _ _).le).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (Wlow hd ha' ht ht' x)
        (mul_pos (crossPos hd a) (rimPos t r z x)).le)
      have hh := lowMoment_pos hd a
      unfold crossC
      exact le_of_eq (by field_simp)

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
variable {cl : Bool}


lemma avgError (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (ht : 0 < t) (ht' : t ≤ 2)
    (hr : 0 ≤ r) (z : S d) (cl : Bool) :
    (∫ y, |(flag z r cl - Qavg a t (flag z r cl)) y| ∂sigma d) ≤
      crossC d a * (rimC d * (r+t)^(d-1) * t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rimMean hd hr ht z) (crossPos hd a).le)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((cont_int (rimCont t r z)).const_mul _) (Eventually.of_forall fun y => crossAvg hd ha ht ht' z y r cl)

def edgeCost (d : ℕ) (a L M : ℝ) :=
  crossC d a * ((2:ℝ)^d * (L + M * moment d a) * rimC d / lowMoment d (a+d))

lemma edgeCostPos (hd : 2 ≤ d) (hL : 0 < L) (hM : 0 < M) (a : ℝ) :
    0 < edgeCost d a L M := by
  have := crossPos hd a
  have := moment_pos hd a
  have := rimCpos hd
  have := lowMoment_pos hd (a+d)
  unfold edgeCost
  positivity

omit [NeZero N] in
lemma rawError (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hb : 0 < B) (hb' : B ≤ 2)
    (hr : 0 ≤ r) (hL : 0 < L) (hM : 0 < M) (hm : countB d N B ≤ M)
    (hx : DiskAccuracy x a B s L) (z : S d) (cl : Bool) :
    |raw x (flag z r cl) - obs x a B (flag z r cl)| ≤
      edgeCost d a L M * (1+r / B)^(d-1) := by
  have ha' : (d:ℝ) < 2*a := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have ha0 : 0 ≤ a := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have h1 := diskOne hd ha' hb hb' hm hx
  have h2 := rimSum hd ha0 hb hb' hr
    (add_pos hL (mul_pos hM (moment_pos hd a))).le h1 z
  unfold obs raw
  rw [avgMean (denPos hd ha0 hb hb') (flagInt _ _ _),sub_sub_sub_cancel_right,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => crossAvg hd ha hb hb' z (x i) r cl
  rw [← Finset.mul_sum] at hh
  rw [edgeCost,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left h2 (crossPos hd a).le)

end CapSmooth
end
