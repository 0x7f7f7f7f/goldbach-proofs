import Conjectures.EdgePublic.GeoSmoothToCapCount.Growth

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]


lemma upwardEq (p η : ℝ) (d N : ℕ) (ht : 0 < t) (hb : 0 < B) :
    t^(2*p)*levelB d N p η B*(t / B)^(2*expo p) =
    (η*countB d N B)*(t / B)^(degree p) := by
  rw [degree,mul_add,Real.rpow_add (div_pos ht hb),Real.div_rpow ht.le hb.le,Real.div_rpow ht.le hb.le,
    levelB,radiusU,Real.rpow_neg hb.le]
  ring

lemma powerOrder (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (ht' : t ≤ 2) (hb : 0 < B) :
    (2 / B)^(degree p) * t^d ≤ 2^d * (t / B)^(degree p) := by
  have hu := deg_lt hd hp
  have hh := Real.rpow_le_rpow_of_exponent_le ((one_le_div ht).mpr ht') hu.le
  rw [Real.rpow_natCast,div_pow] at hh
  have he : (2 / B)^(degree p) = (2 / t)^(degree p) * (t / B)^(degree p) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos ht d)).mp hh) (by positivity)

lemma upwardMean (h : Params d p (growth p) m 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {η B R c : ℝ}, Opt (2*p) x →
      Stage x p m η B → 10 ≤ η * countB d N B → 0 < R → Adjusted (particles x) (flat d R) p c →
      ∀ z, anchor x p B z = R*meanK d p - c → ∀ t, B ≤ t → t ≤ 2 →
      |R - N| * t^d ≤ C * (η * countB d N B) * (t / B)^(degree p) := by
  obtain ⟨C,hc,hh⟩ := upMean h
  refine ⟨C / (2:ℝ)^(2*p) * 2^d,by positivity,?_⟩
  intro N _ x η B R c ho hs hm hr hadj z hz t ht ht'
  have hb := hs.pos
  have ht0 := hb.trans_le ht
  have hv : 0 ≤ η * countB d N B := le_trans (by norm_num) hm
  apply (mul_le_mul_of_nonneg_right (hh ho hs hm hr hadj z hz) (pow_pos ht0 d).le).trans
  have hq := powerOrder h.hd h.hi ht0 ht' hb
  calc
    _ = C / (2:ℝ)^(2*p) * (η*countB d N B) * ((2 / B)^(degree p)*t^d) := by
      rw [← mul_assoc _ ((2 / B)^(degree p)) (t^d),mul_assoc _ (η*countB d N B),
        ← upwardEq p η d N two_pos hb]
      field_simp
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hq
        (mul_nonneg (show 0 < C / (2:ℝ)^(2*p) by positivity).le hv)
      linarith only [h1]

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


def DiskAccuracy (x : Fin N → S d) (a B s L : ℝ) := ∀ z t, B ≤ t → t ≤ 2 →
  |disk (particles x) a t z - (N:ℝ) * w0 d a t| ≤ L * (t / B)^s

lemma diskFinal (h : Params d p (growth p) m 2) (n : ℕ)
    (ha : (d:ℝ) < 2*indexP p n) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {η B : ℝ},
      Opt (2*p) x → Backed x p → Stage x p m η B → 10 ≤ η * countB d N B →
      η * countB d N B ≤ L → DiskAccuracy x (indexP p n) B (degree p) C := by
  obtain ⟨C,hC,hdis⟩ := diskControl n h.hd h.lo h.hi
  obtain ⟨D,hD,havg⟩ := upwardMean h
  let U := maxP d p * extendC d (d-p) m (expo p)
  let a := indexP p n
  have hu : 0 < U := mul_pos (maxP_pos h.hd h.hi) (extendC_pos h.hd _ _ _)
  have hM := moment_pos h.hd a
  refine ⟨(C*U+D*moment d a)*L,by positivity,?_⟩
  intro N _ x η B ho hbck hs hm hL' z t ht ht'
  obtain ⟨R,c,hz,hw⟩ := hs.makeSheet h ho hbck hm z
  have h0 := hs.pos
  have ht0 := h0.trans_le ht
  have hv := havg ho hs hm hw.bg hw.adj z hz t ht ht'
  have hh := hdis _ _ c hw.adj z t ht0
  rw [← hw.hs] at hh
  have hm1 := hh.trans (mul_le_mul_of_nonneg_left (upAvg h ho hs hm ht ht' z)
    (mul_pos hC (Real.rpow_pos_of_pos ht0 _)).le)
  have hm2 : disk (flat d R) a t z = R * w0 d a t := by
    rw [← diskEq a t z,disk,disk,flatInt hw.bg.le]
  change |disk (particles x) a t z - disk (flat d R) a t z| ≤ C * t^(2*p) *
    (U*levelB d N p η B * (t / B)^(2*expo p)) at hm1
  rw [hm2,show C * t^(2*p) * (U*levelB d N p η B * (t / B)^(2*expo p)) =
    C*U*(t^(2*p)*levelB d N p η B * (t / B)^(2*expo p)) by ring,upwardEq p η d N ht0 h0] at hm1
  have h1 : |R*w0 d a t - N*w0 d a t| ≤ moment d a * (D * (η*countB d N B) * (t / B)^(degree p)) := by
    rw [← sub_mul,abs_mul,← diskEq a t z,abs_of_nonneg (diskNN _ _ _ _)]
    apply (mul_le_mul_of_nonneg_left (Wupper h.hd ha ht0 z) (abs_nonneg (R-N))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv hM.le
  apply (abs_sub_le _ (R*w0 d a t) _).trans
  apply (add_le_add hm1 h1).trans
  have he := mul_le_mul_of_nonneg_right hL' (mul_pos (show 0 < C*U+D*moment d a by positivity)
    (Real.rpow_pos_of_pos (div_pos ht0 h0) (degree p))).le
  linarith only [he]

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


def rim (t r : ℝ) (z y : S d) := weightR d t (dist y z - r)
lemma rimCont (t r : ℝ) (z : S d) : Continuous (rim t r z) :=
  (weightR_cont d t).comp (by fun_prop : Continuous (fun y => dist y z - r))
lemma rimPos (t r : ℝ) (z y : S d) : 0 < rim t r z y := Real.rpow_pos_of_pos (bracket_pos _) _

lemma radialRim (hd : 2 ≤ d) (hr : 0 ≤ r) (ht : 0 < t) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 2) :
    weightR d t (y-r) * Adens d y ≤ (r+t)^(d-1) * (1 + ((y-r) / t)^2)⁻¹ := by
  let b := bracket ((y-r) / t)
  have hb : 0 < b := bracket_pos _
  have h1 : y ≤ (r+t)*b := by
    have he : (y-r) / t ≤ b := by unfold b bracket;nlinarith [sq_nonneg ((y-r) / t-1)]
    rw [div_le_iff₀ ht] at he
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ b from bracket_ge _) hr]
  have h2 := (Adens_le_pow hd hy.1 hy.2).trans (pow_le_pow_left₀ hy.1 h1 (d-1))
  unfold weightR
  rw [Real.rpow_neg hb.le,Real.rpow_natCast]
  change (b^d)⁻¹ * _ ≤ _ * b⁻¹
  apply (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (b^d)⁻¹)).trans
  rw [mul_pow,show b^d = b^(d-1) * b by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  exact le_of_eq (by field_simp)

def rimC (d : ℕ) := 1 + (∫ y : ℝ, (1+y^2)⁻¹) / Afunc d 2

lemma rimCpos (hd : 2 ≤ d) : 0 < rimC d := by
  have hp := Afunc_pos hd two_pos le_rfl
  have hi : 0 ≤ (∫ y : ℝ, (1+y^2)⁻¹) := integral_nonneg (fun y => by positivity)
  unfold rimC
  positivity

lemma rimMean (hd : 2 ≤ d) (hr : 0 ≤ r) (ht : 0 < t) (z : S d) :
    (∫ y, rim t r z y ∂sigma d) ≤ rimC d * (r+t)^(d-1) * t := by
  let g := fun y : ℝ => (1+y^2)⁻¹
  have hg : Continuous (fun y => (r+t)^(d-1)*g ((y-r) / t)) := by unfold g;fun_prop (disch:=intro;positivity)
  have hw : Continuous (fun y => weightR d t (y-r)) :=
    (weightR_cont d t).comp (continuous_id.sub continuous_const)
  have hf := (hw.mul (continuous_Adens hd)).intervalIntegrable (μ:=volume) 0 2
  have hh : (0:ℝ) ≤ 2 := by norm_num
  have he := integral_dist_annulus_sphere hd z le_rfl hh le_rfl hw.measurable
    (fun _ _ => (Real.rpow_pos_of_pos (bracket_pos _) _).le) hf
  rw [show {w : S d | 0 ≤ dist w.val z.val ∧ dist w.val z.val ≤ 2} = Set.univ from
    Set.eq_univ_of_forall fun w => ⟨dist_nonneg,sphere_dist_le_two w z⟩,setIntegral_univ] at he
  have hp := Afunc_pos hd two_pos le_rfl
  change (∫ y, weightR d t (dist y.val z.val-r) ∂sigma d) ≤ _
  rw [he]
  apply le_trans (div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hh hf
    (hg.intervalIntegrable _ _) (fun _ h => radialRim hd hr ht h)) hp.le)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y => g (y / t)),
    intervalIntegral.integral_comp_div _ ht.ne',smul_eq_mul,
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (sub_le_sub hh le_rfl) ht.le)]
  have hu := setIntegral_le_integral (s:=Set.Ioc ((0-r) / t) ((2-r) / t)) integrable_inv_one_add_sq
    (Eventually.of_forall fun y => by positivity)
  unfold g rimC
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [mul_nonneg (pow_nonneg (add_nonneg hr ht.le) (d-1)) ht.le,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hp.le)
      (mul_nonneg (pow_nonneg (add_nonneg hr ht.le) (d-1)) ht.le)]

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


lemma rimTriangle (ht : 0 < t) (r : ℝ) (x y z : S d) :
    W d t y x * rim t r z x ≤ (2:ℝ)^d * rim t r z y := by
  have hh : |(dist y z - r) / t| ≤ dist y x / t + |(dist x z - r) / t| := by
    rw [abs_div,abs_div,abs_of_pos ht,← add_div]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [abs_le]
    constructor <;> linarith [le_abs_self (dist x z - r), neg_le_abs (dist x z - r),
      dist_triangle y x z,dist_triangle x y z,dist_comm x y]
  have hn := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hn
  have hb : bracket ((dist y z - r) / t) ≤
      2 * bracket (dist y x / t) * bracket ((dist x z - r) / t) := by
    have hh' := sq_nonneg (dist y x / t - |(dist x z - r) / t|)
    rw [sub_sq,sq_abs] at hh'
    rw [add_sq,sq_abs] at hn
    unfold bracket
    nlinarith [mul_nonneg (sq_nonneg (dist y x / t)) (sq_nonneg ((dist x z - r) / t))]
  unfold W rim weightR
  have he := Real.rpow_le_rpow_of_nonpos (bracket_pos _) hb
    (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) d))
  rw [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos _).le) (bracket_pos _).le,
    Real.mul_rpow (by norm_num) (bracket_pos _).le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    mul_assoc,Real.rpow_natCast] at he
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^d)).mp he

lemma rimBridge (hd : 2 ≤ d) (ha : 0 ≤ a) (ht : 0 < t) (ht' : t ≤ 2) (r : ℝ) (x z : S d) :
    lowMoment d (a+d)*t^d*rim t r z x ≤
      (2:ℝ)^d * ∫ y, W a t y x * rim t r z y ∂sigma d := by
  apply (mul_le_mul_of_nonneg_right (Wlow hd (add_nonneg ha (Nat.cast_nonneg _)) ht ht' x)
    (rimPos t r z x).le).trans
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_mono ((Wint _ _ _ _).mul_const _) ((continuousTimes (frozeRight (Wcont a t) x)
    (cont_int (rimCont t r z))).const_mul _)
  intro y
  dsimp
  rw [← Wmul]
  linarith only [mul_le_mul_of_nonneg_left (rimTriangle ht r x y z) (Wpos a t y x).le]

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
lemma rimSum (hd : 2 ≤ d) (ha : 0 ≤ a) (ht : 0 < B) (ht' : B ≤ 2)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hx : ∀ y, disk (particles x) a B y ≤ L) (z : S d) :
    (∑ i, rim B r z (x i)) ≤ (2:ℝ)^d * L * rimC d / lowMoment d (a+d) * (1+r / B)^(d-1) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => rimBridge hd ha ht ht' r (x i) z
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :=
    continuousTimes (frozeRight (Wcont a B) (x i)) (cont_int (rimCont B r z))
  rw [← Finset.mul_sum,← Finset.mul_sum,← integral_finsetSum _ hi] at he
  have h1 : (∫ y, ∑ i, W a B y (x i) * rim B r z y ∂sigma d) ≤
      L * (rimC d * (r+B)^(d-1) * B) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (rimMean hd hr ht z) hL)
    rw [← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ hi) ((cont_int (rimCont B r z)).const_mul L)
    intro y
    dsimp
    rw [← Finset.sum_mul]
    have hh := hx y
    rw [disk,particlesInt] at hh
    simp_rw [Wcomm a B y]
    exact mul_le_mul_of_nonneg_right hh (rimPos _ _ _ _).le
  have hl := lowMoment_pos hd (a+d)
  apply le_of_mul_le_mul_left _ (mul_pos hl (pow_pos ht d))
  apply he.trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2:ℝ)^d)).trans
  rw [show 1+r / B = (r+B) / B by field_simp; ring,div_pow,
    show B^d = B^(d-1)*B by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  exact le_of_eq (by field_simp)

omit [NeZero N] in
lemma diskOne (hd : 2 ≤ d) (ha : (d:ℝ) < 2*a) (hb : 0 < B) (hb' : B ≤ 2)
    (hm : countB d N B ≤ M) (hx : DiskAccuracy x a B s L) (z : S d) :
    disk (particles x) a B z ≤ L + M * moment d a := by
  have hh := hx z B le_rfl hb'
  rw [div_self hb.ne',Real.one_rpow,mul_one,← diskEq a B z] at hh
  have h1 := mul_le_mul_of_nonneg_left (Wupper hd ha hb z) (Nat.cast_nonneg (α:=ℝ) N)
  have h2 := mul_le_mul_of_nonneg_right hm (moment_pos hd a).le
  unfold countB at h2
  unfold disk at *
  linarith [(abs_le.mp hh).2]

end CapSmooth
end
