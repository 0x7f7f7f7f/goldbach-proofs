import Conjectures.EdgePublic.GeoSmoothToCapCount.Centers

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]


def fieldF (x : Fin N → S d) (p B : ℝ) (z y : S d) :=
  Utotal p x y - anchor x p B z

lemma flatPot (hr : 0 ≤ R) (p : ℝ) (z : S d) :
    pot (flat d R) (2*p) z = R * meanK d p := by
  unfold pot meanK
  rw [flatInt hr,← radialEq _ z]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => by dsimp;rw [dist_comm]))

lemma fieldPressure (hr : 0 ≤ R) (hz : anchor x p B z = R * meanK d p - c) :
    fieldF x p B z = pressure (particles x) (flat d R) p c := by
  funext y
  unfold fieldF Utotal pressure
  rw [flatPot hr,hz]
  ring

lemma fieldInt (hd : 2 ≤ d) (hp : 2*p < d) (x : Fin N → S d) (B : ℝ) (z : S d) :
    Integrable (fieldF x p B z) (sigma d) :=
  (potInt (particles x) hd hp).sub (integrable_const _)

lemma fieldAverage (hd : 2 ≤ d) (hp : 2*p < d) (x : Fin N → S d) (B : ℝ) (z : S d) :
    (∫ y, fieldF x p B z y ∂sigma d) = N * meanK d p - anchor x p B z := by
  have h := potSwap (particles x) hd hp (continuous_const (y:=(1:ℝ)))
  simp only [one_mul,radialEq,integral_const,particlesReal,smul_eq_mul] at h
  unfold fieldF Utotal
  rw [integral_sub (potInt (particles x) hd hp) (integrable_const _),h,integral_const,probReal_univ,one_smul]
  rfl

lemma fieldLow (hd : 2 ≤ d) (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (z : S d) :
    ∀ᵐ y ∂sigma d, |fieldF x p B z y| ≤ fieldF x p B z y + 2 * distanceErr p B y z := by
  filter_upwards [aeFree hd x] with y hy
  rw [abs_le]
  unfold fieldF
  constructor <;> linarith [anchorLower hl ho hb hc y z (fun _ => hy),errPos p hb y z]

lemma fieldBase (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (ho : Opt (2*p) x)
    (z : S d) :
    weightedMass m 2 (fieldF x p 2 z) z ≤ N * meanK d p - anchor x p 2 z + 40 * radiusU p 2 := by
  have hi := fieldInt hd hp x 2 z
  have hh := integral_mono_ae (continuousTimes (frozeRight (Wcont m 2) z) hi.abs)
    (hi.add (integrable_const (40 * radiusU p 2))) (show ∀ᵐ y ∂sigma d,
      W m 2 y z * |fieldF x p 2 z y| ≤ fieldF x p 2 z y + 40 * radiusU p 2 from by
        filter_upwards [fieldLow hd hl ho two_pos (coverTwo x) z] with y hy
        exact (mul_le_of_le_one_left (abs_nonneg _) (Wle hm y z)).trans
          (by linarith [errTwo p y z]))
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (integrable_const _),fieldAverage hd hp,integral_const,probReal_univ,one_smul] at hh
  exact hh

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


def countB (d N : ℕ) (B : ℝ) := (N:ℝ)*B^d
def levelB (d N : ℕ) (p η B : ℝ) := η * countB d N B * radiusU p B
structure Stage (x : Fin N → S d) (p m η B : ℝ) : Prop where
  pos : 0 < B
  small : B ≤ 2
  cover : Cover x B
  mass : ∀ z, weightedMass m B (fieldF x p B z) z ≤ levelB d N p η B * B^d

lemma countPos (d N : ℕ) [NeZero N] (hb : 0 < B) : 0 < countB d N B :=
  mul_pos (sizePos N) (pow_pos hb d)
lemma levelPos (d N : ℕ) [NeZero N] (p : ℝ) (he : 0 < η) (hb : 0 < B) :
    0 < levelB d N p η B := mul_pos (mul_pos he (countPos d N hb)) (radPos p hb)

lemma levelEq (d N : ℕ) (p η : ℝ) (hb : 0 < B) :
    levelB d N p η B * B^(2*p) = η * countB d N B := by
  unfold levelB radiusU
  rw [mul_assoc,← Real.rpow_add hb,neg_add_cancel,Real.rpow_zero,mul_one]

lemma fieldMove (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (w z y : S d) :
    |fieldF x p B w y| ≤ |fieldF x p B z y| + distanceErr p B z w := by
  have h := anchorMove hl ho hb hc w z
  unfold distanceErr at *
  rw [Wcomm _ _ w z] at h
  have h' := anchorMove hl ho hb hc z w
  unfold distanceErr at h'
  unfold fieldF
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Utotal p x y - anchor x p B z),
    neg_le_abs (Utotal p x y - anchor x p B z)]

lemma Stage.makeSheet (a : Params d p (growth p) m 2) (ho : Opt (2*p) x) (ha : Backed x p)
    (h : Stage x p m η B) (hm : 10 ≤ η * countB d N B) (z : S d) :
    ∃ R c : ℝ, anchor x p B z = R * meanK d p - c ∧
       Sheet p (growth p) m 2 B (levelB d N p η B) (countB d N B)
         (particles x) R c z (fieldF x p B) := by
  obtain ⟨R,c,h1,h2,h3,h4⟩ := ha B z
  have hr : 0 < R := by linarith [sizePos N]
  have hb := h.pos
  have hv : 10 * radiusU p B ≤ levelB d N p η B :=
    mul_le_mul_of_nonneg_right hm (radPos p hb).le
  refine ⟨R,c,h3,a,?_,fieldPressure hr.le h3,h4,countPos d N hb,hr,?_,?_⟩
  · refine ⟨hb,h.small,a.hd,a.hq,by linarith [a.wide,a.hd'],by linarith [radPos p hb],
      fieldInt a.hd a.hi x B,h.mass,?_⟩
    intro w v y
    exact (fieldMove a.lo ho hb h.cover w v y).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hv (Wpos _ _ _ _).le) _)
  · unfold countB
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (pow_pos hb d).le
  unfold countB
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (pow_pos hb d).le

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma stageBase (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (he : 0 < η) :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] {x : Fin N → S d}, C ≤ N → Opt (2*p) x → Stage x p m η 2 := by
  let k := η * 2^d * radiusU p 2 * 2^d
  have hk : 0 < k := by have := radPos p two_pos; unfold k; positivity
  obtain ⟨C,hC⟩ := anchorNear hd hl hp (half_pos hk)
  refine ⟨max C (40 * radiusU p 2 / (k / 2)),?_⟩
  intro N _ x hn ho
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  rw [div_le_iff₀ (half_pos hk)] at hb
  refine ⟨two_pos,le_rfl,coverTwo x,?_⟩
  intro z
  apply (fieldBase hd hl hp hm ho z).trans
  have hh := (abs_le.mp (hC ha ho z)).2
  have heq : levelB d N p η 2 * 2^d = k*N := by unfold levelB countB k;ring
  rw [heq]
  linarith

lemma scaledBasic (p : ℝ) (hb : 0 < B) (ha : 0 < a) :
    basic p (a * B^2) = shift p B + radiusU p B * basic p a := by
  have he : (B^2)^(-p) = radiusU p B := by
    rw [← Real.rpow_natCast_mul hb.le]
    unfold radiusU
    norm_num
  unfold basic shift
  rw [Real.mul_rpow ha.le (sq_nonneg B),he,Real.log_mul ha.ne' (sq_pos_of_pos hb).ne',
    Real.log_pow]
  by_cases h0 : p = 0
  · subst p
    norm_num [radiusU]
    ring
  rw [ite_eq_right h0]
  split_ifs <;> ring

lemma scaledRegular (p : ℝ) (hb : 0 < B) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    regular p ((t*B)^2) ((r*B)^2) n =
      shift p B + radiusU p B * regular p (t^2) (r^2) n := by
  have h : 0 < t^2 + r^2 := by positivity
  induction n with
  | zero =>
    rw [regular,regular,mul_pow,mul_pow,← add_mul,scaledBasic p hb h]
  | succ n ih =>
    rw [regular,ih,regular.eq_2,mul_pow,mul_pow,mul_pow,← add_mul,
      Real.mul_rpow h.le (sq_nonneg B)]
    have he : (B^2)^(n+1) * (B^2)^(-indexP p n) = radiusU p B := by
      rw [← Real.rpow_natCast,← Real.rpow_add (sq_pos_of_pos hb),
        show ((n+1:ℕ):ℝ)+ -indexP p n = -p by unfold indexP; push_cast;ring,
        ← Real.rpow_natCast_mul hb.le]
      unfold radiusU
      norm_num
    linear_combination slopeP p n / (n+1:ℝ) * (t^2)^(n+1) * (t^2+r^2)^(-indexP p n) * he

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma smExpand (hr : 0 ≤ R) (hz : anchor x p B z = R*meanK d p-c)
    (y : S d) (n : ℕ) (t : ℝ) :
    smR (particles x) (flat d R) p c y n t =
      (∑ j, regularK p n t y (x j)) - anchor x p B z + R*(meanK d p - traceR d p n t) := by
  have he : (∑ j, regularK p n t (x j) y) = ∑ j, regularK p n t y (x j) :=
    Finset.sum_congr rfl fun j _ => regComm _ _ _ _ _
  rw [smR,particlesInt,he,flatInt hr,traceEq,hz]
  ring

lemma siteBound (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (ho : Opt (2*p) x) (hb : 0 < B)
    (hc : Cover x B) (hr : 0 ≤ R) (hz : anchor x p B z = R*meanK d p-c)
    (n : ℕ) (ha : (d:ℝ)<2*indexP p n) (hδ : 0 < δ) (i : Fin N) :
    smR (particles x) (flat d R) p c (x i) n (δ*B) ≤ distanceErr p B (x i) z +
      radiusU p B * |regular p (δ^2) 0 n| +
        R*(traceCoef d p 0 n * (δ*B)^((d:ℝ)-2*p)) := by
  rw [smExpand hr hz]
  have h1 := rowRegBound hl (no_repeat hd (by linarith) ho) i n (δ*B)
  have hs := scaledRegular p hb hδ 0 n
  rw [zero_mul,zero_pow (by decide)] at hs
  rw [hs] at h1
  have h2 := anchorUpper hl ho hb hc i z
  unfold Hrow at h2
  have h3 := mul_le_mul_of_nonneg_left (traceAbove hd hl hp n ha (mul_pos hδ hb)) hr
  unfold meanK
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (regular p (δ^2) 0 n)) (radPos p hb).le]

def roughErr (d n : ℕ) (p δ B R : ℝ) :=
  (10 + |regular p (δ^2) 0 n|) * radiusU p B +
        R*(traceCoef d p 0 n * (δ*B)^((d:ℝ)-2*p))

lemma roughPos (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hb : 0 < B) (hr : 0 ≤ R)
    (n : ℕ) (hδ : 0 < δ) : 0 < roughErr d n p δ B R := by
  have := radPos p hb
  have := traceCoefPos hd hl hp 0 n
  unfold roughErr
  positivity

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma errWeighted (p m B : ℝ) (y z : S d) :
    W m B y z * distanceErr p B y z =
    10 * radiusU p B * W (m-growth p) B y z := by
  rw [distanceErr,sub_eq_add_neg,← Wmul m (-(growth p))]
  ring

lemma siteInt (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (ho : Opt (2*p) x) (hb : 0 < B)
    (hc : Cover x B) (hr : 0 ≤ R) (hz : anchor x p B z = R*meanK d p-c)
    (n : ℕ) (ha : (d:ℝ)<2*indexP p n) (hδ : 0 < δ) (m : ℝ) :
    (∫ y, coarseFn p m δ B n (particles x) R c z y ∂particles x) ≤
    roughErr d n p δ B R * disk (particles x) (m-growth p) B z := by
  rw [particlesInt,disk,particlesInt,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold coarseFn
  apply (mul_le_mul_of_nonneg_left (siteBound hd hl hp ho hb hc hr hz n ha hδ i) (Wpos m B (x i) z).le).trans
  rw [mul_add,mul_add,errWeighted]
  have hu := Wanti (t:=B) (sub_le_self m (growthPos p)) (x i) z
  have h1 := mul_le_mul_of_nonneg_right hu (mul_nonneg (radPos p hb).le (abs_nonneg (regular p (δ^2) 0 n)))
  have h2 := mul_le_mul_of_nonneg_right hu
    (mul_nonneg hr (mul_nonneg (traceCoefPos hd hl hp 0 n).le
      (Real.rpow_pos_of_pos (mul_pos hδ hb) ((d:ℝ)-2*p)).le))
  unfold roughErr
  linarith

lemma weightedErrInt (hd : 2 ≤ d) (hl : -1 < p) (ho : Opt (2*p) x)
    (hb : 0 < B) (hc : Cover x B) (hp : 2*p < d) (m : ℝ) (z : S d) :
    weightedMass m B (fieldF x p B z) z ≤
      (∫ y, W m B y z * fieldF x p B z y ∂sigma d) +
        20 * radiusU p B * disk (sigma d) (m-growth p) B z := by
  have hi := fieldInt hd hp x B z
  have hw := frozeRight (Wcont m B) z
  unfold weightedMass disk
  rw [← integral_const_mul,← integral_add (continuousTimes hw hi)
    ((Wint (sigma d) _ _ z).const_mul (20 * radiusU p B))]
  apply integral_mono_ae (continuousTimes hw hi.abs)
    ((continuousTimes hw hi).add ((Wint (sigma d) _ _ z).const_mul (20 * radiusU p B)))
  filter_upwards [fieldLow hd hl ho hb hc z] with y hy
  have h := mul_le_mul_of_nonneg_left hy (Wpos m B y z).le
  dsimp
  linarith [errWeighted p m B y z]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


def traceLoss (d n : ℕ) (p m t : ℝ) := (2:ℝ)^m * traceCoef d p m n * t^((d:ℝ)-2*p)

omit [NeZero N] in
lemma intApprox (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (n : ℕ)
    (ha : (d:ℝ) < 2*(indexP p n-m)) (ht : 0 < t) (hb : t ≤ B) (x : Fin N → S d) (z : S d) :
    (∫ y, W m B y z * Utotal p x y ∂sigma d) ≤
    (∫ y, W m B y z * (∑ i, regularK p n t y (x i)) ∂sigma d) +
    traceLoss d n p m t * disk (particles x) m B z := by
  have hw := frozeRight (Wcont m B) z
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := cont_int (μ:=sigma d) (hw.mul (regRcont p (x i) n ht))
  rw [Utotal,potSwap _ hd hp hw,particlesInt,disk,particlesInt,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  erw [integral_finsetSum _ hi]
  simp only [Pi.mul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := traceFinal hd hl hp hm n ha hw
    (mul_nonneg (Real.rpow_pos_of_pos two_pos m).le (Wpos m B (x i) z).le)
    (z:=x i) (fun y => by
      rw [mul_right_comm]
      exact Wother hm (ht.trans_le hb) y (x i) z) ht hb
  apply he.trans
  unfold weightedTrace traceLoss
  exact le_of_eq (by ring)

lemma fieldApprox (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (n : ℕ)
    (ha : (d:ℝ) < 2*(indexP p n-m)) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hb : 0 < B)
    (hr : 0 ≤ R) (hz : anchor x p B z = R*meanK d p-c) :
    (∫ y, W m B y z * fieldF x p B z y ∂sigma d) ≤
    (∫ y, coarseFn p m δ B n (particles x) R c z y ∂sigma d) +
    traceLoss d n p m (δ*B) * disk (particles x) m B z := by
  have ht := mul_pos hδ hb
  have he := intApprox hd hl hp hm n ha ht (mul_le_of_le_one_left hb.le hδ') x z
  have hw := frozeRight (Wcont m B) z
  have hi : Continuous (fun y => ∑ i, regularK p n (δ*B) y (x i)) :=
    continuous_finsetSum _ (fun i _ => regRcont p (x i) n ht)
  have h1 := cont_int (μ:=sigma d) (hw.mul hi)
  have h2 := (Wint (sigma d) m B z).mul_const (anchor x p B z)
  have h3 := (Wint (sigma d) m B z).mul_const (R * (meanK d p - traceR d p n (δ*B)))
  unfold fieldF coarseFn
  simp_rw [smExpand hr hz,mul_add,mul_sub _ _ (anchor x p B z)]
  have h4 := continuousTimes hw (potInt (particles x) hd hp)
  have hh : 0 ≤ R * (meanK d p - traceR d p n (δ*B)) :=
    mul_nonneg hr (sub_nonneg.mpr (traceBelow hd hl hp n ht))
  erw [integral_sub h4 h2,integral_add (h1.sub h2) h3,integral_sub h1 h2]
  simp only [Pi.mul_apply]
  unfold Utotal at he
  linarith [integral_nonneg (μ:=sigma d) (fun y => mul_nonneg (Wpos m B y z).le hh)]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


def expense (d n : ℕ) (p m δ B R : ℝ) :=
  roughErr d n p δ B R + R * traceLoss d n p m (δ*B) + 20 * radiusU p B

lemma fineUpper (h : Params d p (growth p) m 2) (ho : Opt (2*p) x)
    (hb : 0 < B) (hc : Cover x B) (hr : 0 ≤ R) (hz : anchor x p B z = R*meanK d p-c)
    (n : ℕ) (ha : (d:ℝ) < 2*(indexP p n-m)) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    R * weightedMass m B (fieldF x p B z) z +
      dual (particles x) (flat d R) (coarseFn p m δ B n (particles x) R c z) ≤
    expense d n p m δ B R *
      (disk (particles x) (m-growth p) B z + disk (flat d R) (m-growth p) B z) := by
  have h1 := siteInt h.hd h.lo h.hi ho hb hc hr hz n (by linarith [h.hm]) hδ m
  have h2 := weightedErrInt h.hd h.lo ho hb hc h.hi m z
  have h3 := fieldApprox h.hd h.lo h.hi h.hm n ha hδ hδ' hb hr hz
  have hh : disk (flat d R) (m-growth p) B z = R * disk (sigma d) (m-growth p) B z := flatInt hr _
  have hs := diskDecr (sub_le_self m (growthPos p)) B (particles x) z
  have hp := roughPos h.hd h.lo h.hi hb hr n hδ
  have hq : 0 ≤ traceLoss d n p m (δ*B) := by
    have := traceCoefPos h.hd h.lo h.hi m n
    unfold traceLoss
    positivity
  have hu := diskNN (flat d R) (m-growth p) B z
  have hv := diskNN (particles x) (m-growth p) B z
  rw [dual,flatInt hr]
  unfold expense
  have h4 := mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add_left (h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs hq) _)) _)) hr
  have hj := congrArg (fun a : ℝ => 20 * radiusU p B * a) hh
  linarith only [h1,h4,hj,mul_nonneg hp.le hu,mul_nonneg (mul_nonneg hr hq) hu,
    mul_nonneg (radPos p hb).le hv]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma tinyPow (ha : 0 < a) (hu : 0 < u) (he : 0 < ε) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ u ∧ C * δ^a ≤ ε := by
  have h : Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Real.zero_rpow ha.ne'] using (hh.rpow_const (p:=a) (Or.inr ha.le))
  have h' := h.const_mul C
  rw [mul_zero] at h'
  obtain ⟨δ,hδ,hδ'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and
    (h'.eventually (gt_mem_nhds he))).exists
  exact ⟨δ,hδ.1,hδ.2.le,hδ'.le⟩

lemma expensePos (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hb : 0 < B) (hr : 0 ≤ R)
    (m : ℝ) (n : ℕ) (hδ : 0 < δ) : 0 < expense d n p m δ B R := by
  have := roughPos hd hl hp hb hr n hδ
  have := traceCoefPos hd hl hp m n
  have := radPos p hb
  unfold expense traceLoss
  positivity

def tailCoef (d n : ℕ) (p m : ℝ) :=
  traceCoef d p 0 n + (2:ℝ)^m * traceCoef d p m n

lemma expenseEq (hd : 0 < δ) (hb : 0 < B) (d n : ℕ) (p m R : ℝ) :
    expense d n p m δ B R =
    ((30 + |regular p (δ^2) 0 n|) +
      tailCoef d n p m * δ^((d:ℝ)-2*p) * (R*B^d)) * radiusU p B := by
  have h : (δ*B)^((d:ℝ)-2*p) = δ^((d:ℝ)-2*p) * (B^d * radiusU p B) := by
    rw [Real.mul_rpow hd.le hb.le,sub_eq_add_neg,Real.rpow_add hb,Real.rpow_natCast,radiusU]
  unfold expense roughErr traceLoss tailCoef
  rw [h]
  ring

lemma expenseSmall (h : Params d p q m 2) (n : ℕ) (hu : 0 < u)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ δ A : ℝ, 0 < δ ∧ δ ≤ u ∧
      ∀ {N : ℕ} [NeZero N] {B R : ℝ}, 0 < B → R*B^d ≤ 2*countB d N B →
      A ≤ countB d N B → expense d n p m δ B R ≤ ε * levelB d N p η B := by
  have he' : 0 < ε*η := mul_pos he hη
  obtain ⟨δ,hd,hd',hh⟩ := tinyPow (sub_pos.mpr h.hi) hu
    (show 0 < ε*η / 4 by positivity) (tailCoef d n p m)
  refine ⟨δ,(30 + |regular p (δ^2) 0 n|) / (ε*η / 2),hd,hd',?_⟩
  intro N _ B R hb hr ha
  rw [div_le_iff₀ (half_pos he')] at ha
  have hp : 0 < tailCoef d n p m := by
    unfold tailCoef
    have := traceCoefPos h.hd h.lo h.hi 0 n
    have := traceCoefPos h.hd h.lo h.hi m n
    positivity
  rw [expenseEq hd hb,levelB,← mul_assoc ε]
  apply mul_le_mul_of_nonneg_right _ (radPos p hb).le
  have h1 := mul_le_mul_of_nonneg_left hr
    (mul_pos hp (Real.rpow_pos_of_pos hd ((d:ℝ)-2*p))).le
  have h2 := mul_le_mul_of_nonneg_right hh (countPos d N hb).le
  linarith only [ha,h1,h2]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma stageAbsorb {e D L : ℝ} (hd : 0 < D) (he : 0 < ε) (hm : 0 < M) (hr : 0 < R)
    (ht : M ≤ 2 * (R*b)) (ha : -((ε / 4)*V*M) ≤ a)
    (hu : R*L + a ≤ e*r) (he' : 0 < e) (he'' : e ≤ ε / (4*D) * V) (hr' : r ≤ D*M) :
    L ≤ ε*V*b := by
  have h1 := hu.trans ((mul_le_mul_of_nonneg_left hr' he'.le).trans
    (mul_le_mul_of_nonneg_right he'' (mul_pos hd hm).le))
  have hV : 0 < V := pos_of_mul_pos_right (he'.trans_le he'') (by positivity)
  have heq : ε / (4*D)*V*(D*M) = ε / 4*V*M := by field_simp
  rw [heq] at h1
  apply le_of_mul_le_mul_left _ hr
  linarith only [ha,h1,mul_le_mul_of_nonneg_left ht (mul_pos he hV).le]

lemma improve (h : Params d p (growth p) m 2) (k : ℕ) (hm : m = ((2^k:ℕ):ℝ)) (he : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ A : ℝ, ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {B : ℝ}, Opt (2*p) x →
      Backed x p → Stage x p m η B → A ≤ countB d N B →
      ∀ z, weightedMass m B (fieldF x p B z) z ≤ ε * levelB d N p η B * B^d := by
  obtain ⟨l,hl⟩ := h.largeIndex
  let n := l + (d+1)*2^k
  have hn : (d:ℝ) < 2*(indexP p n-m) := by
    have h' : (l:ℝ) ≤ n := by exact_mod_cast Nat.le_add_right l ((d+1)*2^k)
    unfold indexP at *
    linarith [h.hq]
  obtain ⟨u,η₀,hu,hu',hη₀,hη₀',hlow⟩ := h.fineLower n k hm (Nat.le_add_left _ _) (show 0 < ε / 4 by positivity)
  obtain ⟨D,hD,hbound⟩ := h.massBound
  refine ⟨η₀,hη₀,hη₀',?_⟩
  intro η hη hη'
  obtain ⟨δ,A,hδ,hδ',hsmall⟩ := expenseSmall h n hu (show 0 < ε / (4*D) by positivity) hη
  refine ⟨max A (10 / η),?_⟩
  intro N _ x B ho ha hs hA z
  obtain ⟨h1,h2⟩ := max_le_iff.mp hA
  rw [div_le_iff₀ hη,mul_comm] at h2
  obtain ⟨R,c,hz,hw⟩ := hs.makeSheet h ho ha h2 z
  have hb := hs.pos
  have hv := levelEq d N p η hb
  have hupp := fineUpper h ho hb hs.cover hw.bg.le hz n hn hδ (hδ'.trans hu')
  exact stageAbsorb hD he hw.mass hw.bg hw.lower
    (hlow hw (hv.le.trans (mul_le_mul_of_nonneg_right hη' hw.mass.le)) δ hδ hδ')
    hupp (expensePos h.hd h.lo h.hi hb hw.bg.le m n hδ) (hsmall hb hw.upper h1)
    (hbound hw (hv.le.trans (mul_le_of_le_one_left hw.mass.le (hη'.trans hη₀'))))

end CapScale
end
