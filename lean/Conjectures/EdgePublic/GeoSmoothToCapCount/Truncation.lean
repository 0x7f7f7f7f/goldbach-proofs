import Conjectures.EdgePublic.GeoSmoothToCapCount.Duality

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
variable {M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]


def traceR (d : ℕ) (p : ℝ) (n : ℕ) (t : ℝ) :=
  ∫ y, regularK p n t y (e0 d) ∂sigma d
lemma traceEq (p : ℝ) (n : ℕ) (t : ℝ) (z : S d) :
    (∫ y, regularK p n t y z ∂sigma d) = traceR d p n t :=
  radialEq (fun r => regular p (t^2) (r^2) n) z

lemma regAnti (hl : -1 < p) (n : ℕ) (x y : S d) :
    AntitoneOn (fun t => regularK p n t x y) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ ht => (regularK_deriv p n ht x y).continuousAt.continuousWithinAt
  · exact fun _ ht => (regularK_deriv p n (interior_subset ht) x y).differentiableAt.differentiableWithinAt
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(regularK_deriv p n ht' x y).deriv]
  have hs := slopeP_pos hl n
  unfold derivativeK powK
  rw [neg_mul, neg_mul, neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma traceLim (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (n : ℕ) :
    Tendsto (traceR d p n) (𝓝[>] 0) (𝓝 (radialMean d (K (2*p)))) := by
  let z := e0 d
  have hf := Kint hd z hp
  have hi := cont_int (μ:=sigma d) (regRcont p z n one_pos)
  refine tendsto_integral_filter_of_dominated_convergence
    (F:= fun t y => regularK p n t y z) (f:=fun y => K (2*p) (dist y z))
    (fun y => |K (2*p) (dist y z)| + |regularK p n 1 y z|) ?_ ?_ (hf.abs.add hi.abs) ?_
  · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht =>
      (regRcont p z n ht).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    filter_upwards [ae_ne_sphere hd z] with y hy
    rw [Real.norm_eq_abs,abs_le]
    have he := regAnti hl n y z ht.1 (Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num)) ht.2.le
    have hh := regularK_le p hl n t y z hy
    constructor <;> linarith [le_abs_self (K (2*p) (dist y z)), neg_le_abs (regularK p n 1 y z),
      abs_nonneg (K (2*p) (dist y z)),abs_nonneg (regularK p n 1 y z)]
  filter_upwards [ae_ne_sphere hd z] with y hy
  have hd' : 0 < (0:ℝ) + dist y z ^ 2 := by
    have := dist_pos.mpr hy
    positivity
  have hc : ContinuousAt (fun a => regular p a (dist y z ^ 2) n) 0 :=
    (regular_deriv p hd' n).continuousAt
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hh.pow 2
  rw [← regular_zero p _ (dist_pos.mpr hy) n]
  exact hc.tendsto.comp hs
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
variable {M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



def weightedTrace (g : S d → ℝ) (p : ℝ) (z : S d) (n : ℕ) (t : ℝ) :=
  ∫ y, g y * regularK p n t y z ∂sigma d

lemma weightedLimit (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (n : ℕ)
    (hg : Continuous g) (z : S d) :
    Tendsto (weightedTrace g p z n) (𝓝[>] 0) (𝓝 (∫ y, g y * K (2*p) (dist y z) ∂sigma d)) := by
  have hf := Kint hd z hp
  have hi := cont_int (μ:=sigma d) (regRcont p z n one_pos)
  refine tendsto_integral_filter_of_dominated_convergence
    (F:= fun t y => g y * regularK p n t y z) (f:=fun y => g y * K (2*p) (dist y z))
    (fun y => |g y| * (|K (2*p) (dist y z)| + |regularK p n 1 y z|)) ?_ ?_ (continuousTimes hg.abs (hf.abs.add hi.abs)) ?_
  · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht =>
      (hg.mul (regRcont p z n ht)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    filter_upwards [ae_ne_sphere hd z] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    have he := regAnti hl n y z ht.1 (Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num)) ht.2.le
    have hh := regularK_le p hl n t y z hy
    constructor <;> linarith [le_abs_self (K (2*p) (dist y z)), neg_le_abs (regularK p n 1 y z),
      abs_nonneg (K (2*p) (dist y z)),abs_nonneg (regularK p n 1 y z)]
  filter_upwards [ae_ne_sphere hd z] with y hy
  have hd' : 0 < (0:ℝ) + dist y z ^ 2 := by
    have := dist_pos.mpr hy
    positivity
  have hc : ContinuousAt (fun a => regular p a (dist y z ^ 2) n) 0 :=
    (regular_deriv p hd' n).continuousAt
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hh.pow 2
  rw [← regular_zero p _ (dist_pos.mpr hy) n]
  exact tendsto_const_nhds.mul (hc.tendsto.comp hs)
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



lemma weightedDeriv (hg : Continuous g) (p : ℝ) (z : S d) (n : ℕ) (ht : 0 < t) :
    HasDerivAt (weightedTrace g p z n) ((-2*slopeP p n) *
      (∫ x, g x * W (indexP p n) t x z ∂sigma d) / (t^(2*p)*t)) t := by
  apply (compactDeriv (sigma d) (fun u x => g x * regularK p n u x z)
      (fun u x => g x * (derivativeK p n u * powK u (indexP p n) x z))
      ht (fun _ hu => hg.mul (regRcont p z n hu)) (fun u hu => hg.mul
        ((continuous_const (y:=derivativeK p n u)).mul (frozeRight (continuousPowK hu (indexP p n)) z)))
      ((hg.comp continuous_snd).continuousOn.mul (derivCont p z n))
      (fun _ hu x => (regularK_deriv p n hu x z).const_mul (g x))).congr_deriv
  rw [eq_div_iff (by positivity), mul_comm _ (t^(2*p)*t), ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp
  have he := regDdisk ht n p x z
  unfold regD at he
  linear_combination (g x)*he

lemma scaleUp (ha : 0 ≤ m) (ht : 0 < t) (h : t ≤ B) (x y : S d) :
    W (-m) B x y ≤ W (-m) t x y := by
  unfold W weightR
  rw [neg_neg]
  exact Real.rpow_le_rpow (bracket_pos _).le
    (add_le_add le_rfl (pow_le_pow_left₀ (div_nonneg dist_nonneg (ht.trans_le h).le)
      (div_le_div_of_nonneg_left dist_nonneg ht h) 2)) ha

lemma weightedControl (hd : 2 ≤ d) (hm : 0 ≤ m) (ha : (d:ℝ) < 2*(a-m))
    (hg : Continuous g) (hL : 0 ≤ L) (hw : ∀ x, g x ≤ L * W (-m) B x z)
    (ht : 0 < t) (hb : t ≤ B) :
    (∫ x, g x * W a t x z ∂sigma d) ≤ L * (moment d (a-m) * t^d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Wupper hd ha ht z) hL)
  rw [← integral_const_mul]
  apply integral_mono (cont_int (hg.mul (frozeRight (Wcont a t) z)))
    ((cont_int (frozeRight (Wcont (a-m) t) z)).const_mul L)
  intro x
  have he := mul_le_mul_of_nonneg_right
    ((hw x).trans (mul_le_mul_of_nonneg_left (scaleUp hm ht hb x z) hL)) (Wpos a t x z).le
  rw [mul_assoc,Wmul,neg_add_eq_sub] at he
  exact he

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



def traceCoef (d : ℕ) (p m : ℝ) (n : ℕ) :=
  2*slopeP p n * moment d (indexP p n-m) / (d-2*p)

lemma traceCoefPos (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (m : ℝ) (n : ℕ) :
    0 < traceCoef d p m n := by
  unfold traceCoef
  exact div_pos (mul_pos (mul_pos two_pos (slopeP_pos hl n)) (moment_pos hd _)) (sub_pos.mpr hp)

lemma traceMono (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (n : ℕ)
    (ha : (d:ℝ) < 2*(indexP p n-m))
    (hg : Continuous g) (hL : 0 ≤ L) (hw : ∀ x, g x ≤ L * W (-m) B x z) :
    MonotoneOn (fun t => weightedTrace g p z n t +
      L * traceCoef d p m n * t^((d:ℝ)-2*p)) (Set.Ioc 0 B) := by
  have he (t : ℝ) (ht : 0 < t) := (weightedDeriv hg p z n ht).add
    ((Real.hasDerivAt_rpow_const (p:=(d:ℝ)-2*p) (Or.inl ht.ne')).const_mul (L * traceCoef d p m n))
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun t ht => (he t ht.1).continuousAt.continuousWithinAt
  · exact fun t ht => (he t (interior_subset ht).1).differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨h1,h2⟩ := interior_subset ht
  erw [(he t h1).deriv]
  rw [← neg_le_iff_add_nonneg', ← neg_div,div_le_iff₀ (by positivity)]
  have h := weightedControl hd hm ha hg hL hw h1 h2
  have heq : t ^ ((d:ℝ)-2*p-1) * (t^(2*p)*t) = t^d := by
    rw [← Real.rpow_add_one h1.ne',← Real.rpow_add h1,
      show (d:ℝ) - 2*p - 1 + (2*p+1) = d by ring,Real.rpow_natCast]
  have hh := mul_le_mul_of_nonneg_left h (mul_pos two_pos (slopeP_pos hl n)).le
  unfold traceCoef
  have hh' : (d:ℝ)-2*p ≠ 0 := (sub_pos.mpr hp).ne'
  rw [← mul_assoc (_ * (_ / _)) _ _, mul_assoc _ (t ^ _) _,heq]
  field_simp
  linarith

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



lemma traceFinal (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (hm : 0 ≤ m) (n : ℕ)
    (ha : (d:ℝ) < 2*(indexP p n-m))
    (hg : Continuous g) (hL : 0 ≤ L) (hw : ∀ x, g x ≤ L * W (-m) B x z)
    (ht : 0 < t) (hb : t ≤ B) :
    (∫ y, g y * CapScale.K (2*p) (dist y z) ∂sigma d) ≤
      weightedTrace g p z n t + L * traceCoef d p m n * t^((d:ℝ)-2*p) := by
  have hT : Tendsto (fun t : ℝ => t^((d:ℝ)-2*p)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      (hh.rpow_const (p:=(d:ℝ)-2*p) (Or.inr (sub_pos.mpr hp).le))
  have hs := (weightedLimit hd hl hp n hg z).add (hT.const_mul (L * traceCoef d p m n))
  rw [mul_zero,add_zero] at hs
  apply le_of_tendsto hs
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  exact traceMono hd hl hp hm n ha hg hL hw ⟨hu.1,hu.2.le.trans hb⟩ ⟨ht,hb⟩ hu.2.le

lemma traceBelow (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (n : ℕ) (ht : 0 < t) :
    traceR d p n t ≤ radialMean d (CapScale.K (2*p)) := by
  apply integral_mono_ae (cont_int (regRcont p (e0 d) n ht)) (Kint hd _ hp)
  exact (ae_ne_sphere hd (e0 d)).mono fun y hy => regularK_le p hl n t y _ hy

lemma traceAbove (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) (n : ℕ)
    (ha : (d:ℝ) < 2*indexP p n) (ht : 0 < t) :
    radialMean d (CapScale.K (2*p)) ≤ traceR d p n t + traceCoef d p 0 n * t^((d:ℝ)-2*p) := by
  have he := traceFinal hd hl hp (show (0:ℝ) ≤ 0 from le_rfl) n (by simpa using ha)
    (continuous_const (y:=(1:ℝ))) (show (0:ℝ) ≤ 1 by norm_num)
    (z:=e0 d) (fun x => by simp [W,weightR]) ht le_rfl
  simpa only [one_mul,weightedTrace,radialMean,traceR] using he

end CapScale
end
