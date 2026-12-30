import Conjectures.EdgePublic.GeoSmoothToCapCount.Quadrature

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def basic (p a : ℝ) := if 0 < p then a^(-p) else if p = 0 then -Real.log a / 2 else -(a^(-p))

def indexP (p : ℝ) (n : ℕ) := p + n + 1
def slopeP (p : ℝ) : ℕ → ℝ
  | 0 => if p = 0 then 1 / 2 else |p|
  | n+1 => slopeP p n / (n+1:ℝ) * indexP p n

def regular (p u v : ℝ) : ℕ → ℝ
  | 0 => basic p (u+v)
  | n+1 => regular p u v n + slopeP p n / (n+1:ℝ) * u^(n+1) * (u+v)^(-indexP p n)

lemma indexP_pos (hp : -1 < p) (n : ℕ) : 0 < indexP p n := by
  unfold indexP
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma slopeP_pos (hp : -1 < p) (n : ℕ) : 0 < slopeP p n := by
  induction n with
  | zero =>
    rw [slopeP]
    split
    · norm_num
    exact abs_pos.mpr (by assumption)
  | succ n ih =>
    rw [slopeP]
    exact mul_pos (div_pos ih (by positivity)) (indexP_pos hp n)

lemma regular_zero (p r : ℝ) (hr : 0 < r) (n : ℕ) : regular p 0 (r^2) n = K (2*p) r := by
  induction n with
  | zero =>
    have he : (r^2)^(-p) = r^(-(2*p)) := by
      rw [← Real.rpow_natCast_mul hr.le]; norm_num
    simp only [regular, zero_add, basic, K, he, Real.log_pow, mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2),
      mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
    split_ifs <;> ring
  | succ n ih => simp [regular, ih]

lemma basic_deriv (p : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (basic p) (-(slopeP p 0) * a ^ (-indexP p 0)) a := by
  unfold basic indexP
  simp only [slopeP, Nat.cast_zero, add_zero, neg_add']
  by_cases hp : p = 0
  · subst p
    simp only [lt_self_iff_false, ite_false, ite_true, neg_zero, zero_sub]
    apply ((Real.hasDerivAt_log ha.ne').neg.div_const 2).congr_deriv
    rw [Real.rpow_neg_one]; ring
  by_cases hp' : 0 < p
  · simp only [hp', ite_true, hp, ite_false, abs_of_pos hp']
    exact Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  have hn : p < 0 := lt_of_le_of_ne (le_of_not_gt hp') hp
  simp only [hp', hp, ite_false, abs_of_neg hn]
  apply (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ha.ne')).neg.congr_deriv
  ring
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


lemma regular_deriv (p : ℝ) {u v : ℝ} (h : 0 < u+v) (n : ℕ) :
    HasDerivAt (fun a => regular p a v n)
      (-(slopeP p n) * u^n * (u+v)^(-indexP p n)) u := by
  have hlin := (hasDerivAt_id' u).add_const v
  induction n with
  | zero =>
    simp only [regular, pow_zero, mul_one]
    apply ((basic_deriv p h).comp u hlin).congr_deriv
    ring
  | succ n ih =>
    simp only [regular]
    have hpow := hlin.rpow_const (p := -indexP p n) (Or.inl h.ne')
    apply (ih.add ((((hasDerivAt_id' u).pow (n+1)).const_mul (slopeP p n / (n+1:ℝ))).mul hpow)).congr_deriv
    have he : -indexP p (n+1) = -indexP p n - 1 := by unfold indexP; push_cast; ring
    simp only [slopeP, he, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring

def regularK (p : ℝ) (n : ℕ) (t : ℝ) (x y : S d) := regular p (t^2) (dist x y ^ 2) n
def derivativeK (p : ℝ) (n : ℕ) (t : ℝ) := -2 * t * slopeP p n * (t^2)^n

lemma regularK_deriv (p : ℝ) (n : ℕ) (ht : 0 < t) (x y : S d) :
    HasDerivAt (fun a => regularK p n a x y)
      (derivativeK p n t * powK t (indexP p n) x y) t := by
  have ha : 0 < t^2 + dist x y ^ 2 := by positivity
  apply ((regular_deriv p ha n).comp t ((hasDerivAt_id' t).pow 2)).congr_deriv
  unfold derivativeK powK
  norm_num
  ring

lemma regularK_le (p : ℝ) (hp : -1 < p) (n : ℕ) (t : ℝ) (x y : S d)
    (he : x ≠ y) : regularK p n t x y ≤ K (2*p) (dist x y) := by
  let v := dist x y ^ 2
  have hv : 0 < v := sq_pos_of_pos (dist_pos.mpr he)
  have hm : AntitoneOn (fun u => regular p u v n) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun u hu => (regular_deriv p (add_pos_of_nonneg_of_pos hu hv) n).continuousAt.continuousWithinAt
    · apply DifferentiableOn.mono _ interior_subset
      exact fun u hu => (regular_deriv p (add_pos_of_nonneg_of_pos hu hv) n).differentiableAt.differentiableWithinAt
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(regular_deriv p (add_pos_of_nonneg_of_pos hu' hv) n).deriv]
    have hh := slopeP_pos hp n
    rw [neg_mul, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  rw [← regular_zero p _ (dist_pos.mpr he) n]
  exact hm (Set.mem_Ici.mpr le_rfl) (sq_nonneg t) (sq_nonneg t)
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


variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → X → ℝ}

lemma compactDeriv (G H : ℝ → X → ℝ) (ht : 0 < t)
    (hg : ∀ u : ℝ, 0 < u → Continuous (G u)) (hh : ∀ u : ℝ, 0 < u → Continuous (H u))
    (hc : ContinuousOn (Function.uncurry H) (Set.Ioi 0 ×ˢ Set.univ))
    (hd : ∀ u : ℝ, 0 < u → ∀ x, HasDerivAt (fun v => G v x) (H u x) u) :
    HasDerivAt (fun u => ∫ x, G u x ∂μ) (∫ x, H t x ∂μ) t := by
  let S := Set.Icc (t / 2) (t+1)
  have hs : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hp {u} (hu : u ∈ S) : 0 < u := lt_of_lt_of_le (half_pos ht) hu.1
  have hu : S ×ˢ (Set.univ : Set X) ⊆ Set.Ioi (0:ℝ) ×ˢ Set.univ := fun _ h => ⟨hp h.1,h.2⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (hc.mono hu)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hg t ht).continuousOn
  have hi := Integrable.of_bound (μ:=μ) (hg t ht).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB x (Set.mem_univ _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := H) (bound := fun _ => C)
    hs ?_ hi (hh t ht).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · exact (eventually_mem_set.mpr hs).mono fun u h => (hg u (hp h)).aestronglyMeasurable
  · exact Eventually.of_forall fun x u h => hC (u,x) ⟨h,Set.mem_univ _⟩
  · exact Eventually.of_forall fun x u h => hd u (hp h) x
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


variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → X → ℝ}

variable (G H : ℝ → X → X → ℝ) (c : ℝ → ℝ) (ht : 0 < t)
    (hg : ∀ u : ℝ, 0 < u → Continuous (Function.uncurry (G u)))
    (hh : ∀ u : ℝ, 0 < u → Continuous (Function.uncurry (H u)))
    (hc : ContinuousOn (fun p : ℝ × X × X => c p.1 * H p.1 p.2.1 p.2.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hd : ∀ u : ℝ, 0 < u → ∀ x y, HasDerivAt (fun v => G v x y) (c u * H u x y) u)

include ht hg hh hc hd in
lemma quadratureDeriv :
    HasDerivAt (fun u => quadrature μ ν (G u)) (c t * quadrature μ ν (H t)) t := by
  have h := compactDeriv (μ.prod ν) (fun u => Function.uncurry (G u))
    (fun u p => c u * H u p.1 p.2) ht hg (fun u hu => continuous_const.mul (hh u hu))
    hc (fun u hu p => hd u hu p.1 p.2)
  have he : (∫ p : X × X, c t * H t p.1 p.2 ∂μ.prod ν) = c t * quadrature μ ν (H t) := by
    rw [integral_const_mul]
    exact congrArg _ (integral_prod _ (kernelIntegrable μ ν (hh t ht)))
  rw [he] at h
  apply h.congr_of_eventuallyEq
  exact (lt_mem_nhds ht).mono fun u hu => (integral_prod _ (kernelIntegrable μ ν (hg u hu))).symm

include ht hg hh hc hd in
lemma formDeriv :
    HasDerivAt (fun u => formQ μ ν (G u)) (c t * formQ μ ν (H t)) t := by
  apply (((quadratureDeriv μ μ G H c ht hg hh hc hd).sub (quadratureDeriv μ ν G H c ht hg hh hc hd)).sub
    ((quadratureDeriv ν μ G H c ht hg hh hc hd).sub (quadratureDeriv ν ν G H c ht hg hh hc hd))).congr_deriv
  unfold formQ
  ring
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


lemma regContinuous (p : ℝ) (n : ℕ) (ht : 0 < t) :
    Continuous (Function.uncurry (regularK (d:=d) p n t)) := by
  have hp (z : S d × S d) : 0 < t^2 + dist z.1 z.2 ^ 2 := by positivity
  have h : Continuous (fun z : S d × S d => t^2 + dist z.1 z.2 ^ 2) := by fun_prop
  induction n with
  | zero =>
    unfold Function.uncurry regularK
    simp only [regular, basic]
    by_cases h₁ : 0 < p
    · simp only [h₁, ite_true]
      exact h.rpow_const (fun z => Or.inl (hp z).ne')
    simp only [h₁, ite_false]
    by_cases h₂ : p = 0
    · simp only [h₂, ite_true]
      exact ((h.log (fun z => (hp z).ne')).neg).div_const 2
    simp only [h₂, ite_false]
    exact (h.rpow_const (fun z => Or.inl (hp z).ne')).neg
  | succ n ih =>
    exact ih.add (continuous_const.mul (h.rpow_const (fun z => Or.inl (hp z).ne')))

def locR (p : ℝ) (n m : ℕ) (B : ℝ) (z : S d) (t : ℝ) (x y : S d) :=
  weight m B z x * regularK p n t x y

def locP (p : ℝ) (n m : ℕ) (B : ℝ) (z : S d) (t : ℝ) (x y : S d) :=
  weight m B z x * powK t (indexP p n) x y

lemma locDerivCont (p : ℝ) (n m : ℕ) {B : ℝ} (hB : 0 < B) (z : S d) :
    ContinuousOn (fun a : ℝ × S d × S d => derivativeK p n a.1 * locP p n m B z a.1 a.2.1 a.2.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have h : Continuous (fun a : ℝ × S d × S d => derivativeK p n a.1 * weight m B z a.2.1) :=
    Continuous.mul (show Continuous (fun a : ℝ × S d × S d => derivativeK p n a.1) by unfold derivativeK; fun_prop)
      ((continuousWeight hB m z).comp continuous_snd.fst)
  unfold locP powK
  simp only [← mul_assoc]
  have hc : Continuous (fun a : ℝ × S d × S d => a.1^2 + dist a.2.1 a.2.2 ^ 2) := by fun_prop
  exact h.continuousOn.mul (hc.continuousOn.rpow_const (fun a ha => Or.inl
    (show a.1^2 + dist a.2.1 a.2.2 ^ 2 ≠ 0 by
      have : 0 < a.1 := ha.1
      positivity)))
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


variable (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
lemma regDeriv (p : ℝ) (n m : ℕ) {B : ℝ} (hB : 0 < B) (z : S d) (ht : 0 < t) :
    HasDerivAt (fun u => formQ μ ν (locR p n m B z u))
      (derivativeK p n t * formQ μ ν (locP p n m B z t)) t := by
  refine formDeriv μ ν (locR p n m B z) (locP p n m B z) (derivativeK p n) ht
    ?_ ?_ (locDerivCont p n m hB z) ?_
  · exact fun u hu => ((continuousWeight hB m z).comp continuous_fst).mul (regContinuous p n hu)
  · exact fun u hu => ((continuousWeight hB m z).comp continuous_fst).mul (continuousPowK hu (indexP p n))
  intro u hu x y
  apply ((regularK_deriv p n hu x y).const_mul (weight m B z x)).congr_deriv
  unfold locP
  ring

theorem cutoffMono (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : S d) (p B a b : ℝ) (n : ℕ), -1 < p → 0 < a → a ≤ b → C*b ≤ B →
      (d+1)*2^k ≤ n →
      formQ μ ν (locR p n (2^k) B z b) ≤ formQ μ ν (locR p n (2^k) B z a) := by
  obtain ⟨C,hc,h⟩ := localIntegral d k
  refine ⟨C,hc,?_⟩
  intro z p B a b n hp ha hab hb hn
  have hc' : 0 < C := by linarith
  have hB : 0 < B := (mul_pos hc' (ha.trans_le hab)).trans_le hb
  have hder := fun {u} (hu : u ∈ Set.Icc a b) => regDeriv μ ν p n (2^k) hB z (ha.trans_le hu.1)
  have hm : AntitoneOn (fun u => formQ μ ν (locR p n (2^k) B z u)) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun _ hu => (hder hu).continuousAt.continuousWithinAt
    · exact fun _ hu => (hder (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have hu' : u ∈ Set.Icc a b := interior_subset hu
    have hut := ha.trans_le hu'.1
    rw [(hder hu').deriv]
    apply mul_nonpos_of_nonpos_of_nonneg
    · have hs := slopeP_pos hp n
      unfold derivativeK
      rw [neg_mul, neg_mul, neg_mul]
      exact neg_nonpos.mpr (by positivity)
    have he : (((d+1)*2^k:ℕ):ℝ) ≤ indexP p n := by
      unfold indexP
      linarith [Nat.cast_le (α:=ℝ) |>.mpr hn]
    exact h u B (indexP p n) hut ((mul_le_mul_of_nonneg_left hu'.2 hc'.le).trans hb) he z μ ν
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
end CapScale
end
