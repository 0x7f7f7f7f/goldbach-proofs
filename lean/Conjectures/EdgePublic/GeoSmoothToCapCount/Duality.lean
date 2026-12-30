import Conjectures.EdgePublic.GeoSmoothToCapCount.Transport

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


def Test (r b B L : ℝ) (z : S d) (g : S d → ℝ) : Prop :=
  Continuous g ∧ (∀ x, |g x| ≤ L * W r B x z) ∧ ∀ x y, |g x - g y| ≤
    L * (dist x y / B) * W (-b) B x y * W r B y z

lemma Wother {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (x y z : S d) :
    W a t x z ≤ (2:ℝ)^a * W (-a) t x y * W a t y z := by
  have he := Wtriangle ha ht y x z
  rw [Wcomm a t y x] at he
  have hh := mul_le_mul_of_nonneg_left he (Wpos (-a) t x y).le
  rw [← mul_assoc, Wmul, neg_add_cancel, show W 0 t x y = 1 by simp [W,weightR], one_mul] at hh
  linarith only [hh]

lemma Wpair {a : ℝ} (ht : 0 < t) (x y z : S d) :
    W a t x z + W a t y z ≤ ((2:ℝ)^|a|+1) * W (-|a|) t x y * W a t y z := by
  have hh : W a t x z ≤ (2:ℝ)^|a| * W (-|a|) t x y * W a t y z := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
      exact Wother h ht x y z
    rw [abs_of_nonpos h,neg_neg]
    simpa only [neg_neg] using Wgrow (neg_nonneg.mpr h) ht x y z
  linarith only [hh,mul_le_mul_of_nonneg_right (Wge (t:=t) (abs_nonneg a) x y) (Wpos a t y z).le]

lemma Wramp {r : ℝ} (ht : 0 < t) (x y : S d) :
    dist x y / t * W r t x y ≤ W (r-1 / 2) t x y := by
  have h : dist x y / t ≤ W (-1 / 2) t x y := by
    simpa only [pow_one,Nat.cast_one, W,weightR,neg_div,neg_neg] using
      bracketMajor 1 (show 0 ≤ dist x y / t by positivity)
  apply (mul_le_mul_of_nonneg_right h (Wpos _ _ _ _).le).trans
  rw [Wmul, show -1 / 2 + r = r - 1 / 2 by ring]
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


def variationC (m q : ℝ) := (m+1)*((2:ℝ)^m+1)*((2:ℝ)^q+1)
lemma variationC_ge (hm : 0 ≤ m) (q : ℝ) : 1 ≤ variationC m q :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by
    exact le_add_of_nonneg_left (by positivity))) (le_add_of_nonneg_left (by positivity))

lemma buildTest (hm : 0 ≤ m) (hq : 0 ≤ q) (ht : 0 < B) (z : S d) {L : ℝ} (hl : 0 ≤ L)
    {g : S d → ℝ} (hc : Continuous g) (hg : ∀ x, |g x| ≤ L * W (-q) B x z)
    (hv : ∀ x y, |g x - g y| ≤ L * (dist x y / B) * (W (-q) B x z + W (-q) B y z)) :
    Test (m-q) (m+q) B (variationC m q * L) z (fun x => W m B x z * g x) := by
  refine ⟨(frozeRight (Wcont m B) z).mul hc,?_,?_⟩
  · intro x
    rw [abs_mul, abs_of_pos (Wpos _ _ _ _)]
    apply (mul_le_mul_of_nonneg_left (hg x) (Wpos _ _ _ _).le).trans
    rw [mul_left_comm, Wmul, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl (variationC_ge hm q)) (Wpos _ _ _ _).le
  intro x y
  dsimp only
  let D := dist x y / B
  let M := W m B x z + W m B y z
  let E' := W (-q) B x z + W (-q) B y z
  have hD : 0 ≤ D := by unfold D; positivity
  have hM := add_pos (Wpos m B x z) (Wpos m B y z)
  have hE := add_pos (Wpos (-q) B x z) (Wpos (-q) B y z)
  have h₁ : W m B x z * |g x - g y| ≤ M * (L * D * E') :=
    mul_le_mul (le_add_of_nonneg_right (Wpos _ _ _ _).le) (hv x y) (abs_nonneg _) hM.le
  have h₂ : |W m B x z - W m B y z| * |g y| ≤ m * D * M * (L * E') :=
    mul_le_mul (Wmove hm ht x y z) ((hg y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Wpos _ _ _ _).le) hl)) (abs_nonneg _) (mul_nonneg (mul_nonneg hm hD) hM.le)
  have h₃ : |W m B x z * g x - W m B y z * g y| ≤ (m+1)*L*D*(M*E') := by
    rw [show W m B x z * g x - W m B y z * g y = W m B x z * (g x-g y) +
      (W m B x z - W m B y z) * g y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (Wpos _ _ _ _)]
    linarith only [h₁,h₂]
  have a := Wpair (a:=m) ht x y z
  have b := Wpair (a:=-q) ht x y z
  rw [abs_of_nonneg hm] at a
  rw [abs_neg, abs_of_nonneg hq] at b
  apply h₃.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul a b hE.le (hM.le.trans a)) (by positivity :
    0 ≤ (m+1)*L*D)).trans
  unfold variationC
  rw [neg_add, ← Wmul,sub_eq_add_neg, ← Wmul]
  exact le_of_eq (by unfold D; ring)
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


lemma compact_param (μ : Measure (S d)) [IsFiniteMeasure μ] {g : S d → S d → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun y => ∫ x, g x y ∂μ) := by
  have hc : Continuous (Function.uncurry (fun y x => g x y)) := hg.comp continuous_swap
  have he := continuous_parametric_integral_of_continuous (μ:=μ) hc isCompact_univ
  rw [Measure.restrict_univ] at he
  exact he

lemma smR_cont (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p c : ℝ) (n : ℕ) (ht : 0 < t) : Continuous (fun z => smR μ ν p c z n t) :=
  ((compact_param μ (regContinuous p n ht)).sub (compact_param ν (regContinuous p n ht))).add
    continuous_const

variable {g : S d → ℝ} {x z : S d} {a b r L : ℝ}
lemma Test.near (h : Test r b B L z g) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hB : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (x y : S d) :
    W a (u*B) x y * |g x - g y| ≤
      (L*u*W r B y z) * W (a-b-1 / 2) (u*B) x y := by
  have ht := mul_pos hu hB
  have h₁ := Wscale hB hb hu hu' x y
  have he : W (-b) B x y ≤ W (-b) (u*B) x y := by
    have hh {v} : W (-b) v x y = (W b v x y)⁻¹ := by
      unfold W weightR
      rw [Real.rpow_neg (bracket_pos _).le (-b)]
    rw [hh,hh]
    exact inv_anti₀ (Wpos _ _ _ _) h₁
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hL (div_nonneg (dist_nonneg (x:=x) (y:=y)) hB.le))
  apply (mul_le_mul_of_nonneg_left ((h.2.2 x y).trans (mul_le_mul_of_nonneg_right h₂
    (Wpos _ _ _ _).le)) (Wpos a _ _ _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Wramp ht x y)
    (mul_nonneg (mul_nonneg hL hu.le) (Wpos _ _ _ _).le))
  rw [show W (a-b) (u*B) x y = W a (u*B) x y * W (-b) (u*B) x y from (Wmul _ _ _ _ _).symm]
  apply le_of_eq
  field_simp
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


def w0 (d : ℕ) (a t : ℝ) := disk (sigma d) a t (e0 d)
lemma diskEq (a t : ℝ) (y : S d) : disk (sigma d) a t y = w0 d a t := by
  exact radialEq (weightR a t) y

lemma Test.atPoint (h : Test r b B L z g) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hB : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-b-1 / 2))
    (y : S d) :
    |(∫ x, W a (u*B) x y * g x ∂sigma d) - w0 d a (u*B) * g y| ≤
      (L*u*moment d (a-b-1 / 2)*(u*B)^d) * W r B y z := by
  have hg := h.1.integrable_of_hasCompactSupport (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  rw [← diskEq _ _ y]
  unfold disk
  rw [← integral_mul_const, ← integral_sub (continuousTimes (frozeRight (Wcont _ _) _) hg)
    ((Wint _ _ _ _).mul_const _)]
  apply abs_integral_le_integral_abs.trans
  have ht := mul_pos hu hB
  have hi := Wupper hd ha ht y
  have hn := mul_nonneg (mul_nonneg hL hu.le) (Wpos r B y z).le
  calc
    _ ≤ ∫ x, (L*u*W r B y z) * W (a-b-1 / 2) (u*B) x y ∂sigma d := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((Wint _ _ _ _).const_mul _)
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [← mul_sub, abs_mul,abs_of_pos (Wpos _ _ _ _)]
      exact h.near hL hb hB hu hu' x y
    _ ≤ _ := by
      rw [integral_const_mul]
      linarith only [mul_le_mul_of_nonneg_left hi hn]

lemma diskCont (μ : Measure (S d)) [IsFiniteMeasure μ] (a t : ℝ) : Continuous (disk μ a t) :=
  compact_param μ (Wcont a t)

lemma diskIdentity (μ : Measure (S d)) [IsFiniteMeasure μ] (a t : ℝ) (hg : Continuous g) :
    (∫ x, disk μ a t x * g x ∂sigma d) =
    ∫ y, (∫ x, W a t x y * g x ∂sigma d) ∂μ := by
  unfold disk
  have he (x : S d) : (∫ y, W a t y x ∂μ) * g x = ∫ y, W a t x y * g x ∂μ := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => congrArg (· * g x) (Wcomm a t y x))
  simp_rw [he]
  apply integral_integral_swap
  exact kernelIntegrable _ _
    (g:=fun x y => W a t x y * g x) ((Wcont a t).mul (hg.comp continuous_fst))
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


lemma cont_int {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def pairing (μ : Measure (S d)) (a t : ℝ) (g : S d → ℝ) :=
  ∫ x, disk μ a t x * g x ∂sigma d

lemma Test.error (h : Test r b B L z g) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hB : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-b-1 / 2))
    (μ : Measure (S d)) [IsFiniteMeasure μ] :
    |pairing μ a (u*B) g - w0 d a (u*B) * (∫ y, g y ∂μ)| ≤
      (L*u*moment d (a-b-1 / 2)*(u*B)^d) * disk μ r B z := by
  have hi := kernelIntegrable (sigma d) μ (g:=fun x y => W a (u*B) x y * g x)
    ((Wcont a (u*B)).mul (h.1.comp continuous_fst))
  unfold pairing
  rw [diskIdentity μ a _ h.1, disk, ← integral_const_mul,
    ← integral_sub (f:=fun y => ∫ x, W a (u*B) x y * g x ∂sigma d) hi.integral_prod_right ((cont_int h.1).const_mul _), ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((Wint _ _ _ _).const_mul _) (Eventually.of_forall fun y => h.atPoint hL hb hB hu hu' hd ha y)

lemma Test.pair (h : Test r b B L z g) (hL : 0 ≤ L) (hB : 0 < B) (hd : 2 ≤ d)
    (hr : (d:ℝ) < 2*(r-q)) (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Y : ℝ} (hY : 0 ≤ Y) (he : ∀ x, |disk μ a t x - disk ν a t x| ≤ Y * W (-q) B x z) :
    |pairing μ a t g - pairing ν a t g| ≤ Y * L * (moment d (r-q)*B^d) := by
  unfold pairing
  rw [← integral_sub (f:=fun x => disk μ a t x * g x) (g:=fun x => disk ν a t x * g x) (cont_int ((diskCont μ a t).mul h.1)) (cont_int ((diskCont ν a t).mul h.1))]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Wupper hd hr hB z) (mul_nonneg hY hL))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ((Wint _ _ _ _).const_mul _)
  refine Eventually.of_forall fun x => ?_
  simp only [← sub_mul, abs_mul]
  apply (mul_le_mul (he x) (h.2.1 x) (abs_nonneg _) (mul_nonneg hY (Wpos _ _ _ _).le)).trans
  rw [sub_eq_add_neg, ← Wmul]
  exact le_of_eq (by ring)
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


variable (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
def dual (μ ν : Measure (S d)) (g : S d → ℝ) := (∫ y, g y ∂μ) - ∫ y, g y ∂ν
lemma Test.estimate (h : Test r b B L z g) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hB : 0 < B) (hB' : B ≤ 2) (hu : 0 < u) (hu' : u ≤ 1) (hd : 2 ≤ d)
    (ha : (d:ℝ) < 2*(a-b-1 / 2)) (hr : (d:ℝ) < 2*(r-q))
    {K M Y : ℝ} (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hk : disk μ r B z + disk ν r B z ≤ K * M)
    (he : ∀ x, |disk μ a (u*B) x - disk ν a (u*B) x| ≤ Y * M * u^d * W (-q) B x z) :
    lowMoment d a * |dual μ ν g| ≤
    (u * moment d (a-b-1 / 2) * K + Y * moment d (r-q)) * L * M := by
  have ht := mul_pos hu hB
  have hta := Wlow hd (show 0 ≤ a by linarith [Nat.cast_nonneg (α:=ℝ) d]) ht
    ((mul_le_of_le_one_left hB.le hu').trans hB') (e0 d)
  have hW : 0 ≤ w0 d a (u*B) := diskNN _ _ _ _
  have h₁ := h.error hL hb hB hu hu' hd ha μ
  have h₂ := h.error hL hb hB hu hu' hd ha ν
  have h₃ := h.pair hL hB hd hr μ ν (by positivity : 0 ≤ Y*M*u^d) he
  have h₄ := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ L*u*moment d (a-b-1 / 2)*(u*B)^d by
      have := moment_pos hd (a-b-1 / 2)
      positivity)
  apply le_of_mul_le_mul_left _ (pow_pos ht d)
  have h₅ : (u*B)^d * (lowMoment d a * |dual μ ν g|) ≤ |w0 d a (u*B) * dual μ ν g| := by
    rw [abs_mul, abs_of_nonneg hW, ← mul_assoc,mul_comm ((u*B)^d)]
    exact mul_le_mul_of_nonneg_right hta (abs_nonneg _)
  apply h₅.trans
  unfold dual
  rw [abs_le]
  rw [mul_pow] at h₁ h₂ h₄ ⊢
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,h₄]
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


def flat (d : ℕ) (R : ℝ) := ENNReal.ofReal R • sigma d
instance flatFinite (d : ℕ) (R : ℝ) : IsFiniteMeasure (flat d R) := by
  unfold flat
  constructor
  simp

lemma flatInt {R : ℝ} (hr : 0 ≤ R) (f : S d → ℝ) :
    (∫ x, f x ∂flat d R) = R * ∫ x, f x ∂sigma d := by
  rw [flat, integral_smul_measure, ENNReal.toReal_ofReal hr,smul_eq_mul]

lemma flatMass {R : ℝ} (hr : 0 ≤ R) {a : ℝ} (hd : 2 ≤ d) (ha : (d:ℝ)<2*a)
    (ht : 0 < t) (x : S d) : disk (flat d R) a t x ≤ R * (moment d a * t^d) := by
  unfold disk
  rw [flatInt hr]
  exact mul_le_mul_of_nonneg_left (Wupper hd ha ht x) hr

structure Params (d : ℕ) (p q m K : ℝ) : Prop where
  hd : 2 ≤ d
  lo : -1 < p
  hi : 2*p < d
  hq : 0 ≤ q
  hq' : q ≤ 1
  decay : (d:ℝ) < 2*(d-p-q)
  wide : 2*(d:ℝ)+5 ≤ m
  hK : 1 ≤ K

structure Sheet (p q m K B V M : ℝ) (μ : Measure (S d)) (R c : ℝ) (z : S d)
    (f : S d → S d → ℝ) : Prop where
  ar : Params d p q m K
  localH : Localized m q B V f
  hs : f z = pressure μ (flat d R) p c
  adj : Adjusted μ (flat d R) p c
  mass : 0 < M
  bg : 0 < R
  upper : R*B^d ≤ K*M
  lower : M ≤ K*(R*B^d)

variable {K : ℝ}
lemma Params.hd' (h : Params d p q m K) : (2:ℝ) ≤ d := by exact_mod_cast h.hd
lemma Params.hm (h : Params d p q m K) : 0 ≤ m := by linarith [h.wide,h.hd']
lemma Params.base (h : Params d p q m K) : (d:ℝ)<2*indexP p d := by
  unfold indexP
  linarith [h.lo,h.hd']
lemma Params.margin (h : Params d p q m K) : indexP p d ≤ m-q := by
  unfold indexP
  linarith [h.hi,h.hd',h.wide,h.hq']
lemma Params.pos (h : Params d p q m K) : 0 < K := lt_of_lt_of_le zero_lt_one h.hK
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


lemma Params.difference (h : Params d p q m K) (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B V M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
      {z : S d} {f : S d → S d → ℝ}, Sheet p q m K B V M μ R c z f →
        ∀ x, |disk μ (indexP p n) (u*B) x - disk (flat d R) (indexP p n) (u*B) x| ≤
          C * (V*B^(2*p)) * W (-q) B x z := by
  obtain ⟨C,hc,he⟩ := diskControl n h.hd h.lo h.hi
  have hh := spreadC_pos h.hd h.hi m q hu
  refine ⟨C * u^(2*p) * spreadC d p m q u,by positivity,?_⟩
  intro B V M R c μ _ z f hw x
  have hB := hw.localH.pos
  have h₁ := he μ (flat d R) c hw.adj x (u*B) (mul_pos hu hB)
  rw [← hw.hs,Real.mul_rpow hu.le hB.le] at h₁
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (hw.localH.spread h.hi h.decay hu hu' x z) (by positivity :
    0 ≤ C * (u^(2*p)*B^(2*p)))).trans
  exact le_of_eq (by ring)

lemma diskDecr {a a' : ℝ} (he : a ≤ a') (B : ℝ) (μ : Measure (S d)) [IsFiniteMeasure μ] (z : S d) :
    disk μ a' B z ≤ disk μ a B z :=
  integral_mono (Wint _ _ _ _) (Wint _ _ _ _) (fun x => Wanti he x z)

lemma Params.massBound (h : Params d p q m K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B V M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
      {z : S d} {f : S d → S d → ℝ}, Sheet p q m K B V M μ R c z f →
      V*B^(2*p) ≤ M → disk μ (m-q) B z + disk (flat d R) (m-q) B z ≤ D*M := by
  obtain ⟨C,hc,he⟩ := h.difference d one_pos le_rfl
  have hp := moment_pos h.hd (indexP p d)
  have hk := h.pos
  refine ⟨C + 2*(K*moment d (indexP p d)),by positivity,?_⟩
  intro B V M R c μ _ z f hw hv
  have h₁ := he hw z
  simp [W,weightR,bracket] at h₁
  have h₂ := flatMass hw.bg.le h.hd h.base hw.localH.pos z
  linarith only [diskDecr h.margin B μ z,diskDecr h.margin B (flat d R) z,
    (abs_le.mp h₁).2, h₂,mul_le_mul_of_nonneg_right hw.upper hp.le,
    mul_le_mul_of_nonneg_left hv hc.le]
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


def coarseFn (p m u B : ℝ) (n : ℕ) (μ : Measure (S d)) (R c : ℝ) (z x : S d) :=
  W m B x z * smR μ (flat d R) p c x n (u*B)

lemma Params.makeTest (h : Params d p q m K) (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B V M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
      {z : S d} {f : S d → S d → ℝ}, Sheet p q m K B V M μ R c z f →
      Test (m-q) (m+q) B (C*V) z (coarseFn p m u B n μ R c z) := by
  obtain ⟨H,hH,hR⟩ := reconstructR d n h.hd h.hi
  obtain ⟨C,hc,h₁⟩ := smooth_bound h.hd h.hi hH
  obtain ⟨D,hd,h₂⟩ := smooth_move h.hd h.hi hH
  let S₁ := spreadC d p m q u
  have hs : 0 < S₁ := spreadC_pos h.hd h.hi m q hu
  let L := (C + D / u) * S₁
  have hl : 0 < L := by unfold L; positivity
  have hv := lt_of_lt_of_le zero_lt_one (variationC_ge h.hm q)
  refine ⟨variationC m q * L, mul_pos hv hl,?_⟩
  intro B V M R c μ _ z f hw
  have hb := hw.localH.pos
  have ht := mul_pos hu hb
  have hn := hw.localH.nn
  have hk := hw.localH.int z
  have he (x : S d) : smR μ (flat d R) p c x n (u*B) = smoothF H (f z) x (u*B) := by
    rw [hw.hs,hR μ _ c hw.adj x _ ht]
  have hm (x : S d) : A p (u*B) (f z) x ≤ S₁ * V * W (-q) B x z :=
    hw.localH.spread h.hi h.decay hu hu' x z
  rw [mul_assoc]
  apply buildTest h.hm h.hq hb z (mul_nonneg hl.le hn) (smR_cont μ (flat d R) p c n ht)
  · intro x
    rw [he]
    apply (h₁ hk x _ ht).trans
    apply (mul_le_mul_of_nonneg_left (hm x) hc.le).trans
    unfold L
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (div_pos hd hu).le hs.le) hn) (Wpos (-q) B x z).le]
  intro x y
  rw [he,he]
  apply (h₂ hk x y _ ht).trans
  have he' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (hm x) (hm y))
    (div_nonneg (dist_nonneg (x:=x) (y:=y)) ht.le)) hd.le
  apply he'.trans
  have hw' : 0 ≤ C*S₁*V*(dist x y / B)*(W (-q) B x z + W (-q) B y z) :=
    mul_nonneg (by positivity) (add_pos (Wpos _ _ _ _) (Wpos _ _ _ _)).le
  unfold L
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv] at hw' ⊢
  linarith only [hw']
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


lemma pickSmall {T A : ℝ} (ht : 0 < T) (ha : 0 < A) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u*A ≤ T :=
  ⟨min 1 (T / A),lt_min one_pos (div_pos ht ha),min_le_left _ _,(le_div_iff₀ ha).mp (min_le_right _ _)⟩

lemma Params.largeIndex (_h : Params d p q m K) : ∃ l : ℕ, (d:ℝ) < 2*(indexP p l - (m+q) - 1 / 2) := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((d:ℝ) + m + q - p)
  refine ⟨l,?_⟩
  unfold indexP
  linarith [Nat.cast_nonneg (α:=ℝ) d]

theorem Params.coarse (h : Params d p q m K) (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {B V M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
      {z : S d} {f : S d → S d → ℝ}, Sheet p q m K B V M μ R c z f →
      V*B^(2*p) ≤ η*M →
      |dual μ (flat d R) (coarseFn p m u B n μ R c z)| ≤ ε * V * M := by
  obtain ⟨C,hc,ht⟩ := h.makeTest n hu hu'
  obtain ⟨D,hd,hD⟩ := h.massBound
  obtain ⟨l,hl⟩ := h.largeIndex
  let a := indexP p l
  let H := lowMoment d a
  let I := moment d (a-(m+q)-1 / 2)
  let J := moment d (m-q-q)
  have hh : 0 < H := lowMoment_pos h.hd _
  have hi : 0 < I := moment_pos h.hd _
  have hj : 0 < J := moment_pos h.hd _
  have he : 0 < H*ε / 2 := by positivity
  obtain ⟨v,hv,hv',h₁⟩ := pickSmall he (show 0 < I*D*C by positivity)
  obtain ⟨Y,hy,hY⟩ := h.difference l hv hv'
  obtain ⟨η,hη,hη',h₂⟩ := pickSmall he (show 0 < Y / v^d * J * C by positivity)
  refine ⟨η,hη,hη',?_⟩
  intro B V M R c μ _ z f hw hsmall
  have hM := hw.mass
  have hV := hw.localH.nn
  have hbound := hD hw (hsmall.trans (mul_le_of_le_one_left hM.le hη'))
  have hdiff (x : S d) : |disk μ a (v*B) x - disk (flat d R) a (v*B) x| ≤
      Y / v^d * η * M * v^d * W (-q) B x z := by
    apply (hY hw x).trans
    apply mul_le_mul_of_nonneg_right _ (Wpos _ _ _ _).le
    apply (mul_le_mul_of_nonneg_left hsmall hy.le).trans
    exact le_of_eq (by field_simp)
  have hr : (d:ℝ) < 2*(m-q-q) := by linarith [h.hd',h.hq',h.wide]
  have h₃ := (ht hw).estimate μ (flat d R) (mul_nonneg hc.le hV)
    (add_nonneg h.hm h.hq) hw.localH.pos hw.localH.small hv hv' h.hd hl hr
    hM.le (show 0 ≤ Y / v^d * η by positivity) hbound hdiff
  apply le_of_mul_le_mul_left _ hh
  apply h₃.trans
  change (v*I*D + Y / v^d * η*J) * (C*V) * M ≤ H*(ε*V*M)
  linarith only [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (mul_nonneg hV hM.le)]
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


theorem cutoffCommon (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (z : S d) (p B a b : ℝ) (n : ℕ), -1 < p → 0 < a → a ≤ b → C*b ≤ B →
      (d+1)*2^k ≤ n →
      formQ μ ν (locR p n (2^k) B z b) ≤ formQ μ ν (locR p n (2^k) B z a) := by
  obtain ⟨C,hc,h⟩ := localIntegral d k
  refine ⟨C,hc,?_⟩
  intro μ ν _ _ z p B a b n hp ha hab hb hn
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
    · unfold derivativeK
      rw [neg_mul, neg_mul, neg_mul]
      have := slopeP_pos hp n
      exact neg_nonpos.mpr (by positivity)
    have he : (((d+1)*2^k:ℕ):ℝ) ≤ indexP p n := by
      unfold indexP
      linarith [Nat.cast_le (α:=ℝ) |>.mpr hn]
    exact h u B (indexP p n) hut ((mul_le_mul_of_nonneg_left hu'.2 hc'.le).trans hb) he z μ ν
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma Wnat (m : ℕ) (hB : 0 < B) (x z : S d) :
    W m B x z = (B^2)^m * weight m B z x := by
  rw [Wtheta hB,Real.rpow_natCast]
  unfold theta weight
  rw [div_pow]
  ring

lemma regSymm (p : ℝ) (n : ℕ) (t : ℝ) (x z : S d) :
    regularK p n t x z = regularK p n t z x := by
  unfold regularK
  rw [dist_comm]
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


variable (μ ν ω' : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω']
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
lemma intWeight (p : ℝ) (n m : ℕ) (hB : 0 < B) (z : S d) :
    (∫ x, W m B x z * (∫ y, regularK p n t y x ∂μ) ∂ν) =
    (B^2)^m * quadrature ν μ (locR p n m B z t) := by
  unfold quadrature locR
  have he (x : S d) : (∫ y, regularK p n t y x ∂μ) = ∫ y, regularK p n t x y ∂μ :=
    integral_congr_ae (Eventually.of_forall fun y => regSymm p n t y x)
  simp_rw [integral_const_mul, ← integral_const_mul ((B^2) ^ m), Wnat m hB, mul_assoc, he]

lemma avgWeight (p c : ℝ) (n m : ℕ) (ht : 0 < t) (hB : 0 < B) (z : S d) :
    (∫ x, W m B x z * smR μ ν p c x n t ∂ω') =
    (B^2)^m * (quadrature ω' μ (locR p n m B z t) - quadrature ω' ν (locR p n m B z t)) +
      disk ω' m B z * c := by
  have h (ρ : Measure (S d)) [IsFiniteMeasure ρ] :
      Integrable (fun x => W m B x z * (∫ y, regularK p n t y x ∂ρ)) ω' :=
    cont_int ((frozeRight (Wcont _ _) z).mul (compact_param ρ (regContinuous p n ht)))
  unfold smR disk
  simp only [mul_add,mul_sub]
  rw [integral_add (f:=fun x => W m B x z * (∫ y, regularK p n t y x ∂μ) -
      W m B x z * (∫ y, regularK p n t y x ∂ν)) ((h μ).sub (h ν)) ((Wint _ _ _ _).mul_const _),
    integral_sub (h μ) (h ν), integral_mul_const, intWeight μ ω' p n m hB z, intWeight ν ω' p n m hB z]

lemma coarseForm (p c : ℝ) (n m : ℕ) (hu : 0 < u) (hB : 0 < B) (z : S d) :
    dual μ (flat d R) (coarseFn p m u B n μ R c z) =
      (B^2)^m * formQ μ (flat d R) (locR p n m B z (u*B)) +
      (disk μ m B z - disk (flat d R) m B z) * c := by
  unfold dual coarseFn formQ
  rw [avgWeight μ _ μ p c n m (mul_pos hu hB) hB z,
    avgWeight μ _ (flat d R) p c n m (mul_pos hu hB) hB z]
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
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]


theorem Params.fineLower (h : Params d p q m K) (n k : ℕ) (hm : m = ((2^k:ℕ):ℝ))
    (hn : (d+1)*2^k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ u η : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ {B V M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
      {z : S d} {f : S d → S d → ℝ}, Sheet p q m K B V M μ R c z f →
      V*B^(2*p) ≤ η*M → ∀ δ, 0 < δ → δ ≤ u →
      -(ε * V * M) ≤ dual μ (flat d R) (coarseFn p m δ B n μ R c z) := by
  obtain ⟨C,hc,h₁⟩ := cutoffCommon d k
  have hc' : 0 < C := by linarith
  obtain ⟨u,hu,hu',hcu⟩ := pickSmall one_pos hc'
  obtain ⟨η,hη,hη',h₂⟩ := h.coarse n hu hu' hε
  refine ⟨u,η,hu,hu',hη,hη',?_⟩
  intro B V M R c μ _ z f hw hh δ hδ hδ'
  have hb := hw.localH.pos
  apply (abs_le.mp (h₂ hw hh)).1.trans
  rw [hm,coarseForm μ p c n _ hu hb z,coarseForm μ p c n _ hδ hb z]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (h₁ μ _ z p _ (δ*B) (u*B) n h.lo (mul_pos hδ hb)
      (mul_le_mul_of_nonneg_right hδ' hb.le)
      (by rw [← mul_assoc,mul_comm C]; exact mul_le_of_le_one_left hb.le hcu) hn)
    (by positivity)) _
end CapScale
end
