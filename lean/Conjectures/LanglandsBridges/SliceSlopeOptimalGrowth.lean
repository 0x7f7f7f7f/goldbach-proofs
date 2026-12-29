import Mathlib

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  rw [wave,wave,← Complex.exp_conj];simp

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave,Complex.norm_exp]

lemma wave_zero : wave 0=1 := by simp [wave]

lemma wave_cos (x : ℝ) : wave x + wave (-x) = 2*↑(Real.cos x) := by
  unfold wave
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,
    Complex.sin_neg,Complex.ofReal_cos]
  ring

lemma cosine_loss (hx : |x| ≤ π) : |Real.cos (x/2)| ≤ 1-x^2/(2*π^2) := by
  have h1 : |x|/(2*π) ≤ Real.sin (|x|/4) := by
    have hh := Real.le_sin_mul (x:=|x|/(2*π)) (by positivity)
      (by rw [div_le_iff₀ (by positivity)];linarith [Real.pi_pos])
    rwa [show π/2*(|x|/(2*π))=|x|/4 by field_simp;ring] at hh
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow,sq_abs,mul_pow] at h2
  have h3 := Real.cos_two_mul' (|x|/4)
  rw [show 2*(|x|/4)=|x/2| by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring,
    Real.cos_abs] at h3
  have hc : 0 ≤ Real.cos (x/2) :=
    Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2])
  rw [abs_of_nonneg hc, show x^2/(2*π^2)=2*(x^2/(2^2*π^2)) by ring]
  linarith [Real.sin_sq_add_cos_sq (|x|/4)]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

lemma wave_pair (hx : |x| ≤ π) (y : ℝ) :
    ‖wave y + wave (y+x)‖ ≤ 2-x^2/π^2 := by
  have h1 : wave y + wave (y+x) = wave (y+x/2) * (wave (x/2) + wave (-(x/2))) := by
    rw [mul_add,← wave_add,← wave_add,show y+x/2+x/2=y+x by ring,
      show y+x/2+-(x/2)=y by ring,add_comm]
  rw [h1,wave_cos,norm_mul,wave_norm,one_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat,show x^2/π^2=2*(x^2/(2*π^2)) by ring]
  linarith [cosine_loss hx]

lemma wave_gauss (hx : |x| ≤ π) (ha : 0 ≤ a) (hz : ‖Z‖ ≤ 1-2*a) (y : ℝ) :
    ‖(a:ℂ) * (wave y + wave (y+x)) + Z‖ ≤ Real.exp (-(a/π^2)*x^2) := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  apply (add_le_add (mul_le_mul_of_nonneg_left (wave_pair hx y) ha) hz).trans
  apply le_trans _ (Real.add_one_le_exp _)
  exact le_of_eq (by ring)

lemma wave_rand (hx : |x| ≤ π/2) :
    ‖(wave x + wave (-x))/2‖ ≤ Real.exp (-(2/π^2)*x^2) := by
  have he := wave_gauss (x:=2*x)
    (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
    (a:=1/2) (by norm_num) (Z:=0) (by simp) (-x)
  rw [show -x+2*x=x by ring,add_comm (wave (-x)),add_zero,
    show -(1/2/π^2)*(2*x)^2=-(2/π^2)*x^2 by ring] at he
  push_cast at he
  rwa [show (wave x + wave (-x))/2=1/2*(wave x+wave (-x)) by ring]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

lemma continuous_wave : Continuous wave := by unfold wave;fun_prop

lemma wave_int (n : ℤ) : (∫ x in -π..π, wave (n*x)) = if n=0 then (2:ℂ)*π else 0 := by
  by_cases hn : n=0
  · simp [hn,wave,intervalIntegral.integral_const,Complex.real_smul]
    ring
  have h1 : (n:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  have hw (x : ℝ) : wave (n*x) = Complex.exp (n*Complex.I*x) := by
    unfold wave
    push_cast
    ring_nf
  simp_rw [hw]
  rw [integral_exp_mul_complex h1,ite_eq_right hn,Complex.ofReal_neg,
    show (n:ℂ)*Complex.I*π=(n:ℂ)*Complex.I*(-π)+n*(2*π*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,sub_self,zero_div]

lemma wave_orthogonal (n m : ℕ) :
    (∫ x in -π..π, wave (n*x) * wave (-(m*x))) = if n=m then (2:ℂ)*π else 0 := by
  have hh (x : ℝ) : wave (n*x) * wave (-(m*x)) = wave (((n:ℤ)-m:ℤ)*x) := by
    rw [← wave_add];push_cast;ring_nf
  simp_rw [hh,wave_int]
  simp [sub_eq_zero]

lemma wave_ortho_const (a : ℂ) (n m : ℕ) :
    (∫ x in -π..π, (a * wave (n*x)) * wave (-(m*x))) =
      if n=m then a*(2*π) else 0 := by
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul,wave_orthogonal]
  simp [mul_ite]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

def transform (f : ℕ → ℝ) (x : ℝ) := ∑' n : ℕ, (f n:ℂ)*wave (n*x)

lemma transform_cont {f : ℕ → ℝ} (hf : Summable f) : Continuous (transform f) := by
  apply continuous_tsum _ hf.norm
  · intro n x
    rw [norm_mul,Complex.norm_real,wave_norm,mul_one]
  intro n
  unfold wave
  fun_prop

lemma transform_zero {f : ℕ → ℝ} :
    transform f 0 = ((∑' n, f n : ℝ):ℂ) := by
  simp [transform,wave_zero,Complex.ofReal_tsum]

lemma transform_coeff {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    (∫ x in -π..π, transform f x * wave (-(m*x))) = (f m:ℂ)*(2*π) := by
  let F := fun (n : ℕ) (x : ℝ) => (f n : ℂ)*wave (n*x)*wave (-(m*x))
  have h1 : ∀ n, IntegrableOn (F n) (Set.Ioc (-π) π) := by
    intro n
    apply Continuous.integrableOn_Ioc
    unfold F wave
    fun_prop
  have h2 : Summable (fun n => ∫ x in Set.Ioc (-π) π, ‖F n x‖) := by
    simp only [F,norm_mul,Complex.norm_real,wave_norm,mul_one,
      setIntegral_const,smul_eq_mul]
    exact hf.norm.mul_left _
  have hh : -π ≤ π := by linarith [Real.pi_pos]
  have h3 := integral_tsum_of_summable_integral_norm h1 h2
  change (∑' n, ∫ x in Set.Ioc (-π) π, F n x) = ∫ x in Set.Ioc (-π) π, ∑' n, F n x at h3
  simp_rw [← intervalIntegral.integral_of_le hh] at h3
  simp_rw [F,wave_ortho_const,tsum_ite_eq,tsum_mul_right] at h3
  exact h3.symm
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

lemma transform_sumble {f : ℕ → ℝ} (hf : Summable f) (x : ℝ) :
    Summable (fun n : ℕ => (f n : ℂ)*wave (n*x)) :=
  hf.norm.of_norm_bounded fun n => by
    rw [norm_mul,Complex.norm_real,wave_norm,mul_one]

lemma transform_bound {f : ℕ → ℝ} (hf : Summable f) (x : ℝ) :
    ‖transform f x‖ ≤ ∑' n, |f n| := by
  apply (norm_tsum_le_tsum_norm (transform_sumble hf x).norm).trans
  simp [wave_norm]

lemma transform_sub {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (x : ℝ) :
    transform (fun n => f n-g n) x = transform f x - transform g x := by
  unfold transform
  simp_rw [Complex.ofReal_sub,sub_mul]
  exact (transform_sumble hf x).tsum_sub (transform_sumble hg x)

def spike (i : ℕ) (a : ℝ) (n : ℕ) := if n=i then a else 0
lemma spike_sum (i : ℕ) (a : ℝ) : HasSum (spike i a) a := by
  unfold spike
  exact hasSum_ite_eq i a

lemma transform_spike (i : ℕ) (a x : ℝ) :
    transform (spike i a) x = a * wave (i*x) := by
  simp [transform,spike,apply_ite Complex.ofReal,ite_mul]

lemma transform_gauss {f : ℕ → ℝ} (hf : HasSum f 1) (hp : ∀ n, 0 ≤ f n)
    (ha : 0 ≤ a) (ha₁ : a ≤ f i) (ha₂ : a ≤ f (i+1)) (hx : |x| ≤ π) :
    ‖transform f x‖ ≤ Real.exp (-(a/π^2)*x^2) := by
  let g := fun n => f n-spike i a n-spike (i+1) a n
  have hg : HasSum g (1-a-a) := (hf.sub (spike_sum i a)).sub (spike_sum (i+1) a)
  have hg' : ∀ n, 0 ≤ g n := by
    intro n
    unfold g spike
    by_cases h1 : n=i
    · subst n; simp [ha₁]
    by_cases h2 : n=i+1
    · subst n; simp [ha₂]
    simp [h1,h2,hp n]
  have hz : ‖transform g x‖ ≤ 1-2*a := by
    apply (transform_bound hg.summable x).trans
    simp_rw [abs_of_nonneg (hg' _),hg.tsum_eq]
    linarith
  have he := wave_gauss hx ha hz (i*x)
  dsimp [g] at he
  rw [transform_sub (hf.summable.sub (spike_sum i a).summable) (spike_sum _ _).summable,
    transform_sub hf.summable (spike_sum i a).summable,transform_spike,transform_spike,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
  convert he using 2
  ring
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}

lemma gauss_wave (hb : 0 < b) (t : ℝ) :
    (∫ x : ℝ, wave (t*x) * (Real.exp (-b*x^2) : ℂ)) =
      ((√(π/b)*Real.exp (-t^2/(4*b)):ℝ):ℂ) := by
  have h1 : 0 < (b:ℂ).re := by simpa using hb
  have h2 (x : ℝ) : wave (t*x) = Complex.exp (Complex.I*t*x) := by
    unfold wave
    rw [Complex.ofReal_mul,mul_comm _ Complex.I,mul_assoc]
  have h3 : ((√(π/b):ℝ):ℂ) = (π/(b:ℂ))^(1/2:ℂ) := by
    rw [← integral_gaussian b,← integral_gaussian_complex h1]
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  simp_rw [h2,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_pow,fourierIntegral_gaussian h1,h3]
  push_cast
  rfl
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def eu (F : PowerSeries ℝ) := PowerSeries.mk fun n => (n:ℝ) * coeff n F
def terms (F : PowerSeries ℝ) (r : ℝ) (n : ℕ) := coeff n F * r^n
def val (F : PowerSeries ℝ) (r : ℝ) := ∑' n, terms F r n
def Conv (F : PowerSeries ℝ) (r : ℝ) := Summable (terms F r)
def Pos (F : PowerSeries ℝ) := ∀ n, 0 ≤ coeff n F

lemma coeff_eu (n : ℕ) (F : PowerSeries ℝ) : coeff n (eu F) = n * coeff n F :=
  coeff_mk _ _

lemma terms_eu (F : PowerSeries ℝ) (r : ℝ) (n : ℕ) :
    terms (eu F) r n = n * terms F r n := by
  rw [terms,coeff_eu,terms,mul_assoc]

lemma terms_mul (F G : PowerSeries ℝ) (r : ℝ) (n : ℕ) :
    terms (F*G) r n = ∑ z ∈ antidiagonal n, terms F r z.1 * terms G r z.2 := by
  unfold terms
  rw [coeff_mul,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp,pow_add]
  ring

lemma Conv.mul (hf : Conv F r) (hg : Conv G r) : Conv (F*G) r := by
  change Summable (fun n => terms (F*G) r n)
  simp_rw [terms_mul]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    (Summable.norm hf) (Summable.norm hg)).of_norm

lemma val_mul (hf : Conv F r) (hg : Conv G r) : val (F*G) r = val F r * val G r := by
  unfold val
  simp_rw [terms_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (Summable.norm hf) (Summable.norm hg)).symm

lemma eu_mul (F G : PowerSeries ℝ) : eu (F*G) = eu F*G+F*eu G := by
  ext n
  rw [coeff_eu,map_add,coeff_mul,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [coeff_eu,coeff_eu,← mem_antidiagonal.mp hp,Nat.cast_add]
  ring
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma Conv.sum (hf : Conv F r) : Summable (terms F r) := hf

lemma terms_one (r : ℝ) : terms 1 r = spike 0 1 := by
  ext n
  by_cases h : n=0 <;> simp [terms,coeff_one,spike,h]

lemma conv_one (r : ℝ) : Conv 1 r := by
  rw [Conv,terms_one]; exact (spike_sum _ _).summable

lemma val_one (r : ℝ) : val 1 r = 1 := by
  rw [val,terms_one]; exact (spike_sum _ _).tsum_eq

lemma terms_add (F G : PowerSeries ℝ) (r : ℝ) :
    terms (F+G) r = fun n => terms F r n+terms G r n := by ext n; simp [terms,add_mul]

lemma terms_sub (F G : PowerSeries ℝ) (r : ℝ) :
    terms (F-G) r = fun n => terms F r n-terms G r n := by ext n; simp [terms,sub_mul]

lemma Conv.add (hf : Conv F r) (hg : Conv G r) : Conv (F+G) r := by
  rw [Conv,terms_add]; exact hf.sum.add hg.sum

lemma Conv.sub (hf : Conv F r) (hg : Conv G r) : Conv (F-G) r := by
  rw [Conv,terms_sub]; exact hf.sum.sub hg.sum

lemma val_add (hf : Conv F r) (hg : Conv G r) : val (F+G) r = val F r+val G r := by
  rw [val,terms_add]; exact hf.sum.tsum_add hg.sum

lemma val_sub (hf : Conv F r) (hg : Conv G r) : val (F-G) r = val F r-val G r := by
  rw [val,terms_sub]; exact hf.sum.tsum_sub hg.sum

lemma Conv.pow (hf : Conv F r) (n : ℕ) : Conv (F^n) r := by
  induction n with
  | zero => rw [pow_zero]; exact conv_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma val_pow (hf : Conv F r) (n : ℕ) : val (F^n) r = (val F r)^n := by
  induction n with
  | zero => simp [val_one]
  | succ n ih => rw [pow_succ,pow_succ,val_mul (hf.pow n) hf,ih]

lemma Conv.mono (hf : Conv F r) (ha : 0 ≤ a) (har : a ≤ r) : Conv F a := by
  apply hf.sum.norm.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,terms,terms,abs_mul,abs_mul,abs_of_nonneg
    (pow_nonneg ha n),abs_of_nonneg (pow_nonneg (ha.trans har) n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha har n) (abs_nonneg _)
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def partialAbs (F : PowerSeries ℝ) (r : ℝ) (N : ℕ) :=
  ∑ i ∈ range N, |terms F r i|

lemma partialAbs_nonneg (F : PowerSeries ℝ) (r : ℝ) (N : ℕ) : 0 ≤ partialAbs F r N :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma partial_mul (F G : PowerSeries ℝ) (r : ℝ) (N : ℕ) :
    partialAbs (F*G) r N ≤ partialAbs F r N * partialAbs G r N := by
  unfold partialAbs
  calc
    _ ≤ ∑ n ∈ range N, ∑ i ∈ range N, if i ≤ n then
        |terms F r i| * |terms G r (n-i)| else 0 := by
      refine sum_le_sum fun n hn => ?_
      rw [terms_mul,← sum_filter,show (range N).filter (fun i => i ≤ n)=range n.succ by
        ext j; simp only [mem_filter,mem_range]; have := mem_range.mp hn; omega,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => terms F r i * terms G r j)]
      simpa only [abs_mul] using abs_sum_le_sum_abs
        (fun i => terms F r i * terms G r (n-i)) (range n.succ)
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      let S := (range N).filter (fun n => i ≤ n)
      have hi : Set.InjOn (fun n : ℕ => n-i) ↑S := by
        intro a ha b hb h
        have h1 := (mem_filter.mp ha).2
        have h2 := (mem_filter.mp hb).2
        dsimp at h
        omega
      rw [← sum_image hi (f:=fun n => |terms G r n|)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      intro j hj
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr ((Nat.sub_le n i).trans_lt (mem_range.mp (mem_filter.mp hn).1))

lemma Conv.partial_bound (hf : Conv F r) (N : ℕ) :
    partialAbs F r N ≤ ∑' i, ‖terms F r i‖ := by
  simp only [Real.norm_eq_abs,partialAbs]
  exact hf.sum.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma eu_low (F : PowerSeries ℝ) (r : ℝ) (K N : ℕ) :
    (K:ℝ) * partialAbs F r N ≤ partialAbs (eu F) r N + K * partialAbs F r K := by
  let f := fun n => |terms F r n|
  have h1 : (∑ n ∈ range N, if n < K then f n else 0) ≤ ∑ n ∈ range K, f n := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ => abs_nonneg _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg K (α:=ℝ))))
  unfold partialAbs
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [terms_eu,abs_mul,Nat.abs_cast]
  by_cases hn : n < K
  · rw [ite_eq_left hn]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right hn,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp hn) (abs_nonneg _)

lemma conv_of_bound (h : ∀ n, partialAbs F r n ≤ C) : Conv F r := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  exact summable_of_sum_range_le (fun n => abs_nonneg _) h

lemma conv_of_eu (hd : Conv D r) (he : eu F = D*F) : Conv F r := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((∑' i, ‖terms D r i‖)+1)
  apply conv_of_bound (C:=(K:ℝ)*partialAbs F r K)
  intro N
  have h1 := eu_low F r K N
  rw [he] at h1
  have h2 := partial_mul D F r N
  have h3 := hd.partial_bound N
  nlinarith [partialAbs_nonneg F r N]

lemma terms_inv (h0 : constantCoeff F=0) :
    (1-F)⁻¹ = 1+F*(1-F)⁻¹ := by
  have h1 := PowerSeries.mul_inv_cancel (1-F) (by simp [h0])
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at h1
  exact h1

lemma conv_geom (h0 : constantCoeff F=0) (hf : Conv F r)
    (hl : ∑' i, ‖terms F r i‖ < 1) : Conv (1-F)⁻¹ r := by
  let Z := (1-F)⁻¹
  apply conv_of_bound (C:=1/(1-∑' i, ‖terms F r i‖))
  intro N
  rw [le_div_iff₀ (by linarith)]
  have h1 : partialAbs Z r N ≤ partialAbs 1 r N + partialAbs (F*Z) r N := by
    nth_rw 1 [show Z = 1+F*Z from terms_inv h0]
    unfold partialAbs
    rw [terms_add,← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_add_le _ _
  have h2 := (conv_one r).partial_bound N
  simp [terms_one,spike,apply_ite abs] at h2
  have h3 := partial_mul F Z r N
  have h4 := mul_le_mul_of_nonneg_right (hf.partial_bound N) (partialAbs_nonneg Z r N)
  change partialAbs Z r N * _ ≤ _
  linarith
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {X Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma pos_one : Pos 1 := by intro n;rw [coeff_one];split <;> norm_num

lemma Pos.add (hf : Pos F) (hg : Pos G) : Pos (F+G) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

lemma Pos.mul (hf : Pos F) (hg : Pos G) : Pos (F*G) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma Pos.pow (hf : Pos F) (n : ℕ) : Pos (F^n) := by
  induction n with
  | zero => rw [pow_zero];exact pos_one
  | succ n ih => rw [pow_succ];exact ih.mul hf

lemma pos_prod {S : Finset ℕ} {f : ℕ → PowerSeries ℝ} (hf : ∀ d ∈ S, Pos (f d)) :
    Pos (∏ d ∈ S, f d) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact pos_one
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact (hf _ (mem_insert_self _ _)).mul (ih fun d hd => hf d (mem_insert_of_mem hd))

lemma pos_X (d : ℕ) : Pos (PowerSeries.X^d) := by
  intro n; rw [coeff_X_pow];split <;> norm_num

lemma Pos.geom (hf : Pos F) (h0 : constantCoeff F=0) : Pos (1-F)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv]
    have hc : constantCoeff (1-F)=1 := by simp [h0]
    rw [hc,inv_one]
    split
    · exact zero_le_one
    apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    apply sum_nonpos
    intro p hp
    split
    · rename_i hj
      have he := mem_antidiagonal.mp hp
      rw [map_sub,coeff_one,ite_eq_right (show p.1 ≠ 0 by omega),zero_sub,neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (hf _) (ih _ hj))
    exact le_rfl

lemma Pos.eu (hf : Pos F) : Pos (Spectrum.eu F) := by
  intro n; rw [coeff_eu]; exact mul_nonneg (by positivity) (hf _)

lemma Pos.terms (hf : Pos F) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ Spectrum.terms F r n :=
  mul_nonneg (hf n) (pow_nonneg hr n)

lemma Pos.le_mul (hf : Pos F) (hg : Pos G) (h0 : constantCoeff G=1) (n : ℕ) :
    coeff n F ≤ coeff n (F*G) := by
  rw [coeff_mul]
  have he : (n,0) ∈ antidiagonal n := mem_antidiagonal.mpr (Nat.add_zero _)
  simpa [coeff_zero_eq_constantCoeff,h0] using
    (single_le_sum (f:=fun p : ℕ × ℕ => coeff p.1 F*coeff p.2 G)
      (fun p _ => mul_nonneg (hf _) (hg _)) he)
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def atom (l : ℕ → ℕ) (d : ℕ) : PowerSeries ℝ :=
  if 3 ∣ d then 1 else if d % 2=1 then (1+X^d)^(l d) else ((1-X^d)⁻¹)^(l d)

def segment (l : ℕ → ℕ) (n : ℕ) := ∏ d ∈ Icc 1 n, atom l d
def partitions (l : ℕ → ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => coeff n (segment l n)

lemma atom_good (l : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    Pos (atom l d) ∧ constantCoeff (atom l d) = 1 := by
  have hc : constantCoeff (X^d : PowerSeries ℝ)=0 := by simp [hd.ne']
  unfold atom
  split
  · exact ⟨pos_one,map_one _⟩
  split
  · exact ⟨(pos_one.add (pos_X d)).pow _,by rw [map_pow,map_add,hc]; simp⟩
  exact ⟨((pos_X d).geom hc).pow _,by rw [map_pow,constantCoeff_inv,map_sub,hc]; simp⟩

lemma segment_pos (l : ℕ → ℕ) (n : ℕ) : Pos (segment l n) :=
  pos_prod (fun _ hd => (atom_good l (mem_Icc.mp hd).1).1)

lemma segment_mono (l : ℕ → ℕ) (m : ℕ) : Monotone fun n => coeff m (segment l n) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only [segment]
  rw [prod_Icc_succ_top (by omega)]
  exact (segment_pos l n).le_mul (atom_good _ (Nat.succ_pos n)).1
    (atom_good _ (Nat.succ_pos n)).2 m

lemma coeff_binom (i n : ℕ) (hi : i ≤ n) :
    coeff i ((1+X:PowerSeries ℝ)^n) = (n.choose i:ℝ) := by
  rw [add_comm,add_pow,map_sum]
  have hh (j : ℕ) : coeff i (X^j*(1:PowerSeries ℝ)^(n-j)*(n.choose j: PowerSeries ℝ)) =
      (n.choose j:ℝ)*coeff i (X^j) := by
    rw [one_pow,mul_one,mul_comm,← map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ),
      coeff_C_mul]
  simp_rw [hh,coeff_X_pow,mul_ite,mul_one,mul_zero]
  simp [hi]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma second_mul (hf : Pos F) (hg : Pos G) (hf₀ : constantCoeff F=1)
    (hg₀ : constantCoeff G=1) : coeff 2 F + coeff 2 G ≤ coeff 2 (F*G) := by
  let I : Finset (ℕ × ℕ) := {(2,0),(0,2)}
  have hi : I ⊆ antidiagonal 2 := by
    intro p hp
    simp only [I,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp
  rw [coeff_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi
    (fun p _ _ => mul_nonneg (hf p.1) (hg p.2)))
  simp [I,coeff_zero_eq_constantCoeff,hf₀,hg₀]

lemma second_sq : 1 ≤ coeff 2 ((1-X^2:PowerSeries ℝ)⁻¹) := by
  have h0 : constantCoeff (X^2:PowerSeries ℝ)=0 := by simp
  have he := terms_inv h0
  have hh := congrArg (coeff 2) he
  rw [map_add,coeff_one,PowerSeries.coeff_X_pow_mul _ 2 0] at hh
  simpa [coeff_zero_eq_constantCoeff,constantCoeff_inv] using hh.ge

lemma second_atom (l : ℕ → ℕ) : (l 2:ℝ) ≤ coeff 2 (atom l 2) := by
  rw [atom,ite_eq_right (by decide : ¬3 ∣ 2),ite_eq_right (by decide : ¬2 % 2 = 1)]
  let V := (1-X^2:PowerSeries ℝ)⁻¹
  have hv : Pos V := (pos_X 2).geom (by simp)
  have h0 : constantCoeff V=1 := by simp [V,constantCoeff_inv]
  suffices ∀ n : ℕ, (n:ℝ) ≤ coeff 2 (V^n) from this _
  intro n
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    exact (add_le_add ih second_sq).trans
      (second_mul (hv.pow n) hv (by rw [map_pow,h0,one_pow]) h0)

lemma first_atom {l : ℕ → ℕ} (hl : l 1=248) : segment l 1 = (1+X)^248 := by
  simp [segment,atom,hl]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def density (F : PowerSeries ℝ) := eu F * F⁻¹
def score (F : PowerSeries ℝ) := eu (density F)
def pole (F : PowerSeries ℝ) := 1-F+eu F
def trunk (F : PowerSeries ℝ) := density F * (1-density F)⁻¹

structure Seed (F : PowerSeries ℝ) (ρ : ℝ) : Prop where
  pos : Pos F
  zero : constantCoeff F = 1
  one : coeff 1 F = 248
  two : 34504 ≤ coeff 2 F
  three : 2511496 ≤ coeff 3 F
  four : 153829130 ≤ coeff 4 F
  rad : 0 < ρ
  crit : val (density F) ρ = 1

lemma seed {l : ℕ → ℕ} (hl : l 1=248) (hl' : 3876 ≤ l 2)
    (hr : 0 < ρ) (hc : val (density (partitions l)) ρ = 1) : Seed (partitions l) ρ := by
  have h1 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 248) :
      ((248:ℕ).choose n:ℝ) ≤ coeff n (partitions l) := by
    rw [← coeff_binom n 248 hn',← first_atom hl,partitions,coeff_mk]
    exact segment_mono l n hn
  refine ⟨?_,?_,?_,?_,?_,?_,hr,hc⟩
  · intro n;rw [partitions,coeff_mk];exact segment_pos l n n
  · rw [← coeff_zero_eq_constantCoeff,partitions,coeff_mk]
    simp [segment]
  · rw [partitions,coeff_mk,first_atom hl,coeff_binom _ _ (by decide)]
    simp
  · rw [partitions,coeff_mk,segment,prod_Icc_succ_top (a:=1) (b:=1) (by omega)]
    have h0 : constantCoeff (segment l 1) = 1 := by simp [first_atom hl]
    refine le_trans ?_ (second_mul (segment_pos l 1) (atom_good l (by decide : 0 < 2)).1 h0
      (atom_good l (by decide : 0 < 2)).2)
    change 34504 ≤ coeff 2 (segment l 1) + coeff 2 (atom l 2)
    rw [first_atom hl,coeff_binom _ _ (by decide)]
    have h2 : (3876:ℝ) ≤ l 2 := by exact_mod_cast hl'
    apply le_trans _ (add_le_add le_rfl (h2.trans (second_atom l)))
    norm_num [Nat.choose_two_right]
  · have ht := h1 3 (by decide) (by decide)
    rwa [show (248:ℕ).choose 3 = 2511496 by rw [Nat.choose_eq_descFactorial_div_factorial];decide, Nat.cast_ofNat] at ht
  have ht := h1 4 (by decide) (by decide)
  rwa [show (248:ℕ).choose 4 = 153829130 by rw [Nat.choose_eq_descFactorial_div_factorial];decide, Nat.cast_ofNat] at ht
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma eu_zero (F : PowerSeries ℝ) : constantCoeff (eu F)=0 := by
  rw [← coeff_zero_eq_constantCoeff,coeff_eu]
  simp

lemma pole_zero (F : PowerSeries ℝ) (h0 : constantCoeff F=1) :
    constantCoeff (pole F)=0 := by simp [pole,h0,eu_zero]

lemma pole_term (F : PowerSeries ℝ) {n : ℕ} (hn : 0 < n) :
    coeff n (pole F) = ((n:ℝ)-1)*coeff n F := by
  rw [pole,map_add,map_sub,coeff_one,ite_eq_right hn.ne',coeff_eu]
  ring

lemma density_zero (F : PowerSeries ℝ) : constantCoeff (density F)=0 := by
  simp [density,eu_zero]

namespace Seed
variable (h : Seed F ρ)
include h

lemma eq_eu : eu F = density F * F := by
  rw [density,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [h.zero];norm_num),mul_one]

lemma density_conv : Conv (density F) ρ := by
  by_contra hn
  have h1 := h.crit
  rw [val,tsum_eq_zero_of_not_summable hn] at h1
  norm_num at h1

lemma conv : Conv F ρ := conv_of_eu h.density_conv h.eq_eu

lemma eu_conv : Conv (eu F) ρ := by rw [h.eq_eu];exact h.density_conv.mul h.conv

lemma pole_conv : Conv (pole F) ρ := ((conv_one ρ).sub h.conv).add h.eu_conv

lemma pole_pos : Pos (pole F) := by
  intro n
  rcases n.eq_zero_or_pos with h0|hn
  · rw [h0,coeff_zero_eq_constantCoeff,pole_zero F h.zero]
  rw [pole_term _ hn]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (h.pos _)

lemma pole_one : val (pole F) ρ = 1 := by
  rw [pole,val_add ((conv_one _).sub h.conv) h.eu_conv,val_sub (conv_one _) h.conv,val_one,
    h.eq_eu,val_mul h.density_conv h.conv,h.crit]
  ring

lemma trunk_eq : trunk F = eu F * (1-pole F)⁻¹ := by
  have h1 : 1-pole F = (1-density F)*F := by rw [pole,h.eq_eu];ring
  calc
    _ = trunk F * ((1-pole F)*(1-pole F)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ (by simp [pole_zero F h.zero]),mul_one]
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      rw [h1,trunk,← mul_assoc,mul_assoc _ _ (1-density F),
        PowerSeries.inv_mul_cancel _ (by simp [density_zero]),mul_one,← h.eq_eu]
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma Pos.val_le (hf : Pos F) (hc : Conv F r) (hr : 0 ≤ r) (n : ℕ) :
    Spectrum.terms F r n ≤ val F r :=
  hc.sum.le_tsum n fun j _ => hf.terms hr j

lemma Pos.rising (hf : Pos F) (hc : Conv F b) (ha : 0 ≤ a) (hab : a < b)
    (hn : 0 < n) (hp : 0 < coeff n F) : val F a < val F b := by
  refine Summable.tsum_lt_tsum_of_nonneg (i:=n) (hf.terms ha) ?_ ?_ hc.sum
  · intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (hf i)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha hn.ne') hp

lemma Pos.normsum (hf : Pos F) (hr : 0 ≤ r) : ∑' i, ‖Spectrum.terms F r i‖ = val F r :=
  tsum_congr fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.terms hr i)]

namespace Seed
variable (h : Seed F ρ)
include h

lemma pole_lt (hr : 0 ≤ r) (hl : r < ρ) : val (pole F) r < 1 := by
  rw [← h.pole_one]
  apply h.pole_pos.rising h.pole_conv hr hl (by decide : 0 < 2)
  rw [pole_term _ (by decide)]
  norm_num
  linarith [h.two]

lemma trunk_conv (hr : 0 ≤ r) (hl : r < ρ) : Conv (trunk F) r := by
  rw [h.trunk_eq]
  exact (h.eu_conv.mono hr hl.le).mul (conv_geom (pole_zero F h.zero)
    (h.pole_conv.mono hr hl.le) (by rw [h.pole_pos.normsum hr]; exact h.pole_lt hr hl))

lemma trunk_pos : Pos (trunk F) := by
  rw [h.trunk_eq]
  exact h.pos.eu.mul (h.pole_pos.geom (pole_zero F h.zero))

lemma trunk_zero : constantCoeff (trunk F) = 0 := by
  rw [h.trunk_eq,map_mul,eu_zero,zero_mul]

lemma trunk_low : coeff 1 (trunk F) = 248 ∧ 0 < coeff 2 (trunk F) := by
  let G := (1-pole F)⁻¹
  have hg : constantCoeff G=1 := by simp [G,constantCoeff_inv,pole_zero F h.zero]
  rw [h.trunk_eq]
  constructor
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (eu F)*coeff j G)]
    simp [sum_range_succ,coeff_eu,h.one,coeff_zero_eq_constantCoeff,hg]
  apply lt_of_lt_of_le _ (h.pos.eu.le_mul (h.pole_pos.geom (pole_zero F h.zero)) hg 2)
  rw [coeff_eu]
  norm_num
  linarith [h.two]

end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma low_helper (hp : 0 ≤ a) (ha : a ≤ b) (hx : 0 ≤ x) (hy : x ≤ y) (n : ℕ) :
    a * x^n ≤ b * y^n :=
  mul_le_mul ha (pow_le_pow_left₀ hx hy n) (by positivity) (hp.trans ha)

namespace Seed
variable (h : Seed F ρ)
include h

lemma rad_bound : ρ < 1/248 := by
  by_contra! hr
  have ht : ∑ i ∈ range 5, terms (pole F) ρ i ≤ val (pole F) ρ :=
    h.pole_conv.sum.sum_le_tsum _ (fun i _ => h.pole_pos.terms h.rad.le i)
  rw [h.pole_one] at ht
  norm_num [sum_range_succ,terms,coeff_zero_eq_constantCoeff,pole_zero F h.zero,
    pole_term F (by decide : 0 < 1),pole_term F (by decide : 0 < 2),
    pole_term F (by decide : 0 < 3),pole_term F (by decide : 0 < 4)] at ht
  linarith [low_helper (by norm_num) h.two (by norm_num) hr 2,
    low_helper (by norm_num) h.three (by norm_num) hr 3,
    low_helper (by norm_num) h.four (by norm_num) hr 4]

lemma trunk_mul (hr : 0 ≤ r) (hl : r < ρ) :
    val (trunk F) r * (1 - val (pole F) r) = val (eu F) r := by
  rw [← val_one r, ← val_sub (conv_one _) (h.pole_conv.mono hr hl.le),
    ← val_mul (h.trunk_conv hr hl) ((conv_one _).sub (h.pole_conv.mono hr hl.le)),
    h.trunk_eq,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [pole_zero F h.zero]),mul_one]

lemma trunk_ge (hr : 0 ≤ r) (hl : r < ρ) : 248*r ≤ val (trunk F) r := by
  simpa [terms,h.trunk_low.1] using h.trunk_pos.val_le (h.trunk_conv hr hl) hr 1

end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

namespace Seed
variable (h : Seed F ρ)
include h

lemma cross_bound (hr : 0 ≤ r) (hl : r < ρ) (he : val (trunk F) r = 1) : r < 1/496 := by
  by_contra! hb
  have h1 := h.trunk_mul hr hl
  rw [he] at h1
  have h2 := h.pole_conv.mono hr hl.le
  have h3 := h.eu_conv.mono hr hl.le
  have ht : (∑ i ∈ range 4, terms (pole F) r i) + (∑ i ∈ range 4, terms (eu F) r i) ≤
      val (pole F) r + val (eu F) r := by
    exact add_le_add (h2.sum.sum_le_tsum _ (fun i _ => h.pole_pos.terms hr i))
      (h3.sum.sum_le_tsum _ (fun i _ => h.pos.eu.terms hr i))
  norm_num [sum_range_succ,terms,coeff_zero_eq_constantCoeff,pole_zero F h.zero,
    pole_term F (by decide : 0 < 1),pole_term F (by decide : 0 < 2),
    pole_term F (by decide : 0 < 3),coeff_eu,h.one] at ht
  linarith [low_helper (by norm_num) h.two (by norm_num) hb 2,
    low_helper (by norm_num) h.three (by norm_num) hb 3]
end Seed

lemma terms_mono (F : PowerSeries ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ‖terms F a n‖ ≤ ‖terms F b n‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,terms,terms,abs_mul,abs_mul,abs_of_nonneg
    (pow_nonneg ha n),abs_of_nonneg (pow_nonneg (ha.trans hab) n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab n) (abs_nonneg _)

lemma Conv.eu_in (hf : Conv F r) (ha : 0 ≤ a) (har : a < r) : Conv (eu F) a := by
  have hr := ha.trans_lt har
  have hg := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=a/r) (by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_lt_one hr).mpr har)
  apply (hg.mul_left (∑' i, ‖terms F r i‖)).of_norm_bounded
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.sum.norm.le_tsum n
    (fun i _ => norm_nonneg _)) (by positivity : 0 ≤ (n:ℝ)^1 * (a/r)^n))
  simp only [terms,coeff_eu,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    Real.norm_of_nonneg (pow_nonneg ha n),Real.norm_of_nonneg (pow_nonneg hr.le n),div_pow]
  apply le_of_eq
  field_simp
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def grad (F : PowerSeries ℝ) (r : ℝ) (n : ℕ) :=
  coeff n F * ((n:ℝ) * r^(n-1))

lemma grad_mul (F : PowerSeries ℝ) (r : ℝ) (n : ℕ) :
    r * grad F r n = terms (eu F) r n := by
  rw [grad,terms,coeff_eu]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ];ring

lemma Conv.has_deriv (hf : Conv F r) (ha : 0 ≤ a) (har : a < r) :
    HasDerivAt (val F) (∑' n, grad F a n) a := by
  obtain ⟨x,hax,hxr⟩ := exists_between har
  have hx := ha.trans_lt hax
  have ha' : a ∈ Set.Ioo (-x) x := ⟨by linarith,hax⟩
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun n y => terms F y n)
    (g':=fun n y => grad F y n) (u:=fun n => ‖grad F x n‖) ?_ isOpen_Ioo
    isPreconnected_Ioo ?_ ?_ ha' (hf.mono ha har.le).sum ha'
  · have h1 := ((hf.eu_in hx.le hxr).sum.div_const x).norm
    refine h1.congr ?_
    intro n
    rw [← grad_mul,mul_div_cancel_left₀ _ hx.ne']
  · intro n y _
    exact ((hasDerivAt_id' y).pow n).const_mul (coeff n F) |>.congr_deriv (by simp [grad])
  intro n y hy
  have hb := abs_lt.mpr hy
  simp only [grad,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx]
  exact pow_le_pow_left₀ (abs_nonneg _) hb.le _

lemma Conv.deriv_inside (hf : Conv F r) (ha : 0 < a) (har : a < r) :
    HasDerivAt (val F) (val (eu F) a/a) a := by
  apply (hf.has_deriv ha.le har).congr_deriv
  rw [eq_div_iff ha.ne',mul_comm,← tsum_mul_left]
  exact tsum_congr (grad_mul F a)

lemma Conv.cont (hf : Conv F r) :
    ContinuousOn (val F) (Set.Icc 0 r) := by
  intro x _
  refine tendsto_tsum_of_dominated_convergence (f:=fun a n => terms F a n) hf.sum.norm ?_ ?_
  · intro n
    exact (show Continuous (fun a => terms F a n) by unfold terms;fun_prop).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact terms_mono F hy.1 hy.2
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma val_zero (F : PowerSeries ℝ) : val F 0 = constantCoeff F := by
  rw [val,tsum_eq_single 0]
  · simp [terms,coeff_zero_eq_constantCoeff]
  intro n hn
  simp [terms,zero_pow hn]

lemma Conv.at_zero (hf : Conv F r) (hr : 0 < r) :
    HasDerivAt (val F) (coeff 1 F) 0 := by
  apply (hf.has_deriv le_rfl hr).congr_deriv
  rw [tsum_eq_single 1]
  · simp [grad]
  intro n hn
  rcases n.eq_zero_or_pos with h0|hp
  · simp [grad,h0]
  simp [grad,zero_pow (by omega : n-1 ≠ 0)]

lemma Conv.lin_zero (hf : Conv F r) (hr : 0 < r) (hz : constantCoeff F = 0) :
    Tendsto (fun x => val F x / x) (𝓝[>] 0) (𝓝 (coeff 1 F)) := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (hf.at_zero hr)).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun _ h => ne_of_gt h))
  simpa only [zero_add,val_zero,hz,sub_zero,smul_eq_mul,div_eq_inv_mul] using ht

def mean (T : PowerSeries ℝ) (x : ℝ) := val (eu T) x / val T x

namespace Seed
variable (h : Seed F ρ)
include h

lemma trunk_eu (hr : 0 ≤ r) (hl : r < ρ) : Conv (eu (trunk F)) r := by
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  exact (h.trunk_conv (hr.trans hy.le) hy').eu_in hr hy

lemma mean_zero : Tendsto (mean (trunk F)) (𝓝[>] 0) (𝓝 1) := by
  have h1 := half_pos h.rad
  have h2 := half_lt_self h.rad
  have ht := ((h.trunk_eu h1.le h2).lin_zero h1 (eu_zero _)).div
    ((h.trunk_conv h1.le h2).lin_zero h1 h.trunk_zero) (by rw [h.trunk_low.1];norm_num)
  rw [coeff_eu,h.trunk_low.1] at ht
  norm_num at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_div_div_cancel_right₀ (show x ≠ 0 from ne_of_gt hx) _ _

end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma inside_event (h : 0 < ρ) : ∀ᶠ x in 𝓝[<] ρ, x ∈ Set.Ioo 0 ρ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
    with x hx hx' using ⟨hx',hx⟩

lemma Conv.tendsto_left (hf : Conv F ρ) (hp : 0 < ρ) :
    Tendsto (val F) (𝓝[<] ρ) (𝓝 (val F ρ)) := by
  apply (hf.cont ρ ⟨hp.le,le_rfl⟩).tendsto.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    ((inside_event hp).mono fun _ h => ⟨h.1.le,h.2.le⟩))

namespace Seed
variable (h : Seed F ρ)
include h

lemma eval_ge (hr : 0 ≤ r) (hl : r ≤ ρ) : 1 ≤ val F r := by
  simpa [terms,coeff_zero_eq_constantCoeff,h.zero] using h.pos.val_le (h.conv.mono hr hl) hr 0

lemma trunk_limit : Tendsto (val (trunk F)) (𝓝[<] ρ) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun x => b*(1-val (pole F) x)) (𝓝[<] ρ) (𝓝 0) := by
    have h1 := (h.pole_conv.tendsto_left h.rad).const_sub 1 |>.const_mul b
    rwa [h.pole_one,sub_self,mul_zero] at h1
  have hv : 0 < val (eu F) ρ := by
    rw [h.eq_eu,val_mul h.density_conv h.conv,h.crit,one_mul]
    exact lt_of_lt_of_le zero_lt_one (h.eval_ge h.rad.le le_rfl)
  filter_upwards [inside_event h.rad, ht.eventually_lt (h.eu_conv.tendsto_left h.rad) hv]
    with x hx hy
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (h.pole_lt hx.1.le hx.2))
  rw [h.trunk_mul hx.1.le hx.2]
  exact hy.le
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma mean_low (hf : Pos F) (hc : Conv F r) (he : Conv (eu F) r) (hr : 0 ≤ r)
    (hl : r ≤ ρ) (n : ℕ) :
    (n:ℝ) * val F r ≤ val (eu F) r + (n:ℝ) * ∑ i ∈ range n, terms F ρ i := by
  let g := fun i => if i ∈ range n then terms F ρ i else 0
  have hg : HasSum g (∑ i ∈ range n, terms F ρ i) := by
    have hs : HasSum g (∑ i ∈ range n, g i) := hasSum_sum_of_ne_finset_zero (f:=g) (s:=range n) (by intro i hi;exact ite_eq_right hi)
    rw [← show (∑ i ∈ range n, g i) = ∑ i ∈ range n, terms F ρ i from
      sum_congr rfl (fun i hi => ite_eq_left hi)]
    exact hs
  apply hasSum_le _ (hc.sum.hasSum.mul_left (n:ℝ)) (he.sum.hasSum.add (hg.mul_left (n:ℝ)))
  intro i
  dsimp only [g]
  by_cases hi : i ∈ range n
  · rw [ite_eq_left hi]
    refine le_add_of_nonneg_of_le (hf.eu.terms hr i) (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hl i) (hf i)
  rw [ite_eq_right hi,mul_zero,add_zero,terms_eu]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp (mt mem_range.mpr hi))
    (hf.terms hr i)

namespace Seed
variable (h : Seed F ρ)
include h

lemma trunk_gt (hr : 0 < r) (hl : r < ρ) : 0 < val (trunk F) r :=
  lt_of_lt_of_le (by positivity) (h.trunk_ge hr.le hl)

lemma mean_limit : Tendsto (mean (trunk F)) (𝓝[<] ρ) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (b+1)
  filter_upwards [inside_event h.rad, h.trunk_limit.eventually
    (eventually_ge_atTop ((n:ℝ)*∑ i ∈ range n, terms (trunk F) ρ i))] with x hx hy
  have hp := h.trunk_gt hx.1 hx.2
  apply (le_div_iff₀ hp).mpr
  have hb := mean_low h.trunk_pos (h.trunk_conv hx.1.le hx.2) (h.trunk_eu hx.1.le hx.2)
    hx.1.le hx.2.le n
  linarith [mul_lt_mul_of_pos_right hn hp]
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def law (T : PowerSeries ℝ) (x : ℝ) (n : ℕ) := terms T x n / val T x
def spread (T : PowerSeries ℝ) (x : ℝ) :=
  val (eu (eu T)) x / val T x - mean T x ^ 2

structure Regular (T : PowerSeries ℝ) (r : ℝ) : Prop where
  pos : Pos T
  rad : 0 < r
  zero : constantCoeff T = 0
  one : 0 < coeff 1 T
  two : 0 < coeff 2 T
  inside : ∃ y, r < y ∧ Conv T y

lemma Seed.regular (h : Seed F ρ) (hr : 0 < r) (hl : r < ρ) : Regular (trunk F) r := by
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  exact ⟨h.trunk_pos,hr,h.trunk_zero,by rw [h.trunk_low.1];norm_num,h.trunk_low.2,
    y,hy,h.trunk_conv (hr.trans hy).le hy'⟩

namespace Regular
variable (h : Regular T r)
include h

lemma eu_in : Regular (eu T) r := by
  obtain ⟨y,hy,hy'⟩ := h.inside
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  refine ⟨h.pos.eu,h.rad,eu_zero _,?_,?_,z,hz,hy'.eu_in (h.rad.trans hz).le hz'⟩
  · simpa [coeff_eu] using h.one
  rw [coeff_eu]
  exact mul_pos (by norm_num) h.two

lemma conv : Conv T r := by
  obtain ⟨y,hy,hy'⟩ := h.inside
  exact hy'.mono h.rad.le hy.le

lemma deriv_eq : HasDerivAt (val T) (val (eu T) r / r) r := by
  obtain ⟨y,hy,hy'⟩ := h.inside
  exact hy'.deriv_inside h.rad hy

lemma term_one : 0 < terms T r 1 := mul_pos h.one (pow_pos h.rad _)
lemma term_two : 0 < terms T r 2 := mul_pos h.two (pow_pos h.rad _)
lemma gt : 0 < val T r := h.term_one.trans_le (h.pos.val_le h.conv h.rad.le 1)

lemma law_ps (n : ℕ) : 0 ≤ law T r n := div_nonneg (h.pos.terms h.rad.le n) h.gt.le
lemma law_one : 0 < law T r 1 := div_pos h.term_one h.gt
lemma law_two : 0 < law T r 2 := div_pos h.term_two h.gt

lemma law_sum : HasSum (law T r) 1 := by
  have ht := h.conv.sum.hasSum.div_const (val T r)
  change HasSum (law T r) (val T r / val T r) at ht
  rwa [div_self h.gt.ne'] at ht

lemma law_mean : HasSum (fun n : ℕ => (n:ℝ)*law T r n) (mean T r) := by
  simpa only [terms_eu,mul_div_assoc,law,mean,val] using
    h.eu_in.conv.sum.hasSum.div_const (val T r)

end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

namespace Regular
variable (h : Regular T r)
include h

lemma mean_gt : 1 < mean T r := by
  rw [← h.law_sum.tsum_eq,← h.law_mean.tsum_eq]
  apply Summable.tsum_lt_tsum (i:=2) _ _ h.law_sum.summable h.law_mean.summable
  · intro i
    rcases i.eq_zero_or_pos with hz|hp
    · simp [hz,law,terms,coeff_zero_eq_constantCoeff,h.zero]
    exact le_mul_of_one_le_left (h.law_ps _) (by exact_mod_cast hp)
  exact lt_mul_of_one_lt_left h.law_two (by norm_num)

lemma second_moment : HasSum (fun n : ℕ => (n:ℝ)^2*law T r n)
    (val (eu (eu T)) r / val T r) := by
  simpa only [terms_eu,mul_div_assoc,law,val,pow_two,mul_assoc] using
    h.eu_in.eu_in.conv.sum.hasSum.div_const (val T r)

lemma variance : HasSum (fun n : ℕ => ((n:ℝ)-mean T r)^2 * law T r n) (spread T r) := by
  have hs := (h.second_moment.sub (h.law_mean.mul_left (2*mean T r))).add
    (h.law_sum.mul_left (mean T r ^ 2))
  convert hs using 1
  · ext n;ring
  unfold spread
  ring

lemma spread_gt : 0 < spread T r := by
  rw [← h.variance.tsum_eq]
  refine lt_of_lt_of_le ?_ (h.variance.summable.le_tsum 1
    (fun j _ => mul_nonneg (sq_nonneg _) (h.law_ps _)))
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa using h.mean_gt.ne))) h.law_one

lemma deriv_mean : HasDerivAt (mean T) (spread T r / r) r := by
  apply (h.eu_in.deriv_eq.div h.deriv_eq h.gt.ne').congr_deriv
  have ht := h.gt
  have hr := h.rad
  unfold spread mean
  field_simp

end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma between_limits {f : ℝ → ℝ} (hr : 0 < ρ)
    (hc : ContinuousOn f (Set.Ioo 0 ρ)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hi : Tendsto f (𝓝[<] ρ) atTop) (hb : x < y) :
    ∃ r ∈ Set.Ioo 0 ρ, f r = y := by
  obtain ⟨a,ha,hb'⟩ := ((show ∀ᶠ r in 𝓝[>] 0, r ∈ Set.Ioo 0 ρ by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
      with u hu hu' using ⟨hu,hu'⟩).and (h0.eventually_lt_const hb)).exists
  obtain ⟨b,hc',hd⟩ := ((inside_event hr).and (hi.eventually (eventually_ge_atTop y))).exists
  exact isPreconnected_Ioo.intermediate_value ha hc' hc ⟨hb'.le,hd⟩

namespace Seed
variable (h : Seed F ρ)
include h

lemma mean_cont : ContinuousOn (mean (trunk F)) (Set.Ioo 0 ρ) :=
  fun _ hx => (h.regular hx.1 hx.2).deriv_mean.continuousAt.continuousWithinAt

lemma mean_mono : StrictMonoOn (mean (trunk F)) (Set.Ioo 0 ρ) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) h.mean_cont
  rw [interior_Ioo]
  intro x hx
  have hu := h.regular hx.1 hx.2
  rw [hu.deriv_mean.deriv]
  exact div_pos hu.spread_gt hx.1

lemma mean_hit (hd : δ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r ∈ Set.Ioo 0 ρ, mean (trunk F) r = 1/δ :=
  between_limits h.rad h.mean_cont h.mean_zero h.mean_limit
    ((lt_div_iff₀ hd.1).mpr (by rw [one_mul];exact hd.2))

lemma trunk_hit : ∃ r ∈ Set.Ioo 0 ρ, val (trunk F) r = 1 := by
  refine between_limits (x:=0) h.rad ?_ ?_ h.trunk_limit zero_lt_one
  · exact fun _ hx => (h.regular hx.1 hx.2).deriv_eq.continuousAt.continuousWithinAt
  have ht := ((h.trunk_conv (half_pos h.rad).le (half_lt_self h.rad)).at_zero
    (half_pos h.rad)).continuousAt
  rw [ContinuousAt,val_zero,h.trunk_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma trunk_mono : StrictMonoOn (val (trunk F)) (Set.Ioo 0 ρ) := by
  intro a ha b hb hab
  exact h.trunk_pos.rising (h.trunk_conv hb.1.le hb.2) ha.1.le hab
    (by decide : 0 < 1) (h.regular hb.1 hb.2).one
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def height (T : PowerSeries ℝ) (δ x : ℝ) := (val T x)^δ/x
def cost (T : PowerSeries ℝ) (δ x : ℝ) := δ * Real.log (val T x) - Real.log x

namespace Regular
variable (h : Regular T r)
include h

lemma cost_log (δ : ℝ) : cost T δ r = Real.log (height T δ r) := by
  rw [height,Real.log_div (Real.rpow_pos_of_pos h.gt _).ne' h.rad.ne',
    Real.log_rpow h.gt,cost]

lemma deriv_cost (δ : ℝ) : HasDerivAt (cost T δ) ((δ*mean T r-1)/r) r := by
  apply (((h.deriv_eq.log h.gt.ne').const_mul δ).sub (Real.hasDerivAt_log h.rad.ne')).congr_deriv
  have ht := h.gt
  have hr := h.rad
  unfold mean
  field_simp

lemma height_pos (δ : ℝ) : 0 < height T δ r :=
  div_pos (Real.rpow_pos_of_pos h.gt _) h.rad
end Regular

namespace Seed
variable (h : Seed F ρ)
include h

lemma height_gt (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo 0 ρ) :
    248 < height (trunk F) δ r := by
  have hu : 248*r < 1 := by linarith [hr.2,h.rad_bound]
  have hx : 0 < 248*r := mul_pos (by norm_num) hr.1
  apply (lt_div_iff₀ hr.1).mpr
  calc
    _ = (248*r)^(1:ℝ) := (Real.rpow_one _).symm
    _ < (248*r)^δ := Real.rpow_lt_rpow_of_exponent_gt hx hu hd.2
    _ ≤ _ := Real.rpow_le_rpow hx.le (h.trunk_ge hr.1.le hr.2) hd.1.le

lemma cost_cont (δ : ℝ) : ContinuousOn (cost (trunk F) δ) (Set.Ioo 0 ρ) :=
  fun _ hx => ((h.regular hx.1 hx.2).deriv_cost δ).continuousAt.continuousWithinAt

end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

namespace Seed
variable (h : Seed F ρ)
include h

lemma height_min (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo 0 ρ)
    (he : mean (trunk F) r = 1/δ) (hx : x ∈ Set.Ioo 0 ρ) (hn : x ≠ r) :
    height (trunk F) δ r < height (trunk F) δ x := by
  have hv := h.regular hr.1 hr.2
  have hw := h.regular hx.1 hx.2
  apply (Real.log_lt_log_iff (hv.height_pos δ) (hw.height_pos δ)).mp
  rw [← hv.cost_log,← hw.cost_log]
  have hq : δ*mean (trunk F) r = 1 := by rw [he,mul_one_div_cancel hd.1.ne']
  rcases hn.lt_or_gt with hlt|hlt
  · have hi : Set.Icc x r ⊆ Set.Ioo 0 ρ :=
      fun _ hy => ⟨hx.1.trans_le hy.1,hy.2.trans_lt hr.2⟩
    have hm : StrictAntiOn (cost (trunk F) δ) (Set.Icc x r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((h.cost_cont δ).mono hi)
      rw [interior_Icc]
      intro y hy
      have hy' := hi (Set.Ioo_subset_Icc_self hy)
      rw [((h.regular hy'.1 hy'.2).deriv_cost δ).deriv]
      apply div_neg_of_neg_of_pos _ hy'.1
      apply sub_neg.mpr
      rw [← hq]
      exact mul_lt_mul_of_pos_left (h.mean_mono hy' hr hy.2) hd.1
    exact hm (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  have hi : Set.Icc r x ⊆ Set.Ioo 0 ρ :=
    fun _ hy => ⟨hr.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  have hm : StrictMonoOn (cost (trunk F) δ) (Set.Icc r x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((h.cost_cont δ).mono hi)
    rw [interior_Icc]
    intro y hy
    have hy' := hi (Set.Ioo_subset_Icc_self hy)
    rw [((h.regular hy'.1 hy'.2).deriv_cost δ).deriv]
    apply div_pos _ hy'.1
    apply sub_pos.mpr
    rw [← hq]
    exact mul_lt_mul_of_pos_left (h.mean_mono hr hy' hy.1) hd.1
  exact hm (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def wt (F : PowerSeries ℝ) (g : ℕ) := score F ^ g * F ^ (2*g-2)

namespace Seed
variable (h : Seed F ρ)
include h

lemma score_conv (hr : 0 < r) (hl : r < ρ) : Conv (score F) r :=
  h.density_conv.eu_in hr.le hl

lemma score_gt (hr : 0 < r) (hl : r < ρ) : 0 < val (score F) r := by
  have hf := h.conv.mono hr.le hl.le
  have hd := h.density_conv.mono hr.le hl.le
  have he := h.eu_conv.mono hr.le hl.le
  have hs := h.score_conv hr hl
  have h1 : 0 < val F r := zero_lt_one.trans_le (h.eval_ge hr.le hl.le)
  have h2 : 0 < val (eu F) r := by
    apply lt_of_lt_of_le _ (h.pos.eu.val_le he hr.le 1)
    simp only [terms,coeff_eu,h.one]
    positivity
  have hk : val (density F) r < 1 := by
    apply lt_of_mul_lt_mul_right _ h1.le
    have ht := h.pole_lt hr.le hl
    rw [pole,val_add ((conv_one _).sub hf) he,val_sub (conv_one _) hf,val_one] at ht
    rw [← val_mul hd hf,← h.eq_eu,one_mul]
    linarith
  have hu : val (eu F) r ≤ val (eu (eu F)) r := by
    apply he.sum.tsum_le_tsum _ (h.eu_conv.eu_in hr.le hl).sum
    intro i
    rw [terms_eu (eu F)]
    rcases i.eq_zero_or_pos with h0|hi
    · simp [h0,terms_eu]
    exact le_mul_of_one_le_left (h.pos.eu.terms hr.le i) (by exact_mod_cast hi)
  have hv : eu (eu F) = score F * F + density F * eu F := by
    exact (congrArg eu h.eq_eu).trans (eu_mul _ _)
  rw [hv,val_add (hs.mul hf) (hd.mul he),val_mul hs hf,val_mul hd he] at hu
  apply pos_of_mul_pos_left _ h1.le
  linarith [mul_lt_mul_of_pos_right hk h2]

lemma weight (hr : 0 < r) (hl : r < ρ) (g : ℕ) :
    Conv (wt F g) r ∧ 0 < val (wt F g) r := by
  have hf := h.conv.mono hr.le hl.le
  have hs := h.score_conv hr hl
  refine ⟨(hs.pow _).mul (hf.pow _),?_⟩
  rw [wt,val_mul (hs.pow _) (hf.pow _),val_pow hs,val_pow hf]
  exact mul_pos (pow_pos (h.score_gt hr hl) _)
    (pow_pos (zero_lt_one.trans_le (h.eval_ge hr.le hl.le)) _)
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma transform_mul (hf : Conv F r) (hg : Conv G r) (x : ℝ) :
    transform (terms (F*G) r) x = transform (terms F r) x * transform (terms G r) x := by
  rw [transform,transform,transform,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (transform_sumble hf.sum x).norm (transform_sumble hg.sum x).norm]
  apply tsum_congr
  intro n
  rw [terms_mul,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp,Nat.cast_add,add_mul,wave_add,Complex.ofReal_mul]
  ring

lemma transform_pow (hf : Conv F r) (x : ℝ) (n : ℕ) :
    transform (terms (F^n) r) x = transform (terms F r) x ^n := by
  induction n with
  | zero => simp [terms_one,transform_spike,wave_zero]
  | succ n ih => rw [pow_succ,pow_succ,transform_mul (hf.pow n) hf,ih]

lemma transform_law (T : PowerSeries ℝ) (r x : ℝ) :
    transform (law T r) x = transform (terms T r) x / val T r := by
  rw [transform,transform,← tsum_div_const]
  apply tsum_congr
  intro n
  rw [law,Complex.ofReal_div,div_mul_eq_mul_div]

def mass (W T : PowerSeries ℝ) (r : ℝ) (m n : ℕ) :=
  terms (W*T^n) r m / (val T r)^n

lemma mass_formula (hw : Conv W r) (ht : Conv T r) (m n : ℕ) :
    (∫ x in -π..π, transform (terms W r) x * (transform (law T r) x)^n * wave (-(m*x))) =
      (mass W T r m n:ℂ)*(2*π) := by
  rw [mass,Complex.ofReal_div,div_mul_eq_mul_div,← transform_coeff (hw.mul (ht.pow n)).sum m,
    ← intervalIntegral.integral_div]
  simp_rw [transform_mul hw (ht.pow n),transform_pow ht,transform_law,div_pow,
    Complex.ofReal_pow,← mul_div_assoc,div_mul_eq_mul_div]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def standardized (T : PowerSeries ℝ) (r : ℝ) (n : ℕ) :=
  ((n:ℝ)-mean T r)/√(spread T r)

namespace Regular
variable (h : Regular T r)
include h

def pmf : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (law T r n),by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg h.law_ps h.law_sum.summable,
      h.law_sum.tsum_eq,ENNReal.ofReal_one]⟩

lemma pmf_val (n : ℕ) : h.pmf n = ENNReal.ofReal (law T r n) := rfl

lemma pmf_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (f : ℕ → E) (hs : Summable (fun n => ‖f n‖ * law T r n)) :
    (∫ n, f n ∂h.pmf.toMeasure) = ∑' n, law T r n • f n := by
  have hi : Integrable f h.pmf.toMeasure := by
    refine ⟨(measurable_of_countable f).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),h.pmf_val,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (norm_nonneg _) (h.law_ps i)) hs]
    exact ENNReal.ofReal_lt_top
  rw [PMF.integral_eq_tsum _ _ hi]
  simp_rw [h.pmf_val,ENNReal.toReal_ofReal (h.law_ps _)]

lemma expect {f : ℕ → ℝ} (hs : HasSum (fun n => f n * law T r n) a) :
    (∫ n, f n ∂h.pmf.toMeasure) = a := by
  rw [h.pmf_int]
  · simpa only [smul_eq_mul,mul_comm] using hs.tsum_eq
  have hm := hs.summable.norm
  simp_rw [norm_mul,Real.norm_of_nonneg (h.law_ps _)] at hm
  exact hm

end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def centered (T : PowerSeries ℝ) (r x : ℝ) :=
  transform (law T r) x * wave (-(mean T r * x))

namespace Regular
variable (h : Regular T r)
include h

lemma expect_std : (∫ n, standardized T r n ∂h.pmf.toMeasure) = 0 := by
  apply h.expect
  have ht := (h.law_mean.sub (h.law_sum.mul_left (mean T r))).div_const (√(spread T r))
  rw [mul_one,sub_self,zero_div] at ht
  convert ht using 1
  ext n
  unfold standardized
  ring

lemma expect_std_sq : (∫ n, (standardized T r ^ 2) n ∂h.pmf.toMeasure) = 1 := by
  apply h.expect
  have ht := h.variance.div_const (spread T r)
  rw [div_self h.spread_gt.ne'] at ht
  convert ht using 1
  ext n
  simp only [Pi.pow_apply,standardized,div_pow,Real.sq_sqrt h.spread_gt.le]
  ring

lemma char_eq (x : ℝ) :
    charFun (h.pmf.toMeasure.map (standardized T r)) (x * √(spread T r)) = centered T r x := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable
    (by apply Continuous.aestronglyMeasurable;fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  change (∫ n, wave (x * √(spread T r) * standardized T r n) ∂h.pmf.toMeasure) = _
  rw [h.pmf_int,centered,transform,← tsum_mul_right]
  · apply tsum_congr
    intro n
    rw [Complex.real_smul, mul_assoc (G:=ℂ),← wave_add]
    have hz := Real.sqrt_pos_of_pos h.spread_gt
    congr 2
    rw [standardized]
    field_simp
    ring
  simp_rw [wave_norm,one_mul]
  exact h.law_sum.summable

lemma clt (x : ℝ) :
    Tendsto (fun n : ℕ => centered T r (x/√(n:ℝ)) ^ n) atTop
      (𝓝 (Complex.exp ((-(spread T r / 2)*x^2 : ℝ):ℂ))) := by
  have ht := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow
    (measurable_of_countable (standardized T r)).aemeasurable
    h.expect_std h.expect_std_sq (x * √(spread T r))
  convert ht using 1
  · ext n : 1
    rw [← h.char_eq]
    congr 2
    ring
  congr 2
  push_cast
  rw [mul_pow,← Complex.ofReal_pow (√(spread T r)),Real.sq_sqrt h.spread_gt.le]
  ring
end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def band (n : ℕ) := Set.Ioc (-π * √(n:ℝ)) (π * √(n:ℝ))

def offset (T : PowerSeries ℝ) (r : ℝ) (m n : ℕ) := ((n:ℝ)*mean T r - m) / √(n:ℝ)

def kernel (W T : PowerSeries ℝ) (r : ℝ) (n : ℕ) (z x : ℝ) :=
  transform (terms W r) (x/√(n:ℝ)) * (centered T r (x/√(n:ℝ)))^n * wave (z*x)

lemma wave_pow (x : ℝ) (n : ℕ) : wave x ^ n = wave (n*x) := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,wave_add]

lemma kernel_eq (W T : PowerSeries ℝ) (r : ℝ) (m n : ℕ) (x : ℝ) :
    kernel W T r n (offset T r m n) x =
      transform (terms W r) (x/√(n:ℝ)) * transform (law T r) (x/√(n:ℝ)) ^ n *
        wave (-(m*(x/√(n:ℝ)))) := by
  unfold kernel centered offset
  rw [mul_pow,wave_pow,← mul_assoc (G:=ℂ),mul_assoc (G:=ℂ) _ (wave _) _,← wave_add]
  congr 2
  ring

lemma scaled_mass (hw : Conv W r) (ht : Conv T r) (m n : ℕ) (hn : 0 < n) :
    (∫ x, (band n).indicator (kernel W T r n (offset T r m n)) x) =
      ((√(n:ℝ) * mass W T r m n:ℝ):ℂ)*(2*π) := by
  have hz : 0 < √(n:ℝ) := by positivity
  have hp : -π * √(n:ℝ) ≤ π * √(n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hz.le
  rw [band,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hp]
  simp_rw [kernel_eq]
  rw [intervalIntegral.integral_comp_div (fun x =>
    transform (terms W r) x * transform (law T r) x ^ n * wave (-(m*x))) hz.ne',
    mul_div_cancel_right₀ _ hz.ne',mul_div_cancel_right₀ _ hz.ne',mass_formula hw ht,
    Complex.real_smul,Complex.ofReal_mul,mul_assoc]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

def decay (T : PowerSeries ℝ) (r : ℝ) := min (law T r 1) (law T r 2) / π^2

namespace Regular
variable (h : Regular T r)
include h

lemma decay_pos : 0 < decay T r :=
  div_pos (lt_min h.law_one h.law_two) (by positivity)

lemma bound_centered (hx : |x| ≤ π) : ‖centered T r x‖ ≤ Real.exp (-(decay T r)*x^2) := by
  rw [centered,norm_mul,wave_norm,mul_one]
  exact transform_gauss (i:=1) h.law_sum h.law_ps
    (le_min (h.law_ps 1) (h.law_ps 2)) (min_le_left _ _) (min_le_right _ _) hx

lemma kernel_cont (hw : Conv W r) (n : ℕ) (z : ℝ) : Continuous (kernel W T r n z) := by
  have hu := transform_cont hw.sum
  have hv := transform_cont h.law_sum.summable
  unfold kernel centered wave
  fun_prop

lemma bound_kernel (hw : Conv W r) (z x : ℝ) (hn : 0 < n) :
    ‖(band n).indicator (kernel W T r n z) x‖ ≤
      (∑' i, |terms W r i|) * Real.exp (-decay T r*x^2) := by
  have ht : 0 ≤ ∑' i, |terms W r i| := tsum_nonneg fun i => abs_nonneg _
  by_cases hx : x ∈ band n
  · rw [Set.indicator_of_mem hx,kernel,norm_mul,wave_norm,mul_one,norm_mul,norm_pow]
    refine mul_le_mul (transform_bound hw.sum _) ?_ (by positivity) ht
    have hs : 0 < √(n:ℝ) := by positivity
    have ha : |x/√(n:ℝ)| ≤ π := by
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
      exact abs_le.mpr ⟨by rw [← neg_mul];exact hx.1.le,hx.2⟩
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (h.bound_centered ha) n)
    rw [← Real.exp_nat_mul,div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    apply le_of_eq
    congr 1
    have hn' : 0 < (n:ℝ) := by positivity
    field_simp
  rw [Set.indicator_of_notMem hx,norm_zero]
  positivity
end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

variable {p q : ℕ → ℕ} {u₀ : ℕ → ℝ}
lemma sqrt_limit (hq : Tendsto q atTop atTop) : Tendsto (fun i => √(q i:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hq)

lemma band_limit (hq : Tendsto q atTop atTop) (x : ℝ) : ∀ᶠ i in atTop, x ∈ band (q i) := by
  filter_upwards [((sqrt_limit hq).const_mul_atTop Real.pi_pos).eventually
    (eventually_gt_atTop |x|)] with i hi
  rw [abs_lt] at hi
  exact ⟨by rw [neg_mul];exact hi.1,hi.2.le⟩

def clim (W T : PowerSeries ℝ) (r y x : ℝ) : ℂ :=
  val W r * (wave (y*x) * (Real.exp (-(spread T r/2)*x^2):ℂ))

namespace Regular
variable (h : Regular T r)
include h

lemma kernel_limit (hw : Conv W r) (hq : Tendsto q atTop atTop)
    (hz : Tendsto u₀ atTop (𝓝 y)) (x : ℝ) :
    Tendsto (fun i => (band (q i)).indicator (kernel W T r (q i) (u₀ i)) x)
      atTop (𝓝 (clim W T r y x)) := by
  have hf := (transform_cont hw.sum).continuousAt.tendsto.comp
    ((sqrt_limit hq).const_div_atTop x)
  have hc := (h.clt x).comp hq
  have hv := continuous_wave.continuousAt.tendsto.comp (hz.mul_const x)
  have ht := (hf.mul hc).mul hv
  rw [transform_zero,← Complex.ofReal_exp,mul_assoc,mul_comm _ (wave _)] at ht
  apply ht.congr'
  filter_upwards [band_limit hq x] with i hi
  rw [Set.indicator_of_mem hi]
  rfl

lemma integral_limit (hw : Conv W r) (hq : Tendsto q atTop atTop)
    (hz : Tendsto u₀ atTop (𝓝 y)) :
    Tendsto (fun i => ∫ x, (band (q i)).indicator (kernel W T r (q i) (u₀ i)) x)
      atTop (𝓝 (∫ x, clim W T r y x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (∑' i, |terms W r i|) * Real.exp (-decay T r*x^2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i =>
      (h.kernel_cont hw (q i) (u₀ i)).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    exact Eventually.of_forall fun x => h.bound_kernel hw _ x hi
  · exact (integrable_exp_neg_mul_sq h.decay_pos).const_mul _
  exact Eventually.of_forall (h.kernel_limit hw hq hz)
end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

variable {p q : ℕ → ℕ} {u₀ : ℕ → ℝ}
namespace Regular
variable (h : Regular T r)
include h

lemma mass_limit (hw : Conv W r) (hp : 0 < val W r) (hq : Tendsto q atTop atTop)
    (hz : Tendsto (fun i => offset T r (p i) (q i)) atTop (𝓝 y)) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (fun i => √(q i:ℝ)*mass W T r (p i) (q i)) atTop (𝓝 z) := by
  have hi := h.integral_limit hw hq hz
  have hb : 0 < spread T r/2 := half_pos h.spread_gt
  unfold clim at hi
  rw [integral_const_mul,gauss_wave hb,← Complex.ofReal_mul] at hi
  let z := val W r * (√(π/(spread T r/2)) * Real.exp (-y^2/(4*(spread T r/2))))
  have hv : 0 < z := by
    have hu := h.spread_gt
    unfold z
    positivity
  refine ⟨z/(2*π),by positivity,?_⟩
  have ht : Tendsto (fun i => (((√(q i:ℝ)*mass W T r (p i) (q i):ℝ)*(2*π):ℝ):ℂ))
      atTop (𝓝 (z:ℂ)) := by
    apply hi.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi'
    rw [scaled_mass hw h.conv _ _ hi',Complex.ofReal_mul]
    norm_num
  have ha := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,Complex.ofReal_re] at ha
  apply (ha.div_const (2*π)).congr'
  exact Eventually.of_forall fun i => mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)
end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

namespace Regular
variable (h : Regular T r)
include h

lemma uniform_mass (hw : Conv W r) (hp : 0 < val W r) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → |offset T r m n| ≤ A →
      C ≤ √(n:ℝ)*mass W T r m n := by
  by_contra! hn
  have hbad (i : ℕ) := hn (1/((i:ℝ)+1)) (by positivity) i
  choose p q hq hb hc using hbad
  have hq' : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with i hi using hi.trans (hq i)
  obtain ⟨y,_,f,hf,hy⟩ := (isCompact_Icc (a:=-A) (b:=A)).tendsto_subseq
    (x:=fun i => offset T r (p i) (q i)) (fun i => abs_le.mp (hb i))
  obtain ⟨z,hz,ht⟩ := h.mass_limit (p:=p ∘ f) hw hp (hq'.comp hf.tendsto_atTop) hy
  have hc' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hf.tendsto_atTop
  obtain ⟨i,hi⟩ := (hc'.eventually_lt ht hz).exists
  exact (hc (f i)).not_ge hi.le
end Regular

lemma root_dom (A : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, A * √(m:ℝ) ≤ ε * m := by
  filter_upwards [(sqrt_limit (q:=id) tendsto_id).eventually (eventually_ge_atTop (A/ε))]
    with m hm
  have h := (div_le_iff₀ he).mp hm
  calc
    _ ≤ (√(m:ℝ)*ε)*√(m:ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ε*m := by rw [mul_comm _ ε,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma offset_bound (he : mean T r = 1/δ) (hd : 0 < δ) (ha : 0 < A) (hn : 0 < n)
    (hw : |(n:ℝ)-δ*m| ≤ A*√(m:ℝ)) (hl : A*√(m:ℝ) ≤ δ/2*m) :
    δ/2*m ≤ (n:ℝ) ∧ |offset T r m n| ≤ (A/δ)/√(δ/2) := by
  have hm : δ/2*m ≤ (n:ℝ) := by linarith [(abs_le.mp hw).1]
  refine ⟨hm,?_⟩
  have hz : 0 < √(n:ℝ) := by positivity
  have hu := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul (by positivity : 0 ≤ δ/2)] at hu
  rw [offset,he,show (n:ℝ)*(1/δ)-m=(n-δ*m)/δ by field_simp,
    abs_div,abs_div,abs_of_pos hz,abs_of_pos hd,div_le_iff₀ hz]
  calc
    _ ≤ A*√(m:ℝ)/δ := div_le_div_of_nonneg_right hw hd.le
    _ = A/δ/√(δ/2) * (√(δ/2)*√(m:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

namespace Regular
variable (h : Regular T r)
include h

lemma window_mass (hw : Conv W r) (hp : 0 < val W r) (he : mean T r = 1/δ)
    (hd : 0 < δ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ m →
      |(n:ℝ)-δ*m| ≤ A*√(m:ℝ) → C ≤ √(m:ℝ)*mass W T r m n := by
  obtain ⟨c,hc,N,hN⟩ := h.uniform_mass hw hp (A/δ/√(δ/2))
  refine ⟨c,hc,?_⟩
  have hx : Tendsto (fun i : ℕ => δ/2 * (i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hx.eventually (eventually_ge_atTop (N:ℝ)),root_dom A (half_pos hd)]
    with m hm hm'
  intro n hn hnm ha'
  obtain ⟨hu,hv⟩ := offset_bound he hd ha hn ha' hm'
  have ht := hN m n (by exact_mod_cast hm.trans hu) hv
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hnm))
    (pos_of_mul_pos_right (hc.trans_le ht) (by positivity)).le)
end Regular
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma geometric_control (hr : 0 < R) (ht : 0 < t) (he : R < t^δ) (A : ℝ) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      |(n:ℝ)-δ*m| ≤ A*√(m:ℝ) → R^m/t^n ≤ y^m := by
  let b := (δ*Real.log t-Real.log R)/2
  have hb : 0 < b := by
    have hu := Real.log_lt_log hr he
    rw [Real.log_rpow ht] at hu
    exact half_pos (sub_pos.mpr hu)
  refine ⟨Real.exp (-b),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb),?_⟩
  filter_upwards [root_dom (A*|Real.log t|) hb] with m hm
  intro n hn
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_exp]
  have h1 : |((n:ℝ)-δ*m)*Real.log t| ≤ b*m := by
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
    rw [mul_right_comm]
    exact hm
  have h2 := (abs_le.mp h1).1
  unfold b at *
  linarith

lemma error_bound (hr : 0 < R) (ht : 0 < t) (he : R < t^δ)
    (hb : 0 < B) (hc : 0 < C) (A : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, |(n:ℝ)-δ*m| ≤ A*√(m:ℝ) →
      B*√(m:ℝ)*(R^m/t^n) ≤ C := by
  obtain ⟨y,hy,hy',hu⟩ := geometric_control hr ht he A
  have hs := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hy.le hy').const_mul B
  simp only [mul_zero,pow_one] at hs
  filter_upwards [hu,hs.eventually_lt_const hc,eventually_ge_atTop 1] with m hm hm' hm1
  intro n hn
  refine le_trans ?_ hm'.le
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,le_self_pow₀ (by exact_mod_cast hm1) (by decide : 2 ≠ 0)⟩) hb.le) (hm n hn) (by positivity) (by positivity)
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}

lemma absorb (hr : 0 < r) (ht : 0 < t) (hm : 0 < m)
    (h1 : C ≤ √(m:ℝ)*(x*r^m/t^n))
    (h2 : B*√(m:ℝ)*((R*r)^m/t^n) ≤ C/2) (h3 : x ≤ y+B*R^m) :
    C/2*t^n/(r^m*√(m:ℝ)) ≤ y := by
  let d := r^m*√(m:ℝ)/t^n
  have hd : 0 < d := by unfold d;positivity
  have hv : C ≤ x*d := by
    unfold d
    convert h1 using 1
    ring
  have hu : B*R^m*d ≤ C/2 := by
    unfold d
    rw [mul_pow] at h2
    convert h2 using 1
    ring
  rw [show C/2*t^n/(r^m*√(m:ℝ)) = C/2/d by unfold d;field_simp]
  apply (div_le_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_right h3 hd.le]

def Request (W T : PowerSeries ℝ) (R : ℝ) (g b : ℕ) (Q : ℕ → ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
    N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
    coeff m (W * T ^ (c + 1)) ≤ (Q m c : ℝ) / b + C * (R + ε) ^ m

def Result (T : PowerSeries ℝ) (g b : ℕ) (Q : ℕ → ℕ → ℕ) (δ r : ℝ) :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
    N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
    |(c : ℝ) + 1 - δ * m| ≤ A * Real.sqrt m →
    C * val T r ^ (c + 1) / (r ^ m * Real.sqrt m) ≤ (Q m c : ℝ) / b
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}
variable {g b₀ : ℕ} {Q : ℕ → ℕ → ℕ}

namespace Seed
variable (h : Seed F ρ)
include h

lemma lower (hg : 1 < g) (hR : 15 ≤ R) (hR' : R ≤ 248)
    (hQ : Request (wt F g) (trunk F) R g b₀ Q)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo 0 ρ)
    (he : mean (trunk F) r = 1/δ) : Result (trunk F) g b₀ Q δ r := by
  intro A ha
  have ht := h.regular hr.1 hr.2
  have hw := h.weight hr.1 hr.2 g
  obtain ⟨C,hc,hu⟩ := ht.window_mass hw.1 hw.2 he hd.1 ha
  obtain ⟨x,hx,hx'⟩ := exists_between (hR'.trans_lt (h.height_gt hd hr))
  obtain ⟨B,hb,N,hN⟩ := hQ (x-R) (sub_pos.mpr hx)
  rw [show R+(x-R)=x by ring] at hN
  have hx0 : 0 < x := by linarith
  have hv := error_bound (mul_pos hx0 hr.1) ht.gt ((lt_div_iff₀ hr.1).mp hx')
    hb (half_pos hc) A
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hu.and hv)
  refine ⟨C/2,half_pos hc,max M N,?_⟩
  intro m c hm hm' hc' hw'
  have hf : |((c+1:ℕ):ℝ)-δ*m| ≤ A*√(m:ℝ) := by simpa using hw'
  obtain ⟨h1,h2⟩ := hM m ((le_max_left _ _).trans hm)
  exact absorb hr.1 ht.gt (by omega : 0 < m)
    (h1 (c+1) (by omega) (by omega) hf) (h2 _ hf)
    (hN m c ((le_max_right _ _).trans hm) hm' hc')

lemma slope_eq (hr : r ∈ Set.Ioo 0 ρ) :
    r * deriv (val (trunk F)) r / val (trunk F) r = mean (trunk F) r := by
  rw [(h.regular hr.1 hr.2).deriv_eq.deriv,mul_div_cancel₀ _ hr.1.ne']
  rfl
end Seed
end Spectrum
end

noncomputable section
namespace Spectrum
open MeasureTheory
open scoped Real Topology Classical ComplexConjugate
open Filter Finset
variable {i j k n m d l M N : ℕ} {Y Z : ℂ}
  {a b c r s t x y u v z A B C H P R L δ ε α β θ : ℝ}
open PowerSeries
variable {P₀ F G T D W V : PowerSeries ℝ} {ρ : ℝ}
variable {g b₀ : ℕ} {Q : ℕ → ℕ → ℕ}

def Goal (T : PowerSeries ℝ) (ρ : ℝ) (g b : ℕ) (Q : ℕ → ℕ → ℕ) :=
  ∃ r : ℝ → ℝ,
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      r δ ∈ Set.Ioo 0 ρ ∧ r δ * deriv (val T) (r δ) / val T (r δ) = 1 / δ ∧
      (∀ x ∈ Set.Ioo 0 ρ, x * deriv (val T) x / val T x = 1 / δ → x = r δ) ∧
      248 < height T δ (r δ) ∧ Result T g b Q δ (r δ)) ∧
    ∃ d ∈ Set.Ioo (0 : ℝ) 1,
      val T (r d) = 1 ∧ (∀ x ∈ Set.Ioo 0 ρ, val T x = 1 → x = r d) ∧
      height T d (r d) = 1 / r d ∧ 496 < 1 / r d ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ ≠ d → height T δ (r δ) < height T d (r d)) ∧
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
        N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
        |(c : ℝ) + 1 - d * m| ≤ A * Real.sqrt m →
        C / (r d ^ m * Real.sqrt m) ≤ (Q m c : ℝ) / b

namespace Seed
variable (h : Seed F ρ)
include h

lemma best :
    ∃ d ∈ Set.Ioo (0:ℝ) 1, ∃ r ∈ Set.Ioo 0 ρ,
      mean (trunk F) r = 1/d ∧ val (trunk F) r = 1 := by
  obtain ⟨x,hx,ht⟩ := h.trunk_hit
  have hu := (h.regular hx.1 hx.2).mean_gt
  have hv := zero_lt_one.trans hu
  refine ⟨1/mean (trunk F) x,⟨one_div_pos.mpr hv,?_⟩,x,hx,?_,ht⟩
  · rwa [div_lt_iff₀ hv,one_mul]
  simp

lemma finish (hg : 1 < g) (hR : 15 ≤ R) (hR' : R ≤ 248)
    (hQ : Request (wt F g) (trunk F) R g b₀ Q) : Goal (trunk F) ρ g b₀ Q := by
  choose! r hr he using fun δ (hd : δ ∈ Set.Ioo (0:ℝ) 1) => h.mean_hit hd
  refine ⟨r,?_,?_⟩
  · intro δ hd
    have hu := hr δ hd
    have hv := he δ hd
    refine ⟨hu,(h.slope_eq hu).trans hv,?_,h.height_gt hd hu,h.lower hg hR hR' hQ hd hu hv⟩
    intro x hx hy
    exact h.mean_mono.injOn hx hu ((h.slope_eq hx).symm.trans (hy.trans hv.symm))
  obtain ⟨d,hd,x,hx,hm,ht⟩ := h.best
  have hu := hr d hd
  have hv := he d hd
  have hx' := h.mean_mono.injOn hx hu (hm.trans hv.symm)
  rw [hx'] at ht
  have hh (δ : ℝ) : height (trunk F) δ (r d) = 1 / r d := by
    rw [height,ht,Real.one_rpow]
  refine ⟨d,hd,ht,fun _ hy hy' => h.trunk_mono.injOn hy hu (hy'.trans ht.symm),hh _,?_,?_,?_⟩
  · rw [lt_div_iff₀ hu.1]
    linarith [h.cross_bound hu.1.le hu.2 ht]
  · intro δ hδ hn
    rw [hh d,← hh δ]
    apply h.height_min hδ (hr δ hδ) (he δ hδ) hu
    intro hh'
    rw [hh',he δ hδ] at hv
    exact hn (by simpa using hv)
  have hl := h.lower hg hR hR' hQ hd hu hv
  simpa only [Result,ht,one_pow,mul_one] using hl
end Seed
end Spectrum
end


theorem Conjectures.LanglandsBridges.SliceSlopeOptimalGrowth : (by
  classical
  exact
    ∀ (g : ℕ) (R : ℝ) (L : ℕ → ℕ),
      1 < g → 15 ≤ R → R ≤ 248 → L 1 = 248 → 3876 ≤ L 2 → (∀ n : ℕ, 0 < n → 0 < L n) →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
        Filter.atTop (nhds (1 : ℝ)) →
      let X := (PowerSeries.X : PowerSeries ℝ)
      let h := fun n : ℕ =>
        PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
          if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d))
      let F := PowerSeries.mk h
      let E := fun P : PowerSeries ℝ =>
        PowerSeries.mk (fun n : ℕ => (n : ℝ) * PowerSeries.coeff n P)
      let D := E F * F⁻¹
      let B := E D
      let T := D * (1 - D)⁻¹
      let evalAt := fun (P : PowerSeries ℝ) (r : ℝ) =>
        ∑' n : ℕ, PowerSeries.coeff n P * r ^ n
      let t := evalAt T
      ∀ (ρ : ℝ) (b : ℕ) (Q : ℕ → ℕ → ℕ),
        0 < ρ → ρ < 1 / R → evalAt D ρ = 1 → 0 < b →
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
          N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
          PowerSeries.coeff m (B ^ g * F ^ (2 * g - 2) * T ^ (c + 1)) ≤
            (Q m c : ℝ) / b + C * (R + ε) ^ m) →
        ∃ r : ℝ → ℝ,
          let Λ := fun δ : ℝ => Real.rpow (t (r δ)) δ / r δ
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
            r δ ∈ Set.Ioo 0 ρ ∧ r δ * deriv t (r δ) / t (r δ) = 1 / δ ∧
            (∀ x ∈ Set.Ioo 0 ρ, x * deriv t x / t x = 1 / δ → x = r δ) ∧
            248 < Λ δ ∧
            ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
              N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
              |(c : ℝ) + 1 - δ * m| ≤ A * Real.sqrt m →
              C * t (r δ) ^ (c + 1) / ((r δ) ^ m * Real.sqrt m) ≤ (Q m c : ℝ) / b) ∧
          ∃ d ∈ Set.Ioo (0 : ℝ) 1,
            t (r d) = 1 ∧ (∀ x ∈ Set.Ioo 0 ρ, t x = 1 → x = r d) ∧
            Λ d = 1 / r d ∧ 496 < 1 / r d ∧
            (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ ≠ d → Λ δ < Λ d) ∧
            ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m c : ℕ,
              N ≤ m → 30 * (2 * g - 2) < m → c < m + 1 - g →
              |(c : ℝ) + 1 - d * m| ≤ A * Real.sqrt m →
              C / ((r d) ^ m * Real.sqrt m) ≤ (Q m c : ℝ) / b) := by
  intro g R L hg hR hR' hL hL' _ _ X h F E D B T evalAt t ρ b Q hr _ hc _ hQ
  exact (Spectrum.seed hL hL' hr hc).finish hg hR hR' (b₀:=b) (Q:=Q) hQ
