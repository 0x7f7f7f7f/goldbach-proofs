import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdRestore
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdShift

section FileOrdGram

/-
Adapted from Gram.lean, BlockGram.lean, Padding.lean and RowGram.lean of Michał Wroński on the formal proof and exact computations
for the binary Goldbach exceptional set bound with exponent 0.1169,
HG-1169-Full, finite1169, https://doi.org/10.5281/zenodo.25476577.
Developed with ChatGPT (Codex, OpenAI). Licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/ .
Changes here: the cut is an arbitrary measurable set and the two thresholds are independent.
-/

namespace AdjacentPair.Ord
open MeasureTheory Filter ComplexConjugate
noncomputable section

variable {ι : Type} [Fintype ι]

def gram (f : ι → Torus → ℂ) (x y : Torus) := ∑ i, f i x * conj (f i y)

theorem gram_flip (f : ι → Torus → ℂ) (x y : Torus) :
    ‖gram f y x‖ = ‖gram f x y‖ := by
  conv_rhs => rw [← RCLike.norm_conj]
  simp only [gram, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

def dual (μ : Measure Torus) (g v : Torus → ℂ) := ∫ x, v x * conj (g x) ∂μ

theorem gram_identity (f : ι → Torus → ℂ) (g : Torus → ℂ)
    (μ : Measure Torus) [IsFiniteMeasure μ] (hf : ∀ i, Continuous (f i))
    (hg : Continuous g) :
    (∫ z, gram f z.1 z.2 * (conj (g z.1) * g z.2) ∂μ.prod μ) =
    ((∑ i, ‖dual μ g (f i)‖^2 : ℝ) : ℂ) := by
  let v (i : ι) (x : Torus) := f i x * conj (g x)
  have hc (i : ι) : Continuous (v i) := (hf i).mul (continuous_star.comp hg)
  let a (i : ι) (z : Torus × Torus) := v i z.1 * conj (v i z.2)
  have hi (i : ι) : Integrable (a i) (μ.prod μ) :=
    ((hc i).comp continuous_fst |>.mul (continuous_star.comp ((hc i).comp continuous_snd))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (z : Torus × Torus) :
      gram f z.1 z.2 * (conj (g z.1) * g z.2) = ∑ i, a i z := by
    rw [gram, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [a, v, map_mul, starRingEnd_self_apply]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => hi i), Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold a
  rw [integral_prod_mul (v i) (fun x => conj (v i x)), integral_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

theorem gram_dual (f : ι → Torus → ℂ) (g : Torus → ℂ)
    (μ : Measure Torus) [IsFiniteMeasure μ] (hf : ∀ i, Continuous (f i))
    (hg : Continuous g) (R : ℝ)
    (hr : ∀ᵐ x ∂μ, (∫ y, ‖gram f x y‖ ∂μ) ≤ R) :
    (∑ i, ‖dual μ g (f i)‖^2) ≤ R * (∫ x, ‖g x‖^2 ∂μ) := by
  let b (z : Torus × Torus) := ‖gram f z.1 z.2‖ * ‖g z.1‖^2
  let k (z : Torus × Torus) := gram f z.1 z.2 * (conj (g z.1) * g z.2)
  have hc : Continuous (fun z : Torus × Torus => gram f z.1 z.2) :=
    continuous_finsetSum _ (fun i _ => ((hf i).comp continuous_fst).mul
      (continuous_star.comp ((hf i).comp continuous_snd)))
  have hb : Integrable b (μ.prod μ) :=
    (hc.norm.mul ((hg.comp continuous_fst).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk : Integrable k (μ.prod μ) :=
    (hc.mul ((continuous_star.comp (hg.comp continuous_fst)).mul
      (hg.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => ‖g x‖^2) μ :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrow : (∫ z, b z ∂μ.prod μ) ≤ R * (∫ x, ‖g x‖^2 ∂μ) := by
    rw [integral_prod b hb, ← integral_const_mul]
    apply integral_mono_ae hb.integral_prod_left (hi.const_mul R)
    filter_upwards [hr] with x hx
    dsimp only [b]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have est : (∫ z, 2 * ‖k z‖ ∂μ.prod μ) ≤
      ∫ z, b z + b z.swap ∂μ.prod μ := by
    apply integral_mono (hk.norm.const_mul 2) (hb.add hb.swap)
    rintro ⟨x,y⟩
    simp only [Pi.add_apply, Function.comp_apply, k, b, Prod.swap_prod_mk, norm_mul, RCLike.norm_conj, gram_flip f x y]
    linarith only [mul_nonneg (norm_nonneg (gram f x y)) (sq_nonneg (‖g x‖-‖g y‖))]
  rw [integral_const_mul, integral_add hb (show Integrable (fun z : Torus × Torus => b z.swap) (μ.prod μ) from hb.swap), integral_prod_swap] at est
  have hn := norm_integral_le_integral_norm (μ := μ.prod μ) k
  have he : (∫ z, k z ∂μ.prod μ) = ((∑ i, ‖dual μ g (f i)‖^2 : ℝ) : ℂ) :=
    gram_identity f g μ hf hg
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hn
  linarith only [hn,est,hrow]

/-- The coefficient vector and the vector-valued polynomial have the same indices.
    Padding with zero coefficients is allowed in the definition of the kernel. -/
theorem gram_synthesis (f : ι → Torus → ℂ) (a : ι → ℂ)
    (μ : Measure Torus) [IsFiniteMeasure μ] (hf : ∀ i, Continuous (f i))
    (R : ℝ) (hn : 0 ≤ R) (hr : ∀ᵐ x ∂μ, (∫ y, ‖gram f x y‖ ∂μ) ≤ R) :
    (∫ x, ‖∑ i, a i * f i x‖^2 ∂μ) ≤ (∑ i, ‖a i‖^2) * R := by
  let g (x : Torus) := ∑ i, a i * f i x
  have hg : Continuous g := continuous_finsetSum _ (fun i _ => continuous_const.mul (hf i))
  let I := ∫ x, ‖g x‖^2 ∂μ
  have he : (I:ℂ) = ∑ i, a i * dual μ g (f i) := by
    have hc (i : ι) : Integrable (fun x => a i * (f i x * conj (g x))) μ :=
      (continuous_const.mul ((hf i).mul (continuous_star.comp hg))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h (x : Torus) : ((‖g x‖ ^ 2 : ℝ):ℂ) = ∑ i, a i * (f i x * conj (g x)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      conv_lhs => lhs; unfold g
      simp only [Finset.sum_mul, mul_assoc]
    unfold I
    rw [← integral_complex_ofReal]
    simp_rw [h]
    rw [integral_finsetSum _ (fun i _ => hc i)]
    simp only [integral_const_mul, dual]
  have hi : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have he' : I ≤ ∑ i, ‖a i‖ * ‖dual μ g (f i)‖ := by
    have h := norm_sum_le Finset.univ (fun i => a i * dual μ g (f i))
    rw [← he, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi] at h
    simpa only [norm_mul] using h
  have hsq := (pow_le_pow_left₀ hi he' 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖)
      (fun i => ‖dual μ g (f i)‖))
  have hs : I^2 ≤ ((∑ i, ‖a i‖^2) * R) * I := by
    rw [mul_assoc]
    exact hsq.trans (mul_le_mul_of_nonneg_left (gram_dual f g μ hf hg R hr)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hp : 0 < I
  · rw [sq] at hs
    exact (mul_le_mul_iff_left₀ hp).mp hs
  · exact (le_of_not_gt hp).trans (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn)

open Finset

def rectFamily (M : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (d : ↥(signedModes M))
    (x : Torus) : ℂ :=
  (Real.sqrt (fejerWeight M d.val) : ℂ) *
    ∑ n ∈ P, b n * fourier ((d.val + (M:ℤ)) * (n:ℤ)) x

theorem rectFamily_cont (M : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (d : ↥(signedModes M)) :
    Continuous (rectFamily M P b d) := by
  unfold rectFamily
  refine continuous_const.mul (continuous_finsetSum P ?_)
  intro n _
  exact continuous_const.mul (fourier _).continuous

private theorem rect_mode (M : ℕ) (P : Finset ℕ) (b : ℕ → ℂ)
    (d : ↥(signedModes M)) (x y : Torus) :
    rectFamily M P b d x * conj (rectFamily M P b d y) =
      ∑ a ∈ P, ∑ n ∈ P, (b n * conj (b a) * modePhase n a x y M) *
        ((fejerWeight M d.val : ℂ) * modePhase n a x y d.val) := by
  have hw : 0 ≤ fejerWeight M d.val := le_max_left _ _
  rw [rectFamily, rectFamily, map_mul, map_sum, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hw, mul_comm (∑ n ∈ P, b n * _), sum_mul_sum,
    mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [modePhase, add_mul, fourier_add, fourier_neg, map_mul]
  ring

/-- Only the factor b(n) conj(b(a)) and a phase of modulus one remain
outside the nonnegative square for each pair (n,a). -/
theorem rectFamily_gram (M : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (x y : Torus) :
    gram (rectFamily M P b) x y =
      ∑ a ∈ P, ∑ n ∈ P, (b n * conj (b a) * modePhase n a x y M) *
        (((‖∑ u ∈ range (2*M), modePhase n a x y u‖^2 : ℝ) : ℂ) / ((2*M:ℕ) : ℂ)) := by
  simp_rw [gram, rect_mode]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum, sum_coe_sort (signedModes M)
    (fun z => (fejerWeight M z : ℂ) * modePhase n a x y z), fejer_square]

private theorem phase_norm_one (n a : ℕ) (x y : Torus) (k : ℤ) :
    ‖modePhase n a x y k‖ = 1 := by
  rw [modePhase, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
    one_mul]

theorem rectFamily_major (I P : Finset ℕ) (Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (hM : 0 < M) (hQ : P.card = Q)
    (hbij : Set.BijOn (fun j => (p j, d j)) (I : Set ℕ)
      ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)))
    (N : ℕ) (b : ℕ → ℂ) (B : ℝ)
    (hP : P ⊆ Finset.Ico N (2*N)) (hb : ∀ n ∈ P, ‖b n‖ ≤ B) (hB : 0 ≤ B)
    (x y : Torus) :
    ‖gram (rectFamily M P b) x y‖ ≤ B^2 * fejerKernel I N Q M p d x y := by
  rw [rectFamily_gram, fejerKernel_squares I P Q M p d hM hQ hbij, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  let w (n : ℕ) := ‖∑ u ∈ range (2*M), modePhase n a x y u‖^2 / ((2*M:ℕ) : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hsub : (∑ n ∈ P, w n) ≤ ∑ n ∈ Ico N (2*N), w n :=
    sum_le_sum_of_subset_of_nonneg hP (fun n _ _ => hw n)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsub (sq_nonneg B))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, phase_norm_one, mul_one, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_natCast]
  rw [sq B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb a ha) (norm_nonneg _) hB) (hw n)

def rectPad (M : ℕ) (a : ℕ → ℂ) (d : ↥(signedModes M)) : ℂ :=
  if d.val ∈ Ico 0 (M:ℤ) then a (d.val.toNat + M) / (Real.sqrt (fejerWeight M d.val) : ℂ)
  else 0

theorem pad_sum {α : Type} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    (∑ d : ↥(signedModes M), if d.val ∈ Ico 0 (M:ℤ) then f d.val else 0) =
      ∑ u ∈ Ico M (2*M), f ((u:ℤ)-M) := by
  rw [sum_coe_sort (signedModes M) (fun d => if d ∈ Ico 0 (M:ℤ) then f d else 0),
    sum_ite_mem]
  refine sum_bij' (fun d _ => d.toNat + M) (fun u _ => (u:ℤ)-M) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x h
    simp only [signedModes, mem_inter, mem_Ioo, mem_Ico] at h ⊢
  all_goals first | omega | exact congrArg f (by omega)

theorem pad_weight {u M : ℕ} (hu : u ∈ Ico M (2*M)) :
    1/2 ≤ fejerWeight M ((u:ℤ)-M) := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hu
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hl' : (M:ℝ) ≤ u := by exact_mod_cast hl
  have hh' : (u:ℝ) < 2*M := by exact_mod_cast hh
  have h : ((u:ℝ)-M) / (2*M) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ (le_max_right _ _)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (sub_nonneg.mpr hl')]
  linarith

theorem pad_cost (M : ℕ) (a : ℕ → ℂ) :
    (∑ d, ‖rectPad M a d‖^2) ≤ 2 * ∑ u ∈ Ico M (2*M), ‖a u‖^2 := by
  let f (d : ℤ) := ‖a (d.toNat + M) / (Real.sqrt (fejerWeight M d) : ℂ)‖^2
  have e : (∑ d, ‖rectPad M a d‖^2) = ∑ u ∈ Ico M (2*M), f ((u:ℤ)-M) := by
    rw [← pad_sum]
    apply sum_congr rfl
    intro d _
    unfold rectPad
    split <;> simp [f]
  rw [e, mul_sum]
  apply sum_le_sum
  intro u hu
  have hh := pad_weight hu
  have hp : 0 < fejerWeight M ((u:ℤ)-M) := by linarith only [hh]
  have hid : ((u:ℤ)-M).toNat+M = u := by obtain ⟨_,_⟩ := mem_Ico.mp hu; omega
  unfold f
  rw [hid, norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hp.le,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖a u‖)]

def rectangle (M : ℕ) (P : Finset ℕ) (a b : ℕ → ℂ) (x : Torus) :=
  ∑ u ∈ Ico M (2*M), a u * ∑ n ∈ P, b n * fourier ((u:ℤ) * (n:ℤ)) x

theorem pad_expand (M : ℕ) (P : Finset ℕ) (a b : ℕ → ℂ) (x : Torus) :
    rectangle M P a b x = ∑ d : ↥(signedModes M), rectPad M a d *
      ((Real.sqrt (fejerWeight M d.val) : ℂ) *
        ∑ n ∈ P, b n * fourier ((d.val + (M:ℤ)) * (n:ℤ)) x) := by
  let f (d : ℤ) := a (d.toNat + M) / (Real.sqrt (fejerWeight M d) : ℂ) *
    ((Real.sqrt (fejerWeight M d) : ℂ) * ∑ n ∈ P, b n * fourier ((d + (M:ℤ)) * (n:ℤ)) x)
  symm
  trans ∑ u ∈ Ico M (2*M), f ((u:ℤ)-M)
  · rw [← pad_sum]
    apply sum_congr rfl
    intro d _
    unfold rectPad
    split <;> simp [f]
  apply sum_congr rfl
  intro u hu
  have hh := pad_weight hu
  have hp : 0 < fejerWeight M ((u:ℤ)-M) := by linarith only [hh]
  have hn : (Real.sqrt (fejerWeight M ((u:ℤ)-M)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hid : ((u:ℤ)-M).toNat+M = u := by obtain ⟨_,_⟩ := mem_Ico.mp hu; omega
  unfold f
  rw [hid,sub_add_cancel,← mul_assoc,div_mul_cancel₀ _ hn]

/-- The Fejér row cost on the part that survives both cuts. -/
theorem rectangle_L2 {A : Finset ℤ} {E : Set Torus}
    {M N : ℕ} (P : Finset ℕ) (s : PrimeModes) (a b : ℕ → ℂ)
    (hM : 0 < M) (hP : P ⊆ Ico N (2*N))
    (hbij : Set.BijOn (fun j => (s.p j, s.d j)) (s.I : Set ℕ)
      ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)))
    {B R D : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hb : ∀ p ∈ P, ‖b p‖ ≤ D) (he : MeasurableSet E)
    (ht : ∀ y ∈ E, 1 ≤ B * targetEnergy A y)
    (hr : ∀ x ∈ E, fejerIntegral A s.I N P.card M s.p s.d x ≤ R) :
    (∫ x in E, ‖rectangle M P a b x‖^2 ∂haar) ≤
      (2 * ∑ u ∈ Ico M (2*M), ‖a u‖^2) * (D^2 * (B * R)) := by
  have hf : FullModes s.I P.card M s.p s.d := ⟨hM, P, rfl, hbij⟩
  have hmaj := rectFamily_major s.I P P.card M s.p s.d hM rfl hbij N b D hP hb hD
  have hrect : rectangle M P a b = fun x =>
      ∑ i, rectPad M a i * rectFamily M P b i x := funext (pad_expand M P a b)
  rw [hrect]
  have hbudget : 0 ≤ D^2 * (B * R) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pad_cost M a) hbudget)
  apply gram_synthesis _ _ (haar.restrict E) (rectFamily_cont _ _ _) _ hbudget
  filter_upwards [ae_restrict_mem he] with x hx
  have hi : IntegrableOn
      (fun y => D^2 * fejerKernel s.I N P.card M s.p s.d x y) E haar :=
    ((fejer_cont _ _ _ _ _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  calc
    _ ≤ ∫ y in E, D^2 * fejerKernel s.I N P.card M s.p s.d x y ∂haar :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
        (Eventually.of_forall (hmaj x))
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (fejer_cut A s.I N P.card M s.p s.d x E B hB he ht (hf.pos N x)).trans
        (mul_le_mul_of_nonneg_left (hr x hx) hB)

end
end AdjacentPair.Ord

end FileOrdGram

section FileOrdHigh

/-! Common large rows. The cutoff is made with the absolute values of the
nonzero modes. This keeps every selected set periodic with the wheel. -/
namespace AdjacentPair.Ord
open MeasureTheory Filter Finset
noncomputable section

theorem rho_attained {A : Finset ℤ} {d : ℤ} (hn : rho A d ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ A, a - b = d := by
  by_contra! h
  apply hn
  unfold rho
  rw [sum_eq_zero fun a ha => sum_eq_zero fun b hb => ite_eq_right (h a ha b hb), zero_div]

def rowAbs (A : Finset ℤ) (s : PrimeModes) (N : ℕ) (x : Torus) : ℝ :=
  ∑ j ∈ s.I, rho A (s.freq j) * ‖dirichletRow N (s.d j) x‖

theorem rowAbs_cont (A : Finset ℤ) (s : PrimeModes) (N : ℕ) :
    Continuous (rowAbs A s N) := by
  unfold rowAbs
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (dirichletRow_cont _ _).norm

theorem rowAbs_nonneg (A : Finset ℤ) (s : PrimeModes) (N : ℕ) (x : Torus) :
    0 ≤ rowAbs A s N x := sum_nonneg fun _ _ => mul_nonneg (rho_nonneg _ _) (norm_nonneg _)

def high (A : Finset ℤ) (s : PrimeModes) (N : ℕ) (ν : ℝ) : Set Torus :=
  {x | 3/4 * ν * N ≤ rowAbs A s N x}

theorem high_measurable (A : Finset ℤ) (s : PrimeModes) (N : ℕ) (ν : ℝ) :
    MeasurableSet (high A s N ν) :=
  measurableSet_le measurable_const (rowAbs_cont A s N).measurable

/-- Zero autocorrelations need no comb estimate. -/
theorem rowAbs_integral {A : Finset ℤ} {s : PrimeModes} {N J : ℕ} {B R L : ℝ}
    {F : Torus → ℂ} (hf : Continuous F) (hJ : 0 < J) (hR : 0 < R)
    (hr : R^2 ≤ J) (hN : (J : ℝ)*R ≤ N)
    (h₁ : (∫ x, ‖F x‖^2 ∂haar) ≤ B)
    (h₂ : ∀ j ∈ s.I, rho A (s.freq j) ≠ 0 → combEnergy F J (s.d j) ≤ B*J)
    (h₃ : (∑ j ∈ s.I, rho A (s.freq j)) ≤ L) :
    R * (∫ x, ‖F x‖^2 * rowAbs A s N x ∂haar) ≤ 3 * (N : ℝ) * B * L := by
  have hB : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans h₁
  have hi (j : ℕ) : Integrable (fun x => rho A (s.freq j) *
      (‖F x‖^2 * ‖dirichletRow N (s.d j) x‖)) haar :=
    (continuous_const.mul ((hf.norm.pow 2).mul
      (dirichletRow_cont N (s.d j)).norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he (x : Torus) : ‖F x‖^2 * rowAbs A s N x =
      ∑ j ∈ s.I, rho A (s.freq j) * (‖F x‖^2 * ‖dirichletRow N (s.d j) x‖) := by
    rw [rowAbs, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j), mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [integral_const_mul, mul_left_comm, mul_comm (3 * (N:ℝ) * B)]
  by_cases hz : rho A (s.freq j) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (comb_energy_row hf hJ hR hr hN _ h₁ (h₂ j hj hz))
    (rho_nonneg _ _)

theorem high_mass {A : Finset ℤ} {s : PrimeModes} {N J : ℕ} {B R L ν : ℝ}
    {F : Torus → ℂ} (hf : Continuous F) (hJ : 0 < J) (hR : 0 < R)
    (hr : R^2 ≤ J) (hN : (J : ℝ)*R ≤ N) (hν : 0 < ν)
    (h₁ : (∫ x, ‖F x‖^2 ∂haar) ≤ B)
    (h₂ : ∀ j ∈ s.I, rho A (s.freq j) ≠ 0 → combEnergy F J (s.d j) ≤ B*J)
    (h₃ : (∑ j ∈ s.I, rho A (s.freq j)) ≤ L) :
    mass F (high A s N ν) ≤ 4 * B * L / (R * ν) := by
  let E := high A s N ν
  have hE : MeasurableSet E := high_measurable _ _ _ _
  have hN' : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hi : Integrable (fun x => ‖F x‖^2) haar :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖F x‖^2 * rowAbs A s N x) haar :=
    ((hf.norm.pow 2).mul (rowAbs_cont A s N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrow : (3/4 * ν * N) * mass F E ≤ ∫ x, ‖F x‖^2 * rowAbs A s N x ∂haar := by
    rw [mass, ← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := E) hc
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (rowAbs_nonneg _ _ _ x)))
    apply setIntegral_mono_on (hi.const_mul _).integrableOn hc.integrableOn hE
    intro x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hk := (mul_le_mul_of_nonneg_left hrow hR.le).trans
    (rowAbs_integral hf hJ hR hr hN h₁ h₂ h₃)
  change mass F E ≤ _
  apply (le_div_iff₀ (by positivity : 0 < R*ν)).mpr
  apply le_of_mul_le_mul_left _ hN'
  linarith only [hk]

theorem rectangle_far {A : Finset ℤ} {E : Set Torus}
    {M N : ℕ} (P : Finset ℕ) (s : PrimeModes) (a b : ℕ → ℂ)
    (hM : 0 < M) (hP : P ⊆ Ico N (2*N))
    (hbij : Set.BijOn (fun j => (s.p j, s.d j)) (s.I : Set ℕ)
      ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)))
    {B ν D : ℝ} (hB : 0 ≤ B) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hb : ∀ p ∈ P, ‖b p‖ ≤ D) (he : MeasurableSet E)
    (ht : ∀ y ∈ E, 1 ≤ B * targetEnergy A y)
    (hA : 0 < A.card) (hQ : 4 * (P.card : ℝ) ≤ ν * A.card)
    (hm : Disjoint E (high A s N ν)) :
    mass (rectangle M P a b) E ≤
      (2 * ∑ u ∈ Ico M (2*M), ‖a u‖^2) * (D^2 * (B * (ν*N))) := by
  apply rectangle_L2 P s a b hM hP hbij hB (by positivity) hD hb he ht
  intro x hx
  by_contra! h
  exact Set.disjoint_left.mp hm hx
    (fejer_high A s.I N P.card M s.p s.d x ν (by exact_mod_cast hA) hQ h.le)

theorem mode_step {A : Finset ℤ} {s : PrimeModes} {j W Z D : ℕ}
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, (a-b).natAbs ≤ D)
    (hp : W.Coprime (s.p j)) (hz : Z ≤ s.p j)
    (ht : rho A (s.freq j) ≠ 0) :
    (W:ℤ) ∣ s.d j ∧ (s.d j).natAbs * Z ≤ D := by
  obtain ⟨a,ha,b,hb,he⟩ := rho_attained ht
  have hw := dvd_sub (hA a ha) (hA b hb)
  have hD := hdiam a ha b hb
  rw [he, PrimeModes.freq, Int.natAbs_mul, Int.natAbs_natCast] at hD
  rw [he, PrimeModes.freq, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hw
  exact ⟨Int.natCast_dvd.mpr (hp.dvd_of_dvd_mul_right hw), (Nat.mul_le_mul_left _ hz).trans hD⟩

theorem high_mass_of_comb {A : Finset ℤ} {s : PrimeModes} {N J W Z D : ℕ}
    {B R L ν : ℝ} {F : Torus → ℂ} (hf : Continuous F)
    (hJ : 0 < J) (hR : 0 < R) (hr : R^2 ≤ J)
    (hN : (J : ℝ)*R ≤ N) (hν : 0 < ν) (hL : 0 ≤ L) (hlog : Real.log D ≤ L)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, (a-b).natAbs ≤ D)
    (hp : ∀ j ∈ s.I, W.Coprime (s.p j)) (hz : ∀ j ∈ s.I, Z ≤ s.p j)
    (h₁ : (∫ x, ‖F x‖^2 ∂haar) ≤ B)
    (h₂ : ∀ d : ℤ, d ≠ 0 → d.natAbs * Z ≤ D → combEnergy F J d ≤ B*J) :
    mass F (high A s N ν) ≤ 4 * B * L / (R * ν) := by
  apply high_mass hf hJ hR hr hN hν h₁
  · intro j hj ht
    exact h₂ _ (s.nz _ hj) (mode_step hA hdiam (hp _ hj) (hz _ hj) ht).2
  · apply s.weight_sum hL hlog
    exact fun a ha b hb => by exact_mod_cast hdiam a ha b hb

theorem high_period {A : Finset ℤ} {s : PrimeModes} {N W : ℕ} {ν : ℝ}
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (hp : ∀ j ∈ s.I, W.Coprime (s.p j))
    {x y : Torus} (he : ∀ n : ℤ, (W:ℤ) ∣ n → fourier n x = fourier n y) :
    x ∈ high A s N ν ↔ y ∈ high A s N ν := by
  suffices rowAbs A s N x = rowAbs A s N y by
    change 3/4 * ν * N ≤ rowAbs A s N x ↔ 3/4 * ν * N ≤ rowAbs A s N y
    rw [this]
  apply sum_congr rfl
  intro j hj
  by_cases hz : rho A (s.freq j) = 0
  · simp [hz]
  obtain ⟨a,ha,b,hb,h⟩ := rho_attained hz
  have hw := dvd_sub (hA a ha) (hA b hb)
  rw [h, PrimeModes.freq, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hw
  have hd : (W:ℤ) ∣ s.d j := Int.natCast_dvd.mpr ((hp j hj).dvd_of_dvd_mul_right hw)
  refine congrArg (rho A (s.freq j) * ·) (congrArg norm ?_)
  exact sum_congr rfl fun i _ => he _ (dvd_mul_of_dvd_left hd _)

end
end AdjacentPair.Ord

end FileOrdHigh

section FileOrdFar

/-! A far-frequency high-row estimate for an interior prime box. It is enough
to remove the unit densities of the individual steps on the far frequencies. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory Goldbach.DSBox
noncomputable section

theorem combEnergy_natAbs (F : Torus → ℂ) (H : ℕ) (d : ℤ) :
    combEnergy F H d = combEnergy F H d.natAbs := by
  by_cases hd : 0 ≤ d
  · rw [Int.natCast_natAbs, abs_of_nonneg hd]
  · rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hd)]
    simp only [combEnergy, comb_neg]

theorem combEnergy_split {F D : Torus → ℂ} (hf : Continuous F) (hd : Continuous D)
    (M U H : ℕ) (d : ℤ) :
    combEnergy (screened M U F) H d ≤
      2 * (combEnergy (fun x => F x - D x) H d +
        (H : ℝ)^2 * ∫ x, ‖screened M U D x‖^2 ∂haar) := by
  have hi : Integrable (fun x => ‖F x - D x‖^2 * ‖comb H d x‖^2) haar :=
    (((hf.sub hd).norm.pow 2).mul ((comb_cont H d).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖screened M U F x‖^2 * ‖comb H d x‖^2) haar :=
    (((screened_cont M U hf).norm.pow 2).mul ((comb_cont H d).norm.pow 2)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := (continuous_energy (screened_cont M U hd)).const_mul ((H : ℝ)^2)
  unfold combEnergy
  rw [← integral_const_mul, ← integral_add hi ht, ← integral_const_mul]
  apply integral_mono hc ((hi.add ht).const_mul _)
  intro x
  simp only [Pi.add_apply]
  have h : ‖screened M U F x‖ * ‖comb H d x‖ ≤
      ‖F x - D x‖ * ‖comb H d x‖ + (H : ℝ) * ‖screened M U D x‖ := by
    have e : screened M U F x =
        screened M U (fun y => F y - D y) x + screened M U D x := by
      simp [screened, mul_sub]
    rw [e]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul, mul_comm (H : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_right (screened_le _ _ _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (comb_trivial _ _ _) (norm_nonneg _))
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  nlinarith [sq_nonneg (‖F x - D x‖ * ‖comb H d x‖ - (H : ℝ) * ‖screened M U D x‖)]

def wordSeries (X : ℕ) (l : Intervals) : Torus → ℂ :=
  series (fun n => countWords l n) (Y X)

theorem wordSeries_cont (X : ℕ) (l : Intervals) : Continuous (wordSeries X l) := series_cont _ _

theorem wordSeries_sub (X d : ℕ) (l : Intervals) :
    (fun x => wordSeries X l x - series (densitySeq (density l) d) (Y X) x) =
      series (boxG l d) (Y X) := by
  funext x
  simp only [wordSeries, series, ← sum_sub_distrib, boxG, seqG, densitySeq,
    Complex.ofReal_natCast, sub_mul]

def TailOK (X M U J : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ X →
    (d.divisors.card : ℝ)^2 * ((d : ℝ) / d.totient)^2 *
      ((M : ℝ) + (Y X : ℝ) / U) * J ≤ X

def farCost (K : ℝ) (X : ℕ) : ℝ :=
  2 * (boxCost K * (X : ℝ) * L X ^ 37 + 64 * densityCost ^ 2 * X)

theorem combEnergy_far {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X d H M U J : ℕ} {Z : ℝ} {l : Intervals} (hX : 16 ≤ X) (hZ : 2 ≤ Z)
    (hZx : Z ≤ (X : ℝ)) (hd : 0 < d) (hH : 1 ≤ H) (hHJ : H ≤ J)
    (hJZ : (J : ℝ) ≤ Z) (hspan : 24 * (d * H) ≤ X) (hM : 0 < M) (hU : 0 < U)
    (hok : TailOK X M U J) (hl : Interior X Z l) :
    combEnergy (screened M U (wordSeries X l)) H d ≤ farCost K X * H := by
  have : NeZero d := ⟨hd.ne'⟩
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans (by omega)
  have h := combEnergy_split (wordSeries_cont X l)
    (series_cont (densitySeq (density l) d) (Y X)) M U H d
  rw [wordSeries_sub] at h
  refine h.trans ?_
  rw [farCost, mul_assoc 2, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (combEnergy_box hK hT hX hZ hZx hH ((Nat.cast_le.mpr hHJ).trans hJZ) hspan hl) ?_)
    (by norm_num)
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hHJ)
    (show 0 ≤ (d.divisors.card : ℝ)^2 * ((d : ℝ) / d.totient)^2 *
      ((M : ℝ) + (Y X : ℝ) / U) by positivity)).trans (hok d hd hdX)
  have ht := density_tail hM hU hd (density_le hl) (density_total hl (Y X))
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg (H : ℝ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ 64 * densityCost ^ 2 * (H : ℝ) by positivity)]

theorem far_mass_le_screened {M U : ℕ} {F : Torus → ℂ} {E : Set Torus}
    (hM : 0 < M) (hf : Continuous F) (he : MeasurableSet E) :
    mass F (far M U ∩ E) ≤ mass (screened M U F) E := by
  unfold mass
  have eq : (∫ x in far M U ∩ E, ‖F x‖^2 ∂haar) =
      ∫ x in far M U ∩ E, ‖screened M U F x‖^2 ∂haar :=
    setIntegral_congr_fun ((far_measurable _ _).inter he) fun x hx => by rw [screened_eq hM hx.1]
  rw [eq]
  exact setIntegral_mono_set (continuous_energy (screened_cont _ _ hf)).integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hx.2)

theorem high_far_box {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {A : Finset ℤ} {s : PrimeModes} {N J W z D X M U : ℕ} {R Z t ν : ℝ} {l : Intervals}
    (hX : 24 ≤ X) (hZ : 2 ≤ Z) (hZx : Z ≤ (X : ℝ))
    (hM : 0 < M) (hU : 0 < U) (hok : TailOK X M U J)
    (hJ : 0 < J) (hJZ : (J : ℝ) ≤ Z)
    (hspan : ∀ d : ℕ, d * z ≤ D → 24 * (d * J) ≤ X)
    (hR : 0 < R) (hr : R^2 ≤ J) (hN : (J : ℝ)*R ≤ N)
    (hν : 0 < ν) (ht : 0 ≤ t) (hlog : Real.log D ≤ t)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, (a-b).natAbs ≤ D)
    (hp : ∀ j ∈ s.I, W.Coprime (s.p j)) (hz : ∀ j ∈ s.I, z ≤ s.p j)
    (hl : Interior X Z l) :
    mass (wordSeries X l) (far M U ∩ high A s N ν) ≤
      4 * farCost K X * t / (R * ν) := by
  refine (far_mass_le_screened hM (wordSeries_cont _ _) (high_measurable _ _ _ _)).trans ?_
  refine high_mass_of_comb (screened_cont _ _ (wordSeries_cont _ _)) hJ hR hr hN hν ht hlog
    hA hdiam hp hz ?_ ?_
  · have h := combEnergy_far hK hT (by omega) hZ hZx (d := 1) (by decide) (H := 1) (by decide)
      hJ hJZ (by simpa using hX) hM hU hok hl
    simpa [combEnergy, comb] using h
  · intro d hd hdz
    rw [combEnergy_natAbs]
    exact combEnergy_far hK hT (by omega) hZ hZx (Int.natAbs_pos.mpr hd) hJ le_rfl hJZ
      (hspan _ hdz) hM hU hok hl

end
end AdjacentPair.Ord

end FileOrdFar

section FileOrdNear

/-! The full near region is covered by resonances of Wq, without reducing
the numerator or imposing disjointness on the neighborhoods. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory Goldbach.DSBox
noncomputable section

def wheelNear (M W U : ℕ) : Set Torus := ⋃ q ∈ Icc 1 U, near M (W*q)

theorem wheelNear_meas (M W U : ℕ) : MeasurableSet (wheelNear M W U) :=
  MeasurableSet.biUnion (Icc 1 U).countable_toSet fun _ _ => near_measurable _ _

theorem outside_wheelNear {M W U : ℕ} {x : Torus} (hx : x ∉ wheelNear M W U) :
    x ∈ far (M*W) U := by
  intro m hm
  have he : x ∉ near M (W*m) := fun h =>
    hx (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,h⟩⟩)
  have ht : 4 ≤ (M : ℝ) * ‖1 - fourier ((W*m : ℕ) : ℤ) x‖ := le_of_not_gt he
  rw [Nat.cast_mul, mul_comm (W : ℤ), ← comb_times_gap,norm_mul] at ht
  rw [Nat.cast_mul,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (comb_trivial _ _ _) (norm_nonneg _)) (Nat.cast_nonneg _))

def modeled (W U : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ := (a n : ℂ) * model W U n

def modelSeries (X W U : ℕ) (l : Intervals) := series (modeled W U (density l)) (Y X)

def residual (X W U : ℕ) (l : Intervals) (x : Torus) :=
  wordSeries X l x - modelSeries X W U l x

theorem modelSeries_cont (X W U : ℕ) (l : Intervals) :
    Continuous (modelSeries X W U l) := series_cont _ _

theorem residual_cont (X W U : ℕ) (l : Intervals) : Continuous (residual X W U l) :=
  (wordSeries_cont X l).sub (modelSeries_cont X W U l)

def localCost (X W U M : ℕ) :=
  2 * densityCost * ((2 * ((W : ℝ)*U) + (Y X : ℝ)*(4/(M:ℝ))) * ((W:ℝ)^2 * U^4))

theorem local_model {X W U M q : ℕ} {Z : ℝ} {l : Intervals}
    (hW : 0 < W) (hM : 0 < M) (hq : 0 < q) (hU : q ≤ U)
    (hl : Interior X Z l) {x : Torus} (hx : x ∈ near M (W*q)) :
    ‖modelSeries X W U l x - series (densitySeq (density l) (W*q)) (Y X) x‖ ≤
      localCost X W U M := by
  have he : modelSeries X W U l x - series (densitySeq (density l) (W*q)) (Y X) x =
      series (fun n => (density l n : ℂ) *
        (modelPrimitive W U q (n+W*q) - modelPrimitive W U q n)) (Y X) x := by
    simp only [modelSeries,series,modeled,densitySeq,← sum_sub_distrib,
      primitive_diff hW hq,pCell_nat,mul_sub,sub_mul]
  rw [he]
  refine (diff_bv _ _ (primitive_bound hW hq hU) (density_le hl)
    (density_total hl (Y X)) x).trans ?_
  unfold localCost
  have hc := densityCost_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU)
      (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (near_gap hM hx) (Nat.cast_nonneg _))

def nearCost (K : ℝ) (X W U M H : ℕ) (Z : ℝ) : ℝ :=
  2 * (4 * (CT (7 * windowConstant K) densityCost (2 * (Nat.factorial 9 : ℝ)) *
    (X : ℝ) * L X ^ 37 * (H + (H : ℝ)^2 / Z)) / (H : ℝ)^2 + localCost X W U M ^ 2)

theorem near_one_box {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X W U M H q : ℕ} {Z : ℝ} {l : Intervals} (hX : 16 ≤ X)
    (hZ : 2 ≤ Z) (hZx : Z ≤ (X : ℝ)) (hW : 0 < W)
    (hH : 0 < H) (hMH : 8 * H ≤ M) (hspan : 24 * (W * U * H) ≤ X)
    (hq : 0 < q) (hU : q ≤ U) (hl : Interior X Z l) :
    mass (residual X W U l) (near M (W*q)) ≤ nearCost K X W U M H Z := by
  have : NeZero (W*q) := ⟨(Nat.mul_pos hW hq).ne'⟩
  have hs : 24 * (W * q * H) ≤ X := le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left W hU))) hspan
  let D := series (densitySeq (density l) (W*q)) (Y X)
  have hd : Continuous D := series_cont _ _
  have hE := near_measurable M (W*q)
  refine (mass_linear (residual_cont _ _ _ _) ((wordSeries_cont X l).sub hd)
    ((modelSeries_cont X W U l).sub hd) hE (fun x _ => ?_)).trans ?_
  · unfold residual
    rw [show wordSeries X l x - modelSeries X W U l x =
      (wordSeries X l x - D x) - (modelSeries X W U l x - D x) by ring]
    exact norm_sub_le _ _
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    refine add_le_add ?_ (mass_sup ((modelSeries_cont X W U l).sub hd) hE
      (fun _ hx => local_model hW (by omega) hq hU hl hx))
    refine (near_mass_le ((wordSeries_cont X l).sub hd) hH hMH).trans ?_
    unfold D
    rw [show wordSeries X l - series (densitySeq (density l) (W*q)) (Y X) =
      series (boxG l (W*q)) (Y X) from wordSeries_sub X (W*q) l]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (combEnergy_box_wide hK hT hX hZ hZx hH hs hl) (by norm_num)) (sq_nonneg _)

theorem near_box {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X W U M H : ℕ} {Z : ℝ} {l : Intervals} (hX : 16 ≤ X)
    (hZ : 2 ≤ Z) (hZx : Z ≤ (X : ℝ)) (hW : 0 < W)
    (hH : 0 < H) (hMH : 8 * H ≤ M) (hspan : 24 * (W * U * H) ≤ X)
    (hl : Interior X Z l) :
    mass (residual X W U l) (wheelNear M W U) ≤ U * nearCost K X W U M H Z := by
  refine (mass_iUnion (residual_cont _ _ _ _) (Icc 1 U) (fun q => near M (W*q))
    (fun _ => near_measurable _ _)).trans ?_
  refine (sum_le_sum (s := Icc 1 U) fun q hq =>
    near_one_box hK hT hX hZ hZx hW hH hMH hspan (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hl
    ).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end
end AdjacentPair.Ord

end FileOrdNear

section FileOrdMask

/-! Localization in a residue class. On a frequency set stable under shifts
by the wheel frequencies, taking a single residue class cannot increase energy. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

def WheelStable (W : ℕ) (E : Set Torus) : Prop :=
  ∀ ⦃x y : Torus⦄, (∀ n : ℤ, (W : ℤ) ∣ n → fourier n x = fourier n y) → (x ∈ E ↔ y ∈ E)

theorem WheelStable.compl {W : ℕ} {E : Set Torus} (h : WheelStable W E) :
    WheelStable W Eᶜ := fun _ _ he => not_congr (h he)

theorem WheelStable.inter {W : ℕ} {E F : Set Torus} (he : WheelStable W E)
    (hf : WheelStable W F) : WheelStable W (E ∩ F) :=
  fun _ _ h => and_congr (he h) (hf h)

theorem WheelStable.union {W : ℕ} {E F : Set Torus} (he : WheelStable W E)
    (hf : WheelStable W F) : WheelStable W (E ∪ F) :=
  fun _ _ h => or_congr (he h) (hf h)

theorem wheelNear_stable (M W U : ℕ) : WheelStable W (wheelNear M W U) := by
  intro x y he
  have h (q : ℕ) : x ∈ near M (W*q) ↔ y ∈ near M (W*q) := by
    have ht : (W : ℤ) ∣ ((W*q : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
    simp only [near, Set.mem_ofPred, he _ ht]
  simp only [wheelNear,Set.mem_iUnion,h]

theorem multiplier_stable {A : Finset ℤ} {W : ℕ} (hA : ∀ d ∈ A, (W : ℤ) ∣ d)
    {x y : Torus} (he : ∀ n : ℤ, (W : ℤ) ∣ n → fourier n x = fourier n y) :
    multiplier A x = multiplier A y := by
  unfold multiplier targetSum ep
  exact congrArg (fun z => z / (A.card : ℂ)) (sum_congr rfl fun d hd => he _ (hA d hd))

def residue (W : ℕ) (a : ℤ) (f : ℤ → ℂ) (n : ℤ) :=
  if n ≡ a [ZMOD (W : ℤ)] then f n else 0

theorem residue_shift {A : Finset ℤ} {W : ℕ} (hA : ∀ d ∈ A, (W : ℤ) ∣ d)
    (a : ℤ) (f : ℤ → ℂ) (n : ℤ) :
    translate A (residue W a f) n = residue W a (translate A f) n := by
  have he (d : ℤ) (hd : d ∈ A) : (n-d ≡ a [ZMOD (W : ℤ)]) ↔ n ≡ a [ZMOD (W : ℤ)] := by
    have e : n-d ≡ n [ZMOD (W : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using hA d hd)
    exact ⟨e.symm.trans, e.trans⟩
  unfold translate residue
  split
  next hn =>
    congr 1
    exact sum_congr rfl fun d hd => ite_eq_left ((he d hd).mpr hn)
  next hn =>
    rw [sum_eq_zero fun d hd => ite_eq_right (mt (he d hd).mp hn),zero_div]

variable {W : ℕ} [NeZero W]

theorem root_mode (n : ℤ) (j : ZMod W) :
    fourier n (ZMod.toAddCircle j) = ZMod.stdAddChar (j * (n : ZMod W)) := by
  rw [fourier_apply, mul_comm j, ← zsmul_eq_mul, ← map_zsmul]
  rfl

theorem root_mode_one (n : ℤ) (hn : (W : ℤ) ∣ n) (j : ZMod W) :
    fourier n (ZMod.toAddCircle j) = 1 := by
  rw [root_mode, (ZMod.intCast_zmod_eq_zero_iff_dvd n W).mpr hn,mul_zero,
    AddChar.map_zero_eq_one]

theorem mode_shift (n : ℤ) (x y : Torus) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem root_shift (n : ℤ) (hn : (W : ℤ) ∣ n) (x : Torus) (j : ZMod W) :
    fourier n x = fourier n (x + ZMod.toAddCircle j) := by
  rw [mode_shift,root_mode_one n hn,mul_one]

theorem root_sum (n a : ℤ) :
    (∑ j : ZMod W, fourier (n-a) (ZMod.toAddCircle j)) =
      if n ≡ a [ZMOD (W : ℤ)] then (W : ℂ) else 0 := by
  simp_rw [root_mode]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar W)]
  simp [Int.cast_sub,sub_eq_zero,ZMod.intCast_eq_intCast_iff,ZMod.card]

def mask (W : ℕ) [NeZero W] (a : ℤ) (F : Torus → ℂ) (x : Torus) :=
  (∑ j : ZMod W, fourier (-a) (ZMod.toAddCircle j) * F (x + ZMod.toAddCircle j)) / (W : ℂ)

theorem mask_cont (a : ℤ) {F : Torus → ℂ} (hf : Continuous F) :
    Continuous (mask W a F) := by
  unfold mask
  fun_prop

theorem mask_poly (a : ℤ) (I : Finset ℤ) (f : ℤ → ℂ) :
    mask W a (poly I f) = poly I (residue W a f) := by
  funext x
  have hW : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  unfold mask poly
  simp_rw [mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  have he (j : ZMod W) : fourier (-a) (ZMod.toAddCircle j) *
      (f n * fourier n (x + ZMod.toAddCircle j)) =
      fourier (n-a) (ZMod.toAddCircle j) * (f n * fourier n x) := by
    rw [mode_shift,sub_eq_add_neg,fourier_add]
    ring
  simp_rw [he]
  rw [← sum_mul,root_sum]
  unfold residue
  split <;> simp [hW]

theorem mask_shifted {A : Finset ℤ} (hA : ∀ d ∈ A, (W : ℤ) ∣ d)
    (a : ℤ) (F : Torus → ℂ) : mask W a (shifted A F) = shifted A (mask W a F) := by
  funext x
  unfold shifted mask
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← multiplier_stable hA (fun n hn => root_shift n hn x j),mul_left_comm]

theorem mask_sq (a : ℤ) (F : Torus → ℂ) (x : Torus) :
    ‖mask W a F x‖^2 ≤ (∑ j : ZMod W, ‖F (x + ZMod.toAddCircle j)‖^2) / (W : ℝ) := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mask,norm_div,div_pow,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sum_sq_le _ _) (sq_nonneg _)).trans_eq ?_
  simp only [norm_mul,fourier_norm,one_mul,card_univ,ZMod.card]
  field_simp

theorem mass_root_shift {E : Set Torus} (he : MeasurableSet E) (hE : WheelStable W E)
    (F : Torus → ℂ) (j : ZMod W) :
    (∫ x in E, ‖F (x + ZMod.toAddCircle j)‖^2 ∂haar) = mass F E := by
  rw [mass,← integral_indicator he, ← integral_indicator he]
  conv_rhs => rw [← integral_add_right_eq_self _ (ZMod.toAddCircle j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hh : x ∈ E ↔ x + ZMod.toAddCircle j ∈ E := hE (fun n hn => root_shift n hn x j)
  by_cases h : x ∈ E
  · simp [Set.indicator,h,hh.mp h]
  · simp [Set.indicator,h,mt hh.mpr h]

theorem mass_mask (a : ℤ) {F : Torus → ℂ} (hf : Continuous F)
    {E : Set Torus} (he : MeasurableSet E) (hE : WheelStable W E) :
    mass (mask W a F) E ≤ mass F E := by
  have hw : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  have hi (j : ZMod W) (_ : j ∈ (univ : Finset (ZMod W))) :
      IntegrableOn (fun x => ‖F (x + ZMod.toAddCircle j)‖^2) E haar :=
    (continuous_energy (hf.comp (continuous_id.add continuous_const))).integrableOn
  refine le_trans (b := ∫ x in E, (∑ j : ZMod W, ‖F (x + ZMod.toAddCircle j)‖^2) /
    (W : ℝ) ∂haar) ?_ ?_
  · apply integral_mono (continuous_energy (mask_cont a hf)).integrableOn
      ((integrable_finsetSum _ hi).div_const _)
    exact mask_sq _ _
  · rw [integral_div,integral_finsetSum _ hi]
    simp_rw [mass_root_shift he hE]
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel_left₀ _ hw]

theorem mask_poly_mass (a : ℤ) (I : Finset ℤ) (f : ℤ → ℂ) :
    mass (mask W a (poly I f)) Set.univ =
      ∑ n ∈ I.filter (fun n => n ≡ a [ZMOD (W : ℤ)]), ‖f n‖^2 := by
  rw [mask_poly, poly_parseval, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  unfold residue
  split <;> simp

theorem mask_translate_mass (a : ℤ) (I J A : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ n, n ∉ I → f n = 0)
    (hJ : ∀ n ∈ I, ∀ d ∈ A, n + d ∈ J) :
    mass (mask W a (shifted A (poly I f))) Set.univ =
      ∑ n ∈ J.filter (fun n => n ≡ a [ZMOD (W : ℤ)]), ‖translate A f n‖^2 := by
  rw [← poly_translate I J A f hf hJ,mask_poly_mass]

theorem mask_translate_le (a : ℤ) (I A : Finset ℤ) (f : ℤ → ℂ)
    (hA : ∀ d ∈ A, (W : ℤ) ∣ d) (E : Set Torus) :
    mass (mask W a (shifted A (poly I f))) E ≤
      ∑ n ∈ I.filter (fun n => n ≡ a [ZMOD (W : ℤ)]), ‖f n‖^2 := by
  rw [mask_shifted hA, ← mask_poly_mass]
  exact (mass_shifted_le A (mask_cont a (poly_cont I f)) E).trans
    (mass_mono (mask_cont a (poly_cont I f)) (Set.subset_univ _))

theorem mask_sub (a : ℤ) (F G : Torus → ℂ) :
    mask W a (fun x => F x - G x) = fun x => mask W a F x - mask W a G x := by
  funext x
  simp only [mask,mul_sub,sum_sub_distrib,sub_div]

end
end AdjacentPair.Ord

end FileOrdMask

section FileOrdTail

/-! The model outside all wheel resonances. Each component is periodic with
period Wr. Summation by parts accounts for the real density. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

theorem single_tail {M m : ℕ} {A : ℝ} {F : Torus → ℂ}
    (hM : 0 < M) (hm : 0 < m) (hf : Continuous F)
    (ha : ∀ x, ‖(1 - fourier (m : ℤ) x) * F x‖ ≤ A) :
    mass F (near M m)ᶜ ≤ 4 * A^2 * M := by
  let G (x : Torus) := (gapFactor M m x : ℂ) * F x
  have hg : Continuous G := by
    have hc : Continuous (gapFactor M m) := continuous_const.min
      (continuous_const.mul (continuous_const.sub (comb_cont M m)).norm)
    exact (Complex.continuous_ofReal.comp hc).mul hf
  have he : mass F (near M m)ᶜ = mass G (near M m)ᶜ := by
    exact setIntegral_congr_fun (near_measurable M m).compl fun x hx => by
      have h : 4 ≤ (M : ℝ) * ‖1 - fourier (m : ℤ) x‖ := le_of_not_gt hx
      simp [G, gap_eq_one hM h]
  rw [he]
  refine (setIntegral_le_integral (continuous_energy hg)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans (gap_majorant hM hm hg ?_)
  intro x
  unfold G
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gap_nonneg _ _ _)]
  have hu : gapFactor M m x ≤ 2 / (M : ℝ) * ‖(M : ℂ) - comb M m x‖ := min_le_right _ _
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [mul_assoc, ← norm_mul, gap_sum, mul_assoc, norm_mul, mul_assoc (2 / _), mul_comm A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _))
    (by positivity)

theorem periodic_prefix {P : ℤ → ℂ} {B : ℝ} {d : ℕ} (hp : Function.Periodic P (d : ℤ))
    (hb : ∀ n, ‖P n‖ ≤ B) (m : ℕ) (x : Torus) :
    ‖∑ n ∈ Icc 1 m, (1 - fourier (d : ℤ) x) * (P n * fourier (n : ℤ) x)‖ ≤ 2 * d * B := by
  let T (n : ℕ) := P n * fourier (n : ℤ) x
  have ht (n : ℕ) : ‖T n‖ ≤ B := by
    unfold T
    rw [norm_mul,fourier_norm,mul_one]
    exact hb _
  have hs := (prefix_shift T m d).trans ((congrArg (fun n => ∑ j ∈ Icc 1 n, T j)
    (Nat.add_comm m d)).trans (prefix_shift T d m).symm)
  have he (n : ℕ) : (1 - fourier (d : ℤ) x) * (P n * fourier (n : ℤ) x) = T n - T (n+d) := by
    simp only [T,Nat.cast_add,hp _,fourier_add]
    ring
  simp_rw [he,sum_sub_distrib]
  rw [show (∑ n ∈ Icc 1 m, T n) - (∑ n ∈ Icc 1 m, T (n+d)) =
      (∑ n ∈ Icc 1 d, T n) - (∑ n ∈ Icc 1 d, T (n+m)) by linear_combination -hs]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (prefix_norm T d ht)
    (prefix_norm (fun j => T (j+m)) d (fun _ => ht _))).trans_eq (by ring)

theorem periodic_gap {P : ℤ → ℂ} {a : ℕ → ℝ} {A B : ℝ} {d N : ℕ}
    (hp : Function.Periodic P (d : ℤ)) (hb : ∀ n, ‖P n‖ ≤ B)
    (ha : ∀ n, |a n| ≤ A) (hv : ∑ n ∈ Icc 1 N, |a (n+1)-a n| ≤ A) (x : Torus) :
    ‖(1 - fourier (d : ℤ) x) * series (fun n => (a n : ℂ)*P n) N x‖ ≤
      4 * A * d * B := by
  let c (n : ℕ) := (1 - fourier (d : ℤ) x) * (P n * fourier (n : ℤ) x)
  have h₀ : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have he : (1 - fourier (d : ℤ) x) * series (fun n => (a n : ℂ)*P n) N x =
      ∑ n ∈ Icc 1 N, (a n : ℂ) * c n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold c
    ring
  rw [he,show 4 * A * d * B = 2 * A * (2 * d * B) by ring]
  refine abel_complex_le _ c N (by positivity) ?_ ?_ (fun n _ => periodic_prefix hp hb n x)
  · simpa using ha (N+1)
  · simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hv

def componentSeries (X W r : ℕ) (l : Intervals) :=
  series (fun n => (density l n : ℂ) * component W r n) (Y X)

theorem modelSeries_sum (X W U : ℕ) (l : Intervals) :
    modelSeries X W U l = fun x => ∑ r ∈ Icc 1 U, componentSeries X W r l x := by
  funext x
  unfold modelSeries series modeled model componentSeries
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  rfl

theorem component_far {M W U X r : ℕ} {l : Intervals} {Z : ℝ}
    (hM : 0 < M) (hW : 0 < W) (hr : r ∈ Icc 1 U) (hl : Interior X Z l) :
    mass (componentSeries X W r l) (wheelNear M W U)ᶜ ≤
      4 * (4 * densityCost * ((W : ℝ)*U) * (W*U^2))^2 * M := by
  have hs : (wheelNear M W U)ᶜ ⊆ (near M (W*r))ᶜ := by
    exact Set.compl_subset_compl.mpr fun _ hx =>
      Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨hr,hx⟩⟩
  have hu : (r : ℝ) ≤ U := Nat.cast_le.mpr (mem_Icc.mp hr).2
  have hC := densityCost_pos
  refine (mass_mono (series_cont _ _) hs).trans ?_
  apply single_tail hM (Nat.mul_pos hW (mem_Icc.mp hr).1) (series_cont _ _)
  intro x
  refine (periodic_gap (component_period W r) (component_bound hW)
    (density_le hl) (density_total hl (Y X)) x).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem model_far {M W U X : ℕ} {l : Intervals} {Z : ℝ}
    (hM : 0 < M) (hW : 0 < W) (hl : Interior X Z l) :
    mass (modelSeries X W U l) (wheelNear M W U)ᶜ ≤
      64 * densityCost^2 * (W : ℝ)^4 * U^8 * M := by
  rw [modelSeries_sum]
  refine (mass_sum (Icc 1 U) (fun r => componentSeries X W r l)
    (fun _ _ => series_cont _ _) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := Icc 1 U) fun _ hr =>
    component_far hM hW hr hl) (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  ring

end
end AdjacentPair.Ord

end FileOrdTail

section FileOrdAssembly

/-! Partition of the frequency circle and transfer to a single wheel class.
Only the intersection of the rich, far and nonexceptional regions needs the
sieve decomposition with a localized remainder. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

def rich (A : Finset ℤ) (η : ℝ) := {x : Torus | η ≤ targetEnergy A x}

theorem rich_meas (A : Finset ℤ) (η : ℝ) : MeasurableSet (rich A η) :=
  measurableSet_le measurable_const (targetEnergy_cont _).measurable

theorem rich_stable {W : ℕ} {A : Finset ℤ} (ha : ∀ d ∈ A, (W : ℤ) ∣ d)
    (η : ℝ) : WheelStable W (rich A η) := by
  intro x y he
  simp only [rich,Set.mem_ofPred,← multiplier_sq,multiplier_stable ha he]

theorem low_mass {A : Finset ℤ} {η : ℝ} (hη : 0 ≤ η) {F : Torus → ℂ} (hf : Continuous F) :
    mass (shifted A F) (rich A η)ᶜ ≤ η * mass F Set.univ := by
  unfold mass
  rw [setIntegral_univ, ← integral_const_mul]
  have hi := (continuous_energy hf).const_mul η
  refine le_trans ?_ (setIntegral_le_integral (s := (rich A η)ᶜ) hi
    (Filter.Eventually.of_forall fun _ => mul_nonneg hη (sq_nonneg _)))
  apply setIntegral_mono_on (continuous_energy (shifted_cont A hf)).integrableOn
    hi.integrableOn (rich_meas A η).compl
  intro x hx
  rw [shifted,norm_mul,mul_pow,multiplier_sq]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (sq_nonneg _)

def critical (A : Finset ℤ) (M W U : ℕ) (η : ℝ) (H : Set Torus) :=
  (wheelNear M W U)ᶜ ∩ (rich A η ∩ Hᶜ)

theorem critical_meas (A : Finset ℤ) (M W U : ℕ) (η : ℝ) {H : Set Torus} (hh : MeasurableSet H) :
    MeasurableSet (critical A M W U η H) :=
  (wheelNear_meas _ _ _).compl.inter ((rich_meas _ _).inter hh.compl)

theorem critical_stable {W : ℕ} {A : Finset ℤ} (ha : ∀ d ∈ A, (W : ℤ) ∣ d)
    (M U : ℕ) (η : ℝ) {H : Set Torus} (hh : WheelStable W H) :
    WheelStable W (critical A M W U η H) :=
  (wheelNear_stable _ _ _).compl.inter ((rich_stable ha _).inter hh.compl)

theorem critical_rich {W M U : ℕ} {A : Finset ℤ} {H : Set Torus} {η : ℝ} (hη : 0 < η)
    (x : Torus) (hx : x ∈ critical A M W U η H) :
    1 ≤ (1/η) * targetEnergy A x := by
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hη,one_mul]
  exact hx.2.1

theorem mass_weighted_sum {ι : Type*} (I : Finset ι) (F : ι → Torus → ℂ)
    (c : ι → ℂ) {E : Set Torus} (hf : ∀ i ∈ I, Continuous (F i))
    {B C : ℝ} (hc : ∀ i ∈ I, ‖c i‖ ≤ C) (hb : ∀ i ∈ I, mass (F i) E ≤ B) :
    mass (fun x => ∑ i ∈ I, c i * F i x) E ≤ (I.card * C)^2 * B := by
  refine (mass_sum I (fun i x => c i * F i x)
    (fun i hi => continuous_const.mul (hf i hi)) E).trans ?_
  have h (i : ι) (hi : i ∈ I) : mass (fun x => c i * F i x) E ≤ C^2 * B := by
    have he : mass (fun x => c i * F i x) E = ‖c i‖^2 * mass (F i) E := by
      simp only [mass,norm_mul,mul_pow,integral_const_mul]
    rw [he]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2) (hb i hi)
      (mass_nonneg _ _) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)).trans_eq (by
    rw [sum_const,nsmul_eq_mul]; ring)

variable {W M U : ℕ} [NeZero W] {A : Finset ℤ} {F G : Torus → ℂ} {H : Set Torus} {η : ℝ}

theorem outside_cost (a : ℤ) (hA : ∀ d ∈ A, (W : ℤ) ∣ d)
    (hη : 0 ≤ η) (hf : Continuous F) (hh : MeasurableSet H) (hs : WheelStable W H) :
    mass (mask W a (shifted A F)) (wheelNear M W U)ᶜ ≤
      η * mass F Set.univ + mass F ((wheelNear M W U)ᶜ ∩ H) +
        mass (mask W a (shifted A F)) (critical A M W U η H) := by
  let E := (wheelNear M W U)ᶜ
  let B := mask W a (shifted A F)
  have hc := shifted_cont A hf
  have hb : Continuous B := mask_cont _ hc
  have he : MeasurableSet E := (wheelNear_meas _ _ _).compl
  have hi : WheelStable W E := (wheelNear_stable _ _ _).compl
  have hd : E ⊆ ((rich A η)ᶜ ∪ (E ∩ H)) ∪ critical A M W U η H := by
    intro x hx
    by_cases hx₁ : x ∈ rich A η
    · by_cases hx₂ : x ∈ H
      · exact Or.inl (Or.inr ⟨hx,hx₂⟩)
      · exact Or.inr ⟨hx,hx₁,hx₂⟩
    · exact Or.inl (Or.inl hx₁)
  have ht := (rich_meas A η).compl
  refine (mass_mono hb hd).trans ((mass_union hb (ht.union (he.inter hh))
    (critical_meas _ _ _ _ _ hh)).trans (add_le_add ?_ le_rfl))
  refine (mass_union hb ht (he.inter hh)).trans (add_le_add ?_ ?_)
  · exact (mass_mask a hc ht (rich_stable hA η).compl).trans (low_mass hη hf)
  · exact (mass_mask a hc (he.inter hh) (hi.inter hs)).trans (mass_shifted_le A hf _)

theorem local_energy (a : ℤ) (hA : ∀ d ∈ A, (W : ℤ) ∣ d)
    (hη : 0 ≤ η) (hf : Continuous F) (hg : Continuous G)
    (hh : MeasurableSet H) (hs : WheelStable W H) :
    mass (mask W a (shifted A (fun x => F x - G x))) Set.univ ≤
      mass (fun x => F x - G x) (wheelNear M W U) +
      2 * (η * mass F Set.univ + mass F ((wheelNear M W U)ᶜ ∩ H) +
        mass (mask W a (shifted A F)) (critical A M W U η H) +
        mass G (wheelNear M W U)ᶜ) := by
  have he := wheelNear_meas M W U
  have hi := wheelNear_stable M W U
  have ht := shifted_cont A (hf.sub hg)
  have hc := mask_cont (W := W) a ht
  refine (mass_mono hc (show Set.univ ⊆ wheelNear M W U ∪ (wheelNear M W U)ᶜ by simp)).trans
    ((mass_union hc he he.compl).trans (add_le_add ?_ ?_))
  · exact (mass_mask a ht he hi).trans (mass_shifted_le A (hf.sub hg) _)
  · change mass (mask W a (shifted A (fun x => F x - G x))) _ ≤ _
    rw [shifted_sub,mask_sub]
    refine (mass_sub (mask_cont _ (shifted_cont A hf)) (mask_cont _ (shifted_cont A hg))
      he.compl).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · exact outside_cost a hA hη hf hh hs
    · exact (mass_mask a (shifted_cont A hg) he.compl hi.compl).trans (mass_shifted_le A hg _)

end
end AdjacentPair.Ord

end FileOrdAssembly

section FileOrdBundle

/-! Finite linear combinations of independent prime boxes. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Walk
open scoped Classical Topology
noncomputable section

structure Bundle (ι : Type) where
  I : Finset ι
  words : ι → Intervals
  coeff : ι → ℝ

namespace Bundle

variable {ι : Type} (B : Bundle ι) {X W U H : ℕ} {C Z : ℝ}

def raw (n : ℕ) : ℝ := ∑ i ∈ B.I, B.coeff i * countWords (B.words i) n
def profile (n : ℕ) : ℝ := ∑ i ∈ B.I, B.coeff i * density (B.words i) n

def Bounded (X : ℕ) (Z C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ i ∈ B.I, |B.coeff i| ≤ C) ∧ ∀ i ∈ B.I, Interior X Z (B.words i)

def Matches (X : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, X ≤ 5*n → 8*n ≤ 15*X → B.raw n = Real.log X * V n

def height (C : ℝ) := (B.I.card:ℝ) * C * densityCost

def rawSeries (X : ℕ) := series (fun n => (B.raw n : ℂ)) (Y X)
def smoothSeries (X W U : ℕ) := series (modeled W U B.profile) (Y X)

theorem profile_le (h : B.Bounded X Z C) (n : ℕ) : |B.profile n| ≤ B.height C := by
  unfold profile height
  refine ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (g := fun _ => C*densityCost) ?_)).trans ?_
  · intro i hi
    rw [abs_mul]
    exact mul_le_mul (h.2.1 i hi) (density_le (h.2.2 i hi) n) (abs_nonneg _) h.1
  · rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem profile_variation (h : B.Bounded X Z C) (N : ℕ) :
    (∑ n ∈ Icc 1 N, |B.profile (n+1)-B.profile n|) ≤ B.height C := by
  simp only [profile,← sum_sub_distrib,← mul_sub]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => C*densityCost) ?_).trans ?_
  · intro i hi
    simp_rw [abs_mul,← mul_sum]
    exact mul_le_mul (h.2.1 i hi) (density_total (h.2.2 i hi) N)
      (sum_nonneg fun _ _ => abs_nonneg _) h.1
  · rw [height,sum_const,nsmul_eq_mul,mul_assoc]

theorem raw_le (h : B.Bounded X Z C) (n : ℕ) :
    |B.raw n| ≤ B.I.card*C*(Nat.factorial 9 : ℝ) := by
  unfold raw
  refine ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (g := fun _ => C*(Nat.factorial 9 : ℝ)) ?_)).trans ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (countWords (B.words i) n) : (0:ℝ) ≤ _)]
    exact mul_le_mul (h.2.1 i hi) (Nat.cast_le.mpr
      ((word_bound _ _).trans (Nat.factorial_le (h.2.2 i hi).upper))) (Nat.cast_nonneg _) h.1
  · rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem rawSeries_sum (X : ℕ) (x : Torus) :
    B.rawSeries X x = ∑ i ∈ B.I, (B.coeff i:ℂ) * wordSeries X (B.words i) x := by
  unfold rawSeries series raw wordSeries
  simp only [series,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,sum_mul,
    mul_sum,mul_assoc]
  rw [sum_comm]

theorem smoothSeries_sum (X W U : ℕ) (x : Torus) :
    B.smoothSeries X W U x =
      ∑ i ∈ B.I, (B.coeff i:ℂ) * modelSeries X W U (B.words i) x := by
  unfold smoothSeries modelSeries series modeled profile
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem residual_sum (X W U : ℕ) :
    (fun x => B.rawSeries X x - B.smoothSeries X W U x) =
      fun x => ∑ i ∈ B.I, (B.coeff i:ℂ) * residual X W U (B.words i) x := by
  ext x
  rw [B.rawSeries_sum,B.smoothSeries_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

theorem mass_raw (h : B.Bounded X Z C) :
    mass (B.rawSeries X) Set.univ ≤
      (2*X:ℝ) * (B.I.card*C*(Nat.factorial 9 : ℝ))^2 := by
  rw [mass,MeasureTheory.setIntegral_univ,rawSeries,series_parseval]
  refine (sum_le_sum (g := fun _ => (B.I.card*C*(Nat.factorial 9 : ℝ))^2) ?_).trans ?_
  · intro n _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (B.raw_le h n) _
  · simp [sum_const,Y]

theorem mass_residual {M : ℕ} (h : B.Bounded X Z C) {K : ℝ}
    (hK : 0 < K) (hT : TwistBound K) (hX : 16 ≤ X) (hZ : 2 ≤ Z) (hZx : Z ≤ (X:ℝ))
    (hW : 0 < W) (hH : 0 < H) (hM : 8*H ≤ M) (hspan : 24*(W*U*H) ≤ X) :
    mass (fun x => B.rawSeries X x - B.smoothSeries X W U x) (wheelNear M W U) ≤
      (B.I.card*C)^2 * (U*nearCost K X W U M H Z) := by
  rw [B.residual_sum]
  exact mass_weighted_sum B.I (fun i => residual X W U (B.words i))
    (fun i => (B.coeff i:ℂ)) (fun _ _ => residual_cont _ _ _ _)
    (fun i hi => by simpa using h.2.1 i hi)
    (fun i hi => near_box hK hT hX hZ hZx hW hH hM hspan (h.2.2 i hi))

theorem mass_smooth {M : ℕ} (h : B.Bounded X Z C) (hW : 0 < W) (hM : 0 < M) :
    mass (B.smoothSeries X W U) (wheelNear M W U)ᶜ ≤
      (B.I.card*C)^2 * (64 * densityCost^2 * W^4 * U^8 * M) := by
  rw [show B.smoothSeries X W U = _ from funext (B.smoothSeries_sum X W U)]
  exact mass_weighted_sum B.I (fun i => modelSeries X W U (B.words i))
    (fun i => (B.coeff i:ℂ)) (fun _ _ => modelSeries_cont _ _ _ _)
    (fun i hi => by simpa using h.2.1 i hi)
    (fun i hi => model_far hM hW (h.2.2 i hi))

theorem mass_high {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (h : B.Bounded X Z C)
    {A : Finset ℤ} {s : PrimeModes} {N J z D M : ℕ} {R t ν : ℝ}
    (hX : 24 ≤ X) (hZ : 2 ≤ Z) (hZx : Z ≤ (X:ℝ)) (hM : 0 < M)
    (hU : 0 < U) (hok : TailOK X (M*W) U J) (hJ : 0 < J) (hJZ : (J:ℝ) ≤ Z)
    (hspan : ∀ d : ℕ, d * z ≤ D → 24 * (d * J) ≤ X) (hR : 0 < R)
    (hr : R ^ 2 ≤ (J:ℝ)) (hN : (J:ℝ) * R ≤ (N:ℝ))
    (hν : 0 < ν) (ht : 0 ≤ t) (hlog : Real.log D ≤ t)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (hdiam : ∀ a ∈ A, ∀ b ∈ A, (a - b).natAbs ≤ D)
    (hW : 0 < W) (hp : ∀ j ∈ s.I, W.Coprime (s.p j)) (hz : ∀ j ∈ s.I, z ≤ s.p j) :
    mass (B.rawSeries X) ((wheelNear M W U)ᶜ ∩ high A s N ν) ≤
      (B.I.card*C)^2 * (4 * farCost K X * t / (R * ν)) := by
  rw [show B.rawSeries X = _ from funext (B.rawSeries_sum X)]
  refine mass_weighted_sum B.I (fun i => wordSeries X (B.words i))
    (fun i => (B.coeff i:ℂ)) (fun _ _ => series_cont _ _)
    (fun i hi => by simpa using h.2.1 i hi) ?_
  intro i hi
  refine (mass_mono (series_cont _ _) ?_).trans (high_far_box hK hT hX hZ hZx
    (Nat.mul_pos hM hW) hU hok hJ hJZ hspan hR hr hN hν ht hlog hA hdiam hp hz (h.2.2 i hi))
  exact fun _ hx => ⟨outside_wheelNear hx.1,hx.2⟩

def discrepancyAv (X H t : ℕ) :=
  (∑ n ∈ cWin (Y X) H t, (B.raw n - B.profile n)) / H

def varianceCost (K : ℝ) (X H : ℕ) (Z : ℝ) :=
  7 * windowConstant K * L X ^ 36 * ((X:ℝ)*H + (X:ℝ)*(H:ℝ)^2/Z)

theorem box_variance {l : Intervals} {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    (hX : 16 ≤ X) (hZ : 2 ≤ Z) (hH : 1 ≤ H) (hspan : 24*H ≤ X) (hl : Interior X Z l) :
    ∑ t ∈ range (H + Y X), (∑ n ∈ cWin (Y X) H t, ((countWords l n:ℝ) - density l n))^2
      ≤ varianceCost K X H Z := by
  have hh := raw_windows hK hT hZ (1 : DirichletCharacter ℂ 1) hX (by omega) hH hspan hl
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n _).mpr (Nat.coprime_one_right _))
  have heq (t : ℕ) :
      (∑ n ∈ cWin (Y X) H t, increment (1 : DirichletCharacter ℂ 1) l n) =
      ((∑ n ∈ cWin (Y X) H t, ((countWords l n:ℝ) - density l n)) : ℝ) := by
    simp only [increment,hχ,mul_one,↓reduceIte,Complex.ofReal_sum,Complex.ofReal_sub]
  simp only [heq,Complex.norm_real,Real.norm_eq_abs,sq_abs,↓reduceIte] at hh
  exact hh

theorem variance (h : B.Bounded X Z C) {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    (hX : 16 ≤ X) (hZ : 2 ≤ Z) (hH : 1 ≤ H) (hspan : 24*H ≤ X) :
    ∑ t ∈ range (H + Y X), (B.discrepancyAv X H t)^2 ≤
      (B.I.card*C)^2 * varianceCost K X H Z / (H:ℝ)^2 := by
  let f := fun i t => ∑ n ∈ cWin (Y X) H t,
    ((countWords (B.words i) n:ℝ) - density (B.words i) n)
  have hh (t : ℕ) : (∑ n ∈ cWin (Y X) H t, (B.raw n - B.profile n)) =
      ∑ i ∈ B.I, B.coeff i * f i t := by
    simp only [raw,profile,f,← sum_sub_distrib,← mul_sub,mul_sum]
    rw [sum_comm]
  have hc : (∑ i ∈ B.I, (B.coeff i)^2) ≤ B.I.card*C^2 := by
    refine (sum_le_sum (g := fun _ => C^2) ?_).trans ?_
    · intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.2.1 i hi) _
    · rw [sum_const,nsmul_eq_mul]
  have hv : (∑ t ∈ range (H+Y X), ∑ i ∈ B.I, (f i t)^2) ≤ B.I.card*varianceCost K X H Z := by
    rw [sum_comm]
    exact (sum_le_sum (fun i hi => box_variance hK hT hX hZ hH hspan
      (h.2.2 i hi))).trans_eq (by rw [sum_const,nsmul_eq_mul])
  simp only [discrepancyAv,hh,div_pow,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sum_le_sum (fun t _ => sum_mul_sq_le_sq_mul_sq B.I B.coeff (fun i => f i t))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul hc hv (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring)

end Bundle
end
end AdjacentPair.Ord

end FileOrdBundle
