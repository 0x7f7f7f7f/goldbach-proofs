import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrdSeed
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkWindow
import Mathlib
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdClass

section FileOrdRestore

/-! L² control of the wheel model after translation by a large finite set. -/
namespace AdjacentPair.Ord
open Finset Filter Walk Walk.Selberg
open scoped Classical Topology
noncomputable section

variable {X U D : ℕ} {s ε κ : ℝ} {a l r : ℤ} {S I : Finset ℤ}


theorem av_second {B : ℝ} {F : ℤ → ℤ → ℝ}
    (hS : S.Nonempty) (hI : I.Nonempty) (he : 0 ≤ ε) 
    (hF : ∀ x ∈ I, ∀ d ∈ S, |F x d| ≤ B)
    (h1 : ∀ d ∈ S, |av I (fun x => F x d) - 1| ≤ ε)
    (h2 : ∀ d ∈ S, ∀ e ∈ S, d ≠ e → |av I (fun x => F x d * F x e) - 1| ≤ ε) :
    av I (fun x => (av S (F x) - 1)^2) ≤ 3*ε + B^2/S.card := by
  have hdiag (d : ℤ) (hd : d ∈ S) :
      av I (fun x => F x d * F x d) ≤ B^2 := by
    refine le_trans (av_mono ?_) (av_const hI (B^2)).le
    intro x hx
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF x hx d hd) _
  have hup (d : ℤ) (hd : d ∈ S) (e : ℤ) (he' : e ∈ S) :
      av I (fun x => F x d * F x e) ≤ (1+ε) + (if d=e then B^2 else 0) := by
    by_cases h : d = e
    · subst e
      simp only [↓reduceIte]
      linarith [hdiag d hd]
    · simp only [h,↓reduceIte,add_zero]
      linarith [(abs_le.mp (h2 d hd e he' h)).2]
  have hm (d : ℤ) (hd : d ∈ S) :
      av S (fun e => av I (fun x => F x d * F x e)) ≤ 1+ε+B^2/S.card := by
    refine (av_mono (hup d hd)).trans ?_
    rw [av_add,av_const hS,av_apply,Finset.sum_ite_eq,ite_eq_left hd]
  have ht : av I (fun x => av S (F x) * av S (F x)) ≤ 1+ε+B^2/S.card := by
    have heq (x : ℤ) :
        av S (F x) * av S (F x) = av S (fun d => av S (fun e => F x d * F x e)) := by
      simp_rw [av_mul,av_mul']
    simp_rw [heq]
    rw [av_comm]
    refine (av_mono (fun d hd => ?_)).trans (av_const hS (1+ε+B^2/S.card)).le
    rw [av_comm]
    exact hm d hd
  have hl : 1-ε ≤ av I (fun x => av S (F x)) := by
    rw [av_comm]
    refine (av_const hS (1-ε)).symm.le.trans (av_mono ?_)
    intro d hd
    linarith [(abs_le.mp (h1 d hd)).1]
  simp_rw [show ∀ x : ℝ,(x-1)^2 = x*x-2*x+1 from fun x => by ring]
  rw [av_add,av_const hI,av_sub,av_mul]
  linarith


def SeedMoments (X U : ℕ) (ε : ℝ) : Prop :=
  ∀ a l r : ℤ, Endpoints X (wheel X) a l r →
    ∀ T : Finset ℤ, T.card ≤ 2 → (∀ t ∈ T, |t| ≤ 4*X) →
    |av (grid (wheel X) a l r) (fun x => ∏ t ∈ T, restore X U (x+t)) - 1| ≤ ε

theorem scale8_le {X : ℕ} (hX : 1 ≤ X) : scale X ^ 8 ≤ X := by
  rw [scale,← Real.rpow_mul_natCast (by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
    (by norm_num : ((1:ℝ)/1000) * ((8:ℕ):ℝ) ≤ 1)
  simpa only [Real.rpow_one] using h

theorem seed_moments (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, 0 < U → (U:ℝ)^4 ≤ scale X → SeedMoments X U ε := by
  filter_upwards [scale_lim.eventually_ge_atTop 20,scale_inv_lim.eventually
    (gt_mem_nhds (half_pos he)),wheel_small (by norm_num : (0:ℝ) < 1/1000),
    wheel_mul_bound 10,premium_small 2 (half_pos he),eventually_ge_atTop (1:ℕ)]
      with X hy hi hw hw' hp hx
  intro U hU hU' a l r h T ht hT
  have hw0 : 10*wheel X ≤ X := by exact_mod_cast hw'
  obtain ⟨hn,hn'⟩ := grid_card (wheel_pos X) hw0 h
  let P := sift X (wheel X) 1
  let c := fun t : ↥T => (t:ℤ)
  have hc : PrimePool P := prime_pool _ _
  have hc' : ∀ p ∈ P, Nat.Coprime p (wheel X) := pool_coprime _ (wheel_pos X)
  have hr : ((U:ℝ)^2)^Fintype.card ↥T ≤ scale X := by
    rw [Fintype.card_coe,← pow_mul]
    exact (pow_le_pow_right₀ (by exact_mod_cast hU : (1:ℝ) ≤ U)
      (by omega : 2*T.card ≤ 4)).trans hU'
  have hh := (seedProduct_grid hc hU hc' hn c).trans
    (add_le_add (rim_small hy hw (scale8_le hx) hn' hn.card_pos hr) (hp 1 T ht hT))
  have hfun : seedProduct P U c = (fun x => ∏ t ∈ T, restore X U (x+t)) := by
    ext x
    rw [seedProduct,← prod_attach T (fun t => restore X U (x+t))]
    rfl
  rw [hfun] at hh
  rw [one_div] at hh
  exact hh.trans (by linarith)

theorem restore_bound (X U : ℕ) (x : ℤ) : |restore X U x| ≤ U :=
  seed_size (prime_pool _ _) _ _

theorem restore_second (hm : SeedMoments X U ε)
    (hε : 0 ≤ ε) (hW : 10*wheel X ≤ X) (h : Endpoints X (wheel X) a l r)
    (hS : S.Nonempty) (hD : ∀ d ∈ S, |d| ≤ 4*X) :
    av (grid (wheel X) a l r)
      (fun x => (av S (fun d => restore X U (x-d)) - 1)^2) ≤ 3*ε + (U:ℝ)^2/S.card := by
  apply av_second (F := fun x d => restore X U (x-d)) hS (grid_card (wheel_pos X) hW h).1
    hε (fun _ _ _ _ => restore_bound _ _ _)
  · intro d hd
    have ht := hm a l r h {-d} (by simp) (by simpa using hD d hd)
    simpa [sub_eq_add_neg] using ht
  · intro d hd e he hne
    have ht := hm a l r h {-d,-e} (card_insert_le _ _ |>.trans (by simp)) (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · simpa using hD d hd
      · simpa using hD e he)
    simpa [hne,sub_eq_add_neg] using ht

theorem restore_small (hκ : 1/10 ≤ κ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, 0 < U → (U:ℝ)^4 ≤ scale X →
      ∀ a l r : ℤ, Endpoints X (wheel X) a l r →
      ∀ D : ℕ, D ≤ X → ∀ S : Finset ℤ, Shifts X (wheel X) D κ S →
        av (grid (wheel X) a l r)
          (fun x => (av S (fun d => restore X U (x-d)) - 1)^2) ≤ ε := by
  filter_upwards [seed_moments (by positivity : 0 < ε/6),
    scale_inv_lim.eventually (gt_mem_nhds (half_pos hε)),wheel_mul_bound 10,
    eventually_ge_atTop (1:ℕ)] with X hm hε' hw hx
  intro U hu hu' a l r h D hD S hS
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hS' : 0 < (S.card:ℝ) := (by positivity : 0 < (X:ℝ)^κ).trans_le hS.1
  have hn : S.Nonempty := card_pos.mp (by exact_mod_cast hS')
  have hD' (d : ℤ) (hd : d ∈ S) : |d| ≤ 4*X := (hS.2 d hd).1.trans (by omega)
  have hu1 : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hscale : scale X ^ 2 ≤ (S.card:ℝ) := by
    refine le_trans ?_ hS.1
    rw [scale,← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num
    linarith
  have hu2 : (U:ℝ)^2 / S.card ≤ (scale X)⁻¹ := by
    have he := (pow_le_pow_right₀ hu1 (by decide : 2 ≤ 4)).trans hu'
    have he0 := (pow_pos (by positivity : (0:ℝ) < U) 2).trans_le he
    rw [← one_div,div_le_div_iff₀ hS' he0,one_mul]
    exact (mul_le_mul_of_nonneg_right he he0.le).trans ((sq _).symm.le.trans hscale)
  refine (restore_second (hm U hu hu') (by positivity) (by exact_mod_cast hw) h hn hD').trans ?_
  linarith

theorem av_l1_of_sq {I : Finset ℤ} (hI : I.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : ℤ → ℝ} (h : av I (fun x => (f x)^2) ≤ δ^2) : av I (fun x => |f x|) ≤ δ := by
  have hc := cauchy (av I) (fun _ h => av_pos fun x _ => h x) 1 (fun x => |f x|)
  rw [one_mul,one_pow,show (1 : ℤ → ℝ) = fun _ => 1 from rfl,av_const hI,one_mul] at hc
  have he : ((fun x => |f x|) : ℤ → ℝ)^2 = fun x => (f x)^2 := funext fun x => by
    simp only [Pi.pow_apply,sq_abs]
  rw [he] at hc
  exact le_of_sq_le_sq (hc.trans h) hδ

theorem av_centered_mul {I : Finset ℤ} (hI : I.Nonempty)
    {δ γ : ℝ} (hδ : 0 ≤ δ) {g r : ℤ → ℝ}
    (hg : av I (fun x => (g x - γ)^2) ≤ δ^2)
    (hr : av I (fun x => (r x - 1)^2) ≤ δ^2) :
    av I (fun x => |g x * r x - γ|) ≤ δ^2 + δ + |γ| * δ := by
  have h1 := av_l1_of_sq hI hδ (f := fun x => g x - γ) hg
  have h2 := av_l1_of_sq hI hδ (f := fun x => r x - 1) hr
  have h (x : ℤ) : |g x * r x - γ| ≤
      (1/2)*((g x - γ)^2 + (r x - 1)^2) + |g x - γ| + |γ| * |r x - 1| := by
    have hp : |(g x - γ)*(r x - 1)| ≤ (1/2)*((g x - γ)^2 + (r x - 1)^2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (g x - γ + (r x - 1)),sq_nonneg (g x - γ - (r x - 1))]
    rw [show g x * r x - γ = (g x - γ)*(r x - 1) + (g x - γ) + γ*(r x - 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add_left hp _)) (abs_mul _ _).le)
  refine (av_mono (fun x (_ : x ∈ I) => h x)).trans ?_
  rw [av_add,av_add,av_mul,av_add,av_mul]
  linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg γ)]

def localAverage (S : Finset ℤ) (f : ℤ → ℝ) (x : ℤ) := av S (fun d => f (x-d))

theorem av_local (hI : I.Nonempty) (hS : S.Nonempty)
    {δ γ : ℝ} (hδ : 0 ≤ δ) {g r V : ℤ → ℝ}
    (hg : av I (fun x => (g x - γ)^2) ≤ δ^2)
    (hr : av I (fun x => (localAverage S r x - 1)^2) ≤ δ^2)
    (hv : av I (fun x => (localAverage S V x - localAverage S (g*r) x)^2) ≤ δ^2)
    (hd : ∀ d ∈ S, av I (fun x => |g (x-d)-g x| * |r (x-d)|) ≤ δ) :
    av I (fun x => |localAverage S V x - γ|) ≤ δ^2 + (3+|γ|)*δ := by
  have h0 := av_centered_mul hI hδ hg hr
  have h1 := av_l1_of_sq hI hδ
    (f := fun x => localAverage S V x - localAverage S (g*r) x) hv
  have h2 : av I (fun x => |localAverage S (g*r) x - g x * localAverage S r x|) ≤ δ := by
    refine (av_mono (g := fun x => av S (fun d => |g (x-d)-g x| * |r (x-d)|)) ?_).trans ?_
    · intro x _
      rw [localAverage,localAverage,← av_mul,← av_sub]
      refine av_abs_le.trans (av_mono ?_)
      intro d _
      simp only [Pi.mul_apply,← sub_mul,abs_mul,le_refl]
    · rw [av_comm]
      exact (av_mono hd).trans (av_const hS δ).le
  have ht (x : ℤ) :
      |localAverage S V x - γ| ≤ |localAverage S V x - localAverage S (g*r) x| +
        (|localAverage S (g*r) x - g x * localAverage S r x| + |g x * localAverage S r x - γ|) :=
    (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
  refine (av_mono (fun x (_ : x ∈ I) => ht x)).trans ?_
  rw [av_add,av_add]
  linarith

end
end AdjacentPair.Ord

end FileOrdRestore

section FileOrdFejer

/-
Adapted from Fejer.lean, FejerCut.lean and FejerPositive.lean of Michał Wroński on the formal proof and exact computations
for the binary Goldbach exceptional set bound with exponent 0.1169,
HG-1169-Full, finite1169, https://doi.org/10.5281/zenodo.25476577.
Developed with ChatGPT (Codex, OpenAI). Licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/ .
Changes here: integer shifts, a free spectral threshold and explicit support bounds.
-/

namespace AdjacentPair.Ord
open MeasureTheory Filter ComplexConjugate
noncomputable section

abbrev Torus := AddCircle (1 : ℝ)
abbrev haar : Measure Torus := AddCircle.haarAddCircle

def ep (n : ℤ) (x : Torus) : ℂ := fourier n x
def em (n : ℤ) (x : Torus) : ℂ := fourier (-n) x
def targetSum (e : ℤ → Torus → ℂ) (A : Finset ℤ) (x : Torus) : ℂ := ∑ n ∈ A, e n x

theorem ep_continuous (n : ℤ) : Continuous (ep n) := (fourier n).continuous

theorem target_continuous (A : Finset ℤ) : Continuous (targetSum em A) :=
  continuous_finsetSum A (f := em) (fun n _ => (fourier (-n)).continuous)

/-- Autocorrelation of the uniform weight on A. -/
def rho (A : Finset ℤ) (d : ℤ) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ A, if (a : ℤ) - b = d then (1:ℝ) else 0) / (A.card : ℝ)^2

def pairPower (A : Finset ℤ) (y : Torus) : ℂ :=
  ((‖targetSum ep A y‖ ^ 2 : ℝ) : ℂ) / (A.card : ℂ)^2

theorem rho_nonneg (A : Finset ℤ) (d : ℤ) : 0 ≤ rho A d := by
  unfold rho
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num) (sq_nonneg _)

theorem rho_zero (A : Finset ℤ) : rho A 0 = 1 / (A.card : ℝ) := by
  have he (a : ℤ) (ha : a ∈ A) :
      (∑ b ∈ A, if (a : ℤ) - b = 0 then (1:ℝ) else 0) = 1 := by
    simp [sub_eq_zero, ha]
  unfold rho
  rw [Finset.sum_eq_card_nsmul he, nsmul_eq_mul, mul_one]
  by_cases h : (A.card : ℝ) = 0
  · simp [h]
  rw [sq, ← div_div, div_self h]

theorem pairPower_expansion (A : Finset ℤ) (y : Torus) :
    pairPower A y = (∑ a ∈ A, ∑ b ∈ A, fourier ((a : ℤ) - b) y) / (A.card : ℂ)^2 := by
  unfold pairPower
  rw [Complex.sq_norm, ← Complex.mul_conj, targetSum, map_sum, Finset.sum_mul]
  simp only [ep, Finset.mul_sum, sub_eq_add_neg, fourier_add, fourier_neg]

theorem mode_orthogonal (h d : ℤ) :
    (∫ y : Torus, fourier (-d) y * fourier h y ∂haar) = if h = d then 1 else 0 := by
  change fourierCoeff (T := 1) (fourier h) d = _
  rw [fourierCoeff_fourier, Pi.single_apply]
  simp [eq_comm]

/-- Every nonzero Fejér mode selects precisely a difference of A. -/
theorem rho_coefficient (A : Finset ℤ) (d : ℤ) :
    (∫ y : Torus, fourier (-d) y * pairPower A y ∂haar) = (rho A d : ℂ) := by
  have hi (a b : ℤ) :
      Integrable (fun y : Torus => fourier (-d) y * fourier ((a : ℤ) - b) y) haar :=
    ((fourier (T := 1) (-d)).continuous.mul (fourier ((a : ℤ) - b)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [pairPower_expansion, ← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum A (fun a _ => integrable_finsetSum A (fun b _ => hi a b))]
  unfold rho
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum A (fun b _ => hi a b), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mode_orthogonal]
  split <;> simp

/-- The arithmetic multiplicity bound is needed only for differences actually
attained on A. The zero fiber can be empty, as it is for nonzero modes. -/
theorem rho_sum (A : Finset ℤ) (I : Finset ℕ) (d : ℕ → ℤ) {L : ℝ} (hL : 0 ≤ L)
    (hfib : ∀ a ∈ A, ∀ b ∈ A, ((I.filter fun j => (a : ℤ) - b = d j).card : ℝ) ≤ L) :
    (∑ j ∈ I, rho A (d j)) ≤ L := by
  by_cases hm : (A.card : ℝ) = 0
  · simpa [rho,hm] using hL
  unfold rho
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hm)).mpr
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ A, L := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.sum_boole]
      exact hfib a ha b hb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- N consecutive frequencies at the multiplier d, with either sign. -/
def dirichletRow (N : ℕ) (d : ℤ) (x : Torus) : ℂ :=
  ∑ n ∈ Finset.Ico N (2*N), fourier (d * (n:ℤ)) x

theorem dirichletRow_cont (N : ℕ) (d : ℤ) : Continuous (dirichletRow N d) :=
  continuous_finsetSum (Finset.Ico N (2*N)) (f := fun (n : ℕ) x => fourier (d * (n:ℤ)) x)
    (fun _ _ => (fourier _).continuous)

theorem dirichletRow_neg (N : ℕ) (d : ℤ) (x : Torus) :
    ‖dirichletRow N (-d) x‖ = ‖dirichletRow N d x‖ := by
  unfold dirichletRow
  simp only [neg_mul, fourier_neg, ← map_sum, Complex.norm_conj]

def fejerWeight (M : ℕ) (d : ℤ) : ℝ :=
  max 0 (1 - |(d : ℝ)| / (2 * (M : ℝ)))

theorem fejerWeight_norm (M : ℕ) (d : ℤ) : ‖(fejerWeight M d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

/-- The index j stands for a pair of the stopped prime p j and a nonzero
signed mode d j. Q counts the stopped primes. The constant term is N*Q. -/
def fejerIntegral (A : Finset ℤ) (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) : ℝ :=
  (∫ y : Torus, ((N:ℂ)*Q + ∑ j ∈ I, ((fejerWeight M (d j) : ℂ) *
    dirichletRow N (d j) x) * fourier (-(d j * (p j:ℤ))) y) * pairPower A y ∂haar).re

theorem fejer_expansion (A : Finset ℤ) (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) :
    fejerIntegral A I N Q M p d x = (N:ℝ)*Q/(A.card : ℝ) +
    ∑ j ∈ I, ((fejerWeight M (d j) : ℂ) * dirichletRow N (d j) x *
      (rho A (d j * (p j:ℤ)) : ℂ)).re := by
  have hc : Continuous (pairPower A) := by
    unfold pairPower
    have hc : Continuous (targetSum ep A) :=
      continuous_finsetSum A (f := ep) (fun n _ => ep_continuous n)
    exact (Complex.continuous_ofReal.comp (hc.norm.pow 2)).div_const _
  let a : ℕ → ℂ := fun j => (fejerWeight M (d j) : ℂ) * dirichletRow N (d j) x
  let k : ℕ → ℤ := fun j => d j * (p j:ℤ)
  have hi (j : ℕ) (_ : j ∈ I) :
      Integrable (fun y : Torus => a j * (fourier (-(k j)) y * pairPower A y)) haar :=
    (continuous_const.mul ((fourier (-(k j))).continuous.mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi0 : Integrable (fun y => (N:ℂ)*Q * pairPower A y) haar :=
    (continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 := rho_coefficient A 0
  simp only [neg_zero, fourier_zero, one_mul, rho_zero] at h0
  change (∫ y : Torus, ((N:ℂ)*Q + ∑ j ∈ I, a j * fourier (-(k j)) y) * pairPower A y ∂haar).re = _
  simp_rw [add_mul, Finset.sum_mul, mul_assoc (a _)]
  rw [integral_add hi0 (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    integral_const_mul, h0, Complex.add_re, Complex.re_sum]
  congr 1
  · rw [← Complex.ofReal_natCast N, ← Complex.ofReal_natCast Q, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_one_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, rho_coefficient]

/-- The diagonal N Q / |A| can be discarded on the high rows if
4 Q ≤ nu |A|. No estimate for a single difference is used here. -/
theorem fejer_high (A : Finset ℤ) (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) (nu : ℝ) (hm : 0 < (A.card : ℝ))
    (hQ : 4 * (Q:ℝ) ≤ nu * A.card)
    (hx : nu * N ≤ fejerIntegral A I N Q M p d x) :
    3/4 * nu * N ≤
      ∑ j ∈ I, rho A (d j * (p j:ℤ)) * ‖dirichletRow N (d j) x‖ := by
  have hd : (N:ℝ)*Q/(A.card : ℝ) ≤ 1/4 * nu * N := by
    apply (div_le_iff₀ hm).mpr
    linarith only [mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) N)]
  rw [fejer_expansion] at hx
  refine le_trans (b := ∑ j ∈ I, ((fejerWeight M (d j) : ℂ) * dirichletRow N (d j) x *
    (rho A (d j * (p j:ℤ)) : ℂ)).re) (by linarith only [hx,hd]) ?_
  refine Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real (rho A (d j * (p j:ℤ))),
    Real.norm_eq_abs, abs_of_nonneg (rho_nonneg _ _)]
  rw [mul_comm (rho A _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (fejerWeight_norm M (d j)) (norm_nonneg _)).trans_eq
      (one_mul _)) (rho_nonneg _ _)

/-- The nonzero pairs in a rectangle, with no repetitions. The threshold
4 is harmless because z is a fixed positive power of log X. -/
structure PrimeModes where
  I : Finset ℕ
  p : ℕ → ℕ
  d : ℕ → ℤ
  prime : ∀ j ∈ I, (p j).Prime
  large : ∀ j ∈ I, 4 ≤ p j
  nz : ∀ j ∈ I, d j ≠ 0
  distinct : ∀ i ∈ I, ∀ j ∈ I, p i = p j → d i = d j → i = j

def PrimeModes.freq (s : PrimeModes) (j : ℕ) := s.d j * (s.p j : ℤ)

theorem log_four_lower : (1:ℝ) ≤ Real.log 4 := by
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hh
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num at hh ⊢
  linarith only [hh]

theorem PrimeModes.fiber_le (s : PrimeModes) (h : ℤ) {X L : ℝ} (hL : 0 ≤ L)
    (hx : (h.natAbs : ℝ) ≤ X) (hl : Real.log X ≤ L) :
    ((s.I.filter fun j => h = s.freq j).card : ℝ) ≤ L := by
  let J := s.I.filter fun j => h = s.freq j
  by_cases hh : h = 0
  · have he : J = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hm,hj'⟩ := Finset.mem_filter.mp hj
      exact mul_ne_zero (s.nz j hm) (Int.natCast_ne_zero.mpr (s.prime j hm).ne_zero)
        (hj'.symm.trans hh)
    change (J.card : ℝ) ≤ L
    simpa [he] using hL
  let S := J.image s.p
  have hcard : S.card = J.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj hp
    obtain ⟨hi',h₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj',h₂⟩ := Finset.mem_filter.mp hj
    refine s.distinct i hi' j hj' hp ?_
    apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr (s.prime j hj').ne_zero)
    rw [h₂] at h₁
    unfold freq at h₁
    rw [hp] at h₁
    exact h₁.symm
  have hs : ∀ q ∈ S, q.Prime ∧ q ∣ h.natAbs ∧ 4 ≤ q := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hj',hjh⟩ := Finset.mem_filter.mp hj
    refine ⟨s.prime j hj', Int.natCast_dvd.mp ?_, s.large j hj'⟩
    rw [hjh]
    exact dvd_mul_left _ _
  have hn : 4 ^ S.card ≤ h.natAbs := by
    rw [← Finset.prod_const]
    apply le_trans (b := ∏ q ∈ S, q)
    · exact Finset.prod_le_prod fun q hq => (hs q hq).2.2
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hh)
      (Finset.prod_primes_dvd h.natAbs (fun q hq => (hs q hq).1.prime)
        (fun q hq => (hs q hq).2.1))
  have hr : (4:ℝ) ^ S.card ≤ X := by
    apply le_trans _ hx
    exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hlog
  change (J.card : ℝ) ≤ L
  rw [← hcard]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg S.card) log_four_lower).trans (hlog.trans hl)


theorem PrimeModes.weight_sum (s : PrimeModes) {X L : ℝ} {A : Finset ℤ}
    (hL : 0 ≤ L) (hl : Real.log X ≤ L)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ((a - b).natAbs : ℝ) ≤ X) :
    (∑ j ∈ s.I, rho A (s.freq j)) ≤ L :=
  rho_sum A s.I s.freq hL fun a h₁ b h₂ => s.fiber_le _ hL (ha a h₁ b h₂) hl

def fejerComplex (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x y : Torus) : ℂ :=
  (N:ℂ)*Q + ∑ j ∈ I, ((fejerWeight M (d j) : ℂ) * dirichletRow N (d j) x) *
    fourier (-(d j * (p j:ℤ))) y

def fejerKernel (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x y : Torus) : ℝ :=
  (fejerComplex I N Q M p d x y).re

theorem fejer_complex_cont (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) : Continuous (fejerComplex I N Q M p d x) := by
  unfold fejerComplex
  refine continuous_const.add (continuous_finsetSum I ?_)
  intro j _
  exact continuous_const.mul (fourier _).continuous

theorem fejer_cont (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) : Continuous (fejerKernel I N Q M p d x) :=
  Complex.continuous_re.comp (fejer_complex_cont I N Q M p d x)

/-- A real expression for the multiplier of the Fejér row. -/
def targetEnergy (A : Finset ℤ) (y : Torus) : ℝ :=
  ‖targetSum em A y‖^2 / (A.card:ℝ)^2

theorem targetEnergy_cont (A : Finset ℤ) : Continuous (targetEnergy A) :=
  ((target_continuous A).norm.pow 2).div_const _

theorem targetEnergy_nonneg (A : Finset ℤ) (y : Torus) : 0 ≤ targetEnergy A y :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem targetEnergy_cast (A : Finset ℤ) (y : Torus) :
    (targetEnergy A y : ℂ) = pairPower A y := by
  have he : targetSum em A y = conj (targetSum ep A y) := by
    simp only [targetSum, em, ep, fourier_neg, map_sum]
  rw [targetEnergy, he, Complex.norm_conj, Complex.ofReal_div, Complex.ofReal_pow (A.card : ℝ),
    Complex.ofReal_natCast, pairPower]

theorem fejer_integral_real (A : Finset ℤ) (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ)
    (d : ℕ → ℤ) (x : Torus) :
    (∫ y, fejerKernel I N Q M p d x y * targetEnergy A y ∂haar) =
      fejerIntegral A I N Q M p d x := by
  let f := fejerComplex I N Q M p d x
  have hi : Integrable (fun y => f y * (targetEnergy A y : ℂ)) haar :=
    ((fejer_complex_cont I N Q M p d x).mul
      (Complex.continuous_ofReal.comp (targetEnergy_cont A))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, (f y * (targetEnergy A y : ℂ)).re ∂haar) =
      (∫ y, f y * (targetEnergy A y : ℂ) ∂haar).re := integral_re hi
  simp only [Complex.re_mul_ofReal] at he
  simp only [targetEnergy_cast] at he
  exact he

theorem fejer_cut (A : Finset ℤ) (I : Finset ℕ) (N Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (x : Torus) (E : Set Torus) (B : ℝ) (hB : 0 ≤ B)
    (hm : MeasurableSet E) (he : ∀ y ∈ E, 1 ≤ B * targetEnergy A y) (hp : ∀ y, 0 ≤ fejerKernel I N Q M p d x y) :
    (∫ y in E, fejerKernel I N Q M p d x y ∂haar) ≤
      B * fejerIntegral A I N Q M p d x := by
  let f := fejerKernel I N Q M p d x
  let g (y : Torus) := B * (f y * targetEnergy A y)
  have hf : Integrable f haar := (fejer_cont I N Q M p d x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g haar :=
    (continuous_const.mul ((fejer_cont I N Q M p d x).mul
      (targetEnergy_cont A))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h0 : 0 ≤ B := hB
  have hn : ∀ y, 0 ≤ g y :=
    fun y => mul_nonneg h0 (mul_nonneg (hp y) (targetEnergy_nonneg A y))
  calc
    _ ≤ ∫ y in E, g y ∂haar := by
      refine setIntegral_mono_on hf.integrableOn hg.integrableOn hm fun y hy => ?_
      dsimp only [g]
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (hp y) (he y hy)
    _ ≤ ∫ y, g y ∂haar := setIntegral_le_integral hg (Eventually.of_forall hn)
    _ = _ := by
      unfold g f
      rw [integral_const_mul, fejer_integral_real]

open Finset
def signedModes (M : ℕ) : Finset ℤ := Ioo (-(2 * (M:ℤ))) (2 * (M:ℤ))

/-- Each pair of a parameter and a nonzero frequency occurs exactly once. -/
def FullModes (I : Finset ℕ) (Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ) : Prop :=
  0 < M ∧ ∃ P : Finset ℕ, P.card = Q ∧
    Set.BijOn (fun j => (p j, d j)) (I : Set ℕ)
      ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ))

/-- On a square of side L the line u − v = d has this many lattice points. -/
theorem difference_count (L : ℕ) (d : ℤ) :
    ((range L ×ˢ range L).filter (fun z => (z.1:ℤ) - z.2 = d)).card = L - d.natAbs := by
  symm
  rw [← card_range (L - d.natAbs)]
  refine card_bij' (fun k _ => (k + d.toNat, k + (-d).toNat))
    (fun z _ => min z.1 z.2) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨u,v⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    rw [mem_range]
    omega
  · intro k _
    dsimp
    omega
  · rintro ⟨u,v⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    apply Prod.ext <;> dsimp <;> omega

private theorem triangle_weight (M : ℕ) (d : ℤ) (hd : d ∈ signedModes M) :
    fejerWeight M d = ((2*M - d.natAbs : ℕ) : ℝ) / ((2*M:ℕ) : ℝ) := by
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hd
  have hn : d.natAbs < 2*M := by omega
  have h : (0:ℝ) < ((2*M:ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*M by omega)
  have he : |(d:ℝ)| = (d.natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold fejerWeight
  rw [he, ← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_mul]
  rw [Nat.cast_sub hn.le, sub_div, div_self h.ne', max_eq_right]
  exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by rw [one_mul]; exact_mod_cast hn.le))

def modePhase (n p : ℕ) (x y : Torus) (d : ℤ) : ℂ :=
  fourier (d * (n:ℤ)) x * fourier (-(d * (p:ℤ))) y

private theorem phase_sub (n p : ℕ) (x y : Torus) (u v : ℤ) :
    modePhase n p x y (u-v) = modePhase n p x y u * conj (modePhase n p x y v) := by
  unfold modePhase
  rw [sub_mul, sub_mul, neg_sub, sub_eq_add_neg, sub_eq_add_neg, fourier_add, fourier_add,
    fourier_neg, fourier_neg, map_mul, fourier_neg, starRingEnd_self_apply]
  ring

/-- Exact triangular expansion for a single n,p pair. -/
theorem fejer_square (M n p : ℕ) (x y : Torus) :
    (∑ d ∈ signedModes M, (fejerWeight M d : ℂ) * modePhase n p x y d) =
      ((‖∑ u ∈ range (2*M), modePhase n p x y u‖^2 : ℝ) : ℂ) / ((2*M:ℕ) : ℂ) := by
  let L := 2*M
  let D := range L ×ˢ range L
  let r (z : ℕ × ℕ) := (z.1:ℤ) - z.2
  let F := modePhase n p x y
  have hr (z : ℕ × ℕ) (hz : z ∈ D) : r z ∈ signedModes M := by
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    unfold r signedModes
    unfold L at hu' hv'
    rw [mem_Ioo]
    omega
  calc
    _ = (∑ d ∈ signedModes M, ∑ z ∈ D with r z = d, F (r z)) / (L:ℂ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      rw [triangle_weight M _ hd, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_natCast]
      have hsum : (∑ z ∈ D with r z = d, F (r z)) =
          ((L - d.natAbs : ℕ) : ℂ) * F d := by
        calc
          _ = ∑ _z ∈ D with r _z = d, F d := by
            exact sum_congr rfl fun z hz => congrArg F (mem_filter.mp hz).2
          _ = _ := by
            have he : (D.filter (fun z => r z = d)).card = L - d.natAbs :=
              difference_count L d
            rw [sum_const, nsmul_eq_mul, he]
      rw [hsum, div_mul_eq_mul_div]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to hr, Complex.sq_norm, ← Complex.mul_conj, map_sum,
        sum_mul_sum, sum_product]
      congr 1
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      exact phase_sub _ _ _ _ _ _

private def blockMode (N M p : ℕ) (x y : Torus) (k : ℤ) : ℂ :=
  (fejerWeight M k : ℂ) * dirichletRow N k x * fourier (-(k * (p:ℤ))) y

private theorem mode_zero (N M p : ℕ) (x y : Torus) :
    blockMode N M p x y 0 = N := by
  simp [blockMode, dirichletRow, fejerWeight, Nat.card_Ico, show 2*N - N = N by omega]

private theorem block_sum (N M p : ℕ) (x y : Torus) :
    (∑ d ∈ signedModes M, blockMode N M p x y d) =
      ∑ n ∈ Ico N (2*N), ((‖∑ u ∈ range (2*M), modePhase n p x y u‖^2 : ℝ) : ℂ) /
        ((2*M:ℕ) : ℂ) := by
  simp_rw [← fejer_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp only [blockMode, dirichletRow, modePhase, mul_sum, sum_mul, mul_assoc]

/-- The diagonal N Q is exactly the zero mode of the same family. -/
theorem fejerKernel_squares (I P : Finset ℕ) (Q M : ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (hM : 0 < M) (hQ : P.card = Q)
    (hbij : Set.BijOn (fun j => (p j, d j)) (I : Set ℕ)
      ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)))
    (N : ℕ) (x y : Torus) :
    fejerKernel I N Q M p d x y =
      ∑ a ∈ P, ∑ n ∈ Ico N (2*N),
        ‖∑ u ∈ range (2*M), modePhase n a x y u‖^2 / ((2*M:ℕ) : ℝ) := by
  have hz : (0:ℤ) ∈ signedModes M := mem_Ioo.mpr ⟨by omega,by omega⟩
  have hc : fejerComplex I N Q M p d x y =
      ∑ a ∈ P, ∑ k ∈ signedModes M, blockMode N M a x y k := by
    have nonzero : (∑ j ∈ I, blockMode N M (p j) x y (d j)) =
        ∑ z ∈ P ×ˢ ((signedModes M).erase 0), blockMode N M z.1 x y z.2 := by
      exact sum_bij (fun j _ => (p j,d j)) (fun _ hj => hbij.mapsTo hj)
        (fun _ hi _ hj e => hbij.injOn hi hj e) (fun _ hz' => by
          obtain ⟨j,hj,e⟩ := hbij.surjOn hz'
          exact ⟨j,hj,e⟩)
        (fun _ _ => rfl)
    change (N:ℂ)*Q + ∑ j ∈ I, blockMode N M (p j) x y (d j) = _
    rw [nonzero, sum_product]
    have hconst : (N:ℂ)*Q = ∑ a ∈ P, blockMode N M a x y 0 := by
      simp only [mode_zero, sum_const, nsmul_eq_mul, hQ, mul_comm]
    rw [hconst, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => add_sum_erase _ _ hz
  simp only [fejerKernel, hc, block_sum, Complex.re_sum, Complex.div_natCast_re,
    Complex.ofReal_re]

theorem FullModes.pos {I : Finset ℕ} {Q M : ℕ} {p : ℕ → ℕ} {d : ℕ → ℤ}
    (h : FullModes I Q M p d) (N : ℕ) (x y : Torus) :
    0 ≤ fejerKernel I N Q M p d x y := by
  obtain ⟨hM,P,hQ,hbij⟩ := h
  rw [fejerKernel_squares I P Q M p d hM hQ hbij]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Concrete existence for any prescribed collection of large primes. The
integer code of a pair is used only to index a finite list. -/
theorem complete_prime_modes (P : Finset ℕ) (M : ℕ) (hm : 0 < M)
    (hp : ∀ a ∈ P, a.Prime ∧ 4 ≤ a) :
    ∃ s : PrimeModes, FullModes s.I P.card M s.p s.d ∧ ∀ j ∈ s.I, s.p j ∈ P := by
  let T := P ×ˢ ((signedModes M).erase 0)
  let I := T.image Encodable.encode
  let f := fun j : ℕ => (Encodable.decode (α := ℕ × ℤ) j).getD (0,0)
  have he (z : ℕ × ℤ) : f (Encodable.encode z) = z := by
    unfold f
    rw [Encodable.encodek]
    rfl
  have hb : Set.BijOn f (I : Set ℕ) (T : Set (ℕ × ℤ)) := by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      exact (he z).symm ▸ hz
    · intro j hj k hk e
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
      rw [he, he] at e
      exact congrArg Encodable.encode e
    · intro z hz
      exact ⟨Encodable.encode z, mem_image_of_mem _ hz, he z⟩
  have ha (j : ℕ) (hj : j ∈ I) : (f j).1 ∈ P := (mem_product.mp (hb.mapsTo hj)).1
  let s : PrimeModes := {
    I := I
    p := fun j => (f j).1
    d := fun j => (f j).2
    prime := fun j hj => (hp _ (ha j hj)).1
    large := fun j hj => (hp _ (ha j hj)).2
    nz := fun _ hj => (mem_erase.mp (mem_product.mp (hb.mapsTo hj)).2).1
    distinct := fun _ hi _ hj hp' hd' => hb.injOn hi hj (Prod.ext hp' hd') }
  exact ⟨s, ⟨hm,P,rfl,hb⟩, ha⟩

end
end AdjacentPair.Ord

end FileOrdFejer

section FileOrdComb

/-! A comparison by division into whole short progressions and one remainder.
The same short quadratic test controls all longer rows. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory Filter
noncomputable section

def comb (J : ℕ) (d : ℤ) (x : Torus) : ℂ :=
  ∑ i ∈ range J, fourier (d * (i : ℤ)) x

theorem comb_cont (J : ℕ) (d : ℤ) : Continuous (comb J d) :=
  continuous_finsetSum (range J) (f := fun (i : ℕ) x => fourier (d * (i : ℤ)) x)
    fun _ _ => (fourier _).continuous

private theorem comb_shift (m J : ℕ) (d : ℤ) (x : Torus) :
    ‖∑ i ∈ range J, fourier (d * ((↑(m+i) : ℤ))) x‖ = ‖comb J d x‖ := by
  simp only [Nat.cast_add, mul_add, fourier_add, ← Finset.mul_sum]
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  rfl

theorem row_eq_comb (N : ℕ) (d : ℤ) (x : Torus) :
    ‖dirichletRow N d x‖ = ‖comb N d x‖ := by
  rw [dirichletRow, sum_Ico_eq_sum_range, show 2*N-N=N by omega]
  exact comb_shift N N d x

theorem comb_triangle (m J : ℕ) (d : ℤ) (x : Torus) :
    ‖comb (m+J) d x‖ ≤ ‖comb m d x‖ + ‖comb J d x‖ := by
  unfold comb
  rw [sum_range_add]
  exact (norm_add_le _ _).trans_eq (congrArg (_ + ·) (comb_shift m J d x))

theorem comb_trivial (m : ℕ) (d : ℤ) (x : Torus) : ‖comb m d x‖ ≤ (m : ℝ) := by
  unfold comb
  refine (norm_sum_le _ _).trans ?_
  simp only [fourier_apply, Circle.norm_coe, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact le_rfl

theorem comb_blocks (J k : ℕ) (d : ℤ) (x : Torus) :
    ‖comb (J*k) d x‖ ≤ (k : ℝ) * ‖comb J d x‖ := by
  induction k with
  | zero => simp [comb]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
    exact (comb_triangle _ _ _ _).trans (add_le_add ih le_rfl)

/-- For J = R² and N ≥ J R, the weight of a long row is controlled using
only the quadratic moment of a single short comb of length J. -/
theorem comb_row_le {N J : ℕ} {R : ℝ} (hJ : 0 < J) (hR : 0 < R)
    (hr : R^2 ≤ J) (hN : (J : ℝ)*R ≤ N) (d : ℤ) (x : Torus) :
    R * ‖dirichletRow N d x‖ ≤ (N : ℝ) * (2 + ‖comb J d x‖^2 / J) := by
  rw [row_eq_comb]
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hdiv : ((N/J : ℕ) : ℝ) * (J : ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N J
  have hmod : ((N % J : ℕ) : ℝ) ≤ J := by exact_mod_cast (Nat.mod_lt N hJ).le
  have h := comb_triangle (J*(N/J)) (N % J) d x
  rw [Nat.div_add_mod] at h
  have hmain : R * ‖comb J d x‖ ≤ (J : ℝ) + ‖comb J d x‖^2 := by
    nlinarith only [hr, sq_nonneg (R - ‖comb J d x‖), sq_nonneg ‖comb J d x‖, sq_nonneg R]
  calc
    _ ≤ R * (((N/J : ℕ) : ℝ) * ‖comb J d x‖ + (J : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (h.trans (add_le_add (comb_blocks _ _ _ _) ((comb_trivial _ _ _).trans hmod))) hR.le
    _ = ((N/J : ℕ) : ℝ) * (R * ‖comb J d x‖) + (J : ℝ) * R := by ring
    _ ≤ ((N/J : ℕ) : ℝ) * ((J : ℝ) + ‖comb J d x‖^2) + (N : ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left hmain (by positivity)) hN
    _ = (((N/J : ℕ) : ℝ) * J) * (1 + ‖comb J d x‖^2 / J) + (N : ℝ) := by
      field_simp
    _ ≤ (N : ℝ) * (1 + ‖comb J d x‖^2 / J) + N := add_le_add
      (mul_le_mul_of_nonneg_right hdiv (by positivity)) le_rfl
    _ = _ := by ring

def mass (F : Torus → ℂ) (E : Set Torus) : ℝ :=
  ∫ x in E, ‖F x‖^2 ∂haar

def combEnergy (F : Torus → ℂ) (J : ℕ) (d : ℤ) : ℝ :=
  ∫ x, ‖F x‖^2 * ‖comb J d x‖^2 ∂haar

theorem comb_energy_row {N J : ℕ} {B R : ℝ} {F : Torus → ℂ}
    (hf : Continuous F) (hJ : 0 < J) (hR : 0 < R)
    (hr : R^2 ≤ J) (hN : (J : ℝ)*R ≤ N) (d : ℤ)
    (h₁ : (∫ x, ‖F x‖^2 ∂haar) ≤ B) (h₂ : combEnergy F J d ≤ B*J) :
    R * (∫ x, ‖F x‖^2 * ‖dirichletRow N d x‖ ∂haar) ≤
      3 * (N : ℝ) * B := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hi : Integrable (fun x => ‖F x‖^2) haar :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖F x‖^2 * ‖comb J d x‖^2) haar :=
    ((hf.norm.pow 2).mul ((comb_cont J d).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdir : Integrable (fun x => ‖F x‖^2 * ‖dirichletRow N d x‖) haar :=
    ((hf.norm.pow 2).mul (dirichletRow_cont N d).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have bound := (div_le_iff₀ hj).mpr h₂
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, (N : ℝ) * (2 * ‖F x‖^2 + (‖F x‖^2 * ‖comb J d x‖^2) / J) ∂haar := by
      apply integral_mono (hdir.const_mul _) (((hi.const_mul _).add (hc.div_const _)).const_mul _)
      intro x
      simp only [Pi.add_apply]
      convert mul_le_mul_of_nonneg_left (comb_row_le hJ hR hr hN d x)
        (sq_nonneg ‖F x‖) using 1 <;> ring
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hi.const_mul _) (hc.div_const _),
          integral_const_mul, integral_div]
      unfold combEnergy at bound
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) N)]

end
end AdjacentPair.Ord

end FileOrdComb

section FileOrdProgression

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Adapted from Goldbach.DoubleSieveVarianceReindex (v0.2.0), Goldbach Proofs.
We replace the finite grid by Parseval on the circle and allow arbitrary comb lengths.
-/
namespace AdjacentPair.Ord
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

theorem parseval_inj {ι : Type*} (I : Finset ι) (a : ι → ℂ) (r : ι → ℤ)
    (hr : Function.Injective r) :
    (∫ x, ‖∑ n ∈ I, a n * fourier (r n) x‖ ^ 2 ∂haar) = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let F (n m : ι) (x : Torus) :=
    (a n * conj (a m)) * (fourier (-r m) x * fourier (r n) x)
  have hi (n m : ι) : Integrable (F n m) haar :=
    (((fourier (T := 1) (-r m)).continuous.mul (fourier (r n)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (x : Torus) :
      ((‖∑ n ∈ I, a n * fourier (r n) x‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, ∑ m ∈ I, F n m x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [F, fourier_neg, map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (f := F n) (fun m _ => hi n m))]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ (fun m _ => hi n m)]
  simp only [F, integral_const_mul, mode_orthogonal, hr.eq_iff, mul_ite, mul_one, mul_zero,
    sum_ite_eq_of_mem I n _ hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def series (a : ℕ → ℂ) (N : ℕ) (x : Torus) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * fourier (n : ℤ) x

theorem series_cont (a : ℕ → ℂ) (N : ℕ) : Continuous (series a N) :=
  continuous_finsetSum _ (f := fun n : ℕ => fun x => a n * fourier (n : ℤ) x)
    fun _ _ => continuous_const.mul (fourier _).continuous

theorem series_parseval (a : ℕ → ℂ) (N : ℕ) :
    (∫ x, ‖series a N x‖ ^ 2 ∂haar) = ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 :=
  parseval_inj _ _ _ Nat.cast_injective

theorem comb_neg (J : ℕ) (d : ℤ) (x : Torus) : ‖comb J (-d) x‖ = ‖comb J d x‖ := by
  simp only [comb, neg_mul, fourier_neg, ← map_sum, Complex.norm_conj]

private def padded (a : ℕ → ℂ) (hi h n : ℕ) : ℂ :=
  if n ∈ Ioc h (h + hi) then a (n - h) else 0

private def coefficient (a : ℕ → ℂ) (hi d length t : ℕ) : ℂ :=
  ∑ j ∈ range length, padded a hi (d * length) (t + d * j)

private theorem step_product (a : ℕ → ℂ) (N d length : ℕ) (x : Torus) :
    series a N x * comb length (-(d : ℤ)) x =
      ∑ t ∈ Icc (d + 1) (d * length + N),
        coefficient a N d length t * fourier ((t : ℤ) - (d * length : ℕ)) x := by
  let h := d * length
  rw [series, comb, mul_sum]
  simp_rw [coefficient, sum_mul]
  rw [sum_comm (s := Icc (d + 1) (h + N))]
  refine sum_congr rfl fun j hj => ?_
  have hspan : d * j + d ≤ h := by
    have := Nat.mul_le_mul_left d (show j + 1 ≤ length from mem_range.mp hj)
    simpa only [Nat.mul_add, Nat.mul_one, h] using this
  simp only [padded, ite_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun t _ => t + d * j - h) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Ioc.mp (mem_filter.mp ht).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht u hu he
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    have hu' := (mem_Ioc.mp (mem_filter.mp hu).2).1
    omega
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine ⟨n + h - d * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  · intro t ht
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    rw [mul_assoc, ← fourier_add]
    congr 2
    dsimp only [h]
    push_cast [Nat.cast_sub ht'.le]
    ring_nf

private theorem combEnergy_eq_coefficients (a : ℕ → ℂ) (N d length : ℕ) :
    combEnergy (series a N) length d =
      ∑ t ∈ Icc (d + 1) (d * length + N), ‖coefficient a N d length t‖ ^ 2 := by
  unfold combEnergy
  simp_rw [← comb_neg length (d : ℤ), ← mul_pow, ← norm_mul, step_product]
  exact parseval_inj _ _ (fun t : ℕ => (t : ℤ) - (d * length : ℕ)) (by
    intro i j hij
    exact_mod_cast (sub_left_inj.mp hij : (i : ℤ) = j))

namespace Progression
private def point (s d b j : ℕ) := s + 1 + b + d * j

private theorem point_lt_in_window {s d b j J : ℕ} (hb : b < d) (hj : j < J) :
    s < point s d b j ∧ point s d b j ≤ s + d * J := by
  have h := Nat.mul_le_mul_left d (show j + 1 ≤ J from hj)
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold point
  omega

private theorem point_surj {s d J n : ℕ} (hd : 0 < d) (hn : n ∈ Ioc s (s + d * J)) :
    ∃ b ∈ range d, ∃ j ∈ range J, point s d b j = n := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  let t := n - (s + 1)
  refine ⟨t % d, mem_range.mpr (Nat.mod_lt _ hd), t / d, mem_range.mpr ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
    dsimp [t]
    omega
  · rw [point, add_assoc, Nat.mod_add_div]
    dsimp [t]
    omega

end Progression

private theorem mem_cWin {hi h s n : ℕ} :
    n ∈ cWin hi h s ↔ n + h ∈ Ioc s (s + h) ∧ n + h ∈ Ioc h (h + hi) := by
  simp only [cWin, mem_Ioc]
  omega

private def offsetResidue (d h s b : ℕ) : ZMod d := (b : ZMod d) + (s + 1 : ℕ) - (h : ℕ)

private theorem offsetResidue_inj {d h s b b' : ℕ} (hb : b < d) (hb' : b' < d)
    (he : offsetResidue d h s b = offsetResidue d h s b') : b = b' := by
  unfold offsetResidue at he
  have hcast := add_right_cancel (sub_left_inj.mp he)
  simpa only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hb'] using
    congrArg ZMod.val hcast

private theorem sum_offsetResidue {d : ℕ} [NeZero d] (h s : ℕ) (f : ZMod d → ℝ) :
    ∑ b ∈ range d, f (offsetResidue d h s b) = ∑ z : ZMod d, f z := by
  refine sum_bij (fun b _ => offsetResidue d h s b) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b hb b' hb' he
    exact offsetResidue_inj (mem_range.mp hb) (mem_range.mp hb') he
  · intro z _
    let a : ZMod d := z + (h : ZMod d) - (s + 1 : ℕ)
    refine ⟨a.val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [offsetResidue, ZMod.natCast_zmod_val]
    dsimp only [a]
    abel

private theorem point_residue {d h s b j : ℕ} (hp : h ≤ Progression.point s d b j) :
    ((Progression.point s d b j - h : ℕ) : ZMod d) = offsetResidue d h s b := by
  rw [Nat.cast_sub hp]
  simp only [Progression.point, offsetResidue, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]
  abel

private theorem coefficient_eq_class (a : ℕ → ℂ) {hi d length s b : ℕ} (hd : 0 < d) (hb : b < d) :
    coefficient a hi d length (s + 1 + b) =
      classSumW a hi (d * length) s (offsetResidue d (d * length) s b) := by
  let h := d * length
  have hpoint (j : ℕ) : s + 1 + b + d * j = Progression.point s d b j := by
    simp only [Progression.point, add_assoc]
  simp only [coefficient, hpoint, padded, ← sum_filter, classSumW]
  refine sum_bij (fun j _ => Progression.point s d b j - h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    have hw := Progression.point_lt_in_window (s := s) hb (mem_range.mp hj)
    have hh := (mem_Ioc.mp hp).1.le
    apply mem_filter.mpr
    refine ⟨mem_cWin.mpr ?_, point_residue hh⟩
    rw [Nat.sub_add_cancel hh]
    exact ⟨mem_Ioc.mpr hw, hp⟩
  · intro i hi' j hj he
    have hiH := (mem_Ioc.mp (mem_filter.mp hi').2).1
    have hjH := (mem_Ioc.mp (mem_filter.mp hj).2).1
    have eq : Progression.point s d b i = Progression.point s d b j := by omega
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq)
  · intro n hn
    obtain ⟨hnW, hnz⟩ := mem_filter.mp hn
    obtain ⟨b', hb', j, hj, hp⟩ := Progression.point_surj hd (mem_cWin.mp hnW).1
    have he : Progression.point s d b' j - h = n := by omega
    have hbEq := offsetResidue_inj (mem_range.mp hb') hb (calc
      _ = ((Progression.point s d b' j - h : ℕ) : ZMod d) := (point_residue (by omega)).symm
      _ = _ := by rw [he]; exact hnz)
    subst b'
    exact ⟨j, mem_filter.mpr ⟨hj, by rw [hp]; exact (mem_cWin.mp hnW).2⟩, he⟩

private theorem sum_coefficients_le_shifts (a : ℕ → ℂ) (hi d length b : ℕ) (hb : b < d) :
    ∑ t ∈ Icc (d + 1) (d * length + hi), ‖coefficient a hi d length t‖ ^ 2 ≤
      ∑ s ∈ range (d * length + hi), ‖coefficient a hi d length (s + 1 + b)‖ ^ 2 := by
  let support := Icc (d + 1) (d * length + hi)
  calc
    _ = ∑ s ∈ (range (d * length + hi)).filter (fun s => s + 1 + b ∈ support),
        ‖coefficient a hi d length (s + 1 + b)‖ ^ 2 := by
      refine sum_bij (fun t _ => t - (1 + b)) ?_ ?_ ?_ ?_
      · intro t ht
        have ht' := mem_Icc.mp ht
        have hid : t - (1 + b) + 1 + b = t := by omega
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [hid]⟩
      · intro t ht u hu he
        have ht' := (mem_Icc.mp ht).1
        have hu' := (mem_Icc.mp hu).1
        omega
      · intro s hs
        exact ⟨s + 1 + b, (mem_filter.mp hs).2, by omega⟩
      · intro t ht
        have ht' := (mem_Icc.mp ht).1
        rw [show t - (1 + b) + 1 + b = t by omega]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
theorem combEnergy_le_class_variance (a : ℕ → ℂ) {X d length : ℕ} [NeZero d] :
    (d : ℝ) * combEnergy (series a (Y X)) length d ≤
      ∑ s ∈ range (d * length + Y X), ∑ z : ZMod d,
        ‖classSumW a (Y X) (d * length) s z‖ ^ 2 := by
  rw [combEnergy_eq_coefficients]
  have hcopies : (∑ _b ∈ range d, ∑ t ∈ Icc (d + 1) (d * length + Y X),
      ‖coefficient a (Y X) d length t‖ ^ 2) =
      (d : ℝ) * ∑ t ∈ Icc (d + 1) (d * length + Y X), ‖coefficient a (Y X) d length t‖ ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← hcopies]
  refine (sum_le_sum (s := range d) fun b hb =>
    sum_coefficients_le_shifts a (Y X) d length b (mem_range.mp hb)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ b ∈ range d,
        ‖classSumW a (Y X) (d * length) s (offsetResidue d (d * length) s b)‖ ^ 2 :=
      sum_congr rfl fun b hb => by rw [coefficient_eq_class a (NeZero.pos d) (mem_range.mp hb)]
    _ = _ := sum_offsetResidue (d * length) s
      (fun z => ‖classSumW a (Y X) (d * length) s z‖ ^ 2)


theorem combEnergy_from_variance (R ρ : ℕ → ℝ) {CW B Z : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ}
    [NeZero d] (hX : 16 ≤ X) (hZ0 : 0 < Z) (hZx : Z ≤ (X:ℝ)) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ))
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * ((X:ℝ) * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0)))
    {Cρ : ℝ} (hρ1 : ∀ n, |ρ n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |ρ (n + 1) - ρ n| ≤ Cρ) :
    combEnergy (series (seqG R ρ d) (Y X)) H d ≤
      CT CW Cρ (2 * B) * (X:ℝ) * L X ^ (K + 3) * (H + (H : ℝ) ^ 2 / Z) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  exact (mul_le_mul_iff_right₀ hd).mp ((combEnergy_le_class_variance _).trans
    (class_variance R ρ hCW hX hZ0 hZx hH hspan hRle hRsupp hchar hρ1 hρ2))

end
end AdjacentPair.Ord

end FileOrdProgression

section FileOrdCut

/-! A finite averaging cutoff. When the progression frequency is distant from zero,
a normalized geometric sum has norm at most one half. At all frequencies the cutoff
times a Fourier polynomial is controlled by one discrete difference. -/

namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

theorem fourier_norm (n : ℤ) (x : Torus) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem comb_times_gap (m : ℤ) (j : ℕ) (x : Torus) :
    comb j m x * (1 - fourier m x) = 1 - fourier (m * (j : ℤ)) x := by
  induction j with
  | zero => simp [comb]
  | succ j ih =>
    rw [show comb (j + 1) m x = comb j m x + fourier (m * (j : ℤ)) x from
      sum_range_succ (fun i : ℕ => fourier (m * (i : ℤ)) x) j]
    rw [add_mul, ih, Nat.cast_succ, mul_add, mul_one, fourier_add]
    ring

theorem comb_gap_le (m : ℤ) (j : ℕ) (x : Torus) :
    ‖comb j m x‖ * ‖1 - fourier m x‖ ≤ 2 := by
  rw [← norm_mul, comb_times_gap]
  exact (norm_sub_le _ _).trans (by rw [norm_one, fourier_norm]; norm_num)

theorem comb_parseval {m : ℤ} (hm : m ≠ 0) (j : ℕ) :
    (∫ x, ‖comb j m x‖^2 ∂haar) = (j : ℝ) := by
  have hi : Function.Injective (fun i : ℕ => m * (i : ℤ)) := fun _ _ he =>
    Nat.cast_injective (mul_left_cancel₀ hm he)
  simpa [comb] using parseval_inj (range j) (fun _ => 1) _ hi

def gapFactor (M m : ℕ) (x : Torus) : ℝ :=
  min 1 (2 / (M : ℝ) * ‖(M : ℂ) - comb M m x‖)

def screen (M U : ℕ) (x : Torus) : ℝ := ∏ m ∈ Icc 1 U, gapFactor M m x

def screened (M U : ℕ) (F : Torus → ℂ) (x : Torus) : ℂ := screen M U x * F x

def far (M U : ℕ) : Set Torus :=
  {x | ∀ m ∈ Icc 1 U, 4 ≤ (M : ℝ) * ‖1 - fourier (m : ℤ) x‖}

theorem far_measurable (M U : ℕ) : MeasurableSet (far M U) := by
  simp only [far, Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const
      (measurable_const.mul ((continuous_const.sub (fourier _).continuous).norm.measurable))

theorem screen_cont (M U : ℕ) : Continuous (screen M U) :=
  continuous_finsetProd _ fun m _ => continuous_const.min
    (continuous_const.mul (continuous_const.sub (comb_cont M m)).norm)

theorem screened_cont (M U : ℕ) {F : Torus → ℂ} (hf : Continuous F) :
    Continuous (screened M U F) :=
  (Complex.continuous_ofReal.comp (screen_cont M U)).mul hf

theorem gap_nonneg (M m : ℕ) (x : Torus) : 0 ≤ gapFactor M m x :=
  le_min zero_le_one (by positivity)

theorem screen_nonneg (M U : ℕ) (x : Torus) : 0 ≤ screen M U x :=
  prod_nonneg fun _ _ => gap_nonneg _ _ _

theorem screen_le (M U : ℕ) (x : Torus) : screen M U x ≤ 1 :=
  prod_le_one₀ (fun _ _ => gap_nonneg _ _ _) (fun _ _ => min_le_left _ _)

theorem screen_le_gap {U m : ℕ} (hm : m ∈ Icc 1 U) (M : ℕ) (x : Torus) :
    screen M U x ≤ 2 / (M : ℝ) * ‖(M : ℂ) - comb M m x‖ := by
  calc
    _ ≤ ∏ r ∈ ({m} : Finset ℕ), gapFactor M r x :=
      prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hm)
        (fun _ _ => gap_nonneg _ _ _) fun _ _ _ => min_le_left _ _
    _ ≤ _ := by rw [prod_singleton]; exact min_le_right _ _

theorem gap_eq_one {M m : ℕ} (hM : 0 < M) {x : Torus}
    (h : 4 ≤ (M : ℝ) * ‖1 - fourier (m : ℤ) x‖) : gapFactor M m x = 1 := by
  refine min_eq_left ?_
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hgap : 0 < ‖1 - fourier (m : ℤ) x‖ := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hn]
  have hc : 2 * ‖comb M m x‖ ≤ (M : ℝ) :=
    (mul_le_mul_iff_left₀ hgap).mp (by nlinarith [comb_gap_le m M x])
  have ht := norm_sub_norm_le (M : ℂ) (comb M m x)
  rw [Complex.norm_natCast] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

theorem screen_eq_one {M U : ℕ} (hM : 0 < M) {x : Torus} (hx : x ∈ far M U) :
    screen M U x = 1 :=
  prod_eq_one fun m hm => gap_eq_one hM (hx m hm)

theorem norm_screened (M U : ℕ) (F : Torus → ℂ) (x : Torus) :
    ‖screened M U F x‖ = screen M U x * ‖F x‖ := by
  rw [screened, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (screen_nonneg _ _ _)]

theorem screened_le (M U : ℕ) (F : Torus → ℂ) (x : Torus) :
    ‖screened M U F x‖ ≤ ‖F x‖ := by
  rw [norm_screened]
  exact mul_le_of_le_one_left (norm_nonneg _) (screen_le _ _ _)

theorem screened_eq {M U : ℕ} (hM : 0 < M) {x : Torus} (hx : x ∈ far M U)
    (F : Torus → ℂ) : screened M U F x = F x := by
  simp [screened, screen_eq_one hM hx]

theorem gap_sum (M : ℕ) (m : ℤ) (x : Torus) :
    (M : ℂ) - comb M m x = (∑ j ∈ range M, comb j m x) * (1 - fourier m x) := by
  rw [sum_mul]
  simp_rw [comb_times_gap]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rfl

theorem norm_sum_sq_le {ι : Type*} (S : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ S, F i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S F) 2).trans sq_sum_le_card_mul_sum_sq

theorem continuous_energy {F : Torus → ℂ} (hF : Continuous F) :
    Integrable (fun x => ‖F x‖ ^ 2) haar :=
  (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gap_majorant {M m : ℕ} {A : ℝ} {G : Torus → ℂ}
    (hM : 0 < M) (hm : 0 < m) (hG : Continuous G)
    (hu : ∀ x, ‖G x‖ ≤ (2 / (M : ℝ) * A) * ‖∑ j ∈ range M, comb j m x‖) :
    (∫ x, ‖G x‖ ^ 2 ∂haar) ≤ 4 * A^2 * M := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hi (j : ℕ) := continuous_energy (comb_cont j m)
  calc
    _ ≤ ∫ x, ((2 / (M : ℝ) * A)^2 * M) * (∑ j ∈ range M, ‖comb j m x‖^2) ∂haar := by
      apply integral_mono (continuous_energy hG)
        ((integrable_finsetSum _ (f := fun j x => ‖comb j m x‖^2) fun j _ => hi j).const_mul _)
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (hu x) 2).trans ?_
      dsimp only
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [card_range] using norm_sum_sq_le (range M) (fun j => comb j m x)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
      simp_rw [comb_parseval hm']
      have hc : ∑ j ∈ range M, (j : ℝ) ≤ (M : ℝ) * M := by
        simpa only [sum_const, card_range, nsmul_eq_mul] using
          sum_le_sum (s := range M) fun j hj => Nat.cast_le (α := ℝ) |>.mpr (mem_range.mp hj).le
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by field_simp; ring)

theorem screen_tail {M U m : ℕ} {A : ℝ} {F : Torus → ℂ}
    (hM : 0 < M) (hm : m ∈ Icc 1 U) (hF : Continuous F)
    (hA : ∀ x, ‖(1 - fourier (m : ℤ) x) * F x‖ ≤ A) :
    (∫ x, ‖screened M U F x‖ ^ 2 ∂haar) ≤ 4 * A^2 * M := by
  have hu (x : Torus) : ‖screened M U F x‖ ≤
      (2 / (M : ℝ) * A) * ‖∑ j ∈ range M, comb j m x‖ := by
    rw [norm_screened]
    refine (mul_le_mul_of_nonneg_right (screen_le_gap hm M x) (norm_nonneg _)).trans ?_
    rw [mul_assoc, ← norm_mul, gap_sum, mul_assoc, norm_mul, mul_assoc (2 / _), mul_comm A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _))
      (by positivity)
  exact gap_majorant hM (mem_Icc.mp hm).1 (screened_cont M U hF) hu

end
end AdjacentPair.Ord

end FileOrdCut

section FileOrdMass

/-! Elementary bounds for Fourier energy on a measurable set. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

theorem mass_nonneg (F : Torus → ℂ) (E : Set Torus) : 0 ≤ mass F E :=
  integral_nonneg fun _ => sq_nonneg _

theorem mass_mono {F : Torus → ℂ} (hf : Continuous F) {E E' : Set Torus} (h : E ⊆ E') :
    mass F E ≤ mass F E' :=
  setIntegral_mono_set (continuous_energy hf).integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => h hx)

theorem mass_union {F : Torus → ℂ} (hf : Continuous F) {E E' : Set Torus}
    (he : MeasurableSet E) (he' : MeasurableSet E') :
    mass F (E ∪ E') ≤ mass F E + mass F E' := by
  have h : E ∪ E' = E ∪ (E' \ E) := by ext; simp
  rw [h]
  refine le_trans ?_ (add_le_add le_rfl (mass_mono hf (Set.sdiff_subset (s := E') (t := E))))
  exact le_of_eq (setIntegral_union (Set.disjoint_sdiff_right) (he'.diff he)
    (continuous_energy hf).integrableOn (continuous_energy hf).integrableOn)

theorem mass_iUnion {ι : Type*} {F : Torus → ℂ} (hf : Continuous F)
    (S : Finset ι) (E : ι → Set Torus) (he : ∀ i, MeasurableSet (E i)) :
    mass F (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, mass F (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    rw [Finset.set_biUnion_insert, sum_insert hi]
    exact (mass_union hf (he i)
      (MeasurableSet.biUnion S.countable_toSet fun j _ => he j)).trans (add_le_add le_rfl ih)

theorem mass_linear {F G H : Torus → ℂ} {E : Set Torus}
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) (he : MeasurableSet E)
    (hc : ∀ x ∈ E, ‖F x‖ ≤ ‖G x‖ + ‖H x‖) :
    mass F E ≤ 2 * (mass G E + mass H E) := by
  unfold mass
  rw [← integral_add (continuous_energy hg).integrableOn (continuous_energy hh).integrableOn,
    ← integral_const_mul]
  apply setIntegral_mono_on (continuous_energy hf).integrableOn
    (((continuous_energy hg).add (continuous_energy hh)).const_mul _).integrableOn he
  intro x hx
  refine (pow_le_pow_left₀ (norm_nonneg _) (hc x hx) 2).trans ?_
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖G x‖ - ‖H x‖)]

theorem mass_sub {F G : Torus → ℂ} (hf : Continuous F) (hg : Continuous G)
    {E : Set Torus} (he : MeasurableSet E) :
    mass (fun x => F x - G x) E ≤ 2 * (mass F E + mass G E) :=
  mass_linear (hf.sub hg) hf hg he (fun _ _ => norm_sub_le _ _)

theorem mass_sup {F : Torus → ℂ} (hf : Continuous F) {E : Set Torus} (he : MeasurableSet E)
    {B : ℝ} (hb : ∀ x ∈ E, ‖F x‖ ≤ B) :
    mass F E ≤ B ^ 2 := by
  have hc : Integrable (fun _ : Torus => B^2) haar := integrable_const _
  have hs : mass F E ≤ ∫ _ in E, B^2 ∂haar := by
    apply setIntegral_mono_on (continuous_energy hf).integrableOn hc.integrableOn he
    intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) _
  refine hs.trans ((setIntegral_le_integral hc
    (Filter.Eventually.of_forall (fun _ => sq_nonneg B))).trans_eq ?_)
  simp

theorem mass_sum {ι : Type*} (S : Finset ι) (F : ι → Torus → ℂ)
    (hf : ∀ i ∈ S, Continuous (F i)) (E : Set Torus) :
    mass (fun x => ∑ i ∈ S, F i x) E ≤ S.card * ∑ i ∈ S, mass (F i) E := by
  have hi (i) (h : i ∈ S) := (continuous_energy (hf i h)).integrableOn (s := E)
  unfold mass
  rw [← integral_finsetSum _ (f := fun i x => ‖F i x‖^2) hi, ← integral_const_mul]
  apply integral_mono (continuous_energy (continuous_finsetSum _ hf)).integrableOn
    ((integrable_finsetSum _ (f := fun i x => ‖F i x‖^2) hi).const_mul _)
  exact fun x => norm_sum_sq_le _ _

end
end AdjacentPair.Ord

end FileOrdMass
