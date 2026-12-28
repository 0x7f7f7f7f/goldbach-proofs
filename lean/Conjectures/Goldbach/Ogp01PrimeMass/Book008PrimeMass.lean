import Conjectures.Goldbach.Ogp01PrimeMass.Book007PrimeMass
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- PrimeMass.Composite
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable (Q : Quad f) {τ : ℝ}
lemma amount_union (S U : Finset ℕ) : amount (S ∪ U) ≤ amount S + amount U :=
  (le_add_of_nonneg_right (sum_nonneg fun p (_ : p ∈ S ∩ U) =>
    Real.log_natCast_nonneg p)).trans_eq sum_union_inter
lemma split_count (hx : 0 < X) (hw : X^δ < (height τ X:ℝ)) (r : ℕ) :
    amount (Q.retained τ δ X r) ≤ amount (Q.lost τ δ X r) + amount (repeated f X (X^δ) r)
      + amount (single f X (X^δ) r) + amount (clean f Q.sigma X (X^δ) r) := by
  let S := Q.lost τ δ X r
  let U := repeated f X (X^δ) r
  let V := single f X (X^δ) r
  let W := clean f Q.sigma X (X^δ) r
  have hs : Q.retained τ δ X r ⊆ S ∪ U ∪ V ∪ W := by
    intro p hp
    have h := Q.retained_rough hx hw hp
    simp only [S,U,V,W,lost,repeated,single,clean,mem_union,mem_filter,h,hp,true_and]
    tauto
  refine (amount_mono hs).trans ((amount_union _ _).trans (add_le_add_left ?_ _))
  exact (amount_union _ _).trans (add_le_add_left (amount_union _ _) _)
lemma choose_tau {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/16 ∧ B*τ ≤ A/2 := by
  refine ⟨min (1/32) (A/2/B),lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hB).mp (min_le_right _ _)
lemma choose_delta (hA : 0 < A) (hτ : 0 < τ) (hC : 0 < C) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ C+3 ≤ A/2*(√τ/√δ) := by
  let Z := A/2*√τ/(C+3)
  have hz : 0 < Z := by unfold Z;positivity
  let δ := min η (Z^2)
  have hd : 0 < δ := lt_min hη (by positivity)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  have hh : √δ ≤ Z := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq hz.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hh
theorem supply : Supply f Q.sigma := by
  obtain ⟨A,hA,ha⟩ := Q.abundant
  obtain ⟨B,hB,hb⟩ := Q.lost_bound
  obtain ⟨C,hC,hc⟩ := single_bound
  obtain ⟨τ,hτ,ht,hB'⟩ := choose_tau hA hB
  obtain ⟨η,hη,h⟩ := ha τ hτ ht
  have hβ : rate τ ≤ 1/4 := by unfold rate;linarith
  refine ⟨rate τ,by unfold rate;positivity,hβ,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hd,hd'⟩ := choose_delta hA hτ hC (lt_min (lt_min hη hτ) hε)
  obtain ⟨hh,hε'⟩ := le_min_iff.mp hd
  obtain ⟨hη',ht'⟩ := le_min_iff.mp hh
  refine ⟨δ,1,hδ,hε',one_pos,?_⟩
  filter_upwards [h δ hδ hη',hb τ δ hτ ht hδ ht',hc,small_repeats hδ zero_le_one f,
    high hτ ht,eventually_gt_atTop 1] with X hl hu hs he hh hx r hr hr'
  have h₁ := hl r hr hr'
  have h₂ := hu r hr
  have h₃ := hs r f (X^δ) hr.1 (hr'.trans (Real.rpow_le_rpow_of_exponent_le hx.le hβ))
  have h₄ := Q.split_count (zero_lt_one.trans hx) (large_pow hx ht ht' hh) r
  have hpos := (unit_pos hx hr.1).le
  have h₅ := mul_le_mul_of_nonneg_right hd' hpos
  have h₆ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB'
    (by positivity : 0 ≤ √τ/√δ)) hpos
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,he r hr.1]
theorem shifted {F : ℕ → ℝ} {α : ℝ} (h : Arithmetic Q.sigma F)
    (hm : Harmonic F α) (hs : Scarce Q.sigma F) : Positive F α :=
  (Q.supply.ample hs).positive Q.pos h hm
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Multiplication
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP OGP.Gain.Pairs OGP.Model HolShift
variable {k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
def Quad.Supports (Q : Quad f) (a : ℕ → ℂ) :=
  ∃ M : ℕ, ∀ p, M < p → p.Prime → ¬ Q.sigma p → a p = 0
lemma supports (hc : HasCM a) : ∃ f, ∃ Q : Quad f, Q.Supports a := by
  obtain ⟨q,hq,ψ,hψ,h₂,M,ht⟩ := hc
  have hf : 0 < 6*q := by omega
  let _ : NeZero (6*q) := ⟨hf.ne'⟩
  have hd : q ∣ 6*q := dvd_mul_left _ _
  let ψ' := DirichletCharacter.changeLevel hd ψ
  have h₁ : ψ' ≠ 1 := mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp hψ
  have h₃ : ψ'^2 = 1 := by
    unfold ψ'
    rw [← map_pow,h₂,map_one]
  let Q : Quad (6*q) := ⟨hf,dvd_mul_right _ _,ψ',h₁,h₃⟩
  refine ⟨_,Q,max M (6*q),?_⟩
  intro p hp hp' hs
  have hu := hp'.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.le_of_dvd hf h).not_gt ((le_max_right _ _).trans_lt hp))
  have he : Q.ψ p = ψ p := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hu.isCoprime
  have hn : ψ p ≠ 1 := by
    intro h
    apply hs
    unfold Quad.sigma Quad.label
    rw [ite_eq_left hu,he,ite_eq_left h]
  by_contra h
  have hh := ht p ((le_max_left _ _).trans hp.le) hp'
  exact hn (mul_left_cancel₀ h (hh.trans (mul_one (a p)).symm))
def CMInput : Prop := ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
  Form N k χ a → ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
    Abel.Error (fun p => 2/π * plain p - absolute k a p) ∧
    Abel.Error (fun p => absolute k a p - 2/π * plain p) ∧
    Abel.Few Q.sigma (absolute k a)
theorem cm (h : CMInput) (hf : Form N k χ a) (hc : HasCM a) :
    Positive (absolute k a) (2/π) := by
  obtain ⟨f,Q,hq⟩ := supports hc
  obtain ⟨he,_,hl⟩ := h _ _ _ _ hf _ Q hq
  have ha : Arithmetic Q.sigma (absolute k a) := by
    obtain ⟨M,hm⟩ := hq
    exact arithmetic hf ⟨M,fun p ht hp hs => by simp [absolute,OGP.normalized,hm p ht hp hs]⟩
  exact Q.shifted ha (Abel.rate_harmonic (by positivity) he) hl.scarce
theorem both_cases (hr : RMSInput) (hc : CMInput) (hf : Form N k χ a) :
    Positive (absolute k a) (meanAbs a) := by
  unfold meanAbs
  split
  next h => exact cm hc hf h
  next h => exact nonCM hr hf h
end GLPrime.Mass
end
end

-- PrimeMass.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP HolShift
theorem reduction (hr : RMSInput) (hc : CMInput) : (
by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    let α := if cm a then 2/Real.pi else 8/(3*Real.pi)
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X →
    c*X*(Real.log X)^(α-1)/(Real.log (Real.log X))^2 ≤ ∑ p ∈ (Finset.Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter Nat.Prime, Real.log p * ‖coef k a (p+2)‖
) := by
  classical
  dsimp only
  intro N k χ a hN hk hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hf
  have f : Form N k χ a := ⟨hN,hk,h₀,h₁,h₂,h₃,h₄,h₅⟩
  exact (both_cases hr hc f).claimed
end GLPrime.Mass
end
end

-- Registry.PowerSums
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {wgt : ℂ → ℂ}
def peak (z x : ℂ) := (1+x/z)/2
lemma peak_self (hz : z ≠ 0) : peak z z = 1 := by
  rw [peak,div_self hz]
  norm_num
lemma peak_other (hz : z ≠ 0) (hx : ‖x‖ ≤ ‖z‖) (he : x ≠ z) :
    ‖peak z x‖ < 1 := by
  have ht : ‖x/z‖ ≤ 1 := by rw [norm_div];exact (div_le_one (norm_pos_iff.mpr hz)).mpr hx
  have hu : 0 < ‖1-x/z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (Ne.symm fun h => he ((div_eq_one_iff_eq hz).mp h)))
  have hw := parallelogram_law_with_norm ℝ 1 (x/z)
  rw [norm_one] at hw
  rw [peak,norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  nlinarith [norm_nonneg (x/z)]
lemma maximal (hs : Summable wgt)
    (hd : ∀ x, wgt x ≠ 0 → ‖wgt x‖ = ‖x‖^3)
    (hx : wgt x ≠ 0) :
    ∃ z, wgt z ≠ 0 ∧ z ≠ 0 ∧ ∀ y, wgt y ≠ 0 → ‖y‖ ≤ ‖z‖ := by
  have h := hs.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))
  have hu : {y | ¬ ‖wgt y‖ < ‖wgt x‖}.Finite := h
  let s := hu.toFinset
  have hm : x ∈ s := by simp [s]
  obtain ⟨z,hz,hg⟩ := s.exists_max_image (fun y => ‖wgt y‖) ⟨x,hm⟩
  have ht := (norm_pos_iff.mpr hx).trans_le (hg _ hm)
  have hk := norm_pos_iff.mp ht
  have hl : z ≠ 0 := by
    intro he
    rw [hd _ hk,he,norm_zero] at ht
    norm_num at ht
  refine ⟨z,hk,hl,fun y hy => ?_⟩
  have hm' : ‖wgt y‖ ≤ ‖wgt z‖ := by
    by_cases ha : ‖wgt y‖ < ‖wgt x‖
    · exact ha.le.trans (hg _ hm)
    exact hg y (hu.mem_toFinset.mpr ha)
  rw [hd _ hy,hd _ hk] at hm'
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hm'
lemma peak_sum (h : ∀ j : ℕ, HasSum (fun x => wgt x*x^j) 0) (z : ℂ) (n j : ℕ) :
    HasSum (fun x => wgt x*x^j * peak z x ^ n) 0 := by
  induction n generalizing j with
  | zero => simpa using h j
  | succ n ih =>
    have ha := ((ih j).add ((ih (j+1)).div_const z)).div_const 2
    simp only [zero_div,add_zero] at ha
    refine ha.congr_fun fun x => ?_
    dsimp only [peak]
    rw [pow_succ,pow_succ]
    ring
theorem vanish (h : ∀ j : ℕ, HasSum (fun x => wgt x*x^j) 0)
    (hd : ∀ x, wgt x ≠ 0 → ‖wgt x‖ = ‖x‖^3) (x : ℂ) : wgt x = 0 := by
  have hs : Summable wgt := by simpa using (h 0).summable
  by_contra hx
  obtain ⟨z,ht,hz,hg⟩ := maximal hs hd hx
  let f (n : ℕ) (y : ℂ) := wgt y * peak z y ^ n
  let g (y : ℂ) := if z = y then wgt z else 0
  have hh (y : ℂ) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    by_cases he : z = y
    · subst y; simp [f,g,peak_self hz]
    by_cases hy : wgt y = 0
    · simp [f,g,he,hy]
    have ha := peak_other hz (hg _ hy) (Ne.symm he)
    simpa [g,he] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).const_mul (wgt y)
  have hi (n : ℕ) (y : ℂ) : ‖f n y‖ ≤ ‖wgt y‖ := by
    by_cases he : y = z
    · simp [f,he,peak_self hz]
    by_cases hy : wgt y = 0
    · simp [f,hy]
    unfold f
    rw [norm_mul,norm_pow]
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ (norm_nonneg _) (peak_other hz (hg _ hy) he).le
  have hu := tendsto_tsum_of_dominated_convergence hs.norm hh (Eventually.of_forall hi)
  have he (n : ℕ) : ∑' y, f n y = 0 := by simpa [f] using (peak_sum h z n 0).tsum_eq
  simp_rw [he] at hu
  have ht' := tendsto_nhds_unique hu tendsto_const_nhds
  exact ht (by simpa [g] using ht')
variable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
def mass (f : ι → ℂ) (x : ℂ) := if x ∈ Set.range f then x^3 else 0
lemma mass_sum (hf : Function.Injective f) (j : ℕ)
    (h : HasSum (fun i => f i ^ (3+j)) z) : HasSum (fun x => mass f x*x^j) z := by
  apply (hf.hasSum_iff (by intro x hx;simp only [mass,ite_eq_right hx,zero_mul])).mp
  simp only [Function.comp_def,mass,Set.mem_range_self,ite_true,← pow_add]
  exact h
theorem matching (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ j : ℕ, ∃ z : ℂ, HasSum (fun i => f i ^ (3+j)) z ∧
      HasSum (fun i => g i ^ (3+j)) z)
    (i : ι) (hi : f i ≠ 0) : ∃ k, g k = f i := by
  let u (x : ℂ) := mass f x - mass g x
  have hs (j : ℕ) : HasSum (fun x => u x * x^j) 0 := by
    obtain ⟨z,h₁,h₂⟩ := h j
    simpa only [u,sub_mul,sub_self] using (mass_sum hf j h₁).sub (mass_sum hg j h₂)
  have ht (x : ℂ) : u x ≠ 0 → ‖u x‖ = ‖x‖^3 := by
    by_cases h₁ : x ∈ Set.range f <;> by_cases h₂ : x ∈ Set.range g <;>
      simp only [u,mass,h₁,h₂,ite_true,ite_false] <;> simp [norm_pow]
  by_contra hn
  have hv := vanish hs ht (f i)
  have hh : f i ∉ Set.range g := hn
  simp only [u,mass,Set.mem_range_self,ite_true,ite_eq_right hh,sub_zero] at hv
  exact pow_ne_zero _ hi hv
end GLPrime.Registry
end
end

-- Line.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
def point (x t : ℝ) : ℂ := ⟨x,t⟩
def anchor (t : ℝ) := point (5/4) t
lemma point_eq (x t : ℝ) : point x t = (x:ℂ)+t*I := by apply Complex.ext <;> simp [point]
lemma point_sub (x y t : ℝ) : point x t - point y t = (↑(x-y):ℂ) := by
  apply Complex.ext <;> simp [point]
lemma outer_mem (h₁ : 19/20 ≤ σ) (h₂ : σ ≤ 5/4) (t : ℝ) :
    point σ t ∈ closedBall (anchor t) (83/100*(2/5)) := by
  rw [mem_closedBall_iff_norm,anchor,point_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith
structure Disk (F : ℂ → ℂ) (t B : ℝ) : Prop where
  size : 1 ≤ B
  analytic : AnalyticOnNhd ℂ F (closedBall (anchor t) (2/5))
  free : ∀ z : ℂ, 1 < z.re → F z ≠ 0
  bound : ∀ z ∈ closedBall (anchor t) (2/5), ‖F z‖ ≤ Real.exp B * ‖F (anchor t)‖
lemma Disk.base (h : Disk F t B) : F (anchor t) ≠ 0 :=
  h.free _ (by norm_num [anchor,point])
lemma Disk.order (h : Disk F t B) (hz : z ∈ closedBall (anchor t) (2/5)) (he : F z = 0) :
    1 ≤ analyticOrderNatAt F z := by
  have hc : anchor t ∈ closedBall (anchor t) (2/5) := mem_closedBall_self (by norm_num)
  have ht : analyticOrderAt F (anchor t) ≠ ⊤ := by
    rw [(h.analytic _ hc).analyticOrderAt_eq_zero.mpr h.base]
    exact ENat.zero_ne_top
  have hh := h.analytic.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall _ _).isPreconnected hc hz ht
  apply Nat.pos_of_ne_zero
  intro hs
  apply (h.analytic _ hz).analyticOrderAt_ne_zero.mpr he
  rw [← Nat.cast_analyticOrderNatAt hh,hs,Nat.cast_zero]
lemma Disk.fraction (h : Disk F t B) :
    ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ z ∈ closedBall (anchor t) (22/25*(2/5)) ∧ F z = 0) ∧
      (∑ z ∈ Z, (analyticOrderNatAt F z:ℝ)) ≤ B / Real.log (12/11) ∧
      ∀ s ∈ closedBall (anchor t) (83/100*(2/5)), F s ≠ 0 →
        ‖logDeriv F s - ∑ z ∈ Z, (analyticOrderNatAt F z:ℂ)/(s-z)‖ ≤ 325500 * B := by
  have hb : 2 ≤ Real.exp B := le_trans (by linarith [h.size] : 2 ≤ B+1)
    (Real.add_one_le_exp B)
  obtain ⟨Z,hZ,hc,he⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (by norm_num : (0:ℝ)<2/5) h.analytic h.base hb
    (fun z hz => h.bound z (closedBall_subset_closedBall (by norm_num :
      (24:ℝ)/25*(2/5) ≤ 2/5) hz))
  rw [Real.log_exp] at hc
  simp only [Real.log_exp,show (130200:ℝ)/(2/5)=325500 by norm_num] at he
  exact ⟨Z,fun z => by rw [← Finset.mem_coe,hZ]; rfl,hc,he⟩
lemma re_nn (h : Disk F t B) (hs : 1 < s.re) (he : F z = 0) :
    0 ≤ ((analyticOrderNatAt F z:ℂ)/(s-z)).re := by
  have hz : z.re ≤ 1 := le_of_not_gt fun h' => h.free z h' he
  rw [Complex.div_re,Complex.natCast_re,Complex.natCast_im,zero_mul,zero_div, add_zero,Complex.sub_re]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hz.trans hs.le)))
    (normSq_nonneg _)
lemma Disk.penalty (h : Disk F t B) (hσ : 1 < σ) (hσ' : σ ≤ 5/4)
    {Z : Finset ℂ} (hz : ∀ z ∈ Z, F z = 0 ∧ z ∈ closedBall (anchor t) (22/25*(2/5))) :
    (∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re)
      - (logDeriv F (point σ t)).re ≤ 325500 * B := by
  obtain ⟨S,hS,_,he⟩ := h.fraction
  have hs : Z ⊆ S := fun z H => (hS z).mpr (hz z H).symm
  have hr : 1 < (point σ t).re := hσ
  have ha := he _ (outer_mem (by linarith) hσ' t) (h.free _ hr)
  have hv := (neg_le_abs ((logDeriv F (point σ t) - ∑ z ∈ S,
    (analyticOrderNatAt F z:ℂ)/(point σ t-z)).re)).trans
    ((abs_re_le_norm _).trans ha)
  rw [Complex.sub_re,Complex.re_sum,neg_sub] at hv
  exact le_trans (sub_le_sub (show
    (∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re) ≤
      ∑ z ∈ S, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re from
    sum_le_sum_of_subset_of_nonneg hs fun z H _ => re_nn h hr ((hS z).mp H).2) le_rfl) hv
lemma Disk.upper (h : Disk F t B) (hσ : 1 < σ) (hσ' : σ ≤ 5/4) :
    -(logDeriv F (point σ t)).re ≤ 325500 * B := by
  simpa only [sum_empty,zero_sub] using h.penalty (Z:=∅) hσ hσ' (by simp)
end GLPrime.Line
end
end

-- Line.Separation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
def test (δ : ℝ) := 1+20*δ
lemma test_gt (h : 0 < δ) : 1 < test δ := by unfold test;linarith
lemma test_le (h : δ ≤ 1/100) : test δ ≤ 5/4 := by unfold test;linarith
lemma Disk.no_zero (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (ht : δ*B ≤ 1/100000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ)) (hx : 1-2*δ ≤ x) :
    F (point x t) ≠ 0 := by
  intro hz
  have hle : x ≤ 1 := le_of_not_gt fun h' => h.free _ h' hz
  have hz' : point x t ∈ closedBall (anchor t) (22/25*(2/5)) :=
    closedBall_subset_closedBall (by norm_num : (83:ℝ)/100*(2/5) ≤ 22/25*(2/5))
      (outer_mem (by linarith) (by linarith) _)
  have hp := h.penalty (test_gt hd) (test_le hd') (Z:={point x t})
    (by intro z H;rw [mem_singleton.mp H];exact ⟨hz,hz'⟩)
  have hn : (1:ℝ) ≤ analyticOrderNatAt F (point x t) :=
    by exact_mod_cast h.order (closedBall_subset_closedBall (by norm_num :
      (22:ℝ)/25*(2/5) ≤ 2/5) hz') hz
  rw [sum_singleton,point_sub,Complex.div_ofReal_re,Complex.natCast_re] at hp
  have hm : 1/(22*δ) ≤ analyticOrderNatAt F (point x t)/(test δ-x:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by unfold test;linarith)]
    unfold test
    nlinarith
  have hh : 1/(22*δ) ≤ 1/(25*δ)+325500*B := by linarith only [hm,hc,hp]
  field_simp at hh
  nlinarith only [hh,ht]
lemma Disk.sep (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 5/4) :
    F (point σ t) ≠ 0 ∧ ‖logDeriv F (point σ t)‖ ≤ 326000*B/δ := by
  have hn := hc t (by simp) σ (by linarith)
  refine ⟨hn,?_⟩
  obtain ⟨Z,hZ,hm,he⟩ := h.fraction
  have hb := he _ (outer_mem (by linarith) hσ' t) hn
  have hu : (∑ z ∈ Z, (analyticOrderNatAt F z:ℝ)) ≤ 12*B := by
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 12/11)
    refine hm.trans ((div_le_iff₀ hp).mpr ?_)
    rw [mul_comm (12:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by linarith [h.size]) (by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)])
  have ht (z) (H : z ∈ Z) : δ ≤ ‖point σ t-z‖ := by
    by_contra! hl
    have h₁ := (abs_re_le_norm _).trans_lt hl
    have h₂ := (abs_im_le_norm _).trans_lt hl
    rw [Complex.sub_re] at h₁
    rw [Complex.sub_im] at h₂
    change |σ-z.re| < δ at h₁
    change |t-z.im| < δ at h₂
    exact hc z.im (by rw [abs_sub_comm];linarith) z.re
      (by linarith only [hσ,(abs_lt.mp h₁).2]) ((hZ z).mp H).2
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb ((norm_sum_le _ _).trans ?_)).trans
    (show 325500*B+12*B/δ ≤ 326000*B/δ from ?_))
  · refine le_trans ?_ (div_le_div_of_nonneg_right hu hd.le)
    rw [sum_div]
    refine sum_le_sum fun z H => ?_
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (ht z H)
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hd' (by linarith [h.size] : 0 ≤ B),h.size]
end GLPrime.Line
end
end

-- Line.Affine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Metric
variable {r : ℝ}
def contract (r : ℝ) (s : ℂ) := 1 + (r:ℂ)*(s-1)
def offset (r x : ℝ) := 1+(x-1)/r
lemma contract_at (r x t : ℝ) :
    contract r (point x t) = point (1+r*(x-1)) (r*t) := by
  apply Complex.ext <;> simp [contract,point]
lemma contract_re (r : ℝ) (s : ℂ) : (contract r s).re = 1+r*(s.re-1) := by
  simp [contract]
lemma contract_im (r : ℝ) (s : ℂ) : (contract r s).im = r*s.im := by
  simp [contract]
lemma contract_offset (hr : 0 < r) (x t : ℝ) :
    contract r (point (offset r x) (t/r)) = point x t := by
  rw [contract_at,offset,add_sub_cancel_left,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
  congr 1
  ring
lemma contract_deriv (r : ℝ) (s : ℂ) :
    HasDerivAt (contract r) (r:ℂ) s := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' s).sub_const 1).const_mul (r:ℂ)).const_add 1
lemma contract_analytic (r : ℝ) (s : ℂ) : AnalyticAt ℂ (contract r) s :=
  (show Differentiable ℂ (contract r) from fun z => (contract_deriv r z).differentiableAt).analyticAt s
lemma recover (hr : 0 < r) (h : AnalyticAt ℂ (F ∘ contract r) z) :
    AnalyticAt ℂ F (contract r z) := by
  have hu : contract r⁻¹ ∘ contract r = id := by
    ext x
    simp [contract,inv_mul_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  have hv : (F ∘ contract r) ∘ contract r⁻¹ = F := by
    ext x
    simp [contract,mul_inv_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  have ha := contract_analytic r⁻¹ (contract r z)
  have hh : AnalyticAt ℂ (F ∘ contract r) (contract r⁻¹ (contract r z)) := by
    rw [show contract r⁻¹ (contract r z) = z from congrFun hu z]
    exact h
  simpa only [hv] using hh.comp ha
lemma scaled_deriv (hr : 0 < r) (h : AnalyticAt ℂ (F ∘ contract r) z) :
    logDeriv (F ∘ contract r) z = (r:ℂ) * logDeriv F (contract r z) := by
  rw [logDeriv_comp (recover hr h).differentiableAt (contract_deriv _ _).differentiableAt,
    (contract_deriv _ _).deriv,mul_comm]
def Fine (F : ℂ → ℂ) (t B : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Disk (F ∘ contract r) (t/r) (r*B)
lemma thin (hr : 0 < r) (hs : 1 ≤ r*B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) : δ/r ≤ 1/100 := by
  have hh : δ ≤ r*(δ*B) := by
    rw [mul_left_comm]; exact le_mul_of_one_le_right hd.le hs
  rw [div_le_iff₀ hr]
  nlinarith only [hh,hr,hb]
lemma test_scaled (_hr : 0 < r) : offset r (test δ) = test (δ/r) := by
  rw [offset,test,test,add_sub_cancel_left,mul_div_assoc]
lemma point_mem (ht : 19/20 ≤ x) (ht' : x ≤ 5/4) (t : ℝ) :
    point x t ∈ closedBall (anchor t) (2/5) :=
  closedBall_subset_closedBall (by norm_num : (83:ℝ)/100*(2/5) ≤ 2/5) (outer_mem ht ht' t)
lemma Fine.upper (h : Fine F t B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) :
    -(logDeriv F (point (test δ) t)).re ≤ 325500*B := by
  obtain ⟨r,hr,_,h⟩ := h
  have hl := test_gt (div_pos hd hr)
  have hu := test_le (thin hr h.size hd hb)
  have he := h.upper hl hu
  rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) hu _)),← test_scaled hr,
    contract_offset hr,Complex.re_ofReal_mul] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) hr
lemma Fine.no_zero (h : Fine F t B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ))
    (hx : 1-2*δ ≤ x) : F (point x t) ≠ 0 := by
  obtain ⟨r,hr,_,h⟩ := h
  have hl := test_gt (div_pos hd hr)
  have hd' := thin hr h.size hd hb
  have he : (logDeriv (F ∘ contract r) (point (test (δ/r)) (t/r))).re ≤ 1/(25*(δ/r)) := by
    rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) (test_le hd') _)),
      ← test_scaled hr,contract_offset hr,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (by field_simp)
  have hx' : 1-2*(δ/r) ≤ offset r x := by
    rw [offset,← mul_div_assoc]
    field_simp
    linarith
  have hb' : δ/r*(r*B) ≤ 1/100000000 := by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'];exact hb
  have ht := h.no_zero (div_pos hd hr) hd' hb' he hx'
  rw [Function.comp_apply,contract_offset hr] at ht
  exact ht
lemma Fine.est (h : Fine F t B) (hd : 0 < δ) (hb : δ*B ≤ 1/100000000)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 1+δ) :
    AnalyticAt ℂ (-logDeriv F) (point σ t) ∧ ‖logDeriv F (point σ t)‖ ≤ 326000*B/δ := by
  obtain ⟨r,hr,hr',h⟩ := h
  have hd' := thin hr h.size hd hb
  have hl : 1-δ/r ≤ offset r σ := by unfold offset;field_simp;linarith
  have hu : offset r σ ≤ 5/4 := by
    unfold offset
    have : (σ-1)/r ≤ δ/r := div_le_div_of_nonneg_right (by linarith) hr.le
    linarith
  have hv (y : ℝ) (hy : |y-t/r| ≤ 1) (x : ℝ) (hx : 1-2*(δ/r) ≤ x) :
      (F ∘ contract r) (point x y) ≠ 0 := by
    rw [Function.comp_apply,contract_at]
    refine hc _ ?_ _ ?_
    · have h' := mul_le_mul_of_nonneg_left hy hr.le
      rw [← abs_of_pos hr,← abs_mul,mul_sub,abs_of_pos hr,mul_div_cancel₀ _ hr.ne',mul_one] at h'
      exact h'.trans hr'
    · have h' := mul_le_mul_of_nonneg_left hx hr.le
      rw [mul_sub,mul_left_comm r 2,mul_div_cancel₀ _ hr.ne'] at h'
      linarith
  obtain ⟨hn,he⟩ := h.sep (div_pos hd hr) hd' hv hl hu
  have ha := h.analytic _ (point_mem (by linarith) hu _)
  have hf := recover hr ha
  rw [contract_offset hr] at hf
  rw [Function.comp_apply,contract_offset hr] at hn
  rw [scaled_deriv hr ha,contract_offset hr,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr] at he
  refine ⟨(hf.deriv.div hf hn).neg,le_of_mul_le_mul_left (he.trans ?_) hr⟩
  have hu' := h.size
  have hB : 0 < B := pos_of_mul_pos_right (by linarith) hr.le
  field_simp
  exact hr'
end GLPrime.Line
end
end

-- Line.Barrier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
structure Region (F : ℂ → ℂ) (H δ B : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/100
  data (t : ℝ) (ht : |t| ≤ H+1) : Fine F t B
  relative : δ*B ≤ 1/100000000
  real_le (t : ℝ) (ht : |t| ≤ H+1) : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ)
lemma Region.est (h : Region F H δ B) (hs : 1-δ ≤ s.re) (hs' : s.re ≤ 1+δ) (ht : |s.im| ≤ H) :
    AnalyticAt ℂ (-logDeriv F) s ∧ ‖logDeriv F s‖ ≤ 326000*B/δ := by
  have ha := h.data _ (ht.trans (le_add_of_nonneg_right one_pos.le))
  have hc (y) (hy : |y-s.im| ≤ 1) (x) (hx : 1-2*δ ≤ x) : F (point x y) ≠ 0 := by
    have hu : |y| ≤ H+1 := by linarith [abs_sub_abs_le_abs_sub y s.im]
    exact (h.data _ hu).no_zero h.pos h.relative (h.real_le _ hu) hx
  exact ha.est h.pos h.relative hc hs hs'
end GLPrime.Line
end
end

-- Line.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction
open scoped ArithmeticFunction
def weight (σ : ℝ) (n : ℕ) := Λ n / (n:ℝ)^σ
def scalar (a : ℕ → ℂ) (n : ℕ) : ℂ := (Λ n:ℂ) * a n
def turn (t : ℝ) (n : ℕ) := (n:ℂ)^(-(t:ℂ)*Complex.I)
def project (a : ℕ → ℂ) (t : ℝ) (n : ℕ) := (a n * turn t n).re
lemma turn_unit (t : ℝ) (hn : 0 < n) : ‖turn t n‖ = 1 := by
  unfold turn
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast hn)]
  simp [Complex.mul_re]
lemma turn_zero (n : ℕ) : turn 0 n = 1 := by simp [turn]
lemma turn_double (t : ℝ) (hn : 0 < n) : turn (2*t) n = turn t n ^ 2 := by
  rw [turn,turn,sq,← Complex.cpow_add _ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  push_cast
  congr 1
  ring
lemma weight_nn (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n :=
  div_nonneg vonMangoldt_nonneg (by positivity)
lemma weights (hs : 1 < σ) : Summable (weight σ) := by
  have ha := LSeriesSummable_vonMangoldt (s:=(σ:ℂ)) hs
  rw [LSeriesSummable,← summable_norm_iff] at ha
  refine ha.congr (fun n => ?_)
  rw [LSeries.norm_term_eq,weight]
  split
  next e => simp [e]
  next =>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    rfl
lemma scalar_term (σ : ℝ) (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    LSeries.term (scalar a) (point σ t) n = (weight σ n:ℂ) * (a n * turn t n) := by
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [LSeries.term_of_ne_zero hn,point_eq,Complex.cpow_add _ _
    (by exact_mod_cast hn : (n:ℂ) ≠ 0),scalar,weight,Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,turn,
    neg_mul,Complex.cpow_neg]
  ring
lemma term_abs (σ : ℝ) (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    ‖LSeries.term (scalar a) (point σ t) n‖ = weight σ n * ‖a n‖ := by
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [scalar_term σ,norm_mul,norm_mul,turn_unit t (Nat.pos_of_ne_zero hn),mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn _ _)]
lemma terms_summable (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    Summable fun n => ‖LSeries.term (scalar a) (point σ t) n‖ :=
  ((weights hs).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    (term_abs σ _ _ _).le.trans (mul_le_mul_of_nonneg_left (ha n) (weight_nn _ _))
lemma series_le (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    ‖LSeries (scalar a) (point σ t)‖ ≤ (∑' n, weight σ n) * M := by
  refine (norm_tsum_le_tsum_norm (terms_summable hs ha t)).trans ?_
  rw [← tsum_mul_right]
  exact (terms_summable hs ha t).tsum_le_tsum (fun n =>
    (term_abs σ _ _ _).le.trans (mul_le_mul_of_nonneg_left (ha n) (weight_nn _ _)))
    ((weights hs).mul_right M)
def hasMoment (σ : ℝ) (v : ℕ → ℝ) (u : ℝ) : Prop :=
  HasSum (fun n => weight σ n * v n) u
lemma projected (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    hasMoment σ (project a t) (LSeries (scalar a) (point σ t)).re := by
  have h := summable_norm_iff.mp (terms_summable hs ha t)
  have hu := Complex.hasSum_re h.hasSum
  simpa only [hasMoment,project,scalar_term σ,LSeries,Complex.re_ofReal_mul] using hu
lemma hasMoment.add {f g : ℕ → ℝ} (hf : hasMoment σ f x) (hg : hasMoment σ g y) :
    hasMoment σ (fun n => f n + g n) (x+y) := by
  simp only [hasMoment,mul_add]
  exact HasSum.add hf hg
lemma hasMoment.mul {f : ℕ → ℝ} (hf : hasMoment σ f x) (c : ℝ) :
    hasMoment σ (fun n => c*f n) (c*x) := by
  simp only [hasMoment,mul_left_comm (weight σ _) c]
  exact HasSum.mul_left c hf
lemma hasMoment.nn {f : ℕ → ℝ} (hf : hasMoment σ f x) (ha : ∀ n, 0 ≤ f n) : 0 ≤ x :=
  (tsum_nonneg (fun n => mul_nonneg (weight_nn σ n) (ha n))).trans_eq (HasSum.tsum_eq hf)
lemma hasMoment.sum {ι : Type*} {S : Finset ι} {f : ι → ℕ → ℝ} {y : ι → ℝ}
    (hf : ∀ i ∈ S, hasMoment σ (f i) (y i)) :
    hasMoment σ (fun n => ∑ i ∈ S, f i n) (∑ i ∈ S, y i) := by
  simp only [hasMoment,mul_sum]
  exact hasSum_sum hf
end GLPrime.Line
end
end

-- Line.Pole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped ArithmeticFunction
variable {v : ℕ → ℝ} {c : ℝ}
def Pole (v : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∃ x : ℝ, hasMoment σ v x ∧ x ≤ c/(σ-1)+C
def delta (r : ZMod q) (n : ℕ) : ℝ := if (n : ZMod q) = r then 1 else 0
lemma delta_series {r : ZMod q} (hs : 1 < σ) :
    hasMoment σ (delta r) (LSeries (fun n => (residueClass r n:ℂ)) (σ:ℂ)).re := by
  have he (n) : scalar (fun n => (delta r n:ℂ)) n = (residueClass r n:ℂ) := by
    simp only [scalar,delta,residueClass,Set.indicator_apply,Set.mem_ofPred_eq]
    split <;> simp
  have h : ∀ n, ‖(delta r n:ℂ)‖ ≤ 1 := by intro n;unfold delta;split <;> simp
  simpa only [hasMoment,project,turn_zero,mul_one,Complex.ofReal_re,point_eq,
    Complex.ofReal_zero,zero_mul,add_zero,show scalar (fun n => (delta r n:ℂ)) =
      (fun n => (residueClass r n:ℂ)) from funext he] using projected hs h 0
lemma delta_pole [NeZero q] {r : ZMod q} (hr : IsUnit r) : Pole (delta r) (q.totient:ℝ)⁻¹ := by
  let u (x : ℝ) := (LFunctionResidueClassAux r (x:ℂ)).re
  have hc : ContinuousOn u (Set.Icc 1 2) := by
    apply Complex.continuous_re.comp_continuousOn
    exact (continuousOn_LFunctionResidueClassAux r).comp Complex.continuous_ofReal.continuousOn
      fun _ h => h.1
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨|C|+1,by positivity,?_⟩
  intro σ hs hs'
  refine ⟨_,delta_series hs,?_⟩
  have hy : u σ ≤ C := hC (Set.mem_image_of_mem u ⟨hs.le,hs'⟩)
  unfold u at hy
  rw [eqOn_LFunctionResidueClassAux hr (by exact hs : (σ:ℂ) ∈ {s : ℂ | 1 < s.re}),
    Complex.sub_re,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.div_ofReal_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re] at hy
  linarith only [hy,le_abs_self C]
lemma all_pole : Pole (fun _ => 1) 1 := by
  have h : (0:ZMod 1) = 1 := Subsingleton.elim _ _
  have hv : delta (0:ZMod 1) = (fun _ => 1) := by
    funext n
    exact ite_eq_left (Subsingleton.elim _ _)
  have hg := delta_pole (show IsUnit (0:ZMod 1) by rw [h];exact isUnit_one)
  simpa only [hv,Nat.totient_one,Nat.cast_one,inv_one] using hg
lemma pole_sum {ι : Type*} {v : ι → ℕ → ℝ} {S : Finset ι}
    (h : ∀ i ∈ S, Pole (v i) c) : Pole (fun n => ∑ i ∈ S, v i n) (S.card*c) := by
  unfold Pole at h
  choose! C hc h using h
  refine ⟨(∑ i ∈ S, C i)+1,add_pos_of_nonneg_of_pos
    (sum_nonneg fun i H => (hc i H).le) one_pos,?_⟩
  intro σ hs hs'
  choose! x hx hb using fun i H => h i H σ hs hs'
  refine ⟨_,hasMoment.sum hx,le_trans (sum_le_sum hb) ?_⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc]
  linarith
lemma weight_size :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (∑' n, weight σ n) ≤ 1/(σ-1)+C := by
  obtain ⟨C,hC,hc⟩ := all_pole
  refine ⟨C,hC,fun σ hs hs' => ?_⟩
  obtain ⟨x,hx,hb⟩ := hc σ hs hs'
  simpa only [mul_one] using (HasSum.tsum_eq hx).le.trans hb
end GLPrime.Line
end
end

-- Line.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {g f : ℕ → ℝ} {K J : ℝ}
def Upper (σ : ℝ) (v : ℕ → ℝ) (M : ℝ) :=
  ∃ x : ℝ, hasMoment σ v x ∧ x ≤ M
lemma Upper.add (h : Upper σ f M) (h' : Upper σ g B) :
    Upper σ (fun n => f n + g n) (M+B) := by
  obtain ⟨_,ha,hb⟩ := h
  obtain ⟨_,hc,hd⟩ := h'
  exact ⟨_,ha.add hc,add_le_add hb hd⟩
lemma Upper.mul (h : Upper σ f M) {c : ℝ} (hc : 0 ≤ c) :
    Upper σ (fun n => c*f n) (c*M) := by
  obtain ⟨_,ha,hb⟩ := h
  exact ⟨_,ha.mul c,mul_le_mul_of_nonneg_left hb hc⟩
lemma Upper.mono (h : Upper σ f M) (hu : M ≤ B) : Upper σ f B := by
  obtain ⟨_,ha,hb⟩ := h
  exact ⟨_,ha,hb.trans hu⟩
lemma Upper.positive (h : Upper σ f M) (hp : hasMoment σ g (-x))
    (hs : ∀ n : ℕ, 0 ≤ f n + 4*g n) : 4*x ≤ M := by
  obtain ⟨y,hy,hb⟩ := h
  linarith only [(hy.add (hp.mul 4)).nn hs,hb]
def Matches (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → s.re ≤ 5/4 → -logDeriv F s = LSeries (scalar a) s
def Extension (a : ℕ → ℂ) (H B : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Matches F a ∧ ∀ t : ℝ, |t| ≤ H → Fine F t B
def cost (C : ℝ) (j m q : ℕ) (t : ℝ) := C*((m:ℝ)+1)^j*(1+log (q+1)+log (2+|t|))
def Flexible (a : ℕ → ℂ) (C : ℝ) (j m q : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, Matches F a ∧ ∀ t : ℝ, Fine F t (cost C j m q t)
lemma Disk.grow (h : Disk F t B) (hb : B ≤ M) : Disk F t M :=
  ⟨h.size.trans hb,h.analytic,h.free,fun z hz => (h.bound z hz).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (norm_nonneg _))⟩
lemma Fine.grow (h : Fine F t B) (hb : B ≤ M) : Fine F t M :=
  let ⟨r,h₁,h₂,hd⟩ := h
  ⟨r,h₁,h₂,hd.grow (mul_le_mul_of_nonneg_left hb h₁.le)⟩
lemma Flexible.localize (h : Flexible a C j m q)
    (hb : ∀ t : ℝ, |t| ≤ H → cost C j m q t ≤ B) : Extension a H B := by
  obtain ⟨F,hf,hv⟩ := h
  exact ⟨F,hf,fun t ht => (hv t).grow (hb t ht)⟩
lemma Matches.moment (h : Matches F a) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (hs : 1 < σ) (hs' : σ ≤ 5/4) (t : ℝ) :
    hasMoment σ (project a t) (-(logDeriv F (point σ t)).re) := by
  rw [← Complex.neg_re,h _ hs hs']
  exact projected hs ha _
lemma Extension.upper (h : Extension a H B) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000) (ht : |t| ≤ H) :
    Upper (test δ) (project a t) (325500*B) := by
  obtain ⟨_,hf,hv⟩ := h
  exact ⟨_,hf.moment ha (test_gt hd) (test_le hd') t,(hv t ht).upper hd hb⟩
structure Good (a : ℕ → ℂ) (H δ B : ℝ) : Prop where
  witness : ∃ F : ℂ → ℂ, Matches F a ∧ Region F H δ B
lemma Extension.good (h : Extension a T B) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (ht : H+1 ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (he : ∀ t : ℝ, |t| ≤ H+1 → ∃ g : ℕ → ℝ, Upper (test δ) g (4/(25*δ)) ∧
      ∀ n, 0 ≤ g n + 4*project a t n) : Good a H δ B := by
  obtain ⟨F,hf,hv⟩ := h
  refine ⟨F,hf,hd,hd',fun t h₁ => hv t (h₁.trans ht),hb,?_⟩
  intro t h₁
  obtain ⟨_,hh,hp⟩ := he t h₁
  have hu := hh.positive (hf.moment ha (test_gt hd) (test_le hd') t) hp
  rw [show (4:ℝ)/(25*δ)=4*(1/(25*δ)) by ring] at hu
  exact le_of_mul_le_mul_left hu (by norm_num)
end GLPrime.Line
end
end

-- Series.Mellin
section
noncomputable section
open Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
open MeasureTheory Asymptotics Set
def count (a : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, a i
def residue (a : ℕ → ℂ) (c : ℂ) (t : ℝ) := count a ⌊t⌋₊ - c*t
def tail (a : ℕ → ℂ) (c : ℂ) (s : ℂ) :=
  ∫ t in Ioi (1:ℝ), residue a c t * (t:ℂ)^(-(s+1))
structure Saving (a : ℕ → ℂ) (c : ℂ) (d B : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  main : ‖c‖ ≤ B
  bound (n : ℕ) (hn : 0 < n) : ‖count a n - c*n‖ ≤ B*(n:ℝ)^(1-d)
lemma Saving.nn (h : Saving a c d B) : 0 ≤ B := (norm_nonneg _).trans h.main
lemma Saving.error (h : Saving a c d B) (ht : 1 ≤ t) :
    ‖residue a c t‖ ≤ (2*B)*t^(1-d) := by
  have hd : 0 ≤ 1-d := sub_nonneg.mpr h.small
  have hu := Nat.floor_le (zero_le_one.trans ht)
  have hv : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr ht
  have hw : ‖((⌊t⌋₊:ℕ):ℂ) - (t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith [Nat.lt_floor_add_one t]
  rw [residue,show count a ⌊t⌋₊ - c*t =
    (count a ⌊t⌋₊ - c*⌊t⌋₊) + c*((⌊t⌋₊:ℂ) - t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,two_mul,add_mul]
  exact add_le_add ((h.bound _ hv).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hd) h.nn)) (mul_le_mul h.main
      (hw.trans (Real.one_le_rpow ht hd)) (norm_nonneg _) h.nn)
lemma residue_meas (a : ℕ → ℂ) (c : ℂ) : Measurable (residue a c) :=
  ((measurable_of_countable (count a)).comp Nat.measurable_floor).sub
    (measurable_const.mul Complex.measurable_ofReal)
lemma tail_mellin (a : ℕ → ℂ) (c s : ℂ) :
    tail a c s = mellin ((Ioi 1).indicator (residue a c)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))]
  unfold tail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma Saving.diff (h : Saving a c d B) (hs : 1-d < s.re) : DifferentiableAt ℂ (tail a c) s := by
  let g := (Ioi 1).indicator (residue a c)
  have hm : Measurable g := (residue_meas a c).indicator measurableSet_Ioi
  have hd : 0 ≤ 1-d := sub_nonneg.mpr h.small
  have ht (x : ℝ) : ‖g x‖ ≤ ‖(2*B)*x^(1-d)‖ := by
    by_cases hh : 1 < x
    · rw [show g x = residue a c x from indicator_of_mem hh _]
      exact (h.error hh.le).trans (Real.le_norm_self _)
    simp only [g,indicator_of_notMem (show x ∉ Ioi 1 from hh),norm_zero,norm_nonneg]
  have hl : LocallyIntegrableOn g (Ioi 0) :=
    (((continuous_const (y:=2*B)).mul (Real.continuous_rpow_const hd)).locallyIntegrable.mono
      hm.aestronglyMeasurable (.of_forall ht)).locallyIntegrableOn _
  have htop : g =O[atTop] (fun x : ℝ => x^(-(-(1-d)))) := by
    refine isBigO_iff.mpr ⟨2*B,Eventually.of_forall (fun x => ?_)⟩
    rw [neg_neg]
    simpa only [norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)]
      using ht x
  have hb : g =O[𝓝[>] 0] (fun x : ℝ => x^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
    simp [g,not_lt.mpr hx.le]
  have hD := mellin_differentiableAt_of_isBigO_rpow hl htop
    (by rw [Complex.neg_re];linarith : (-s).re < -(1-d)) hb (by simp : -s.re-1 < (-s).re)
  rw [show tail a c = fun z => mellin g (-z) from funext (tail_mellin a c)]
  exact hD.comp s differentiableAt_id.neg
lemma Saving.tail_le (h : Saving a c d B) (hs : 1-d < s.re) :
    ‖tail a c s‖ ≤ 2*B/(s.re+d-1) := by
  have he : -(s.re+d)< -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (2*B)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hu : 0 < t := zero_lt_one.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.neg_re,
      Complex.add_re,Complex.one_re]
    refine (mul_le_mul_of_nonneg_right (h.error ht.le) (by positivity)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add hu]
    congr 2
    ring
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow]
    have hz : s.re+d-1 ≠ 0 := by linarith
    have hw : -(s.re+d)+1 ≠ 0 := by linarith
    field_simp
    ring
lemma Saving.analytic (h : Saving a c d B) (hs : 1-d < s.re) :
    AnalyticAt ℂ (tail a c) s :=
  DifferentiableOn.analyticAt (s:={z : ℂ | 1-d < z.re})
    (fun _ hz => (h.diff hz).differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
end GLPrime.Line.Series
end
end

-- Series.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
open MeasureTheory Asymptotics
variable {e : Bool}
lemma Saving.linear (h : Saving a c d B) (ht : 1 ≤ t) : ‖count a ⌊t⌋₊‖ ≤ 3*B*t := by
  have hh := h.error ht
  refine (norm_le_norm_sub_add _ (c*t)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  have he : t^(1-d) ≤ t := Real.rpow_le_self_of_one_le ht (by linarith [h.pos])
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) h.nn))) (mul_le_mul_of_nonneg_right h.main
    (by linarith : 0 ≤ t))).trans_eq ?_
  ring
lemma Saving.order (h : Saving a c d B) :
    (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n : ℕ => (n:ℝ)^(1:ℝ) := by
  refine isBigO_iff.mpr ⟨3*B,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hv := h.linear (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [Nat.floor_natCast] at hv
  rw [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hv
lemma Saving.integrable (h : Saving a c d B) (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => count a ⌊t⌋₊ * (t:ℂ)^(-(s+1))) (Set.Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul (3*B)
  have hm : Measurable (fun t : ℝ => count a ⌊t⌋₊) :=
    (measurable_of_countable (count a)).comp Nat.measurable_floor
  have hi' := integrableOn_Ioi_cpow_of_lt (by simp;linarith : (-(s+1)).re < -1) zero_lt_one
  refine hi.mono' (hm.aestronglyMeasurable.mul hi'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hu : 0 < t := zero_lt_one.trans ht
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.neg_re,Complex.add_re,Complex.one_re]
  refine (mul_le_mul_of_nonneg_right (h.linear ht.le) (by positivity)).trans_eq ?_
  rw [mul_assoc,show -s.re=1+(-(s.re+1)) by ring,Real.rpow_add hu,Real.rpow_one]
lemma Saving.match (h : Saving a c d B) (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    LSeries a s = s*(tail a c s + c/(s-1)) := by
  have hz : (-s).re < -1 := by rw [Complex.neg_re];linarith
  rw [LSeries_eq_mul_integral _ zero_le_one hs ha h.order,tail]
  congr 1
  have he : (∫ t in Set.Ioi (1:ℝ), residue a c t * (t:ℂ)^(-(s+1))) =
      ∫ t in Set.Ioi (1:ℝ), count a ⌊t⌋₊ * (t:ℂ)^(-(s+1)) - c*(t:ℂ)^(-s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hu : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    simp only [residue,sub_mul,mul_assoc]
    congr 2
    rw [show -s = 1 + (-(s+1)) by ring,Complex.cpow_add _ _ hu,Complex.cpow_one]
  rw [he,integral_sub (h.integrable hs) ((integrableOn_Ioi_cpow_of_lt hz zero_lt_one).const_mul c),
    integral_const_mul,integral_Ioi_cpow_of_lt hz zero_lt_one,Complex.ofReal_one,Complex.one_cpow]
  unfold count
  rw [show -s+1=-(s-1) by ring,neg_div_neg_eq]
  ring
def factor (e : Bool) (s : ℂ) : ℂ := if e then s-1 else 1
def value (a : ℕ → ℂ) (c : ℂ) (e : Bool) (s : ℂ) :=
  s * (factor e s * tail a c s + c)
lemma factor_ne (e : Bool) (hs : 1 < s.re) : factor e s ≠ 0 := by
  have hh : s ≠ 1 := fun he => by simp [he] at hs
  unfold factor
  split
  · exact sub_ne_zero.mpr hh
  exact one_ne_zero
lemma value_eq (h : Saving a c d B) (he : e = false → c = 0)
    (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    value a c e s = factor e s * LSeries a s := by
  rw [h.match hs ha,value,factor]
  cases e with
  | false => simp [he rfl]
  | true =>
    have hs' : s-1 ≠ 0 := factor_ne true hs
    simp only [ite_true]
    field_simp
lemma Saving.value_analytic (h : Saving a c d B) (hs : 1-d < s.re) :
    AnalyticAt ℂ (value a c e) s := by
  have ht := h.analytic hs
  unfold value factor
  split <;> fun_prop
end GLPrime.Line.Series
end
end

-- Series.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def current (a : ℕ → ℂ) (p j : ℕ) (s : ℂ) := LSeries.term a s (p^j)
def excess (a : ℕ → ℂ) (p : ℕ) (s : ℂ) :=
  ∑' j, current a p (j+1) s
def difference (a : ℕ → ℂ) (p : ℕ) (s : ℂ) :=
  Complex.log (1+excess a p s) - LSeries.term a s p
structure Euler (a : ℕ → ℂ) (A : ℝ) : Prop where
  lower : 1 ≤ A
  zero : a 0 = 0
  one : a 1 = 1
  mult : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m*a n
  powers : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ A^j
  sparse : ∀ p : ℕ, p.Prime → (p:ℝ) < (4*A)^2 → ∀ j : ℕ, 0 < j → a (p^j) = 0
  converges : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
lemma Euler.pos (h : Euler a A) : 0 < A := zero_lt_one.trans_le h.lower
lemma current_deriv (a : ℕ → ℂ) (p j : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (current a p j) s :=
  (LSeries.hasDerivAt_term a _ s).differentiableAt
lemma Euler.prime (h : Euler a A) (hp : p.Prime) : ‖a p‖ ≤ A := by
  simpa using h.powers _ hp 1
def limit (A : ℝ) (p : ℕ) := min (1/4) (A*(p:ℝ)^(-(3/4:ℝ)))
lemma limit_nn (hA : 0 ≤ A) (p : ℕ) : 0 ≤ limit A p := by unfold limit;positivity
lemma limit_le (A : ℝ) (p : ℕ) : limit A p ≤ 1/4 := min_le_left _ _
lemma limit_lt (A : ℝ) (p : ℕ) : limit A p < 1 := lt_of_le_of_lt (limit_le A p) (by norm_num)
lemma Euler.bound (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) (j : ℕ) :
    ‖current a p j s‖ ≤ limit A p ^ j := by
  have hv := h.pos
  have hu : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hn := zero_lt_one.trans hu
  by_cases hh : (p:ℝ) < (4*A)^2
  · by_cases hj : j = 0
    · simp [current,hj,h.one]
    rw [current,LSeries.term_def₀ h.zero,h.sparse _ hp hh j (Nat.pos_of_ne_zero hj),
      zero_mul,norm_zero]
    exact pow_nonneg (limit_nn hv.le p) _
  have ht : A*(p:ℝ)^(-(3/4:ℝ)) ≤ 1/4 := by
    have h₀ : 4*A ≤ (p:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hn.le).mpr (le_of_not_gt hh)
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_comm,one_mul]
    exact h₀.trans (Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num))
  rw [current,LSeries.term_def₀ h.zero,norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos hp.pos j),Complex.neg_re,
    Nat.cast_pow,← Real.rpow_natCast_mul hn.le,mul_comm (j:ℝ),
    Real.rpow_mul_natCast hn.le,limit,min_eq_right ht,mul_pow]
  exact mul_le_mul (h.powers _ hp _) (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) _) (by positivity) (by positivity)
lemma Euler.current_sum (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    Summable fun j => current a p j s :=
  (summable_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)).of_norm_bounded
    (h.bound hp hs)
lemma Euler.rest (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) (u : ℕ) :
    ‖∑' j, current a p (j+u) s‖ ≤ 2*limit A p^u := by
  have ht := (summable_geometric_of_lt_one (limit_nn h.pos.le p)
    (limit_lt A p)).mul_right (limit A p^u)
  have hh (j : ℕ) : ‖current a p (j+u) s‖ ≤ limit A p^j * limit A p^u :=
    (h.bound hp hs _).trans_eq (pow_add _ _ _)
  have hn := ht.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hh ht).trans ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (limit_nn h.pos.le p) u)
  rw [inv_le_iff_one_le_mul₀ (by linarith [limit_lt A p])]
  linarith [limit_le A p]
lemma Euler.excess_le (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖excess a p s‖ ≤ 2*limit A p := by simpa only [excess,pow_one] using h.rest hp hs 1
lemma Euler.half (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖excess a p s‖ ≤ 1/2 := (h.excess_le hp hs).trans (by linarith [limit_le A p])
lemma Euler.difference_bound (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖difference a p s‖ ≤ (6*A^2)*(p:ℝ)^(-(3/2:ℝ)) := by
  let v := excess a p s
  have hv : ‖v‖ ≤ 1/2 := h.half hp hs
  have hu : ‖Complex.log (1+v) - v‖ ≤ (2*limit A p)^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖v‖ < 1)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by linarith : 0 < 1-‖v‖)]
    refine (pow_le_pow_left₀ (norm_nonneg v) (h.excess_le hp hs) 2).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have he : v - LSeries.term a s p = ∑' j, current a p (j+2) s := by
    have ht := (summable_nat_add_iff 1).mpr (h.current_sum hp hs)
    unfold v excess
    rw [Summable.tsum_eq_zero_add ht]
    simp only [current,zero_add,pow_one,add_sub_cancel_left]
  have hr := h.rest hp hs 2
  rw [← he] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ((add_le_add hu hr).trans ?_)
  have hb : limit A p ≤ A*(p:ℝ)^(-(3/4:ℝ)) := min_le_right _ _
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₂ := pow_le_pow_left₀ (limit_nn h.pos.le p) hb 2
  rw [mul_pow,← Real.rpow_mul_natCast hn.le,show -(3/4:ℝ)*((2:ℕ):ℝ) = -(3/2:ℝ) by norm_num] at h₂
  linarith only [h₂]
end GLPrime.Line.Series
end
end

-- Series.Residual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def remainder (a : ℕ → ℂ) (s : ℂ) := ∑' p : Nat.Primes, difference a p s
def budget (A : ℝ) := 6*A^2 * ∑' p : Nat.Primes, (p:ℝ)^(-(3/2:ℝ))
lemma budget_nn (A : ℝ) : 0 ≤ budget A := by
  unfold budget
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
lemma Euler.positive (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    0 < (1+excess a p s).re := by
  rw [Complex.add_re,Complex.one_re]
  have ht := (Complex.abs_re_le_norm _).trans (h.half hp hs)
  linarith [(abs_le.mp ht).1]
lemma Euler.excess_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (excess a p) s := by
  have hu := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (limit_nn h.pos.le p) (limit_lt A p))
  have ho : IsOpen {w : ℂ | 3/4 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun j => current a p (j+1)) hu
    (fun _ _ _ => (current_deriv _ _ _ _).differentiableWithinAt) ho
    (fun j _ hz => h.bound hp hz (j+1))).analyticAt (ho.mem_nhds hs)
lemma Euler.difference_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (difference a p) s := by
  have hx : AnalyticAt ℂ (fun s => LSeries.term a s p) s :=
    (show Differentiable ℂ (fun s => LSeries.term a s p) from
      fun s => (LSeries.hasDerivAt_term a p s).differentiableAt).analyticAt s
  exact ((analyticAt_const.add (h.excess_analytic hp hs)).clog (Or.inl
    (h.positive hp hs))).sub hx
lemma sum_primes : Summable fun p : Nat.Primes => (p:ℝ)^(-(3/2:ℝ)) :=
  Nat.Primes.summable_rpow.mpr (by norm_num)
lemma Euler.rem_analytic (h : Euler a A) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (remainder a) s := by
  have ho : IsOpen {w : ℂ | 3/4 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p : Nat.Primes => difference a p) (sum_primes.mul_left (6*A^2))
    (fun p _ hz => (h.difference_analytic p.property hz).differentiableAt.differentiableWithinAt)
    ho (fun p _ hz => h.difference_bound p.property hz)).analyticAt (ho.mem_nhds hs)
lemma Euler.rem_sum (h : Euler a A) (hs : 3/4 < s.re) :
    HasSum (fun p : Nat.Primes => difference a p s) (remainder a s) :=
  ((sum_primes.mul_left (6*A^2)).of_norm_bounded (fun p => h.difference_bound p.property hs)).hasSum
lemma Euler.rem_le (h : Euler a A) (hs : 3/4 < s.re) :
    ‖remainder a s‖ ≤ budget A := by
  have ha := (h.rem_sum hs).summable.norm
  rw [remainder,budget,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum
    (fun p => h.difference_bound p.property hs) (sum_primes.mul_left _))
end GLPrime.Line.Series
end
end

-- Series.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def selected (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then a n else 0
lemma bounded_abs (h : ∀ n, ‖a n‖ ≤ A) (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv a < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_le_const ⟨A,fun n _ => h n⟩).trans_lt (by exact_mod_cast hs)
lemma bounded_sum (h : ∀ n, ‖a n‖ ≤ A) (hs : 1 < s.re) :
    LSeriesSummable a s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (bounded_abs h hs)
lemma selected_bound (hA : 0 ≤ A) (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ A) :
    ∀ n, ‖selected a n‖ ≤ A := by
  intro n
  rw [selected]
  split
  · exact ha _ ‹_›
  rw [norm_zero];exact hA
lemma selected_sum (hA : 0 ≤ A) (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ A) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => LSeries.term a s p) (LSeries (selected a) s) := by
  have ht : Function.support (LSeries.term (selected a) s) ⊆ {p | Nat.Prime p} := by
    intro p h
    by_contra hp
    change ¬ Nat.Prime p at hp
    exact h (by by_cases hh : p = 0
                · simp [hh]
                rw [LSeries.term_of_ne_zero hh,selected,ite_eq_right hp,zero_div])
  have hv := (hasSum_subtype_iff_of_support_subset ht).mpr
    (bounded_sum (selected_bound hA ha) hs).hasSum
  refine hv.congr_fun (fun p => ?_)
  rw [Function.comp_apply,LSeries.term_of_ne_zero p.property.ne_zero,
    LSeries.term_of_ne_zero p.property.ne_zero,selected,ite_eq_left (show Nat.Prime (p:ℕ) from p.property)]
lemma Euler.product (h : Euler a A) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1+excess a p s) (LSeries a s) := by
  have h₁ : LSeries.term a s 1 = 1 := by simp [h.one]
  have hm {m n : ℕ} (hc : m.Coprime n) :
      LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
    simp only [LSeries.term_def₀ h.zero,h.mult _ _ hc,Nat.cast_mul,
      ← Complex.ofReal_natCast,Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have he := EulerProduct.eulerProduct_hasProd h₁ hm (h.converges s hs).norm
    (LSeries.term_zero _ _)
  refine he.congr_fun (fun p => ?_)
  have ht := h.current_sum p.property (by linarith : 3/4 < s.re)
  simpa only [excess,current,pow_zero,h₁] using ht.tsum_eq_zero_add.symm
lemma Euler.expansion (h : Euler a A) (hs : 1 < s.re) :
    LSeries a s = Complex.exp (remainder a s + LSeries (selected a) s) := by
  have ht : 3/4 < s.re := by linarith
  have ha := (h.rem_sum ht).add (selected_sum h.pos.le (fun _ hp => h.prime hp) hs)
  refine (h.product hs).unique (ha.cexp.congr_fun (fun p => ?_))
  rw [Function.comp_apply,difference,sub_add_cancel,Complex.exp_log]
  intro he
  have hh := h.positive p.property ht
  rw [he,Complex.zero_re] at hh
  exact lt_irrefl _ hh
lemma log_deriv (ha : ∀ n, ‖a n‖ ≤ A) (hp : ∀ n : ℕ, ¬n.Prime → a n = 0)
    (hs : 1 < s.re) :
    -logDeriv (Complex.exp ∘ LSeries a) s = LSeries (scalar a) s := by
  have he : LSeries.logMul a = scalar a := by
    ext n
    by_cases hn : n.Prime
    · rw [LSeries.logMul,scalar,ArithmeticFunction.vonMangoldt_apply_prime hn,
        Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
    simp [LSeries.logMul,scalar,hp n hn]
  have hv := LSeries_hasDerivAt (bounded_abs ha hs)
  rw [logDeriv_comp Complex.differentiableAt_exp hv.differentiableAt,Complex.logDeriv_exp,
    Pi.one_apply,one_mul,hv.deriv,he,neg_neg]
end GLPrime.Line.Series
end
end

-- Series.Cover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
def toll (q : ℕ) (t : ℝ) := 1+log (q+1)+log (2+|t|)
lemma toll_base (q : ℕ) (t : ℝ) : 1 ≤ toll q t :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.log_nonneg (by simp)))
    (Real.log_nonneg (by linarith [abs_nonneg t]))
lemma toll_pos (q : ℕ) (t : ℝ) : 0 < toll q t := zero_lt_one.trans_le (toll_base _ _)
lemma toll_q (q : ℕ) (t : ℝ) : log (q+1) ≤ toll q t := by
  have h : 0 ≤ log (2+|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  unfold toll;linarith
lemma toll_t (q : ℕ) (t : ℝ) : log (2+|t|) ≤ toll q t := by
  have h : 0 ≤ log (q+1) := Real.log_nonneg (by simp)
  unfold toll;linarith
lemma q_exp (q : ℕ) (t : ℝ) : q+1 ≤ exp (toll q t) :=
  (Real.log_le_iff_le_exp (by positivity : (0:ℝ)<q+1)).mp (toll_q q t)
lemma t_exp (q : ℕ) (t : ℝ) : 2+|t| ≤ exp (toll q t) :=
  (Real.log_le_iff_le_exp (by positivity)).mp (toll_t q t)
lemma const_exp (h : 0 ≤ A) (q : ℕ) (t : ℝ) : A ≤ exp (A*toll q t) :=
  (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp A)).trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_right h (toll_base _ _)))
def InStrip (d : ℝ) (s : ℂ) := 1-d/2 ≤ s.re ∧ s.re ≤ 2
def Covered (F : ℂ → ℂ) (d C : ℝ) (q : ℕ) :=
  ∀ s : ℂ, InStrip d s → AnalyticAt ℂ F s ∧ ‖F s‖ ≤ exp (C*toll q s.im)
def Model (a : ℕ → ℂ) (d C : ℝ) (q : ℕ) :=
  ∃ F, Covered F d C q ∧ ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a s)
lemma Covered.grow (h : Covered F d C q) (hb : C ≤ B) : Covered F d B q := by
  intro s hs
  exact ⟨(h s hs).1,(h s hs).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb (toll_pos _ _).le))⟩
lemma Covered.mul (h : Covered F d C q) (h' : Covered G d B q) : Covered (F*G) d (C+B) q := by
  intro s hs
  refine ⟨(h s hs).1.mul (h' s hs).1,?_⟩
  rw [Pi.mul_apply,norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h s hs).2 (h' s hs).2 (norm_nonneg _) (Real.exp_pos _).le
lemma covered_cexp (hC : 0 ≤ C) (ha : ∀ s, InStrip d s → AnalyticAt ℂ F s)
    (hb : ∀ s, InStrip d s → ‖F s‖ ≤ C) :
    Covered (Complex.exp ∘ F) d C q := by
  intro s hs
  refine ⟨(ha s hs).cexp,?_⟩
  rw [Function.comp_apply,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((hb s hs).trans
    (le_mul_of_one_le_right hC (toll_base _ _))))
lemma Saving.value_le (h : Saving a c d B) (e : Bool) (hs : InStrip d s) :
    ‖value a c e s‖ ≤ (1+‖s‖)^2*(5*B/d) := by
  have hd := h.pos
  have hB := h.nn
  have hu : 1-d/2 ≤ s.re := hs.1
  have ht : ‖tail a c s‖ ≤ 4*B/d := by
    refine (h.tail_le (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_le_mul_of_nonneg_left hu hB]
  have hv : ‖factor e s‖ ≤ 1+‖s‖ := by
    unfold factor
    split
    · simpa [add_comm] using norm_sub_le s 1
    simp
  rw [value,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg s)).trans ?_
  rw [norm_mul,sq,mul_assoc]
  have hk : B ≤ (1+‖s‖)*(B/d) :=
    (le_div_self hB hd h.small).trans (le_mul_of_one_le_left (by positivity) (by simp))
  refine mul_le_mul (by simp) ((add_le_add (mul_le_mul hv ht (norm_nonneg _) (by positivity))
    (h.main.trans hk)).trans_eq ?_) (by positivity) (by positivity)
  ring
lemma Saving.value_covered (h : Saving a c d (B*(q+1))) (hB : 0 ≤ B) (e : Bool) :
    Covered (value a c e) d (20*B/d+3) q := by
  intro s hs
  have hd := h.pos
  have hl := hs.1
  refine ⟨h.value_analytic (by linarith),(h.value_le e hs).trans ?_⟩
  have hn : 1+‖s‖ ≤ 2*(2+|s.im|) := by
    have hv : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [h.small],hs.2⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s,abs_nonneg s.im]
  have hu := const_exp (by positivity : 0 ≤ 20*B/d) q s.im
  refine (show (1+‖s‖)^2*(5*(B*(q+1))/d) ≤ (20*B/d)*((q:ℝ)+1)*(2+|s.im|)^2 from ?_).trans ?_
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
      (by positivity : 0 ≤ 5*(B*(q+1))/d)).trans_eq ?_
    ring
  refine (mul_le_mul (mul_le_mul hu (q_exp q s.im) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) (t_exp q s.im) 2) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  push_cast
  congr 1
  ring
end GLPrime.Line.Series
end
end

-- Series.Anchor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
lemma prime_sum_le (ha : ∀ n, ‖a n‖ ≤ A) (hz : a 1 = 0) (hs : 1 < s.re) :
    ‖LSeries a s‖ ≤ A/(s.re-1) := by
  have hA := (norm_nonneg _).trans (ha 0)
  have hu : AntitoneOn (fun t : ℝ => t^(-s.re)) (Set.Ici (↑(1:ℕ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by simp at hx;linarith) hxy (by linarith)
  have he : -s.re < -1 := by linarith
  have hv := hu.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt he (by simp)) (fun t ht =>
      Real.rpow_nonneg (by have : (1:ℝ) < t := by simpa using ht
                           linarith) _)
  rw [Nat.cast_one,integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow,
    show -s.re+1 = -(s.re-1) by ring,neg_div_neg_eq] at hv
  have ht := (bounded_sum ha hs).norm
  have ht' := (summable_nat_add_iff 1).mpr ht
  refine (norm_tsum_le_tsum_norm ht).trans ?_
  rw [ht.tsum_eq_zero_add,ht'.tsum_eq_zero_add,zero_add,LSeries.term_zero,
    LSeries.term_of_ne_zero one_ne_zero,hz,zero_div,norm_zero,zero_add,zero_add]
  have hr := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr he)
  have hh := (summable_nat_add_iff 1).mpr ht'
  refine (hh.tsum_le_tsum ?_ (hr.mul_left A)).trans ?_
  · intro n
    rw [LSeries.norm_term_eq,ite_eq_right (by omega : n+1+1 ≠ 0),
      Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hv hA).trans_eq (by ring)
lemma center_lower (hd : 0 < d)
    (he : ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a s))
    (ha : ∀ n, ‖a n‖ ≤ A) (hz : a 1 = 0) (t : ℝ) :
    exp (-(4*A/d)) ≤ ‖(F ∘ contract d) (anchor (t/d))‖ := by
  let z := contract d (anchor (t/d))
  have hv : z.re = 1+d/4 := by rw [contract_re,anchor];simp only [point];ring
  have hs : 1 < z.re := by linarith
  have hl := prime_sum_le ha hz hs
  rw [hv,show 1+d/4-1 = d/4 by ring,show A/(d/4) = 4*A/d by ring] at hl
  rw [Function.comp_apply,he z hs,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((abs_le.mp ((Complex.abs_re_le_norm _).trans hl)).1)
open Metric
lemma strip_near (hd : 0 < d) (hd' : d ≤ 1)
    (hz : z ∈ closedBall (anchor (t/d)) (2/5)) :
    InStrip d (contract d z) ∧ |(contract d z).im| ≤ |t|+1 := by
  have hv := mem_closedBall_iff_norm.mp hz
  have hl := (Complex.abs_re_le_norm _).trans hv
  have hu := (Complex.abs_im_le_norm _).trans hv
  rw [Complex.sub_re,show (anchor (t/d)).re=5/4 from rfl] at hl
  rw [Complex.sub_im,show (anchor (t/d)).im=t/d from rfl] at hu
  rw [InStrip,contract_re,contract_im]
  constructor
  · constructor <;> nlinarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
  have hs := mul_le_mul_of_nonneg_left hu hd.le
  have hm : |d*z.im-t| ≤ d*(2/5) := by
    rw [← abs_of_pos hd,← abs_mul,mul_sub,abs_of_pos hd,mul_div_cancel₀ _ hd.ne'] at hs
    exact hs
  linarith [abs_sub_abs_le_abs_sub (d*z.im) t]
lemma toll_near (q : ℕ) (hu : |u| ≤ |t|+1) : toll q u ≤ 2*toll q t := by
  have hv := Real.log_le_log (by positivity : 0 < 2+|u|) (by linarith [abs_nonneg t] :
    2+|u| ≤ 2*(2+|t|))
  rw [Real.log_mul (by norm_num) (by positivity)] at hv
  have hh := toll_base q t
  unfold toll at hh ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
lemma Model.flexible (h : Model a d C q) (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ A) (hp : ∀ n : ℕ, ¬n.Prime → a n = 0)
    (hk : 2*C+4*A/d+1 ≤ d*(K*((m:ℝ)+1)^j)) : Flexible a K j m q := by
  obtain ⟨F,hf,he⟩ := h
  have hA := (norm_nonneg _).trans (ha 1)
  refine ⟨F,?_,fun t => ⟨d,hd,hd',?_⟩⟩
  · intro s hs _
    have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries a) :=
      (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
        fun z hz => he z hz
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv ha hp hs
  have hw := mul_le_mul_of_nonneg_right hk (toll_pos q t).le
  have hu : 2*C*toll q t + 4*A/d + 1 ≤ d*cost K j m q t := by
    change _ ≤ d*(K*((m:ℝ)+1)^j*toll q t)
    linarith only [hw,le_mul_of_one_le_right (by positivity : 0 ≤ 4*A/d) (toll_base q t),
      toll_base q t]
  refine ⟨by linarith [show 0 ≤ 2*C*toll q t by have := toll_pos q t;positivity,
    show 0 ≤ 4*A/d by positivity],?_,?_,?_⟩
  · intro z hz
    exact (hf _ (strip_near hd hd' hz).1).1.comp (contract_analytic _ _)
  · intro z hz
    rw [Function.comp_apply,he _ (by rw [contract_re];nlinarith)]
    exact Complex.exp_ne_zero _
  intro z hz
  obtain ⟨hs,hz'⟩ := strip_near hd hd' hz
  refine (hf _ hs).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (center_lower hd he ha (hp _ Nat.not_prime_one) t) (Real.exp_pos _).le))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (toll_near q hz') hC])
end GLPrime.Line.Series
end
end

-- Line.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction
open scoped ArithmeticFunction
variable {S : Finset ℕ}
def diff (S : Finset ℕ) (a b : ℕ → ℂ) (s : ℂ) :=
  ∑ p ∈ S, (b p - a p) * (p:ℂ)^(-s)
lemma diff_deriv (hp : ∀ p ∈ S, Nat.Prime p) (a b : ℕ → ℂ) (s : ℂ) :
    HasDerivAt (diff S a b) (∑ p ∈ S, LSeries.term (scalar a) s p -
      ∑ p ∈ S, LSeries.term (scalar b) s p) s := by
  rw [← sum_sub_distrib]
  unfold diff
  refine HasDerivAt.fun_sum (fun p h => ?_)
  have ht := hp p h
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast ht.ne_zero
  have he := ((hasDerivAt_id' s).neg.const_cpow (Or.inl hn)).const_mul (b p - a p)
  simp only [LSeries.term_of_ne_zero ht.ne_zero,scalar,vonMangoldt_apply_prime ht,
    Complex.ofReal_log (Nat.cast_nonneg p),Complex.ofReal_natCast]
  convert he using 1
  rw [Pi.neg_apply,Complex.cpow_neg]
  ring
lemma diff_analytic (hp : ∀ p ∈ S, Nat.Prime p) (a b : ℕ → ℂ) (s : ℂ) :
    AnalyticAt ℂ (diff S a b) s :=
  (show Differentiable ℂ (diff S a b) from fun z => (diff_deriv hp a b z).differentiableAt).analyticAt s
lemma diff_bound (hp : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p ∈ S, ‖b p - a p‖ ≤ M) (hs : 4/5 < s.re) :
    ‖diff S a b s‖ ≤ S.card*M := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M ?_).trans_eq (by rw [nsmul_eq_mul]))
  intro p hu
  have hn : (1:ℝ) ≤ p := by exact_mod_cast (hp p hu).one_lt.le
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ)<p),Complex.neg_re]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))).trans (h p hu)
end GLPrime.Line
end
end

-- Series.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
variable {D₀ : ℕ}
lemma prime_count (hn : 0 < n) : (n.primeFactors.card:ℝ) ≤ 2*log n := by
  have hp : 2^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.primeFactors.card)
    (by exact_mod_cast hp : (2:ℝ)^n.primeFactors.card ≤ n)
  rw [Real.log_pow] at hh
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
lemma count_cost (hD : 0 < D₀) (hq : 0 < q) (t : ℝ) :
    ((D₀*q).primeFactors.card:ℝ) ≤ 2*(log D₀+1)*toll q t := by
  refine (prime_count (mul_pos hD hq)).trans ?_
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hh := (Real.log_le_log (by positivity : (0:ℝ)<q) (le_add_of_nonneg_right
    (by exact one_pos.le : (0:ℝ) ≤ 1))).trans (toll_q q t)
  linarith [le_mul_of_one_le_right (Real.log_natCast_nonneg D₀) (toll_base q t)]
lemma change_eq {S : Finset ℕ} (hs : 1 < s.re)
    (h : ∀ p ∈ S, Nat.Prime p) (ha : ∀ n, ‖a n‖ ≤ A) (hb : ∀ n, ‖b n‖ ≤ B)
    (he : ∀ n ∉ S, a n = b n) :
    diff S a b s = LSeries b s - LSeries a s := by
  rw [← LSeries_sub (bounded_sum hb hs) (bounded_sum ha hs),LSeries]
  have hv (n : ℕ) (hn : n ∉ S) : LSeries.term (b-a) s n = 0 := by
    by_cases hz : n = 0
    · simp [hz]
    rw [LSeries.term_of_ne_zero hz,Pi.sub_apply,he n hn,sub_self,zero_div]
  rw [tsum_eq_sum hv,diff]
  refine sum_congr rfl fun p hp => ?_
  rw [LSeries.term_of_ne_zero (h p hp).ne_zero,Pi.sub_apply,Complex.cpow_neg,div_eq_mul_inv]
lemma Model.change (h : Model a d C q) (hd : d ≤ 1/4)
    (hD : 0 < D₀) (hq : 0 < q) (ha : ∀ n, ‖a n‖ ≤ A) (hb : ∀ n, ‖b n‖ ≤ B)
    (he : ∀ n, n ∉ (D₀*q).primeFactors → a n = b n) :
    Model b d (C+2*(log D₀+1)*(B+A)) q := by
  let S := (D₀*q).primeFactors
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hh => (Nat.mem_primeFactors.mp hh).1
  obtain ⟨F,hf,hv⟩ := h
  have hh : Covered (Complex.exp ∘ diff S a b) d (2*(log D₀+1)*(B+A)) q := by
    intro s hs
    refine ⟨(diff_analytic hp a b _).cexp,?_⟩
    rw [Function.comp_apply,Complex.norm_exp]
    have hu : 0 ≤ B+A := by linarith [ha 1,hb 1,norm_nonneg (a 1),norm_nonneg (b 1)]
    have hz := diff_bound hp (fun p _ => (norm_sub_le _ _).trans (add_le_add (hb p) (ha p)))
      (by linarith [hs.1] : 4/5 < s.re)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (hz.trans ((mul_le_mul_of_nonneg_right
      (count_cost hD hq s.im) hu).trans_eq (by ring)))
  refine ⟨_,hf.mul hh,fun s hs => ?_⟩
  rw [Pi.mul_apply,hv _ hs,Function.comp_apply,change_eq hs hp ha hb he,← Complex.exp_add, add_sub_cancel]
end GLPrime.Line.Series
end
end

-- Series.Quotient
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
variable {e : Bool}
lemma Euler.remove (h : Euler a A) (hd : d ≤ 1/4) :
    Covered (Complex.exp ∘ (-remainder a)) d (budget A) q := by
  refine covered_cexp (budget_nn A) ?_ ?_
  · intro s hs
    exact (h.rem_analytic (by linarith [hs.1] : 3/4 < s.re)).neg
  intro s hs
  rw [Pi.neg_apply,norm_neg]
  exact h.rem_le (by linarith [hs.1])
lemma Euler.any (h : Euler a A) (hd : d ≤ 1/4) :
    Covered (Complex.exp ∘ remainder a) d (budget A) q :=
  covered_cexp (budget_nn A) (fun _ hs => h.rem_analytic (by linarith [hs.1]))
    (fun _ hs => h.rem_le (by linarith [hs.1]))
lemma Euler.bounded (h : Euler a A) : ∀ n, ‖selected a n‖ ≤ A :=
  selected_bound h.pos.le (fun _ hp => h.prime hp)
lemma Euler.single (ha : Euler a A) (h : Saving a 0 d (B*(q+1))) (hB : 0 ≤ B)
    (hd : d ≤ 1/4) : Model (selected a) d (20*B/d+3+budget A) q := by
  refine ⟨_,(h.value_covered hB false).mul (ha.remove hd),fun s hs => ?_⟩
  rw [Pi.mul_apply,value_eq h (fun _ => rfl) hs (ha.converges s hs),factor,
    ha.expansion hs,Function.comp_apply,Pi.neg_apply]
  simp [← Complex.exp_add]
lemma Euler.denom (ha : Euler a A) (hb : Euler b H) (h : Saving a c d (B*(q+1)))
    (hB : 0 ≤ B) (hd : d ≤ 1/4) (he : e = false → c = 0)
    (hg : Covered G⁻¹ d C q) (hk : ∀ s : ℂ, 1 < s.re → G s = factor e s * LSeries b s) :
    Model (selected a - selected b) d (20*B/d+3+C+budget H+budget A) q := by
  refine ⟨_,(((h.value_covered hB e).mul hg).mul (hb.any hd)).mul
    (ha.remove hd),fun s hs => ?_⟩
  simp only [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,Pi.neg_apply,hk s hs,
    value_eq h he hs (ha.converges s hs),ha.expansion hs,hb.expansion hs]
  rw [mul_inv_rev,show ∀ x y z : ℂ, (x*y)*(z*x⁻¹)=y*z*(x*x⁻¹) by intros;ring,
    mul_inv_cancel₀ (factor_ne e hs),mul_one,← Complex.exp_neg,← Complex.exp_add,
    ← Complex.exp_add,← Complex.exp_add,
    LSeries_sub (bounded_sum ha.bounded hs) (bounded_sum hb.bounded hs)]
  congr 1
  ring
end GLPrime.Line.Series
end
end

end Ogp01PrimeMassProof
