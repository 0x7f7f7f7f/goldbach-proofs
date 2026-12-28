import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook030Lindelof
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book031Quartic, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Quartic.Shifted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
open Hybrid GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex MeasureTheory Set
open scoped Interval
variable {x t y u v δ C T : ℝ} {f g : ℝ → ℂ} {i : Ticket} {F : ℂ → ℂ}
def exponent (δ : ℝ) := 2+10*δ
lemma low (hδ : 0 < δ) : 0 < exponent δ := by unfold exponent; positivity
lemma high (hδ : δ ≤ 1/4) : exponent δ ≤ 5 := by unfold exponent; linarith
lemma enlarged (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (M : ℕ) (hT : 0 < T) (v : ℝ) :
    ((M:ℝ)*(1+(T+|v|)))^exponent δ ≤
      (1+|v|)^5 * ((M:ℝ)*(1+T))^exponent δ := by
  have hh : 1+(T+|v|) ≤ (1+|v|)*(1+T) := by nlinarith [abs_nonneg v]
  have he : (M:ℝ)*(1+(T+|v|)) ≤ (1+|v|)*((M:ℝ)*(1+T)) := by
    rw [mul_left_comm (1+|v|)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  refine (Real.rpow_le_rpow (by positivity) he (low hδ).le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+|v|) (high hδ')).trans_eq (by norm_num)
def trace (δ : ℝ) := atTime m.k m.c δ
lemma poly_trace (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hi : i ∈ tickets M) :
    Poly (trace m δ i) :=
  poly_at m (continued m.form m.nonCM hi) hδ hδ'
def volumes (δ : ℝ) (M : ℕ) (T v : ℝ) :=
  Hybrid.energy (tickets M) T v (trace m δ)
lemma volume_le (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (M : ℕ) (T v : ℝ) :
    volumes m δ M T v ≤ average m.k m.c δ M (T+|v|) :=
  sum_le_sum (fun _ hi => shift_le (poly_trace m hδ hδ' hi).cont v T)
lemma blur_energy (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ M → 0 < T →
      ∑ i ∈ tickets M, (∫ t in win T, blur (trace m δ i) t) ≤
        C*((M:ℝ)*(1+T))^exponent δ := by
  obtain ⟨D,hD,hd⟩ := hybrid_mean m.form m.nonCM hδ hδ'
  have hn := integral_nonneg (μ:=volume) (majorant_nonneg 9)
  refine ⟨(∫ v, majorant 9 v)*D+1,by positivity,fun M T hM hT => ?_⟩
  have hp (i : Ticket) (hi : i ∈ tickets M) := poly_trace m hδ hδ' hi
  have h₁ := integral_finsetSum (tickets M) (fun i hi => (hp i hi).blur_right T)
  simp_rw [← Finset.mul_sum] at h₁
  simp only [sum_congr rfl (fun i hi => (hp i hi).blur_swap T),← h₁]
  let X := ((M:ℝ)*(1+T))^exponent δ
  have hx : 0 ≤ X := by dsimp [X];positivity
  have hb (v : ℝ) : majorant 4 v * volumes m δ M T v ≤ majorant 9 v * (D*X) := by
    have hh : volumes m δ M T v ≤ D*((1+|v|)^5*X) :=
      (volume_le m hδ hδ' M T v).trans ((hd M (T+|v|) hM (by positivity)).trans
        (mul_le_mul_of_nonneg_left (enlarged hδ hδ' M hT v) hD.le))
    refine (mul_le_mul_of_nonneg_left hh (majorant_nonneg _ v)).trans_eq ?_
    unfold majorant
    rw [show 9=4+5 by decide,pow_add]
    ring
  refine (integral_mono_of_nonneg (.of_forall fun v =>
    mul_nonneg (majorant_nonneg _ v) (Hybrid.energy_nn _ _ _ _))
    ((majorant_int 9).mul_const (D*X)) (.of_forall hb)).trans ?_
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hx
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Vertical
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
open Hybrid GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex MeasureTheory Set
open scoped Interval
variable {x t y u v δ C T : ℝ} {f g : ℝ → ℂ} {i : Ticket} {F : ℂ → ℂ}
def path (i : Ticket) (z : ℂ) := series m.k m.c i (1/2+z)
def signal (i : Ticket) (x t : ℝ) :=
  sumAt (fun _ => 1) (mark i.2 (A m.k m.c)) x t
lemma signal_int (hi : i ∈ tickets M) (x t : ℝ) :
    signal m i x t = verticalInt (Smoothed.packet (path m i) x t) 1 := by
  have he := continued m.form m.nonCM hi
  have hz := Adjoint.mark_zero i.2 m.k m.c
  have hs := Adjoint.A_sum i.2 m.k m.c m.form (by norm_num : 1 < (3/2:ℂ).re)
  rw [signal,sumAt_eq one_strip hz hs,verticalInt]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [Smoothed.packet,mul_one,path]
  rw [he.main _ (by simp [Smoothed.line])]
lemma slide (hi : i ∈ tickets M) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (x t : ℝ) :
    signal m i x t = verticalInt (Smoothed.packet (path m i) x t) δ := by
  have he := continued m.form m.nonCM hi
  obtain ⟨D,hD,hd⟩ := he.growth δ hδ hδ'
  have hh {z : ℂ} (hz : z.re ∈ uIcc (1:ℝ) δ) : δ ≤ z.re ∧ z.re ≤ 1 := by
    rwa [Set.uIcc_of_ge (by linarith)] at hz
  rw [signal_int m hi]
  apply contour (C:=Real.exp (1+|x|)*(D*(1+|t|)^5)) (k:=5)
  · intro z hz
    obtain ⟨ha,_⟩ := hh hz
    have hf : DifferentiableAt ℂ (path m i) (z+t*I) := by
      have hs : 1/2 < (1/2+(z+t*I)).re := by simp;linarith
      exact (he.analytic _ hs).differentiableAt.comp _ (differentiableAt_const _ |>.add differentiableAt_id)
    have hh := hf.comp z (show DifferentiableAt ℂ (fun z : ℂ => z+t*I) z from differentiableAt_id.add_const _)
    exact (bump_diff x t z).mul hh
  intro z hz
  obtain ⟨ha,hb⟩ := hh hz
  have ht : PolyAt (path m i) D 5 z.re := by
    intro w hw
    have hu := hd (1/2+w) (by simp;linarith) (by simp;linarith)
    simpa [path] using hu
  refine (line_bound hD ht x t rfl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ z.re by linarith),abs_nonneg x]
lemma path_line (i : Ticket) (δ v t : ℝ) :
    path m i (Smoothed.line δ v+t*I) = trace m δ i (t+v) := by
  unfold path trace atTime Smoothed.line
  congr 1
  push_cast
  ring
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Signal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
open Hybrid GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex MeasureTheory Set
open scoped Interval
variable {x t y u v δ C T : ℝ} {f g : ℝ → ℂ} {i : Ticket} {F : ℂ → ℂ}
lemma signal_cont (i : Ticket) (x : ℝ) : Continuous (signal m i x) := by
  have hz := Adjoint.mark_zero i.2 m.k m.c
  have hs := Adjoint.A_sum i.2 m.k m.c m.form (by norm_num : 1 < (3/2:ℂ).re)
  refine continuous_tsum
    (f:=fun n t => mark i.2 (A m.k m.c) n * sample (fun _ => 1) x t n)
    ?_ (sumAt_summable one_strip hz hs x 0).norm ?_
  · intro n
    simp_rw [sample_one]
    exact continuous_const.mul (continuous_const.mul (continuous_const.mul (wave_cont _)))
  intro n t
  simp only [sample_one,norm_mul,wave_norm,le_refl]
def signalCost (δ x : ℝ) := Real.exp (δ^2/2+δ*x)^2 * Hybrid.budget
lemma signalCost_pos (δ x : ℝ) : 0 < signalCost δ x :=
  mul_pos (by positivity) budget_pos
lemma signal_price (hi : i ∈ tickets M) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (x t : ℝ) :
    ‖signal m i x t‖^2 ≤ signalCost δ x * blur (trace m δ i) t := by
  rw [slide m hi hδ hδ' x t,verticalInt,signalCost,mul_assoc]
  refine (poly_trace m hδ hδ' hi).weighted (by positivity) (fun v => ?_)
  rw [Smoothed.packet,path_line,norm_mul,bump_norm,line_re,line_im,← mul_assoc]
  have hh : gauss v ≤ majorant 4 v := le_mul_of_one_le_left
    (gauss_pos _).le (one_le_pow₀ (by simp : 1 ≤ 1+|v|))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (norm_nonneg _)
def signalMass (x T : ℝ) (i : Ticket) := ∫ t in win T, ‖signal m i x t‖^2
theorem smoothed (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T x : ℝ), 1 ≤ M → 0 < T →
      ∑ i ∈ tickets M, signalMass m x T i ≤
        C*Real.exp (2*δ*x)*((M:ℝ)*(1+T))^exponent δ := by
  obtain ⟨D,hD,hd⟩ := blur_energy m hδ hδ'
  have hb := budget_pos
  refine ⟨Real.exp (δ^2/2)^2*Hybrid.budget*D,by positivity,fun M T x hM hT => ?_⟩
  have ha (i) (hi : i ∈ tickets M) :
      signalMass m x T i ≤ signalCost δ x * ∫ t in win T, blur (trace m δ i) t := by
    rw [signalMass,← integral_const_mul]
    exact integral_mono ((signal_cont m i x).norm.pow 2).integrableOn_Icc
      (((poly_trace m hδ hδ' hi).blur_int T).const_mul _) (signal_price m hi hδ hδ' x)
  refine (sum_le_sum ha).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hd M T hM hT) (signalCost_pos δ x).le).trans_eq ?_
  rw [signalCost,Real.exp_add,show 2*δ*x=δ*x+δ*x by ring,Real.exp_add]
  ring
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Lifted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Adjoint (A mark)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m : Datum) {q s d i r : ℕ} (χ : DirichletCharacter ℂ q)
theorem sample_mul {n : ℕ} (hd : 0 < d) (hn : 0 < n) (F : ℂ → ℂ) (x t : ℝ) :
    sample F x t (d*n) = raw d * sample F (x-Real.log d) t n := by
  rw [sample,sample,raw,raw,raw,Nat.cast_mul,
    Real.log_mul (by positivity : (d:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0),
    ← sub_sub,← mul_assoc,← exp_add,ofReal_add]
  rw [show -(↑(Real.log d)+↑(Real.log n):ℂ)/2 = -↑(Real.log d)/2 + -↑(Real.log n)/2 by ring]
theorem lifted_apply (h : q ∣ s) (e : q*r = s) (n : ℕ) :
    changeLevel h χ (n:ZMod s) = if n.Coprime r then χ n else 0 := by
  by_cases hc : n.Coprime s
  · have h₁ : n.Coprime r := Nat.Coprime.of_dvd_right (e ▸ dvd_mul_left r q) hc
    rw [ite_eq_left h₁]
    simpa using changeLevel_eq_cast_of_dvd' χ h hc.isCoprime
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n s).mp hc)]
  split
  next hn =>
    have hn' : ¬n.Coprime q := fun hq => hc (e ▸ hq.mul_right hn)
    rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hn')]
  rfl
def rowSignal (d : ℕ) (x t : ℝ) :=
  ∑' n : ℕ, χ n * coeff m (d*n) * sample (fun _ => 1) x t (d*n)
def dilation (d r : ℕ) (x t : ℝ) (i n : ℕ) :=
  if i ∣ n then
    χ n * remove m d r i * coeff m (n/i) * sample (fun _ => 1) x t (d*n) else 0
def twisted (n : ℕ) := mark χ (A m.k m.c) n
lemma twisted_eq (n : ℕ) : twisted m χ n = χ n * coeff m n := by rw [coeff_eq,twisted,mark,mul_comm]
def waveSum := signal m ⟨q,χ⟩
theorem wave_summable (x t : ℝ) : Summable (fun n => twisted m χ n *
    sample (fun _ => 1) x t n) :=
  sumAt_summable one_strip (Adjoint.mark_zero χ m.k m.c)
    (Adjoint.A_sum χ m.k m.c m.form (by norm_num)) x t
theorem wave_sum (x t : ℝ) : HasSum (fun n => twisted m χ n *
    sample (fun _ => 1) x t n) (waveSum m χ x t) :=
  (wave_summable m χ x t).hasSum
def multiplier (d r i : ℕ) := χ i * remove m d r i * raw (d*i)
theorem dilation_sum (hd : 0 < d) (hi : 0 < i) (r : ℕ) (x t : ℝ) :
    HasSum (dilation m χ d r x t i)
      (multiplier m χ d r i * waveSum m χ (x-Real.log (d*i)) t) := by
  have hin : Function.Injective (fun n => i*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hi he
  apply (hin.hasSum_iff (f := dilation m χ d r x t i) (fun n hn => ?_)).mp
  · apply ((wave_sum m χ (x-Real.log (d*i)) t).mul_left (multiplier m χ d r i)).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [dilation,hn,twisted_eq]
    rw [Function.comp_apply,dilation,ite_eq_left (dvd_mul_right i n),Nat.mul_div_cancel_left _ hi,
      Nat.cast_mul,map_mul,← mul_assoc d i n,sample_mul (Nat.mul_pos hd hi) (Nat.pos_of_ne_zero hn),
      multiplier,twisted_eq,Nat.cast_mul d i]
    ring
  exact ite_eq_right (fun h : i ∣ n => hn (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩))
theorem lifted_decompose (hd : 0 < d) (hr : 0 < r) (h : q ∣ s) (e : q*r=s) (x t : ℝ) :
    rowSignal m (changeLevel h χ) d x t =
    ∑ i ∈ support d r, multiplier m χ d r i * waveSum m χ (x-Real.log (d*i)) t := by
  have hi (i) (hi : i ∈ support d r) :=
    dilation_sum m χ hd (Nat.pos_of_mem_divisors hi) r x t
  have he (n : ℕ) : changeLevel h χ (n:ZMod s) * coeff m (d*n) =
      χ n * subseq m d r n := by
    rw [lifted_apply χ h e,subseq_apply]
    split <;> simp
  rw [rowSignal]
  apply HasSum.tsum_eq
  apply (hasSum_sum (s:=support d r) (fun i h => hi i h)).congr_fun
  intro n
  rw [he,subseq_finite m (Nat.mul_pos hd hr).ne',mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [dilation]
  split <;> ring
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Cost
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
theorem div_price {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, tauD n ≤ C * (n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := GLPrime.Registry.AllLevel.small_tau hε
  refine ⟨C+1,by linarith,fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn,show tauD 0=0 by simp [tauD,Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau]]
    positivity
  exact (h n (Nat.pos_of_ne_zero hn)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
def primitive (q : ℕ) := univ.filter fun χ : DirichletCharacter ℂ q => χ.IsPrimitive
variable {q s d i r : ℕ} {P K α : ℝ}
theorem sum_conductor {R : Type} [AddCommMonoid R] [NeZero s] [NeZero q] (h : q ∣ s)
    (F : DirichletCharacter ℂ s → R) :
    (∑ χ : DirichletCharacter ℂ s with χ.conductor = q, F χ) =
    ∑ χ ∈ primitive q, F (changeLevel h χ) := by
  symm
  refine sum_bij (fun χ _ => changeLevel h χ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,(conductor_changeLevel χ h).trans (mem_filter.mp hχ).2⟩
  · exact fun _ _ _ _ he => changeLevel_injective h he
  intro χ hχ
  obtain ⟨_,rfl⟩ := mem_filter.mp hχ
  exact ⟨χ.primitiveCharacter,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
    χ.changeLevel_primitiveCharacter⟩
structure Price (K α P : ℝ) : Prop where
  large : 1 ≤ K
  one : 1 ≤ P
  weight : ∀ n : ℕ, (n:ℝ) ≤ K^5 → tauD n ≤ P
  power : ∀ y : ℝ, 0 ≤ y → y ≤ K^5 → y^α ≤ P
theorem uniform_price (hα : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → Price K α (C*K^(5*α)) := by
  obtain ⟨C,hC,h⟩ := div_price hα
  refine ⟨C,hC,fun K hK => ?_⟩
  have h₁ : (K^5)^α = K^(5*α) := by
    rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ K)]
    norm_num
  have h₂ : 1 ≤ K^(5*α) := Real.one_le_rpow hK (by positivity)
  refine ⟨hK,one_le_mul_of_one_le_of_one_le hC h₂,fun n hn => (h n).trans ?_,fun y hy h' => ?_⟩
  · exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hn hα.le).trans_eq h₁)
      (by linarith)
  exact ((Real.rpow_le_rpow hy h' hα.le).trans_eq h₁).trans
    (le_mul_of_one_le_left (by linarith) hC)
theorem Price.support_card (h : Price K α P) (he : (d:ℝ)*r ≤ K) :
    ((support d r).card:ℝ) ≤ P := by
  apply h.weight ((d*r)^(2+1))
  rw [Nat.cast_pow,Nat.cast_mul]
  exact (pow_le_pow_left₀ (by positivity) he (2+1)).trans (pow_le_pow_right₀ h.large (by decide))
theorem Price.support_weight (h : Price K α P) (hd : 0 < d) (hr : 0 < r)
    (he : (d:ℝ)*r ≤ K) (hi : i ∈ support d r) :
    tauD (d*i) ≤ P ∧ (d:ℝ)*i ≤ K^4 := by
  have h₁ : (d:ℝ) ≤ K :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ r by exact_mod_cast hr)).trans he
  have h₂ : (i:ℝ) ≤ ((d*r:ℕ):ℝ)^3 := by
    exact_mod_cast Nat.le_of_dvd (pow_pos (Nat.mul_pos hd hr) 3) (Nat.dvd_of_mem_divisors hi)
  rw [Nat.cast_mul] at h₂
  have h₃ := mul_le_mul h₁ (h₂.trans (pow_le_pow_left₀ (by positivity) he 3))
    (Nat.cast_nonneg i) (zero_le_one.trans h.large)
  rw [← pow_succ'] at h₃
  exact ⟨h.weight _ (by rw [Nat.cast_mul]; exact h₃.trans (pow_le_pow_right₀ h.large (by decide))),h₃⟩
theorem norm_raw {n : ℕ} (hn : 0 < n) :
    ‖raw n‖ = (n:ℝ)^(-(1/2):ℝ) := by
  rw [raw,norm_exp,div_ofNat_re,neg_re,ofReal_re,
    Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  congr 1
  ring
theorem multiplier_bound (m : Datum) (χ : DirichletCharacter ℂ q) (hd : 0 < d) (hi : 0 < i)
    (ht : tauD (d*i) ≤ P) :
    ‖multiplier m χ d r i‖^2 ≤ P^10 / (d*i:ℝ) := by
  rw [multiplier,norm_mul,norm_mul,norm_raw (Nat.mul_pos hd hi),mul_pow,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) (d*i)),
    show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,Nat.cast_mul,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := (mul_le_of_le_one_left (norm_nonneg (remove m d r i))
    (χ.norm_le_one i)).trans ((remove_bound m d r i).trans (pow_le_pow_left₀ (tauD_nn _) ht _))
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (pow_mul P 5 2).symm
end GLPrime.Eisen.Quartic
end
end

-- Rise.Core
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Rise
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {R T Y X B C x t u v a ε δ : ℝ} {b c d i l j r s q : ℕ}
structure Rig where
  form : Datum
  B : ℕ
  pos : 0 < B
  large : 16 ∣ B
  level : form.L^2 ∣ B
  β : DirichletCharacter ℂ B
  prim : β.IsPrimitive
instance (Ξ : Rig) : NeZero Ξ.B := ⟨Ξ.pos.ne'⟩
variable (Ξ : Rig)
def term (n : ℕ) := Ξ.β n * coeff Ξ.form n
def basic (n : ℕ) := term Ξ n * raw n
lemma term_zero : term Ξ 0 = 0 := by simp [term]
lemma basic_zero : basic Ξ 0 = 0 := by simp [basic,term_zero]
lemma cube (hp : p.Prime) (hd : ¬p ∣ Ξ.form.L) :
    coeff Ξ.form (p^3) = coeff Ξ.form p ^ 3 - 2 * coeff Ξ.form p ^ 2 + 1 := by
  let f := Ξ.form
  rw [coeff_eq,Periodic.A_recur _ _ f.form hp 0,Periodic.A_two _ _ f.form hp,pow_zero,
    Periodic.A_one _ _ f.form,pow_one,Periodic.A_prime _ _ f.form hp,Periodic.a₂,Periodic.a₃,
    if_neg hd,if_neg hd]
  ring
lemma at_large (hp : p.Prime) (hl : Ξ.B < p) (i : ℕ) :
    ‖term Ξ (p^i)‖ = ‖coeff Ξ.form (p^i)‖ := by
  have hu := (ZMod.isUnit_iff_coprime (p^i) Ξ.B).mpr
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Ξ.pos hl)).pow_left _)
  rw [term,norm_mul,show ‖Ξ.β (p^i:ℕ)‖ = 1 from Ξ.β.unit_norm_eq_one hu.unit,one_mul]
lemma fails_zero : ¬ Tendsto (term Ξ) atTop (𝓝 (0:ℂ)) := by
  intro ht
  choose p hp hp' using Nat.exists_infinite_primes
  have hx : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have hy : Tendsto (fun n => p n ^ 3) atTop atTop :=
    tendsto_atTop_mono (fun n => le_self_pow₀ (hp' n).one_le (by decide : 3 ≠ 0)) hx
  have hu : Tendsto (fun n => coeff Ξ.form (p n)) atTop (𝓝 (0:ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (ht.comp hx)).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop Ξ.B)] with n hn
    simpa using at_large Ξ (hp' n) hn 1
  have hv : Tendsto (fun n => coeff Ξ.form (p n ^ 3)) atTop (𝓝 (0:ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (ht.comp hy)).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop Ξ.B)] with n hn
    exact at_large Ξ (hp' n) hn 3
  have hw := ((hu.pow 3).sub (tendsto_const_nhds (x:=(2:ℂ)) |>.mul (hu.pow 2))).add
    (tendsto_const_nhds (x:=(1:ℂ)))
  have he : Tendsto (fun n => coeff Ξ.form (p n ^ 3)) atTop (𝓝 (1:ℂ)) := by
    simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,
      sub_zero,zero_add] at hw
    refine hw.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop Ξ.form.L)] with n hn
    exact (cube Ξ (hp' n) (Nat.not_dvd_of_pos_of_lt Ξ.form.form.level hn)).symm
  exact zero_ne_one (tendsto_nhds_unique hv he)
end GLPrime.Eisen.Quartic.Rise
end
end

-- Rise.Mass
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology
noncomputable section
variable (Ξ : Rig)
def sqMass (n : ℕ) : ℝ := ‖basic Ξ n‖^2
def paid (δ : ℝ) (n : ℕ) := (n:ℝ)^δ * sqMass Ξ n
def Sparse (δ : ℝ) := Summable (paid Ξ δ)
theorem sqMass_nn (n : ℕ) : 0 ≤ sqMass Ξ n := sq_nonneg _
theorem paid_nn (δ : ℝ) (n : ℕ) : 0 ≤ paid Ξ δ n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sqMass_nn Ξ _)
theorem sqMass_zero : sqMass Ξ 0 = 0 := by simp [sqMass,basic_zero]
theorem paid_zero (δ : ℝ) : paid Ξ δ 0 = 0 := by rw [paid,sqMass_zero,mul_zero]
theorem paid_one (n : ℕ) : paid Ξ 1 n = ‖term Ξ n‖^2 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [paid_zero,term_zero]
  have hp : 0 < (n:ℝ) := by positivity
  rw [paid,sqMass,basic,norm_mul,mul_pow,norm_raw hn,← Real.rpow_mul_natCast hp.le]
  push_cast
  rw [show -(1/2:ℝ)*2 = -1 by norm_num,Real.rpow_neg hp.le,Real.rpow_one,mul_left_comm,
    mul_inv_cancel₀ hp.ne',mul_one]
variable {Ξ : Rig}
theorem Sparse.mono {a b : ℝ} (h : Sparse Ξ b) (hab : a ≤ b) : Sparse Ξ a := by
  apply Summable.of_nonneg_of_le (paid_nn Ξ _) _ h
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [paid_zero,le_refl]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab) (sqMass_nn Ξ _)
theorem not_sparse_one (Ξ : Rig) : ¬ Sparse Ξ 1 := by
  intro h
  have hu := (show Summable (paid Ξ 1) from h).tendsto_atTop_zero.sqrt
  simp only [paid_one,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hu
  have hv : Tendsto (term Ξ) atTop (𝓝 (0:ℂ)) := tendsto_zero_iff_norm_tendsto_zero.mpr hu
  exact fails_zero Ξ hv
theorem propagation (h : ∀ δ, 0 < δ → δ ≤ 1 → Sparse Ξ δ → Sparse Ξ ((5/4)*δ)) :
    ∀ δ, 0 < δ → ¬ Sparse Ξ δ := by
  intro δ hδ hs
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 5/4)
  have hh (j : ℕ) : Sparse Ξ ((5/4)^j*δ) := by
    induction j with
    | zero => simpa using hs
    | succ k ih =>
      rcases le_total ((5/4)^k * δ) 1 with ht|ht
      · rw [pow_succ',mul_assoc]
        exact h _ (by positivity) ht ih
      exact (not_sparse_one Ξ (ih.mono ht)).elim
  exact not_sparse_one Ξ ((hh N).mono ((div_lt_iff₀ hδ).mp hN).le)
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Gain
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Filter Finset
open scoped Topology
noncomputable section
def within (x d : ℝ) (n : ℕ) := 0 < n ∧ x ≤ Real.log n ∧ Real.log n ≤ x+d
def Gain (Ξ : Rig) (a : ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℕ,
    (∀ n ∈ s, within x d n) → ∑ n ∈ s, sqMass Ξ n ≤ C * Real.exp (-a*x)
def index (d : ℝ) (n : ℕ) := ⌊Real.log n / d⌋₊
def block (d : ℝ) (k : ℕ) :=
  (Icc 1 ⌊Real.exp (k*d+d)⌋₊).filter (fun n => index d n = k)
variable {a b d : ℝ} {n k : ℕ}
theorem index_mem (hd : 0 < d) (hn : 0 < n) :
    within (index d n * d) d n := by
  have he := Nat.floor_le (div_nonneg (Real.log_natCast_nonneg n) hd.le)
  have ht := Nat.lt_floor_add_one (Real.log n / d)
  rw [le_div_iff₀ hd] at he
  rw [div_lt_iff₀ hd,add_mul,one_mul] at ht
  exact ⟨hn,he,ht.le⟩
theorem block_mem (hd : 0 < d) : n ∈ block d k ↔ 0 < n ∧ index d n = k := by
  rw [block,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hn,he⟩ => ⟨⟨hn,?_⟩,he⟩⟩
  rw [Nat.le_floor_iff (Real.exp_pos _).le,← he,← Real.log_le_iff_le_exp (by positivity)]
  exact (index_mem hd hn).2.2
theorem block_within (hd : 0 < d) (hn : n ∈ block d k) : within (k*d) d n := by
  obtain ⟨hp,he⟩ := (block_mem hd).mp hn
  rw [← he]
  exact index_mem hd hp
variable {Ξ : Rig}
theorem block_series (hd : 0 < d) (b : ℝ)
    (h : Summable (fun k => ∑ n ∈ block d k, paid Ξ b n)) : Sparse Ξ b := by
  let F : ℕ × ℕ → ℝ := fun z => if z.2 ∈ block d z.1 then paid Ξ b z.2 else 0
  have he : Summable F := by
    apply (summable_prod_of_nonneg (fun z => by unfold F; split; exact paid_nn Ξ _ _; exact le_rfl)).mpr
    constructor
    · intro j
      exact summable_of_ne_finset_zero (s:=block d j) (fun _ hn => ite_eq_right hn)
    apply h.congr
    intro j
    rw [tsum_eq_sum (s:=block d j) (fun _ hn => ite_eq_right hn)]
    exact sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)
  apply he.prod_symm.prod.congr
  intro n
  change (∑' k, F (k,n)) = paid Ξ b n
  rw [tsum_eq_single (index d n)]
  · rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [F,paid_zero]
    exact ite_eq_left ((block_mem hd).mpr ⟨hn,rfl⟩)
  intro j hj
  exact ite_eq_right (fun h' => hj ((block_mem hd).mp h').2.symm)
theorem Gain.sparse (h : Gain Ξ a) (hb : 0 ≤ b) (hba : b < a) : Sparse Ξ b := by
  obtain ⟨d,C,hd,hC,hx⟩ := h
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hd
  let r := Real.exp ((b-a)*d)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hba) hd)
  apply block_series hd
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (C*Real.exp (b*d)))
  filter_upwards [ht.eventually hx] with j hj
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => paid_nn Ξ _ _))]
  apply le_trans (b := Real.exp (b*(j*d+d)) * ∑ n ∈ block d j, sqMass Ξ n)
  · rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hp,_,he⟩ := block_within hd hn
    rw [paid,Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),mul_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left he hb)) (sqMass_nn Ξ _)
  apply (mul_le_mul_of_nonneg_left (hj _ (fun _ hn => block_within hd hn)) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_nat_mul,mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  ring_nf
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Sieve
section
namespace GLPrime.Eisen.Quartic.Sieve
open Finset
noncomputable section
def level (f : ℕ → ℂ) (n q : ℕ) :=
  ∑ χ ∈ primitive q, ‖∑ k ∈ range n, χ k * f k‖^2
theorem finite_sieve (f : ℕ → ℂ) (n Y : ℕ) (_hY : 0 < Y) :
    (∑ d ∈ Icc 1 Y, level f n d) ≤ ((n:ℝ)+(Y:ℝ)^2)*(∑ k ∈ range n, ‖f k‖^2) := by
  have hc := Conjectures.Goldbach.SharpMultiplicativeLargeSieve 0 n Y f
  rw [Nat.zero_add,Nat.Ico_zero_eq_range] at hc
  refine le_trans (sum_le_sum fun q hq => ?_) hc
  have hp := (mem_Icc.mp hq).1
  have ht : 1 ≤ (q:ℝ)/q.totient := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr hp : (0:ℝ) < q.totient)]
    exact_mod_cast Nat.totient_le q
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) ht)
  unfold level
  exact sum_congr rfl fun χ _ => congrArg (fun a : ℂ => ‖a‖^2)
    (sum_congr rfl fun _ _ => mul_comm _ _)
def energy (q : ℕ) (f : ℕ → ℂ) :=
  if h : q = 0 then 0 else
    let _ : NeZero q := ⟨h⟩
    ∑ χ ∈ primitive q, ‖spectrum q χ f‖^2
theorem energy_nn (q : ℕ) (f : ℕ → ℂ) : 0 ≤ energy q f := by
  rw [energy]; split
  · exact le_rfl
  exact sum_nonneg (fun _ _ => sq_nonneg _)
theorem energy_eq (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    energy q f = ∑ χ ∈ primitive q, ‖spectrum q χ f‖^2 := by rw [energy,dite_eq_right (NeZero.ne q)]
theorem prim_card (q : ℕ) [NeZero q] : (primitive q).card ≤ q := by
  apply (card_le_univ _).trans
  rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le q
variable {f : ℕ → ℂ} {N : ℕ} {B : ℝ}
theorem energy_err (q : ℕ) [NeZero q] (hf : Summable f)
    (ht : ∑' n : ℕ, ‖f (n+N)‖ ≤ B) :
    energy q f ≤ 2 * level f N q + 2 * q * B^2 := by
  have ha (χ : DirichletCharacter ℂ q) : ‖spectrum q χ f‖ ≤
      ‖∑ n ∈ range N, χ n * f n‖ + B := by
    have hs := marked_sum χ hf
    rw [spectrum,← hs.sum_add_tsum_nat_add N]
    apply (norm_add_le _ _).trans
    refine add_le_add le_rfl ((norm_tsum_le_tsum_norm
      ((summable_nat_add_iff N).mpr hs).norm).trans ?_)
    apply le_trans _ ht
    apply ((summable_nat_add_iff N).mpr hs).norm.tsum_le_tsum _
      ((summable_nat_add_iff N).mpr hf.norm)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [energy_eq]
  apply le_trans (b := ∑ χ ∈ primitive q, (2 * ‖∑ n ∈ range N, χ n * f n‖^2 + 2 * B^2))
  · apply sum_le_sum
    intro χ _
    apply (pow_le_pow_left₀ (norm_nonneg _) (ha χ) 2).trans
    nlinarith [sq_nonneg (‖∑ n ∈ range N, χ n * f n‖-B)]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (le_refl _) (by norm_num))
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (prim_card q)) (by norm_num)) (sq_nonneg _)
theorem energy_sum (Y : ℕ) (hY : 0 < Y) (hf : Summable f)
    (ht : ∑' n : ℕ, ‖f (n+N)‖ ≤ B) :
    ∑ q ∈ Icc 1 Y, energy q f ≤ 2 * ((N:ℝ)+Y^2) * (∑ n ∈ range N, ‖f n‖^2) +
      2 * (Y:ℝ)^2 * B^2 := by
  have he (q) (hq : q ∈ Icc 1 Y) : energy q f ≤ 2 * level f N q + 2 * Y * B^2 := by
    have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    apply (energy_err q hf ht).trans
    gcongr
    exact (mem_Icc.mp hq).2
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (finite_sieve f N Y hY) (by norm_num)
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.Sieve
end

-- Rise.Primes
section
namespace GLPrime.Eisen.Quartic.Rise
open Finset Filter Chebyshev
open scoped Topology
noncomputable section
def levels (r d : ℝ) := Nat.primesLE ⌊Real.exp r⌋₊ \ Nat.primesLE ⌊Real.exp (r-d)⌋₊
variable {r d : ℝ} {q : ℕ}
theorem levels_prop (hq : q ∈ levels r d) :
    q.Prime ∧ r-d < Real.log q ∧ Real.log q ≤ r := by
  rw [levels,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE] at hq
  obtain ⟨⟨hl,hp⟩,hu⟩ := hq
  have hn : (0:ℝ) < q := by exact_mod_cast hp.pos
  rw [Real.lt_log_iff_exp_lt hn, Real.log_le_iff_le_exp hn,← Nat.le_floor_iff (Real.exp_pos _).le]
  exact ⟨hp,Nat.lt_of_floor_lt (lt_of_not_ge (fun he => hu ⟨he,hp⟩)),hl⟩
theorem levels_sub (r d : ℝ) : levels r d ⊆ Icc 1 ⌊Real.exp r⌋₊ := by
  intro q hq
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
  exact mem_Icc.mpr ⟨hp.one_le,hle⟩
theorem levels_card (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, c * Real.exp r ≤ ((levels r d).card:ℝ)*r := by
  have ht := tendsto_theta_div_atTop.comp Real.tendsto_exp_atTop
  have hu := (tendsto_theta_div_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-d) tendsto_id))).mul_const (Real.exp (-d))
  have hc : 0 < 1 - 1*Real.exp (-d) := by rw [one_mul,sub_pos,Real.exp_lt_one_iff]; linarith
  refine ⟨(1-1*Real.exp (-d))/2,by positivity,?_⟩
  filter_upwards [(ht.sub hu).eventually (lt_mem_nhds (half_lt_self hc))] with r hr
  change _ < theta (Real.exp r) / Real.exp r -
    theta (Real.exp (r-d)) / Real.exp (r-d) * Real.exp (-d) at hr
  have he : theta (Real.exp (r-d)) / Real.exp (r-d) * Real.exp (-d) =
      theta (Real.exp (r-d)) / Real.exp r := by
    rw [sub_eq_add_neg, Real.exp_add]; field_simp
  rw [he,← sub_div,lt_div_iff₀ (Real.exp_pos _)] at hr
  apply hr.le.trans
  have hsub := Nat.primesLE_mono (Nat.floor_mono
    (Real.exp_le_exp.mpr (sub_le_self r hd.le)))
  rw [theta_eq_theta_coe_floor, theta_eq_theta_coe_floor (Real.exp (r-d)),
    theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hsub]
  simpa [levels,nsmul_eq_mul] using sum_le_card_nsmul (levels r d)
    (fun q => Real.log q) r (fun _ hh => (levels_prop hh).2.2)
theorem levels_lower (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      c * Real.exp ((1-ε)*r) ≤ ((levels r d).card:ℝ) := by
  obtain ⟨c,hc,ht⟩ := levels_card hd
  refine ⟨ε*c,by positivity,?_⟩
  filter_upwards [ht] with r hr
  apply le_of_mul_le_mul_right _ (Real.exp_pos (ε*r))
  rw [mul_assoc,← Real.exp_add,show (1-ε)*r+ε*r = r by ring,mul_assoc]
  apply (mul_le_mul_of_nonneg_left hr he.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε*r)]) (Nat.cast_nonneg _)
end
end GLPrime.Eisen.Quartic.Rise
end

-- Quartic.Cross
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
theorem totient_weight (q : ℕ) (hq : 0 < q) :
    (q:ℝ) ≤ tauD q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    conv_lhs => rw [← Nat.sum_totient q]
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    exact Nat.le_of_dvd (Nat.totient_pos.mpr hq)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
  unfold tauD Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau
  exact_mod_cast h
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Classes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {q d : ℕ} {f g : ℕ → ℂ}
def part (q d : ℕ) (f g : ℕ → ℂ) (p : ℕ × ℕ) :=
  if p.1.gcd q = d ∧ p.1 ≡ p.2 [MOD q] then product f g p else 0
theorem part_sum (q d : ℕ) (hf : Summable f) (hg : Summable g) : Summable (part q d f g) := by
  apply Summable.of_norm_bounded (product_sum hf hg).norm
  intro p
  rw [part]
  split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _
def double (d : ℕ) (p : ℕ × ℕ) := (d*p.1,d*p.2)
theorem double_inj (hd : 0 < d) : Function.Injective (double d) := by
  intro a b h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
    (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))
theorem reduced_part (hd : 0 < d) (h : d ∣ q) :
    (∑' p, part q d f g p) = reduced (q/d) (times d f) (times d g) := by
  have hs : Function.support (part q d f g) ⊆ Set.range (double d) := by
    intro p hp
    have hc : p.1.gcd q = d ∧ p.1 ≡ p.2 [MOD q] := by
      by_contra hn
      exact hp (ite_eq_right hn)
    have h₁ : d ∣ p.1 := hc.1 ▸ Nat.gcd_dvd_left _ _
    have h₂ : d ∣ p.2 := (hc.2.gcd_eq.symm.trans hc.1) ▸ Nat.gcd_dvd_left _ _
    exact ⟨(p.1/d,p.2/d),Prod.ext (Nat.mul_div_cancel' h₁) (Nat.mul_div_cancel' h₂)⟩
  rw [← (double_inj hd).tsum_eq hs,reduced]
  apply tsum_congr
  intro p
  have hh : (d*p.1).gcd q = d ↔ p.1.Coprime (q/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' h,Nat.gcd_mul_left]
    change d * _ = d ↔ _ = 1
    exact ⟨fun e => Nat.eq_of_mul_eq_mul_left hd (e.trans (mul_one d).symm),
      fun e => by rw [e,mul_one]⟩
  have he : d*p.1 ≡ d*p.2 [MOD q] ↔ p.1 ≡ p.2 [MOD q/d] := by
    conv_lhs => rw [← Nat.mul_div_cancel' h]
    exact ⟨Nat.ModEq.mul_left_cancel' hd.ne',Nat.ModEq.mul_left' d⟩
  simp only [part,double,hh,he,product,times]
theorem corr_split (hq : 0 < q) (hf : Summable f) (hg : Summable g) :
    corr q f g = ∑ d ∈ q.divisors, reduced (q/d) (times d f) (times d g) := by
  calc
    _ = ∑ d ∈ q.divisors, ∑' p, part q d f g p := by
      rw [← Summable.tsum_finsetSum (f := fun d => part q d f g) (fun d _ => part_sum q d hf hg),corr]
      apply tsum_congr
      intro p
      have h : p.1.gcd q ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩
      rw [sum_eq_single_of_mem _ h (fun d _ hd => show part q d f g p = 0 by
        rw [part]; exact ite_eq_right (fun he => hd he.1.symm))]
      simp only [part,true_and]
    _ = _ := sum_congr rfl (fun d hd =>
      reduced_part (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd))
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Cosets
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
def restrict (q a : ℕ) (f : ℕ → ℂ) (n : ℕ) := if n % q = a then f n else 0
def residue (q a : ℕ) (f : ℕ → ℂ) := ∑' n, restrict q a f n
variable {q a : ℕ} {f : ℕ → ℂ}
theorem restrict_bound (q a : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    ‖restrict q a f n‖ ≤ ‖f n‖ := by
  rw [restrict]; split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _
theorem restrict_sum (q a : ℕ) (hf : Summable f) : Summable (restrict q a f) :=
  Summable.of_norm_bounded hf.norm (restrict_bound _ _ _)
theorem diagonal (hq : 0 < q) (hf : Summable f) :
    corr q f f = ↑(∑ a ∈ range q, ‖residue q a f‖^2) := by
  have hs (a : ℕ) : (↑(‖residue q a f‖^2):ℂ) =
      ∑' p, product (restrict q a f) (restrict q a f) p := by
    rw [ofReal_pow,← conj_mul',product_tsum (restrict_sum _ _ hf) (restrict_sum _ _ hf)]
    rfl
  rw [ofReal_sum]
  simp_rw [hs]
  rw [← Summable.tsum_finsetSum (f:=fun a => product (restrict q a f) (restrict q a f))
    (fun _ _ => product_sum (restrict_sum _ _ hf) (restrict_sum _ _ hf)),corr]
  apply tsum_congr
  intro p
  rw [sum_eq_single_of_mem (p.1 % q) (mem_range.mpr (Nat.mod_lt _ hq))]
  · by_cases h : p.1 ≡ p.2 [MOD q]
    · simp [product,restrict,h,show p.2 % q = p.1 % q from h.symm]
    simp [product,restrict,h,show p.2 % q ≠ p.1 % q from Ne.symm h]
  intro b _ hb
  simp [product,restrict,Ne.symm hb]
def squares (q : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ a ∈ Finset.range q, ‖residue q a f‖^2
lemma squares_nn (q : ℕ) (f : ℕ → ℂ) : 0 ≤ squares q f :=
  sum_nonneg fun _ _ => sq_nonneg _
lemma reduced_square [NeZero q] (hf : Summable f) :
    (reduced q f f).re =
      (∑ χ : DirichletCharacter ℂ q, ‖spectrum q χ f‖^2) / (q.totient:ℝ) := by
  rw [reduced_eq hf hf]
  have he (χ : DirichletCharacter ℂ q) :
      conj (spectrum q χ f)*spectrum q χ f = ↑(‖spectrum q χ f‖^2) := by
    rw [ofReal_pow,conj_mul']
  simp_rw [he]
  rw [← ofReal_sum,← ofReal_natCast,← ofReal_div,ofReal_re]
lemma squares_eq (hq : 0 < q) (hf : Summable f) :
    squares q f = ∑ d ∈ q.divisors,
      (∑ χ : DirichletCharacter ℂ (q/d), ‖spectrum (q/d) χ (times d f)‖^2) /
        ((q/d).totient:ℝ) := by
  have he : squares q f = (corr q f f).re := by rw [diagonal hq hf,ofReal_re]; rfl
  rw [he,corr_split hq hf hf,Complex.re_sum]
  refine sum_congr rfl fun d hd => ?_
  let _ : NeZero (q/d) := ⟨(Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)).ne'⟩
  exact reduced_square (times_sum (Nat.pos_of_mem_divisors hd) hf)
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
def direct (x t : ℝ) (n : ℕ) :=
  coeff m n * sample (fun _ => 1) x t n
lemma direct_sum (x t : ℝ) : Summable (direct m x t) := by
  have hs : LSeriesSummable (coeff m) (3/2) := by
    rw [coeff_eq]
    exact Adjoint.A_plain_sum _ _ m.form (by norm_num)
  exact sumAt_summable one_strip ArithmeticFunction.map_zero hs x t
lemma times_direct (χ : DirichletCharacter ℂ s) (d : ℕ) (x t : ℝ) :
    spectrum s χ (times d (direct m x t)) = rowSignal m χ d x t := by
  simp only [spectrum,times,direct,rowSignal,mul_assoc]
lemma row_cont (χ : DirichletCharacter ℂ s) (hd : 0 < d) (x : ℝ) :
    Continuous (rowSignal m χ d x) := by
  have hs := marked_sum χ (times_sum hd (direct_sum m x 0))
  change Continuous (fun t => rowSignal m χ d x t)
  simp_rw [← times_direct]
  refine continuous_tsum (f:=fun (n : ℕ) t => χ n * times d (direct m x t) n)
    ?_ hs.norm ?_
  · intro n
    simp_rw [times,direct,sample_one]
    exact continuous_const.mul (continuous_const.mul
      (continuous_const.mul (continuous_const.mul (wave_cont _))))
  intro n t
  simp only [times,direct,sample_one,norm_mul,wave_norm,le_refl]
def level (d s : ℕ) (x t : ℝ) :=
  (∑ χ : DirichletCharacter ℂ s, ‖rowSignal m χ d x t‖^2)/(s.totient:ℝ)
lemma level_cont (hd : 0 < d) (s : ℕ) (x : ℝ) : Continuous (level m d s x) := by
  unfold level
  exact (continuous_finsetSum _ fun χ _ => (row_cont m χ hd x).norm.pow 2).div_const _
lemma squares_level (hq : 0 < q) (x t : ℝ) :
    squares q (direct m x t) = ∑ d ∈ q.divisors, level m d (q/d) x t := by
  simp only [squares_eq hq (direct_sum m x t),times_direct,level]
lemma squares_cont (hq : 0 < q) (x : ℝ) :
    Continuous (fun t => squares q (direct m x t)) := by
  simp_rw [squares_level m hq]
  exact continuous_finsetSum _ fun d hd => level_cont m (Nat.pos_of_mem_divisors hd) _ _
def rowMass (d : ℕ) (x T : ℝ) (i : Ticket) := ∫ t in win T, ‖rowSignal m i.2 d x t‖^2
def levelMass (d s : ℕ) (x T : ℝ) :=
  (∑ χ : DirichletCharacter ℂ s, rowMass m d x T ⟨s,χ⟩)/(s.totient:ℝ)
def squareMass (q : ℕ) (x T : ℝ) :=
  ∫ t in win T, squares q (direct m x t)
lemma squareMass_eq (hq : 0 < q) (x T : ℝ) :
    squareMass m q x T = ∑ d ∈ q.divisors, levelMass m d (q/d) x T := by
  unfold squareMass
  simp_rw [squares_level m hq]
  rw [integral_finsetSum q.divisors (μ:=volume.restrict (win T))
    (f:=fun d => level m d (q/d) x)
    (fun d hd => (level_cont m (Nat.pos_of_mem_divisors hd) _ _).integrableOn_Icc)]
  refine sum_congr rfl fun d hd => ?_
  rw [levelMass]
  unfold level
  rw [integral_div,integral_finsetSum (univ : Finset (DirichletCharacter ℂ (q/d)))
    (μ:=volume.restrict (win T)) (f:=fun χ t => ‖rowSignal m χ d x t‖^2)
    (fun χ _ => by
      change IntegrableOn (fun t => ‖rowSignal m χ d x t‖^2) (Set.Icc (-T) T)
      exact ((row_cont m χ (Nat.pos_of_mem_divisors hd) x).norm.pow 2).integrableOn_Icc)]
  rfl
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Harmonic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
lemma half_rpow (M : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    (↑(M/2:ℕ):ℝ)^b ≤ (1/2)*(M:ℝ)^b := by
  have h : (↑(M/2:ℕ):ℝ) ≤ 1/2*(M:ℝ) := by
    rw [one_div,le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show 2*(M/2) ≤ M by omega)
  refine (Real.rpow_le_rpow (by positivity) h (by linarith : 0 ≤ b)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num) hb).trans_eq
    (Real.rpow_one _)
lemma weighted_sum {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {b : ℝ} (hb : 1 ≤ b)
    (hC : 0 ≤ C) (h : ∀ M : ℕ, 1 ≤ M → ∑ q ∈ Icc 1 M, f q ≤ C*(M:ℝ)^b*M) (M : ℕ) :
    ∑ q ∈ Icc 1 M, f q/q ≤ 4*C*(M:ℝ)^b := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM : M = 0
    · rw [hM,Icc_eq_empty_of_lt (by decide),sum_empty]
      positivity
    have hp : (0:ℝ) < M := by positivity
    have ht := ih (M/2) (by omega)
    have h₁ : ∑ q ∈ (Icc 1 M).filter (fun q => q ≤ M/2), f q/q ≤ 2*C*(M:ℝ)^b := by
      rw [show (Icc 1 M).filter (fun q => q ≤ M/2) = Icc 1 (M/2) by
        ext; simp only [mem_filter,mem_Icc]; omega]
      exact ht.trans ((mul_le_mul_of_nonneg_left (half_rpow M hb)
        (by positivity : 0 ≤ 4*C)).trans_eq (by ring))
    rw [← sum_filter_add_sum_filter_not _ (fun q => q ≤ M/2)]
    have h₂ : ∑ q ∈ (Icc 1 M).filter (fun q => ¬q ≤ M/2), f q/q ≤
        (∑ q ∈ Icc 1 M, f q)*(2/M) := by
      rw [sum_mul]
      refine (sum_le_sum (g:=fun q => f q*(2/M:ℝ)) (fun q hq => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun q _ _ => mul_nonneg (hf q) (by positivity)))
      have hh := (mem_filter.mp hq).2
      have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hq' hp).mpr ?_) (hf q)
      rw [one_mul]
      exact_mod_cast (show M ≤ 2*q by omega)
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (h M (by omega)) (by positivity))
    refine (add_le_add h₁ h₃).trans_eq ?_
    field_simp
    ring
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
def primeMass (x T : ℝ) (q : ℕ) :=
  ∑ χ ∈ primitive q, signalMass m x T ⟨q,χ⟩
lemma primeMass_nn (x T : ℝ) (q : ℕ) : 0 ≤ primeMass m x T q :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
def growthRate (δ : ℝ) := 1+10*δ
def ByConductor (δ C : ℝ) : Prop :=
  ∀ M : ℕ, ∀ T x : ℝ, 0 < T →
    ∑ q ∈ Icc 1 M, primeMass m x T q/q ≤
      C*Real.exp (2*δ*x)*(1+T)^exponent δ*(M:ℝ)^growthRate δ
theorem by_conductor (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ByConductor m δ C := by
  obtain ⟨D,hD,h⟩ := smoothed m hδ hδ'
  have hb : 1 ≤ growthRate δ := by unfold growthRate;linarith
  refine ⟨4*D,by positivity,fun M T x hT => ?_⟩
  let E := D*Real.exp (2*δ*x)*(1+T)^exponent δ
  have hh (M : ℕ) (hM : 1 ≤ M) :
      ∑ q ∈ Icc 1 M, primeMass m x T q ≤ E*(M:ℝ)^growthRate δ*M := by
    have hu := h M T x hM hT
    rw [Hybrid.tickets,Finset.sum_sigma,
      Real.mul_rpow (by positivity : (0:ℝ) ≤ M) (by positivity)] at hu
    refine hu.trans_eq ?_
    have he : (M:ℝ)^exponent δ = (M:ℝ)^growthRate δ * M := by
      rw [show exponent δ = growthRate δ + 1 by unfold exponent growthRate;ring,
        Real.rpow_add (by exact_mod_cast hM : (0:ℝ) < M),Real.rpow_one]
    rw [he];unfold E;ring
  exact (weighted_sum (primeMass_nn m x T) hb (by unfold E;positivity) hh M).trans_eq
    (by unfold E;ring)
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
lemma grid (J : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ j ∈ Icc 1 J, ∑ d ∈ j.divisors, F d (j/d) =
      ∑ d ∈ Icc 1 J, ∑ s ∈ Icc 1 (J/d), F d s := by
  have h₀ (k : ℕ) : Icc 1 k = Ioc 0 k := by ext; simp;omega
  have he := OGP.Gain.conv_grid (H:=J) le_rfl (fun d s => (F d s:ℂ))
  simp_rw [h₀]
  have h₁ (j : ℕ) := Nat.sum_divisorsAntidiagonal (fun d s => (F d s:ℂ)) (n:=j)
  have h₂ (d : ℕ) (hd : d ∈ Ioc 0 J) :=
    GLPrime.Law.Mean.nested J (mem_Ioc.mp hd).1 (fun s => (F d s:ℂ))
  rw [sum_congr rfl h₂] at he
  simp_rw [h₁] at he
  simpa only [Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re he
def induced (r : ℕ) (χ : DirichletCharacter ℂ q) :=
  changeLevel (Nat.dvd_mul_left q r) χ
def fiber (d r q : ℕ) (x T : ℝ) :=
  (∑ χ ∈ primitive q, rowMass m d x T ⟨r*q,induced r χ⟩)/((r*q).totient:ℝ)
lemma levelMass_eq (hs : 0 < s) (d : ℕ) (x T : ℝ) :
    levelMass m d s x T = ∑ r ∈ s.divisors, fiber m d r (s/r) x T := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let F := fun χ : DirichletCharacter ℂ s => rowMass m d x T ⟨s,χ⟩
  have ht : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ s)), χ.conductor ∈ s.divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hs.ne'⟩
  have he : ∑ χ, F χ =
      ∑ q ∈ s.divisors, ∑ χ : DirichletCharacter ℂ s with χ.conductor = q, F χ :=
    (sum_fiberwise_of_maps_to ht F).symm
  rw [levelMass,he,Finset.sum_div]
  have h₁ := Nat.sum_divisorsAntidiagonal' (n:=s) (fun r q => fiber m d r q x T)
  rw [← Nat.sum_divisorsAntidiagonal (fun r q => fiber m d r q x T),h₁]
  refine sum_congr rfl fun q hq => ?_
  let _ : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  have hd := Nat.dvd_of_mem_divisors hq
  rw [sum_conductor hd]
  have hh (r : ℕ) (hr : r*q = s) :
      (∑ χ ∈ primitive q, F (changeLevel hd χ))/(s.totient:ℝ) = fiber m d r q x T := by
    subst s
    rfl
  exact hh (s/q) (Nat.div_mul_cancel hd)
lemma square_grid (J : ℕ) (x T : ℝ) :
    ∑ j ∈ Icc 1 J, squareMass m j x T =
      ∑ d ∈ Icc 1 J, ∑ r ∈ Icc 1 (J/d), ∑ q ∈ Icc 1 (J/d/r), fiber m d r q x T := by
  rw [sum_congr rfl (fun j hj => squareMass_eq m (mem_Icc.mp hj).1 x T),
    grid J (fun d s => levelMass m d s x T)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl (fun s hs => levelMass_eq m (mem_Icc.mp hs).1 d x T)]
  exact grid _ (fun r q => fiber m d r q x T)
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Dilation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
lemma dilated (hp : Price K δ P) (hd : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K)
    (χ : DirichletCharacter ℂ q) (x t : ℝ) :
    ‖rowSignal m (induced r χ) d x t‖^2 ≤ P^11 / d *
      ∑ i ∈ support d r, ‖waveSum m χ (x-Real.log (d*i)) t‖^2 := by
  let f := fun i => multiplier m χ d r i * waveSum m χ (x-Real.log (d*i)) t
  have h₁ : ‖rowSignal m (induced r χ) d x t‖^2 ≤
      ((support d r).card:ℝ) * ∑ i ∈ support d r, ‖f i‖^2 := by
    rw [induced,lifted_decompose m χ hd hr _ (Nat.mul_comm q r)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      sq_sum_le_card_mul_sum_sq
  have h₂ : ∑ i ∈ support d r, ‖f i‖^2 ≤ P^10 / d *
      ∑ i ∈ support d r, ‖waveSum m χ (x-Real.log (d*i)) t‖^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hj := Nat.pos_of_mem_divisors hi
    have hu := multiplier_bound (r:=r) m χ hd hj (hp.support_weight hd hr he hi).1
    dsimp [f]
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (hu.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj)))) (sq_nonneg _)
  have hn := zero_le_one.trans hp.one
  refine h₁.trans ((mul_le_mul (hp.support_card he) h₂ (by positivity) hn).trans_eq ?_)
  ring
lemma rowMass_le (hp : Price K δ P) (hd : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K)
    (χ : DirichletCharacter ℂ q) (x T : ℝ) :
    rowMass m d x T ⟨r*q,induced r χ⟩ ≤ P^11 / d *
      ∑ i ∈ support d r, signalMass m (x-Real.log (d*i)) T ⟨q,χ⟩ := by
  let g := fun (i : ℕ) (t : ℝ) => ‖waveSum m χ (x-Real.log (d*i)) t‖^2
  have hv (i) (_ : i ∈ support d r) : IntegrableOn (g i) (win T) :=
    ((signal_cont m ⟨q,χ⟩ (x-Real.log (d*i))).norm.pow 2).integrableOn_Icc
  have hi : IntegrableOn (fun t => ∑ i ∈ support d r, g i t) (win T) :=
    integrable_finsetSum _ hv
  have hh : IntegrableOn (fun t => ‖rowSignal m (induced r χ) d x t‖^2) (win T) :=
    ((row_cont m _ hd x).norm.pow 2).integrableOn_Icc
  have h := integral_mono hh (hi.const_mul (P^11 / d)) (dilated m hp hd hr he χ x)
  rw [integral_const_mul,integral_finsetSum _ hv] at h
  exact h
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Fiber
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
lemma Price.phi (hp : Price K δ P) (hs : 0 < s) (ht : (s:ℝ) ≤ K) :
    (s:ℝ) ≤ P * s.totient := by
  have he : (s:ℝ) ≤ K^5 := ht.trans (le_self_pow₀ hp.large (by decide))
  exact (totient_weight _ hs).trans (mul_le_mul_of_nonneg_right (hp.weight _ he) (by positivity))
lemma fiber_le (hp : Price K δ P) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q)
    (he : (d:ℝ)*r ≤ K) (hf : (r:ℝ)*q ≤ K) (x T : ℝ) :
    fiber m d r q x T ≤ P^12 / (d*r:ℝ) *
      ∑ i ∈ support d r, primeMass m (x-Real.log (d*i)) T q / q := by
  have hn := zero_le_one.trans hp.one
  have h₁ := sum_le_sum (s:=primitive q) (fun χ _ => rowMass_le m hp hd hr he χ x T)
  rw [← Finset.mul_sum,sum_comm] at h₁
  have hφ := hp.phi (Nat.mul_pos hr hq) (by rwa [Nat.cast_mul])
  have ht : (0:ℝ) < (r*q).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hr hq)
  rw [Nat.cast_mul] at hφ
  have hh : 1/((r*q).totient:ℝ) ≤ P / (r*q:ℝ) := by
    rw [div_le_div_iff₀ ht (by positivity),one_mul]
    exact hφ
  rw [fiber,div_eq_mul_one_div,← Finset.sum_div]
  refine (mul_le_mul h₁ hh (by positivity) ?_).trans_eq ?_
  · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => primeMass_nn m _ _ q)
  unfold primeMass
  ring
lemma primeMass_scaled (hc : ByConductor m δ C) (hC : 0 < C) (hδ : 0 < δ)
    (hd : 0 < d) (hi : 0 < i) (hT : 0 < T) (x : ℝ) (M : ℕ) :
    ∑ q ∈ Icc 1 M, primeMass m (x-Real.log (d*i)) T q / q ≤
      C*Real.exp (2*δ*x)*(1+T)^exponent δ*(M:ℝ)^growthRate δ := by
  refine (hc M T _ hT).trans ?_
  have hl : 0 ≤ Real.log ((d:ℝ)*i) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by exact_mod_cast hi))
  gcongr
  exact sub_le_self x hl
lemma sum_fiber (hp : Price K δ P) (hc : ByConductor m δ C) (hC : 0 < C) (hδ : 0 < δ)
    (hd : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K) (hf : (r:ℝ)*M ≤ K)
    (hT : 0 < T) (x : ℝ) :
    ∑ q ∈ Icc 1 M, fiber m d r q x T ≤
      P^13 / (d*r:ℝ) * (C*Real.exp (2*δ*x)*(1+T)^exponent δ*(M:ℝ)^growthRate δ) := by
  have hn := zero_le_one.trans hp.one
  have ht := sum_le_sum (s:=Icc 1 M) (fun q hq => fiber_le m hp hd hr (mem_Icc.mp hq).1
    he ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hq).2) (by positivity)).trans hf) x T)
  rw [← Finset.mul_sum,sum_comm] at ht
  refine ht.trans ?_
  have ha := sum_le_sum (s:=support d r) (fun i hi => primeMass_scaled m hc hC hδ hd
    (Nat.pos_of_mem_divisors hi) hT x M)
  rw [sum_const,nsmul_eq_mul] at ha
  exact (mul_le_mul_of_nonneg_left (ha.trans
    (mul_le_mul_of_nonneg_right (hp.support_card he) (by positivity)))
      (by positivity : 0 ≤ P^12/(d*r:ℝ))).trans_eq (by ring)
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
def zeta2 := 1 + Mass.Euler.squareMass
lemma zeta2_pos : 0 < zeta2 := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by positivity)
lemma two_sums (J : ℕ) :
    ∑ d ∈ Icc 1 J, ∑ r ∈ Icc 1 (J/d), (1/(d:ℝ)^2) * (1/(r:ℝ)^2) ≤ zeta2^2 := by
  have ht (M : ℕ) : ∑ i ∈ Icc 1 M, 1/(i:ℝ)^2 ≤ zeta2 :=
    (Mass.Euler.sq_bound _).trans (le_add_of_nonneg_left one_pos.le)
  simp_rw [← Finset.mul_sum]
  refine (sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (ht (J/d))
    (by positivity : 0 ≤ 1/(d:ℝ)^2))).trans ?_
  rw [← Finset.sum_mul,sq]
  exact mul_le_mul_of_nonneg_right (ht J) zeta2_pos.le
lemma divided (hδ : 0 < δ) (hd : 0 < d) (hr : 0 < r) (J : ℕ) :
    (↑(J/d/r:ℕ):ℝ)^growthRate δ ≤ (J:ℝ)^growthRate δ / (d*r:ℝ) := by
  have hh : (↑(J/d/r:ℕ):ℝ) * ((d:ℝ)*r) ≤ J := by
    rw [Nat.div_div_eq_div_mul]
    exact_mod_cast Nat.div_mul_le_self J (d*r)
  have hp : 1 ≤ (d:ℝ)*r := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by exact_mod_cast hr)
  have hb : 1 ≤ growthRate δ := by unfold growthRate;linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hp hb)
    (by positivity : 0 ≤ (↑(J/d/r:ℕ):ℝ)^growthRate δ)).trans ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hh (by linarith)
lemma grid_cell (hp : Price J δ P) (hc : ByConductor m δ C) (hC : 0 < C)
    (hδ : 0 < δ) (hd : d ∈ Icc 1 J) (hr : r ∈ Icc 1 (J/d)) (hT : 0 < T) (x : ℝ) :
    ∑ q ∈ Icc 1 (J/d/r), fiber m d r q x T ≤
      P^13*(C*Real.exp (2*δ*x)*(1+T)^exponent δ*(J:ℝ)^growthRate δ) *
        (1/(d:ℝ)^2 * (1/(r:ℝ)^2)) := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hr' : 0 < r := (mem_Icc.mp hr).1
  have hn := zero_le_one.trans hp.one
  have he : (d:ℝ)*r ≤ J := by
    rw [mul_comm]
    exact_mod_cast (Nat.le_div_iff_mul_le hd').mp (mem_Icc.mp hr).2
  have hf : (r:ℝ)*↑(J/d/r:ℕ) ≤ J := by
    exact_mod_cast (Nat.mul_div_le (J/d) r).trans (Nat.div_le_self J d)
  refine (sum_fiber m hp hc hC hδ hd' hr' he hf hT x).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (divided hδ hd' hr' J)
    (by positivity)) (by positivity)).trans_eq ?_
  ring
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win)
variable {x t u y v δ ε C T : ℝ} {M J : ℕ} {f g : ℕ → ℂ}
variable (m : Datum) {s i l : ℕ} {P K : ℝ}
lemma raw_mean (hp : Price J δ P) (hc : ByConductor m δ C) (hC : 0 < C)
    (hδ : 0 < δ) (hT : 0 < T) (x : ℝ) :
    ∑ j ∈ Icc 1 J, squareMass m j x T ≤
      P^13*(C*Real.exp (2*δ*x)*(1+T)^exponent δ*(J:ℝ)^growthRate δ)*zeta2^2 := by
  have hn := zero_le_one.trans hp.one
  rw [square_grid]
  refine (sum_le_sum (s:=Icc 1 J) (fun d hd => sum_le_sum (s:=Icc 1 (J/d))
    (fun r hr => grid_cell m hp hc hC hδ hd hr hT x))).trans ?_
  have hh := two_sums J
  simp_rw [← Finset.mul_sum] at hh ⊢
  exact mul_le_mul_of_nonneg_left hh (by positivity)
theorem class_mean (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∀ T x : ℝ, 1 ≤ J → 0 < T →
      ∑ j ∈ Icc 1 J, squareMass m j x T ≤
        C*Real.exp (2*δ*x)*(1+T)^(2+10*δ)*(J:ℝ)^(1+75*δ) := by
  obtain ⟨D,hD,hd⟩ := by_conductor m hδ hδ'
  obtain ⟨K,hK,hp⟩ := uniform_price hδ
  have hz := zeta2_pos
  have hk := zero_lt_one.trans_le hK
  refine ⟨K^13*D*zeta2^2,by positivity,fun J T x hJ hT => ?_⟩
  refine (raw_mean m (hp J (by exact_mod_cast hJ)) hd hD hδ hT x).trans_eq ?_
  have hu : 0 < (J:ℝ) := by exact_mod_cast hJ
  have he : (J:ℝ)^(1+75*δ) = ((J:ℝ)^(5*δ))^13 * (J:ℝ)^growthRate δ := by
    rw [← Real.rpow_mul_natCast hu.le,← Real.rpow_add hu]
    unfold growthRate
    push_cast
    ring_nf
  rw [he,exponent]
  ring
def ClassBound (ε C : ℝ) : Prop :=
  ∀ J : ℕ, ∀ T x : ℝ, 1 ≤ J → 0 < T → 0 ≤ x →
    ∑ j ∈ Icc 1 J, squareMass m j x T ≤
      C*Real.exp (ε*x)*(1+T)^(2+ε)*(J:ℝ)^(1+ε)
theorem all_classes (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ClassBound m ε C := by
  obtain ⟨C,hC,h⟩ := class_mean m (by positivity : 0 < ε/75) (by linarith)
  refine ⟨C,hC,fun J T x hJ hT hx => (h J T x hJ hT).trans ?_⟩
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have ht : 1 ≤ 1+T := by linarith
  gcongr <;> linarith
end GLPrime.Eisen.Quartic
end
end

-- Band.Kernel
section
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Interval Real FourierTransform
noncomputable section
def tail (u : ℝ) := Real.exp (-|u|)
theorem tail_int : Integrable tail := by
  have h₁ : IntegrableOn tail (Iic 0) := by
    apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro x hx
    rw [tail,abs_of_nonpos hx,neg_neg]
  have h₂ : IntegrableOn tail (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro x hx
    rw [tail,abs_of_pos hx]
  exact integrableOn_univ.mp (Iic_union_Ioi (a:=(0:ℝ)) ▸ h₁.union h₂)
theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  apply Real.tendsto_exp_neg_atTop_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp [tail,abs_of_pos hu]
theorem tail_nn (x : ℝ) : 0 ≤ tail x := (Real.exp_pos _).le
theorem tail_full : (∫ x : ℝ, tail x) = 2 := by
  have h₁ : (∫ x in Iic (0:ℝ), tail x) = 1 := by
    rw [← Real.exp_zero,← integral_exp_Iic]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    rw [tail,abs_of_nonpos hx,neg_neg]
  have h₂ : (∫ x in Ioi (0:ℝ), tail x) = 1 := by
    rw [← Real.exp_zero,← neg_zero (G:=ℝ),← integral_exp_neg_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    rw [tail,abs_of_pos hx]
  have h := integral_add_compl measurableSet_Iic tail_int (s := Iic (0:ℝ))
  rw [compl_Iic,h₁,h₂] at h
  exact h.symm.trans (by norm_num)
def horizontal (F : ℂ → ℂ) (σ : ℝ) := ∫ u : ℝ, F (line u σ)
theorem horiz_cont (σ : ℝ) : Continuous (fun u => line u σ) := by unfold line; fun_prop
variable {F : ℂ → ℂ} {a b C : ℝ}
theorem horiz_int (hd : ∀ z : ℝ, DifferentiableAt ℂ F (line z a))
    (hg : ∀ u : ℝ, ‖F (line u a)‖ ≤ C * tail u) : Integrable (fun u => F (line u a)) := by
  have hc : Continuous (fun u => F (line u a)) := continuous_iff_continuousAt.mpr fun u =>
    (hd u).continuousAt.comp (f:=fun u => line u a) (horiz_cont a).continuousAt
  exact (tail_int.const_mul C).mono' hc.aestronglyMeasurable (.of_forall hg)
theorem horizontal_eq (hd : ∀ z : ℂ, z.im ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.im ∈ uIcc a b → ‖F z‖ ≤ C*tail z.re) :
    horizontal F a = horizontal F b := by
  have hi (s : ℝ) (hs : s ∈ uIcc a b) : Integrable (fun u => F (line u s)) :=
    horiz_int (C:=C) (fun z => hd _ (by simpa)) (fun u => by simpa using hg (line u s) (by simpa))
  let J (u : ℝ) := ∫ y in a..b, F (line u y)
  have hj (u : ℝ) : ‖J u‖ ≤ C * tail u * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    simpa using hg (line u y) (by simpa using (uIoc_subset_uIcc hy))
  have hm : Tendsto (fun u => C * tail u * |b-a|) atTop (𝓝 0) := by
    simpa using (tail_limit.const_mul C).mul_const |b-a|
  have hplus := squeeze_zero_norm' (Eventually.of_forall hj) hm
  have hminus := squeeze_zero_norm' (f := fun u => J (-u))
    (Eventually.of_forall (fun u => by simpa only [tail,abs_neg] using hj (-u))) hm
  have ht (s : ℝ) (hs : s ∈ uIcc a b) :=
    intervalIntegral_tendsto_integral (hi s hs) tendsto_neg_atTop_atBot (tendsto_id (α:=ℝ))
  have h := ((((ht a left_mem_uIcc).sub (ht b right_mem_uIcc)).add
    (hplus.const_mul I)).sub (hminus.const_mul I))
  have e (u : ℝ) :
      (∫ x in -u..u, F (line x a)) - (∫ x in -u..u, F (line x b)) +
        I * J u - I * J (-u) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-u,a⟩ ⟨u,b⟩
      fun z hz => (hd z hz.2).differentiableWithinAt
  have eq := tendsto_nhds_unique (h.congr' (.of_forall e)) tendsto_const_nhds
  rw [mul_zero,add_zero,sub_zero,sub_eq_zero] at eq
  exact eq
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Interval Real FourierTransform
noncomputable section
structure AnalyticWeight (F : ℂ → ℂ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  diff : ∀ z : ℂ, |z.im| ≤ 1/4 → DifferentiableAt ℂ F z
  bound : ∀ z : ℂ, |z.im| ≤ 1/4 → ‖F z‖ ≤ C * tail z.re
def spec (F : ℂ → ℂ) := 𝓕 (fun x : ℝ => F x)
def marked (F : ℂ → ℂ) (u : ℝ) (z : ℂ) := cexp (-2*π*u*z*I)*F z
theorem marked_norm (F : ℂ → ℂ) (u : ℝ) (z : ℂ) :
    ‖marked F u z‖ = Real.exp (2*π*u*z.im) * ‖F z‖ := by
  rw [marked,norm_mul,norm_exp]
  simp
theorem spec_eq (F : ℂ → ℂ) (u : ℝ) : spec F u = horizontal (marked F u) 0 := by
  rw [spec,Real.fourier_eq',horizontal]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,smul_eq_mul,marked,line]
  push_cast
  rw [zero_mul,add_zero]
  ring_nf
variable {F : ℂ → ℂ} {C : ℝ}
theorem AnalyticWeight.int (h : AnalyticWeight F C) :
    Integrable (fun x : ℝ => F x) := by
  simpa [line] using horiz_int (F:=F) (C:=C) (a:=0)
    (fun x => h.diff _ (by simp)) (fun x => by simpa using h.bound (line x 0) (by simp))
theorem AnalyticWeight.cont (h : AnalyticWeight F C) : Continuous (fun x : ℝ => F x) :=
  continuous_iff_continuousAt.mpr fun x => (h.diff x (by simp)).continuousAt.comp
    continuous_ofReal.continuousAt
theorem AnalyticWeight.spec_cont (h : AnalyticWeight F C) : Continuous (spec F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h.int
theorem AnalyticWeight.spec_shift (h : AnalyticWeight F C) (u : ℝ)
    {a : ℝ} (ha : |a| ≤ 1/4) : spec F u = horizontal (marked F u) a := by
  have hb (z : ℂ) (hz : z.im ∈ uIcc 0 a) : |z.im| ≤ 1/4 := by
    rw [mem_uIcc] at hz
    rcases hz with hz|hz <;> rw [abs_le] <;> constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  rw [spec_eq]
  apply horizontal_eq (C:= Real.exp (2*π*|u|)*C)
  · intro z hz
    apply DifferentiableAt.mul _ (h.diff _ (hb z hz))
    fun_prop
  intro z hz
  rw [marked_norm,mul_assoc _ C]
  apply mul_le_mul _ (h.bound _ (hb _ hz)) (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hb z hz])
theorem AnalyticWeight.spec_bound (h : AnalyticWeight F C) (u : ℝ) :
    ‖spec F u‖ ≤ (2*C) * tail u := by
  let a : ℝ := if 0 ≤ u then -(1/4) else 1/4
  have ha : |a| ≤ 1/4 := by unfold a; split <;> norm_num
  have hs : 2*π*u*a ≤ -|u| := by
    unfold a
    split
    next hu => rw [abs_of_nonneg hu]; nlinarith [Real.pi_gt_three]
    next hu => rw [abs_of_neg (lt_of_not_ge hu)]; nlinarith [Real.pi_gt_three]
  rw [h.spec_shift u ha,horizontal,show 2*C*tail u = tail u*C*(∫ x : ℝ, tail x) by rw [tail_full]; ring,
      ← integral_const_mul]
  apply norm_integral_le_of_norm_le (tail_int.const_mul _)
  filter_upwards with x
  rw [marked_norm,line_im,mul_assoc _ C]
  apply mul_le_mul (Real.exp_le_exp.mpr hs) _ (norm_nonneg _) (tail_nn _)
  simpa only [line_re] using h.bound (line x a) (by simpa only [line_im])
theorem AnalyticWeight.spec_int (h : AnalyticWeight F C) : Integrable (spec F) :=
  (tail_int.const_mul (2*C)).mono' h.spec_cont.aestronglyMeasurable (.of_forall h.spec_bound)
theorem AnalyticWeight.inversion (h : AnalyticWeight F C) (x : ℝ) :
    F x = ∫ u : ℝ, spec F u * wave (2*π*u) x := by
  have he := congrFun (h.cont.fourierInv_fourier_eq h.int h.spec_int) x
  rw [Real.fourierInv_eq'] at he
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul,Real.inner_apply,wave,spec]
  push_cast
  ring_nf
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Interval Real FourierTransform ComplexConjugate
noncomputable section
def len (x : ℝ) := Real.exp x + Real.exp (-x)
def distC (z : ℂ) := cexp z + cexp (-z) - 2
def divide (z : ℂ) := cexp (2*z) + cexp (-(2*z))
theorem distC_eq (z : ℂ) : distC z = cexp (-z) * (cexp z - 1)^2 := by
  rw [distC,exp_neg]
  field_simp
  ring
theorem distC_re (z : ℂ) : (distC z).re = len z.re * Real.cos z.im - 2 := by
  rw [distC,sub_re,add_re,exp_re,exp_re,neg_re,neg_im,Real.cos_neg,len]
  norm_num
  ring
theorem distC_norm (z : ℂ) : ‖distC z‖ = len z.re - 2*Real.cos z.im := by
  rw [distC_eq,norm_mul,norm_pow,norm_exp,neg_re,Real.exp_neg,Complex.sq_norm,normSq_sub,
    ← Complex.sq_norm,norm_exp,normSq_one,map_one,mul_one,exp_re,len,Real.exp_neg]
  field_simp
theorem len_even (x : ℝ) : len |x| = len x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,len,len,neg_neg,add_comm]
theorem len_le (x : ℝ) : len x ≤ 2*Real.exp |x| := by
  rw [← len_even,len,two_mul]
  gcongr
  linarith [abs_nonneg x]
theorem len_lower (x : ℝ) : Real.exp |x| ≤ len x := by
  rw [← len_even,len]
  exact le_add_of_nonneg_right (Real.exp_pos _).le
theorem len_sq (x : ℝ) : x^2 ≤ len x - 2 := by
  have h : x^2 ≤ 4 * (Real.sinh (|x|/2))^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |x|/2)
      (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ |x|/2)) 2
    rw [div_pow,sq_abs] at hh
    linarith
  apply h.trans_eq
  rw [← len_even,len,Real.sinh_eq,div_pow,sub_sq,
    ← Real.exp_nat_mul (n:=2),← Real.exp_nat_mul (n:=2)]
  push_cast
  rw [show 2 * (|x|/2) = |x| by ring,show 2*(-(|x|/2)) = -|x| by ring,
    mul_assoc 2 (Real.exp _),← Real.exp_add,add_neg_cancel,Real.exp_zero]
  ring
theorem divide_re (z : ℂ) : (divide z).re = len (2*z.re)*Real.cos (2*z.im) := by
  rw [divide,add_re,exp_re,exp_re,neg_re,neg_im,Real.cos_neg,← add_mul,len]
  simp
theorem divide_lower {z : ℂ} (hz : |z.im| ≤ 1/4) :
    Real.exp (2*|z.re|)/2 ≤ ‖divide z‖ := by
  apply le_trans _ (re_le_norm _)
  rw [divide_re,div_eq_mul_one_div]
  have h₁ : (1:ℝ)/2 ≤ Real.cos (2*z.im) := by
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have h₂ : Real.exp (2*|z.re|) ≤ len (2*z.re) := by simpa [abs_mul] using len_lower (2*z.re)
  exact mul_le_mul h₂ h₁ (by norm_num) ((Real.exp_pos _).le.trans h₂)
theorem divide_ne {z : ℂ} (hz : |z.im| ≤ 1/4) : divide z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (divide_lower hz))
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Interval Real FourierTransform
noncomputable section
def bell (w : ℂ) := w * cexp (-w)
def argD (T : ℝ) (z : ℂ) := (T:ℂ)^2 * distC z
def sizeD (T : ℝ) (x : ℝ) := T^2 * (len x-2)
def profile (T : ℝ) (z : ℂ) := bell (argD T z) / divide z
theorem bell_norm (w : ℂ) : ‖bell w‖ = ‖w‖ * Real.exp (-w.re) := by
  rw [bell,norm_mul,norm_exp,neg_re]
theorem argD_norm (T : ℝ) (z : ℂ) :
    ‖argD T z‖ = T^2 * (len z.re - 2*Real.cos z.im) := by
  rw [argD,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,distC_norm]
theorem argD_re (T : ℝ) (z : ℂ) :
    (argD T z).re = T^2 * (len z.re * Real.cos z.im - 2) := by
  rw [argD,← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,distC_re]
theorem sizeD_sq (T x : ℝ) : (T*x)^2 ≤ sizeD T x := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (len_sq x) (sq_nonneg _)
variable {T : ℝ} {z : ℂ}
theorem argD_up (ht : |T*z.im| ≤ 1) : ‖argD T z‖ ≤ sizeD T z.re + 1 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow] at hh
  rw [argD_norm,sizeD]
  nlinarith [mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x:=z.im)) (sq_nonneg T)]
theorem small_cos (hz : |z.im| ≤ 1/4) : 1/2 ≤ Real.cos z.im := by
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
theorem argD_low (hz : |z.im| ≤ 1/4) (ht : |T*z.im| ≤ 1) :
    sizeD T z.re / 2 - 1 ≤ (argD T z).re := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow] at hh
  have he : 0 ≤ T^2*(len z.re-2)*(Real.cos z.im-1/2) :=
    mul_nonneg ((sq_nonneg _).trans (sizeD_sq _ _)) (sub_nonneg.mpr (small_cos hz))
  rw [argD_re,sizeD]
  linarith only [hh,he,mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x:=z.im)) (sq_nonneg T)]
theorem size_suppress {w : ℂ} {Y a : ℝ}
    (hu : ‖w‖ ≤ Y+1) (hl : Y/2-1 ≤ w.re) (ha : a^2 ≤ Y) :
    ‖bell w‖ ≤ 4 * Real.exp 2 * tail a := by
  have hb : ‖w‖ ≤ 4 * Real.exp (Y/4) := by linarith [Real.add_one_le_exp (Y/4)]
  rw [bell_norm]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [mul_assoc 4,tail,mul_assoc 4,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith [sq_nonneg (|a|-2),sq_abs a]
theorem scaled_window (hz : |z.im| ≤ 1/4) (ht : |T*z.im| ≤ 1) :
    ‖profile T z‖ ≤ 8 * Real.exp 2 * tail (T*z.re) := by
  rw [profile,norm_div,div_le_iff₀ (norm_pos_iff.mpr (divide_ne hz))]
  have he : 1/2 ≤ ‖divide z‖ :=
    (div_le_div_of_nonneg_right (Real.one_le_exp (by positivity : 0 ≤ 2*|z.re|))
      (by norm_num : (0:ℝ) ≤ 2)).trans (divide_lower hz)
  apply (size_suppress (argD_up ht) (argD_low hz ht) (sizeD_sq T z.re)).trans
  nlinarith [mul_le_mul_of_nonneg_left he
    (mul_nonneg (Real.exp_pos 2).le (tail_nn (T*z.re)))]
theorem small_window (hz : |z.im| ≤ 1/4) (ht : |T*z.im| ≤ 1) :
    ‖profile T z‖ ≤ 4 * Real.exp 1 * T^2 * tail z.re := by
  have hm : -1 ≤ (argD T z).re :=
    (show -1 ≤ sizeD T z.re/2 - 1 by nlinarith [sizeD_sq T z.re,sq_nonneg (T*z.re)]).trans
      (argD_low hz ht)
  have hn : ‖argD T z‖ ≤ T^2 * (2*Real.exp |z.re|) := by
    rw [argD_norm]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by linarith [small_cos hz])).trans (len_le _)) (sq_nonneg T)
  rw [profile,norm_div,div_le_iff₀ (norm_pos_iff.mpr (divide_ne hz)),bell_norm]
  apply (mul_le_mul hn (Real.exp_le_exp.mpr (by linarith : -(argD T z).re ≤ 1))
    (Real.exp_pos _).le (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (divide_lower hz)
    (mul_nonneg (by positivity) (tail_nn _)))
  rw [tail,show Real.exp |z.re| = Real.exp (-|z.re|)*Real.exp (2*|z.re|) by
    rw [← Real.exp_add,show -|z.re|+2*|z.re|=|z.re| by ring] ]
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Interval Real FourierTransform
noncomputable section
def scale (T : ℝ) := max 1 T
def fee (T : ℝ) := min 1 (T^2)
def ratio (T : ℝ) (z : ℂ) := profile T (z/scale T)
def rate (T u : ℝ) := 2*π*u*scale T
theorem scale_one (T : ℝ) : 1 ≤ scale T := le_max_left _ _
theorem scale_pos (T : ℝ) : 0 < scale T := zero_lt_one.trans_le (scale_one _)
theorem fee_nn (T : ℝ) : 0 ≤ fee T := le_min zero_le_one (sq_nonneg _)
theorem scaled_im (T : ℝ) {z : ℂ} (hz : |z.im| ≤ 1/4) :
    |(z/scale T).im| ≤ 1/4 := by
  rw [div_ofReal_im,abs_div,abs_of_pos (scale_pos _)]
  exact (div_le_self (abs_nonneg _) (scale_one _)).trans hz
theorem ratio_diff (T : ℝ) {z : ℂ} (hz : |z.im| ≤ 1/4) :
    DifferentiableAt ℂ (ratio T) z := by
  have h₁ : Differentiable ℂ (fun w : ℂ => bell (argD T (w/scale T))) := by
    unfold bell argD distC
    fun_prop
  have h₂ : Differentiable ℂ (fun w : ℂ => divide (w/scale T)) := by
    unfold divide
    fun_prop
  exact (h₁ z).div (h₂ z) (divide_ne (scaled_im T hz))
theorem ratio_bound {T : ℝ} (hT : 0 < T) :
    AnalyticWeight (ratio T) (8 * Real.exp 2 * fee T) := by
  refine ⟨mul_nonneg (by positivity) (fee_nn _),fun z hz => ratio_diff T hz,fun z hz => ?_⟩
  have hl := scaled_im T hz
  have hh : |T * (z/scale T).im| ≤ 1 := by
    rw [div_ofReal_im,abs_mul,abs_div,abs_of_pos hT,abs_of_pos (scale_pos _),← mul_div_assoc,
      div_le_iff₀ (scale_pos _),one_mul]
    exact (mul_le_of_le_one_right hT.le (by linarith : |z.im| ≤ 1)).trans (le_max_right _ _)
  rcases le_total 1 T with h|h
  · have he : T * (z/scale T).re = z.re := by
      rw [div_ofReal_re,scale,max_eq_right h,mul_div_cancel₀ _ hT.ne']
    rw [ratio,fee,min_eq_left (one_le_pow₀ h),mul_one,← he]
    exact scaled_window hl hh
  have he : (z/(scale T:ℂ)).re = z.re := by rw [div_ofReal_re,scale,max_eq_left h,div_one]
  rw [ratio,fee,min_eq_right (pow_le_one₀ hT.le h)]
  apply (small_window hl hh).trans
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (tail_nn _)
  gcongr <;> norm_num
theorem rate_wave (s T u : ℝ) : wave (2*π*u) (s*scale T) = wave (rate T u) s := by
  rw [wave,wave,rate]
  push_cast
  congr 1
  ring
theorem argD_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : ℝ) :
    argD T (Real.log a - Real.log b:ℝ) = ↑(T^2 * ((a-b)^2 / (a*b))) := by
  rw [argD,distC,← ofReal_exp,← ofReal_neg,← ofReal_exp,
    neg_sub,Real.exp_sub,Real.exp_sub,Real.exp_log ha,Real.exp_log hb]
  norm_cast
  field_simp
  ring
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Real ComplexConjugate
noncomputable section
def window (T : ℝ) (z : ℂ) := (ratio T z)^2
theorem window_bound {T : ℝ} (hT : 0 < T) :
    AnalyticWeight (window T) ((8 * Real.exp 2 * fee T)^2) := by
  have h := ratio_bound hT
  refine ⟨sq_nonneg _,fun z hz => (h.diff z hz).pow 2,fun z hz => ?_⟩
  rw [window,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (h.bound z hz) 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht : tail z.re ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  rw [sq]
  exact mul_le_of_le_one_left (tail_nn _) ht
theorem window_price {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ‖spec (window T) v‖ ≤ (2*(8*Real.exp 2)^2)*fee T^2*tail v :=
  ((window_bound hT).spec_bound v).trans_eq (by ring)
theorem window_formula {T : ℝ} (hT : 0 < T) (s : ℝ) :
    bell (argD T s)^2 = divide s ^ 2 * ∫ u : ℝ, spec (window T) u * wave (rate T u) s := by
  have h₀ : divide s ≠ 0 := divide_ne (by simp)
  have h₁ := (window_bound hT).inversion (s*scale T)
  rw [window,ratio,ofReal_mul,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (scale_pos _).ne'),
    profile,div_pow,div_eq_iff (pow_ne_zero _ h₀)] at h₁
  simp_rw [rate_wave] at h₁
  exact h₁.trans (mul_comm _ _)
theorem divide_sq (s : ℝ) :
    divide s ^ 2 = cexp ((4:ℂ)*s) + cexp ((-4:ℂ)*s) + 1 + 1 := by
  rw [divide,add_sq,← exp_nat_mul,← exp_nat_mul,mul_assoc 2,← exp_add,add_neg_cancel,exp_zero]
  push_cast
  rw [show (2:ℂ)*(2*s) = 4*s by ring,show (2:ℂ)*(-(2*s)) = -4*s by ring]
  ring
end
end GLPrime.Eisen.Quartic.Band
end

-- Band.Masks
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
structure Mask where
  val : ℕ → ℂ
  bd : ∀ n, ‖val n‖ ≤ 1
instance : CoeFun Mask fun _ => ℕ → ℂ := ⟨Mask.val⟩
def Mask.Mod (h : Mask) (j : ℕ) := ∀ n, h n = h (n % j)
def Mask.apply (h : Mask) (f : ℕ → ℂ) (n : ℕ) := h n * f n
lemma Mask.summable (h : Mask) (hf : Summable f) : Summable (h.apply f) := by
  refine Summable.of_norm_bounded hf.norm fun n => ?_
  rw [Mask.apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.bd _)
lemma corr_expand (hj : 0 < j) (hf : Summable f) (hg : Summable g) :
    corr j f g =
    ∑ a ∈ range j, conj (residue j a f) * residue j a g := by
  have hs (a : ℕ) :
      conj (residue j a f) * residue j a g =
        ∑' p, product (restrict j a f) (restrict j a g) p := by
    rw [product_tsum (restrict_sum _ _ hf) (restrict_sum _ _ hg)]
    rfl
  simp_rw [hs]
  rw [← Summable.tsum_finsetSum (f:=fun a => product (restrict j a f) (restrict j a g))
    (fun _ _ => product_sum (restrict_sum _ _ hf) (restrict_sum _ _ hg)),corr]
  apply tsum_congr
  intro p
  rw [sum_eq_single_of_mem (p.1 % j) (mem_range.mpr (Nat.mod_lt _ hj))]
  · by_cases h : p.1 ≡ p.2 [MOD j]
    · simp [product,restrict,h,show p.2 % j = p.1 % j from h.symm]
    simp [product,restrict,h,show p.2 % j ≠ p.1 % j from Ne.symm h]
  intro b _ hb
  simp [product,restrict,Ne.symm hb]
lemma Mask.residue {h : Mask} (hp : h.Mod j) (a : ℕ) (g : ℕ → ℂ) :
    Quartic.residue j a (h.apply g) = h a * Quartic.residue j a g := by
  rw [Quartic.residue,Quartic.residue,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases he : n % j = a
  · rw [restrict,ite_eq_left he,restrict,ite_eq_left he,Mask.apply,hp n,he]
  simp [restrict,he]
lemma Mask.control {h : Mask} (hp : h.Mod j) (hj : 0 < j)
    (hf : Summable f) (hg : Summable g) :
    ‖corr j f (h.apply g)‖ ≤ squares j f + squares j g := by
  rw [corr_expand hj hf (h.summable hg),squares,squares,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [Mask.residue hp,norm_mul,norm_mul,norm_conj]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (h.bd _))
    (norm_nonneg _)).trans ?_
  nlinarith [sq_nonneg (‖Quartic.residue j a f‖ - ‖Quartic.residue j a g‖)]
def tinted (h : Mask) (x t : ℝ) := h.apply (direct m₀ x t)
lemma tinted_sum (h : Mask) (x t : ℝ) : Summable (tinted m₀ h x t) :=
  h.summable (direct_sum _ _ _)
end GLPrime.Eisen.Quartic.Band
end
end

end Ogp01AnglesFixedProof
end SignedDelta
