import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book021Fold
import Conjectures.Goldbach.Ogp01AnglesTypical.Book028MeanFourth
import Conjectures.Goldbach.Ogp01AnglesTypical.Book054SmoothedMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book073TwistLog
import Conjectures.Goldbach.Ogp01AnglesTypical.Book074Siegel
import Conjectures.Goldbach.Ogp01AnglesTypical.Book075Isolation
import Conjectures.Goldbach.Ogp01AnglesTypical.Book076Central
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Central.WCCount
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Band
variable {χ : Quad} {k : ℕ} (B : Band χ k)
set_option maxHeartbeats 2000000 in
lemma total_price (hRH : RH) {T : ℝ} (hT : 1 ≤ T) :
    (B.count:ℝ) * T + 2 * (∑ n ∈ window T, weight T n * B.mass n) ≤
      B.size^2 * levelCost χ k + B.size * diagonalCost χ T := by
  have h := sum_le_sum (s := (univ : Finset B.I))
    (fun i _ => sum_le_sum (s := (univ : Finset B.I)) (fun j _ => B.pair_estimate hRH i j hT))
  rw [← B.sum_price, count]
  simp only [Nat.cast_sum, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true] at h
  unfold size
  convert h using 1
  · simp
  · ring
set_option maxHeartbeats 2000000 in
lemma enough {k : ℕ} (χ : Quad) (hk : 0 ≤ (k:ℝ)) {S : ℝ}
    (hh : (80 * (χ.mult:ℝ) + 640) * Real.exp (40*k) ≤ S) :
    diagonalCost χ (80*k) ≤ S*k := by
  rw [diagonalCost, show (80*(k:ℝ))/2 = 40*k by ring]
  have he := Real.one_le_exp (by positivity : 0 ≤ 40 * (k:ℝ))
  have hs := mul_le_mul_of_nonneg_right hh hk
  have hm := mul_le_mul_of_nonneg_left he (mul_nonneg (Nat.cast_nonneg (α:=ℝ) χ.mult) hk)
  linarith
set_option maxHeartbeats 2000000 in
lemma count_small (hRH : RH) (hk : 1 ≤ (k:ℝ)) (hs : 0 < B.size)
    (hc : |Real.log χ.level| + 2 * |archConstant| ≤ (k:ℝ))
    (hB : (80 * (χ.mult:ℝ) + 640) * Real.exp (40*k) ≤ B.size)
    (hm : 10 * (k:ℝ) ≤ ∑ p ∈ small k χ.level, Real.log p / (p:ℝ)) :
    (B.count:ℝ) < 15/8 * B.size^2 := by
  have hp : (0:ℝ) < k := by linarith
  have h₁ := (mul_le_mul_of_nonneg_left hm (sq_nonneg B.size)).trans (B.mass_total hp)
  have h₂ := mul_le_mul_of_nonneg_left (enough χ hp.le hB) B.nonneg
  have h₃ := mul_le_mul_of_nonneg_left hc (sq_nonneg B.size)
  have h₄ := B.total_price hRH (by linarith : 1 ≤ 80*(k:ℝ))
  unfold levelCost at h₄
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h₁,h₂,h₃,h₄, show 0 < B.size^2 * (k:ℝ) by positivity]
end Band
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCExist
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000 in
def pool (k : ℕ) := levels (41*(k:ℝ)) 1
set_option maxHeartbeats 2000000 in
lemma eventual_size (A : ℝ) : ∀ᶠ k : ℕ in atTop, A * Real.exp (40*(k:ℝ)) ≤ ((pool k).card:ℝ) := by
  obtain ⟨c,hc,hh⟩ := levels_lower (d:=1) zero_lt_one (ε:=1/82) (by norm_num)
  have ht : Tendsto (fun k : ℕ => 41*(k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
      (fun k => by linarith [Nat.cast_nonneg (α:=ℝ) k]) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hh,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2 * (A / c)))] with k hk he
  apply le_trans _ hk
  rw [show (1 - 1 / 82) * (41 * (k:ℝ)) = (k:ℝ)/2 + 40*k by ring, Real.exp_add,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_comm c,← div_le_iff₀ hc]
  linarith [Real.add_one_le_exp ((k:ℝ)/2)]
set_option maxHeartbeats 2000000 in
def band (χ : Quad) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hf : χ.level ≤ (k:ℝ)) : Band χ k := by
  have h (i : pool k) := levels_prop i.property
  have hi (i : pool k) : χ.level < i.val ∧ 3 ≤ i.val := by
    have hl := (h i).2.1
    have hh : Real.exp (41*(k:ℝ)-1) < i.val := (Real.lt_log_iff_exp_lt
      (by exact_mod_cast (h i).1.pos)).mp hl
    have he := Real.add_one_le_exp (41*(k:ℝ)-1)
    constructor
    · exact_mod_cast (show (χ.level:ℝ) < i.val by linarith)
    exact_mod_cast (show (3:ℝ) ≤ i.val by linarith)
  exact {
    I := pool k
    fin := inferInstance
    char := fun i => Quad.atPrime i.val (h i).1 (hi i).2
    prime := fun i => (h i).1
    odd := fun i => (hi i).2
    high := fun i => (hi i).1
    lower := fun i => (lt_of_le_of_lt (by linarith : 20*(k:ℝ) ≤ 41*k-1) (h i).2.1)
    upper := fun i => (h i).2.2
    inj := fun _ _ h => Subtype.ext h }
set_option maxHeartbeats 2000000 in
theorem small_family (hRH : RH) (χ : Quad) :
    ∃ (k : ℕ) (B : Band χ k), 0 < B.size ∧ (B.count:ℝ) < 15/8 * B.size^2 := by
  have hi := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨k,hk,hf,hc,he,hm⟩ := ((hi.eventually (eventually_ge_atTop 1)).and
    ((hi.eventually (eventually_ge_atTop (χ.level:ℝ))).and
    ((hi.eventually (eventually_ge_atTop (|Real.log χ.level| + 2*|archConstant|))).and
    ((eventual_size (80 * (χ.mult:ℝ) + 640)).and (mertens χ.level))))).exists
  let B := band χ k hk hf
  have he' : (80 * (χ.mult:ℝ) + 640) * Real.exp (40*k) ≤ B.size := by
    change _ ≤ (Fintype.card (pool k):ℝ)
    rw [Fintype.card_coe]; exact he
  have hs := lt_of_lt_of_le (by positivity) he'
  exact ⟨k,B,hs,B.count_small hRH hk hs hc he' hm⟩
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.Factor
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter
open TestFormula (RH)
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Quad
variable (α : Quad)
lemma nontriv (hα : α.level ≠ 1) : α.chi ≠ 1 :=
  fun he => hα (α.prim.symm.trans (eq_one_iff_conductor_eq_one.mp he))
lemma finite_order (hα : α.level ≠ 1) :
    analyticOrderAt α.chi.completedLFunction (1/2:ℂ) ≠ ⊤ := by
  have hn := α.nontriv hα
  have ha : AnalyticOnNhd ℂ α.chi.completedLFunction Set.univ :=
    fun z _ => (differentiable_completedLFunction hn).analyticAt z
  intro h
  have he : α.chi.completedLFunction = fun _ => 0 :=
    ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp h)
  exact α.chi.completedLFunction_ne_zero_of_one_le_re (s:=1) (.inl hn) (by simp)
    (congrFun he _)
lemma gamma_unit : AnalyticAt ℂ (fun s => (α.chi.gammaFactor s)⁻¹) (1/2:ℂ) ∧
    (α.chi.gammaFactor (1/2))⁻¹ ≠ 0 := by
  rcases α.chi.even_or_odd with h|h
  · simp only [h.gammaFactor_def]
    exact ⟨differentiable_Gammaℝ_inv.analyticAt _, inv_ne_zero
      (Gammaℝ_ne_zero_of_re_pos (by norm_num))⟩
  simp only [h.gammaFactor_def]
  exact ⟨(differentiable_Gammaℝ_inv.analyticAt _).fun_comp
    (analyticAt_id.add analyticAt_const),inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num))⟩
lemma factor (hα : α.level ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (1/2:ℂ) ∧ g (1/2) ≠ 0 ∧
      ∀ᶠ z : ℂ in 𝓝 (1/2:ℂ), α.chi.LFunction z = (z-1/2)^α.mult * g z := by
  have ha := (differentiable_completedLFunction (α.nontriv hα)).analyticAt (1/2:ℂ)
  obtain ⟨g,hg,hn,he⟩ := ha.analyticOrderAt_ne_top.mp (α.finite_order hα)
  refine ⟨fun s => g s * (α.chi.gammaFactor s)⁻¹, hg.mul α.gamma_unit.1,
    mul_ne_zero hn α.gamma_unit.2, ?_⟩
  filter_upwards [he] with z hz
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hα), hz, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  rfl
lemma scalar_factor (hα : α.level ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (1/2:ℂ) ∧ g (1/2) ≠ 0 ∧
      ∀ᶠ z : ℂ in 𝓝 (1/2:ℂ), α.chi.LFunction (3*z-1) = (z-1/2)^α.mult * g z := by
  obtain ⟨g,hg,hn,he⟩ := α.factor hα
  let r := fun z : ℂ => 3*z-1
  have hr : AnalyticAt ℂ r (1/2:ℂ) := by unfold r; fun_prop
  have hz : r (1/2) = 1/2 := by unfold r; ring
  have hu : AnalyticAt ℂ g (r (1/2)) := hz.symm ▸ hg
  have ht := hr.continuousAt.tendsto
  rw [hz] at ht
  refine ⟨fun z => 3^α.mult * g (r z), analyticAt_const.mul (hu.fun_comp hr), ?_, ?_⟩
  · dsimp only; rw [hz];exact mul_ne_zero (by norm_num) hn
  filter_upwards [ht.eventually he] with z hv
  change α.chi.LFunction (r z) = _
  rw [hv,show r z - 1/2 = (z-1/2)*3 by unfold r;ring, mul_pow,mul_assoc]
lemma scalar_nonzero (rh : RH) (hα : α.level ≠ 1) {t : ℝ} (ht : 1/2 < t) :
    α.chi.LFunction (3*t-1) ≠ 0 := by
  have hu : 1/2 < (3*(t:ℂ)-1).re := by simp;linarith
  by_cases hv : (3*(t:ℂ)-1).re < 1
  · exact fun hz => hu.ne' (rh α.level α.chi _ (by linarith) hv hz)
  exact α.chi.LFunction_ne_zero_of_one_le_re (.inl (α.nontriv hα)) (le_of_not_gt hv)
end Quad
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Family.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily TestFormula
open DirichletCharacter
variable {α β : Quad}
def scalar (α : Quad) (s : ℂ) := α.chi.LFunction (3*s-1)
lemma scalar_at (hα : α.level ≠ 1) (s : ℂ) : AnalyticAt ℂ (scalar α) s :=
  ((differentiable_LFunction (α.nontriv hα)).analyticAt _).fun_comp
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
def cleared (α : Quad) (c s : ℂ) :=
  if s = 1/2 then c else (s-1/2)^α.mult / scalar α s
lemma central (hα : α.level ≠ 1) :
    ∃ c : ℂ, AnalyticAt ℂ (cleared α c) (1/2:ℂ) := by
  obtain ⟨g,hg,hn,he⟩ := α.scalar_factor hα
  refine ⟨(g (1/2))⁻¹,(hg.inv hn).congr ?_⟩
  filter_upwards [he,hg.continuousAt.eventually_ne hn] with z hz hv
  rw [cleared]
  split
  · next h => rw [h];rfl
  next h =>
    rw [scalar,hz,div_mul_eq_div_div,div_self (pow_ne_zero _ (sub_ne_zero.mpr h)),one_div]
    rfl
lemma cleared_exists (rh : RH) (hα : α.level ≠ 1) :
    ∃ g : ℂ → ℂ, (∀ t : ℝ, 1/2 ≤ t → AnalyticAt ℂ g t) ∧
      ∀ s : ℂ, 2 < s.re → g s * scalar α s = (s-1/2)^α.mult := by
  obtain ⟨c,hc⟩ := central hα
  refine ⟨cleared α c, fun t ht => ?_,fun s hs => ?_⟩
  · rcases eq_or_lt_of_le ht with rfl|ht
    · simpa using hc
    have hn : (t:ℂ) ≠ 1/2 := by
      intro h
      have hv := congrArg Complex.re h
      norm_num at hv
      linarith
    refine (((analyticAt_id.sub (analyticAt_const (v:=(1/2:ℂ)))).pow α.mult).div (scalar_at hα t)
      (α.scalar_nonzero rh hα ht)).congr ?_
    filter_upwards [eventually_ne_nhds hn] with z hz
    rw [cleared,ite_eq_right hz];rfl
  have hn : s ≠ 1/2 := by intro h;norm_num [h] at hs
  have hu : scalar α s ≠ 0 := α.chi.LFunction_ne_zero_of_one_le_re (.inl (α.nontriv hα))
    (by simp;linarith)
  rw [cleared,ite_eq_right hn,div_mul_cancel₀ _ hu]
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Zero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily TestFormula
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
lemma outside (hd : Wide) (rh : RH) (hα : α.level ≠ 1) (hf : α.level ∣ base) :
    Track (1/2) (signal α.chi) 0 α.mult := by
  have hm : Incline.Mark α.chi := ⟨α.prim,α.square,α.nontriv hα⟩
  obtain ⟨g,hg,he⟩ := cleared_exists rh hα
  refine ⟨TwistLog.bound hd hm hf,g * TwistLog.complete α.chi hf,
    fun t ht => (hg t ht).mul (TwistLog.complete_analytic hd hm hf (by linarith)),
    fun s hs => ?_⟩
  rw [Pi.mul_apply,TwistLog.complete_right hd hm hf hs,pow_zero,mul_one,← mul_assoc,
    show α.chi.LFunction (3*s-1) = scalar α s from rfl,he s hs,
    ofReal_div,ofReal_one,ofReal_ofNat]
lemma at_one (ha : SecondLog.Bounded a) (hb : SecondLog.Bounded b)
    (hf : ∀ t : ℝ, 1/2 ≤ t → AnalyticAt ℂ F t)
    (he : ∀ s : ℂ, 2 < s.re → F s = (s-1/2)^m * Complex.exp (LSeries (a+liftSquare b) s)) :
    ∃ G : ℂ → ℂ, (∀ t : ℝ, 1 ≤ t → AnalyticAt ℂ G t) ∧
      (G 1 = 0 ↔ F 1 = 0) ∧ ∀ s : ℂ, 2 < s.re → G s = Complex.exp (LSeries a s) := by
  let G := fun z : ℂ => F z / (z-1/2)^m * Complex.exp (-LSeries b (2*z))
  refine ⟨G,fun t ht => ?_,?_,fun s hs => ?_⟩
  · have hn : (t:ℂ) - 1/2 ≠ 0 := by
      intro h
      have hv := congrArg Complex.re h
      norm_num at hv
      linarith
    have hg := LSeries_analyticOnNhd b (2*t)
      (bounded_abs hb.choose_spec (by simp;linarith : 1 < (2*(t:ℂ)).re))
    exact ((hf t (by linarith)).div ((analyticAt_id.sub analyticAt_const).pow m)
      (pow_ne_zero _ hn)).mul (hg.fun_comp (analyticAt_const.mul analyticAt_id)).neg.cexp
  · have hn : (1:ℂ)-1/2 ≠ 0 := by norm_num
    simp only [G,mul_eq_zero,Complex.exp_ne_zero,or_false,div_eq_zero_iff,
      pow_ne_zero m hn]
  have hn : s-1/2 ≠ 0 := sub_ne_zero.mpr (fun h => by norm_num [h] at hs)
  have hl : 1 < s.re := by linarith
  unfold G
  rw [he s hs,mul_div_cancel_left₀ _ (pow_ne_zero _ hn),
    LSeries_add (ha.series hl) (hb.lift.series hl),lift_L,← Complex.exp_add,add_neg_cancel_right]
lemma remove (ha : SecondLog.Bounded a) (hb : SecondLog.Bounded b)
    (h : Track (1/2) (a+liftSquare b) 0 m) (hz : ¬ Stable a) :
    ∃ F : ℂ → ℂ, (∀ t : ℝ, 1/2 ≤ t → AnalyticAt ℂ F t) ∧
       F 1 = 0 ∧ ∀ s : ℂ, 2 < s.re → F s = (s-1/2)^m * Complex.exp (LSeries (a+liftSquare b) s) := by
  obtain ⟨F,hF,he⟩ := h.extension
  simp only [pow_zero,mul_one,ofReal_div,ofReal_one,ofReal_ofNat] at he
  obtain ⟨G,hG,hn,hg⟩ := at_one ha hb hF he
  exact ⟨F,hF,hn.mp (Classical.byContradiction (fun h => hz (stable ha hG h hg))),he⟩
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily TestFormula
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open SecondLog (self_regular single_regular plain_regular model)
lemma erase_square (ha : SecondLog.Regular a k) : Track 1 (selected a) 0 k := by
  obtain ⟨F,hF,he⟩ := ha.record.extension
  let b := selected (SecondLog.second a)
  have hb : SecondLog.Bounded b := ha.second
  refine ⟨ha.select,fun s => F s * Complex.exp (-LSeries b (2*s)),fun t ht => ?_,fun s hs => ?_⟩
  · have hg := LSeries_analyticOnNhd b (2*t)
      (bounded_abs hb.choose_spec (by simp;linarith : 1 < (2*(t:ℂ)).re))
    exact (hF t (by linarith)).mul (hg.fun_comp (analyticAt_const.mul analyticAt_id)).neg.cexp
  have hl : 1 < s.re := by linarith
  dsimp only
  rw [pow_zero,mul_one,ofReal_one,he s hs,model,
    LSeries_add (ha.select.series hl) (hb.lift.series hl),lift_L,mul_assoc,← Complex.exp_add]
  unfold b
  rw [add_neg_cancel_right]
lemma source_bound (hd : Wide) (α : Quad) : SecondLog.Bounded (source α.chi) := by
  obtain ⟨A,hA⟩ := (self_regular hd).select
  refine ⟨A,fun n => ?_⟩
  rw [source,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (α.chi.norm_le_one _)).trans (hA n)
lemma at_zero (hd : Wide) (rh : RH) (hα : α.level ≠ 1) (hf : α.level ∣ base)
    (hz : ¬ Stable (source α.chi)) :
    ∃ F : ℂ → ℂ, (∀ t : ℝ, 1/2 ≤ t → AnalyticAt ℂ F t) ∧ F 1 = 0 ∧
      ∀ s : ℂ, 2 < s.re → F s = (s-1/2)^α.mult * Complex.exp (LSeries (signal α.chi) s) :=
  remove (source_bound hd α) (self_regular hd).second (outside hd rh hα hf) hz
lemma lost (hd : Wide) (rh : RH) (hα : α.level ≠ 1) (hf : α.level ∣ base)
    (hz : ¬ Stable (source α.chi)) : Track 1 (source α.chi) 1 0 := by
  obtain ⟨F,hF,hz',he⟩ := at_zero hd rh hα hf hz
  obtain ⟨G,hG,hn,hg⟩ := at_one (source_bound hd α) (self_regular hd).second hF he
  refine ⟨source_bound hd α,dslope G 1,fun t ht => (hG t ht).dslope _,fun s hs => ?_⟩
  have hu : s ≠ 1 := by intro h;norm_num [h] at hs
  rw [ofReal_one,pow_one,pow_zero,one_mul,dslope_of_ne _ hu,slope_def_field,hn.mpr hz',sub_zero,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hu),hg s hs]
lemma joint (hd : Wide) (rh : RH) (hα : α.level ≠ 1) (hf : α.level ∣ base)
    (hz : ¬ Stable (source α.chi)) :
    Track (1/2) (signal Quad.plain.chi + signal α.chi) 0 α.mult := by
  obtain ⟨F,hF,hz',he⟩ := at_zero hd rh hα hf hz
  have hu : SecondLog.Record (signal Quad.plain.chi) 1 := by
    change SecondLog.Record (signal (1:DirichletCharacter ℂ 1)) 1
    rw [TwistLog.signal_one]
    exact (self_regular hd).record
  have hv := (outside hd rh hα hf).bound
  obtain ⟨G,hG,hg⟩ := hu.extension
  refine ⟨hu.bound.add hv,G * dslope F 1,
    fun t ht => (hG t (by linarith)).mul ((hF t ht).dslope _),fun s hs => ?_⟩
  have hn : s ≠ 1 := by intro h;norm_num [h] at hs
  have hl : 1 < s.re := by linarith
  rw [Pi.mul_apply,pow_zero,mul_one,ofReal_div,ofReal_one,ofReal_ofNat,hg s hs,pow_one,
    dslope_of_ne _ hn,slope_def_field,hz',sub_zero,he s hs,
    LSeries_add (hu.bound.series hl) (hv.series hl),Complex.exp_add]
  field_simp
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Correction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily TestFormula
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open SecondLog (self_regular single_regular plain_regular model)
open GLPrime.Eisen.Higher.Additive (single)
open Quartic.Square (plain_euler)
open GLPrime.Line.Series (remainder)
def signed (α : Quad) (n : ℕ) := α.chi n * selected SecondLog.plain n
lemma signed_eq (hf : α.level ∣ base) :
    signed α = selected (Quartic.Square.plain (α.chi.changeLevel hf)) := by
  funext n
  by_cases hc : n.Coprime base
  · have ht : α.chi.changeLevel hf n = α.chi n := by
      simpa using changeLevel_eq_cast_of_dvd' α.chi hf hc.isCoprime
    by_cases hp : n.Prime
    · rw [signed,selected,selected,ite_eq_left hp,ite_eq_left hp,SecondLog.plain,ite_eq_left hc,
        mul_one,Quartic.Square.plain,ht]
    simp [signed,selected,hp]
  have hu : α.chi.changeLevel hf n = 0 :=
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n base).mp hc)
  simp [signed,selected,SecondLog.plain,Quartic.Square.plain,hc,hu]
lemma negative (hd : Wide) (hα : α.level ≠ 1) (hf : α.level ∣ base) :
    Track 1 (-(signed α)) 0 0 := by
  have hw : Quartic.Square.Clean base := fun p hp hl => hd p hp (by
    have : (p:ℝ) < 4096 := by exact_mod_cast hl
    linarith)
  let ψ := α.chi.changeLevel hf
  have hn : ψ ≠ 1 := mt (changeLevel_eq_one_iff hf).mp (α.nontriv hα)
  let a := Quartic.Square.plain ψ
  have ha := plain_euler hw ψ
  rw [signed_eq hf]
  refine ⟨⟨1,fun n => by rw [Pi.neg_apply,norm_neg];exact ha.bounded n⟩,
    fun s => Complex.exp (remainder a s) / ψ.LFunction s,fun t ht => ?_,fun s hs => ?_⟩
  · have hv := ha.rem_analytic (s:=t) (by rw [ofReal_re];linarith)
    exact hv.cexp.div ((differentiable_LFunction hn).analyticAt _)
      (ψ.LFunction_ne_zero_of_one_le_re (.inl hn) ht)
  have hh : 1 < s.re := by linarith
  dsimp only
  rw [show ψ.LFunction s = LSeries a s from ψ.LFunction_eq_LSeries hh,ha.expansion hh,LSeries_neg,
    pow_zero,one_mul,mul_one,← Complex.exp_sub]
  congr 1
  change remainder a s - (remainder a s + LSeries (selected a) s) = - LSeries (selected a) s
  abel
def correction (α : Quad) :=
  (15968:ℕ) • first + (16000:ℕ) • source α.chi + (64:ℕ) • selected single +
    (17:ℕ) • selected SecondLog.plain + (16:ℕ) • (-(signed α))
theorem correction_track (hd : Wide) (rh : RH) (hα : α.level ≠ 1)
    (hf : α.level ∣ base) (hz : ¬ Stable (source α.chi)) :
    Track (1/2) (liftSquare (correction α)) 16000 15985 := by
  have ha := (erase_square (self_regular hd)).smul 15968
  have hb := (lost hd rh hα hf hz).smul 16000
  have hc := (erase_square (single_regular hd)).smul 64
  have he := (erase_square (plain_regular hd)).smul 17
  have hv := (negative hd hα hf).smul 16
  exact ((((ha.add hb).add hc).add he).add hv).lift
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily TestFormula
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open SecondLog (self_regular single_regular plain_regular model)
open GLPrime.Eisen.Higher.Additive (single)
open scoped ComplexOrder
open SecondLog (plain clean_single_zero single_prime)
lemma real_ineq (u D : ℝ) (hD : |D| ≤ 1) :
    0 ≤ 8*(u*(u-2))^2 + (15968*u^2 + 16000*(D*u^2) + 64*u + 17 + 16*(-D)) := by
  rw [show 8*(u*(u-2))^2 + (15968*u^2 + 16000*(D*u^2) + 64*u + 17 + 16*(-D)) =
    (1-D)/2 * (8*(u*(u-2)-2)^2 + 1) +
    (1+D)/2 * (8*(u*(u-2))^2 + (32*u+1)^2 + 30944*u^2) by ring]
  have h₁ : 0 ≤ 1-D := sub_nonneg.mpr (abs_le.mp hD).2
  have h₂ : 0 ≤ 1+D := by linarith [(abs_le.mp hD).1]
  positivity
lemma corrected_prime (α : Quad) (hp : p.Prime) (hc : p.Coprime base) :
    0 ≤ 16 * square p + correction α p := by
  let u := OGP.wt data.k data.c p - 1
  have he : 16*square p + correction α p =
      ((8*(u*(u-2))^2 + (15968*u^2 + 16000*(α.val p*u^2) + 64*u + 17 + 16*(-α.val p)) : ℝ) : ℂ) := by
    simp only [correction,Pi.add_apply,Pi.smul_apply,source,signed,Pi.neg_apply,
      TwistLog.first_value hp hc,TwistLog.square_value hp hc,selected,ite_eq_left hp,
      plain,ite_eq_left hc,single_prime hp hc,u]
    simp only [nsmul_eq_mul]
    push_cast
    rw [α.cast_val]
    ring
  rw [he]
  exact Complex.nonneg_iff.mpr ⟨real_ineq _ _ (α.abs_val p),rfl⟩
lemma corrected_nonneg (α : Quad) (n : ℕ) :
    0 ≤ 16 * square n + correction α n := by
  by_cases hn : n.Prime
  · by_cases hc : n.Coprime base
    · exact corrected_prime α hn hc
    simp only [correction,Pi.add_apply,Pi.smul_apply,source,signed,Pi.neg_apply,
      TwistLog.first_bad hc,TwistLog.square_bad hc,selected,ite_eq_left hn,plain,
      ite_eq_right hc,clean_single_zero hc]
    simp
  simp [correction,source,signed,first,square,selected,hn]
lemma first_nonneg (n : ℕ) : 0 ≤ first n := by
  by_cases hn : n.Prime
  · by_cases hc : n.Coprime base
    · rw [TwistLog.first_value hn hc,← Complex.ofReal_one,← ofReal_sub,← ofReal_pow]
      exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
    rw [TwistLog.first_bad hc]
  simp [first,selected,hn]
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Count
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (Bounded liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open Mixed RealTwist
open scoped ComplexOrder
variable {A : ℝ}
lemma positive_continuation (ha : 0 ≤ a) (hb : ∀ n, ‖a n‖ ≤ A)
    (he : ∀ s : ℂ, 2 < s.re → F s = Complex.exp (LSeries a s))
    (hg : ∀ t ∈ Set.Icc σ 3, AnalyticAt ℂ F t) (hσ : σ ≤ 3) :
    1 ≤ F σ := by
  have hf := (LSeries_analyticOnNhd a (3:ℂ) (bounded_abs hb (by norm_num : 1 < (3:ℂ).re)))
  have hu := alternating_right (G:=LSeries a) ha (fun _ hs => bounded_sum hb hs)
    (fun _ _ => rfl) (by norm_num : (1:ℝ)<3)
  have hv : Alternating (fun s => F s-1) 3 := by
    have heq : F =ᶠ[𝓝 (↑(3:ℝ):ℂ)] (Complex.exp ∘ LSeries a) :=
      (isOpen_lt (continuous_const (y:=(2:ℝ))) Complex.continuous_re).eventually_mem
        (by norm_num : 2 < (↑(3:ℝ):ℂ).re) |>.mono fun _ hs => he _ hs
    intro n
    cases n with
    | zero =>
      have ht := (exp_coeff ha hb (by norm_num : (1:ℝ)<3)).1
      rw [iteratedDeriv_zero,heq.eq_of_nhds]
      simpa [ec,sub_nonneg] using ht
    | succ n =>
      rw [show (fun s => F s-1) = (fun s => -1+F s) by ext1;ring,
        iteratedDeriv_const_add (Nat.succ_pos n),heq.iteratedDeriv_eq]
      exact alt_exp (by simpa using hf) hu _
  have ht := propagate hσ (fun t ht => (hg t ht).sub analyticAt_const) hv 0
  simpa [sub_nonneg] using ht
theorem Track.count (h : Track σ a j k) (ha : 0 ≤ a) (hσ : σ ≤ 1) : j ≤ k := by
  by_contra! hlt
  obtain ⟨F,hF,hf⟩ := h.extension
  let G := fun s : ℂ => F s * (s-σ)^(j-k)
  have hG : ∀ t ∈ Set.Icc σ 3, AnalyticAt ℂ G t :=
    fun t ht => (hF t ht.1).mul ((analyticAt_id.sub analyticAt_const).pow _)
  have he (s : ℂ) (hs : 2 < s.re) : G s = Complex.exp (LSeries a s) := by
    have hn : s-σ ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h,ofReal_re] at hs;linarith)
    apply mul_right_cancel₀ (pow_ne_zero k hn)
    unfold G
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le,hf s hs,mul_comm]
  have hu := positive_continuation ha h.bound.choose_spec he hG (by linarith)
  have hz : G σ = 0 := by simp [G, Nat.sub_ne_zero_of_lt hlt]
  rw [hz] at hu
  have hv := hu.1
  norm_num at hv
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Aggregate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily
open TestFormula (RH)
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open scoped ComplexOrder
variable (B : TwistFamily.Band α k)
def pair (i j : B.I) := signal (B.first i j).chi + signal (B.second i j).chi
def total := ∑ i : B.I, ∑ j : B.I, pair B i j
def number := Fintype.card B.I ^ 2
lemma total_value (n : ℕ) : total B n =
    (B.mass n:ℂ) * first n + (number B:ℂ) * (2 * liftSquare square n) := by
  have h (i j : B.I) : pair B i j n =
      (B.joint i j n:ℂ)*first n + 2*liftSquare square n := by
    simp only [pair,Pi.add_apply,signal,source,TwistFamily.Band.joint,Complex.ofReal_add,Quad.cast_val]
    ring
  simp only [total,Finset.sum_apply,h,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,TwistFamily.Band.mass,Complex.ofReal_sum,number,
    Nat.cast_pow]
  ring
def net := (8:ℕ) • total B + number B • liftSquare (correction α)
lemma extra (α : Quad) (n : ℕ) :
    0 ≤ 16 * liftSquare square n + liftSquare (correction α) n := by
  unfold liftSquare
  split
  · exact corrected_nonneg _ _
  simp
lemma net_pos : 0 ≤ net B := by
  intro n
  change 0 ≤ net B n
  have hm : 0 ≤ (B.mass n:ℂ) := Complex.nonneg_iff.mpr ⟨B.mass_nn n,rfl⟩
  have hn : 0 ≤ (number B:ℂ) := by positivity
  rw [net,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,total_value,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  convert add_nonneg (mul_nonneg (show (0:ℂ) ≤ 8 by positivity)
    (mul_nonneg hm (first_nonneg n))) (mul_nonneg hn (extra α n)) using 1
  ring
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Lower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily
open TestFormula (RH)
open DirichletCharacter
variable {α β : Quad}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open scoped ComplexOrder
variable (B : TwistFamily.Band α k)
structure Fits : Prop where
  host : α.level ∣ base
  left (i j : B.I) : (B.first i j).level ∣ base
  right (i j : B.I) : (B.second i j).level ∣ base
variable {B}
lemma tracked_pair (hd : Wide) (rh : RH) (hα : α.level ≠ 1)
    (hf : Fits B) (hz : ¬ Stable (source α.chi)) (i j : B.I) :
    Track (1/2) (pair B i j) 0 (B.rank i j) := by
  unfold pair TwistFamily.Band.rank
  by_cases h : i = j
  · rw [TwistFamily.Band.first,dite_eq_left h,TwistFamily.Band.second,dite_eq_left h,
      ite_eq_left h,zero_add]
    exact joint hd rh hα hf.host hz
  rw [ite_eq_right h]
  have h₁ := B.first_ge h
  have h₂ := B.second_ge h
  exact (outside hd rh (by omega) (hf.left i j)).add (outside hd rh (by omega) (hf.right i j))
lemma tracked (hd : Wide) (rh : RH) (hα : α.level ≠ 1)
    (hf : Fits B) (hz : ¬ Stable (source α.chi)) :
    Track (1/2) (total B) 0 B.count := by
  have h (i : B.I) : Track (1/2) (∑ j, pair B i j) 0 (∑ j, B.rank i j) := by
    simpa using track_sum univ (pair B i) (fun _ => 0) (B.rank i)
      (fun j _ => tracked_pair hd rh hα hf hz i j)
  simpa [total,TwistFamily.Band.count] using track_sum univ
    (fun i => ∑ j, pair B i j) (fun _ => 0) (fun i => ∑ j, B.rank i j) (fun i _ => h i)
theorem lower (hd : Wide) (rh : RH) (hα : α.level ≠ 1)
    (hf : Fits B) (hz : ¬ Stable (source α.chi)) : 15/8 * B.size^2 ≤ (B.count:ℝ) := by
  have h := (tracked hd rh hα hf hz).smul 8
  have h' := (correction_track hd rh hα hf.host hz).smul (number B)
  have hi := (h.add h').count (net_pos B) (by norm_num)
  have hc : 15 * number B ≤ 8 * B.count := by omega
  have hh : 15 * B.size^2 ≤ 8 * (B.count:ℝ) := by
    unfold number at hc
    unfold TwistFamily.Band.size
    exact_mod_cast hc
  linarith
theorem forced (hd : Wide) (rh : RH) (hα : α.level ≠ 1)
    (hf : Fits B) (hb : (B.count:ℝ) < 15/8 * B.size^2) : Stable (source α.chi) :=
  Classical.byContradiction (fun hz => hb.not_ge (lower hd rh hα hf hz))
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Select
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open TwistFamily
open TestFormula (RH)
open DirichletCharacter
variable {α β : Quad}
open Quartic.Axis (Stable)
open TwistLog (signal source first square)
open scoped ComplexOrder
variable (B : TwistFamily.Band α k)
lemma select_level (D : Quartic.Datum) :
    ∃ ℒ : Setting D, @Wide D ℒ ∧ @Fits k α D ℒ B := by
  obtain ⟨T,hT⟩ := exists_nat_gt ((4*8192:ℝ)^4)
  let f := fun i j => (B.first i j).level + (B.second i j).level
  let N := T + α.level + ∑ i, ∑ j, f i j
  have hl (i j : B.I) : f i j ≤ N := by
    refine (single_le_sum (f:=f i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ?_
    refine (single_le_sum (f:=fun u => ∑ v, f u v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ?_
    exact Nat.le_add_left _ _
  have hh := D.form.level
  let ℒ : Setting D :=
    ⟨16*D.L^2*N.factorial,mul_pos (by positivity) (Nat.factorial_pos _),dvd_mul_right _ _⟩
  have hg (n : ℕ) (hn : 0 < n) (hm : n ≤ N) : n ∣ ℒ.B :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hn hm) _
  refine ⟨ℒ,fun p hp hu => hg p hp.pos ?_, hg _ α.pos ?_,fun i j =>
    hg _ (B.first i j).pos ((Nat.le_add_right _ _).trans (hl i j)),fun i j =>
    hg _ (B.second i j).pos ((Nat.le_add_left _ _).trans (hl i j))⟩
  · exact (Nat.cast_lt.mp (hu.trans hT)).le.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
theorem seed (rh : RH) (D : Quartic.Datum) (hα : α.level ≠ 1) :
    ∃ ℒ : Setting D, @Wide D ℒ ∧ Stable (@source D ℒ _ α.chi) := by
  obtain ⟨k,B,_,hb⟩ := small_family rh α
  obtain ⟨ℒ,hd,hf⟩ := select_level B D
  let _ : Setting D := ℒ
  exact ⟨ℒ,hd,forced hd rh hα hf hb⟩
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open TwistFamily (Quad)
open TestFormula (RH)
open Quartic Quartic.Axis
variable {α : Quad} {ψ : DirichletCharacter ℂ q}
variable (D : Quartic.Datum)
def variance (n : ℕ) := if n.Prime then 1 + packetTerm D n else 0
lemma variance_at (hn : Square.good D n) :
    variance D n = (OGP.wt D.k D.c n-1)^2 := by
  rw [variance,ite_eq_left hn.1,packet_at _ hn,add_sub_cancel]
  rfl
lemma variance_range (n : ℕ) : 0 ≤ variance D n ∧ variance D n ≤ 16 := by
  by_cases hn : Square.good D n
  · rw [variance,ite_eq_left hn.1,packet_at _ hn,add_sub_cancel]
    have hh : (Square.core D n)^2 ≤ 4 := by nlinarith [Square.core_le _ hn,Square.core_nonneg D n]
    have ht := sq_nonneg (Square.core D n)
    constructor
    · exact sq_nonneg _
    nlinarith
  rw [variance,packetTerm,away_level _ _ _ hn,away_level _ _ _ hn]
  split <;> norm_num
lemma variance_bound (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖Axis.weighted (variance D) ψ n‖ ≤ 16 := by
  rw [Axis.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (variance_range D n).1]
  exact (mul_le_of_le_one_right (variance_range D n).1 (ψ.norm_le_one _)).trans (variance_range _ _).2
lemma real_primitive [NeZero q] (he : ψ^2=1) (hp : ψ ≠ 1) :
    ∃ α : Quad, α.level ≠ 1 ∧ ∀ n : ℕ, n.Coprime q → α.chi n = ψ n := by
  have hh : ψ.primitiveCharacter^2 = 1 := by
    apply changeLevel_injective ψ.conductor_dvd_level
    rw [map_pow,ψ.changeLevel_primitiveCharacter,he,map_one]
  refine ⟨⟨ψ.conductor,Nat.pos_of_ne_zero ψ.conductor_ne_zero,ψ.primitiveCharacter,
    ψ.primitiveCharacter_isPrimitive,hh⟩,fun h => hp (eq_one_iff_conductor_eq_one.mpr h),
    fun n hn => ?_⟩
  simpa using ψ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
theorem fixed (rh : RH) [NeZero q] (he : ψ^2=1) (hp : ψ ≠ 1) :
    Stable (Axis.weighted (variance D) ψ) := by
  obtain ⟨α,hα,hv⟩ := real_primitive he hp
  obtain ⟨ℒ,hd,hs⟩ := seed rh D hα
  let _ : Setting D := ℒ
  obtain ⟨A,ha⟩ := source_bound hd α
  refine hs.change (S:=(base*q).primeFactors)
    (fun n hn => Nat.prime_of_mem_primeFactors hn) ha (variance_bound D ψ) (fun n hn => ?_)
  by_cases h : n.Prime
  · have hu : n.Coprime (base*q) := h.coprime_iff_not_dvd.mpr fun hv =>
      hn (Nat.mem_primeFactors.mpr ⟨h,hv,(Nat.mul_pos base_pos (NeZero.pos _)).ne'⟩)
    have hc := hu.of_dvd_right (dvd_mul_right _ _)
    have hl : D.L ∣ base := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) base_level
    have hg : Square.good D n := ⟨h,h.coprime_iff_not_dvd.mp (hc.of_dvd_right hl)⟩
    rw [Axis.weighted,variance_at D hg,TwistLog.source,TwistLog.first_value h hc,
      hv _ (hu.of_dvd_right (dvd_mul_left _ _)),mul_comm,ofReal_pow,ofReal_sub,ofReal_one]
    rfl
  simp [TwistLog.source,TwistLog.first,GLPrime.Line.Series.selected,h,Axis.weighted,variance]
end GLPrime.Eisen.Higher.Family
end
end

-- Fourth.Coated
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
variable {r₀ b : ℕ}
lemma inflate (hr : 0 < r₀) {f : ℕ → ℂ} {g : Bool} (hc : 0 ≤ C)
    (h : Coated f g Square.width C (r₀*b)) :
    Coated f g Square.width (C*(Real.log r₀+1)) b := by
  obtain ⟨G,hg,he⟩ := h
  refine ⟨G,fun s hs => ⟨(hg _ hs).1,(hg _ hs).2.trans (Real.exp_le_exp.mpr ?_)⟩,he⟩
  have ht : Real.log (((r₀*b:ℕ):ℝ)+1) ≤ Real.log r₀ + Real.log (b+1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by
      rw [Nat.cast_mul];linarith [show (1:ℝ) ≤ r₀ by exact_mod_cast hr])
  have hu := le_mul_of_one_le_right (Real.log_natCast_nonneg r₀) (toll_base b s.im)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold toll at hu ⊢
  linarith
variable (m₀ : Datum)
lemma match_variance (ψ : DirichletCharacter ℂ q)
    (hr : 0 < r₀) (hl : m₀.L ∣ r₀) (hq : 0 < q)
    (n : ℕ) (hn : n ∉ (r₀*q).primeFactors) :
    selected (coeffs m₀ (inflated r₀ ψ)) n = Axis.weighted (variance m₀) ψ n := by
  by_cases hp : n.Prime
  · have hc := hp.coprime_iff_not_dvd.mpr fun hh =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,hh,(mul_pos hr hq).ne'⟩)
    have hd : Square.good m₀ n := ⟨hp,hp.coprime_iff_not_dvd.mp
      (hc.of_dvd_right (hl.trans (dvd_mul_right r₀ q)))⟩
    have he : inflated r₀ ψ n = ψ n := Series.base_unit hc ψ
    rw [Square.selected_on _ _ hp,he,Axis.weighted,variance_at m₀ hd,Square.p₂,mul_comm]
    rfl
  simp [selected,Axis.weighted,variance,hp]
lemma coatable [NeZero q] (hp : Square.Clean q) (hi : Select.Suitable m₀ q)
    (hc : 0 < C) (hf : Covered (Square.regular m₀ ψ) Square.width C q)
    (he : ∀ s : ℂ, 1 < s.re → Square.regular m₀ ψ s = (s-1)*LSeries (coeffs m₀ ψ) s)
    (hψ : ψ^2 = 1) :
    Coated (selected (coeffs m₀ ψ)) (decide (ψ=1)) Square.width
      (2*C+(Square.width/2)⁻¹+Series.budget 16) q := by
  let e := decide (ψ=1)
  have ha := square_euler m₀ hp ψ
  have hv : e = false → Square.regular m₀ ψ 1 = 0 := by
    intro h
    refine Outer.no_residue m₀ ψ hi ?_
    rw [show 3=2+1 by rfl,pow_succ,hψ,one_mul]
    exact of_decide_eq_false h
  have hg := reduce_covered hf hc.le hv
  refine ⟨_,hg.mul (ha.remove (by linarith [Square.width_small])),fun s hs => ?_⟩
  rw [Pi.mul_apply,reduce_eq (G:=LSeries (coeffs m₀ ψ)) hv hs (he s hs),
    ha.expansion hs,Function.comp_apply,Pi.neg_apply,mul_assoc,← Complex.exp_add]
  congr 2
  abel
theorem coated_variance : ∃ d C : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q, ψ^2 = 1 →
      Coated (Axis.weighted (variance m₀) ψ) (decide (ψ=1)) d C q := by
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  let B := 2*C+(Square.width/2)⁻¹+Series.budget 16
  have hw := Square.width_pos
  have hs : Square.width ≤ 1/4 := by linarith [Square.width_small]
  have hB : 0 < B := by have := budget_nn 16; unfold B; positivity
  refine ⟨Square.width,B*(Real.log r₀+1)+2*(Real.log r₀+1)*(16+16),hw,hs,?_,?_⟩
  · have := Real.log_natCast_nonneg r₀;positivity
  intro q hq ψ he
  let _ : NeZero (r₀*q) := ⟨(Nat.mul_pos hr hq).ne'⟩
  obtain ⟨hi,hp⟩ := h q
  let θ := inflated r₀ ψ
  obtain ⟨hf,hf'⟩ := hc θ hi
  have he' : θ^2 = 1 := by unfold θ inflated;rw [← map_pow,he,map_one]
  have hu := inflate hr hB.le (coatable m₀ hp hi hC hf hf' he')
  have hh : θ = 1 ↔ ψ = 1 := DirichletCharacter.changeLevel_eq_one_iff _
  rw [show decide (θ = 1) = decide (ψ = 1) by simp [hh]] at hu
  exact hu.change hs hr hq (square_euler m₀ hp θ).bounded (variance_bound m₀ ψ)
    (match_variance m₀ ψ hr hl hq)
end GLPrime.Eisen.Fourth
end
end

-- Fourth.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
variable (m₀ : Datum)
lemma polar : Polar (variance m₀) := by
  let ψ := (1 : DirichletCharacter ℂ 1)
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  let _ : NeZero (r₀*1) := ⟨by simp [hr.ne']⟩
  let θ := inflated r₀ ψ
  obtain ⟨hi,hp⟩ := h 1
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  obtain ⟨hf,he⟩ := hc θ hi
  have ht : θ = 1 := (DirichletCharacter.changeLevel_eq_one_iff _).mpr rfl
  have hv : InStrip Square.width 1 := by
    simp only [InStrip,Complex.one_re]
    constructor <;> linarith [Square.width_pos]
  have hy : Peak (coeffs m₀ θ) :=
    ⟨Square.regular m₀ θ,(hf 1 hv).1,by rw [ht];exact Rise.principal_nonzero _ hi,he⟩
  have hu := square_euler m₀ hp θ
  obtain ⟨F,hf',hn,hv'⟩ := hy.erase hu
  let S := (r₀*1).primeFactors
  let a := selected (coeffs m₀ θ)
  let b := Axis.weighted (variance m₀) ψ
  have hs : ∀ p ∈ S, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors h
  have hh : AnalyticAt ℂ (Complex.exp ∘ diff S a b) 1 := (diff_analytic hs _ _ _).cexp
  refine ⟨_,hf'.mul hh,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hh => ?_⟩
  rw [Pi.mul_apply,hv' s hh,Function.comp_apply,change_eq hh hs hu.bounded
    (variance_bound m₀ ψ) (match_variance m₀ ψ hr hl one_pos),
    mul_assoc,← Complex.exp_add,add_sub_cancel]
  rfl
theorem system_variance (rh : Higher.TestFormula.RH) :
    ∃ d C : ℝ, RealTwist.TransformSystem (variance m₀) d C := by
  obtain ⟨d,C,hd,h,hC,hv⟩ := coated_variance m₀
  refine ⟨d,C,hd,h,hC,fun n => (variance_range _ n).1,fun n => (variance_range _ n).2,
    fun n hn => by simp [variance,hn],fun {q} hq => hv q hq,?_⟩
  intro q hq ψ he hp
  let _ : NeZero q := ⟨hq.ne'⟩
  exact Higher.Family.fixed m₀ rh he hp
end GLPrime.Eisen.Fourth
end
end

-- Fourth.Secure
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma variance_decomposition (m₀ : Datum) (ψ : DirichletCharacter ℂ q) :
    Axis.weighted (variance m₀) ψ = selected (plain ψ) + Axis.weighted (packetTerm m₀) ψ := by
  ext1 n
  by_cases hn : n.Prime
  · simp [Axis.weighted,variance,hn,selected,plain,add_mul]
  have hh : ¬Square.good m₀ n := fun h => hn h.1
  simp [Axis.weighted,variance,hn,selected,packetTerm,away_level _ _ _ hh]
lemma project_variance (m₀ : Datum) (ψ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    project (Axis.weighted (variance m₀) ψ) t n =
      project (selected (plain ψ)) t n + project (Axis.weighted (packetTerm m₀) ψ) t n := by
  simp only [variance_decomposition,project,Pi.add_apply,add_mul,Complex.add_re]
def Secured (m₀ : Datum) (X : ℝ) :=
  ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Circle.cut X →
    ∀ ψ : DirichletCharacter ℂ q, ψ^2=1 → ψ ≠ 1 →
    ∀ t : ℝ, |t| ≤ 1000*width X →
    Upper (test (width X)) (fun n => -1*project (Axis.weighted (variance m₀) ψ) t n) (100*funds X)
lemma secured (rh : Higher.TestFormula.RH) (m₀ : Datum) : ∀ᶠ X : ℝ in atTop, Secured m₀ X := by
  obtain ⟨d,C,hh⟩ := system_variance m₀ rh
  filter_upwards [choose_size _ (hh.siegel (polar m₀)),Axis.ready (by norm_num : (0:ℝ)<1)]
    with X h hr q inst hq ψ he hp t ht
  obtain ⟨j,hj,hj',h₁,h₂⟩ := h
  have hd := hr.size.width_pos
  have hy : 0 ≤ log X := by linarith [hr.size.log_large]
  have hh' := hj (allowed_cut hj' hy h₂ hq) ψ he hp
  have hw : ‖point (test (width X)) t-1‖ ≤ (RealTwist.size j ^ 40)⁻¹ := by
    refine (center_arg hd ht).trans ?_
    rw [← one_div,le_div_iff₀ (pow_pos (size_pos j) _)]
    linarith only [mul_le_mul_of_nonneg_left (size_funds h₁) hd.le,hr.cap]
  refine (mass_test hh he hp hd (hh' _ hw)).mono ((pow_le_pow_right₀ ?_ (by decide : 27 ≤ 40)).trans
    (size_funds h₁))
  linarith [size_ge (by omega : 0 < j)]
lemma near_guard {ψ : DirichletCharacter ℂ q} [NeZero q]
    (hs : Secured m₀ X) (hq : (q:ℝ) ≤ Circle.cut X)
    (he : ψ^2=1) (hp : ψ ≠ 1) (ht : |t| ≤ 1000*width X)
    (hd : 0 < width X) (hc : width X * funds X ≤ 1/1000000000)
    (hu : Upper (test (width X)) (project (selected (plain ψ)) t) (325500*funds X)) :
    Guard (Axis.weighted (packetTerm m₀) ψ) t (width X) := by
  have hv := ((hs hq ψ he hp t ht).add hu).mul (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨_,hv.mono ?_,fun n => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  rw [project_variance]
  linarith
end GLPrime.Eisen.Fourth
end
end

-- Fourth.Region
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
def passes (m₀ : Datum) (C : ℝ) (ψ : DirichletCharacter ℂ q) :=
  admissible ψ ∨ Flexible (Axis.weighted (packetTerm m₀) ψ) C 0 4 q
theorem region (rh : Higher.TestFormula.RH) (m₀ : Datum) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, passes m₀ L ψ → passes m₀ L (ψ^2) → ψ ≠ 1 →
        Good (Axis.weighted (packetTerm m₀) ψ) (height X) (width X) (funds X) := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rot_bound
  obtain ⟨B,hB,hb⟩ := ordinary_flexible
  obtain ⟨C,h⟩ := family_packet m₀
  have hC := h.gt
  have hmod := @h.regular
  let K := A+B+C+D+L
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [Axis.ready hk,secured rh m₀,Law.Trunc.ready] with X hx hg hy q hq hq' ψ had hψ hp
  have ht := hq'.trans (cut_le hy)
  have hh := hx.size
  let _ : NeZero q := ⟨hq.ne'⟩
  have hc' : C ≤ K := by unfold K;linarith
  have h₀ := hx.paid hk
  have hδ := hh.width_pos
  have hη : width X * funds X ≤ 1/100000000 := by linarith [hx.cap]
  have hE {q : ℕ} (h : 0 < q) (hu : (q:ℝ) ≤ limitQ X^2) (ψ : DirichletCharacter ℂ q) (ha : passes m₀ L ψ) :
      Extension (Axis.weighted (packetTerm m₀) ψ) (2*(height X+1)) (funds X) := by
    rcases ha with ha|ha
    · refine (hmod h ψ ha).localize fun t h' => ?_
      rw [Line.cost,pow_zero,mul_one]
      exact hx.lower hc' hu h'
    refine ha.localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower (show L ≤ K by unfold K;linarith) hu h'
  refine (hE hq ht ψ had).good (h.bound _) (by linarith [hh.height_large]) hδ hh.small hη ?_
  intro t h₁
  have h₂ : |2*t| ≤ 2*(height X+1) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₃ : |t| ≤ 2*(height X+1) := by linarith [abs_nonneg t]
  by_cases hw' : Away (ψ^2) (2*t) (width X)
  · have hw : Away ψ t (width X) := Or.inl hp
    have hZ := hE (q:=1) one_pos (by simpa using one_le_pow₀ hh.lo (n:=2)) 1 (Or.inl (Or.inl rfl))
    have hI := hE hq ht (ψ^2) hψ
    have hD' : D ≤ K := by unfold K;linarith
    have hs : Upper (test (width X)) (fun _ => 1) (1/(20*width X)+funds X) := by
      have he := test_gt hδ
      refine ⟨_,by simpa only [hasMoment,mul_one] using (weights he).hasSum,
        (hW _ he (by linarith [test_le hh.small])).trans ?_⟩
      rw [test,add_sub_cancel_left]
      exact add_le_add le_rfl (by unfold K at h₀;linarith)
    exact away_guard (packetTerm m₀) ψ h.below hδ hx.cap hs
      (hZ.upper (h.bound _) hδ hh.small hη (by rw [abs_zero];linarith [hh.height_large]))
      ((hd _ _ _ hδ hh.small hw).mono (add_le_add le_rfl (hx.lower hD' ht h₃)))
      ((hd _ _ _ hδ hh.small hw').mono (add_le_add le_rfl (hx.lower hD' ht h₂)))
      (hI.upper (h.bound _) hδ hh.small hη h₂)
  have he : ψ^2=1 := by by_contra he;exact hw' (Or.inl he)
  have hl : |t| ≤ 1000*width X := by
    by_contra! hl
    exact hw' (both_away ψ hl.le).2
  have hj : Extension (selected (plain ψ)) (2*(height X+1)) (funds X) := by
    refine (hb ψ hp).localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower (show B ≤ K by unfold K;linarith) ht h'
  exact near_guard hg hq' he hp hl hδ hx.cap (hj.upper (ordinary_bound ψ) hδ hh.small hη h₃)
end GLPrime.Eisen.Fourth
end
end

-- Fourth.Pole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
def Clear (m₀ : Datum) (ψ : DirichletCharacter ℂ q) :=
  ∀ r : ℕ, 0 < r → ∀ [NeZero (r*q)], Select.Suitable m₀ (r*q) → Square.Clean (r*q) →
    inflated r ψ ≠ 1 → Square.regular m₀ (inflated r ψ) 1 = 0
def Allowed (m₀ : Datum) (ψ : DirichletCharacter ℂ q) :=
  Clear m₀ ψ ∧ Clear m₀ (ψ^2)
variable (m₀ : Datum)
open Square
theorem controlled :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 0 < b → ∀ ψ : DirichletCharacter ℂ b,
      Clear m₀ ψ → Rigid (packet4 m₀ ψ) K 4 b := by
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  let B := 2*C+(Square.width/2)⁻¹+9034+Series.budget 1+Series.budget 16
  have hw := Square.width_pos
  have hB : 0 ≤ B := by have := budget_nn 1; have := budget_nn 16; unfold B; positivity
  let D := B*(Real.log r₀+1) + 2*(Real.log r₀+1)*(8+17)
  have hD : 0 ≤ D := by have := Real.log_natCast_nonneg r₀; unfold D; positivity
  refine ⟨(2*D+4*8/Square.width+1)/Square.width,by positivity,?_⟩
  intro b hb ψ hs
  let _ : NeZero (r₀*b) := ⟨(Nat.mul_pos hr hb).ne'⟩
  obtain ⟨hi,hp⟩ := h b
  let θ := inflated r₀ ψ
  obtain ⟨hf,he⟩ := hc θ hi
  have hm := ratio_from_zero hp hC hf he (fun hn =>
    hs r₀ hr hi hp hn)
  have hg (n : ℕ) :
      ‖(selected (coeffs m₀ θ)-selected (plain θ)) n‖ ≤ 17 := by
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add ((square_euler m₀ hp θ).bounded n)
      ((plain_euler hp θ).bounded n)).trans (by norm_num))
  have hu := (inflate_model hr hB hm).change (by linarith [Square.width_small]) hr hb hg
    (packet_bound m₀ ψ) (match_packet m₀ ψ hr hl hb)
  have hz (n : ℕ) (hn : ¬n.Prime) : packet4 m₀ ψ n = 0 := by simp [packet4,values,Satake.sym,hn]
  exact hu.rigid hw (by linarith [Square.width_small]) hD (packet_bound m₀ ψ) hz
    (by rw [pow_zero,mul_one,mul_div_cancel₀ _ hw.ne'])
theorem region_allowed (rh : Higher.TestFormula.RH) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, Allowed m₀ ψ → ψ ≠ 1 →
        Good (Axis.weighted (packetTerm m₀) ψ) (height X) (Line.width X) (funds X) := by
  obtain ⟨C,hC,hc⟩ := controlled m₀
  filter_upwards [region rh m₀ C hC] with X hh q hq ht ψ ha hp
  have h (ψ : DirichletCharacter ℂ q) (he : Clear m₀ ψ) : passes m₀ C ψ := by
    right
    rw [matches_packet]
    simpa only [Flexible,Line.cost,pow_zero,mul_one] using (hc q hq ψ he).flex
  exact hh hq ht ψ (h _ ha.1) (h _ ha.2) hp
end GLPrime.Eisen.Fourth
end
end

-- Fourth.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma nonprincipal (m₀ : Datum) (rh : Higher.TestFormula.RH) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, Allowed m₀ ψ → ψ ≠ 1 → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖sums m₀.L m₀.k m₀.c 4 ψ n‖ ≤ 2*(X/(limitQ X)^8) := by
  obtain ⟨_,hh⟩ := family_packet m₀
  filter_upwards [setup,region_allowed m₀ rh,RealTwist.nonprincipal m₀]
    with X hx hr h₂ q hq ht ψ ha hp n hn
  have hv := Good.prefix_bound hx hn (fun i => (hh.bound ψ i).trans
    (by linarith [hx.log_large])) (hr hq ht ψ ha hp)
  rw [matches_packet] at hv
  rw [fourth_difference]
  exact (norm_sub_le _ _).trans ((add_le_add hv (h₂ hq ht ψ hp n hn)).trans_eq (by ring))
lemma coeff_limit (θ : ℕ → ℝ) (hx : Setup X) (hr : Law.Trunc.Ready X)
    (hn : (n:ℝ) ≤ X) (hp : p ∈ GLPrime.good N (n:ℝ)) :
    ‖Circle.coeff θ 4 p‖ ≤ limitQ X := by
  obtain ⟨hp',hd,hpn⟩ := (mem_good (by positivity)).mp hp
  refine (Circle.coeff_X θ 4 hr.base ((mem_good hr.base.pos.le).mpr
    ⟨hp',hd,hpn.trans hn⟩)).trans ?_
  push_cast
  exact le_trans (by nlinarith [hx.log_large]) hx.saves
def Represents (k : ℕ) (f : ℕ → ℂ) (D : Datum) :=
  D.k = k ∧ ∀ᶠ p : ℕ in atTop, p.Prime → D.c p = f p
theorem angle_nonprincipal (rh : Higher.TestFormula.RH) (hf : Form N k ξ f)
    (ht : Angles k ξ f ζ θ) (hm : Represents k f m₀) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, Allowed m₀ ψ → ψ ≠ 1 → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * Circle.coeff θ 4 p‖ ≤ 3*(X/(limitQ X)^8) := by
  obtain ⟨rfl,h⟩ := hm
  have he : ∀ᶠ p in atTop, Nat.Prime p → f p = m₀.c p ∧ ¬p ∣ N ∧ ¬p ∣ m₀.L := by
    filter_upwards [h,eventually_gt_atTop N,eventually_gt_atTop m₀.L] with p hp hi ha h'
    exact ⟨(hp h').symm,Nat.not_dvd_of_pos_of_lt hf.level hi,
      Nat.not_dvd_of_pos_of_lt m₀.form.level ha⟩
  obtain ⟨D,_,hd⟩ := adjust he 4 m₀.k
  filter_upwards [absorb D,nonprincipal m₀ rh] with X hD hh q hq hu ψ ha hp n hy
  have hv : ‖sums N m₀.k f 4 ψ n‖ ≤ 3*(X/(limitQ X)^8) := by
    refine (norm_le_norm_sub_add _ (sums m₀.L m₀.k m₀.c 4 ψ n)).trans ?_
    linarith only [hd ψ n,hD,hh hq hu ψ ha hp n hy]
  rw [sums,Satake.sym_eq ht,← rotated_sum] at hv
  simpa only [Line.rotated,show 4 % 2=0 by decide,pow_zero,one_mul] using hv
end GLPrime.Eisen.Fourth
end
end

-- Fourth.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fourth
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open RealTwist
open Higher.Family (variance variance_at variance_bound variance_range)
open Square (plain coeffs reduce reduce_eq reduce_covered square_euler large_modulus regular_covered)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
theorem permitted (rh : Higher.TestFormula.RH) (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hm : Represents k f m₀) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, Allowed m₀ ψ → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * Circle.coeff θ 4 p‖ ≤ 4*(X/(limitQ X)^8) := by
  filter_upwards [angle_nonprincipal rh hf ht hm,angle_estimate hf hn ht,setup,Law.Trunc.ready]
    with X h₁ h₂ hx hr q hq hu ψ hψ n hy
  have hh := hx.tiny hr
  have hj := q_pos X
  by_cases he : ψ = 1
  · subst ψ
    have hv := h₂ (q:=1) one_pos (by simpa using one_le_pow₀ hx.lo (n:=2)) 1
      (Or.inl ⟨rfl,rfl⟩) n hy 4 (Or.inr rfl)
    have hv' : ‖∑ p ∈ GLPrime.good N (n:ℝ), Circle.coeff θ 4 p‖ ≤ 3*(X/(limitQ X)^8) := by
      simpa only [one_at,one_mul,Circle.coeff] using hv
    have hd := principal_change (f:=Circle.coeff θ 4) (S:=GLPrime.good N (n:ℝ)) hq
      (fun _ hp => (mem_filter.mp hp).2.1) hj.le (fun _ => coeff_limit θ hx hr hy)
    have hb := (mul_le_mul_of_nonneg_right (hu.trans (cut_le hr)) hj.le).trans
      ((le_of_eq (pow_succ _ 2).symm).trans hh)
    refine (norm_le_norm_sub_add _ (∑ p ∈ GLPrime.good N (n:ℝ), Circle.coeff θ 4 p)).trans ?_
    linarith only [hd,hb,hv']
  exact (h₁ hq hu ψ hψ he n hy).trans (by linarith [(pow_pos hj 3).trans_le hh])
def Complete (m₀ : Datum) := ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q), Clear m₀ ψ
open GLPrime.Circle
theorem on_progressions (rh : Higher.TestFormula.RH) (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hm : Represents k f m₀) (ha : Complete m₀) :
    ∀ᶠ X : ℝ in atTop, OnProgressions N (Circle.coeff θ 4) X (cut X) (X/log X^26) := by
  filter_upwards [permitted rh hf hn ht hm,setup,Law.Trunc.ready] with X hu hx hr q hq hy i hi n hv
  have hh := (Nat.le_floor_iff hr.base.pos.le).mp hv
  refine le_trans ?_ (to_cut hx hr)
  by_cases hc : i.Coprime q
  · exact reduced_bound hq hi hc (fun ψ => hu hq hy ψ ⟨ha _,ha _⟩ n hh)
  have hj := q_pos X
  refine (nonunit_bound hq hc (fun _ hp => (mem_filter.mp hp).2.1) hj.le
    (fun _ => coeff_limit θ hx hr hh)).trans ?_
  have hb := (mul_le_mul_of_nonneg_right (hy.trans (cut_le hr)) hj.le).trans
    ((le_of_eq (pow_succ _ 2).symm).trans (hx.tiny hr))
  exact hb.trans (by linarith [(pow_pos hj 3).trans_le (hx.tiny hr)])
theorem rms_fourth (rh : Higher.TestFormula.RH) (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hm : Represents k f m₀) (ha : Complete m₀) :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
      energy N θ X g 4 ≤ 10000*X^3/log X := by
  filter_upwards [on_progressions rh hf hn ht hm ha,Law.Trunc.ready,total_bound,rest_eventually]
    with X hp hr h₁ h₂ g hg
  rw [show (10000:ℝ) = 400*((↑(4:ℕ):ℝ)+1)^2 by norm_num]
  refine Circle.combine hr.base (h₁ N) (θ:=θ) (m:=4) (fun x => ?_) hg (fun i hi => h₂ N i g hi hg)
  by_cases hu : Major X (cut X) x
  · exact Or.inl (major hr.base hu hp)
  exact Or.inr (minor hr.base hu hg)
end GLPrime.Eisen.Fourth
end
end

-- Compare.Exclude
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
open OGP (Form)
variable {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
theorem no_matches (hf : Form N k χ a) (h : Matches K k a) : False := by
  have : IsTotallyComplex K := h.imaginary
  obtain ⟨q,inst,hq,hd,he⟩ := h.incomplete hf
  exact incompatible h.rank (RealTwist.reflected hf hd hq
    (ψ:=(1:DirichletCharacter ℂ q)) (by simp)) hf.weight q he
theorem no_exception (hf : Form N k χ a) : ¬ Eich.Exceptional N k χ a := by
  intro h
  obtain ⟨K,hK,nK,hm⟩ := of_exceptional hf h
  exact no_matches hf hm
open GLPrime.Eisen.Quartic
variable {D : Datum} {ψ : DirichletCharacter ℂ q}
theorem no_cubic_residue [NeZero q] (hi : Select.Suitable D q) (h : ψ^3 = 1) (hn : ψ ≠ 1) :
    Square.regular D ψ 1 = 0 := by
  rcases Nat.even_or_odd D.k with hk|hk
  · exact Coeff.even_no_residue hi hk hn
  · by_contra hr
    exact no_exception D.form (Eich.exceptional_of_residue hi hk h hn hr)
theorem no_residue [NeZero q] (hi : Select.Suitable D q) (hn : ψ ≠ 1) :
    Square.regular D ψ 1 = 0 := by
  by_cases h : ψ^3 = 1
  · exact no_cubic_residue hi h hn
  exact Outer.no_residue D ψ hi h
theorem all_clear (D : Datum) : Fourth.Complete D := by
  intro q ψ r _ inst hi _ hn
  exact no_residue hi hn
end GLPrime.RankComparison
end
end

-- Fricke.Basic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
def invPoint (B : ℕ) (z : ℂ) := -1/((B:ℂ)^2*z)
def flip (B k : ℕ) (f : ℕ → ℂ) (z : ℂ) := series f (invPoint B z) / (B*z)^k
lemma nz (hz : 0 < z.im) : z ≠ 0 := fun h => by simp [h] at hz
lemma inv_im (B : ℕ) : (invPoint B z).im = z.im / ‖(B:ℂ)*z‖^2 := by
  rw [invPoint,show -(1:ℂ)/((B:ℂ)^2*z) = (-1/z)/(B:ℂ)^2 by ring,
    ← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.div_im,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [neg_im,one_im,neg_zero,neg_re,one_re]
  ring
lemma inv_pos [NeZero B] (hz : 0 < z.im) : 0 < (invPoint B z).im := by
  rw [inv_im]
  exact div_pos hz (sq_pos_of_pos (norm_pos_iff.mpr
    (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne B)) (nz hz))))
lemma moderate [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f) :
    ∃ C, Moderate k C (flip B k f) := by
  obtain ⟨C,h⟩ := form_bound hf
  have hn : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  refine ⟨C,h.pos,fun z hz => ?_,fun z hz => ?_⟩
  · have hd : DifferentiableAt ℂ (invPoint B) z :=
      (by fun_prop : DifferentiableAt ℂ (fun _ : ℂ => -(1:ℂ)) z).div (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => (B:ℂ)^2*t) z)
        (mul_ne_zero (pow_ne_zero _ hn) (nz hz))
    have he : DifferentiableAt ℂ (fun t : ℂ => ((B:ℂ)*t)^k) z := by fun_prop
    exact ((h.holo _ (inv_pos hz)).comp _ hd).div he (pow_ne_zero _ (mul_ne_zero hn (nz hz)))
  have hh := h.growth _ (inv_pos (B:=B) hz)
  rw [inv_im,Real.div_rpow hz.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    show ((2:ℕ):ℝ)*(k/2)=k by push_cast;ring,Real.rpow_natCast] at hh
  rw [← mul_div_assoc] at hh
  rw [flip,norm_div,norm_pow,div_mul_eq_mul_div]
  exact hh
lemma one_at {w d u v : ℤ} (he : u*d-v*w=1) (hw : (N:ℤ) ∣ w) :
    (1:DirichletCharacter ℂ N) (d:ZMod N) = 1 := by
  have h := char_unit (1:DirichletCharacter ℂ N) he hw
  by_cases ht : IsUnit (d:ZMod N)
  · exact MulChar.one_apply ht
  rw [MulChar.map_nonunit _ ht,norm_zero] at h
  exact False.elim (zero_ne_one h)
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Rule
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
lemma plain_rule (hf : Form N k (1:DirichletCharacter ℂ N) f)
    {a b c d : ℤ} (he : a*d-b*c=1) (hw : (N:ℤ) ∣ c) (hz : 0 < z.im) :
    series f (((a:ℂ)*z+b)/(c*z+d)) = ((c:ℂ)*z+d)^k * series f z := by
  rw [hf.modular _ _ _ _ he hw z hz,one_at he hw,one_mul]
set_option maxHeartbeats 800000 in
lemma rule [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f) (hd : N ∣ B^2) :
    Rule (B^2) k (neb (1 : DirichletCharacter ℂ (B^2))) (flip B k f) := by
  intro a b c d h hw z hz
  rw [neb,one_at h hw,one_mul]
  obtain ⟨r,rfl⟩ := hw
  push_cast at h ⊢
  have hh : d*a-(-r)*(-b*(B:ℤ)^2)=1 := by linear_combination h
  have hw' : (N:ℤ) ∣ -b*(B:ℤ)^2 :=
    dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hq := plain_rule hf hh hw' (inv_pos (B:=B) hz)
  push_cast at hq
  have hb : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hn := nz hz
  have hn₁ := raw_ne h hz
  have hn₂ := nz (raw_pos h hz)
  push_cast at hn₁ hn₂
  have hu : (a:ℂ)*z+b ≠ 0 := fun e => hn₂ (by rw [e,zero_div])
  have hd' : -↑b*(B:ℂ)^2*invPoint B z+a = (a*z+b)/z := by
    rw [invPoint]
    field_simp
    ring
  have he : invPoint B ((a*z+b)/(B^2*(r:ℂ)*z+d)) =
      (d*invPoint B z + -↑r) / (-↑b*(B:ℂ)^2*invPoint B z+a) := by
    rw [hd']
    unfold invPoint
    field_simp
    ring
  rw [flip,flip,he,hq,hd']
  rw [div_pow,mul_pow,div_pow,mul_pow]
  field_simp
  <;> ring
structure Opposite (B k : ℕ) (f g : ℕ → ℂ) : Prop where
  zero : g 0 = 0
  summ : Fourier g
  eqn : ∀ z : ℂ, 0 < z.im → series g z = flip B k f z
lemma opposite [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f) (hd : N ∣ B^2) :
    ∃ g, Opposite B k f g := by
  obtain ⟨C,hc⟩ := moderate (B:=B) hf
  obtain ⟨g,hg,hs,he⟩ := GLPrime.Local.q_expansion hf.weight hc (rule hf hd)
  exact ⟨g,hg,hs,he⟩
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Energy
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open General (Tiny)
def adjusted (f g : ℕ → ℂ) (n : ℕ) := (1-g 1)*f n + g n
lemma adjusted_sum (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hg : Opposite B k f g) (hz : 0 < z.im) :
    HasSum (term (adjusted f g) z) ((1-g 1)*series f z + flip B k f z) := by
  rw [← hg.eqn z hz]
  refine (((hf.summ z hz).hasSum.mul_left (1-g 1)).add (hg.summ z hz).hasSum).congr_fun
    fun n => ?_
  simp only [term,adjusted]
  ring
lemma adjusted_wave [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) : Wave (B^2) k (adjusted f g) := by
  have he (z : ℂ) (hz : 0 < z.im) : series (adjusted f g) z =
      (1-g 1)*series f z + flip B k f z := (adjusted_sum hf hg hz).tsum_eq
  refine ⟨pow_pos (NeZero.pos _) _,hf.weight,by simp [adjusted,hf.zero,hg.zero],
    by simp [adjusted,hf.one],fun _ hz => (adjusted_sum hf hg hz).summable,?_,?_⟩
  · obtain ⟨A,ha⟩ := form_bound hf
    obtain ⟨D,hb⟩ := moderate (B:=B) hf
    obtain ⟨C,hc⟩ := GLPrime.Local.combo_moderate ha hb (1-g 1) 1
    refine ⟨C,hc.pos,fun z hz => ?_⟩
    rw [he z hz]
    simpa only [div_one] using hc.growth z hz
  intro a b c d h hw z hz
  have ht : (N:ℤ) ∣ c := dvd_trans (by exact_mod_cast hd) hw
  rw [he _ (raw_pos h hz),he _ hz,plain_rule hf h ht hz,rule hf hd a b c d h hw z hz,neb,
    one_at h hw,one_mul,mul_add,mul_left_comm (1-g 1)]
lemma wave_tiny (hw : Wave N k f) : Tiny (normalized k f) := by
  intro δ hδ
  obtain ⟨D,hD,hu⟩ := hw.mean
  have hs : LSeriesSummable (fun n => (wt k f n : ℂ)) (↑(1+δ:ℝ)) := by
    apply LSeriesSummable_of_sum_norm_bigO _ zero_le_one (by simpa using hδ)
    refine Asymptotics.isBigO_iff.mpr ⟨D,?_⟩
    filter_upwards with n
    rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)),Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n),show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
    simpa only [Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)] using hu n
  refine hs.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq,Climb.weight]
  split
  next h => simp [h,normalized,hw.zero]
  rw [Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _),Complex.ofReal_re]
  rfl
lemma Opposite.tiny [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) : Tiny (normalized k g) := by
  have he : normalized k g = normalized k (adjusted f g) + (g 1-1) • normalized k f := by
    funext n
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,normalized,adjusted]
    ring
  rw [he]
  exact (wave_tiny (adjusted_wave hf hd hg)).add ((wave_tiny hf.wave).smul_const _)
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
def move (Q a : ℕ) (z : ℂ) := (a:ℂ)/Q + z
lemma move_pos (Q a : ℕ) (hz : 0 < z.im) : 0 < (move Q a z).im := by
  simpa [move,Complex.div_im] using hz
variable {a b : ℕ}
lemma denominator [NeZero B] [NeZero Q] (b : ℕ) (hz : 0 < z.im) :
    (B:ℂ)^2*b*invPoint B (move Q b z)+Q = Q*z/move Q b z := by
  have hb : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hq : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hn := nz (move_pos Q b hz)
  rw [invPoint]
  field_simp
  unfold move
  field_simp
  ring
set_option maxHeartbeats 800000 in
lemma shifted [NeZero B] [NeZero Q] (he : r*(Q:ℤ)-a*((B:ℤ)^2*b)=1) (hz : 0 < z.im) :
    ((r:ℂ)*invPoint B (move Q b z)+a)/((B:ℂ)^2*b*invPoint B (move Q b z)+Q) =
      move Q a (invPoint (B*Q) z) := by
  have hb : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hq : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hn := nz (move_pos Q b hz)
  have hn' := nz hz
  have h : (r:ℂ)*Q-a*((B:ℂ)^2*b)=1 := by exact_mod_cast he
  conv_rhs => rw [move]
  rw [denominator _ hz,invPoint,invPoint,Nat.cast_mul]
  field_simp
  unfold move
  field_simp
  linear_combination -h
lemma translated [NeZero B] [NeZero Q] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g)
    (he : r*(Q:ℤ)-a*((B:ℤ)^2*b)=1) (hz : 0 < z.im) :
    series f (move Q a (invPoint (B*Q) z)) =
      ((B:ℂ)*Q*z)^k * series g (move Q b z) := by
  have hw : (N:ℤ) ∣ (B:ℤ)^2*b := dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  have h := plain_rule hf he hw (inv_pos (B:=B) (move_pos Q b hz))
  push_cast at h
  rw [shifted he hz,denominator _ hz] at h
  rw [h,hg.eqn _ (move_pos Q b hz),flip,div_pow,mul_assoc (B:ℂ) (Q:ℂ),mul_pow (B:ℂ),mul_pow (B:ℂ)]
  have hb : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hn := nz (move_pos Q b hz)
  field_simp
  <;> ring
lemma det {a b : ZMod Q} [NeZero Q] (h : a*((B:ZMod Q)^2*b) = -1) :
    ∃ r : ℤ, r*(Q:ℤ)-a.val*((B:ℤ)^2*b.val)=1 := by
  have hx : (Q:ℤ) ∣ (1 + a.val*((B:ℤ)^2*b.val)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h,add_neg_cancel]
  obtain ⟨r,hr⟩ := hx
  exact ⟨r,by linarith⟩
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Twist
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Rankin (coeffG trans_coeff tw gauss gauss_inverse norm_gauss paired eval_inv)
variable [NeZero Q] {α : DirichletCharacter ℂ Q}
lemma translated_sum (hf : Fourier f) (a : ZMod Q) (hz : 0 < z.im) :
    HasSum (fun n : ℕ => stdAddChar ((n:ZMod Q)*a) * term f z n)
      (series f (move Q a.val z)) := by
  refine (hf _ (move_pos Q a.val hz)).hasSum.congr_fun (fun n => ?_)
  have ht := ZMod.stdAddChar_coe (N:=Q) ((n:ℤ)*a.val)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [term,term,ht,move,mul_left_comm,← Complex.exp_add]
  push_cast
  congr 2
  ring
lemma twist_rule (hf : Fourier f) (ha : α.IsPrimitive) (hz : 0 < z.im) :
    series (tw α f) z = coeffG α * ∑ a : ZMod Q, α⁻¹ a * series f (move Q a.val z) := by
  have H := hasSum_sum (s:=univ) (f:=fun a : ZMod Q => fun n : ℕ =>
    α⁻¹ a * (stdAddChar ((n:ZMod Q)*a) * term f z n)) (fun a _ =>
      (translated_sum hf a hz).mul_left (α⁻¹ a))
  refine HasSum.tsum_eq ((H.mul_left (coeffG α)).congr_fun (fun n => ?_))
  symm
  change coeffG α * ∑ a, α⁻¹ a * (stdAddChar ((n:ZMod Q)*a) * term f z n) = term (tw α f) z n
  simp_rw [← mul_assoc]
  rw [← sum_mul,← mul_assoc,trans_coeff ha,term,term,tw,← mul_assoc]
omit [NeZero Q] in
lemma twist_fourier (hf : Fourier f) (α : DirichletCharacter ℂ Q) : Fourier (tw α f) := by
  rw [show tw α f = DM.twist f α from funext (fun n => mul_comm ..)]
  exact hf.twist α
lemma transfer [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) (hc : B.Coprime Q)
    (α : DirichletCharacter ℂ Q) (hz : 0 < z.im) :
    (∑ a : ZMod Q, α⁻¹ a * series f (move Q a.val (invPoint (B*Q) z))) =
      (α (-(B:ZMod Q)^2) * ((B:ℂ)*Q*z)^k) *
        ∑ b : ZMod Q, α b * series g (move Q b.val z) := by
  have hu := (ZMod.isUnit_iff_coprime B Q).mpr hc
  rw [← Equiv.sum_comp (Equiv.neg (ZMod Q))
    (fun b : ZMod Q => α b * series g (move Q b.val z)),mul_sum]
  refine paired hu 0 _ _ (fun a ha => by rw [MulChar.map_nonunit _ ha,zero_mul]) ?_ ?_
  · intro t ht
    have hx : ¬ IsUnit (-t) := by
      intro h
      apply ht
      rw [sub_zero]
      exact hu.mul (by simpa using h.neg)
    simp [MulChar.map_nonunit α hx]
  intro a t he
  rw [sub_zero,mul_assoc] at he
  have h : a*((B:ZMod Q)^2*(-t)) = -1 := by
    rw [sq,mul_neg,mul_neg,mul_assoc (B:ZMod Q),he]
  obtain ⟨r,hr⟩ := det h
  have hi : a*(-(B:ZMod Q)^2*(-t)) = 1 := by rw [neg_mul,mul_neg,h,neg_neg]
  change _ = _*(α (-t) * series g (move Q (-t).val z))
  rw [eval_inv hi,map_mul,translated hf hd hg hr hz]
  ring
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Rankin (coeffG trans_coeff tw gauss gauss_inverse norm_gauss paired eval_inv)
variable [NeZero Q] {α : DirichletCharacter ℂ Q}
def root (B : ℕ) (α : DirichletCharacter ℂ Q) :=
  coeffG α * α (-(B:ZMod Q)^2) * gauss α
lemma root_norm (hc : B.Coprime Q) (ha : α.IsPrimitive) : ‖root B α‖ = 1 := by
  have hu : IsUnit (-(B:ZMod Q)^2) := (((ZMod.isUnit_iff_coprime B Q).mpr hc).pow 2).neg
  have hd : ‖α (-(B:ZMod Q)^2)‖ = 1 := α.unit_norm_eq_one hu.unit
  have hm : ‖α⁻¹ (-1)‖ = 1 := (α⁻¹).unit_norm_eq_one (isUnit_one.neg).unit
  have hq : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  simp only [root,coeffG,norm_mul,hd,hm,norm_gauss _ ha,norm_inv,norm_natCast,mul_one,one_mul]
  rw [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _),inv_mul_cancel₀ hq]
lemma inversion [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) (hc : B.Coprime Q)
    (ha : α.IsPrimitive) (hz : 0 < z.im) :
    series (tw α f) (invPoint (B*Q) z) =
      root B α * ((B:ℂ)*Q*z)^k * series (tw α⁻¹ g) z := by
  rw [twist_rule hf.summ ha (inv_pos hz),transfer hf hd hg hc α hz,
    twist_rule hg.summ ha.inv hz,inv_inv,root]
  have he := gauss_inverse α ha
  rw [show coeffG α * α (-(B:ZMod Q)^2) * gauss α * ((B:ℂ)*Q*z)^k =
    (coeffG α * (α (-(B:ZMod Q)^2) * ((B:ℂ)*Q*z)^k)) * gauss α by ring,
    mul_assoc _ (gauss α),← mul_assoc (gauss α),he,one_mul]
  simp only [mul_assoc]
def point (M : ℕ) (x : ℝ) := I*x/M
def axis (M : ℕ) (f : ℕ → ℂ) (x : ℝ) := series f (point M x)
lemma point_pos [NeZero M] (hx : 0 < a) : 0 < (point M a).im := by
  rw [point,← ofReal_natCast,div_ofReal_im]
  simpa using div_pos hx (Nat.cast_pos.mpr (NeZero.pos M) : 0 < (M:ℝ))
lemma at_reciprocal [NeZero M] (hx : 0 < a) :
    point M (1/a) = invPoint M (point M a) := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hn := ofReal_ne_zero.mpr hx.ne'
  rw [point,point,invPoint,ofReal_div,ofReal_one]
  field_simp
  simp [I_sq]
def epsilon (B k : ℕ) (α : DirichletCharacter ℂ Q) := root B α * Complex.I ^ k
lemma epsilon_norm (hc : B.Coprime Q) (ha : α.IsPrimitive) (k : ℕ) : ‖epsilon B k α‖ = 1 := by
  simp [epsilon,root_norm hc ha]
lemma axis_eq [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) (hc : B.Coprime Q)
    (ha : α.IsPrimitive) (hx : 0 < a) :
    axis (B*Q) (tw α f) (1/a) =
      (epsilon B k α * ↑(a^(k:ℝ))) • axis (B*Q) (tw α⁻¹ g) a := by
  have hm : (B:ℂ)*Q ≠ 0 := by exact_mod_cast (NeZero.ne (B*Q))
  rw [axis,axis,at_reciprocal hx,inversion hf hd hg hc ha (point_pos hx),
    point,Nat.cast_mul,mul_div_cancel₀ _ hm,mul_pow,Real.rpow_natCast,ofReal_pow,
    epsilon,smul_eq_mul]
  simp only [mul_assoc]
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
omit [NeZero M] in
lemma term_eqn (f : ℕ → ℂ) (n : ℕ) (a : ℝ) :
    term f (point M a) n = f n * ↑(Real.exp (-π*(2*n/M)*a)) := by
  rw [term,point,Complex.ofReal_exp]
  push_cast
  congr 2
  rw [show 2*(π:ℂ)*I*n*(I*a/M) = 2*π*n*a/M * I ^ 2 by ring,I_sq]
  ring
omit [NeZero M] in
lemma term_norm (f : ℕ → ℂ) (n : ℕ) (a : ℝ) :
    ‖term f (point M a) n‖ = ‖f n‖ * Real.exp (-π*(2*n/M)*a) := by
  rw [term_eqn,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
lemma locally (hf : Fourier f) : LocallyIntegrableOn (axis M f) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro a ha
  have hu := half_lt_self (show 0 < a from ha)
  have hc : ContinuousOn (axis M f) (Ioi (a/2)) := by
    refine continuousOn_tsum (f:=fun n t => term f (point M t) n)
      (fun n => by unfold term point;fun_prop) (hf _ (point_pos (M:=M) (half_pos ha))).norm ?_
    intro n t ht
    rw [term_norm,term_norm]
    have h : -π*(2*n/M) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_Ioi.mp ht).le h)) (norm_nonneg _)
  exact (hc.continuousAt (Ioi_mem_nhds hu)).continuousWithinAt
lemma term_decay (h₀ : f 0 = 0) (n : ℕ) (ha : 2 ≤ a) :
    ‖term f (point M a) n‖ ≤ ‖term f (point M 1) n‖ * Real.exp (-(π / M)*a) := by
  by_cases hn : n = 0
  · simp [hn,term,h₀]
  rw [term_norm,term_norm,mul_assoc ‖f n‖,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hv : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  field_simp
  nlinarith
lemma rapid (hf : Fourier f) (h₀ : f 0 = 0) (r : ℝ) :
    axis M f =O[atTop] fun x : ℝ => x^r := by
  have h : 0 < π / M := div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos _))
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop h r).isBigO
  have hs := (hf _ (point_pos (M:=M) (by norm_num : (0:ℝ)<1))).norm
  refine isBigO_iff.mpr ⟨∑' n, ‖term f (point M 1) n‖,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have hg := (hf _ (point_pos (M:=M) (by linarith : 0 < t))).norm
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hg).trans
    (hg.tsum_le_tsum (fun n => term_decay h₀ n ht) (hs.mul_right _))
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Rankin (coeffG trans_coeff tw gauss gauss_inverse norm_gauss paired eval_inv)
variable [NeZero Q] {α : DirichletCharacter ℂ Q}
structure Conditions (P : WeakFEPair ℂ) (M k : ℕ) (f g : ℕ → ℂ) (u : ℂ) : Prop where
  strong : IsStrongFEPair P
  left : P.f = axis M f
  right : P.g = axis M g
  weight : P.k = k
  unit : P.ε = u
lemma pair [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) (hc : B.Coprime Q)
    (ha : α.IsPrimitive) :
    ∃ P : WeakFEPair ℂ, Conditions P (B*Q) k (tw α f) (tw α⁻¹ g) (epsilon B k α) := by
  have ht := twist_fourier hf.summ α
  have ht' := twist_fourier hg.summ α⁻¹
  have hf₀ : tw α f 0 = 0 := by simp [tw,hf.zero]
  have hg₀ : tw α⁻¹ g 0 = 0 := by simp [tw,hg.zero]
  let P : WeakFEPair ℂ :=
    { f := axis (B*Q) (tw α f)
      g := axis (B*Q) (tw α⁻¹ g)
      k := k
      ε := epsilon B k α
      f₀ := 0
      g₀ := 0
      hf_int := locally ht
      hg_int := locally ht'
      hk := by exact_mod_cast (by have := hf.weight;omega : 0 < k)
      hε := norm_ne_zero_iff.mp (by rw [epsilon_norm hc ha];exact one_ne_zero)
      h_feq := fun x hx => axis_eq hf hd hg hc ha hx
      hf_top := fun r => by simpa only [sub_zero] using rapid (M:=B*Q) ht hf₀ r
      hg_top := fun r => by simpa only [sub_zero] using rapid (M:=B*Q) ht' hg₀ r }
  exact ⟨P,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
omit [NeZero Q] in
lemma norm_tw (k : ℕ) (α : DirichletCharacter ℂ Q) (f : ℕ → ℂ) :
    normalized k (tw α f) = tw α (normalized k f) := by
  funext n
  rw [normalized,tw,tw,normalized,mul_div_assoc]
end GLPrime.Eisen.Higher.Fricke
end
end

end Ogp01AnglesTypicalProof
