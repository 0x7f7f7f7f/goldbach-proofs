import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part03
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore
import Main
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part04
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part07
import Mathlib.NumberTheory.Harmonic.Bounds

-- Dy03Inputs
/-! 只在连接上游时引入研究台的三个依赖。此结论的模数界小于每个固定的正幂。 -/

namespace GoldbachResearch.Dy03LowSieve
open Filter Real Topology
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem progression_input : ∃ C : ℝ, 0 < C ∧ Progression C :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

theorem wheel_input : ∃ c : ℝ, 0 < c ∧ WheelLimit c := by
  refine ⟨_,Real.exp_pos (-Real.eulerMascheroniConstant),?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hh := ChenMertens.mertens_third_asymptotic.comp ht
  apply hh.congr'
  filter_upwards with n
  have he : ⌈(n:ℝ)+1⌉₊ = n+1 := by
    rw [← Nat.cast_succ,Nat.ceil_natCast]
  simp only [Function.comp_apply,he,wheel,primes]

theorem subpower_slack :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ D ≤ sublevel (2^k),
      Slack D (source (2^k)) (pool (2^k) D) 2 := by
  obtain ⟨C,hC,hp⟩ := progression_input
  obtain ⟨c,hc,hw⟩ := wheel_input
  exact subpower_dyadic hp hC hw hc

theorem subpower_match :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∃ t : ℕ → ℝ,
      (∀ m ∈ pool (2^k) (sublevel (2^k)), 0 ≤ t m ∧ t m ≤ 1/2) ∧
      Matches (sublevel (2^k)) (source (2^k)) (pool (2^k) (sublevel (2^k))) 1 t := by
  obtain ⟨K,hK,h⟩ := subpower_slack
  refine ⟨K,hK,?_⟩
  intro k hk
  simpa only [one_div] using (h k hk _ le_rfl).bounded_match (by norm_num)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03PowerInput
/-! 真正固定的正幂。对全部余类给出相同的近似权重，并覆盖可控抵消的实数表。 -/

namespace GoldbachResearch.Dy03LowSieve
open Filter Finset
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem power_ready (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, pure (2^k) ∧ ∃ A : ℝ, FamilyAP A ∧
      Regime (2^k) (powerLevel j (2^k)) (spanLevel (2^k)) j A := by
  obtain ⟨C,hc,hp⟩ := progression_input
  obtain ⟨A,ha,hf⟩ := hp.family hc
  obtain ⟨c,hc',hw⟩ := wheel_input
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (hw.regime hc' ha j)] with k hk hr
  exact ⟨pow_pure hk,A,hf,hr⟩

theorem power_grid (j : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let X := 2^k
      let D := powerLevel j X
      let R := spanLevel X
      D^(j+1) ≤ R ∧
      (∀ m : ℕ, m ∈ pool X D ↔ m ∈ window X ∧ ¬Nat.Prime m ∧ Safe X (cutoff X) D (X-m)) ∧
      ApproxGrid D R (source X) (pool X D) 2 (testLoss X) (trueWeight X D R) := by
  filter_upwards [power_ready j] with k hk
  obtain ⟨hx,_,hp,h⟩ := hk
  exact ⟨h.available,fun _ => h.pool_iff hp hx,h.grid hp hx⟩

theorem fixed_power_estimate :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let X := 2^k
      let D := level X θ
      let U := source X
      let W := pool X D
      (∀ d ∈ Icc 1 D, ∀ a : ℕ, 3*(cell U d a).card ≤ (cell W d a).card) ∧
      (∀ u : Weights, (∀ m ∈ U, ∀ d ∈ Icc 1 D, 0 ≤ u d (m % d)) →
        3*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0) ∧
      (∀ u : Weights, 4*(∑ m ∈ U, score D u m) ≤ (∑ m ∈ W, max (score D u m) 0)
        + 2*testLoss X * variation D u U) ∧
      ∀ u : Weights, testLoss X * variation D u U ≤ (∑ m ∈ U, score D u m) →
        2*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (power_ready 0)
  refine ⟨exponent 0,(exponent_range 0).1,(exponent_range 0).2,max 12 K,le_max_left _ _,?_⟩
  intro k hk
  obtain ⟨hx,_,hp,h⟩ := hK k ((le_max_right _ _).trans hk)
  have hg := h.grid hp hx
  have hl := loss_small h.growth
  refine ⟨?_,hg.positive h.range hl,hg.signed h.range,hg.little_cancellation h.range⟩
  intro d hd
  have hh := mem_Icc.mp hd
  exact hg.triple hl hh.1 (hh.2.trans h.range) (smooth_of_le hh.1 hh.2)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DivisorInput
/-! 固定正幂的原候选集上，因子数不超过次幂上限平方根的全部模数同时可用二倍。 -/

namespace GoldbachResearch.Dy03LowSieve
open Filter Finset Real
noncomputable section

def familyExponent := exponent 1 / 6

def divisorLimit (X : ℕ) [SieveScale X] := √(sieveHeight X:ℝ)
def smallDivisors (X : ℕ) [SieveScale X] (D : ℕ) := (Icc 1 D).filter (fun d => tau d ≤ divisorLimit X)

def OnlyOn (D : ℕ) (A : Finset ℕ) (u : Weights) :=
  ∀ d ∈ Icc 1 D, d ∉ A → ∀ a : ℕ, u d a = 0

variable {D X E R d : ℕ} {S A U W : Finset ℕ} {C : ℝ} {u : Weights} {w : Mass}

theorem MatchesOn.fiber (h : MatchesOn A U W w) (hd : d ∈ A) (a : ℕ) :
    (∑ m ∈ Dy03LowSieve.fiber W d a, w m) = 2 * (Dy03LowSieve.fiber U d a).card := by
  let f : Mass := fun m => if m % d = a then 1 else 0
  have hh := h _ hd f (fun m => by simp only [f,Nat.mod_mod])
  simpa only [weighted,f,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,
    Dy03LowSieve.fiber] using hh

theorem MatchesOn.test (h : MatchesOn A U W w) (hu : OnlyOn D A u) :
    weighted W w (score D u) = 2 * ∑ m ∈ U, score D u m := by
  simp only [weighted,score,mul_sum]
  rw [sum_comm,sum_comm (s := U)]
  apply sum_congr rfl
  intro d hd
  by_cases ha : d ∈ A
  · simpa only [weighted,mul_sum] using h _ ha (fun m => u d (m % d))
      (fun m => by simp only [Nat.mod_mod])
  · simp [hu _ hd ha]

theorem FeasibleOn.slack (h : FeasibleOn A U W) (hu : OnlyOn D A u) :
    2 * (∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  obtain ⟨w,hw,hm⟩ := h
  rw [← hm.test hu]
  exact sum_le_sum fun _ hh => mul_le_posPart (hw _ hh).1 (hw _ hh).2

theorem FeasibleOn.all (h : FeasibleOn A U W) (ha : Icc 1 D ⊆ A) : Feasible D U W 2 := by
  obtain ⟨w,hw,hm⟩ := h
  exact ⟨w,hw,fun _ hd a => hm.fiber (ha hd) a⟩

theorem divisor_small [SieveScale X] (hx : 1536 ≤ sieveHeight X) :
    1 ≤ divisorLimit X ∧ 0 < 3*positiveLoss X ∧ 64*(divisorLimit X)^10*(3*positiveLoss X) ≤ 1 := by
  have h0 : (1536:ℝ) ≤ sieveHeight X := by exact_mod_cast hx
  have h1 : 1 ≤ (sieveHeight X:ℝ) := by linarith
  have hp : 0 < (sieveHeight X:ℝ) := zero_lt_one.trans_le h1
  unfold divisorLimit positiveLoss momentError
  refine ⟨by simpa only [sqrt_one] using sqrt_le_sqrt h1,by positivity,?_⟩
  rw [show 10 = 2*5 from rfl,pow_mul,sq_sqrt hp.le]
  field_simp
  linarith only [h0]

theorem smallDivisors_family [SieveScale X] (hd : 1 ≤ D) (h : D ≤ E) (hx : 1536 ≤ sieveHeight X) :
    DivisorFamily (cycleSize X E) (smallDivisors X D) := by
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hd⟩,?_⟩,?_,?_⟩
  · simpa [tau] using (divisor_small hx).1
  · intro i hi
    obtain ⟨hi,h1⟩ := mem_Icc.mp (mem_filter.mp hi).1
    exact cycle_dvd hi (h1.trans h) _
  · intro i hi j hj
    obtain ⟨hi,h0⟩ := mem_filter.mp hi
    obtain ⟨ht,hle⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hj ht,
      (Nat.le_of_dvd ht hj).trans hle⟩,(tau_dvd ht hj).trans h0⟩

theorem family_range : 0 < familyExponent ∧ familyExponent < 1/2 := by
  rw [familyExponent]
  constructor <;> linarith [(exponent_range 1).1,(exponent_range 1).2]

theorem tuned_family [SieveScale X] (h : Regime X E R 1 C) (hx : pure X) (hp : FamilyAP C)
    (hd : 1 ≤ D) (hd' : D^6 ≤ E) (hn : 1536 ≤ sieveHeight X) :
    FeasibleOn (smallDivisors X D) (source X) (pool X D) := by
  have hle := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans hd'
  have hl : smallDivisors X D ⊆ Icc 1 D := filter_subset _ _
  have ha := smallDivisors_family hd (hle.trans (h.range.trans h.scope_lower)) hn
  have hb : Limited (smallDivisors X D) (divisorLimit X) := fun _ hh => (mem_filter.mp hh).2
  obtain ⟨_,he,hs⟩ := divisor_small hn
  obtain ⟨w,hw,hf⟩ := h.basket_fit hp hx ha hl hb he hs hd'
  exact (h.reflect_fit hp hx hl (fun m => (hw m).trans hs) hf).enlarge (pool_mono hle _)

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem family_ready :
    ∀ᶠ k : ℕ in atTop,
      let X := 2^k
      let D := level X familyExponent
      FeasibleOn (smallDivisors X D) (source X) (pool X D) := by
  have htop : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [power_ready 1,htop.eventually ((fixed_top family_range.1).eventually_ge_atTop 1),
    htop.eventually (height_top.eventually_ge_atTop 1536)] with k h hk hk'
  obtain ⟨hx,_,hp,h⟩ := h
  let D := level (2^k) familyExponent
  have hd : D^6 ≤ powerLevel 1 (2^k) := by
    simpa only [D,familyExponent,powerLevel,Nat.cast_ofNat] using
      power_fit (2^k) (exponent_range 1).1 6 (by decide)
  exact tuned_family h hx hp hk hd hk'

theorem fixed_power_family :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let X := 2^k
      let D := level X θ
      let U := source X
      let W := pool X D
      ∀ u : Weights, OnlyOn D (smallDivisors X D) u →
        2*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp family_ready
  exact ⟨familyExponent,family_range.1,family_range.2,max 12 K,le_max_left _ _,
    fun k hk _ hu => (hK k ((le_max_right _ _).trans hk)).slack hu⟩

theorem fixed_power_family_match :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let X := 2^k
      let D := level X θ
      let U := source X
      let W := pool X D
      ∃ w : Mass, (∀ m ∈ W, 0 ≤ w m ∧ w m ≤ 1) ∧
        ∀ d ∈ Icc 1 D, tau d ≤ divisorLimit X → ∀ a : ℕ,
          (∑ m ∈ fiber W d a, w m) = 2 * (fiber U d a).card := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp family_ready
  refine ⟨familyExponent,family_range.1,family_range.2,max 12 K,le_max_left _ _,fun k hk => ?_⟩
  obtain ⟨w,hw,hm⟩ := hK k ((le_max_right _ _).trans hk)
  exact ⟨w,hw,fun _ hd ht _ => hm.fiber (mem_filter.mpr ⟨hd,ht⟩) _⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DivisorMoment
/-! 用加权高次矩同时控制连续前缀与遗漏个数，无须援引因子函数最大阶渐近。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def divisorTerm (j d : ℕ) := (tau d)^j / (d:ℝ)
def divisorMoment (j D : ℕ) := ∑ d ∈ Icc 1 D, divisorTerm j d

variable {D d j N X m : ℕ}

theorem divisorTerm_nn (j d : ℕ) : 0 ≤ divisorTerm j d :=
  div_nonneg (pow_nonneg (tau_nn _) _) (Nat.cast_nonneg _)

theorem divisor_step (j d : ℕ) : divisorTerm (j+1) d ≤
    ∑ p ∈ d.divisorsAntidiagonal, divisorTerm j p.1 * divisorTerm j p.2 := by
  have he : divisorTerm (j+1) d =
      ∑ _p ∈ d.divisorsAntidiagonal, divisorTerm j d := by
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ => divisorTerm j d),
      sum_const,nsmul_eq_mul,divisorTerm,divisorTerm,pow_succ]
    unfold tau
    ring
  rw [he]
  apply sum_le_sum
  intro p hp
  obtain ⟨h,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  subst d
  rw [divisorTerm,divisorTerm,divisorTerm,Nat.cast_mul,div_mul_div_comm,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) (tau_mul _ _) _) (by positivity)

theorem product_pairs (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (D : ℕ) :
    (∑ d ∈ Icc 1 D, ∑ p ∈ d.divisorsAntidiagonal, f p) ≤
      ∑ p ∈ Icc 1 D ×ˢ Icc 1 D, f p := by
  let P := (Icc 1 D ×ˢ Icc 1 D).filter (fun p => p.1 * p.2 ≤ D)
  have hP (p : ℕ × ℕ) (hp : p ∈ P) : p.1*p.2 ∈ Icc 1 D := by
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1,hle⟩
  have he (d : ℕ) (hd : d ∈ Icc 1 D) :
      d.divisorsAntidiagonal = P.filter (fun p => p.1*p.2 = d) := by
    obtain ⟨hd0,hd1⟩ := mem_Icc.mp hd
    ext p
    rw [Nat.mem_divisorsAntidiagonal,mem_filter]
    constructor
    · rintro ⟨hp,_⟩
      have h1 : p.1 ∣ d := ⟨p.2,hp.symm⟩
      have h2 : p.2 ∣ d := ⟨p.1,hp.symm.trans (mul_comm _ _)⟩
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hd0,
        (Nat.le_of_dvd hd0 h1).trans hd1⟩,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2 hd0,
        (Nat.le_of_dvd hd0 h2).trans hd1⟩⟩,hp.le.trans hd1⟩,hp⟩
    · exact fun h => ⟨h.2,Nat.ne_of_gt hd0⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show P ⊆ Icc 1 D ×ˢ Icc 1 D from
    filter_subset _ _) (fun p _ _ => hf p))
  rw [← sum_fiberwise_of_maps_to hP]
  exact (sum_congr rfl fun d hd => congrArg (fun s => ∑ p ∈ s, f p) (he d hd)).le

theorem divisor_rec (j D : ℕ) : divisorMoment (j+1) D ≤ (divisorMoment j D)^2 := by
  apply (sum_le_sum (s := Icc 1 D) (fun d _ => divisor_step j d)).trans
  apply (product_pairs (fun p => divisorTerm j p.1 * divisorTerm j p.2)
    (fun _ => mul_nonneg (divisorTerm_nn _ _) (divisorTerm_nn _ _)) D).trans
  rw [sum_product,divisorMoment,sq,sum_mul]
  simp only [mul_sum,le_refl]

theorem divisor_moment (j D : ℕ) : divisorMoment j D ≤ (1+log D)^(2^j) := by
  induction j with
  | zero =>
    simpa only [divisorMoment,divisorTerm,pow_zero,pow_one,one_div,harmonic_eq_sum_Icc,
      Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log D
  | succ j ih =>
    rw [pow_succ 2 j,pow_mul]
    exact (divisor_rec j D).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => divisorTerm_nn _ _) ih _)

theorem divisor_point (hd : d ∈ Icc 1 D) (j : ℕ) :
    (tau d)^j ≤ (1+log D)^(2^j) * d := by
  have hh := single_le_sum (f := divisorTerm j) (fun _ _ => divisorTerm_nn _ _) hd
  apply (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < d from (mem_Icc.mp hd).1))).mp
  exact hh.trans (divisor_moment _ D)

theorem divisor_tail (j D : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    (((Icc 1 D).filter (fun d => B < tau d)).card:ℝ) * B^j ≤ (1+log D)^(2^j) * D := by
  let T := (Icc 1 D).filter (fun d => B < tau d)
  have hh : T ⊆ Icc 1 D := filter_subset _ _
  have h1 (d : ℕ) (hd : d ∈ T) : B^j ≤ divisorTerm j d * D := by
    obtain ⟨h0,hle⟩ := mem_Icc.mp (hh hd)
    have ht := pow_le_pow_left₀ hb (mem_filter.mp hd).2.le j
    refine ht.trans ?_
    have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr h0
    have hv : (d:ℝ) ≤ D := Nat.cast_le.mpr hle
    exact le_trans (show (tau d)^j ≤ divisorTerm j d * d by
      rw [divisorTerm,div_mul_cancel₀ _ hd0.ne']) (mul_le_mul_of_nonneg_left hv (divisorTerm_nn _ _))
  have hu := sum_le_sum h1
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => divisorTerm_nn _ _)).trans
      (divisor_moment j D)) (Nat.cast_nonneg _))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03PrefixCost
/-! 选取随 X 增长的矩阶，使其调和和不超过原来的次幂尺度。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset Filter
noncomputable section

def rankIndex (X : ℕ) [SieveScale X] := ⌊log (log (sieveHeight X)) / 8⌋₊
def longLevel (X : ℕ) [SieveScale X] := (sieveHeight X)^(rankIndex X)
def skipped (X : ℕ) [SieveScale X] (D : ℕ) := (Icc 1 D).filter (fun d => divisorLimit X < tau d)

variable {X D d m N : ℕ}

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
theorem rank_top : Tendsto (fun X => rankIndex X) atTop atTop := by
  have hh := tendsto_log_atTop.comp (natLog_top.comp height_top)
  exact tendsto_nat_floor_atTop.comp (hh.atTop_div_const (by norm_num : (0:ℝ) < 8))

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
theorem long_top : Tendsto (fun X => longLevel X) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ height_top
  filter_upwards [rank_top.eventually_ge_atTop 1] with X h
  exact Nat.le_self_pow (Nat.ne_of_gt h) _

theorem rank_le [SieveScale X] (h : 1 ≤ log (sieveHeight X)) :
    8*(rankIndex X:ℝ) ≤ log (log (sieveHeight X)) := by
  have ht := log_nonneg h
  have hr : (rankIndex X:ℝ) ≤ log (log (sieveHeight X))/8 := Nat.floor_le (by positivity)
  linarith only [hr]

theorem rank_exp [SieveScale X] (h : 1 ≤ log (sieveHeight X)) :
    ((2^(4 * rankIndex X):ℕ):ℝ) ≤ sqrt (log (sieveHeight X)) := by
  have hp := zero_lt_one.trans_le h
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.log_le_log_iff (by positivity) (sqrt_pos.mpr hp),
    Real.log_pow,log_sqrt hp.le]
  push_cast
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [rank_le h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (rankIndex X) (α := ℝ))]

theorem rank_cap [SieveScale X] (hx : 1 ≤ log X) (hh : @cutoff X (originalScale X) ≤ sieveHeight X)
    (h1 : 4 ≤ log (sieveHeight X)) (h2 : 4 ≤ log (log (sieveHeight X)))
    (h3 : 4*log (log (sieveHeight X)) ≤ sqrt (log (sieveHeight X)))
    (h4 : 1 ≤ sieveHeight X) (hd : 1 ≤ D) (hd' : D ≤ X) :
    (1+log D)^(2^(4*rankIndex X)) ≤ (sieveHeight X:ℝ) := by
  have hD : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hd
  have hN : (0:ℝ) < sieveHeight X := Nat.cast_pos.mpr h4
  have hl := log_nonneg hD
  have hr := relative_logs hh (zero_lt_one.trans_le hx) h1 h2
  have hb : log (1+log D) ≤ sqrt (log (sieveHeight X)) := by
    have hs := log_le_log (zero_lt_one.trans_le hD) (Nat.cast_le.mpr hd' : (D:ℝ) ≤ X)
    have hu := log_le_log (by positivity : 0 < 1+log D) (show 1+log D ≤ 2*log X by linarith)
    rw [log_mul (by norm_num) (zero_lt_one.trans_le hx).ne'] at hu
    linarith only [hu,hr,h2,h3,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← log_le_log_iff (by positivity) hN,Real.log_pow]
  have hN' : 1 ≤ log (sieveHeight X) := by linarith
  exact (mul_le_mul (rank_exp hN') hb (log_nonneg (by linarith)) (sqrt_nonneg _)).trans_eq
    (by rw [← sq,sq_sqrt (zero_le_one.trans hN')])

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
theorem rank_budget :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D ≤ X →
      (1+log D)^(2^(4*rankIndex X)) ≤ (sieveHeight X:ℝ) := by
  have ht := natLog_top.comp height_top
  filter_upwards [natLog_top.eventually_ge_atTop 1,cutoff_height,
    ht.eventually_ge_atTop 4,(tendsto_log_atTop.comp ht).eventually_ge_atTop 4,
    ht.eventually (log_sqrt_small (by norm_num : (0:ℝ) < 1/4)),height_top.eventually_ge_atTop 1]
    with X hx hh h1 h2 h3 h4
  intro D hd hd'
  change log (log (sieveHeight X)) ≤ 1/4 * sqrt (log (sieveHeight X)) at h3
  exact rank_cap hx hh h1 h2 (by linarith only [h3]) h4 hd hd'

theorem limit_power (X : ℕ) [SieveScale X] :
    (divisorLimit X)^(4*rankIndex X) = (sieveHeight X:ℝ)^(2*rankIndex X) := by
  rw [divisorLimit,show 4*rankIndex X = 2*(2*rankIndex X) by omega,pow_mul,sq_sqrt (by positivity)]

theorem rank_compare [SieveScale X] (hr : 1 ≤ rankIndex X) (hn : 1 ≤ sieveHeight X) :
    (sieveHeight X:ℝ) * longLevel X ≤ (divisorLimit X)^(4*rankIndex X) := by
  rw [limit_power,longLevel,Nat.cast_pow,← pow_succ']
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by omega)

theorem rank_covers [SieveScale X] (hr : 1 ≤ rankIndex X) (hn : 1 ≤ sieveHeight X)
    (hc : (1+log D)^(2^(4*rankIndex X)) ≤ (sieveHeight X:ℝ))
    (hd : d ∈ Icc 1 D) (hle : d ≤ longLevel X) : d ∈ smallDivisors X D := by
  have he := (divisor_point hd (4*rankIndex X)).trans
    ((mul_le_mul hc (Nat.cast_le.mpr hle) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (rank_compare hr hn))
  apply mem_filter.mpr
  refine ⟨hd,le_of_not_gt fun h0 => ?_⟩
  exact he.not_gt (pow_lt_pow_left₀ h0 (sqrt_nonneg _) (by omega))

theorem rank_skips [SieveScale X] (hr : 1 ≤ rankIndex X) (hn : 1 ≤ sieveHeight X)
    (hc : (1+log D)^(2^(4*rankIndex X)) ≤ (sieveHeight X:ℝ)) :
    (skipped X D).card * longLevel X ≤ D := by
  have h1 : ((skipped X D).card:ℝ) * (divisorLimit X)^(4*rankIndex X) ≤ (sieveHeight X:ℝ) * D :=
    (divisor_tail (4*rankIndex X) D (sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  have h2 := (mul_le_mul_of_nonneg_left (rank_compare hr hn)
    (Nat.cast_nonneg (skipped X D).card (α := ℝ))).trans h1
  rw [mul_left_comm] at h2
  exact_mod_cast (le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hn : (0:ℝ) < sieveHeight X))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03PrefixInput
/-! 连续全模数范围与固定正幂上的稀少例外。前缀超过旧尺度的任意固定次方，仍低于任意固定正幂。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset Filter
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

variable {θ : ℝ}


theorem log_sq_small (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, (log x)^2 ≤ θ * sqrt x := by
  have ht := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ht.bound (sqrt_pos.mpr hθ),eventually_ge_atTop (1:ℝ)] with x h hx
  have hp := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (by positivity : 0 ≤ x^((1:ℝ)/4))] at h
  have hh := pow_le_pow_left₀ (log_nonneg hx) h 2
  rw [mul_pow,sq_sqrt hθ.le,← Real.rpow_mul_natCast hp.le,
    show (1:ℝ)/4 * ((2:ℕ):ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hh
  exact hh

theorem long_log (hθ : 0 < θ) : ∀ᶠ X : ℕ in atTop, log (longLevel X) ≤ θ*log X := by
  have ht := natLog_top.comp height_top
  filter_upwards [ht.eventually_ge_atTop 1,height_top.eventually_ge_atTop 1,
    natLog_top.eventually_ge_atTop 1,height_log_small (by norm_num : (0:ℝ) < 1),
    natLog_top.eventually (log_sq_small hθ)] with X hh hN hx hm h
  change 1 ≤ log (sieveHeight X) at hh
  rw [one_mul] at hm
  have hs := sqrt_nonneg (log X)
  have hp := zero_lt_one.trans_le hh
  have hj : (rankIndex X:ℝ) ≤ log (log X) := by
    have hr := log_le_log hp hm
    linarith only [rank_le hh,hr,Nat.cast_nonneg (rankIndex X) (α := ℝ)]
  have hy : 0 ≤ log X := by linarith
  have he : log (sieveHeight X) ≤ sqrt (log X) * log (log X) := by
    linarith only [height_bound hN,hh]
  rw [longLevel,Nat.cast_pow,Real.log_pow]
  apply (mul_le_mul hj he hp.le (log_nonneg hx)).trans
  rw [mul_left_comm,← sq]
  apply (mul_le_mul_of_nonneg_left h hs).trans
  rw [mul_left_comm,mul_self_sqrt hy]

theorem long_lower : ∀ᶠ X : ℕ in atTop,
    sqrt (log X) * log (log X)^2 ≤ 12000 * log (longLevel X) := by
  have ht := natLog_top.comp height_top
  filter_upwards [height_lower,cutoff_height,ht.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 4,natLog_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 120] with X h hd h1 h2 hl h3
  change 4 ≤ log (sieveHeight X) at h1
  change 4 ≤ log (log (sieveHeight X)) at h2
  change 120 ≤ log (log X) at h3
  have hc := relative_logs hd (zero_lt_one.trans_le hl) h1 h2
  have hj : log (log (sieveHeight X)) / 8 < (rankIndex X:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have he : log (log X) ≤ 24 * (rankIndex X:ℝ) := by linarith
  rw [longLevel,Nat.cast_pow,Real.log_pow]
  have hh := mul_le_mul h he (log_nonneg hl)
    (show 0 ≤ 500 * log (sieveHeight X) by linarith)
  linarith only [hh]

def wideLevel (X : ℕ) := ⌊exp (sqrt (log X) * log (log X)^2 / 12000)⌋₊

theorem wide_le_long : ∀ᶠ X : ℕ in atTop, wideLevel X ≤ longLevel X := by
  filter_upwards [long_lower,long_top.eventually_ge_atTop 1] with X h hf
  apply Nat.floor_le_of_le
  apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hf : (0:ℝ) < longLevel X)).mp
  linarith only [h]

theorem long_below_power (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, longLevel X < level X θ := by
  filter_upwards [long_log (by positivity : (0:ℝ) < θ/2),natLog_top.eventually_ge_atTop (2/θ),
    long_top.eventually_ge_atTop 1,eventually_ge_atTop 1] with X h h1 hd hx
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hd' : (1:ℝ) ≤ longLevel X := by exact_mod_cast hd
  have hl := (div_le_iff₀ hθ).mp h1
  have h2 : log ((longLevel X:ℝ)+1) ≤ log X * θ := by
    have hh := log_le_log (by positivity : 0 < (longLevel X:ℝ)+1)
      (show (longLevel X:ℝ)+1 ≤ 2 * longLevel X by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    linarith only [hh,h,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Nat.le_floor
  rw [Nat.cast_succ,Real.rpow_def_of_pos hx']
  exact (Real.log_le_iff_le_exp (by positivity)).mp h2

theorem long_above_height (j : ℕ) : ∀ᶠ X : ℕ in atTop, (sieveHeight X)^j < longLevel X := by
  filter_upwards [rank_top.eventually_ge_atTop (j+1),height_top.eventually_ge_atTop 2]
    with X hr hN
  exact Nat.pow_lt_pow_right hN hr

theorem long_above_old (j : ℕ) : ∀ᶠ X : ℕ in atTop, (sublevel X)^j < longLevel X := by
  filter_upwards [sublevel_height,long_above_height j] with X h1 h2
  exact (Nat.pow_le_pow_left h1 j).trans_lt h2

theorem full_and_dense :
    ∀ᶠ k : ℕ in atTop,
      let X := 2^k
      let D := level X familyExponent
      let A := smallDivisors X D
      FeasibleOn A (source X) (pool X D) ∧
        Icc 1 (longLevel X) ⊆ A ∧ (skipped X D).card * longLevel X ≤ D ∧
        longLevel X < D ∧ Feasible (longLevel X) (source X) (pool X D) 2 := by
  have htop : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [family_ready,htop.eventually (long_below_power family_range.1),
    htop.eventually (rank_top.eventually_ge_atTop 1),htop.eventually (height_top.eventually_ge_atTop 1),
    htop.eventually rank_budget] with k h hd hr hn hb
  let X : ℕ := 2^k
  let D := level X familyExponent
  have ht : D ≤ X := by
    have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (show 0 < X by unfold X; positivity)
    have hh : (D:ℝ) ≤ (X:ℝ)^familyExponent := Nat.floor_le (by positivity)
    exact Nat.cast_le (α := ℝ) |>.mp (hh.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by linarith [family_range.2] : familyExponent ≤ 1)).trans_eq (rpow_one _)))
  have he := hb D ((Nat.zero_le _).trans_lt hd) ht
  have hf : Icc 1 (longLevel X) ⊆ smallDivisors X D :=
    fun _ hi => rank_covers hr hn he (Icc_subset_Icc_right hd.le hi) (mem_Icc.mp hi).2
  exact ⟨h,hf,rank_skips hr hn he,hd,h.all hf⟩

theorem long_match :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ D ≤ longLevel (2^k),
      Feasible D (source (2^k)) (pool (2^k) D) 2 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp full_and_dense
  refine ⟨max 12 K,le_max_left _ _,fun k hk D hD => ?_⟩
  obtain ⟨h,hf,_,hd,_⟩ := hK k ((le_max_right _ _).trans hk)
  exact (h.enlarge (pool_mono (hD.trans hd.le) _)).all ((Icc_subset_Icc_right hD).trans hf)

theorem long_slack :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ D ≤ longLevel (2^k),
      Slack D (source (2^k)) (pool (2^k) D) 2 := by
  obtain ⟨K,hk,h⟩ := long_match
  exact ⟨K,hk,fun _ hk' _ hd => (h _ hk' _ hd).slack⟩

theorem wide_slack :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ D ≤ wideLevel (2^k),
      Slack D (source (2^k)) (pool (2^k) D) 2 := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨K,hK,h⟩ := long_slack
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually wide_le_long)
  refine ⟨max K M,le_trans hK (le_max_left _ _),fun k hk D hd => ?_⟩
  exact h k ((le_max_left _ _).trans hk) D (hd.trans (hM _ ((le_max_right _ _).trans hk)))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DynBudget
/-! 当筛限较低时，容斥尾可以压到覆盖全部除数的量级。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter Finset
noncomputable section

variable {X D R z N : ℕ} {r c A : ℝ}

theorem rank_tuned [SieveScale X] (hx : 0 < X) (hl : 1 ≤ log X) (hll : 120 ≤ log (log X))
    (h : 1 ≤ r) (hh : @cutoff X (originalScale X) ≤ sieveHeight X)
    (h1 : 4 ≤ log (sieveHeight X)) (h2 : 4 ≤ log (log (sieveHeight X)))
    (hn : 1 ≤ sieveHeight X) (he : sieveHeight X = tunedHeight X r) :
    1 ≤ rankIndex X ∧ level X (1 / (12000 * r)) ≤ longLevel X := by
  have hr := zero_lt_one.trans_le h
  have h0 : 0 < log (log X) := by linarith
  have hc := relative_logs hh (zero_lt_one.trans_le hl) h1 h2
  have hj : log (log (sieveHeight X)) / 8 < (rankIndex X:ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : log (log X) ≤ 24 * (rankIndex X:ℝ) := by linarith only [hll,hc,hj]
  have he' := tuned_log_lower h h0 hn h1 he
  have hp : 0 < (longLevel X:ℝ) :=
    Nat.cast_pos.mpr (pow_pos (show 0 < sieveHeight X from hn) _)
  refine ⟨Nat.one_le_cast (α := ℝ) |>.mp (by linarith only [hll,hb]),?_⟩
  apply Nat.floor_le_of_le
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hx),← Real.le_log_iff_exp_le hp,
    longLevel,Nat.cast_pow,Real.log_pow,one_div,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hh' : 0 ≤ r * log (sieveHeight X) := mul_nonneg hr.le (by linarith)
  linarith only [he',mul_le_mul_of_nonneg_left hb hh']

def tunedExponent (r : ℝ) := min familyExponent (1 / (12000*r))

theorem tunedExponent_range (h : 1 ≤ r) :
    0 < tunedExponent r ∧ tunedExponent r < 1/2 :=
  ⟨lt_min family_range.1 (div_pos one_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h))),
    lt_of_le_of_lt (min_le_left _ _) family_range.2⟩

theorem tune_mono {a b : ℝ} (hx : 0 < X) (h : a ≤ b) : level X a ≤ level X b :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) h)

theorem tune_allocated [SieveScale X] (hx : 0 < X) (hl : 1 ≤ log X) (hll : 120 ≤ log (log X))
    (h : 1 ≤ r) (hh : @cutoff X (originalScale X) ≤ sieveHeight X)
    (h1 : 4 ≤ log (sieveHeight X)) (h2 : 4 ≤ log (log (sieveHeight X)))
    (hn : 1 ≤ sieveHeight X) (he : sieveHeight X = tunedHeight X r)
    (h3 : 4*log (log (sieveHeight X)) ≤ sqrt (log (sieveHeight X)))
    (hd : 1 ≤ D) (hd' : D ≤ X) :
    Icc 1 (min D (level X (1 / (12000 * r)))) ⊆ smallDivisors X D := by
  obtain ⟨h4,h5⟩ := rank_tuned hx hl hll h hh h1 h2 hn he
  have hb := rank_cap hl hh h1 h2 h3 hn hd hd'
  intro d hd0
  obtain ⟨hp,hl'⟩ := mem_Icc.mp hd0
  exact rank_covers h4 hn hb (mem_Icc.mpr ⟨hp,(le_min_iff.mp hl').1⟩)
    ((le_min_iff.mp hl').2.trans h5)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DynInput
/-! 完整的带符号检验。原筛限给出连贯前缀，降低筛限后可保留固定正幂。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter Finset
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

def lowSource (X z : ℕ) := @source X (customScale X z 1)
def lowPool (X z D : ℕ) := @pool X (customScale X z 1) D

variable {X E D R z N : ℕ} {C r : ℝ}

theorem tuned_ready :
    ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      let D := level X familyExponent
      ∀ r : ℝ, 1 ≤ r → r * log (log X)^2 ≤ sqrt (log X) →
      ∀ z : ℕ, 4 ≤ z → log z ≤ r * log (log X)^2 →
      let A := @smallDivisors X (customScale X z (tunedHeight X r)) D
      FeasibleOn A (lowSource X z) (lowPool X z D) ∧ Icc 1 (level X (tunedExponent r)) ⊆ A := by
  obtain ⟨c,hc,hw⟩ := wheel_input
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [power_ready 1,ht.eventually (hw.tune_ready hc),
    ht.eventually (natLog_top.eventually_ge_atTop 1),
    ht.eventually ((tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 120),
    ht.eventually ((fixed_top family_range.1).eventually_ge_atTop 1)] with k h h0 hl hll hd
  intro X D r hr hm z hz hz' A
  obtain ⟨hx,C,hp,h⟩ := h
  obtain ⟨hn,hh,ha⟩ := h0 r hr hm z hz hz'
  have he : D^6 ≤ powerLevel 1 X := by
    simpa only [D,familyExponent,powerLevel,Nat.cast_ofNat] using
      power_fit X (exponent_range 1).1 6 (by decide)
  have hX : 0 < X := by unfold X; positivity
  have hD : D ≤ X := (Nat.le_self_pow (by decide : 6 ≠ 0) D).trans
    (he.trans (h.range.trans h.xlarge))
  let _ : SieveScale X := customScale X z (tunedHeight X r)
  have hN : 1536 ≤ sieveHeight X := hn.large
  refine ⟨tuned_family (ha C h) hx hp hd he hN,?_⟩
  have h1 : 1 ≤ sieveHeight X := (by decide : 1 ≤ 1536).trans hN
  have hc' := tune_allocated (X := X) (D := D) hX hl hll hr hh hn.first hn.second h1 rfl
    hn.tilt hd hD
  exact (Icc_subset_Icc_right (le_min (tune_mono hX (min_le_left _ _))
    (tune_mono hX (min_le_right _ _)))).trans hc'

theorem tuned_match :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let X : ℕ := 2^k
      ∀ r : ℝ, 1 ≤ r → r * log (log X)^2 ≤ sqrt (log X) →
      ∀ z : ℕ, 4 ≤ z → log z ≤ r * log (log X)^2 →
      ∀ D ≤ level X (tunedExponent r), Feasible D (lowSource X z) (lowPool X z D) 2 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp tuned_ready
  refine ⟨max 12 K,le_max_left _ _,?_⟩
  intro k hk X r hr hm z hz hz' D hd
  obtain ⟨h,hf⟩ := hK k ((le_max_right _ _).trans hk) r hr hm z hz hz'
  have hX : 0 < X := by unfold X; positivity
  have he : D ≤ level X familyExponent := hd.trans (tune_mono hX (min_le_left _ _))
  let _ : SieveScale X := customScale X z 1
  exact (h.enlarge (pool_mono he _)).all ((Icc_subset_Icc_right hd).trans hf)

theorem tame_sieve (h : 0 < C) :
    ∀ᶠ X : ℕ in atTop,
      let y := ⌊exp (C * log (log X)^2)⌋₊
      4 ≤ y ∧ log y ≤ max 1 C * log (log X)^2 ∧
        max 1 C * log (log X)^2 ≤ sqrt (log X) := by
  have hr : 0 < max 1 C := lt_of_lt_of_le one_pos (le_max_left _ _)
  filter_upwards [(tendsto_log_atTop.comp natLog_top).eventually_ge_atTop (4/C+1),
    natLog_top.eventually (log_sq_small (inv_pos.mpr hr))] with X h1 h2 y
  change 4/C+1 ≤ log (log X) at h1
  have h3 : 4 ≤ C * log (log X)^2 := by
    have hp : 0 < 4/C := by positivity
    have hm : 4/C ≤ log (log X)^2 := by nlinarith only [h1,hp]
    exact le_trans ((div_le_iff₀ h).mp hm) (mul_comm _ _).le
  have h4 : 4 ≤ y := by
    apply Nat.le_floor
    push_cast
    linarith only [h3,Real.add_one_le_exp (C*log (log X)^2)]
  have hy : 0 < y := by omega
  have hb : log y ≤ C * log (log X)^2 :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hy)).mpr (Nat.floor_le (by positivity))
  exact ⟨h4,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    (le_inv_mul_iff₀ hr).mp h2⟩

theorem fixed_lower_sieve (h : 0 < C) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let X : ℕ := 2^k
      let y := ⌊exp (C * log (log X)^2)⌋₊
      let D := level X θ
      Slack D (lowSource X y) (lowPool X y D) 2 := by
  obtain ⟨K,hK,hf⟩ := tuned_match
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (tame_sieve h))
  have hr : 1 ≤ max (1:ℝ) C := le_max_left _ _
  refine ⟨_,(tunedExponent_range hr).1,(tunedExponent_range hr).2,
    max K M,hK.trans (le_max_left _ _),fun k hk => ?_⟩
  obtain ⟨hy,hy',hm⟩ := hM k ((le_max_right _ _).trans hk)
  exact (hf k ((le_max_left _ _).trans hk) (max 1 C) hr hm _ hy hy' _ le_rfl).slack

end
end GoldbachResearch.Dy03LowSieve
