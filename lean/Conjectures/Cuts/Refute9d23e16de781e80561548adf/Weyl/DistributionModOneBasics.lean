import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
CC0 1.0 Universal. https://creativecommons.org/publicdomain/zero/1.0/
Adapted from rwst/Pisot-Cantor-61 at a464f1cd3c8d14229a2f1d7881773987446d0df0
BertinPisot/DistributionModOneBasics.lean
-/

namespace Bertin

open Filter
open scoped Topology goldenRatio

noncomputable def ε (x : ℝ) : ℝ := x - round x

theorem self_eq_round_add_ε (x : ℝ) : x = round x + ε x := by rw [ε]; ring

theorem ε_mem_Ico (x : ℝ) : ε x ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by
  have h1 := Int.floor_le (x + 1/2)
  have h2 := Int.lt_floor_add_one (x + 1/2)
  rw [ε, round_eq, Set.mem_Ico]
  exact ⟨by linarith, by linarith⟩

theorem existsUnique_intPart (x : ℝ) :
    ∃! e : ℤ, x - (e : ℝ) ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by
  refine ⟨round x, ?_, ?_⟩
  · have := ε_mem_Ico x; rwa [ε] at this
  · intro e he
    have h := ε_mem_Ico x; rw [ε] at h
    rw [Set.mem_Ico] at he h
    have hlt : (e : ℝ) - round x < 1 := by linarith [h.2, he.1]
    have hgt : (-1 : ℝ) < (e : ℝ) - round x := by linarith [h.1, he.2]
    have e1 : e - round x < 1 := by exact_mod_cast hlt
    have e2 : -1 < e - round x := by exact_mod_cast hgt
    omega

theorem finite_range_fract_mul_of_not_irrational (α : ℝ) (hα : ¬ Irrational α) :
    (Set.range fun n : ℕ => Int.fract ((n : ℝ) * α)).Finite := by

  obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := by
    simpa [Irrational, not_not] using hα

  apply Set.Finite.subset (Set.finite_range (fun k : Fin q.den => Int.fract ((k : ℝ) * (q : ℝ))))
  rintro _ ⟨n, rfl⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz

  have hd : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def]; field_simp
  refine ⟨⟨n % q.den, Nat.mod_lt n q.pos⟩, ?_⟩
  show Int.fract ((↑(n % q.den) : ℝ) * (q : ℝ)) = Int.fract ((↑n : ℝ) * (q : ℝ))

  have hsplit : (↑n : ℝ) = (↑(n % q.den) : ℝ) + (↑(n / q.den) : ℝ) * (q.den : ℝ) := by
    have h := Nat.mod_add_div n q.den
    have h2 : ((n % q.den + q.den * (n / q.den) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
    push_cast at h2; linarith
  rw [hsplit, add_mul, mul_assoc, hd,
    show (↑(n / q.den) : ℝ) * (↑q.num : ℝ) = Int.cast ((↑(n / q.den) : ℤ) * q.num) from by
      rw [Int.cast_mul, Int.cast_natCast],
    Int.fract_add_intCast]

theorem goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    φ ^ n + ψ ^ n = ((2 * Nat.fib (n + 1) - Nat.fib n : ℤ) : ℝ) := by
  have h1 := Real.fib_succ_sub_goldenConj_mul_fib n
  have h2 := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hsum := Real.goldenRatio_add_goldenConj
  push_cast
  linear_combination -h1 - h2 - (Nat.fib n : ℝ) * hsum

theorem abs_goldenConj_lt_one : |ψ| < 1 := by
  rw [abs_lt]; exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩

theorem goldenConj_lt_neg_half : ψ < -(1/2) := by
  rw [Real.goldenConj]
  have : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith

theorem ε_goldenRatio_pow (n : ℕ) (hn : 2 ≤ n) : ε (φ ^ n) = -(ψ ^ n) := by
  have hint := goldenRatio_pow_add_goldenConj_pow n
  have habsψ : |ψ| < 1 := abs_goldenConj_lt_one
  have hsqlt : ψ ^ 2 < 1/2 := by rw [Real.goldenConj_sq]; linarith [goldenConj_lt_neg_half]
  have habs : |ψ ^ n| ≤ ψ ^ 2 := by
    rw [abs_pow, ← sq_abs ψ]
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
    rw [pow_add]
    have h1 : |ψ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg ψ) habsψ.le
    have h2 : (0 : ℝ) ≤ |ψ| ^ 2 := pow_nonneg (abs_nonneg ψ) 2
    nlinarith [h1, h2]
  have hsmall : -(ψ ^ n) ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by
    have hlt2 := abs_lt.mp (lt_of_le_of_lt habs hsqlt)
    rw [Set.mem_Ico]
    exact ⟨by linarith [hlt2.2], by linarith [hlt2.1]⟩
  have hsplit : φ ^ n = ((2 * Nat.fib (n + 1) - Nat.fib n : ℤ) : ℝ) + (-(ψ ^ n)) := by
    linarith [hint]
  rw [ε, hsplit, round_intCast_add, round_eq_zero_iff.mpr hsmall]
  push_cast; ring

theorem tendsto_ε_goldenRatio_pow :
    Tendsto (fun n => ε (φ ^ n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => -(ψ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_goldenConj_lt_one).neg
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [ε_goldenRatio_pow n hn]

theorem infinite_mapClusterPt_one_div_minFac :
    {x : ℝ | MapClusterPt x atTop (fun n => 1 / (Nat.minFac n : ℝ))}.Infinite := by

  have hcluster : ∀ q : ℕ, q.Prime →
      MapClusterPt (1 / (q : ℝ)) atTop (fun n => 1 / (Nat.minFac n : ℝ)) := by
    intro q hq
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hfreq : ∃ᶠ n in atTop, (fun n => 1 / (Nat.minFac n : ℝ)) n = 1 / (q : ℝ) := by
      rw [Filter.frequently_atTop]
      intro m
      refine ⟨q ^ (m + 1), ?_, ?_⟩
      · have hb : m + 1 < q ^ (m + 1) := Nat.lt_pow_self hq.one_lt
        omega
      · have hk1 : q ^ (m + 1) ≠ 1 := (Nat.one_lt_pow (Nat.succ_ne_zero m) hq.one_lt).ne'
        have hp := Nat.minFac_prime hk1
        have hd : Nat.minFac (q ^ (m + 1)) ∣ q :=
          (Nat.Prime.prime hp).dvd_of_dvd_pow (Nat.minFac_dvd _)
        have hmin : Nat.minFac (q ^ (m + 1)) = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
        show (1 : ℝ) / (Nat.minFac (q ^ (m + 1)) : ℝ) = 1 / (q : ℝ)
        rw [hmin]
    refine hfreq.mono fun n hn => ?_
    change (1 : ℝ) / (Nat.minFac n : ℝ) = 1 / (q : ℝ) at hn
    show (1 : ℝ) / (Nat.minFac n : ℝ) ∈ s
    rw [hn]
    exact mem_of_mem_nhds hs

  have hInj : Set.InjOn (fun q : ℕ => 1 / (q : ℝ)) {q | q.Prime} := by
    intro p _ q _ hpq
    simp only [one_div, inv_inj] at hpq
    exact_mod_cast hpq
  have hsub : (fun q : ℕ => 1 / (q : ℝ)) '' {q | q.Prime} ⊆
      {x : ℝ | MapClusterPt x atTop (fun n => 1 / (Nat.minFac n : ℝ))} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hcluster q hq
  exact ((Set.infinite_image_iff hInj).2 Nat.infinite_setOfPred_prime).mono hsub

theorem not_dense_one_div_minFac :
    ¬ Set.Ico (-(1/2) : ℝ) (1/2) ⊆ closure (Set.range (fun n => 1 / (Nat.minFac n : ℝ))) := by
  intro hsub
  have hmem : (-(1/4) : ℝ) ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by constructor <;> norm_num
  have hcl : closure (Set.range (fun n => 1 / (Nat.minFac n : ℝ))) ⊆ Set.Ici (0 : ℝ) :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact Set.mem_Ici.2 (by positivity)) isClosed_Ici
  have h4 := hcl (hsub hmem)
  rw [Set.mem_Ici] at h4; norm_num at h4

theorem exists_eps_log_mem_Ico (a b : ℝ) (ha : -(1/2) ≤ a) (hab : a < b) (hb : b ≤ 1/2) :
    ∃ n : ℕ, 1 ≤ n ∧ ε (Real.log n) ∈ Set.Ico a b := by
  have hexp : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / (Real.exp b - Real.exp a)))
  have hminv : 1 / (Real.exp b - Real.exp a) < m := lt_of_le_of_lt (le_max_right _ _) hm
  set L := Real.exp ((m : ℝ) + a) with hL
  set R := Real.exp ((m : ℝ) + b) with hR
  have hLpos : 0 < L := by rw [hL]; exact Real.exp_pos _
  have hRL : R - L = Real.exp (m : ℝ) * (Real.exp b - Real.exp a) := by
    rw [hL, hR, Real.exp_add, Real.exp_add]; ring
  have hLR : L + 1 ≤ R := by
    have hexpm : (1 : ℝ) / (Real.exp b - Real.exp a) < Real.exp (m : ℝ) :=
      lt_of_lt_of_le hminv (by linarith [Real.add_one_le_exp (m : ℝ)])
    rw [div_lt_iff₀ hexp] at hexpm
    linarith [hRL, hexpm]

  set N : ℤ := ⌈L⌉ with hN
  have hNpos : 0 < N := by rw [hN]; exact Int.ceil_pos.mpr hLpos
  have hNrpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNL : L ≤ (N : ℝ) := Int.le_ceil L
  have hNR : (N : ℝ) < R := by
    have h := Int.ceil_lt_add_one L; rw [← hN] at h; linarith [hLR]

  have hlogL : (m : ℝ) + a ≤ Real.log N := by
    have := Real.log_le_log hLpos hNL; rwa [hL, Real.log_exp] at this
  have hlogR : Real.log N < (m : ℝ) + b := by
    have := Real.log_lt_log hNrpos hNR; rwa [hR, Real.log_exp] at this
  refine ⟨N.toNat, by omega, ?_⟩
  have hcast : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hNpos.le
  rw [hcast]

  have hround : round (Real.log N) = (m : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [hlogL, hlogR]
  rw [ε, hround, Set.mem_Ico]
  push_cast
  constructor <;> linarith [hlogL, hlogR]

theorem dense_eps_log :
    Set.Ico (-(1/2) : ℝ) (1/2) ⊆ closure (Set.range (fun n : ℕ => ε (Real.log n))) := by
  intro x hx
  rw [Set.mem_Ico] at hx
  rw [Metric.mem_closure_iff]
  intro δ hδ

  set a := max (-(1/2)) (x - δ/2) with ha'
  set b := min (1/2) (x + δ/2) with hb'
  have hax : a ≤ x := max_le hx.1 (by linarith)
  have hxb : x < b := lt_min hx.2 (by linarith)
  have ha2 : -(1/2) ≤ a := le_max_left _ _
  have hb2 : b ≤ 1/2 := min_le_left _ _
  have hba : b - a ≤ δ := by
    have h1 : b ≤ x + δ/2 := min_le_right _ _
    have h2 : x - δ/2 ≤ a := le_max_right _ _
    linarith
  obtain ⟨n, _, hn⟩ := exists_eps_log_mem_Ico a b ha2 (lt_of_le_of_lt hax hxb) hb2
  rw [Set.mem_Ico] at hn
  refine ⟨ε (Real.log n), Set.mem_range_self n, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2, hax, hxb, hba]

theorem mapClusterPt_zero_of_rational_limitPoint (x : ℕ → ℝ) (d : ℕ) (r : AddCircle (1 : ℝ))
    (hr : MapClusterPt r atTop (fun n => ((x n : ℝ) : AddCircle (1 : ℝ))))
    (hdr : d • r = 0) :
    MapClusterPt (0 : AddCircle (1 : ℝ)) atTop
      (fun n => (((d : ℝ) * x n : ℝ) : AddCircle (1 : ℝ))) := by

  have hcont : ContinuousAt (fun t : AddCircle (1 : ℝ) => d • t) r := by fun_prop
  have h := MapClusterPt.continuousAt_comp hcont hr
  rw [hdr] at h

  have hfun : (fun n => (((d : ℝ) * x n : ℝ) : AddCircle (1 : ℝ)))
      = (fun t : AddCircle (1 : ℝ) => d • t) ∘ (fun n => ((x n : ℝ) : AddCircle (1 : ℝ))) := by
    funext n
    simp only [Function.comp_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [hfun]
  exact h

def limitPointsModOne (x : ℕ → ℝ) : Set (AddCircle (1 : ℝ)) :=
  {r | MapClusterPt r atTop (fun n => ((x n : ℝ) : AddCircle (1 : ℝ)))}

def irrationalLimitPointsModOne (x : ℕ → ℝ) : Set (AddCircle (1 : ℝ)) :=
  {r ∈ limitPointsModOne x | addOrderOf r = 0}

end Bertin
