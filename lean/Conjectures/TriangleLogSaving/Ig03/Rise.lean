import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Swing
open Filter
open scoped Topology

/-- Absorb a positive power into the gap between the dyadic exponent and one half. -/
private theorem rise_cost {A q : ℝ} (hA : 0 ≤ A) (hq : 1/2 < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      4 * (A + ((↑(2^(m+1) : ℕ) : ℝ) ^ δ) + 1) *
        Real.sqrt (↑(2^(m+1) : ℕ)) * (Real.log (↑(2^(m+1) : ℕ)))^3 <
        ((2 : ℝ)^q)^m := by
  let δ : ℝ := (q - 1/2) / 2
  let B : ℝ := 4 * (A + 1 + 1)
  let r : ℝ := 2^q
  have hd : 0 < δ := by unfold δ; linarith
  have he : 0 < q - δ - 1/2 := by unfold δ; linarith
  have hb : 0 < B := by unfold B; positivity
  have hr : 0 < r := by unfold r; positivity
  have hl : ∀ᶠ x : ℝ in atTop, 4 * (A + x^δ + 1) * Real.sqrt x * (Real.log x)^3 * r < x^q := by
    have ht := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) he).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ht.eventually (gt_mem_nhds (show 0 < 1/(B*r) by positivity))] with x hx h
    have xp : 0 < x := zero_lt_one.trans_le hx
    have lx : 0 ≤ Real.log x := Real.log_nonneg hx
    change (Real.log x)^((3:ℕ):ℝ) / x^(q-δ-1/2) < 1/(B*r) at h
    rw [Real.rpow_natCast, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
        Real.rpow_sub xp, ← Real.sqrt_eq_rpow, lt_div_iff₀ (by positivity),
        Real.rpow_sub xp, lt_div_iff₀ (by positivity)] at h
    have hd' := Real.one_le_rpow hx hd.le
    have hz : 4 * (A + x^δ + 1) ≤ B * x^δ := by
      unfold B
      linarith only [mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ A + 1 by linarith)]
    calc
      _ ≤ B * x^δ * Real.sqrt x * (Real.log x)^3 * r := by gcongr
      _ < _ := by linarith only [h]
  have ht : Tendsto (fun m : ℕ => (↑(2^(m+1):ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1 < (2:ℕ))).comp (tendsto_add_atTop_nat 1))
  refine ⟨δ, hd, ?_⟩
  filter_upwards [ht.eventually hl] with m hm
  have hh : (↑(2^(m+1):ℕ):ℝ)^q = r^m * r := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm ((m+1:ℕ):ℝ), Real.rpow_mul_natCast (by norm_num), pow_succ]
  exact lt_of_mul_lt_mul_right (hm.trans_eq hh) hr.le

open Shape Extend Finset
open scoped Classical

/-- Apply the signed inequality in Is5.Z03Mangoldt at a real threshold. -/
private theorem rise_at {R : ℕ → Bool} {C δ : ℝ} {m N : ℕ}
    (hc : 1 ≤ C) (hN : 4 ≤ N) (he : 2^m + 2^m = N)
    (ho : ∀ t ≤ N, |∑ n ∈ Icc 1 t, center n| ≤ C * Real.sqrt N * (Real.log N)^2)
    (ha : (∑ n ∈ sectionAt R N, increase n) ≤ reserve)
    (hd : ((sectionAt R N).card : ℝ) ≤ 4 * size R m)
    (hk : charge C ((N:ℝ)^δ) * Real.sqrt N * (Real.log N)^3 < size R m) :
    (N:ℝ)^((1:ℝ)+δ) ≤ change R N := by
  have hl := log_big hN
  have hp : 0 < Real.log N := zero_lt_one.trans_le hl
  have hn : 0 < (N:ℝ) := by positivity
  have hs : 0 < Real.sqrt N := by positivity
  have hj : 0 ≤ (N:ℝ)^δ := (Real.rpow_pos_of_pos hn _).le
  have hx := (mass_upper R N).trans (mul_le_mul_of_nonneg_right hd hp.le)
  have hy := (mass_upper (added R) N).trans (mul_le_mul_of_nonneg_right (few ha) hp.le)
  have hu : size R m / 2 ≤ mass R (2^m) := by
    apply le_trans _ (mass_lower R (2^m))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have hh := margin hc hj hs hl hk hx hy (mass_nn _ _) hu
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have hv := hh.trans_le (lower R he.le ho)
  rw [Real.rpow_add hn, Real.rpow_one, mul_comm]
  exact (le_mul_of_one_le_right (mul_nonneg hj hn.le) (one_le_pow₀ hl)).trans hv.le

theorem growth {R : ℕ → Bool}
    (ha : ∀ N, (∑ n ∈ sectionAt R N, increase n) ≤ reserve)
    (hsize : ∀ᶠ m : ℕ in atTop, rate ^ m < size R m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, size R (m+1) ≤ 4 * size R m →
      ((2:ℝ)^(m+1))^((1:ℝ)+δ) ≤ change R (2^(m+1)) := by
  obtain ⟨C,hC,ho⟩ := ordinary
  have hA : 0 ≤ 16*reserve + 8*C := by linarith [reserve_pos]
  obtain ⟨δ,hδ,hg⟩ := rise_cost hA q_lower
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hsize, hg, eventually_ge_atTop (1:ℕ)] with m hm hcost hm1
  intro hd
  have he : 2^m + 2^m = (2:ℕ)^(m+1) := by rw [pow_succ]; omega
  have hN : 4 ≤ (2:ℕ)^(m+1) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ m+1)
  have hk : charge C ((↑(2^(m+1):ℕ) : ℝ)^δ) * Real.sqrt (↑(2^(m+1):ℕ)) *
      (Real.log (↑(2^(m+1):ℕ)))^3 < size R m :=
    hcost.trans hm
  have bound := rise_at (R := R) hC hN he (ho _ hN) (ha _) hd hk
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound

end Swing
