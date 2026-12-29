import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Local prime supply from the theta form of the prime number theorem. -/
open Finset Filter Real
noncomputable section
namespace EG02

def smallC : ℝ := 1 / 20000

theorem smallC_pos : 0 < smallC := by norm_num [smallC]

def band (Y a b : ℕ) := (Ioc (Y^a) (Y^b)).filter Nat.Prime

theorem mem_band {Y a b p : ℕ} :
    p ∈ band Y a b ↔ p.Prime ∧ Y^a < p ∧ p ≤ Y^b := by
  simp only [band,mem_filter,mem_Ioc,and_comm]

def win (x : ℝ) : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

theorem mem_win {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ win x ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2*x := by
  rw [win, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]
  tauto

theorem theta_diff (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta (2*x) - Chebyshev.theta x = ∑ p ∈ win x, log p := by
  have he : (Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊2*x⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_Ioc] at *
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  rw [Chebyshev.theta, Chebyshev.theta, ← sum_sdiff_eq_sub he]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff, win]
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩, hpr⟩, hnot⟩
    exact ⟨⟨lt_of_not_ge (fun le => hnot ⟨⟨hp,le⟩, hpr⟩),hq⟩, hpr⟩
  · rintro ⟨⟨hp,hq⟩, hpr⟩
    exact ⟨⟨⟨hpr.pos,hq⟩,hpr⟩,fun h => hp.not_ge h.1.2⟩

def PrimeSupply (Y : ℕ) : Prop := ∀ x : ℝ, Y ≤ x → 2*x ≤ (Y:ℝ)^2000 →
    1 / (10000 * log Y) ≤ mass (win x)

theorem primeSupply_eventually : ∀ᶠ Y : ℕ in atTop, PrimeSupply Y := by
  have he := Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (show (4:ℝ)/5 < 1 by norm_num)).and
      (eventually_lt_nhds (show (1:ℝ) < 6/5 by norm_num)))
  obtain ⟨R,hR⟩ := he.exists_forall_of_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    eventually_ge_atTop (2:ℕ)] with Y hY h2
  intro x hx htop
  have hy : 1 < (Y:ℝ) := by exact_mod_cast h2
  have hl := Real.log_pos hy
  have hp : 0 < x := by linarith
  have hm := (lt_div_iff₀ (by positivity : 0 < 2*x)).mp
    (hR (2*x) (by change R ≤ (Y : ℝ) at hY; linarith)).1
  have hn := (div_lt_iff₀ hp).mp (hR x (hY.trans hx)).2
  have ht : 2/5*x ≤ ∑ p ∈ win x, log p := by
    rw [← theta_diff x hp.le]
    linarith
  have hu : (∑ p ∈ win x, log p) ≤ (2000*log Y * (2*x)) * mass (win x) := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro p h
    have hq := (mem_win hp.le p).mp h
    have hpp : 0 < (p:ℝ) := hp.trans hq.2.1
    calc
      log p ≤ log ((Y : ℝ)^2000) := log_le_log hpp (hq.2.2.trans htop)
      _ = 2000 * log Y := by rw [Real.log_pow]; norm_num
      _ ≤ 2000 * log Y * (2*x) * (p:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpp]
        exact mul_le_mul_of_nonneg_left hq.2.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith [ht.trans hu]

private theorem natlog_bound (Y : ℕ) (hy : 2 ≤ Y) :
    log Y ≤ 2 * (Nat.log 2 Y : ℝ) := by
  have h : (Y:ℝ) < 2 ^ (Nat.log 2 Y + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) Y
  have h1 : 1 ≤ (Nat.log 2 Y : ℝ) :=
    Nat.one_le_cast.mpr (Nat.log_pos (by decide) hy)
  have h2 := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h.le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2
  have : log 2 ≤ (1:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

theorem PrimeSupply.band_lower {Y a b : ℕ} (h : PrimeSupply Y) (hy : 2 ≤ Y)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2000) : smallC ≤ mass (band Y a b) := by
  let m := Nat.log 2 Y
  let u (j : ℕ) : ℝ := (Y:ℝ)^a * 2^j
  have h1 : (1:ℝ) < Y := by exact_mod_cast hy
  have h2 : (1:ℝ) ≤ Y := h1.le
  have hlog : 0 < log Y := Real.log_pos h1
  have hor (i j : ℕ) (hij : i < j) : 2*u i ≤ u j := by
    calc
      2*u i = (Y:ℝ)^a * 2^(i+1) := by simp only [u, pow_succ];ring
      _ ≤ u j := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) (by positivity)
  have hlo (j : ℕ) : (Y:ℝ)^a ≤ u j := le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (by norm_num))
  have hhi (j : ℕ) (hj : j ∈ range m) : 2*u j ≤ (Y:ℝ)^b := by
    calc
      2*u j ≤ u m := hor _ _ (mem_range.mp hj)
      _ ≤ (Y:ℝ)^a * Y := mul_le_mul_of_nonneg_left (by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : Y ≠ 0))) (by positivity)
      _ = (Y:ℝ)^(a+1) := (pow_succ _ _).symm
      _ ≤ (Y:ℝ)^b := pow_le_pow_right₀ h2 hab
  have hup (j : ℕ) : 0 ≤ u j := by unfold u; positivity
  have dis : (↑(range m) : Set ℕ).PairwiseDisjoint (fun j => win (u j)) := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro p hi hj
    have hpi := (mem_win (hup i) p).mp hi
    have hpj := (mem_win (hup j) p).mp hj
    rcases lt_or_gt_of_ne hij with lt|lt
    · exact hpj.2.1.not_ge (hpi.2.2.trans (hor _ _ lt))
    · exact hpi.2.1.not_ge (hpj.2.2.trans (hor _ _ lt))
  have sub : (range m).biUnion (fun j => win (u j)) ⊆ band Y a b := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hlo',hhi'⟩ := (mem_win (hup j) p).mp hp
    exact mem_band.mpr ⟨hp, by exact_mod_cast (hlo j).trans_lt hlo',
      by exact_mod_cast hhi'.trans (hhi j hj)⟩
  calc
    smallC ≤ (m:ℝ) * (1 / (10000 * log Y)) := by
      rw [smallC, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      unfold m
      linarith [natlog_bound Y hy]
    _ = ∑ _j ∈ range m, (1 / (10000 * log Y)) := by simp
    _ ≤ ∑ j ∈ range m, mass (win (u j)) := by
      refine sum_le_sum fun j hj => h (u j) ?_ ((hhi j hj).trans (pow_le_pow_right₀ h2 hb))
      exact (le_self_pow₀ h2 (by omega : a ≠ 0)).trans (hlo j)
    _ = mass ((range m).biUnion (fun j => win (u j))) := by
      unfold mass
      rw [sum_biUnion dis]
    _ ≤ mass (band Y a b) := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)

end EG02
