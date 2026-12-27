import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Finset intervalIntegral

namespace P61.Base.Seed
noncomputable section

def box (h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in x - h/2..x + h/2, v t) / h

def Radius (v : ℝ → ℝ) (R : ℝ) : Prop := ∀ x, v x ≠ 0 → |x| ≤ R

variable {v : ℝ → ℝ} {h k R : ℝ}

theorem Radius.mono (hv : Radius v R) {r : ℝ} (hr : R ≤ r) : Radius v r :=
  fun x hx => (hv x hx).trans hr

theorem Radius.compact (hv : Radius v R) : HasCompactSupport v :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    (fun x hx => abs_le.mp (hv x hx))

theorem Radius.box (hv : Radius v R) (hh : 0 < h) : Radius (box h v) (R + h/2) := by
  intro x hx
  by_contra! he
  apply hx
  unfold Seed.box
  have ht : ∀ t ∈ Set.uIcc (x - h/2) (x + h/2), v t = 0 := by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    by_contra hne
    obtain ⟨ha, hb⟩ := abs_le.mp (hv t hne)
    exact (not_le.mpr he) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [integral_congr (g := fun _ => 0) (fun t ht' => ht t ht')]
  simp

theorem box_continuous (hv : Continuous v) (h : ℝ) : Continuous (box h v) := by
  have hc := continuous_primitive (μ := volume) (fun a b => hv.intervalIntegrable a b) 0
  have he : box h v = fun x =>
      ((∫ t in 0..x + h/2, v t) - ∫ t in 0..x - h/2, v t) / h := by
    funext x
    rw [integral_interval_sub_left (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
    rfl
  rw [he]
  exact ((hc.comp (continuous_id.add_const _)).sub
    (hc.comp (show Continuous (fun x : ℝ => x - h/2) from continuous_id.sub continuous_const))).div_const _

theorem box_even (hv : ∀ x, v (-x) = v x) (h x : ℝ) : box h v (-x) = box h v x := by
  unfold box
  have hh := integral_comp_neg (a := x - h/2) (b := x + h/2) v
  simp only [hv] at hh
  rw [hh, show -(x + h/2) = -x - h/2 by ring, show -(x - h/2) = -x + h/2 by ring]

theorem box_nonneg (hv : ∀ x, 0 ≤ v x) (hh : 0 < h) (x : ℝ) : 0 ≤ box h v x :=
  div_nonneg (integral_nonneg_of_forall (by linarith) hv) hh.le

theorem ray_cut (hv : Radius v R) (hh : 0 < h) {N : ℕ} {x : ℝ} (hn : R < x + N * h) :
    ray h v x = ∑ n ∈ range N, v (x + n * h) := by
  apply tsum_eq_sum
  intro n hne
  have hle : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt (mt mem_range.mpr hne)
  by_contra h
  linarith [(le_abs_self _).trans (hv _ h), mul_le_mul_of_nonneg_right hle hh.le]

private theorem ray_box (hv : Continuous v) (hr : Radius v R) (hh : 0 < h)
    {N : ℕ} {x : ℝ} (hn : R < x - h/2 + N * h) :
    ray h (box h v) x = (∫ t in x - h/2..x - h/2 + N*h, v t) / h := by
  rw [ray_cut (hr.box hh) hh (N := N) (by linarith)]
  let u : ℕ → ℝ := fun n => x - h/2 + n * h
  have ha (n : ℕ) : box h v (x + n*h) = (∫ t in u n..u (n+1), v t) / h := by
    unfold u box
    push_cast
    ring_nf
  simp only [ha, ← sum_div]
  rw [sum_integral_adjacent_intervals (a := u) (fun _ _ => hv.intervalIntegrable _ _)]
  simp [u]

theorem period_box (hv : Continuous v) (hr : Radius v R) (he : ∀ x, v (-x) = v x)
    (hh : 0 < h) (x : ℝ) : period h (box h v) x = (∫ t, v t) / h := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x| + h) / h)
  have hh' := (div_lt_iff₀ hh).mp hN
  have hx := abs_le.mp (le_refl |x|)
  have h₁ : R < x - h/2 + N * h := by linarith [hx.1]
  have h₂ : R < h - x - h/2 + N * h := by linarith [hx.2]
  unfold period
  rw [ray_box hv hr hh h₁, ray_box hv hr hh h₂, ← add_div, add_comm]
  have hn := integral_comp_neg (a := h - x - h/2) (b := h - x - h/2 + N*h) v
  simp only [he] at hn
  rw [hn, show -(h - x - h/2) = x - h/2 by ring,
    integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  congr 1
  apply integral_eq_integral_of_support_subset
  intro z hz
  obtain ⟨ha, hb⟩ := abs_le.mp (hr z hz)
  exact ⟨by linarith, by linarith⟩

private theorem box_sum (hv : Continuous v) (h k x : ℝ) (N : ℕ) :
    (∑ n ∈ range N, box k v (x + n * h)) =
      (∫ t in x - k/2..x + k/2, ∑ n ∈ range N, v (t + n * h)) / k := by
  rw [intervalIntegral.integral_finsetSum (f := fun n : ℕ => fun t => v (t + n * h))
    (fun _ _ => (hv.comp (continuous_id.add_const _)).intervalIntegrable _ _), sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_comp_add_right]
  unfold box
  ring_nf

theorem period_preserved (hv : Continuous v) (hr : Radius v R) (hh : 0 < h) (hk : 0 < k)
    {w : ℝ} (hp : ∀ x, period h v x = w) (x : ℝ) : period h (box k v) x = w := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x| + k) / h)
  have hh' := (div_lt_iff₀ hh).mp hN
  have hx := abs_le.mp (le_refl |x|)
  let f := fun z : ℝ => ∑ n ∈ range N, v (z + n * h)
  have hc : Continuous f :=
    continuous_finsetSum _ (fun _ _ => hv.comp (continuous_id.add_const _))
  have hi : ∀ t ∈ Set.uIcc (x - k/2) (x + k/2), f t + f (h - t) = w := by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    have h₁ : R < t + N * h := by linarith [hx.1, ht.1]
    have h₂ : R < h - t + N * h := by linarith [hx.2, ht.2]
    rw [← hp t, period, ray_cut hr hh h₁, ray_cut hr hh h₂]
  have h₁ : R + k/2 < x + N * h := by linarith [hx.1]
  have h₂ : R + k/2 < h - x + N * h := by linarith [hx.2]
  unfold period
  rw [ray_cut (hr.box hk) hh h₁, ray_cut (hr.box hk) hh h₂,
    box_sum hv, box_sum hv, ← add_div]
  have ht := integral_comp_sub_left (a := x - k/2) (b := x + k/2) f h
  rw [show h - (x + k/2) = h - x - k/2 by ring, show h - (x - k/2) = h - x + k/2 by ring] at ht
  change ((∫ t in x - k/2..x + k/2, f t) +
    ∫ t in h - x - k/2..h - x + k/2, f t) / k = w
  rw [← ht, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun t => f (h - t)) from hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
    integral_congr (g := fun _ => w) (fun t htt => hi t htt), intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

theorem mass_of_period (hv : Continuous v) (hr : Radius v R) (he : ∀ x, v (-x) = v x)
    (hh : 0 < h) (hp : ∀ x, period h v x = 1 / h) : (∫ t, v t) = 1 := by
  have heq := period_preserved hv hr hh hh hp 0
  rw [period_box hv hr he hh] at heq
  exact (div_left_inj₀ hh.ne').mp heq

theorem Balance.initial_mass {B : Base} (b : Balance B v) (hv : Continuous v) :
    (∫ x, v x) = 1 :=
  mass_of_period hv (R := 7) b.support b.even (d_pos B) b.pd

theorem Shape.initial_continuous {B : Base} {κ δ : ℝ} (b : Shape B v κ) (hv : Continuous v)
    (hδ : 0 < δ) (hd : ∀ x, |x| ≤ 2 → δ ≤ v x) :
    B.Initial v (kernel B v) δ κ :=
  b.initial hv.measurable (hv.integrable_of_hasCompactSupport
    (Radius.compact (R := 7) b.support)) (b.initial_mass hv) hδ hd

end
end P61.Base.Seed
