import Conjectures.TriangleLogSaving.Hd04.ThinBand

open Finset Filter Real

namespace HD04.DC

private theorem log_lower {D : Finset ℕ} {Y : ℕ} (hy : 2 ≤ Y)
    (hd : ∀ p ∈ D, Y ≤ p) :
    (D.card:ℝ)*log Y ≤ ∑ p ∈ D, log p := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => log_le_log (by positivity) (Nat.cast_le.mpr (hd p hp))

private theorem logs_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem theta_control (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, (Y:ℝ) ≤ x →
      (1-ε)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1+ε)*x := by
  obtain ⟨r,hr⟩ := (Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (show 1-ε < 1 by linarith)).and
      (eventually_lt_nhds (show 1 < 1+ε by linarith)))).exists_forall_of_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
    eventually_ge_atTop (2:ℕ)] with Y hy hy'
  intro x hx
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  change r ≤ (Y:ℝ) at hy
  obtain ⟨h1,h2⟩ := hr x (hy.trans hx)
  exact ⟨((lt_div_iff₀ hx').mp h1).le, ((div_lt_iff₀ hx').mp h2).le⟩

theorem card_control :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, Y ≤ d → ∀ D : Finset ℕ,
    (∀ p ∈ D, p.Prime ∧ Y ≤ p ∧ p ≤ d) →
      (D.card:ℝ) ≤ 4*(d:ℝ)/log Y := by
  filter_upwards [theta_control 3 (by norm_num),eventually_ge_atTop (2:ℕ)] with Y hy hy'
  intro d hd D hD
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hy')
  rw [le_div_iff₀ hlog]
  apply (log_lower hy' (fun p hp => (hD p hp).2.1)).trans
  have sub : D ⊆ (Ioc 0 ⌊(d:ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,_,hu⟩ := hD p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,by simpa only [Nat.floor_natCast] using hu⟩,pr⟩
  calc
    _ ≤ Chebyshev.theta d := sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => logs_nonneg p (mem_filter.mp hp).2)
    _ ≤ (1+3)*(d:ℝ) := (hy d (Nat.cast_le.mpr hd)).2
    _ = _ := by ring

theorem near_control {Y : ℕ} {D : Finset ℕ} {l u : ℝ} (hy : 2 ≤ Y)
    (hl : 0 ≤ l) (hu : l ≤ u)
    (hD : ∀ p ∈ D, p.Prime ∧ Y ≤ p ∧ l < p ∧ (p:ℝ) ≤ u) :
    (D.card:ℝ)*log Y ≤ Chebyshev.theta u - Chebyshev.theta l := by
  apply (log_lower hy (fun p hp => (hD p hp).2.1)).trans
  have sub : (Ioc 0 ⌊l⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊u⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨⟨h1,h2⟩,h3⟩ := (show (0<p ∧ p ≤ ⌊l⌋₊) ∧ p.Prime from by
      simpa only [mem_filter,mem_Ioc] using hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans (Nat.floor_mono hu)⟩,h3⟩
  rw [Chebyshev.theta, Chebyshev.theta, ← sum_sdiff_eq_sub sub]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpr,_,hp1,hp2⟩ := hD p hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hpr.pos,(Nat.le_floor_iff (hl.trans hu)).mpr hp2⟩,hpr⟩,?_⟩
    intro h
    exact ((Nat.floor_lt hl).mpr hp1).not_ge (mem_Ioc.mp (mem_filter.mp h).1).2
  · intro p hp _
    exact logs_nonneg p (mem_filter.mp (mem_sdiff.mp hp).1).2

theorem thin_size {Y d : ℕ} {D : Finset ℕ} (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d)
    (hD : Thin Y d D) (t : ℕ) (ht : t ∈ D) : Y ≤ t := by
  have h1 := Nat.le_self_pow (by decide : 52 ≠ 0) Y
  exact h1.trans (hD.large hy hd t ht).le

theorem thin_card :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, ∀ D : Finset ℕ, 2*Y^125 ≤ d →
      Thin Y d D → (D.card:ℝ) ≤ 4*(d:ℝ)/log Y := by
  filter_upwards [card_control,eventually_ge_atTop (2:ℕ)] with Y h hy
  intro d D hd hD
  have hY := Nat.le_self_pow (by decide : 125 ≠ 0) Y
  apply h d (by omega) D
  exact fun p hp => ⟨(hD.shape p hp).2.2,thin_size hy hd hD p hp,(hD.shape p hp).2.1⟩

end HD04.DC
