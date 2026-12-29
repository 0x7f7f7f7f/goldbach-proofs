import Conjectures.TriangleLogSaving.Ec03.PrimeWindow

open Finset Real Filter

namespace EC03

namespace Mert

private theorem mass_split {x y z : ℝ} (hl : x ≤ y) (hu : y ≤ z) :
    mass ((Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) + mass ((Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime) =
      mass ((Ioc ⌊x⌋₊ ⌊z⌋₊).filter Nat.Prime) := by
  have hd : Disjoint ((Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) ((Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)
  rw [mass,mass,mass,← sum_union hd,← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hl) (Nat.floor_mono hu)]

theorem many_windows {Y : ℕ} (hs : PrimeSupply Y) {x : ℝ} (hx : Y ≤ x)
    (m : ℕ) (hu : x*2^m ≤ (Y:ℝ)^2000) :
    (m:ℝ)*(1/(10000*log Y)) ≤
      mass ((Ioc ⌊x⌋₊ ⌊x*2^m⌋₊).filter Nat.Prime) := by
  have h0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    have hl : x ≤ x*2^m := le_mul_of_one_le_right h0 (one_le_pow₀ (by norm_num))
    have he : x*2^(m+1) = 2*(x*2^m) := by rw [pow_succ]; ring
    have hle : x*2^m ≤ x*2^(m+1) := by rw [he]; linarith
    have h1 := ih (hle.trans hu)
    rw [← mass_split hl hle,he,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add h1 (hs _ (hx.trans hl) (he.symm.trans_le hu))

private theorem mass_scale {U Y : ℕ} (hu : 1 ≤ U) (hy : Y = 2^(U^1000)) :
    1/(10000*(U:ℝ)^999) ≤ (U:ℝ)*(1/(10000*log Y)) := by
  have h0 : 0 < (U:ℝ) := Nat.cast_pos.mpr hu
  have h1 := log_pos (by norm_num : (1:ℝ) < 2)
  have he : log Y = (U:ℝ)^1000*log 2 := by
    rw [hy,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [he,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 1*(10000*((U:ℝ)^1000*1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) (by norm_num)
    _ = _ := by rw [show (U:ℝ)^1000 = (U:ℝ)^999*U from pow_succ _ 999]; ring

theorem scale_base (U k : ℕ) (hk : k ≠ 0) :
    2^U ≤ 2^(U^k) ∧ U ≤ 2^(U^k) := by
  have h := Nat.le_self_pow hk U
  have hp (j : ℕ) : j < 2^j := by
    induction j with
    | zero => decide
    | succ j hj => rw [pow_succ]; omega
  exact ⟨Nat.pow_le_pow_right (by decide) h, h.trans (hp _).le⟩

theorem narrow_aux {U Y R : ℕ} (hu : 1 ≤ U) (hR : R = 2^U)
    (hy : Y = 2^(U^1000)) (hs : PrimeSupply Y)
    (x : ℝ) (hl : (Y:ℝ)^400 ≤ x) (hh : x ≤ (Y:ℝ)^1600) :
    1/(10000*(U:ℝ)^999) ≤ mass
      ((Ioc ⌊x/(R:ℝ)^6⌋₊ ⌊x/(R:ℝ)^5⌋₊).filter Nat.Prime) := by
  have hR1 : 1 ≤ R := by rw [hR]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hRY : R ≤ Y := by
    rw [hR,hy]
    exact (scale_base U 1000 (by decide)).1
  have hr1 : 1 ≤ (R:ℝ) := by exact_mod_cast hR1
  have hY1 : 1 ≤ (Y:ℝ) := by exact_mod_cast hR1.trans hRY
  have hr0 : 0 < (R:ℝ) := by linarith
  have hx : 0 ≤ x := le_trans (by positivity) hl
  have h0 : (Y:ℝ) ≤ x/(R:ℝ)^6 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (Y:ℝ)*Y^6 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0.le (Nat.cast_le.mpr hRY) 6) (by positivity)
      _ = (Y:ℝ)^7 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hY1 (by decide : 7 ≤ 400)).trans hl
  have he : x/(R:ℝ)^6*2^U = x/(R:ℝ)^5 := by
    rw [show (2:ℝ)^U = R by rw [hR,Nat.cast_pow,Nat.cast_ofNat]]
    field_simp
  have hu' : x/(R:ℝ)^6*2^U ≤ (Y:ℝ)^2000 := by
    rw [he]
    exact (div_le_self hx (one_le_pow₀ hr1)).trans
      (hh.trans (pow_le_pow_right₀ hY1 (by decide)))
  rw [← he]
  exact (mass_scale hu hy).trans (many_windows hs h0 U hu')

end Mert

theorem narrow_supply : ∀ᶠ U : ℕ in atTop,
    let R : ℕ := 2^U
    let Y : ℕ := 2^(U^1000)
    ∀ x : ℝ, (Y:ℝ)^400 ≤ x → x ≤ (Y:ℝ)^1600 →
      1 / (10000*(U:ℝ)^999) ≤
      mass ((Ioc ⌊x/(R:ℝ)^6⌋₊ ⌊x/(R:ℝ)^5⌋₊).filter Nat.Prime) := by
  obtain ⟨N,hN⟩ := primeSupply_eventually.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with U hU hu
  have hY : N ≤ 2^(U^1000) := hU.trans (Mert.scale_base U 1000 (by decide)).2
  exact Mert.narrow_aux hu rfl rfl (hN _ hY)

end EC03
