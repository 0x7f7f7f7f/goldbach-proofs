import Conjectures.TriangleLogSaving.Wp02.Defs
/- Adapted from WP03 by allezgavin. -/
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

theorem ypos (j : ℕ) : 0 < Y j := by unfold Y; positivity

theorem ypos1 (j : ℕ) : 1 ≤ Y j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

def scale (j : ℕ) : ℝ := exp (1 / Y j) - 1

theorem scale_bounds (j : ℕ) : 0 ≤ scale j ∧ scale j ≤ 2 / Y j := by
  have h0 : 0 ≤ 1 / Y j := by have := ypos j; positivity
  have h1 : 1 / Y j ≤ 1 := div_le_self zero_le_one (ypos1 j)
  refine ⟨sub_nonneg.mpr (Real.one_le_exp h0),?_⟩
  have ht := Real.abs_exp_sub_one_le (x := 1 / Y j) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at ht
  exact (le_abs_self _).trans (ht.trans_eq (by ring))

def delta (r j k : ℕ) : ℕ := ⌊scale j * (k:ℝ)⌋₊ + r

def jump (r j k : ℕ) := (E (k + delta r j k) - E k)^2

def flux (j k : ℕ) := 1 + ∑ r ∈ Finset.range 4, jump r j k

def band (j m : ℕ) := ∑ k ∈ Finset.Ico (2^m) (2^(m+1)), flux j k

theorem delta_mono (r j : ℕ) : Monotone (delta r j) := by
  intro x y h
  exact Nat.add_le_add_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (scale_bounds j).1)) _

theorem flux_nn (j k : ℕ) : 0 ≤ flux j k := by unfold flux jump; positivity

theorem band_nn (j m : ℕ) : 0 ≤ band j m :=
  Finset.sum_nonneg fun k _ => flux_nn j k

theorem delta_bound {r j m i k : ℕ} (hr : r < 4) (hi : i ≤ m)
    (hij : i ≤ j) (hk : k ∈ Finset.Ico (2^m) (2^(m+1))) :
    delta r j k ≤ 8 * 2^(m-i) := by
  have hkm : (k:ℝ) ≤ 2 * Y m := by
    have h := (Finset.mem_Ico.mp hk).2.le
    unfold Y
    rw [mul_comm, ← pow_succ]
    exact_mod_cast h
  have hji : Y i ≤ Y j := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij
  have hz : scale j * (k:ℝ) ≤ 4 * (2:ℝ)^(m-i) :=
    calc
      _ ≤ (2 / Y i) * (2 * Y m) :=
        mul_le_mul ((scale_bounds j).2.trans (div_le_div_of_nonneg_left (by norm_num) (ypos i) hji))
          hkm (by positivity) (by have := ypos i; positivity)
      _ = _ := by unfold Y; rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hi]; ring
  have hv : ⌊scale j * (k:ℝ)⌋₊ ≤ 4 * 2^(m-i) := by
    have := (Nat.floor_le (mul_nonneg (scale_bounds j).1 (Nat.cast_nonneg k))).trans hz
    exact_mod_cast this
  have : 0 < (2:ℕ)^(m-i) := by positivity
  unfold delta
  omega

theorem reprE (x : ℝ) : R x = E ⌊x⌋₊ + ((⌊x⌋₊:ℝ) - x) := by
  simp only [E, z, R, psi, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel, mul_one]
  ring

theorem shift_bound {j k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (log (k:ℝ)) (log ((k:ℝ)+1))) :
    (R (exp (t + 1/Y j)) - R (exp t))^2 ≤ 2 * flux j k := by
  have hp := exp_pos t
  have h1 : (k:ℝ) ≤ exp t := by
    by_cases h : 0 < (k:ℝ)
    · exact (log_le_iff_le_exp h).mp ht.1
    · linarith
  have h2 : exp t < (k:ℝ) + 1 := (lt_log_iff_exp_lt (by positivity)).mp ht.2
  have hk : ⌊exp t⌋₊ = k := (Nat.floor_eq_iff hp.le).mpr ⟨h1,h2⟩
  let y := exp (t + 1/Y j)
  let l := ⌊scale j * (k:ℝ)⌋₊
  have h3 : 0 ≤ scale j := (scale_bounds j).1
  have h4 : scale j ≤ 2 := (scale_bounds j).2.trans (div_le_self (by norm_num) (ypos1 j))
  have h5 : (l:ℝ) ≤ scale j * k := Nat.floor_le (by positivity)
  have h6 : scale j * k < (l:ℝ) + 1 := Nat.lt_floor_add_one _
  have hy : y = exp t + scale j * exp t := by unfold y scale; rw [exp_add]; ring
  have hyp : 0 < y := exp_pos _
  have h7 := Nat.floor_le hyp.le
  have h8 := Nat.lt_floor_add_one y
  have hlo : k+l ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [mul_le_mul_of_nonneg_left h1 h3]
  have hhi : ⌊y⌋₊ < k+l+4 := by
    have : (⌊y⌋₊:ℝ) < (k:ℝ)+l+4 := by
      linarith [mul_le_mul_of_nonneg_left h2.le h3]
    exact_mod_cast this
  let r := ⌊y⌋₊ - (k+l)
  have hs : r ∈ Finset.range 4 := Finset.mem_range.mpr (by unfold r; omega)
  have heq : k + delta r j k = ⌊y⌋₊ := by change k + (l+r) = _; unfold r; omega
  have he := Finset.single_le_sum (f := fun r => jump r j k)
    (fun r _ => sq_nonneg _) hs
  rw [jump, heq] at he
  change (R y - R (exp t))^2 ≤ _
  rw [reprE,reprE,hk]
  let u := (⌊y⌋₊:ℝ)-y - ((k:ℝ)-exp t)
  have hu : u^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    unfold u
    constructor <;> linarith
  unfold flux
  have ha := sq_nonneg (E ⌊y⌋₊ - E k - u)
  unfold u at ha hu
  linarith

end WLo
