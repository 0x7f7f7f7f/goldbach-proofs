import Mathlib
import Conjectures.TriangleLogSaving.Wg04.Moments

namespace Wg04Proof

open scoped Classical Topology
open Finset MeasureTheory Set Filter

noncomputable section

/-! ### Section 4: Lower-bound staircase construction for f -/

def stairFrac (η r : ℝ) : ℝ :=
  if r ≤ 1 - η then 1 / 2 + η * (r - (1 - η) / 2)
  else (1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η))

def stairUnit (η t : ℝ) : ℝ := (⌊t⌋ : ℝ) + stairFrac η (t - (⌊t⌋ : ℝ))

lemma stairFrac_strictMono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    StrictMonoOn (stairFrac η) (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hslope : 0 < (1 - η * (1 - η)) / η := by
    apply div_pos _ hη0
    nlinarith only [hη0, hη1]
  unfold stairFrac
  split_ifs with h1 h2 h2'
  · nlinarith only [hη0, hlt]
  · have hstep : 1 / 2 + η * (r₁ - (1 - η) / 2) ≤ 1 / 2 + η * (1 - η) / 2 := by
      have : r₁ - (1 - η) / 2 ≤ (1 - η) / 2 := by linarith only [h1]
      nlinarith only [hη0, this]
    have hgt : 0 < ((1 - η * (1 - η)) / η) * (r₂ - (1 - η)) :=
      mul_pos hslope (by linarith only [h2])
    linarith only [hstep, hgt]
  · linarith only [h1, h2', hlt]
  · nlinarith only [hslope, hlt]

lemma stairFrac_bounds {η r : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |stairFrac η r - r| ≤ 1 / 2 ∧
    1 / 2 - η * (1 - η) / 2 ≤ stairFrac η r ∧
    stairFrac η r < 3 / 2 - η * (1 - η) / 2 := by
  unfold stairFrac
  split_ifs with h1
  · refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith only [hη0, hη1, hr0, hr1, h1]
  · have hlt : 1 - η < r := lt_of_not_ge h1
    have hval1 : (1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (1 - (1 - η)) =
        3 / 2 - η * (1 - η) / 2 := by
      field_simp [hη0.ne']; ring
    have hslope : 0 < (1 - η * (1 - η)) / η := div_pos (by nlinarith only [hη0, hη1]) hη0
    have hlo : 1 / 2 + η * (1 - η) / 2 <
        (1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η)) := by
      nlinarith only [hslope, hlt]
    have hhi : (1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η)) <
        3 / 2 - η * (1 - η) / 2 := by
      have : ((1 - η * (1 - η)) / η) * (r - (1 - η)) < ((1 - η * (1 - η)) / η) * (1 - (1 - η)) :=
        mul_lt_mul_of_pos_left (by linarith only [hr1]) hslope
      linarith only [this, hval1]
    have habs_lo : -(1 / 2 : ℝ) ≤
        ((1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η))) - r := by
      nlinarith only [hη0, hη1, hr1, hlo]
    have habs_hi : ((1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η))) - r ≤ 1 / 2 := by
      have hdiff_slope : 0 < (1 - η * (1 - η)) / η - 1 := by
        have : (1 - η * (1 - η)) / η - 1 = (1 - 2 * η + η ^ 2) / η := by field_simp [hη0.ne']; ring
        rw [this]; apply div_pos _ hη0; nlinarith only [hη0, hη1]
      have hcmp : ((1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (r - (1 - η))) - r ≤
          ((1 / 2 + η * (1 - η) / 2) + ((1 - η * (1 - η)) / η) * (1 - (1 - η))) - 1 := by
        nlinarith only [hdiff_slope, hr1]
      nlinarith only [hcmp, hval1, hη0, hη1]
    exact ⟨abs_le.mpr ⟨habs_lo, habs_hi⟩, by nlinarith only [hlo, hη0, hη1], hhi⟩

lemma stairUnit_strictMono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    StrictMono (stairUnit η) := by
  intro t₁ t₂ hlt
  have hf1 : 0 ≤ t₁ - (⌊t₁⌋ : ℝ) ∧ t₁ - (⌊t₁⌋ : ℝ) < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith only [Int.lt_floor_add_one t₁]⟩
  have hf2 : 0 ≤ t₂ - (⌊t₂⌋ : ℝ) ∧ t₂ - (⌊t₂⌋ : ℝ) < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith only [Int.lt_floor_add_one t₂]⟩
  unfold stairUnit
  by_cases hfl : ⌊t₁⌋ = ⌊t₂⌋
  · rw [hfl]
    have hfr : t₁ - (⌊t₂⌋ : ℝ) < t₂ - (⌊t₂⌋ : ℝ) := by linarith only [hlt]
    have hsm := stairFrac_strictMono hη0 hη1 (show t₁ - (⌊t₂⌋ : ℝ) ∈ Set.Ico 0 1 by rw [← hfl]; exact hf1)
      hf2 hfr
    linarith only [hsm]
  · have hfl_lt : ⌊t₁⌋ < ⌊t₂⌋ := lt_of_le_of_ne (Int.floor_mono hlt.le) hfl
    have hstep : (⌊t₁⌋ : ℝ) + 1 ≤ (⌊t₂⌋ : ℝ) := by exact_mod_cast (show ⌊t₁⌋ + 1 ≤ ⌊t₂⌋ by omega)
    have hb1 := (stairFrac_bounds hη0 hη1 hf1.1 hf1.2).2.2
    have hb2 := (stairFrac_bounds hη0 hη1 hf2.1 hf2.2).2.1
    linarith only [hstep, hb1, hb2]

lemma stairUnit_dist_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (t : ℝ) :
    |stairUnit η t - t| ≤ 1 / 2 := by
  have hf : 0 ≤ t - (⌊t⌋ : ℝ) ∧ t - (⌊t⌋ : ℝ) < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith only [Int.lt_floor_add_one t]⟩
  unfold stairUnit
  have heq : (⌊t⌋ : ℝ) + stairFrac η (t - (⌊t⌋ : ℝ)) - t =
      stairFrac η (t - (⌊t⌋ : ℝ)) - (t - (⌊t⌋ : ℝ)) := by ring
  rw [heq]
  exact (stairFrac_bounds hη0 hη1 hf.1 hf.2).1

def etaF : ℝ := 1 / 10000000

lemma etaF_pos : 0 < etaF := by unfold etaF; norm_num

lemma etaF_lt_half : etaF < 1 / 2 := by unfold etaF; norm_num

def roundPhi (L α y : ℝ) : ℝ :=
  let p := 2 * Real.pi / L
  α + p * stairUnit etaF ((y - α) / p)

lemma roundPhi_strictMono {L : ℝ} (hL : 0 < L) (α : ℝ) : StrictMono (roundPhi L α) := by
  intro y₁ y₂ hlt
  have hp : 0 < 2 * Real.pi / L := by positivity
  unfold roundPhi; dsimp only
  have harg : (y₁ - α) / (2 * Real.pi / L) < (y₂ - α) / (2 * Real.pi / L) :=
    div_lt_div_of_pos_right (by linarith only [hlt]) hp
  have hs := stairUnit_strictMono etaF_pos etaF_lt_half harg
  nlinarith only [hp, hs]

lemma roundPhi_dist_le {L : ℝ} (hL : 0 < L) (α y : ℝ) :
    |roundPhi L α y - y| ≤ Real.pi / L := by
  have hp : 0 < 2 * Real.pi / L := by positivity
  unfold roundPhi; dsimp only
  have heq : α + (2 * Real.pi / L) * stairUnit etaF ((y - α) / (2 * Real.pi / L)) - y =
      (2 * Real.pi / L) * (stairUnit etaF ((y - α) / (2 * Real.pi / L)) - (y - α) / (2 * Real.pi / L)) := by
    field_simp [hp.ne']; ring
  rw [heq, abs_mul, abs_of_pos hp]
  calc (2 * Real.pi / L) * |stairUnit etaF ((y - α) / (2 * Real.pi / L)) - (y - α) / (2 * Real.pi / L)|
      ≤ (2 * Real.pi / L) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (stairUnit_dist_le etaF_pos etaF_lt_half _) hp.le
    _ = Real.pi / L := by ring

def roundClamp (L α y : ℝ) : ℝ :=
  let k := ⌈y⌉₊
  let r := y - ((k : ℝ) - 1)
  let p := 2 * Real.pi / L
  if r < p then ((k : ℝ) - 1) + (r / p) * (roundPhi L α (((k : ℝ) - 1) + p) - ((k : ℝ) - 1))
  else if r ≤ 1 - p then roundPhi L α y
  else (k : ℝ) - ((1 - r) / p) * ((k : ℝ) - roundPhi L α ((k : ℝ) - p))

lemma roundClamp_mem_Ioc {L α y : ℝ} (hL : 100 ≤ L) (hy : 0 < y) :
    ((⌈y⌉₊ : ℝ) - 1) < roundClamp L α y ∧ roundClamp L α y ≤ (⌈y⌉₊ : ℝ) := by
  have hLpos : 0 < L := by linarith only [hL]
  have hp : 0 < 2 * Real.pi / L := by positivity
  have hp_lt : 2 * Real.pi / L < 1 / 4 := by
    rw [div_lt_iff₀ hLpos]; linarith only [Real.pi_lt_four, hL]
  have hk := (ceil_interval_iff (Nat.ceil_pos.mpr hy)).mp rfl
  set k : ℝ := (⌈y⌉₊ : ℝ)
  set r := y - (k - 1)
  set p := 2 * Real.pi / L
  have hr0 : 0 < r := by linarith only [hk.1]
  have hr1 : r ≤ 1 := by linarith only [hk.2]
  have hlo_d := abs_le.mp (roundPhi_dist_le hLpos α ((k - 1) + p))
  have hhi_d := abs_le.mp (roundPhi_dist_le hLpos α (k - p))
  have hy_d := abs_le.mp (roundPhi_dist_le hLpos α y)
  have hhalf : Real.pi / L = p / 2 := by dsimp only [p]; ring
  change (k - 1) < (if r < p then (k - 1) + (r / p) * (roundPhi L α (k - 1 + p) - (k - 1))
    else if r ≤ 1 - p then roundPhi L α y
    else k - ((1 - r) / p) * (k - roundPhi L α (k - p))) ∧
    (if r < p then (k - 1) + (r / p) * (roundPhi L α (k - 1 + p) - (k - 1))
    else if r ≤ 1 - p then roundPhi L α y
    else k - ((1 - r) / p) * (k - roundPhi L α (k - p))) ≤ k
  split_ifs with h1 h2
  · have hpos_diff : p / 2 ≤ roundPhi L α (k - 1 + p) - (k - 1) := by linarith only [hlo_d.1, hhalf]
    have hhi_diff : roundPhi L α (k - 1 + p) - (k - 1) ≤ 3 * p / 2 := by linarith only [hlo_d.2, hhalf]
    have hfrac0 : 0 < r / p := div_pos hr0 hp
    have hfrac1 : r / p < 1 := (div_lt_one hp).mpr h1
    constructor <;> nlinarith only [hp, hp_lt, hpos_diff, hhi_diff, hfrac0, hfrac1]
  · constructor <;> linarith only [hy_d.1, hy_d.2, hhalf, h1, h2, hr0, hr1]
  · have hpos_diff : p / 2 ≤ k - roundPhi L α (k - p) := by linarith only [hhi_d.2, hhalf]
    have hhi_diff : k - roundPhi L α (k - p) ≤ 3 * p / 2 := by linarith only [hhi_d.1, hhalf]
    have hfrac0 : 0 ≤ (1 - r) / p := div_nonneg (by linarith only [hr1]) hp.le
    have hfrac1 : (1 - r) / p < 1 := (div_lt_one hp).mpr (by linarith only [h2])
    constructor <;> nlinarith only [hp, hp_lt, hpos_diff, hhi_diff, hfrac0, hfrac1]

lemma roundClamp_pos {L α y : ℝ} (hL : 100 ≤ L) (hy : 0 < y) : 0 < roundClamp L α y := by
  have hm := roundClamp_mem_Ioc (α := α) hL hy
  have hk1 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hy
  linarith only [hm.1, hk1]

lemma roundClamp_ceil {L α y : ℝ} (hL : 100 ≤ L) (hy : 0 < y) : ⌈roundClamp L α y⌉₊ = ⌈y⌉₊ :=
  (ceil_interval_iff (Nat.ceil_pos.mpr hy)).mpr (roundClamp_mem_Ioc hL hy)

lemma roundClamp_dist_le {L α y : ℝ} (hL : 100 ≤ L) (hy : 0 < y) :
    |roundClamp L α y - y| ≤ Real.pi / L := by
  have hLpos : 0 < L := by linarith only [hL]
  have hp : 0 < 2 * Real.pi / L := by positivity
  have hk := (ceil_interval_iff (Nat.ceil_pos.mpr hy)).mp rfl
  set k : ℝ := (⌈y⌉₊ : ℝ)
  set r := y - (k - 1)
  set p := 2 * Real.pi / L
  have hr0 : 0 < r := by linarith only [hk.1]
  have hr1 : r ≤ 1 := by linarith only [hk.2]
  unfold roundClamp; dsimp only [k, r, p]
  split_ifs with h1 h2
  · have heq : (k - 1) + (r / p) * (roundPhi L α (k - 1 + p) - (k - 1)) - y =
        (r / p) * (roundPhi L α (k - 1 + p) - (k - 1 + p)) := by
      have : y = (k - 1) + r := by dsimp only [r]; ring
      rw [this]; field_simp [hp.ne']; ring
    rw [heq, abs_mul, abs_of_pos (div_pos hr0 hp)]
    calc (r / p) * |roundPhi L α (k - 1 + p) - (k - 1 + p)|
        ≤ 1 * (Real.pi / L) :=
          mul_le_mul ((div_le_one hp).mpr h1.le) (roundPhi_dist_le hLpos α _) (abs_nonneg _) (by norm_num)
      _ = Real.pi / L := one_mul _
  · exact roundPhi_dist_le hLpos α y
  · have heq : k - ((1 - r) / p) * (k - roundPhi L α (k - p)) - y =
        ((1 - r) / p) * (roundPhi L α (k - p) - (k - p)) := by
      have : y = k - (1 - r) := by dsimp only [r]; ring
      rw [this]; field_simp [hp.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (by linarith only [hr1]) hp.le)]
    calc ((1 - r) / p) * |roundPhi L α (k - p) - (k - p)|
        ≤ 1 * (Real.pi / L) :=
          mul_le_mul ((div_le_one hp).mpr (by linarith only [h2])) (roundPhi_dist_le hLpos α _) (abs_nonneg _) (by norm_num)
      _ = Real.pi / L := one_mul _

lemma roundClamp_strictMonoOn {L α : ℝ} (hL : 100 ≤ L) :
    StrictMonoOn (roundClamp L α) (Ioi (0 : ℝ)) := by
  have hLpos : 0 < L := by linarith only [hL]
  have hp : 0 < 2 * Real.pi / L := by positivity
  have hp_lt : 2 * Real.pi / L < 1 / 4 := by
    rw [div_lt_iff₀ hLpos]; linarith only [Real.pi_lt_four, hL]
  have hphi_m := roundPhi_strictMono hLpos α
  intro x hx y hy hxy
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  by_cases hceil : ⌈x⌉₊ = ⌈y⌉₊
  · set k : ℝ := (⌈x⌉₊ : ℝ)
    set p := 2 * Real.pi / L
    have hhalf : Real.pi / L = p / 2 := by dsimp only [p]; ring
    have hlo_d := abs_le.mp (roundPhi_dist_le hLpos α (k - 1 + p))
    have hhi_d := abs_le.mp (roundPhi_dist_le hLpos α (k - p))
    have hpos1 : 0 < roundPhi L α (k - 1 + p) - (k - 1) := by linarith only [hlo_d.1, hhalf, hp]
    have hpos2 : 0 < k - roundPhi L α (k - p) := by linarith only [hhi_d.2, hhalf, hp]
    have hval : ∀ z : ℝ, ⌈z⌉₊ = ⌈x⌉₊ →
        roundClamp L α z =
          let rz := z - (k - 1)
          if rz < p then (k - 1) + (rz / p) * (roundPhi L α (k - 1 + p) - (k - 1))
          else if rz ≤ 1 - p then roundPhi L α z
          else k - ((1 - rz) / p) * (k - roundPhi L α (k - p)) := by
      intro z hz; unfold roundClamp; rw [hz]
    rw [hval x rfl, hval y hceil.symm]
    dsimp only
    set rx := x - (k - 1); set ry := y - (k - 1)
    have hrxry : rx < ry := by linarith only [hxy]
    have hmid_lt : roundPhi L α (k - 1 + p) < roundPhi L α (k - p) :=
      hphi_m (by linarith only [hp_lt])
    split_ifs with hx1 hy1 hy2 hx2 hy1' hy2' hx3 hy3
    · have : rx / p < ry / p := div_lt_div_of_pos_right hrxry hp
      nlinarith only [this, hpos1]
    · have h1 : (k - 1) + (rx / p) * (roundPhi L α (k - 1 + p) - (k - 1)) < roundPhi L α (k - 1 + p) := by
        have : rx / p < 1 := (div_lt_one hp).mpr hx1
        nlinarith only [this, hpos1]
      have h2 : roundPhi L α (k - 1 + p) ≤ roundPhi L α y :=
        hphi_m.monotone (by linarith only [hy1])
      linarith only [h1, h2]
    · have h1 : (k - 1) + (rx / p) * (roundPhi L α (k - 1 + p) - (k - 1)) < roundPhi L α (k - 1 + p) := by
        have : rx / p < 1 := (div_lt_one hp).mpr hx1
        nlinarith only [this, hpos1]
      have h2 : roundPhi L α (k - p) < k - ((1 - ry) / p) * (k - roundPhi L α (k - p)) := by
        have : (1 - ry) / p < 1 := (div_lt_one hp).mpr (by linarith only [hy2])
        nlinarith only [this, hpos2]
      linarith only [h1, hmid_lt, h2]
    · linarith only [hx1, hy1', hrxry]
    · exact hphi_m hxy
    · have h1 : roundPhi L α x ≤ roundPhi L α (k - p) := hphi_m.monotone (by linarith only [hx2])
      have h2 : roundPhi L α (k - p) < k - ((1 - ry) / p) * (k - roundPhi L α (k - p)) := by
        have : (1 - ry) / p < 1 := (div_lt_one hp).mpr (by linarith only [hy2'])
        nlinarith only [this, hpos2]
      linarith only [h1, h2]
    · linarith
    · linarith
    · have : (1 - ry) / p < (1 - rx) / p := div_lt_div_of_pos_right (by linarith only [hrxry]) hp
      nlinarith only [this, hpos2]
  · have hlt : ⌈x⌉₊ < ⌈y⌉₊ := lt_of_le_of_ne (Nat.ceil_mono hxy.le) hceil
    have hmx := roundClamp_mem_Ioc (α := α) hL hx0
    have hmy := roundClamp_mem_Ioc (α := α) hL hy0
    have hstep : (⌈x⌉₊ : ℝ) ≤ (⌈y⌉₊ : ℝ) - 1 := by
      have : (⌈x⌉₊ : ℝ) + 1 ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast (show ⌈x⌉₊ + 1 ≤ ⌈y⌉₊ by omega)
      linarith only [this]
    linarith only [hmx.2, hmy.1, hstep]

lemma roundClamp_eq_phi_of_not_collar {L α y : ℝ} (hL : 100 ≤ L) (hy : 0 < y)
    (hnc : ¬ inCollar L y) : roundClamp L α y = roundPhi L α y := by
  have hgt : 28 / L < |y - (nearInt y : ℝ)| := lt_of_not_ge hnc
  have hk1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  have hky := (ceil_interval_iff hk1).mp rfl
  have hp_lt : 2 * Real.pi / L < 28 / L :=
    div_lt_div_of_pos_right (by linarith only [Real.pi_lt_four]) (by linarith only [hL])
  have hd_lo : 28 / L < y - ((⌈y⌉₊ : ℝ) - 1) := by
    have h := nearInt_dist_le hy (⌈y⌉₊ - 1)
    rw [Nat.cast_sub hk1, Nat.cast_one] at h
    have habs : |y - ((⌈y⌉₊ : ℝ) - 1)| = y - ((⌈y⌉₊ : ℝ) - 1) := abs_of_pos (by linarith [hky.1])
    rw [habs] at h; linarith only [hgt, h]
  have hd_hi : 28 / L < (⌈y⌉₊ : ℝ) - y := by
    have h := nearInt_dist_le hy ⌈y⌉₊
    have habs : |y - (⌈y⌉₊ : ℝ)| = (⌈y⌉₊ : ℝ) - y := by rw [abs_of_nonpos (by linarith [hky.2])]; ring
    rw [habs] at h; linarith only [hgt, h]
  have h1 : ¬ (y - ((⌈y⌉₊ : ℝ) - 1) < 2 * Real.pi / L) := not_lt.mpr (by linarith only [hd_lo, hp_lt])
  have h2 : y - ((⌈y⌉₊ : ℝ) - 1) ≤ 1 - 2 * Real.pi / L := by linarith only [hd_hi, hp_lt]
  unfold roundClamp; dsimp only
  simp only [h1, h2, ite_false, ite_true]

def isSteep (L α y : ℝ) : Prop :=
  let p := 2 * Real.pi / L
  let t := (y - α) / p
  1 - etaF < t - (⌊t⌋ : ℝ)

lemma exists_good_alpha {L : ℝ} (hL : 0 < L) (Mset : Finset ℝ) :
    ∃ α : ℝ, mass (Mset.filter (fun y => isSteep L α y)) ≤ etaF * mass Mset := by
  set K : ℕ := 10000000
  have hKpos : (0 : ℝ) < (K : ℝ) := by norm_num [K]
  set p := 2 * Real.pi / L
  have hp : 0 < p := by positivity
  let αOf : ℕ → ℝ := fun q => (q : ℝ) * (p / (K : ℝ))
  have hatmost1 : ∀ y : ℝ, (∑ q ∈ Finset.range K, if isSteep L (αOf q) y then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    set F := (Finset.range K).filter (fun q => isSteep L (αOf q) y)
    have hcard : F.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro q₁ hq₁ q₂ hq₂
      have h1 := Finset.mem_filter.mp hq₁; have h2 := Finset.mem_filter.mp hq₂
      have h1r := Finset.mem_range.mp h1.1; have h2r := Finset.mem_range.mp h2.1
      have hs1 := h1.2; have hs2 := h2.2
      unfold isSteep etaF at hs1 hs2; dsimp only at hs1 hs2
      set t₁ := (y - αOf q₁) / p; set t₂ := (y - αOf q₂) / p
      have hf1 : t₁ - (⌊t₁⌋ : ℝ) < 1 := by linarith only [Int.lt_floor_add_one t₁]
      have hf2 : t₂ - (⌊t₂⌋ : ℝ) < 1 := by linarith only [Int.lt_floor_add_one t₂]
      have hdiff_t : t₁ - t₂ = ((q₂ : ℝ) - (q₁ : ℝ)) / (K : ℝ) := by
        dsimp only [t₁, t₂, αOf]; field_simp [hp.ne', hKpos.ne']; ring
      have habs : |(t₁ - (⌊t₁⌋ : ℝ)) - (t₂ - (⌊t₂⌋ : ℝ))| < 1 / (K : ℝ) := by
        rw [abs_lt]; constructor <;> linarith only [hs1, hs2, hf1, hf2]
      have hint : |((q₂ : ℤ) - (q₁ : ℤ) - (K : ℤ) * (⌊t₁⌋ - ⌊t₂⌋) : ℝ)| < 1 := by
        have hrew : ((q₂ : ℤ) - (q₁ : ℤ) - (K : ℤ) * (⌊t₁⌋ - ⌊t₂⌋) : ℝ) =
            (K : ℝ) * ((t₁ - (⌊t₁⌋ : ℝ)) - (t₂ - (⌊t₂⌋ : ℝ))) := by
          have : (t₁ - (⌊t₁⌋ : ℝ)) - (t₂ - (⌊t₂⌋ : ℝ)) = (t₁ - t₂) - ((⌊t₁⌋ : ℝ) - (⌊t₂⌋ : ℝ)) := by ring
          rw [this, hdiff_t]; push_cast; field_simp [hKpos.ne']
        rw [hrew, abs_mul, abs_of_pos hKpos]
        have := mul_lt_mul_of_pos_left habs hKpos
        rwa [mul_one_div_cancel hKpos.ne'] at this
      have hzero : (q₂ : ℤ) - (q₁ : ℤ) - (K : ℤ) * (⌊t₁⌋ - ⌊t₂⌋) = 0 := by
        have hab := abs_lt.mp hint
        have h1 : (-1 : ℤ) < (q₂ : ℤ) - (q₁ : ℤ) - (K : ℤ) * (⌊t₁⌋ - ⌊t₂⌋) := by exact_mod_cast hab.1
        have h2 : (q₂ : ℤ) - (q₁ : ℤ) - (K : ℤ) * (⌊t₁⌋ - ⌊t₂⌋) < 1 := by exact_mod_cast hab.2
        omega
      have hq1_lt : (q₁ : ℤ) < (K : ℤ) := by exact_mod_cast h1r
      have hq2_lt : (q₂ : ℤ) < (K : ℤ) := by exact_mod_cast h2r
      have hq1_ge : (0 : ℤ) ≤ (q₁ : ℤ) := Nat.cast_nonneg _
      have hq2_ge : (0 : ℤ) ≤ (q₂ : ℤ) := Nat.cast_nonneg _
      have hfl0 : ⌊t₁⌋ - ⌊t₂⌋ = 0 := by nlinarith only [hzero, hq1_lt, hq2_lt, hq1_ge, hq2_ge]
      omega
    have hsum : (∑ q ∈ Finset.range K, if isSteep L (αOf q) y then (1 : ℝ) else 0) = (F.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]; exact_mod_cast hcard
  have htotal : ∑ q ∈ Finset.range K, mass (Mset.filter (fun y => isSteep L (αOf q) y)) ≤ mass Mset := by
    calc ∑ q ∈ Finset.range K, mass (Mset.filter (fun y => isSteep L (αOf q) y))
        = ∑ q ∈ Finset.range K, ∑ y ∈ Mset, if isSteep L (αOf q) y then multR y else 0 := by
          refine Finset.sum_congr rfl (fun q _ => by unfold mass; rw [Finset.sum_filter])
      _ = ∑ y ∈ Mset, multR y * (∑ q ∈ Finset.range K, if isSteep L (αOf q) y then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => by split_ifs <;> ring)
      _ ≤ ∑ y ∈ Mset, multR y * 1 :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hatmost1 y) (multR_nonneg y))
      _ = mass Mset := by simp [mass]
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by norm_num [K])⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ q ∈ Finset.range K, mass (Mset.filter (fun y => isSteep L (αOf q) y)) ≤
      ∑ _q ∈ Finset.range K, etaF * mass Mset by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (K : ℝ) * etaF = 1 := by dsimp only [K, etaF]; norm_num
    rw [← mul_assoc, this, one_mul]
    exact htotal)
  exact ⟨αOf q, hq⟩

lemma band_lower_map (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 1000000 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (j : ℝ) ≤ L) (hjP : 2000000000000 * P₀ ≤ (j : ℝ))
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ j)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j))) :
    let band := Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    let Mset := Y.filter (fun y => (5 / 8 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j)
    ∃ b : ℝ → ℝ,
      StrictMonoOn b (↑band : Set ℝ) ∧
      (∀ y ∈ band, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 16 / L) ∧
      (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band, multR y * (b y) ^ r) = ∑ y ∈ band, multR y * y ^ r) ∧
      0.0002 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ P_on multR L Mset b := by
  intro band Mset
  have hj100 : 100 ≤ j := by omega
  have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL100 : (100 : ℝ) ≤ L := by linarith only [hL, hjR]
  have hLpos : 0 < L := by linarith only [hL100]
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  obtain ⟨α, hα⟩ := exists_good_alpha hLpos Mset
  let b₀ : ℝ → ℝ := roundClamp L α
  have hb₀_mono : StrictMonoOn b₀ (↑band : Set ℝ) :=
    (roundClamp_strictMonoOn hL100).mono (fun y hy => ((hY y).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1)
  have hb₀_prop : ∀ y ∈ band, 0 < b₀ y ∧ ⌈b₀ y⌉₊ = ⌈y⌉₊ ∧ |b₀ y - y| ≤ 3.5 / L := by
    intro y hy
    have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp hy).1).1
    refine ⟨roundClamp_pos hL100 hy0, roundClamp_ceil hL100 hy0,
      (roundClamp_dist_le hL100 hy0).trans (div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d4]) hLpos.le)⟩
  obtain ⟨u, v, hu, hv, hb_mono, hb_prop, hb_mom⟩ :=
    solve_band_moments hRH hY hj h2j hP₀ hL hjP hAm hb₀_mono hb₀_prop
  set c := (3 : ℝ) / 4 * (2 : ℝ) ^ j
  let b : ℝ → ℝ := fun y => if y ≤ c then unitShift L (u - v) (b₀ y) else unitShift L (u + v) (b₀ y)
  refine ⟨b, hb_mono, hb_prop, hb_mom, ?_⟩
  have hMsub : Mset ⊆ band := by
    intro y hy; simp only [Mset, band, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by linarith only [hy.2.1, hXpos], by linarith only [hy.2.2, hXpos]⟩
  set C := Mset.filter (fun y => inCollar L y)
  set St := Mset.filter (fun y => isSteep L α y ∧ ¬ inCollar L y)
  set G := Mset.filter (fun y => ¬ inCollar L y ∧ ¬ isSteep L α y)
  set B := C ∪ St
  have hM_part : Mset = G ∪ B := by
    ext y; simp only [G, B, C, St, Finset.mem_union, Finset.mem_filter]; tauto
  have hGB_disj : Disjoint G B := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [G, B, C, St, Finset.mem_union, Finset.mem_filter] at h1 h2; tauto
  have hCSt_disj : Disjoint C St := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [C, St, Finset.mem_filter] at h1 h2; tauto
  have hM_approx := mass_subinterval_approx hRH hY hj100 h2j (α := 5 / 8) (β := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  change |mass Mset - _| ≤ _ at hM_approx
  have hM_lo : 0.013 * (2 : ℝ) ^ j * (j : ℝ) ≤ mass Mset := by
    have h1 := (abs_le.mp hM_approx).1
    have hl := Real.log_two_gt_d9; have hpi := Real.pi_lt_d4
    have hlam : 0.109 < Real.log 2 / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; linarith only [hl, hpi]
    have hprod : 0.109 * ((2 : ℝ) ^ j * (j : ℝ)) < (Real.log 2 / (2 * Real.pi)) * ((2 : ℝ) ^ j * (j : ℝ)) :=
      mul_lt_mul_of_pos_right hlam (by positivity)
    have h2 : 2 * (2 : ℝ) ^ j ≤ 0.0005 * ((2 : ℝ) ^ j * (j : ℝ)) := by nlinarith only [hjR, hXpos]
    have hrew1 : ((3 / 4 - 5 / 8) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) =
        (1 / 8) * ((Real.log 2 / (2 * Real.pi)) * ((2 : ℝ) ^ j * (j : ℝ))) := by ring
    have hrew2 : 0.013 * (2 : ℝ) ^ j * (j : ℝ) = 0.013 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
    linarith only [h1, hprod, h2, hrew1, hrew2, hXj]
  have hM_hi : mass Mset ≤ 0.015 * (2 : ℝ) ^ j * (j : ℝ) := by
    have h1 := (abs_le.mp hM_approx).2
    have hl := Real.log_two_lt_d9; have hpi := Real.pi_gt_d4
    have hlam : Real.log 2 / (2 * Real.pi) < 0.111 := by rw [div_lt_iff₀ (by positivity)]; linarith only [hl, hpi]
    have hprod : (Real.log 2 / (2 * Real.pi)) * ((2 : ℝ) ^ j * (j : ℝ)) < 0.111 * ((2 : ℝ) ^ j * (j : ℝ)) :=
      mul_lt_mul_of_pos_right hlam (by positivity)
    have h2 : 2 * (2 : ℝ) ^ j ≤ 0.0005 * ((2 : ℝ) ^ j * (j : ℝ)) := by nlinarith only [hjR, hXpos]
    have hrew1 : ((3 / 4 - 5 / 8) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) =
        (1 / 8) * ((Real.log 2 / (2 * Real.pi)) * ((2 : ℝ) ^ j * (j : ℝ))) := by ring
    have hrew2 : 0.015 * (2 : ℝ) ^ j * (j : ℝ) = 0.015 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
    linarith only [h1, hprod, h2, hrew1, hrew2, hXj]
  have hCsub : C ⊆ band := (Finset.filter_subset _ _).trans hMsub
  have hCcol : ∀ y ∈ C, inCollar L y := fun y hy => (Finset.mem_filter.mp hy).2
  have hCsq := collar_mass_sq_le hRH hY hj100 h2j hP₀ hL hAm hCsub hCcol
  have hCmass : mass C ≤ 0.0001 * (2 : ℝ) ^ j * (j : ℝ) := by
    have h1 : 2 * P₀ * (j : ℝ) ≤ (0.0001 * (j : ℝ)) ^ 2 := by
      have : (0.0001 * (j : ℝ)) ^ 2 = (1 / 100000000 : ℝ) * (j : ℝ) * (j : ℝ) := by ring
      rw [this]
      calc 2 * P₀ * (j : ℝ) ≤ (1 / 100000000 : ℝ) * (2000000000000 * P₀) * (j : ℝ) := by
            nlinarith only [hP₀, hjR]
        _ ≤ (1 / 100000000 : ℝ) * (j : ℝ) * (j : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith only [hjR])
            exact mul_le_mul_of_nonneg_left hjP (by norm_num)
    have hsq : (mass C) ^ 2 ≤ (0.0001 * (2 : ℝ) ^ j * (j : ℝ)) ^ 2 := by
      calc (mass C) ^ 2 ≤ 2 * P₀ * ((2 : ℝ) ^ j) ^ 2 * (j : ℝ) := hCsq
        _ = ((2 : ℝ) ^ j) ^ 2 * (2 * P₀ * (j : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ j) ^ 2 * (0.0001 * (j : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (0.0001 * (2 : ℝ) ^ j * (j : ℝ)) ^ 2 := by ring
    nlinarith only [hsq, mass_nonneg C, show (0 : ℝ) ≤ 0.0001 * (2 : ℝ) ^ j * (j : ℝ) by positivity]
  have hStmass : mass St ≤ etaF * mass Mset :=
    (mass_mono (fun y hy => by
      have h := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)).trans hα
  have hGmass : 0.012 * (2 : ℝ) ^ j * (j : ℝ) ≤ mass G := by
    have hMsum : mass Mset = mass G + mass C + mass St := by
      unfold mass; rw [hM_part, Finset.sum_union hGB_disj, Finset.sum_union hCSt_disj]; ring
    have hSt2 : mass St ≤ 0.0001 * (2 : ℝ) ^ j * (j : ℝ) := by
      have hpos : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
      calc mass St ≤ (1 / 10000000 : ℝ) * mass Mset := hStmass
        _ ≤ (1 / 10000000 : ℝ) * (0.015 * (2 : ℝ) ^ j * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_hi (by norm_num)
        _ = (0.015 / 10000000 : ℝ) * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
        _ ≤ 0.0001 * ((2 : ℝ) ^ j * (j : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 0.0001 * (2 : ℝ) ^ j * (j : ℝ) := by ring
    have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
    have hr1 : 0.013 * (2 : ℝ) ^ j * (j : ℝ) = 0.013 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    have hr2 : 0.012 * (2 : ℝ) ^ j * (j : ℝ) = 0.012 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    have hr3 : 0.0001 * (2 : ℝ) ^ j * (j : ℝ) = 0.0001 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    linarith only [hMsum, hM_lo, hCmass, hSt2, hXj, hr1, hr2, hr3]
  -- Lower bound P_on G b
  have hGcos : ∀ y ∈ G, ∀ z ∈ G, 1 / 2 ≤ Real.cos (L * (b y - b z)) := by
    intro y hy z hz
    have hy' := Finset.mem_filter.mp hy; have hz' := Finset.mem_filter.mp hz
    have hyb := hMsub hy'.1; have hzb := hMsub hz'.1
    have hyc : y ≤ c := (Finset.mem_filter.mp hy'.1).2.2
    have hzc : z ≤ c := (Finset.mem_filter.mp hz'.1).2.2
    have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp hy'.1).1).1
    have hz0 : 0 < z := ((hY z).mp (Finset.mem_filter.mp hz'.1).1).1
    have hby : b y = roundPhi L α y + (u - v) := by
      dsimp only [b]; simp only [hyc, ite_true, unitShift]
      rw [unitShiftSlope_eq_one_of_not_collar hL100 hy0 hy'.2.1 (hb₀_prop y hyb).2.2 (hb₀_prop y hyb).2.1,
        mul_one]
      exact congrArg (· + (u - v)) (roundClamp_eq_phi_of_not_collar hL100 hy0 hy'.2.1)
    have hbz : b z = roundPhi L α z + (u - v) := by
      dsimp only [b]; simp only [hzc, ite_true, unitShift]
      rw [unitShiftSlope_eq_one_of_not_collar hL100 hz0 hz'.2.1 (hb₀_prop z hzb).2.2 (hb₀_prop z hzb).2.1,
        mul_one]
      exact congrArg (· + (u - v)) (roundClamp_eq_phi_of_not_collar hL100 hz0 hz'.2.1)
    set p := 2 * Real.pi / L
    set ty := (y - α) / p; set tz := (z - α) / p
    have hry : ty - (⌊ty⌋ : ℝ) ≤ 1 - etaF := not_lt.mp hy'.2.2
    have hrz : tz - (⌊tz⌋ : ℝ) ≤ 1 - etaF := not_lt.mp hz'.2.2
    have hsy : stairUnit etaF ty = (⌊ty⌋ : ℝ) + (1 / 2 + etaF * ((ty - (⌊ty⌋ : ℝ)) - (1 - etaF) / 2)) := by
      unfold stairUnit stairFrac; simp only [hry, ite_true]
    have hsz : stairUnit etaF tz = (⌊tz⌋ : ℝ) + (1 / 2 + etaF * ((tz - (⌊tz⌋ : ℝ)) - (1 - etaF) / 2)) := by
      unfold stairUnit stairFrac; simp only [hrz, ite_true]
    set δ := 2 * Real.pi * etaF * ((ty - (⌊ty⌋ : ℝ)) - (tz - (⌊tz⌋ : ℝ)))
    have harg : L * (b y - b z) = δ + ((⌊ty⌋ - ⌊tz⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hby, hbz]
      unfold roundPhi; dsimp only
      change L * (α + p * stairUnit etaF ty + (u - v) - (α + p * stairUnit etaF tz + (u - v))) = _
      rw [hsy, hsz]
      have hLp : L * p = 2 * Real.pi := by dsimp only [p]; field_simp [hLpos.ne']
      calc L * (α + p * ((⌊ty⌋ : ℝ) + (1 / 2 + etaF * ((ty - (⌊ty⌋ : ℝ)) - (1 - etaF) / 2))) + (u - v) -
            (α + p * ((⌊tz⌋ : ℝ) + (1 / 2 + etaF * ((tz - (⌊tz⌋ : ℝ)) - (1 - etaF) / 2))) + (u - v)))
          = (L * p) * (((⌊ty⌋ : ℝ) - (⌊tz⌋ : ℝ)) + etaF * ((ty - (⌊ty⌋ : ℝ)) - (tz - (⌊tz⌋ : ℝ)))) := by ring
        _ = (2 * Real.pi) * (((⌊ty⌋ : ℝ) - (⌊tz⌋ : ℝ)) + etaF * ((ty - (⌊ty⌋ : ℝ)) - (tz - (⌊tz⌋ : ℝ)))) := by rw [hLp]
        _ = δ + ((⌊ty⌋ - ⌊tz⌋ : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [δ]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
    have hδ_le : |δ| ≤ 1 / 1000 := by
      have hf1 : 0 ≤ ty - (⌊ty⌋ : ℝ) ∧ ty - (⌊ty⌋ : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le ty), by linarith only [Int.lt_floor_add_one ty]⟩
      have hf2 : 0 ≤ tz - (⌊tz⌋ : ℝ) ∧ tz - (⌊tz⌋ : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le tz), by linarith only [Int.lt_floor_add_one tz]⟩
      have hsub1 : |(ty - (⌊ty⌋ : ℝ)) - (tz - (⌊tz⌋ : ℝ))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [δ, etaF]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * (1 / 10000000 : ℝ))]
      calc (2 * Real.pi * (1 / 10000000 : ℝ)) * |(ty - (⌊ty⌋ : ℝ)) - (tz - (⌊tz⌋ : ℝ))|
          ≤ (2 * Real.pi * (1 / 10000000 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsub1 (by positivity)
        _ ≤ 1 / 1000 := by linarith only [Real.pi_lt_four]
    have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := δ)
    have hsq : δ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
    linarith only [hcos_ge, hsq]
  have hPG : 0.00045 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ P_on multR L G b := by
    set Kset := Finset.Ioc (5 * 2 ^ (j - 3)) (3 * 2 ^ (j - 2))
    have h58 : ((5 * 2 ^ (j - 3) : ℕ) : ℝ) = (5 / 8 : ℝ) * (2 : ℝ) ^ j := by
      have h2 : (2 : ℝ) ^ j = 8 * (2 : ℝ) ^ (j - 3) := by
        have : j = (j - 3) + 3 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [h2]; push_cast; ring
    have h34 : ((3 * 2 ^ (j - 2) : ℕ) : ℝ) = (3 / 4 : ℝ) * (2 : ℝ) ^ j := by
      have h2 : (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ (j - 2) := by
        have : j = (j - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [h2]; push_cast; ring
    have hmapsG : ∀ y ∈ G, ⌈y⌉₊ ∈ Kset := by
      intro y hy
      have hyM := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      simp only [Kset, Finset.mem_Ioc]
      exact ⟨Nat.lt_ceil.mpr (by rw [h58]; exact hyM.1), Nat.ceil_le.mpr (by rw [h34]; exact hyM.2)⟩
    have hdiag : (2 / 5 : ℝ) * ∑ k ∈ Kset, (mass (G.filter (fun y => ⌈y⌉₊ = k))) ^ 2 ≤ P_on multR L G b := by
      unfold P_on
      rw [← Finset.sum_fiberwise_of_maps_to hmapsG, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hsub_inner : ∀ y ∈ G.filter (fun y => ⌈y⌉₊ = k),
          ∑ z ∈ G.filter (fun z => ⌈z⌉₊ = k), multR y * multR z * (2 / 5 : ℝ) ≤
            ∑ z ∈ G, multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z)) := by
        intro y hy
        have hyG : y ∈ G := (Finset.mem_filter.mp hy).1
        have hyk : ⌈y⌉₊ = k := (Finset.mem_filter.mp hy).2
        refine (Finset.sum_le_sum (fun z hz => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z hzG _ => by
            have hc : 0 ≤ Real.cos (L * (b y - b z)) := by linarith only [hGcos y hyG z hzG]
            exact mul_nonneg (mul_nonneg (mul_nonneg (multR_nonneg y) (multR_nonneg z)) (W_nonneg _)) hc))
        have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
        have hzk : ⌈z⌉₊ = k := (Finset.mem_filter.mp hz).2
        have hby := hb_prop y (hMsub (Finset.mem_filter.mp hyG).1)
        have hbz := hb_prop z (hMsub (Finset.mem_filter.mp hzG).1)
        have hceil_eq : ⌈b y⌉₊ = ⌈b z⌉₊ := by rw [hby.2.1, hbz.2.1, hyk, hzk]
        have hk1 : 1 ≤ ⌈b y⌉₊ := Nat.ceil_pos.mpr hby.1
        have hiy := (ceil_interval_iff hk1).mp rfl
        have hiz := (ceil_interval_iff hk1).mp hceil_eq.symm
        have hdiff1 : |b y - b z| ≤ 1 := abs_le.mpr ⟨by linarith only [hiy.1, hiz.2], by linarith only [hiy.2, hiz.1]⟩
        have hW45 : (4 / 5 : ℝ) ≤ W (b y - b z) := by
          unfold W
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (b y - b z) ^ 2 ≤ 1 := by rw [← sq_abs (b y - b z)]; nlinarith only [hdiff1, abs_nonneg (b y - b z)]
          linarith only [this]
        have hC12 := hGcos y hyG z hzG
        have hprod : (2 / 5 : ℝ) ≤ W (b y - b z) * Real.cos (L * (b y - b z)) := by nlinarith only [hW45, hC12]
        rw [mul_assoc (multR y * multR z)]
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (multR_nonneg y) (multR_nonneg z))
      calc (2 / 5 : ℝ) * (mass (G.filter (fun y => ⌈y⌉₊ = k))) ^ 2
          = ∑ y ∈ G.filter (fun y => ⌈y⌉₊ = k), ∑ z ∈ G.filter (fun z => ⌈z⌉₊ = k),
              multR y * multR z * (2 / 5 : ℝ) := by
            rw [sq, mass, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun z _ => by ring)
        _ ≤ ∑ y ∈ G.filter (fun y => ⌈y⌉₊ = k), ∑ z ∈ G,
              multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z)) :=
            Finset.sum_le_sum hsub_inner
    have hcs := sq_sum_le_card_mul_sum_sq (s := Kset) (f := fun k => mass (G.filter (fun y => ⌈y⌉₊ = k)))
    have hGsum : ∑ k ∈ Kset, mass (G.filter (fun y => ⌈y⌉₊ = k)) = mass G :=
      Finset.sum_fiberwise_of_maps_to hmapsG multR
    have hcard : (Kset.card : ℝ) = (2 : ℝ) ^ j / 8 := by
      have hc : Kset.card = 2 ^ (j - 3) := by
        dsimp only [Kset]; rw [Nat.card_Ioc]
        have : 3 * 2 ^ (j - 2) = 6 * 2 ^ (j - 3) := by
          have : j - 2 = (j - 3) + 1 := by omega
          rw [this, pow_succ']; ring
        omega
      rw [hc]
      have h2 : (2 : ℝ) ^ j = 8 * (2 : ℝ) ^ (j - 3) := by
        have : j = (j - 3) + 3 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [h2]; push_cast; ring
    rw [hGsum, hcard] at hcs
    have hsq_ge : 8 * (0.012 : ℝ) ^ 2 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤
        ∑ k ∈ Kset, (mass (G.filter (fun y => ⌈y⌉₊ = k))) ^ 2 := by
      have h1 : (0.012 * (2 : ℝ) ^ j * (j : ℝ)) ^ 2 ≤ (mass G) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hGmass 2
      have h2 : (0.012 * (2 : ℝ) ^ j * (j : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ j / 8) *
          ∑ k ∈ Kset, (mass (G.filter (fun y => ⌈y⌉₊ = k))) ^ 2 := h1.trans hcs
      have h3 : (0.012 * (2 : ℝ) ^ j * (j : ℝ)) ^ 2 = ((2 : ℝ) ^ j / 8) * (8 * (0.012 : ℝ) ^ 2 * (2 : ℝ) ^ j * (j : ℝ) ^ 2) := by ring
      rw [h3] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    calc 0.00045 * (2 : ℝ) ^ j * (j : ℝ) ^ 2
        ≤ (2 / 5 : ℝ) * (8 * (0.012 : ℝ) ^ 2 * (2 : ℝ) ^ j * (j : ℝ) ^ 2) := by
          have hpos : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by positivity
          have hrew : (2 / 5 : ℝ) * (8 * (0.012 : ℝ) ^ 2 * (2 : ℝ) ^ j * (j : ℝ) ^ 2) =
              ((2 / 5 : ℝ) * 8 * (0.012 : ℝ) ^ 2) * ((2 : ℝ) ^ j * (j : ℝ) ^ 2) := by ring
          have hrew2 : 0.00045 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 = 0.00045 * ((2 : ℝ) ^ j * (j : ℝ) ^ 2) := by ring
          rw [hrew, hrew2]; exact mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ ≤ (2 / 5 : ℝ) * ∑ k ∈ Kset, (mass (G.filter (fun y => ⌈y⌉₊ = k))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by norm_num)
      _ ≤ P_on multR L G b := hdiag
  -- Upper bound P_on B b ≤ 2 P_on C b + 2 P_on St b
  have hPC : P_on multR L C b ≤ 160 * P₀ * (2 : ℝ) ^ j * (j : ℝ) :=
    collar_P_on_le hRH hY hj100 h2j hP₀ hL hAm hCsub hCcol (fun y hy =>
      (hb_prop y (hCsub hy)).2.2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
  have hPSt : P_on multR L St b ≤ 160 * (j : ℝ) * mass St := by
    set S := Y.filter (fun y => y ≤ (2 : ℝ) ^ j)
    have hStS : St ⊆ S := fun y hy => by
      have h := Finset.mem_filter.mp (hMsub (Finset.mem_filter.mp hy).1)
      exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
    unfold P_on
    calc ∑ y ∈ St, ∑ z ∈ St, multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z))
        ≤ ∑ y ∈ St, ∑ z ∈ St, multR y * multR z * (2 * W (y - z)) := by
          refine Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun z hz => ?_))
          have hby := (hb_prop y (hMsub (Finset.mem_filter.mp hy).1)).2.2
          have hbz := (hb_prop z (hMsub (Finset.mem_filter.mp hz).1)).2.2
          have hdiff : |(b y - b z) - (y - z)| ≤ 1 := by
            have : (b y - b z) - (y - z) = (b y - y) - (b z - z) := by ring
            rw [this]
            calc |(b y - y) - (b z - z)| ≤ |b y - y| + |b z - z| := abs_sub _ _
              _ ≤ 16 / L + 16 / L := add_le_add hby hbz
              _ = 32 / L := by ring
              _ ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL100])
          have hW2 : W (b y - b z) * Real.cos (L * (b y - b z)) ≤ 2 * W (y - z) :=
            (mul_le_of_le_one_right (W_nonneg _) (Real.cos_le_one _)).trans (W_le_two_mul hdiff)
          rw [mul_assoc (multR y * multR z)]
          exact mul_le_mul_of_nonneg_left hW2 (mul_nonneg (multR_nonneg y) (multR_nonneg z))
      _ ≤ ∑ y ∈ St, multR y * (160 * (j : ℝ)) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hyS := Finset.mem_filter.mp (hStS hy)
          have hrow := sum_W_row_le hRH hY hj100 h2j ((hY y).mp hyS.1).1 hyS.2
          calc ∑ z ∈ St, multR y * multR z * (2 * W (y - z))
              = multR y * (2 * ∑ z ∈ St, multR z * W (y - z)) := by
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
            _ ≤ multR y * (2 * ∑ z ∈ S, multR z * W (y - z)) := by
                apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ (by norm_num)) (multR_nonneg y)
                exact Finset.sum_le_sum_of_subset_of_nonneg hStS (fun z _ _ => mul_nonneg (multR_nonneg z) (W_nonneg _))
            _ ≤ multR y * (2 * (80 * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow (by norm_num)) (multR_nonneg y)
            _ = multR y * (160 * (j : ℝ)) := by ring
      _ = 160 * (j : ℝ) * mass St := by rw [← Finset.sum_mul]; unfold mass; ring
  have hPB : P_on multR L B b ≤ 0.00001 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by
    have h1 : P_on multR L B b ≤ 2 * P_on multR L C b + 2 * P_on multR L St b :=
      P_on_union_le multR L hCSt_disj b
    have h2 : 2 * (160 * P₀ * (2 : ℝ) ^ j * (j : ℝ)) ≤ 0.000005 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by
      have : 320 * P₀ ≤ 0.000005 * (j : ℝ) := by linarith only [hjP, hP₀]
      have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
      calc 2 * (160 * P₀ * (2 : ℝ) ^ j * (j : ℝ)) = (320 * P₀) * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
        _ ≤ (0.000005 * (j : ℝ)) * ((2 : ℝ) ^ j * (j : ℝ)) := mul_le_mul_of_nonneg_right this hXj
        _ = 0.000005 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by ring
    have h3 : 2 * (160 * (j : ℝ) * mass St) ≤ 0.000005 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by
      have hst : mass St ≤ (1 / 10000000 : ℝ) * (0.015 * (2 : ℝ) ^ j * (j : ℝ)) :=
        hStmass.trans (mul_le_mul_of_nonneg_left hM_hi (by unfold etaF; norm_num))
      have hpos : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by positivity
      calc 2 * (160 * (j : ℝ) * mass St)
          ≤ 2 * (160 * (j : ℝ) * ((1 / 10000000 : ℝ) * (0.015 * (2 : ℝ) ^ j * (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (by positivity)) (by norm_num)
        _ = (320 * (1 / 10000000 : ℝ) * 0.015) * ((2 : ℝ) ^ j * (j : ℝ) ^ 2) := by ring
        _ ≤ 0.000005 * ((2 : ℝ) ^ j * (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 0.000005 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by ring
    linarith only [h1, hPC, hPSt, h2, h3]
  have hsub := P_on_subset_le multR L hGB_disj b
  rw [← hM_part] at hsub
  have hpos : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by positivity
  linarith only [hsub, hPG, hPB, hpos]

/-! ### Section 5: Upper-bound cell sign-averaging construction for g -/

def cellM (L : ℝ) : ℕ := ⌊L / 5⌋₊

def cellIdx (L y : ℝ) : ℕ := ⌈(cellM L : ℝ) * y⌉₊ - 1

def cellMap (L : ℝ) (u : ℕ → Bool) (y : ℝ) : ℝ :=
  let M := (cellM L : ℝ)
  let h := 1 / M
  let r := cellIdx L y
  let c := ((r : ℝ) + 1 / 2) * h
  c + (1 / 3) * (y - c) + (if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L)))

lemma cellM_bounds {L : ℝ} (hL : 1000 ≤ L) :
    L / 5 - 1 < (cellM L : ℝ) ∧ (cellM L : ℝ) ≤ L / 5 ∧ 0 < (cellM L : ℝ) ∧
    5 / L ≤ 1 / (cellM L : ℝ) ∧ 1 / (cellM L : ℝ) ≤ 5.05 / L := by
  have hLpos : 0 < L := by linarith only [hL]
  have h1 : L / 5 - 1 < (cellM L : ℝ) := by
    have := Nat.lt_floor_add_one (L / 5); unfold cellM; linarith only [this]
  have h2 : (cellM L : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have h3 : 0 < (cellM L : ℝ) := by linarith only [h1, hL]
  have h4 : 5 / L ≤ 1 / (cellM L : ℝ) := by
    rw [div_le_div_iff₀ hLpos h3]; linarith only [h2]
  have h5 : 1 / (cellM L : ℝ) ≤ 5.05 / L := by
    rw [div_le_div_iff₀ h3 hLpos]; linarith only [h1, hL]
  exact ⟨h1, h2, h3, h4, h5⟩

lemma cellIdx_mem {L y : ℝ} (hL : 1000 ≤ L) (hy : 0 < y) :
    let h := 1 / (cellM L : ℝ)
    (cellIdx L y : ℝ) * h < y ∧ y ≤ ((cellIdx L y : ℝ) + 1) * h := by
  have hMpos : 0 < (cellM L : ℝ) := (cellM_bounds hL).2.2.1
  have hcp : 1 ≤ ⌈(cellM L : ℝ) * y⌉₊ := Nat.ceil_pos.mpr (mul_pos hMpos hy)
  have hci := (ceil_interval_iff hcp).mp rfl
  have hr_cast : (cellIdx L y : ℝ) = (⌈(cellM L : ℝ) * y⌉₊ : ℝ) - 1 := by
    unfold cellIdx; rw [Nat.cast_sub hcp, Nat.cast_one]
  dsimp only
  rw [hr_cast]
  constructor
  · rw [mul_one_div, div_lt_iff₀ hMpos]; linarith only [hci.1]
  · rw [mul_one_div, le_div_iff₀ hMpos]; linarith only [hci.2]

lemma cellMap_mem_cell {L : ℝ} (hL : 1000 ≤ L) (u : ℕ → Bool) {y : ℝ} (hy : 0 < y) :
    let h := 1 / (cellM L : ℝ)
    (cellIdx L y : ℝ) * h < cellMap L u y ∧ cellMap L u y < ((cellIdx L y : ℝ) + 1) * h := by
  have hLpos : 0 < L := by linarith only [hL]
  have hb := cellM_bounds hL
  have hc := cellIdx_mem hL hy
  dsimp only at hc ⊢
  set h := 1 / (cellM L : ℝ)
  set r := cellIdx L y
  set c := ((r : ℝ) + 1 / 2) * h
  have hpi : Real.pi / (2 * L) < h / 3 := by
    have h1 : Real.pi / (2 * L) < 3.2 / (2 * L) :=
      div_lt_div_of_pos_right (by linarith only [Real.pi_lt_d4]) (by positivity)
    have h1' : Real.pi / (2 * L) < 1.6 / L := by
      linarith only [h1, show (3.2 : ℝ) / (2 * L) = 1.6 / L by ring]
    have h2 : 5 / (3 * L) ≤ h / 3 := by
      have : (5 / L) / 3 ≤ h / 3 := div_le_div_of_nonneg_right hb.2.2.2.1 (by norm_num)
      linarith only [this, show (5 / L) / 3 = 5 / (3 * L) by ring]
    have h3 : 1.6 / L < 5 / (3 * L) := by
      have : 1.6 / L = 4.8 / (3 * L) := by ring
      rw [this]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith only [h1', h2, h3]
  have hdist : |y - c| ≤ h / 2 := abs_le.mpr ⟨by dsimp only [c]; linarith only [hc.1], by dsimp only [c]; linarith only [hc.2]⟩
  have hsign : |if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))| = Real.pi / (2 * L) := by
    split_ifs <;> simp [abs_of_pos (show 0 < Real.pi / (2 * L) by positivity)]
  have hclose : |cellMap L u y - c| < h / 2 := by
    have heq : cellMap L u y - c =
        (1 / 3) * (y - c) + (if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))) := by
      unfold cellMap; dsimp only [h, r, c]; ring
    rw [heq]
    calc |(1 / 3) * (y - c) + (if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L)))|
        ≤ |(1 / 3) * (y - c)| + |if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))| := abs_add_le _ _
      _ = (1 / 3) * |y - c| + Real.pi / (2 * L) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), hsign]
      _ < (1 / 3) * (h / 2) + h / 3 := by linarith only [hdist, hpi]
      _ = h / 2 := by ring
  have hlr := abs_lt.mp hclose
  dsimp only [c] at hlr
  exact ⟨by linarith only [hlr.1], by linarith only [hlr.2]⟩

lemma cellMap_strictMonoOn {L : ℝ} (hL : 1000 ≤ L) (u : ℕ → Bool) :
    StrictMonoOn (cellMap L u) (Ioi (0 : ℝ)) := by
  have hMpos : 0 < (cellM L : ℝ) := (cellM_bounds hL).2.2.1
  have hhpos : 0 < 1 / (cellM L : ℝ) := by positivity
  intro x hx y hy hxy
  have hx0 : 0 < x := Set.mem_Ioi.mp hx; have hy0 : 0 < y := Set.mem_Ioi.mp hy
  by_cases hr : cellIdx L x = cellIdx L y
  · unfold cellMap; rw [hr]; linarith only [hxy]
  · have hle : cellIdx L x ≤ cellIdx L y := by
      unfold cellIdx; exact Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy.le hMpos.le)) 1
    have hlt : cellIdx L x < cellIdx L y := lt_of_le_of_ne hle hr
    have hstep : (cellIdx L x : ℝ) + 1 ≤ (cellIdx L y : ℝ) := by exact_mod_cast hlt
    have hmx := cellMap_mem_cell hL u hx0
    have hmy := cellMap_mem_cell hL u hy0
    dsimp only at hmx hmy
    have hmul : ((cellIdx L x : ℝ) + 1) * (1 / (cellM L : ℝ)) ≤ (cellIdx L y : ℝ) * (1 / (cellM L : ℝ)) :=
      mul_le_mul_of_nonneg_right hstep hhpos.le
    linarith only [hmx.2, hmy.1, hmul]

lemma cellMap_props {L : ℝ} (hL : 1000 ≤ L) (u : ℕ → Bool) {y : ℝ} (hy : 0 < y) :
    0 < cellMap L u y ∧ ⌈cellMap L u y⌉₊ = ⌈y⌉₊ ∧ |cellMap L u y - y| ≤ 3.5 / L := by
  have hLpos : 0 < L := by linarith only [hL]
  have hb := cellM_bounds hL
  have hMpos : 0 < (cellM L : ℝ) := hb.2.2.1
  have hc := cellIdx_mem hL hy
  have hm := cellMap_mem_cell hL u hy
  dsimp only at hc hm
  set M := cellM L
  set h := 1 / (M : ℝ)
  set r := cellIdx L y
  have hpos : 0 < cellMap L u y := by
    have : 0 ≤ (r : ℝ) * h := by positivity
    linarith only [hm.1, this]
  have hceil : ⌈cellMap L u y⌉₊ = ⌈y⌉₊ := by
    set k := ⌈y⌉₊
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hy
    have hky := (ceil_interval_iff hk1).mp rfl
    have hM1 : 1 ≤ M := by
      have : (0 : ℝ) < (M : ℝ) := hMpos
      exact_mod_cast this
    have hlo_r : (k - 1) * M ≤ r := by
      have hlt : (((k - 1) * M : ℕ) : ℝ) < (M : ℝ) * y := by
        rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
        nlinarith only [hky.1, hMpos]
      have hceil_gt : (k - 1) * M < ⌈(M : ℝ) * y⌉₊ := Nat.lt_ceil.mpr hlt
      dsimp only [r, M] at hceil_gt ⊢; unfold cellIdx; omega
    have hhi_r : r + 1 ≤ k * M := by
      have hle : (M : ℝ) * y ≤ ((k * M : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; nlinarith only [hky.2, hMpos]
      have hceil_le : ⌈(M : ℝ) * y⌉₊ ≤ k * M := Nat.ceil_le.mpr hle
      have hcp : 1 ≤ ⌈(M : ℝ) * y⌉₊ := Nat.ceil_pos.mpr (mul_pos hMpos hy)
      dsimp only [r, M] at hceil_le hcp ⊢; unfold cellIdx; omega
    have hlo_y : ((k : ℝ) - 1) < cellMap L u y := by
      have h1 : ((k : ℝ) - 1) ≤ (r : ℝ) * h := by
        have hcast : ((k - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo_r
        rw [Nat.cast_sub hk1, Nat.cast_one] at hcast
        dsimp only [h]; rw [mul_one_div, le_div_iff₀ hMpos]; exact hcast
      linarith only [h1, hm.1]
    have hhi_y : cellMap L u y ≤ (k : ℝ) := by
      have h1 : ((r : ℝ) + 1) * h ≤ (k : ℝ) := by
        have hcast : (r : ℝ) + 1 ≤ (k : ℝ) * (M : ℝ) := by exact_mod_cast hhi_r
        dsimp only [h]; rw [mul_one_div, div_le_iff₀ hMpos]; exact hcast
      linarith only [h1, hm.2]
    exact (ceil_interval_iff hk1).mpr ⟨hlo_y, hhi_y⟩
  have hdist : |cellMap L u y - y| ≤ 3.5 / L := by
    set c := ((r : ℝ) + 1 / 2) * h
    have heq : cellMap L u y - y =
        (-(2 / 3 : ℝ)) * (y - c) + (if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))) := by
      unfold cellMap; dsimp only [M, h, r, c]; ring
    have hsign : |if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))| = Real.pi / (2 * L) := by
      split_ifs <;> simp [abs_of_pos (show 0 < Real.pi / (2 * L) by positivity)]
    have hyc : |y - c| ≤ h / 2 := abs_le.mpr ⟨by dsimp only [c]; linarith only [hc.1], by dsimp only [c]; linarith only [hc.2]⟩
    have hpi : Real.pi / (2 * L) ≤ 1.6 / L := by
      have : Real.pi / (2 * L) ≤ 3.2 / (2 * L) := div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d4]) (by positivity)
      linarith only [this, show (3.2 : ℝ) / (2 * L) = 1.6 / L by ring]
    rw [heq]
    calc |(-(2 / 3 : ℝ)) * (y - c) + (if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L)))|
        ≤ |(-(2 / 3 : ℝ)) * (y - c)| + |if u r then Real.pi / (2 * L) else -(Real.pi / (2 * L))| := abs_add_le _ _
      _ = (2 / 3) * |y - c| + Real.pi / (2 * L) := by rw [abs_mul, hsign]; norm_num
      _ ≤ (2 / 3) * (h / 2) + 1.6 / L := by linarith only [hyc, hpi]
      _ = h / 3 + 1.6 / L := by ring
      _ ≤ (5.05 / L) / 3 + 1.6 / L := by linarith only [div_le_div_of_nonneg_right hb.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ 3.5 / L := by
          have : (5.05 / L) / 3 + 1.6 / L = (5.05 / 3 + 1.6) / L := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  exact ⟨hpos, hceil, hdist⟩

lemma exists_good_cell_signs (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {m : ℕ} (hm : 100 ≤ m) (h2m : (2 : ℝ) ^ m ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 1000 * (m : ℝ) ≤ L)
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ m),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ m),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ m)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ m)))
    {H : Finset ℝ} (hHS : H ⊆ Y.filter (fun y => y ≤ (2 : ℝ) ^ m)) :
    ∃ u : ℕ → Bool, P_on multR L H (cellMap L u) ≤ (2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ) := by
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hL1000 : (1000 : ℝ) ≤ L := by linarith only [hL, hmR]
  have hLpos : 0 < L := by linarith only [hL1000]
  set S := Y.filter (fun y => y ≤ (2 : ℝ) ^ m)
  set R := H.image (cellIdx L)
  let extU : (R → Bool) → (ℕ → Bool) := fun f r => if hr : r ∈ R then f ⟨r, hr⟩ else false
  have hcos_cancel : ∀ y ∈ H, ∀ z ∈ H, cellIdx L y ≠ cellIdx L z →
      ∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) = 0 := by
    intro y hy z hz hne
    set i₀ : R := ⟨cellIdx L y, Finset.mem_image_of_mem _ hy⟩
    let flip : (R → Bool) → (R → Bool) := fun f => Function.update f i₀ (!f i₀)
    have hflip_inv : Function.Involutive flip := by
      intro f; ext j
      by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hflip_neg : ∀ f : R → Bool,
        Real.cos (L * (cellMap L (extU (flip f)) y - cellMap L (extU (flip f)) z)) =
        -Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) := by
      intro f
      have hzm : cellIdx L z ∈ R := Finset.mem_image_of_mem _ hz
      have hym : cellIdx L y ∈ R := Finset.mem_image_of_mem _ hy
      have hz_eq : extU (flip f) (cellIdx L z) = extU f (cellIdx L z) := by
        have hiz : (⟨cellIdx L z, hzm⟩ : R) ≠ i₀ := by
          intro heq; exact hne (congrArg Subtype.val heq).symm
        dsimp only [extU]
        simp only [hzm, dite_true, flip, Function.update_of_ne hiz]
      have hy_eq : extU (flip f) (cellIdx L y) = !(extU f (cellIdx L y)) := by
        dsimp only [extU]
        simp only [hym, dite_true, flip, i₀, Function.update_self]
      have hcz : cellMap L (extU (flip f)) z = cellMap L (extU f) z := by
        unfold cellMap; dsimp only; rw [hz_eq]
      rw [hcz]
      cases hval : extU f (cellIdx L y)
      · have harg : L * (cellMap L (extU (flip f)) y - cellMap L (extU f) z) =
            L * (cellMap L (extU f) y - cellMap L (extU f) z) + Real.pi := by
          unfold cellMap; dsimp only; rw [hy_eq, hval]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
          field_simp [hLpos.ne']; ring
        rw [harg, Real.cos_add_pi]
      · have harg : L * (cellMap L (extU (flip f)) y - cellMap L (extU f) z) =
            L * (cellMap L (extU f) y - cellMap L (extU f) z) - Real.pi := by
          unfold cellMap; dsimp only; rw [hy_eq, hval]; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
          field_simp [hLpos.ne']; ring
        rw [harg, Real.cos_sub_pi]
    have hsum_eq : ∑ f : R → Bool, Real.cos (L * (cellMap L (extU (flip f)) y - cellMap L (extU (flip f)) z)) =
        ∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) :=
      Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl)
    have hsum_neg : ∑ f : R → Bool, Real.cos (L * (cellMap L (extU (flip f)) y - cellMap L (extU (flip f)) z)) =
        -(∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith only [hsum_eq, hsum_neg]
  have hker_err : ∀ f : R → Bool,
      P_on multR L H (cellMap L (extU f)) ≤
        (∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) +
        (2 : ℝ) ^ m * (m : ℝ) := by
    intro f
    have hdiff_sum :
        P_on multR L H (cellMap L (extU f)) -
          ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) ≤
          (7 / L) * ∑ y ∈ S, ∑ z ∈ S, multR y * multR z * W (y - z) := by
      unfold P_on
      rw [← Finset.sum_sub_distrib]
      calc ∑ y ∈ H, ((∑ z ∈ H, multR y * multR z * W (cellMap L (extU f) y - cellMap L (extU f) z) *
                Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) -
              (∑ z ∈ H, multR y * multR z * W (y - z) *
                Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))))
          ≤ ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * ((7 / L) * W (y - z)) := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum (fun z hz => ?_)
            have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp (hHS hy)).1).1
            have hz0 : 0 < z := ((hY z).mp (Finset.mem_filter.mp (hHS hz)).1).1
            have hdy := (cellMap_props hL1000 (extU f) hy0).2.2
            have hdz := (cellMap_props hL1000 (extU f) hz0).2.2
            have hdv : |(cellMap L (extU f) y - cellMap L (extU f) z) - (y - z)| ≤ 7 / L := by
              have : (cellMap L (extU f) y - cellMap L (extU f) z) - (y - z) =
                  (cellMap L (extU f) y - y) - (cellMap L (extU f) z - z) := by ring
              rw [this]
              calc |(cellMap L (extU f) y - y) - (cellMap L (extU f) z - z)|
                  ≤ |cellMap L (extU f) y - y| + |cellMap L (extU f) z - z| := abs_sub _ _
                _ ≤ 3.5 / L + 3.5 / L := add_le_add hdy hdz
                _ = 7 / L := by ring
            have hdv1 : |(cellMap L (extU f) y - cellMap L (extU f) z) - (y - z)| ≤ 1 :=
              hdv.trans ((div_le_one hLpos).mpr (by linarith only [hL1000]))
            have hWsub : |W (cellMap L (extU f) y - cellMap L (extU f) z) - W (y - z)| ≤ (7 / L) * W (y - z) :=
              (W_sub_le hdv1).trans (mul_le_mul_of_nonneg_right hdv (W_nonneg _))
            have hterm :
                multR y * multR z * W (cellMap L (extU f) y - cellMap L (extU f) z) *
                  Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) -
                multR y * multR z * W (y - z) *
                  Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) =
                multR y * multR z * ((W (cellMap L (extU f) y - cellMap L (extU f) z) - W (y - z)) *
                  Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) := by ring
            rw [hterm]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (multR_nonneg y) (multR_nonneg z))
            calc (W (cellMap L (extU f) y - cellMap L (extU f) z) - W (y - z)) *
                  Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))
                ≤ |(W (cellMap L (extU f) y - cellMap L (extU f) z) - W (y - z)) *
                  Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))| := le_abs_self _
              _ = |W (cellMap L (extU f) y - cellMap L (extU f) z) - W (y - z)| *
                  |Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))| := abs_mul _ _
              _ ≤ ((7 / L) * W (y - z)) * 1 :=
                  mul_le_mul hWsub (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (by positivity) (W_nonneg _))
              _ = (7 / L) * W (y - z) := mul_one _
        _ = (7 / L) * ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
        _ ≤ (7 / L) * ∑ y ∈ S, ∑ z ∈ S, multR y * multR z * W (y - z) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (Finset.sum_le_sum (fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hHS
              (fun z _ _ => mul_nonneg (mul_nonneg (multR_nonneg y) (multR_nonneg z)) (W_nonneg _)))).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hHS (fun y _ _ =>
                Finset.sum_nonneg (fun z _ => mul_nonneg (mul_nonneg (multR_nonneg y) (multR_nonneg z)) (W_nonneg _))))
    have hWtot := sum_W_total_le hRH hY hm h2m
    have h7 : (7 / L) * (80 * (2 : ℝ) ^ m * (m : ℝ) ^ 2) ≤ (2 : ℝ) ^ m * (m : ℝ) := by
      have h1 : 560 * (m : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL, hmR])
      have hpos : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) := by positivity
      calc (7 / L) * (80 * (2 : ℝ) ^ m * (m : ℝ) ^ 2)
          = (560 * (m : ℝ) / L) * ((2 : ℝ) ^ m * (m : ℝ)) := by ring
        _ ≤ 1 * ((2 : ℝ) ^ m * (m : ℝ)) := mul_le_mul_of_nonneg_right h1 hpos
        _ = (2 : ℝ) ^ m * (m : ℝ) := one_mul _
    have hmul : (7 / L) * ∑ y ∈ S, ∑ z ∈ S, multR y * multR z * W (y - z) ≤
        (7 / L) * (80 * (2 : ℝ) ^ m * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hWtot (by positivity)
    linarith only [hdiff_sum, hmul, h7]
  set Ncard : ℝ := (Fintype.card (R → Bool) : ℝ)
  have hsum_all :
      ∑ f : R → Bool, P_on multR L H (cellMap L (extU f)) ≤
        Ncard * ((2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ)) := by
    have h1 : ∑ f : R → Bool, P_on multR L H (cellMap L (extU f)) ≤
        (∑ f : R → Bool, ∑ y ∈ H, ∑ z ∈ H,
          multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) +
        Ncard * ((2 : ℝ) ^ m * (m : ℝ)) := by
      calc ∑ f : R → Bool, P_on multR L H (cellMap L (extU f))
          ≤ ∑ f : R → Bool, ((∑ y ∈ H, ∑ z ∈ H,
              multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) +
              (2 : ℝ) ^ m * (m : ℝ)) := Finset.sum_le_sum (fun f _ => hker_err f)
        _ = (∑ f : R → Bool, ∑ y ∈ H, ∑ z ∈ H,
              multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) +
            Ncard * ((2 : ℝ) ^ m * (m : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmain : (∑ f : R → Bool, ∑ y ∈ H, ∑ z ∈ H,
          multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) ≤
        Ncard * (2 * P₀ * (2 : ℝ) ^ m * (m : ℝ)) := by
      have hswap : (∑ f : R → Bool, ∑ y ∈ H, ∑ z ∈ H,
            multR y * multR z * W (y - z) * Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) =
          ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) *
            ∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun z _ => by rw [Finset.mul_sum])
      rw [hswap]
      have hdiag : ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) *
            (∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) ≤
          Ncard * ∑ y ∈ S, ∑ z ∈ S, if |y - z| ≤ 6 / L then multR y * multR z else 0 := by
        calc ∑ y ∈ H, ∑ z ∈ H, multR y * multR z * W (y - z) *
              (∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)))
            ≤ ∑ y ∈ H, ∑ z ∈ H, if |y - z| ≤ 6 / L then Ncard * (multR y * multR z) else 0 := by
              refine Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun z hz => ?_))
              by_cases hcell : cellIdx L y = cellIdx L z
              · have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp (hHS hy)).1).1
                have hz0 : 0 < z := ((hY z).mp (Finset.mem_filter.mp (hHS hz)).1).1
                have hcy := cellIdx_mem hL1000 hy0
                have hcz := cellIdx_mem hL1000 hz0
                dsimp only at hcy hcz
                rw [hcell] at hcy
                have hclose : |y - z| ≤ 6 / L := by
                  have h1 : |y - z| ≤ 1 / (cellM L : ℝ) := abs_le.mpr ⟨by linarith only [hcy.1, hcz.2], by linarith only [hcy.2, hcz.1]⟩
                  have h2 : 1 / (cellM L : ℝ) ≤ 5.05 / L := (cellM_bounds hL1000).2.2.2.2
                  exact h1.trans (h2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
                simp only [hclose, ite_true]
                have hcos_sum : (∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))) ≤ Ncard := by
                  calc ∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z))
                      ≤ ∑ _f : R → Bool, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => Real.cos_le_one _)
                    _ = Ncard := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                have hW1 : W (y - z) ≤ 1 := W_le_one _
                calc multR y * multR z * W (y - z) *
                      (∑ f : R → Bool, Real.cos (L * (cellMap L (extU f) y - cellMap L (extU f) z)))
                    ≤ multR y * multR z * W (y - z) * Ncard :=
                      mul_le_mul_of_nonneg_left hcos_sum (mul_nonneg (mul_nonneg (multR_nonneg y) (multR_nonneg z)) (W_nonneg _))
                  _ ≤ multR y * multR z * 1 * Ncard :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 (mul_nonneg (multR_nonneg y) (multR_nonneg z))) (Nat.cast_nonneg _)
                  _ = Ncard * (multR y * multR z) := by ring
              · rw [hcos_cancel y hy z hz hcell, mul_zero]
                split_ifs
                · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (multR_nonneg y) (multR_nonneg z))
                · exact le_rfl
          _ = Ncard * ∑ y ∈ H, ∑ z ∈ H, if |y - z| ≤ 6 / L then multR y * multR z else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by split_ifs <;> ring)
          _ ≤ Ncard * ∑ y ∈ S, ∑ z ∈ S, if |y - z| ≤ 6 / L then multR y * multR z else 0 := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              refine (Finset.sum_le_sum (fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hHS
                (fun z _ _ => by split_ifs; exact mul_nonneg (multR_nonneg y) (multR_nonneg z); exact le_rfl))).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hHS (fun y _ _ =>
                  Finset.sum_nonneg (fun z _ => by split_ifs; exact mul_nonneg (multR_nonneg y) (multR_nonneg z); exact le_rfl)))
      have h6_le : 6 / L ≤ 2 := by rw [div_le_iff₀ hLpos]; linarith only [hL1000]
      have hAm' := hAm (6 / L) (by positivity) h6_le
      have hlog : 6 / L * Real.log ((2 : ℝ) ^ m) ≤ 1 := by
        rw [Real.log_pow]
        have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have h1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by nlinarith only [hl2, hmR]
        calc 6 / L * ((m : ℝ) * Real.log 2) ≤ 6 / L * (m : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 6 * (m : ℝ) / L := by ring
          _ ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL, hmR])
      have hmass := mass_le_two_pow_mul hRH hY hm h2m
      have hAm2 : P₀ * (1 + 6 / L * Real.log ((2 : ℝ) ^ m)) * mass S ≤ 2 * P₀ * (2 : ℝ) ^ m * (m : ℝ) := by
        calc P₀ * (1 + 6 / L * Real.log ((2 : ℝ) ^ m)) * mass S
            ≤ P₀ * 2 * ((2 : ℝ) ^ m * (m : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hP₀.le) hmass (mass_nonneg _) (by positivity)
          _ = 2 * P₀ * (2 : ℝ) ^ m * (m : ℝ) := by ring
      exact hdiag.trans (mul_le_mul_of_nonneg_left (hAm'.trans hAm2) (Nat.cast_nonneg _))
    linarith only [h1, hmain]
  have hne : (Finset.univ : Finset (R → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ f : R → Bool, P_on multR L H (cellMap L (extU f)) ≤
      ∑ _f : R → Bool, (2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ) by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hsum_all)
  exact ⟨extU f, hf⟩

lemma half_band_P_on_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {m : ℕ} (hm : 100 ≤ m) (h2m : (2 : ℝ) ^ m ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (m : ℝ) ≤ L)
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ m),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ m),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ m)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ m)))
    {H : Finset ℝ} (hHsub : H ⊆ Y.filter (fun y => (2 : ℝ) ^ m / 2 < y ∧ y ≤ (2 : ℝ) ^ m))
    {b₀ b : ℝ → ℝ} (s : ℝ)
    (hb₀_d : ∀ y ∈ H, |b₀ y - y| ≤ 20 / L)
    (hb_d : ∀ y ∈ H, |b y - y| ≤ 20 / L)
    (hHshift : ∀ y ∈ H, ¬ inCollar L y → b y = b₀ y + s)
    (hH0 : P_on multR L H b₀ ≤ (2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ)) :
    P_on multR L H b ≤ (968 * P₀ + 4) * (2 : ℝ) ^ m * (m : ℝ) := by
  set CH := H.filter (fun y => inCollar L y)
  set IH := H.filter (fun y => ¬ inCollar L y)
  have hHpart : H = IH ∪ CH := by
    ext y; simp only [IH, CH, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy; by_cases hc : inCollar L y; exact Or.inr ⟨hy, hc⟩; exact Or.inl ⟨hy, hc⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hHdisj : Disjoint IH CH := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [IH, CH, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  have hIH_eq : P_on multR L IH b = P_on multR L IH b₀ := by
    calc P_on multR L IH b
        = P_on multR L IH (fun y => b₀ y + s) :=
          P_on_congr multR L IH (fun y hy => hHshift y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
      _ = P_on multR L IH b₀ := P_on_shift multR L IH b₀ s
  have h1 := P_on_union_le multR L hHdisj b
  have h2 := P_on_subset_le multR L hHdisj b₀
  rw [← hHpart] at h1 h2
  have hCHsub : CH ⊆ Y.filter (fun y => (2 : ℝ) ^ m / 2 < y ∧ y ≤ (2 : ℝ) ^ m) := (Finset.filter_subset _ _).trans hHsub
  have hCHcol : ∀ y ∈ CH, inCollar L y := fun y hy => (Finset.mem_filter.mp hy).2
  have hPC0 : P_on multR L CH b₀ ≤ 160 * P₀ * (2 : ℝ) ^ m * (m : ℝ) :=
    collar_P_on_le hRH hY hm h2m hP₀ hL hAm hCHsub hCHcol (fun y hy => hb₀_d y (Finset.mem_filter.mp hy).1)
  have hPCb : P_on multR L CH b ≤ 160 * P₀ * (2 : ℝ) ^ m * (m : ℝ) :=
    collar_P_on_le hRH hY hm h2m hP₀ hL hAm hCHsub hCHcol (fun y hy => hb_d y (Finset.mem_filter.mp hy).1)
  linarith only [h1, h2, hIH_eq, hH0, hPC0, hPCb]

lemma band_upper_map (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {m : ℕ} (hm : 1000000 ≤ m) (h2m : (2 : ℝ) ^ m ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 1000 * (m : ℝ) ≤ L) (hmP : 2000000000000 * P₀ ≤ (m : ℝ))
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ m),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ m),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ m)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ m))) :
    let band := Y.filter (fun y => (2 : ℝ) ^ m / 2 < y ∧ y ≤ (2 : ℝ) ^ m)
    ∃ b : ℝ → ℝ,
      StrictMonoOn b (↑band : Set ℝ) ∧
      (∀ y ∈ band, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 16 / L) ∧
      (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band, multR y * (b y) ^ r) = ∑ y ∈ band, multR y * y ^ r) ∧
      P_on multR L band b ≤ (4000 * P₀ + 20) * (2 : ℝ) ^ m * (m : ℝ) := by
  intro band
  have hm100 : 100 ≤ m := by omega
  have hmR : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hL1000 : (1000 : ℝ) ≤ L := by linarith only [hL, hmR]
  have hL100 : (100 : ℝ) ≤ L := by linarith only [hL1000]
  have hLpos : 0 < L := by linarith only [hL100]
  set c := (3 : ℝ) / 4 * (2 : ℝ) ^ m
  set HL := band.filter (fun y => y ≤ c)
  set HR := band.filter (fun y => c < y)
  have hHL_S : HL ⊆ Y.filter (fun y => y ≤ (2 : ℝ) ^ m) := fun y hy => by
    have h := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  have hHR_S : HR ⊆ Y.filter (fun y => y ≤ (2 : ℝ) ^ m) := fun y hy => by
    have h := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  obtain ⟨uL, huL⟩ := exists_good_cell_signs hRH hY hm100 h2m hP₀ hL hAm hHL_S
  obtain ⟨uR, huR⟩ := exists_good_cell_signs hRH hY hm100 h2m hP₀ hL hAm hHR_S
  let b₀ : ℝ → ℝ := fun y => if y ≤ c then cellMap L uL y else cellMap L uR y
  have hc_nat : c = ((3 * 2 ^ (m - 2) : ℕ) : ℝ) := by
    dsimp only [c]
    have h2 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      ring
    rw [h2]; push_cast; ring
  have hb₀_prop : ∀ y ∈ band, 0 < b₀ y ∧ ⌈b₀ y⌉₊ = ⌈y⌉₊ ∧ |b₀ y - y| ≤ 3.5 / L := by
    intro y hy
    have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp hy).1).1
    dsimp only [b₀]
    split_ifs
    · exact cellMap_props hL1000 uL hy0
    · exact cellMap_props hL1000 uR hy0
  have hb₀_mono : StrictMonoOn b₀ (↑band : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hy10 : 0 < y₁ := ((hY y₁).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).1).1
    have hy20 : 0 < y₂ := ((hY y₂).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).1).1
    dsimp only [b₀]
    by_cases h1 : y₁ ≤ c <;> by_cases h2 : y₂ ≤ c
    · simp only [h1, h2, ite_true]
      exact cellMap_strictMonoOn hL1000 uL hy10 hy20 hlt
    · simp only [h1, h2, ite_true, ite_false]
      have hp1 := cellMap_props hL1000 uL hy10
      have hp2 := cellMap_props hL1000 uR hy20
      have hc1 : ⌈cellMap L uL y₁⌉₊ ≤ 3 * 2 ^ (m - 2) := by
        rw [hp1.2.1]; exact Nat.ceil_le.mpr (by rwa [← hc_nat])
      have hc2 : 3 * 2 ^ (m - 2) < ⌈cellMap L uR y₂⌉₊ := by
        rw [hp2.2.1]; exact Nat.lt_ceil.mpr (by rw [← hc_nat]; exact lt_of_not_ge h2)
      have hle1 : cellMap L uL y₁ ≤ c := by
        rw [hc_nat]; exact (Nat.le_ceil _).trans (by exact_mod_cast hc1)
      have hgt2 : c < cellMap L uR y₂ := by
        have hk2 := (ceil_interval_iff (Nat.ceil_pos.mpr hp2.1)).mp rfl
        have hstep : ((3 * 2 ^ (m - 2) : ℕ) : ℝ) ≤ (⌈cellMap L uR y₂⌉₊ : ℝ) - 1 := by
          have : ((3 * 2 ^ (m - 2) : ℕ) : ℝ) + 1 ≤ (⌈cellMap L uR y₂⌉₊ : ℝ) := by exact_mod_cast hc2
          linarith only [this]
        rw [hc_nat]; linarith only [hk2.1, hstep]
      linarith only [hle1, hgt2]
    · linarith only [h1, h2, hlt]
    · simp only [h1, h2, ite_false]
      exact cellMap_strictMonoOn hL1000 uR hy10 hy20 hlt
  obtain ⟨u, v, _, _, hb_mono, hb_prop, hb_mom⟩ :=
    solve_band_moments hRH hY hm h2m hP₀ (by linarith only [hL, hmR]) hmP hAm hb₀_mono hb₀_prop
  let b : ℝ → ℝ := fun y => if y ≤ c then unitShift L (u - v) (b₀ y) else unitShift L (u + v) (b₀ y)
  refine ⟨b, hb_mono, hb_prop, hb_mom, ?_⟩
  have hPL0 : P_on multR L HL b₀ ≤ (2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ) := by
    have heq : P_on multR L HL b₀ = P_on multR L HL (cellMap L uL) :=
      P_on_congr multR L HL (fun y hy => by dsimp only [b₀]; simp only [(Finset.mem_filter.mp hy).2, ite_true])
    rw [heq]; exact huL
  have hPR0 : P_on multR L HR b₀ ≤ (2 * P₀ + 1) * (2 : ℝ) ^ m * (m : ℝ) := by
    have heq : P_on multR L HR b₀ = P_on multR L HR (cellMap L uR) :=
      P_on_congr multR L HR (fun y hy => by dsimp only [b₀]; simp only [not_le.mpr (Finset.mem_filter.mp hy).2, ite_false])
    rw [heq]; exact huR
  have hPL : P_on multR L HL b ≤ (968 * P₀ + 4) * (2 : ℝ) ^ m * (m : ℝ) := by
    refine half_band_P_on_le hRH hY hm100 h2m hP₀ (by linarith only [hL, hmR]) hAm (Finset.filter_subset _ _) (u - v)
      (fun y hy => (hb₀_prop y (Finset.mem_filter.mp hy).1).2.2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
      (fun y hy => (hb_prop y (Finset.mem_filter.mp hy).1).2.2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
      ?_ hPL0
    intro y hy hnc
    have hyb : y ∈ band := (Finset.mem_filter.mp hy).1
    have hyc : y ≤ c := (Finset.mem_filter.mp hy).2
    have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp hyb).1).1
    dsimp only [b]; simp only [hyc, ite_true, unitShift]
    rw [unitShiftSlope_eq_one_of_not_collar hL100 hy0 hnc (hb₀_prop y hyb).2.2 (hb₀_prop y hyb).2.1, mul_one]
  have hPR : P_on multR L HR b ≤ (968 * P₀ + 4) * (2 : ℝ) ^ m * (m : ℝ) := by
    refine half_band_P_on_le hRH hY hm100 h2m hP₀ (by linarith only [hL, hmR]) hAm (Finset.filter_subset _ _) (u + v)
      (fun y hy => (hb₀_prop y (Finset.mem_filter.mp hy).1).2.2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
      (fun y hy => (hb_prop y (Finset.mem_filter.mp hy).1).2.2.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le))
      ?_ hPR0
    intro y hy hnc
    have hyb : y ∈ band := (Finset.mem_filter.mp hy).1
    have hyc : ¬ y ≤ c := not_le.mpr (Finset.mem_filter.mp hy).2
    have hy0 : 0 < y := ((hY y).mp (Finset.mem_filter.mp hyb).1).1
    dsimp only [b]; simp only [hyc, ite_false, unitShift]
    rw [unitShiftSlope_eq_one_of_not_collar hL100 hy0 hnc (hb₀_prop y hyb).2.2 (hb₀_prop y hyb).2.1, mul_one]
  have hH_union : band = HL ∪ HR := by
    ext y; simp only [HL, HR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy; by_cases h : y ≤ c; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, lt_of_not_ge h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hH_disj : Disjoint HL HR := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [HL, HR, Finset.mem_filter] at h1 h2; linarith
  have hU := P_on_union_le multR L hH_disj b
  rw [← hH_union] at hU
  have hpos : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) := by positivity
  have hPpos : 0 ≤ P₀ * (2 : ℝ) ^ m * (m : ℝ) := by positivity
  linarith only [hU, hPL, hPR, hpos, hPpos]

end
end Wg04Proof
