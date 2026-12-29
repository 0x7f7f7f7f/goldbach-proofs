import Mathlib
import Conjectures.TriangleLogSaving.Wg04.Counting

namespace Wg04Proof

open scoped Classical Topology
open Finset MeasureTheory Set Filter

noncomputable section

/-! ### Section 3: Affine unit-interval shift and exact 2-moment solver -/

def unitShiftSlope (L x : ℝ) : ℝ :=
  let k := ⌈x⌉₊
  let r := x - ((k : ℝ) - 1)
  let δ := 24 / L
  if r < δ then r / δ else if r ≤ 1 - δ then 1 else (1 - r) / δ

def unitShift (L s x : ℝ) : ℝ := x + s * unitShiftSlope L x

lemma unitShiftSlope_bounds {L x : ℝ} (hL : 100 ≤ L) (hx : 0 < x) :
    0 ≤ unitShiftSlope L x ∧ unitShiftSlope L x ≤ 1 := by
  have hδ : 0 < 24 / L := by positivity
  have hδ1 : 24 / L < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hk := (ceil_interval_iff (Nat.ceil_pos.mpr hx)).mp rfl
  set r := x - ((⌈x⌉₊ : ℝ) - 1)
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by linarith
  unfold unitShiftSlope
  dsimp only
  split_ifs with h1 h2
  · exact ⟨by positivity, (div_le_one hδ).mpr h1.le⟩
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).mpr (by linarith)⟩

lemma unitShift_mem_Ioc {L s x : ℝ} (hL : 100 ≤ L) (hs : |s| ≤ 12 / L) (hx : 0 < x) :
    ((⌈x⌉₊ : ℝ) - 1) < unitShift L s x ∧ unitShift L s x ≤ (⌈x⌉₊ : ℝ) := by
  have hδ : 0 < 24 / L := by positivity
  have hs1 : -(12 / L) ≤ s := (abs_le.mp hs).1
  have hs2 : s ≤ 12 / L := (abs_le.mp hs).2
  have h12 : (12 : ℝ) / L = (1 / 2) * (24 / L) := by ring
  have hk := (ceil_interval_iff (Nat.ceil_pos.mpr hx)).mp rfl
  set k : ℝ := (⌈x⌉₊ : ℝ)
  set r := x - (k - 1)
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by linarith
  unfold unitShift unitShiftSlope
  dsimp only
  split_ifs with h1 h2
  · have heq : x + s * (r / (24 / L)) = (k - 1) + r * (1 + s / (24 / L)) := by ring
    rw [heq]
    have hfac1 : 1 / 2 ≤ 1 + s / (24 / L) := by
      have : -(1 / 2 : ℝ) ≤ s / (24 / L) := by rw [le_div_iff₀ hδ]; linarith
      linarith
    have hfac2 : 1 + s / (24 / L) ≤ 3 / 2 := by
      have : s / (24 / L) ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    have hδ1 : 24 / L ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    constructor <;> nlinarith
  · have hδ1 : 24 / L ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    constructor <;> linarith
  · have heq : x + s * ((1 - r) / (24 / L)) = k - (1 - r) * (1 - s / (24 / L)) := by ring
    rw [heq]
    have hfac1 : 1 / 2 ≤ 1 - s / (24 / L) := by
      have : s / (24 / L) ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    have hfac2 : 1 - s / (24 / L) ≤ 3 / 2 := by
      have : -(1 / 2 : ℝ) ≤ s / (24 / L) := by rw [le_div_iff₀ hδ]; linarith
      linarith
    have hδ1 : 24 / L ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    constructor <;> nlinarith

lemma unitShift_pos {L s x : ℝ} (hL : 100 ≤ L) (hs : |s| ≤ 12 / L) (hx : 0 < x) :
    0 < unitShift L s x := by
  have hm := unitShift_mem_Ioc hL hs hx
  have hk1 : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hx
  linarith

lemma unitShift_ceil {L s x : ℝ} (hL : 100 ≤ L) (hs : |s| ≤ 12 / L) (hx : 0 < x) :
    ⌈unitShift L s x⌉₊ = ⌈x⌉₊ :=
  (ceil_interval_iff (Nat.ceil_pos.mpr hx)).mpr (unitShift_mem_Ioc hL hs hx)

lemma unitShift_dist_le {L s x : ℝ} (hL : 100 ≤ L) (hx : 0 < x) :
    |unitShift L s x - x| ≤ |s| := by
  unfold unitShift
  rw [add_sub_cancel_left, abs_mul]
  have hb := unitShiftSlope_bounds hL hx
  rw [abs_of_nonneg hb.1]
  calc |s| * unitShiftSlope L x ≤ |s| * 1 := mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
    _ = |s| := mul_one _

lemma unitShift_strictMonoOn {L s : ℝ} (hL : 100 ≤ L) (hs : |s| ≤ 12 / L) :
    StrictMonoOn (unitShift L s) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  by_cases hceil : ⌈x⌉₊ = ⌈y⌉₊
  · set k : ℝ := (⌈x⌉₊ : ℝ)
    set δ := 24 / L
    have hδ : 0 < δ := by positivity
    have hs1 : -(12 / L) ≤ s := (abs_le.mp hs).1
    have hs2 : s ≤ 12 / L := (abs_le.mp hs).2
    have h12 : (12 : ℝ) / L = (1 / 2) * δ := by dsimp only [δ]; ring
    have hfp : 0 < 1 + s / δ := by
      have : -(1 / 2 : ℝ) ≤ s / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    have hfm : 0 < 1 - s / δ := by
      have : s / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    set rx := x - (k - 1)
    set ry := y - (k - 1)
    have hrxry : rx < ry := by linarith
    have hval : ∀ z : ℝ, ⌈z⌉₊ = ⌈x⌉₊ →
        unitShift L s z =
          let rz := z - (k - 1)
          if rz < δ then (k - 1) + rz * (1 + s / δ)
          else if rz ≤ 1 - δ then (k - 1) + rz + s
          else k - (1 - rz) * (1 - s / δ) := by
      intro z hz
      unfold unitShift unitShiftSlope
      rw [hz]; dsimp only [k, δ]
      split_ifs <;> ring
    rw [hval x rfl, hval y hceil.symm]
    dsimp only [rx, ry]
    split_ifs with hx1 hy1 hy2 hx2 hy1' hy2' hx3 hy3
    · nlinarith
    · have : δ * (1 + s / δ) = δ + s := by field_simp [hδ.ne']
      nlinarith
    · have h1 : δ * (1 + s / δ) = δ + s := by field_simp [hδ.ne']
      have h2 : δ * (1 - s / δ) = δ - s := by field_simp [hδ.ne']
      have hδ4 : δ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
    · linarith
    · linarith
    · have h2 : δ * (1 - s / δ) = δ - s := by field_simp [hδ.ne']
      nlinarith
    · linarith
    · linarith
    · nlinarith
  · have hlt : ⌈x⌉₊ < ⌈y⌉₊ := lt_of_le_of_ne (Nat.ceil_mono hxy.le) hceil
    have hmx := unitShift_mem_Ioc hL hs hx0
    have hmy := unitShift_mem_Ioc hL hs hy0
    have hstep : (⌈x⌉₊ : ℝ) ≤ (⌈y⌉₊ : ℝ) - 1 := by
      have : ⌈x⌉₊ + 1 ≤ ⌈y⌉₊ := hlt
      have : (⌈x⌉₊ : ℝ) + 1 ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast this
      linarith
    linarith

lemma unitShiftSlope_eq_one_of_not_collar {L x y : ℝ} (hL : 100 ≤ L) (hy : 0 < y)
    (hnc : ¬ inCollar L y) (hxy : |x - y| ≤ 3.5 / L) (hceil : ⌈x⌉₊ = ⌈y⌉₊) :
    unitShiftSlope L x = 1 := by
  have hgt : 28 / L < |y - (nearInt y : ℝ)| := lt_of_not_ge hnc
  have hk1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  have hky := (ceil_interval_iff hk1).mp rfl
  have h24 : (24 : ℝ) / L + 3.5 / L ≤ 28 / L := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  have hd_lo : 28 / L < y - ((⌈y⌉₊ : ℝ) - 1) := by
    have h := nearInt_dist_le hy (⌈y⌉₊ - 1)
    rw [Nat.cast_sub hk1, Nat.cast_one] at h
    have habs : |y - ((⌈y⌉₊ : ℝ) - 1)| = y - ((⌈y⌉₊ : ℝ) - 1) := abs_of_pos (by linarith [hky.1])
    rw [habs] at h
    linarith only [hgt, h]
  have hd_hi : 28 / L < (⌈y⌉₊ : ℝ) - y := by
    have h := nearInt_dist_le hy ⌈y⌉₊
    have habs : |y - (⌈y⌉₊ : ℝ)| = (⌈y⌉₊ : ℝ) - y := by
      rw [abs_of_nonpos (by linarith [hky.2])]; ring
    rw [habs] at h
    linarith only [hgt, h]
  have hx_lo : 24 / L ≤ x - ((⌈x⌉₊ : ℝ) - 1) := by
    rw [hceil]; linarith only [hd_lo, h24, (abs_le.mp hxy).1]
  have hx_hi : x - ((⌈x⌉₊ : ℝ) - 1) ≤ 1 - 24 / L := by
    rw [hceil]; linarith only [hd_hi, h24, (abs_le.mp hxy).2]
  unfold unitShiftSlope
  dsimp only
  simp only [not_lt.mpr hx_lo, hx_hi, ite_false, ite_true]

lemma band_signed_moment_bound (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 1000000 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hN_lo : 0.05 * (2 : ℝ) ^ j * (j : ℝ) ≤ mass (Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))) :
    let band := Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    let c := (3 : ℝ) / 4 * (2 : ℝ) ^ j
    |∑ y ∈ band, multR y * ((y - c) / (2 : ℝ) ^ j)| ≤ 0.02 * mass band := by
  intro band c
  set N := mass band
  have hj100 : 100 ≤ j := by omega
  have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  let sl : ℕ → Finset ℝ := fun r =>
    Y.filter (fun y => (1 / 2 + (r : ℝ) / 32) * (2 : ℝ) ^ j < y ∧ y ≤ (1 / 2 + ((r : ℝ) + 1) / 32) * (2 : ℝ) ^ j)
  have hpart : band = (Finset.range 16).biUnion sl := by
    ext y
    simp only [band, Finset.mem_biUnion, Finset.mem_range, sl, Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1, h2⟩
      have ht0 : 0 < 32 * (y / (2 : ℝ) ^ j - 1 / 2) := by
        have : 1 / 2 < y / (2 : ℝ) ^ j := (lt_div_iff₀ hXpos).mpr (by linarith)
        linarith
      have ht1 : 32 * (y / (2 : ℝ) ^ j - 1 / 2) ≤ 16 := by
        have : y / (2 : ℝ) ^ j ≤ 1 := (div_le_one hXpos).mpr h2
        linarith
      set r := ⌈32 * (y / (2 : ℝ) ^ j - 1 / 2)⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈32 * (y / (2 : ℝ) ^ j - 1 / 2)⌉₊ := Nat.ceil_pos.mpr ht0
      have hceil_le : ⌈32 * (y / (2 : ℝ) ^ j - 1 / 2)⌉₊ ≤ 16 := Nat.ceil_le.mpr (by norm_num; linarith)
      refine ⟨r, by omega, hy, ?_, ?_⟩
      · have hlt := (ceil_interval_iff hceil_pos).mp rfl
        have hr_cast : (r : ℝ) = (⌈32 * (y / (2 : ℝ) ^ j - 1 / 2)⌉₊ : ℝ) - 1 := by
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have : (r : ℝ) < 32 * (y / (2 : ℝ) ^ j - 1 / 2) := by linarith [hlt.1]
        have : 1 / 2 + (r : ℝ) / 32 < y / (2 : ℝ) ^ j := by linarith
        exact (lt_div_iff₀ hXpos).mp this
      · have hle := (ceil_interval_iff hceil_pos).mp rfl
        have hr_cast : (r : ℝ) + 1 = (⌈32 * (y / (2 : ℝ) ^ j - 1 / 2)⌉₊ : ℝ) := by
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        have : 32 * (y / (2 : ℝ) ^ j - 1 / 2) ≤ (r : ℝ) + 1 := by linarith [hle.2]
        have : y / (2 : ℝ) ^ j ≤ 1 / 2 + ((r : ℝ) + 1) / 32 := by linarith
        exact (div_le_iff₀ hXpos).mp this
    · rintro ⟨r, hr, hy, h1, h2⟩
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hr15 : (r : ℝ) + 1 ≤ 16 := by exact_mod_cast hr
      exact ⟨hy, by nlinarith, by nlinarith⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 16) : Set ℕ) sl := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (Finset.mem_filter.mp hy1).2; have h2 := (Finset.mem_filter.mp hy2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r1 : ℝ) + 1 ≤ (r2 : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (r2 : ℝ) + 1 ≤ (r1 : ℝ) := by exact_mod_cast hgt
      nlinarith
  let mid : ℕ → ℝ := fun r => ((r : ℝ) + 1 / 2) / 32 - 1 / 4
  have happrox_sl : ∀ r ∈ Finset.range 16,
      |∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r)| ≤ (1 / 64 : ℝ) * mass (sl r) := by
    intro r _
    have heq : ∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r) =
        ∑ y ∈ sl r, multR y * (((y - c) / (2 : ℝ) ^ j) - mid r) := by
      unfold mass; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [heq]
    calc |∑ y ∈ sl r, multR y * (((y - c) / (2 : ℝ) ^ j) - mid r)|
        ≤ ∑ y ∈ sl r, |multR y * (((y - c) / (2 : ℝ) ^ j) - mid r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ sl r, multR y * (1 / 64 : ℝ) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          rw [abs_mul, abs_of_nonneg (multR_nonneg y)]
          apply mul_le_mul_of_nonneg_left _ (multR_nonneg y)
          have h := (Finset.mem_filter.mp hy).2
          have hy_lo : 1 / 2 + (r : ℝ) / 32 < y / (2 : ℝ) ^ j := (lt_div_iff₀ hXpos).mpr h.1
          have hy_hi : y / (2 : ℝ) ^ j ≤ 1 / 2 + ((r : ℝ) + 1) / 32 := (div_le_iff₀ hXpos).mpr h.2
          have hcdiv : (y - c) / (2 : ℝ) ^ j = y / (2 : ℝ) ^ j - 3 / 4 := by
            dsimp only [c]; field_simp [hXpos.ne']
          rw [hcdiv, abs_le]; dsimp only [mid]; constructor <;> linarith
      _ = (1 / 64 : ℝ) * mass (sl r) := by rw [← Finset.sum_mul]; unfold mass; ring
  have hmid_sum : |∑ r ∈ Finset.range 16, mid r * mass (sl r)| ≤ 8 * (2 : ℝ) ^ j := by
    have hpair : ∑ r ∈ Finset.range 16, mid r * mass (sl r) =
        ∑ r ∈ Finset.range 8, (mid r * mass (sl r) + mid (15 - r) * mass (sl (15 - r))) := by
      have hsplit : Finset.range 16 = Finset.range 8 ∪ (Finset.range 8).image (fun r => 15 - r) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          by_cases hx8 : x < 8
          · exact Or.inl hx8
          · exact Or.inr ⟨15 - x, by omega, by omega⟩
        · rintro (h | ⟨r, hr, rfl⟩) <;> omega
      have hdisj8 : Disjoint (Finset.range 8) ((Finset.range 8).image (fun r => 15 - r)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
        rcases hx2 with ⟨r, hr, rfl⟩; omega
      rw [hsplit, Finset.sum_union hdisj8, Finset.sum_image (by
        intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at hab; omega),
        ← Finset.sum_add_distrib]
    rw [hpair]
    calc |∑ r ∈ Finset.range 8, (mid r * mass (sl r) + mid (15 - r) * mass (sl (15 - r)))|
        ≤ ∑ r ∈ Finset.range 8, |mid r * mass (sl r) + mid (15 - r) * mass (sl (15 - r))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range 8, (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hr8 : r < 8 := Finset.mem_range.mp hr
          have hmid_neg : mid (15 - r) = -mid r := by
            dsimp only [mid]
            rw [Nat.cast_sub (by omega : r ≤ 15)]
            push_cast; ring
          rw [hmid_neg]
          have hfac : mid r * mass (sl r) + -mid r * mass (sl (15 - r)) =
              mid r * (mass (sl r) - mass (sl (15 - r))) := by ring
          rw [hfac, abs_mul]
          have hmid_le : |mid r| ≤ 1 / 4 := by
            dsimp only [mid]; rw [abs_le]
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have hr7 : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
            constructor <;> linarith
          have hr_lo : (1 / 2 : ℝ) ≤ 1 / 2 + (r : ℝ) / 32 := by
            linarith [show (0 : ℝ) ≤ (r : ℝ) / 32 by positivity]
          have hr_hi : 1 / 2 + ((r : ℝ) + 1) / 32 ≤ 1 := by
            have h7 : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
            linarith only [h7]
          have hs1 := mass_subinterval_approx hRH hY hj100 h2j hr_lo (by linarith) hr_hi
          have hr2_lo : (1 / 2 : ℝ) ≤ 1 / 2 + ((15 - r : ℕ) : ℝ) / 32 := by
            linarith [show (0 : ℝ) ≤ ((15 - r : ℕ) : ℝ) / 32 by positivity]
          have hr2_hi : 1 / 2 + (((15 - r : ℕ) : ℝ) + 1) / 32 ≤ 1 := by
            have h15 : ((15 - r : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (show 15 - r ≤ 15 by omega)
            linarith only [h15]
          have hs2 := mass_subinterval_approx hRH hY hj100 h2j hr2_lo (by linarith) hr2_hi
          have hdiff_sl : |mass (sl r) - mass (sl (15 - r))| ≤ 4 * (2 : ℝ) ^ j := by
            have heq_main : (((1 / 2 + ((r : ℝ) + 1) / 32) - (1 / 2 + (r : ℝ) / 32)) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) =
                (((1 / 2 + (((15 - r : ℕ) : ℝ) + 1) / 32) - (1 / 2 + ((15 - r : ℕ) : ℝ) / 32)) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) := by ring
            change |mass (sl r) - _| ≤ _ at hs1
            change |mass (sl (15 - r)) - _| ≤ _ at hs2
            have h1' := abs_le.mp hs1; have h2' := abs_le.mp hs2
            rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, heq_main]
          calc |mid r| * |mass (sl r) - mass (sl (15 - r))|
              ≤ (1 / 4) * (4 * (2 : ℝ) ^ j) := mul_le_mul hmid_le hdiff_sl (abs_nonneg _) (by norm_num)
            _ = (2 : ℝ) ^ j := by ring
      _ = 8 * (2 : ℝ) ^ j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hband_sum : ∑ y ∈ band, multR y * ((y - c) / (2 : ℝ) ^ j) =
      ∑ r ∈ Finset.range 16, ∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) := by
    rw [hpart, Finset.sum_biUnion hdisj]
  have hmass_sum : N = ∑ r ∈ Finset.range 16, mass (sl r) := by
    dsimp only [N, mass]; rw [hpart, Finset.sum_biUnion hdisj]
  rw [hband_sum]
  have htri : |∑ r ∈ Finset.range 16, ∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j)| ≤
      |∑ r ∈ Finset.range 16, (∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r))| +
      |∑ r ∈ Finset.range 16, mid r * mass (sl r)| := by
    have : (∑ r ∈ Finset.range 16, ∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j)) =
        (∑ r ∈ Finset.range 16, (∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r))) +
        (∑ r ∈ Finset.range 16, mid r * mass (sl r)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [this]; exact abs_add_le _ _
  have h1 : |∑ r ∈ Finset.range 16, (∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r))| ≤
      (1 / 64 : ℝ) * N := by
    calc |∑ r ∈ Finset.range 16, (∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r))|
        ≤ ∑ r ∈ Finset.range 16, |∑ y ∈ sl r, multR y * ((y - c) / (2 : ℝ) ^ j) - mid r * mass (sl r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range 16, (1 / 64 : ℝ) * mass (sl r) := Finset.sum_le_sum happrox_sl
      _ = (1 / 64 : ℝ) * N := by rw [← Finset.mul_sum, hmass_sum]
  have h8 : 8 * (2 : ℝ) ^ j ≤ 0.001 * N := by nlinarith only [hN_lo, hjR, hXpos]
  linarith only [htri, h1, hmid_sum, h8, mass_nonneg band]

lemma band_moment_bounds (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 1000000 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀) :
    let band := Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    let c := (3 : ℝ) / 4 * (2 : ℝ) ^ j
    let N := mass band
    0.05 * (2 : ℝ) ^ j * (j : ℝ) ≤ N ∧
    N ≤ 0.06 * (2 : ℝ) ^ j * (j : ℝ) ∧
    |mass (band.filter (fun y => c < y)) - mass (band.filter (fun y => y ≤ c))| ≤ (1 / 10000 : ℝ) * N ∧
    0.06 * N ≤ ∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j) ∧
    |∑ y ∈ band, multR y * ((y - c) / (2 : ℝ) ^ j)| ≤ 0.02 * N := by
  intro band c N
  have hj100 : 100 ≤ j := by omega
  have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set lam := Real.log 2 / (2 * Real.pi)
  have hlam1 : 0.109 < lam := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.pi_lt_d4
    rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith
  have hlam2 : lam < 0.111 := by
    have h1 := Real.log_two_lt_d9
    have h2 := Real.pi_gt_d4
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith
  have hN_approx : |N - (1 / 2) * lam * (2 : ℝ) ^ j * (j : ℝ)| ≤ 2 * (2 : ℝ) ^ j := by
    have h := mass_subinterval_approx hRH hY hj100 h2j (α := 1 / 2) (β := 1) (by norm_num) (by norm_num) (by norm_num)
    have hband : Y.filter (fun y => (1 / 2 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ 1 * (2 : ℝ) ^ j) = band := by
      ext y; simp only [band, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩)
    rw [hband] at h
    convert h using 2
    ring
  have hN_lo : 0.05 * (2 : ℝ) ^ j * (j : ℝ) ≤ N := by
    have h := (abs_le.mp hN_approx).1
    have hX := hXpos
    have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
    have hprod : 0.109 * ((2 : ℝ) ^ j * (j : ℝ)) < lam * ((2 : ℝ) ^ j * (j : ℝ)) :=
      mul_lt_mul_of_pos_right hlam1 (by positivity)
    have h2 : 2 * (2 : ℝ) ^ j ≤ 0.004 * ((2 : ℝ) ^ j * (j : ℝ)) := by nlinarith only [hjR, hX]
    have hrew1 : (1 / 2) * lam * (2 : ℝ) ^ j * (j : ℝ) = (1 / 2) * (lam * ((2 : ℝ) ^ j * (j : ℝ))) := by ring
    have hrew2 : 0.05 * (2 : ℝ) ^ j * (j : ℝ) = 0.05 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    linarith only [h, hprod, h2, hrew1, hrew2, hXj]
  have hN_hi : N ≤ 0.06 * (2 : ℝ) ^ j * (j : ℝ) := by
    have h := (abs_le.mp hN_approx).2
    have hX := hXpos
    have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
    have hprod : lam * ((2 : ℝ) ^ j * (j : ℝ)) < 0.111 * ((2 : ℝ) ^ j * (j : ℝ)) :=
      mul_lt_mul_of_pos_right hlam2 (by positivity)
    have h2 : 2 * (2 : ℝ) ^ j ≤ 0.004 * ((2 : ℝ) ^ j * (j : ℝ)) := by nlinarith only [hjR, hX]
    have hrew1 : (1 / 2) * lam * (2 : ℝ) ^ j * (j : ℝ) = (1 / 2) * (lam * ((2 : ℝ) ^ j * (j : ℝ))) := by ring
    have hrew2 : 0.06 * (2 : ℝ) ^ j * (j : ℝ) = 0.06 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
    linarith only [h, hprod, h2, hrew1, hrew2, hXj]
  have hHL_eq : band.filter (fun y => y ≤ c) =
      Y.filter (fun y => (1 / 2 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j) := by
    ext y; simp only [band, c, Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith, by linarith⟩, h3⟩
  have hHR_eq : band.filter (fun y => c < y) =
      Y.filter (fun y => (3 / 4 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ 1 * (2 : ℝ) ^ j) := by
    ext y; simp only [band, c, Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, _, h3⟩, h2⟩; exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith, by linarith⟩, h2⟩
  have hHL := mass_subinterval_approx hRH hY hj100 h2j (α := 1 / 2) (β := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hHR := mass_subinterval_approx hRH hY hj100 h2j (α := 3 / 4) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  have hdiff_LR : |mass (band.filter (fun y => c < y)) - mass (band.filter (fun y => y ≤ c))| ≤ (1 / 10000 : ℝ) * N := by
    rw [hHL_eq, hHR_eq]
    have hsub : |mass (Y.filter (fun y => (3 / 4 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ 1 * (2 : ℝ) ^ j)) -
        mass (Y.filter (fun y => (1 / 2 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j))| ≤
        4 * (2 : ℝ) ^ j := by
      have h1 := abs_le.mp hHL; have h2 := abs_le.mp hHR
      have heq_m : ((1 - 3 / 4) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) =
          ((3 / 4 - 1 / 2) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) := by ring
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, heq_m]
    have h4 : 4 * (2 : ℝ) ^ j ≤ (1 / 10000 : ℝ) * N := by
      have h5 : 4 * (2 : ℝ) ^ j ≤ 0.000005 * (2 : ℝ) ^ j * (j : ℝ) := by nlinarith only [hjR, hXpos]
      linarith only [h5, hN_lo]
    exact hsub.trans h4
  have hAbs : 0.06 * N ≤ ∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j) := by
    set Q1 := Y.filter (fun y => (1 / 2 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ j)
    set Q4 := Y.filter (fun y => (7 / 8 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ 1 * (2 : ℝ) ^ j)
    have hQ1sub : Q1 ⊆ band := by
      intro y hy; simp only [Q1, band, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by linarith, by linarith⟩
    have hQ4sub : Q4 ⊆ band := by
      intro y hy; simp only [Q4, band, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by linarith, by linarith⟩
    have hQdisj : Disjoint Q1 Q4 := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Q1, Q4, Finset.mem_filter] at h1 h2; linarith
    have hQ1 := mass_subinterval_approx hRH hY hj100 h2j (α := 1 / 2) (β := 5 / 8) (by norm_num) (by norm_num) (by norm_num)
    have hQ4 := mass_subinterval_approx hRH hY hj100 h2j (α := 7 / 8) (β := 1) (by norm_num) (by norm_num) (by norm_num)
    have hsum_ge : ∑ y ∈ Q1 ∪ Q4, multR y * (1 / 8 : ℝ) ≤ ∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j) := by
      refine (Finset.sum_le_sum (fun y hy => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hQ1sub hQ4sub)
          (fun y _ _ => mul_nonneg (multR_nonneg y) (div_nonneg (abs_nonneg _) hXpos.le)))
      apply mul_le_mul_of_nonneg_left _ (multR_nonneg y)
      rw [le_div_iff₀ hXpos]
      rcases Finset.mem_union.mp hy with h1 | h4
      · have h := (Finset.mem_filter.mp h1).2
        have : c - y ≥ (1 / 8 : ℝ) * (2 : ℝ) ^ j := by dsimp only [c]; linarith
        linarith [neg_le_abs (y - c)]
      · have h := (Finset.mem_filter.mp h4).2
        have : y - c ≥ (1 / 8 : ℝ) * (2 : ℝ) ^ j := by dsimp only [c]; linarith
        linarith [le_abs_self (y - c)]
    rw [Finset.sum_union hQdisj, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_ge
    change mass Q1 * (1 / 8) + mass Q4 * (1 / 8) ≤ _ at hsum_ge
    have h1 := (abs_le.mp hQ1).1; have h4 := (abs_le.mp hQ4).1
    have hN2 := (abs_le.mp hN_approx).2
    have hmain : (1 / 8 : ℝ) * lam * (2 : ℝ) ^ j * (j : ℝ) = ((5 / 8 - 1 / 2) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) := by
      dsimp only [lam]; ring
    have hmain4 : (1 / 8 : ℝ) * lam * (2 : ℝ) ^ j * (j : ℝ) = ((1 - 7 / 8) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ) := by
      dsimp only [lam]; ring
    have hmassQ : 0.48 * N ≤ mass Q1 + mass Q4 := by nlinarith
    linarith
  have hDiff : |∑ y ∈ band, multR y * ((y - c) / (2 : ℝ) ^ j)| ≤ 0.02 * N :=
    band_signed_moment_bound hRH hY hj h2j hN_lo
  exact ⟨hN_lo, hN_hi, hdiff_LR, hAbs, hDiff⟩

lemma solve_band_moments (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 1000000 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (j : ℝ) ≤ L) (hjP : 2000000000000 * P₀ ≤ (j : ℝ))
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ j)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j)))
    {b₀ : ℝ → ℝ}
    (hb₀_mono : StrictMonoOn b₀ (↑(Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) : Set ℝ))
    (hb₀_prop : ∀ y ∈ Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j),
      0 < b₀ y ∧ ⌈b₀ y⌉₊ = ⌈y⌉₊ ∧ |b₀ y - y| ≤ 3.5 / L) :
    let band := Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    let c := (3 : ℝ) / 4 * (2 : ℝ) ^ j
    ∃ u v : ℝ, |u| ≤ 5 / L ∧ |v| ≤ 7 / L ∧
      let b : ℝ → ℝ := fun y => if y ≤ c then unitShift L (u - v) (b₀ y) else unitShift L (u + v) (b₀ y)
      StrictMonoOn b (↑band : Set ℝ) ∧
      (∀ y ∈ band, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 16 / L) ∧
      (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band, multR y * (b y) ^ r) = ∑ y ∈ band, multR y * y ^ r) := by
  intro band c
  have hj100 : 100 ≤ j := by omega
  have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL100 : (100 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j_ge : (j : ℝ) ^ 5 ≤ (2 : ℝ) ^ j := pow_five_le_two_pow j (by omega)
  have hXge : (1000000 : ℝ) ≤ (2 : ℝ) ^ j := by
    have : (1000000 : ℝ) ≤ (j : ℝ) ^ 5 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by linarith
      calc (1000000 : ℝ) ≤ (j : ℝ) := hjR
        _ = (j : ℝ) * 1 := (mul_one _).symm
        _ ≤ (j : ℝ) * (j : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hj1) (by linarith)
        _ = (j : ℝ) ^ 5 := by ring
    linarith
  have hbm := band_moment_bounds hRH hY hj h2j
  dsimp only at hbm
  obtain ⟨hN_lo, hN_hi, hdiff_LR, hAbs, hDiff⟩ := hbm
  set N := mass band
  have hNpos : 0 < N := by nlinarith
  set C := band.filter (fun y => inCollar L y)
  have hCsub : C ⊆ band := Finset.filter_subset _ _
  have hCcol : ∀ y ∈ C, inCollar L y := fun y hy => (Finset.mem_filter.mp hy).2
  have hCsq := collar_mass_sq_le hRH hY hj100 h2j hP₀ hL hAm hCsub hCcol
  have hCmass : mass C ≤ (1 / 10000 : ℝ) * N := by
    have hsq : (mass C) ^ 2 ≤ ((1 / 10000 : ℝ) * N) ^ 2 := by
      have h1 : 2 * P₀ * (j : ℝ) ≤ ((1 / 1000000 : ℝ) * (j : ℝ)) ^ 2 := by
        calc 2 * P₀ * (j : ℝ) = (1 / 1000000000000 : ℝ) * (2000000000000 * P₀) * (j : ℝ) := by ring
          _ ≤ (1 / 1000000000000 : ℝ) * (j : ℝ) * (j : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith only [hjR])
              exact mul_le_mul_of_nonneg_left hjP (by norm_num)
          _ = ((1 / 1000000 : ℝ) * (j : ℝ)) ^ 2 := by ring
      have h2 : 2 * P₀ * ((2 : ℝ) ^ j) ^ 2 * (j : ℝ) ≤ ((1 / 1000000 : ℝ) * ((2 : ℝ) ^ j * (j : ℝ))) ^ 2 := by
        calc 2 * P₀ * ((2 : ℝ) ^ j) ^ 2 * (j : ℝ)
            = ((2 : ℝ) ^ j) ^ 2 * (2 * P₀ * (j : ℝ)) := by ring
          _ ≤ ((2 : ℝ) ^ j) ^ 2 * ((1 / 1000000 : ℝ) * (j : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ((1 / 1000000 : ℝ) * ((2 : ℝ) ^ j * (j : ℝ))) ^ 2 := by ring
      have h3 : (1 / 1000000 : ℝ) * ((2 : ℝ) ^ j * (j : ℝ)) ≤ (1 / 10000 : ℝ) * N := by
        have hrew : (1 / 1000000 : ℝ) * ((2 : ℝ) ^ j * (j : ℝ)) = (1 / 50000 : ℝ) * (0.05 * (2 : ℝ) ^ j * (j : ℝ)) := by ring
        have hN0 : 0 ≤ N := mass_nonneg _
        linarith only [hrew, hN_lo, hN0]
      exact hCsq.trans (h2.trans (pow_le_pow_left₀ (by positivity) h3 2))
    nlinarith [mass_nonneg C, show (0 : ℝ) ≤ (1 / 10000 : ℝ) * N by positivity]
  set HL := band.filter (fun y => y ≤ c)
  set HR := band.filter (fun y => c < y)
  have hH_union : band = HL ∪ HR := by
    ext y; simp only [HL, HR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy; by_cases h : y ≤ c; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, lt_of_not_ge h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hH_disj : Disjoint HL HR := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [HL, HR, Finset.mem_filter] at h1 h2; linarith
  set θ : ℝ → ℝ := fun y => unitShiftSlope L (b₀ y)
  have hθ_b : ∀ y ∈ band, 0 ≤ θ y ∧ θ y ≤ 1 := fun y hy =>
    unitShiftSlope_bounds hL100 (hb₀_prop y hy).1
  have hθ_one : ∀ y ∈ band, ¬ inCollar L y → θ y = 1 := fun y hy hnc =>
    unitShiftSlope_eq_one_of_not_collar hL100 ((hY y).mp (Finset.mem_filter.mp hy).1).1 hnc
      (hb₀_prop y hy).2.2 (hb₀_prop y hy).2.1
  set WL := ∑ y ∈ HL, multR y * θ y
  set WR := ∑ y ∈ HR, multR y * θ y
  set D0 := ∑ y ∈ band, multR y * (b₀ y - y)
  have hWL_le : WL ≤ mass HL :=
    Finset.sum_le_sum (fun y hy => by
      have h := (hθ_b y (Finset.mem_filter.mp hy).1).2
      simpa using mul_le_mul_of_nonneg_left h (multR_nonneg y))
  have hWR_le : WR ≤ mass HR :=
    Finset.sum_le_sum (fun y hy => by
      have h := (hθ_b y (Finset.mem_filter.mp hy).1).2
      simpa using mul_le_mul_of_nonneg_left h (multR_nonneg y))
  have hW_err : ∀ H : Finset ℝ, H ⊆ band → mass H - ∑ y ∈ H, multR y * θ y ≤ mass C := by
    intro H hH
    have heq : mass H - ∑ y ∈ H, multR y * θ y = ∑ y ∈ H, multR y * (1 - θ y) := by
      unfold mass; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [heq]
    calc ∑ y ∈ H, multR y * (1 - θ y)
        ≤ ∑ y ∈ H, if y ∈ C then multR y else 0 := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          by_cases hyC : y ∈ C
          · simp only [hyC, ite_true]
            have hb := hθ_b y (hH hy)
            nlinarith only [hb.1, multR_nonneg y]
          · simp only [hyC, ite_false]
            have hnc : ¬ inCollar L y := fun hc => hyC (Finset.mem_filter.mpr ⟨hH hy, hc⟩)
            rw [hθ_one y (hH hy) hnc]; ring_nf; exact le_rfl
      _ = mass (H.filter (fun y => y ∈ C)) := by unfold mass; rw [Finset.sum_filter]
      _ ≤ mass C := mass_mono (fun y hy => (Finset.mem_filter.mp hy).2)
  have hWL_ge : mass HL - mass C ≤ WL := by linarith [hW_err HL (Finset.filter_subset _ _)]
  have hWR_ge : mass HR - mass C ≤ WR := by linarith [hW_err HR (Finset.filter_subset _ _)]
  have hN_split : mass HL + mass HR = N := by
    dsimp only [N, mass]; rw [hH_union, Finset.sum_union hH_disj]
  have hWsum_ge : 0.999 * N ≤ WL + WR := by
    norm_num at hCmass
    linarith
  have hWsum_pos : 0 < WL + WR := by linarith
  have hWdiff : |WR - WL| ≤ 0.001 * N := by
    norm_num at hdiff_LR hCmass
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hdiff_LR).1, (abs_le.mp hdiff_LR).2]
  have hD0 : |D0| ≤ (3.5 / L) * N := by
    calc |D0| ≤ ∑ y ∈ band, |multR y * (b₀ y - y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ band, multR y * (3.5 / L) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          rw [abs_mul, abs_of_nonneg (multR_nonneg y)]
          exact mul_le_mul_of_nonneg_left (hb₀_prop y hy).2.2 (multR_nonneg y)
      _ = (3.5 / L) * N := by rw [← Finset.sum_mul]; dsimp only [N, mass]; ring
  let uOf : ℝ → ℝ := fun v => (-D0 - (WR - WL) * v) / (WL + WR)
  have huOf_bound : ∀ v : ℝ, |v| ≤ 7 / L → |uOf v| ≤ 4 / L := by
    intro v hv
    dsimp only [uOf]
    rw [abs_div, abs_of_pos hWsum_pos, div_le_iff₀ hWsum_pos]
    have h1 : |-D0 - (WR - WL) * v| ≤ |D0| + |WR - WL| * |v| := by
      calc |-D0 - (WR - WL) * v| ≤ |-D0| + |(WR - WL) * v| := abs_sub _ _
        _ = |D0| + |WR - WL| * |v| := by rw [abs_neg, abs_mul]
    have h2 : |WR - WL| * |v| ≤ (0.001 * N) * (7 / L) :=
      mul_le_mul hWdiff hv (abs_nonneg _) (by positivity)
    have h3 : (3.5 / L) * N + (0.001 * N) * (7 / L) ≤ (4 / L) * (0.999 * N) := by
      have : (3.5 + 0.007 : ℝ) ≤ 4 * 0.999 := by norm_num
      have hNN : 0 ≤ N / L := by positivity
      calc (3.5 / L) * N + (0.001 * N) * (7 / L) = (3.5 + 0.007) * (N / L) := by ring
        _ ≤ (4 * 0.999) * (N / L) := mul_le_mul_of_nonneg_right this hNN
        _ = (4 / L) * (0.999 * N) := by ring
    have h4 : (4 / L) * (0.999 * N) ≤ (4 / L) * (WL + WR) :=
      mul_le_mul_of_nonneg_left hWsum_ge (by positivity)
    linarith
  let bOf : ℝ → ℝ → ℝ := fun v y =>
    if y ≤ c then unitShift L (uOf v - v) (b₀ y) else unitShift L (uOf v + v) (b₀ y)
  have hPhi1 : ∀ v : ℝ, ∑ y ∈ band, multR y * (bOf v y - y) = 0 := by
    intro v
    have hsplit : ∑ y ∈ band, multR y * (bOf v y - y) =
        D0 + WL * (uOf v - v) + WR * (uOf v + v) := by
      have hL_sum : ∑ y ∈ HL, multR y * (bOf v y - y) =
          (∑ y ∈ HL, multR y * (b₀ y - y)) + WL * (uOf v - v) := by
        have h1 : ∀ y ∈ HL, multR y * (bOf v y - y) =
            multR y * (b₀ y - y) + (multR y * θ y) * (uOf v - v) := by
          intro y hy
          have hyc : y ≤ c := (Finset.mem_filter.mp hy).2
          simp only [bOf, hyc, ite_true, unitShift, θ]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hR_sum : ∑ y ∈ HR, multR y * (bOf v y - y) =
          (∑ y ∈ HR, multR y * (b₀ y - y)) + WR * (uOf v + v) := by
        have h1 : ∀ y ∈ HR, multR y * (bOf v y - y) =
            multR y * (b₀ y - y) + (multR y * θ y) * (uOf v + v) := by
          intro y hy
          have hyc : ¬ y ≤ c := not_le.mpr (Finset.mem_filter.mp hy).2
          simp only [bOf, hyc, ite_false, unitShift, θ]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hH_union, Finset.sum_union hH_disj, hL_sum, hR_sum]
      have hD0' : D0 = (∑ y ∈ HL, multR y * (b₀ y - y)) + ∑ y ∈ HR, multR y * (b₀ y - y) := by
        dsimp only [D0]; rw [hH_union, Finset.sum_union hH_disj]
      linarith
    rw [hsplit]
    dsimp only [uOf]
    field_simp [hWsum_pos.ne']
    ring
  let Phi2 : ℝ → ℝ := fun v =>
    (∑ y ∈ band, multR y * ((bOf v y - c) ^ 2 - (y - c) ^ 2)) / (2 : ℝ) ^ j
  have hPhi2_cont : Continuous Phi2 := by
    have hu_cont : Continuous uOf := by
      dsimp only [uOf]; fun_prop
    have hb_cont : ∀ y : ℝ, Continuous (fun v => bOf v y) := by
      intro y
      by_cases hyc : y ≤ c
      · simp only [bOf, hyc, ite_true, unitShift]
        fun_prop
      · simp only [bOf, hyc, ite_false, unitShift]
        fun_prop
    dsimp only [Phi2]
    refine Continuous.div_const ?_ _
    have hcsum : ∀ S : Finset ℝ, Continuous (fun v => ∑ y ∈ S, multR y * ((bOf v y - c) ^ 2 - (y - c) ^ 2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (((hb_cont a).sub continuous_const).pow 2 |>.sub continuous_const)).add ih
    exact hcsum band
  have hPhi2_approx : ∀ v : ℝ, |v| ≤ 7 / L →
      |Phi2 v - 2 * v * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j))| ≤
        2 * (3.5 / L) * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) + 0.19 * (N / L) := by
    intro v hv
    have hu : |uOf v| ≤ 4 / L := huOf_bound v hv
    set A := ∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)
    set B := ∑ y ∈ band, multR y * ((y - c) / (2 : ℝ) ^ j)
    have hsplit : Phi2 v - 2 * v * A =
        (∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y))) +
        2 * uOf v * B +
        (∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
          ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1)))) +
        (∑ y ∈ band, multR y * ((bOf v y - y) ^ 2 / (2 : ℝ) ^ j)) := by
      have hterm : ∀ y ∈ band,
          multR y * ((bOf v y - c) ^ 2 - (y - c) ^ 2) / (2 : ℝ) ^ j -
            2 * v * (multR y * (|y - c| / (2 : ℝ) ^ j)) =
          multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y)) +
          2 * uOf v * (multR y * ((y - c) / (2 : ℝ) ^ j)) +
          multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
            ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1))) +
          multR y * ((bOf v y - y) ^ 2 / (2 : ℝ) ^ j) := by
        intro y _
        by_cases hyc : y ≤ c
        · have habs : |y - c| = -(y - c) := abs_of_nonpos (sub_nonpos.mpr hyc)
          have hby : bOf v y - y = (b₀ y - y) + (uOf v - v) + (uOf v - v) * (θ y - 1) := by
            simp only [bOf, hyc, ite_true, unitShift, θ]; ring
          have hsq : (bOf v y - c) ^ 2 - (y - c) ^ 2 =
              2 * (y - c) * (bOf v y - y) + (bOf v y - y) ^ 2 := by ring
          simp only [hyc, ite_true]; rw [habs, hsq, hby]
          field_simp [hXpos.ne']; ring
        · have habs : |y - c| = y - c := abs_of_pos (sub_pos.mpr (lt_of_not_ge hyc))
          have hby : bOf v y - y = (b₀ y - y) + (uOf v + v) + (uOf v + v) * (θ y - 1) := by
            simp only [bOf, hyc, ite_false, unitShift, θ]; ring
          have hsq : (bOf v y - c) ^ 2 - (y - c) ^ 2 =
              2 * (y - c) * (bOf v y - y) + (bOf v y - y) ^ 2 := by ring
          simp only [hyc, ite_false]; rw [habs, hsq, hby]
          field_simp [hXpos.ne']; ring
      dsimp only [Phi2, A, B]
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    rw [hsplit]
    have hT1 : |∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y))| ≤
        2 * (3.5 / L) * A := by
      calc |∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y))|
          ≤ ∑ y ∈ band, |multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ band, 2 * (3.5 / L) * (multR y * (|y - c| / (2 : ℝ) ^ j)) := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            rw [abs_mul, abs_of_nonneg (multR_nonneg y), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_div, abs_of_pos hXpos]
            have h1 := (hb₀_prop y hy).2.2
            have hpos_m : 0 ≤ multR y := multR_nonneg y
            calc multR y * (2 * (|y - c| / (2 : ℝ) ^ j) * |b₀ y - y|)
                ≤ multR y * (2 * (|y - c| / (2 : ℝ) ^ j) * (3.5 / L)) := by
                  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (multR_nonneg y)
              _ = 2 * (3.5 / L) * (multR y * (|y - c| / (2 : ℝ) ^ j)) := by ring
        _ = 2 * (3.5 / L) * A := by rw [← Finset.mul_sum]
    have hT2 : |2 * uOf v * B| ≤ 0.16 * (N / L) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |uOf v| * |B| ≤ 2 * (4 / L) * (0.02 * N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hDiff (abs_nonneg _) (by positivity)
        _ = 0.16 * (N / L) := by ring
    have hT3 : |∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
          ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1)))| ≤ 0.01 * (N / L) := by
      calc |∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
              ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1)))|
          ≤ ∑ y ∈ band, |multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
              ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ band, if y ∈ C then multR y * (6 / L) else 0 := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            by_cases hyC : y ∈ C
            · simp only [hyC, ite_true]
              have hyf := (Finset.mem_filter.mp hy).2
              have hyc_le : |y - c| / (2 : ℝ) ^ j ≤ 1 / 4 := by
                rw [div_le_iff₀ hXpos, abs_le]; dsimp only [c]; constructor <;> linarith
              have hs_le : |if y ≤ c then uOf v - v else uOf v + v| ≤ 11 / L := by
                split_ifs
                · calc |uOf v - v| ≤ |uOf v| + |v| := abs_sub _ _
                    _ ≤ 4 / L + 7 / L := add_le_add hu hv
                    _ = 11 / L := by ring
                · calc |uOf v + v| ≤ |uOf v| + |v| := abs_add_le _ _
                    _ ≤ 4 / L + 7 / L := add_le_add hu hv
                    _ = 11 / L := by ring
              have hθ_le : |θ y - 1| ≤ 1 := by
                have hb := hθ_b y hy; rw [abs_le]; constructor <;> linarith
              rw [abs_mul, abs_of_nonneg (multR_nonneg y), abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos hXpos]
              apply mul_le_mul_of_nonneg_left _ (multR_nonneg y)
              calc 2 * (|y - c| / (2 : ℝ) ^ j) * (|if y ≤ c then uOf v - v else uOf v + v| * |θ y - 1|)
                  ≤ 2 * (1 / 4) * ((11 / L) * 1) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hyc_le (by norm_num))
                      (mul_le_mul hs_le hθ_le (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
                _ ≤ 6 / L := by
                    have heq : 2 * (1 / 4 : ℝ) * (11 / L * 1) = 5.5 / L := by ring
                    rw [heq]
                    exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
            · simp only [hyC, ite_false]
              have hnc : ¬ inCollar L y := fun hc => hyC (Finset.mem_filter.mpr ⟨hy, hc⟩)
              rw [hθ_one y hy hnc]; simp
        _ = mass C * (6 / L) := by
            rw [← Finset.sum_filter]
            have hCeq : band.filter (fun y => y ∈ C) = C := by
              ext y; simp only [C, Finset.mem_filter]; tauto
            rw [hCeq, ← Finset.sum_mul]; rfl
        _ ≤ ((1 / 10000 : ℝ) * N) * (6 / L) := mul_le_mul_of_nonneg_right hCmass (by positivity)
        _ ≤ 0.01 * (N / L) := by
            have heq : (1 / 10000 : ℝ) * N * (6 / L) = 0.0006 * (N / L) := by ring
            rw [heq]
            have hNL : 0 ≤ N / L := by positivity
            linarith only [hNL]
    have hT4 : |∑ y ∈ band, multR y * ((bOf v y - y) ^ 2 / (2 : ℝ) ^ j)| ≤ 0.01 * (N / L) := by
      have hterm : ∀ y ∈ band, |bOf v y - y| ≤ 16 / L := by
        intro y hy
        have hs : |if y ≤ c then uOf v - v else uOf v + v| ≤ 11 / L := by
          split_ifs
          · calc |uOf v - v| ≤ |uOf v| + |v| := abs_sub _ _
              _ ≤ 4 / L + 7 / L := add_le_add hu hv
              _ = 11 / L := by ring
          · calc |uOf v + v| ≤ |uOf v| + |v| := abs_add_le _ _
              _ ≤ 4 / L + 7 / L := add_le_add hu hv
              _ = 11 / L := by ring
        have hd1 : |bOf v y - b₀ y| ≤ 11 / L := by
          by_cases hyc : y ≤ c
          · simp only [bOf, hyc, ite_true]
            exact (unitShift_dist_le hL100 (hb₀_prop y hy).1).trans (by simpa [hyc] using hs)
          · simp only [bOf, hyc, ite_false]
            exact (unitShift_dist_le hL100 (hb₀_prop y hy).1).trans (by simpa [hyc] using hs)
        calc |bOf v y - y| = |(bOf v y - b₀ y) + (b₀ y - y)| := by ring_nf
          _ ≤ |bOf v y - b₀ y| + |b₀ y - y| := abs_add_le _ _
          _ ≤ 11 / L + 3.5 / L := add_le_add hd1 (hb₀_prop y hy).2.2
          _ ≤ 16 / L := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
      rw [abs_of_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg (multR_nonneg y) (div_nonneg (sq_nonneg _) hXpos.le)))]
      calc ∑ y ∈ band, multR y * ((bOf v y - y) ^ 2 / (2 : ℝ) ^ j)
          ≤ ∑ y ∈ band, multR y * ((16 / L) ^ 2 / (2 : ℝ) ^ j) := by
            refine Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by
                rw [← sq_abs (bOf v y - y)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hterm y hy) 2) hXpos.le) (multR_nonneg y))
        _ = N * ((16 / L) ^ 2 / (2 : ℝ) ^ j) := by rw [← Finset.sum_mul]; rfl
        _ ≤ 0.01 * (N / L) := by
            have h1 : (16 / L) ^ 2 / (2 : ℝ) ^ j = (256 / (L * (2 : ℝ) ^ j)) * (1 / L) := by ring
            rw [h1]
            have h2 : 256 / (L * (2 : ℝ) ^ j) ≤ 0.01 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith only [hL100, hXge]
            calc N * ((256 / (L * (2 : ℝ) ^ j)) * (1 / L))
                = (256 / (L * (2 : ℝ) ^ j)) * (N / L) := by ring
              _ ≤ 0.01 * (N / L) := mul_le_mul_of_nonneg_right h2 (by positivity)
    set s1 := ∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) * (b₀ y - y))
    set s2 := 2 * uOf v * B
    set s3 := ∑ y ∈ band, multR y * (2 * ((y - c) / (2 : ℝ) ^ j) *
      ((if y ≤ c then uOf v - v else uOf v + v) * (θ y - 1)))
    set s4 := ∑ y ∈ band, multR y * ((bOf v y - y) ^ 2 / (2 : ℝ) ^ j)
    have htri : |s1 + s2 + s3 + s4| ≤ |s1| + |s2| + |s3| + |s4| := by
      have h1 := abs_add_le (s1 + s2 + s3) s4
      have h2 := abs_add_le (s1 + s2) s3
      have h3 := abs_add_le s1 s2
      linarith
    have hNL : 0 ≤ N / L := by positivity
    linarith only [htri, hT1, hT2, hT3, hT4, hNL]
  have hPhi2_neg : Phi2 (-(7 / L)) ≤ 0 := by
    have h := (abs_le.mp (hPhi2_approx (-(7 / L)) (by rw [abs_neg, abs_of_pos (by positivity)]))).2
    have hA := hAbs
    have : 0 ≤ N / L := by positivity
    have hA_mul : 0.42 * (N / L) ≤ 7 * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) / L := by
      rw [le_div_iff₀ hLpos]
      have : 0.42 * (N / L) * L = 0.42 * N := by field_simp [hLpos.ne']
      linarith
    have hrew : 2 * -(7 / L) * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) +
        2 * (3.5 / L) * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) =
        -(7 * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) / L) := by ring
    linarith only [h, hA_mul, hrew, this]
  have hPhi2_pos : 0 ≤ Phi2 (7 / L) := by
    have h := (abs_le.mp (hPhi2_approx (7 / L) (by rw [abs_of_pos (by positivity)]))).1
    have hA := hAbs
    have : 0 ≤ N / L := by positivity
    have hA_mul : 0.42 * (N / L) ≤ 7 * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) / L := by
      rw [le_div_iff₀ hLpos]
      have : 0.42 * (N / L) * L = 0.42 * N := by field_simp [hLpos.ne']
      linarith
    have hrew : 2 * (7 / L) * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) -
        2 * (3.5 / L) * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) =
        7 * (∑ y ∈ band, multR y * (|y - c| / (2 : ℝ) ^ j)) / L := by ring
    linarith only [h, hA_mul, hrew, this]
  have hivt := intermediate_value_Icc (by linarith [show (0 : ℝ) < 7 / L by positivity] : -(7 / L) ≤ 7 / L)
    hPhi2_cont.continuousOn
  have h0mem : (0 : ℝ) ∈ Set.Icc (Phi2 (-(7 / L))) (Phi2 (7 / L)) := ⟨hPhi2_neg, hPhi2_pos⟩
  obtain ⟨v, hvIcc, hv0⟩ := hivt h0mem
  have hv_abs : |v| ≤ 7 / L := abs_le.mpr hvIcc
  have hu_abs : |uOf v| ≤ 4 / L := huOf_bound v hv_abs
  have hs_m : |uOf v - v| ≤ 12 / L := by
    calc |uOf v - v| ≤ |uOf v| + |v| := abs_sub _ _
      _ ≤ 4 / L + 7 / L := add_le_add hu_abs hv_abs
      _ ≤ 12 / L := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  have hs_p : |uOf v + v| ≤ 12 / L := by
    calc |uOf v + v| ≤ |uOf v| + |v| := abs_add_le _ _
      _ ≤ 4 / L + 7 / L := add_le_add hu_abs hv_abs
      _ ≤ 12 / L := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  have hc_nat : c = ((3 * 2 ^ (j - 2) : ℕ) : ℝ) := by
    dsimp only [c]
    have h2 : (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ (j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [h2]; push_cast; ring
  refine ⟨uOf v, v, hu_abs.trans (div_le_div_of_nonneg_right (by norm_num) hLpos.le), hv_abs, ?_, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hlt
    have hy1b : y₁ ∈ band := Finset.mem_coe.mp hy₁
    have hy2b : y₂ ∈ band := Finset.mem_coe.mp hy₂
    have hb1 := hb₀_prop y₁ hy1b; have hb2 := hb₀_prop y₂ hy2b
    have hmono12 : b₀ y₁ < b₀ y₂ := hb₀_mono hy₁ hy₂ hlt
    by_cases h1 : y₁ ≤ c <;> by_cases h2 : y₂ ≤ c
    · simp only [h1, h2, ite_true]
      exact unitShift_strictMonoOn hL100 hs_m hb1.1 hb2.1 hmono12
    · simp only [h1, h2, ite_true, ite_false]
      have hle : unitShift L (uOf v - v) (b₀ y₁) ≤ c := by
        have hceil := unitShift_ceil hL100 hs_m hb1.1
        rw [hb1.2.1] at hceil
        have h1' : ⌈y₁⌉₊ ≤ 3 * 2 ^ (j - 2) := Nat.ceil_le.mpr (by rwa [← hc_nat])
        have h2' := (unitShift_mem_Ioc hL100 hs_m hb1.1).2
        rw [hb1.2.1] at h2'
        rw [hc_nat]
        exact h2'.trans (by exact_mod_cast h1')
      have hgt : c < unitShift L (uOf v + v) (b₀ y₂) := by
        have h2' : 3 * 2 ^ (j - 2) < ⌈y₂⌉₊ := Nat.lt_ceil.mpr (by rw [← hc_nat]; exact lt_of_not_ge h2)
        have h3' := (unitShift_mem_Ioc hL100 hs_p hb2.1).1
        rw [hb2.2.1] at h3'
        have h4' : ((3 * 2 ^ (j - 2) : ℕ) : ℝ) ≤ (⌈y₂⌉₊ : ℝ) - 1 := by
          have : 3 * 2 ^ (j - 2) + 1 ≤ ⌈y₂⌉₊ := h2'
          have : ((3 * 2 ^ (j - 2) : ℕ) : ℝ) + 1 ≤ (⌈y₂⌉₊ : ℝ) := by exact_mod_cast this
          linarith
        rw [hc_nat]
        linarith
      linarith
    · linarith
    · simp only [h1, h2, ite_false]
      exact unitShift_strictMonoOn hL100 hs_p hb1.1 hb2.1 hmono12
  · intro y hy
    have hb := hb₀_prop y hy
    by_cases hyc : y ≤ c
    · simp only [hyc, ite_true]
      refine ⟨unitShift_pos hL100 hs_m hb.1, (unitShift_ceil hL100 hs_m hb.1).trans hb.2.1, ?_⟩
      calc |unitShift L (uOf v - v) (b₀ y) - y|
          = |(unitShift L (uOf v - v) (b₀ y) - b₀ y) + (b₀ y - y)| := by ring_nf
        _ ≤ |unitShift L (uOf v - v) (b₀ y) - b₀ y| + |b₀ y - y| := abs_add_le _ _
        _ ≤ |uOf v - v| + 3.5 / L := add_le_add (unitShift_dist_le hL100 hb.1) hb.2.2
        _ ≤ 12 / L + 3.5 / L := add_le_add hs_m le_rfl
        _ ≤ 16 / L := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    · simp only [hyc, ite_false]
      refine ⟨unitShift_pos hL100 hs_p hb.1, (unitShift_ceil hL100 hs_p hb.1).trans hb.2.1, ?_⟩
      calc |unitShift L (uOf v + v) (b₀ y) - y|
          = |(unitShift L (uOf v + v) (b₀ y) - b₀ y) + (b₀ y - y)| := by ring_nf
        _ ≤ |unitShift L (uOf v + v) (b₀ y) - b₀ y| + |b₀ y - y| := abs_add_le _ _
        _ ≤ |uOf v + v| + 3.5 / L := add_le_add (unitShift_dist_le hL100 hb.1) hb.2.2
        _ ≤ 12 / L + 3.5 / L := add_le_add hs_p le_rfl
        _ ≤ 16 / L := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  · intro r hr
    have h1 := hPhi1 v
    have h2 : ∑ y ∈ band, multR y * ((bOf v y - c) ^ 2 - (y - c) ^ 2) = 0 := by
      dsimp only [Phi2] at hv0
      exact (div_eq_zero_iff.mp hv0).resolve_right hXpos.ne'
    have hr12 : r = 1 ∨ r = 2 := by
      have := Finset.mem_Icc.mp hr; omega
    rcases hr12 with rfl | rfl
    · simp only [pow_one]
      have : ∑ y ∈ band, multR y * bOf v y - ∑ y ∈ band, multR y * y = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [mul_sub] using h1
      linarith
    · change (∑ y ∈ band, multR y * (bOf v y) ^ 2) = ∑ y ∈ band, multR y * y ^ 2
      have hdiff2 : ∑ y ∈ band, multR y * (bOf v y) ^ 2 - ∑ y ∈ band, multR y * y ^ 2 =
          (∑ y ∈ band, multR y * ((bOf v y - c) ^ 2 - (y - c) ^ 2)) +
          2 * c * (∑ y ∈ band, multR y * (bOf v y - y)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [h1, h2] at hdiff2
      linarith only [hdiff2]

end
end Wg04Proof
