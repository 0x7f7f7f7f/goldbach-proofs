import Mathlib
import Conjectures.EdgePublic.TothSoftPinsAndCompleteExposure
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset

/-! ## Section 1: Lattice `ℤ^d` and Periodic Torus `(ZMod L)^d` Geometry -/

abbrev Lat (d : ℕ) := Fin d → ℤ
abbrev LatEdge (d : ℕ) := Lat d × Fin d
abbrev Tor (d L : ℕ) := Fin d → ZMod L
abbrev TorEdge (d L : ℕ) := Tor d L × Fin d

def latTip {d : ℕ} (e : LatEdge d) : Lat d :=
  Function.update e.1 e.2 (e.1 e.2 + 1)

def torTip {d L : ℕ} (e : TorEdge d L) : Tor d L :=
  Function.update e.1 e.2 (e.1 e.2 + 1)

def red {d : ℕ} (L : ℕ) (x : Lat d) : Tor d L :=
  fun j => (x j : ZMod L)

def emb {d L : ℕ} [NeZero L] (v : Tor d L) : Lat d :=
  fun j => (v j).valMinAbs

def deltaZ {L : ℕ} (u v : ZMod L) : ℕ :=
  ((u.val : ℤ) - (v.val : ℤ)).natAbs

def rho {d : ℕ} (x y : Lat d) : ℝ :=
  ‖fun j => (x j : ℝ) - (y j : ℝ)‖

def rhoT {d L : ℕ} (x y : Tor d L) : ℝ :=
  ‖fun j => (min (deltaZ (x j) (y j)) (L - deltaZ (x j) (y j)) : ℝ)‖

def TorSparse {d L : ℕ} (M : ℝ) (F : Finset (Tor d L)) : Prop :=
  ∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
    ((F.filter (fun w => rhoT w z ≤ r)).card : ℝ) ≤ M * (1 + r) ^ ((1 : ℝ) / 100)

lemma torTip_ne {d L : ℕ} (hL : 2 ≤ L) (e : TorEdge d L) : e.1 ≠ torTip e := by
  intro h
  have h1 := congr_fun h e.2
  simp only [torTip, Function.update_self] at h1
  have h0 : (1 : ZMod L) = 0 := by
    have := sub_eq_zero.mpr h1.symm
    simpa using this
  have hne : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero
  exact hne h0

lemma red_emb {d L : ℕ} [NeZero L] (v : Tor d L) : red L (emb v) = v := by
  funext j
  exact ZMod.coe_valMinAbs (v j)

lemma emb_injective {d L : ℕ} [NeZero L] : Function.Injective (emb (d := d) (L := L)) :=
  Function.LeftInverse.injective (red_emb (d := d) (L := L))

lemma emb_abs_le {d L : ℕ} [NeZero L] (v : Tor d L) (j : Fin d) :
    (emb v j).natAbs ≤ L / 2 :=
  ZMod.natAbs_valMinAbs_le (v j)

lemma emb_red_of_natAbs_lt {d L : ℕ} [NeZero L] {x : Lat d}
    (hx : ∀ j, (x j).natAbs < L / 2) : emb (red L x) = x := by
  funext j
  unfold emb red
  have hL : 0 < L := NeZero.pos L
  have hlt : 2 * (x j).natAbs < L := by
    have := hx j; omega
  have hmod : ((x j : ZMod L).valMinAbs : ZMod L) = (x j : ZMod L) := ZMod.coe_valMinAbs _
  have hdvd : (L : ℤ) ∣ ((x j : ZMod L).valMinAbs - x j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hmod]
  have habs1 : ((x j : ZMod L).valMinAbs).natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le _
  have hdiff : ((x j : ZMod L).valMinAbs - x j).natAbs < L := by
    have h1 : |((x j : ZMod L).valMinAbs - x j)| ≤
        |(x j : ZMod L).valMinAbs| + |x j| := abs_sub _ _
    have h2 : (|(x j : ZMod L).valMinAbs| : ℤ) = ((x j : ZMod L).valMinAbs).natAbs :=
      Int.abs_eq_natAbs _
    have h3 : |x j| = (x j).natAbs := Int.abs_eq_natAbs _
    have h4 : |((x j : ZMod L).valMinAbs - x j)| = ((x j : ZMod L).valMinAbs - x j).natAbs :=
      Int.abs_eq_natAbs _
    omega
  have hzero : (x j : ZMod L).valMinAbs - x j = 0 := by
    rcases hdvd with ⟨k, hk⟩
    by_contra hne
    have hk0 : k ≠ 0 := by
      intro hk0; apply hne; rw [hk, hk0, mul_zero]
    have hge : L ≤ ((x j : ZMod L).valMinAbs - x j).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      exact Nat.le_mul_of_pos_right L hk1
    omega
  omega

lemma rho_nonneg {d : ℕ} (x y : Lat d) : 0 ≤ rho x y := norm_nonneg _

lemma rho_self {d : ℕ} (x : Lat d) : rho x x = 0 := by
  unfold rho; simp [Pi.zero_def]

lemma rho_symm {d : ℕ} (x y : Lat d) : rho x y = rho y x := by
  unfold rho
  rw [← norm_neg]
  congr 1; funext j; simp

lemma rho_triangle {d : ℕ} (x y z : Lat d) : rho x z ≤ rho x y + rho y z := by
  unfold rho
  have : (fun j => (x j : ℝ) - (z j : ℝ)) =
      (fun j => (x j : ℝ) - (y j : ℝ)) + (fun j => (y j : ℝ) - (z j : ℝ)) := by
    funext j; simp
  rw [this]
  exact norm_add_le _ _

lemma coord_abs_le_rho {d : ℕ} (x y : Lat d) (j : Fin d) :
    |(x j : ℝ) - (y j : ℝ)| ≤ rho x y := by
  simpa [rho, Real.norm_eq_abs] using norm_le_pi_norm (fun i => (x i : ℝ) - (y i : ℝ)) j

lemma coord_natAbs_le_rho {d : ℕ} (x y : Lat d) (j : Fin d) :
    ((x j - y j).natAbs : ℝ) ≤ rho x y := by
  have h := coord_abs_le_rho x y j
  have hcast : ((x j - y j).natAbs : ℝ) = |(x j : ℝ) - (y j : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
  linarith

lemma rho_le_iff {d : ℕ} {x y : Lat d} {r : ℝ} (hr : 0 ≤ r) :
    rho x y ≤ r ↔ ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ r := by
  rw [rho, pi_norm_le_iff_of_nonneg hr]
  simp [Real.norm_eq_abs]

lemma deltaZ_symm {L : ℕ} (u v : ZMod L) : deltaZ u v = deltaZ v u := by
  unfold deltaZ
  rw [← Int.natAbs_neg, neg_sub]

lemma deltaZ_self {L : ℕ} (u : ZMod L) : deltaZ u u = 0 := by
  simp [deltaZ]

lemma deltaZ_lt {L : ℕ} [NeZero L] (u v : ZMod L) : deltaZ u v < L := by
  unfold deltaZ
  have hu := u.val_lt
  have hv := v.val_lt
  omega

lemma min_deltaZ_triangle {L : ℕ} [NeZero L] (u v w : ZMod L) :
    min (deltaZ u w) (L - deltaZ u w) ≤
      min (deltaZ u v) (L - deltaZ u v) + min (deltaZ v w) (L - deltaZ v w) := by
  have huv := deltaZ_lt u v
  have hvw := deltaZ_lt v w
  have huw := deltaZ_lt u w
  unfold deltaZ at *
  have hu := u.val_lt
  have hv := v.val_lt
  have hw := w.val_lt
  omega

lemma rhoT_nonneg {d L : ℕ} (x y : Tor d L) : 0 ≤ rhoT x y := norm_nonneg _

lemma rhoT_self {d L : ℕ} (x : Tor d L) : rhoT x x = 0 := by
  unfold rhoT; simp [deltaZ_self, Pi.zero_def]

lemma rhoT_symm {d L : ℕ} (x y : Tor d L) : rhoT x y = rhoT y x := by
  unfold rhoT
  congr 1; funext j; rw [deltaZ_symm]

lemma rhoT_triangle {d L : ℕ} [NeZero L] (x y z : Tor d L) :
    rhoT x z ≤ rhoT x y + rhoT y z := by
  unfold rhoT
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro j
  have hcast_eq : ∀ u v : ZMod L,
      ‖(min (deltaZ u v) (L - deltaZ u v) : ℝ)‖ =
      ((min (deltaZ u v) (L - deltaZ u v) : ℕ) : ℝ) := fun u v => by
    have hlt := deltaZ_lt u v
    have hnn : 0 ≤ min (deltaZ u v : ℝ) ((L : ℝ) - (deltaZ u v : ℝ)) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
    rw [Real.norm_of_nonneg hnn, Nat.cast_min, Nat.cast_sub hlt.le]
  have h1 := norm_le_pi_norm (fun i => (min (deltaZ (x i) (y i)) (L - deltaZ (x i) (y i)) : ℝ)) j
  have h2 := norm_le_pi_norm (fun i => (min (deltaZ (y i) (z i)) (L - deltaZ (y i) (z i)) : ℝ)) j
  rw [hcast_eq (x j) (z j)]
  rw [hcast_eq (x j) (y j)] at h1
  rw [hcast_eq (y j) (z j)] at h2
  have htri : ((min (deltaZ (x j) (z j)) (L - deltaZ (x j) (z j)) : ℕ) : ℝ) ≤
      ((min (deltaZ (x j) (y j)) (L - deltaZ (x j) (y j)) : ℕ) : ℝ) +
      ((min (deltaZ (y j) (z j)) (L - deltaZ (y j) (z j)) : ℕ) : ℝ) := by
    exact_mod_cast min_deltaZ_triangle (x j) (y j) (z j)
  linarith

lemma min_deltaZ_intCast_eq {L : ℕ} [NeZero L] (a b : ℤ) (h : (a - b).natAbs < L) :
    min (deltaZ (a : ZMod L) (b : ZMod L)) (L - deltaZ (a : ZMod L) (b : ZMod L)) =
      min (a - b).natAbs (L - (a - b).natAbs) := by
  have hL : 0 < L := NeZero.pos L
  have hcong : (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ)) ≡ a - b [ZMOD (L : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases Int.modEq_iff_dvd.mp hcong with ⟨k, hk⟩
  have ha := (a : ZMod L).val_lt
  have hb := (b : ZMod L).val_lt
  have hcase : k = -1 ∨ k = 0 ∨ k = 1 := by
    by_contra hnot
    push Not at hnot
    have hk2 : 2 ≤ k.natAbs := by omega
    have hbig : 2 * L ≤ (a - b - (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ))).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
    omega
  unfold deltaZ
  rcases hcase with rfl | rfl | rfl <;> omega

lemma min_deltaZ_intCast_le {L : ℕ} [NeZero L] (a b : ℤ) :
    min (deltaZ (a : ZMod L) (b : ZMod L)) (L - deltaZ (a : ZMod L) (b : ZMod L)) ≤
      (a - b).natAbs := by
  have hL : 0 < L := NeZero.pos L
  have hmod : (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ)) % (L : ℤ) = (a - b) % (L : ℤ) := by
    rw [← Int.ModEq, Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  -- Divide `a - b` by `L` with remainder `r ∈ [0, L)`:
  set r : ℤ := (a - b) % (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hval : (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ)) = r ∨
      (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ)) = r - L := by
    have ha := (a : ZMod L).val_lt
    have hb := (b : ZMod L).val_lt
    have hdvd : (L : ℤ) ∣ (((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ) - r) :=
      Int.modEq_iff_dvd.mp (by rw [Int.ModEq, hmod, Int.emod_emod])
    rcases hdvd with ⟨k, hk⟩
    have : k = 0 ∨ k = -1 := by
      by_contra hnot; push Not at hnot
      have hk1 : 1 ≤ k ∨ k ≤ -2 := by omega
      rcases hk1 with hk1 | hk2
      · nlinarith
      · nlinarith
    rcases this with rfl | rfl <;> omega
  have hmin_r : min r.natAbs (L - r.natAbs) ≤ (a - b).natAbs := by
    have hq := Int.mul_ediv_add_emod (a - b) (L : ℤ)
    set q := (a - b) / (L : ℤ)
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero, zero_add] at hq
      have hr_eq : r = a - b := hq
      rw [hr_eq]; exact Nat.min_le_left _ _
    · by_cases hq1 : q = -1
      · rw [hq1] at hq
        have : (a - b).natAbs = L - r.natAbs := by omega
        rw [this]; exact Nat.min_le_right _ _
      · have hqabs : 1 ≤ q ∨ q ≤ -2 := by omega
        have hbig : L ≤ (a - b).natAbs := by
          have habs : (L : ℤ) ≤ |a - b| := by
            rcases hqabs with h1 | h2
            · have : (L : ℤ) ≤ a - b := by nlinarith
              exact le_trans this (le_abs_self _)
            · have : a - b ≤ -(L : ℤ) := by nlinarith
              exact le_trans (by linarith) (neg_le_abs _)
          have hcast : |a - b| = ((a - b).natAbs : ℤ) := Int.abs_eq_natAbs _
          omega
        exact le_trans (Nat.min_le_left _ _) (by omega)
  unfold deltaZ
  rcases hval with h1 | h2
  · rw [h1]; exact hmin_r
  · have h1 : (r - (L : ℤ)).natAbs = L - r.natAbs := by omega
    rw [h2, h1, Nat.sub_sub_self (by omega), min_comm]
    exact hmin_r

lemma rhoT_red_le_rho {d L : ℕ} [NeZero L] (x y : Lat d) :
    rhoT (red L x) (red L y) ≤ rho x y := by
  unfold rhoT
  rw [pi_norm_le_iff_of_nonneg (rho_nonneg x y)]
  intro j
  have hlt := deltaZ_lt (red L x j) (red L y j)
  have hnn : 0 ≤ min (deltaZ (red L x j) (red L y j) : ℝ) ((L : ℝ) - (deltaZ (red L x j) (red L y j) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
  have hcast : ‖(min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℝ)‖ =
      ((min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℕ) : ℝ) := by
    rw [Real.norm_of_nonneg hnn, Nat.cast_min, Nat.cast_sub hlt.le]
  rw [hcast]
  exact le_trans (by exact_mod_cast min_deltaZ_intCast_le (L := L) (x j) (y j))
    (coord_natAbs_le_rho x y j)

lemma rhoT_red_eq_rho_of_two_mul_lt {d L : ℕ} [NeZero L] {x y : Lat d}
    (hxy : 2 * rho x y < (L : ℝ)) :
    rhoT (red L x) (red L y) = rho x y := by
  refine le_antisymm (rhoT_red_le_rho x y) ?_
  rw [rho_le_iff (rhoT_nonneg _ _)]
  intro j
  have hj_nat : ((x j - y j).natAbs : ℝ) ≤ rho x y := coord_natAbs_le_rho x y j
  have hlt : 2 * (x j - y j).natAbs < L := by
    have : (2 * ((x j - y j).natAbs : ℝ)) < (L : ℝ) := by linarith
    exact_mod_cast this
  have heq := min_deltaZ_intCast_eq (L := L) (x j) (y j) (by omega)
  have hmin : min (x j - y j).natAbs (L - (x j - y j).natAbs) = (x j - y j).natAbs :=
    min_eq_left (by omega)
  have hcoord : ‖(min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℝ)‖ ≤
      rhoT (red L x) (red L y) :=
    norm_le_pi_norm (fun i =>
      (min (deltaZ (red L x i) (red L y i)) (L - deltaZ (red L x i) (red L y i)) : ℝ)) j
  have hlt' := deltaZ_lt (red L x j) (red L y j)
  have hnn : 0 ≤ min (deltaZ (red L x j) (red L y j) : ℝ) ((L : ℝ) - (deltaZ (red L x j) (red L y j) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt'.le))
  have hcast_n : ‖(min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℝ)‖ =
      ((min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℕ) : ℝ) := by
    rw [Real.norm_of_nonneg hnn, Nat.cast_min, Nat.cast_sub hlt'.le]
  rw [hcast_n] at hcoord
  have hred_eq : min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) =
      (x j - y j).natAbs := by
    unfold red; rw [heq, hmin]
  rw [hred_eq] at hcoord
  have hcast : ((x j - y j).natAbs : ℝ) = |(x j : ℝ) - (y j : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
  linarith

lemma red_inj_on_ball {d L : ℕ} [NeZero L] {z x y : Lat d} {r : ℝ}
    (hr : 2 * r < (L : ℝ)) (hx : rho x z ≤ r) (hy : rho y z ≤ r)
    (heq : red L x = red L y) : x = y := by
  funext j
  have hxy : rho x y ≤ 2 * r := by
    calc rho x y ≤ rho x z + rho z y := rho_triangle x z y
      _ = rho x z + rho y z := by rw [rho_symm z y]
      _ ≤ 2 * r := by linarith
  have hnat : ((x j - y j).natAbs : ℝ) < (L : ℝ) :=
    lt_of_le_of_lt (coord_natAbs_le_rho x y j) (lt_of_le_of_lt hxy hr)
  have hlt : (x j - y j).natAbs < L := by exact_mod_cast hnat
  have hdvd : (L : ℤ) ∣ (x j - y j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congr_fun heq j
    unfold red at h1
    simp [h1]
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by intro hk0; apply hne; rw [hk0, mul_zero] at hk; omega
  have hge : L ≤ (x j - y j).natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right L (Int.natAbs_pos.mpr hk0)
  omega

lemma rho_le_two_mul_rhoT_of_lift {d L : ℕ} [NeZero L] (hL : 12 ≤ L) {z x y : Lat d}
    (hx : rho x z ≤ ((L / 4 : ℕ) : ℝ) + 1) (hy : rho y z ≤ ((L / 4 : ℕ) : ℝ) + 1) :
    rho x y ≤ 2 * rhoT (red L x) (red L y) := by
  rw [rho_le_iff (mul_nonneg zero_le_two (rhoT_nonneg _ _))]
  intro j
  have hxy_r : rho x y ≤ 2 * (((L / 4 : ℕ) : ℝ) + 1) := by
    have := rho_triangle x z y
    rw [rho_symm z y] at this
    linarith
  have hnat_r : ((x j - y j).natAbs : ℝ) ≤ 2 * (((L / 4 : ℕ) : ℝ) + 1) :=
    (coord_natAbs_le_rho x y j).trans hxy_r
  have hnat : (x j - y j).natAbs ≤ 2 * (L / 4) + 2 := by
    exact_mod_cast (show ((x j - y j).natAbs : ℝ) ≤ ((2 * (L / 4) + 2 : ℕ) : ℝ) by
      push_cast; linarith)
  have hlt : (x j - y j).natAbs < L := by omega
  have heq := min_deltaZ_intCast_eq (L := L) (x j) (y j) hlt
  have hle2 : (x j - y j).natAbs ≤ 2 * min (x j - y j).natAbs (L - (x j - y j).natAbs) := by
    omega
  have hcoord : ‖(min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℝ)‖ ≤
      rhoT (red L x) (red L y) :=
    norm_le_pi_norm (fun i =>
      (min (deltaZ (red L x i) (red L y i)) (L - deltaZ (red L x i) (red L y i)) : ℝ)) j
  have hlt' := deltaZ_lt (red L x j) (red L y j)
  have hnn : 0 ≤ min (deltaZ (red L x j) (red L y j) : ℝ) ((L : ℝ) - (deltaZ (red L x j) (red L y j) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt'.le))
  have hcast_n : ‖(min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℝ)‖ =
      ((min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) : ℕ) : ℝ) := by
    rw [Real.norm_of_nonneg hnn, Nat.cast_min, Nat.cast_sub hlt'.le]
  rw [hcast_n] at hcoord
  have hred_eq : min (deltaZ (red L x j) (red L y j)) (L - deltaZ (red L x j) (red L y j)) =
      min (x j - y j).natAbs (L - (x j - y j).natAbs) := by
    unfold red; exact heq
  rw [hred_eq] at hcoord
  have hcast : ((x j - y j).natAbs : ℝ) = |(x j : ℝ) - (y j : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
  have hle2_r : ((x j - y j).natAbs : ℝ) ≤
      2 * ((min (x j - y j).natAbs (L - (x j - y j).natAbs) : ℕ) : ℝ) := by
    exact_mod_cast hle2
  linarith

/-! ## Section 2: Layered Discrete Switch Network on `Tor d L` -/

section LayeredNetwork

variable (d L K : ℕ) [NeZero L]

def nV : ℕ := Fintype.card (Tor d L)
def nE : ℕ := Fintype.card (TorEdge d L)
def nS : ℕ := K * nE d L

lemma nV_pos : 0 < nV d L := Fintype.card_pos

lemma nE_pos (hd : 0 < d) : 0 < nE d L := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Fintype.card_pos

lemma nS_pos (hd : 0 < d) (hK : 0 < K) : 0 < nS d L K :=
  Nat.mul_pos hK (nE_pos d L hd)

def torEdgeEquiv : Fin (nE d L) ≃ TorEdge d L :=
  (Fintype.equivFin (TorEdge d L)).symm

def edgeAt (hd : 0 < d) (ℓ : Fin (nS d L K)) : TorEdge d L :=
  torEdgeEquiv d L ⟨ℓ.val % nE d L, Nat.mod_lt _ (nE_pos d L hd)⟩

abbrev VNet := (Fin (nS d L K + 1) × Tor d L) ⊕ Tor d L

def nVert : ℕ := Fintype.card (VNet d L K)

def vEquiv : VNet d L K ≃ Fin (nVert d L K) :=
  Fintype.equivFin (VNet d L K)

abbrev SwIdx := Fin (nS d L K) ⊕ Tor d L

def nSw : ℕ := nS d L K + nV d L

def swEquiv : SwIdx d L K ≃ Fin (nSw d L K) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (Tor d L))).trans finSumFinEquiv

abbrev Cfg := (Fin (nS d L K) → Bool) × (Tor d L → Bool)
abbrev Bits (m : ℕ) := Fin m → Bool

def cfgToBits (ω : Cfg d L K) : Bits (nSw d L K) :=
  fun j => match (swEquiv d L K).symm j with
    | Sum.inl ℓ => ω.1 ℓ
    | Sum.inr v => ω.2 v

def bitsToCfg (b : Bits (nSw d L K)) : Cfg d L K :=
  (fun ℓ => b (swEquiv d L K (Sum.inl ℓ)), fun v => b (swEquiv d L K (Sum.inr v)))

def cfgEquiv : Cfg d L K ≃ Bits (nSw d L K) where
  toFun := cfgToBits d L K
  invFun := bitsToCfg d L K
  left_inv ω := by
    ext <;> simp [cfgToBits, bitsToCfg]
  right_inv b := by
    funext j
    simp only [cfgToBits, bitsToCfg]
    cases h : (swEquiv d L K).symm j with
    | inl ℓ => simp [← h]
    | inr v => simp [← h]

def swA (hd : 0 < d) (j : Fin (nSw d L K)) : Fin (nVert d L K) :=
  vEquiv d L K <|
    match (swEquiv d L K).symm j with
    | Sum.inl ℓ => Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, (edgeAt d L K hd ℓ).1)
    | Sum.inr v => Sum.inl (Fin.last (nS d L K), v)

def swB (hd : 0 < d) (j : Fin (nSw d L K)) : Fin (nVert d L K) :=
  vEquiv d L K <|
    match (swEquiv d L K).symm j with
    | Sum.inl ℓ => Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, torTip (edgeAt d L K hd ℓ))
    | Sum.inr v => Sum.inr v

lemma swEndpoints_injective (hd : 0 < d) (hL : 2 ≤ L) :
    Function.Injective (fun z : Fin (nSw d L K) × Bool =>
      if z.2 then swB d L K hd z.1 else swA d L K hd z.1) := by
  rintro ⟨j1, b1⟩ ⟨j2, b2⟩ h
  have h' : (if b1 then (vEquiv d L K).symm (swB d L K hd j1)
      else (vEquiv d L K).symm (swA d L K hd j1)) =
      (if b2 then (vEquiv d L K).symm (swB d L K hd j2)
      else (vEquiv d L K).symm (swA d L K hd j2)) := by
    cases b1 <;> cases b2 <;> simpa using congr_arg (vEquiv d L K).symm h
  simp only [swA, swB, Equiv.symm_apply_apply] at h'
  cases h1 : (swEquiv d L K).symm j1 with
  | inl ℓ1 =>
    cases h2 : (swEquiv d L K).symm j2 with
    | inl ℓ2 =>
      rw [h1, h2] at h'
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h'
        have hℓ : ℓ1 = ℓ2 := Fin.ext h'.1
        have hj : j1 = j2 := (swEquiv d L K).symm.injective (by rw [h1, h2, hℓ])
        simp [hj]
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h'
        have hℓ : ℓ1 = ℓ2 := Fin.ext h'.1
        rw [hℓ] at h'
        exact absurd h'.2 (torTip_ne hL (edgeAt d L K hd ℓ2))
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h'
        have hℓ : ℓ1 = ℓ2 := Fin.ext h'.1
        rw [hℓ] at h'
        exact absurd h'.2.symm (torTip_ne hL (edgeAt d L K hd ℓ2))
      · simp only [↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h'
        have hℓ : ℓ1 = ℓ2 := Fin.ext h'.1
        have hj : j1 = j2 := (swEquiv d L K).symm.injective (by rw [h1, h2, hℓ])
        simp [hj]
    | inr v2 =>
      rw [h1, h2] at h'
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff,
          Fin.val_last] at h'
        exact absurd h'.1 (ne_of_lt ℓ1.isLt)
      · simp at h'
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff,
          Fin.val_last] at h'
        exact absurd h'.1 (ne_of_lt ℓ1.isLt)
      · simp at h'
  | inr v1 =>
    cases h2 : (swEquiv d L K).symm j2 with
    | inl ℓ2 =>
      rw [h1, h2] at h'
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff,
          Fin.val_last] at h'
        exact absurd h'.1.symm (ne_of_lt ℓ2.isLt)
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff,
          Fin.val_last] at h'
        exact absurd h'.1.symm (ne_of_lt ℓ2.isLt)
      · simp at h'
      · simp at h'
    | inr v2 =>
      rw [h1, h2] at h'
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h'
        have hj : j1 = j2 := (swEquiv d L K).symm.injective (by rw [h1, h2, h'.2])
        simp [hj]
      · simp at h'
      · simp at h'
      · simp only [↓reduceIte, Sum.inr.injEq] at h'
        have hj : j1 = j2 := (swEquiv d L K).symm.injective (by rw [h1, h2, h'])
        simp [hj]

def shiftLayer : Equiv.Perm (Fin (nS d L K + 1)) where
  toFun ℓ := if h : ℓ.val < nS d L K then ⟨ℓ.val + 1, Nat.succ_lt_succ h⟩ else 0
  invFun ℓ := if h : 0 < ℓ.val then ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩ else Fin.last (nS d L K)
  left_inv ℓ := by
    have hlt := ℓ.isLt
    by_cases h : ℓ.val < nS d L K
    · simp [h]
    · have hEq : ℓ = Fin.last (nS d L K) := Fin.ext (by simp [Fin.val_last]; omega)
      subst hEq
      simp
  right_inv ℓ := by
    have hlt := ℓ.isLt
    by_cases h : 0 < ℓ.val
    · have h1 : ℓ.val - 1 < nS d L K := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp; omega)
    · have hEq : ℓ = 0 := Fin.ext (by change ℓ.val = 0; omega)
      subst hEq
      simp

def basePermV : Equiv.Perm (VNet d L K) :=
  (Equiv.prodCongr (shiftLayer d L K) (Equiv.refl (Tor d L))).sumCongr (Equiv.refl (Tor d L))

def basePerm : Equiv.Perm (Fin (nVert d L K)) :=
  (vEquiv d L K).permCongr (basePermV d L K)

def swProd (hd : 0 < d) (b : Bits (nSw d L K)) : Equiv.Perm (Fin (nVert d L K)) :=
  ((List.finRange (nSw d L K)).map
    (fun j => if b j then Equiv.swap (swA d L K hd j) (swB d L K hd j) else 1)).prod

def netPerm (hd : 0 < d) (b : Bits (nSw d L K)) : Equiv.Perm (Fin (nVert d L K)) :=
  basePerm d L K * swProd d L K hd b

def swProb (pE q : ℝ) (j : Fin (nSw d L K)) : ℝ :=
  match (swEquiv d L K).symm j with
  | Sum.inl _ => pE
  | Sum.inr _ => q

def bitsMass (pE q : ℝ) (b : Bits (nSw d L K)) : ℝ :=
  ∏ j : Fin (nSw d L K), if b j then swProb d L K pE q j else 1 - swProb d L K pE q j

def edgeMass (pE : ℝ) (ωE : Fin (nS d L K) → Bool) : ℝ :=
  ∏ ℓ : Fin (nS d L K), if ωE ℓ then pE else 1 - pE

def pinMass (q : ℝ) (ωP : Tor d L → Bool) : ℝ :=
  ∏ v : Tor d L, if ωP v then q else 1 - q

def cfgMass (pE q : ℝ) (ω : Cfg d L K) : ℝ :=
  edgeMass d L K pE ω.1 * pinMass d L q ω.2

lemma bitsMass_cfgEquiv (pE q : ℝ) (ω : Cfg d L K) :
    bitsMass d L K pE q (cfgEquiv d L K ω) = cfgMass d L K pE q ω := by
  unfold bitsMass cfgMass edgeMass pinMass
  rw [← (swEquiv d L K).prod_comp]
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun ℓ _ => ?_
    simp [cfgEquiv, cfgToBits, swProb]
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp [cfgEquiv, cfgToBits, swProb]

lemma sum_edgeMass (pE : ℝ) : ∑ ωE : Fin (nS d L K) → Bool, edgeMass d L K pE ωE = 1 := by
  unfold edgeMass
  rw [← Fintype.prod_sum (fun (_ : Fin (nS d L K)) (b : Bool) => if b then pE else 1 - pE)]
  simp

lemma sum_pinMass (q : ℝ) : ∑ ωP : Tor d L → Bool, pinMass d L q ωP = 1 := by
  unfold pinMass
  rw [← Fintype.prod_sum (fun (_ : Tor d L) (b : Bool) => if b then q else 1 - q)]
  simp

lemma sum_cfgMass (pE q : ℝ) : ∑ ω : Cfg d L K, cfgMass d L K pE q ω = 1 := by
  unfold cfgMass
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_pinMass, mul_one, sum_edgeMass]

lemma edgeMass_nonneg {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (ωE : Fin (nS d L K) → Bool) :
    0 ≤ edgeMass d L K pE ωE :=
  Finset.prod_nonneg fun ℓ _ => by cases ωE ℓ <;> simp <;> linarith

lemma pinMass_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ωP : Tor d L → Bool) :
    0 ≤ pinMass d L q ωP :=
  Finset.prod_nonneg fun v _ => by cases ωP v <;> simp <;> linarith

lemma cfgMass_nonneg {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : Cfg d L K) : 0 ≤ cfgMass d L K pE q ω :=
  mul_nonneg (edgeMass_nonneg d L K hp0 hp1 ω.1) (pinMass_nonneg d L hq0 hq1 ω.2)

/-! ## Section 3: Explicit Action of `swProd` and `netPerm` on Layers -/

lemma prod_disjoint_swaps_apply {α : Type*} [DecidableEq α]
    (l : List (Equiv.Perm α)) (x : α)
    (hfix : ∀ σ ∈ l, σ x = x) : l.prod x = x := by
  induction l with
  | nil => simp
  | cons σ tl ih =>
    simp only [List.prod_cons, Equiv.Perm.mul_apply]
    rw [ih (fun τ hτ => hfix τ (List.mem_cons_of_mem _ hτ)), hfix σ (List.mem_cons_self ..)]

lemma swProd_apply_eq (hd : 0 < d) (hL : 2 ≤ L) (b : Bits (nSw d L K))
    (j : Fin (nSw d L K)) (x : Fin (nVert d L K))
    (hx : x = swA d L K hd j ∨ x = swB d L K hd j) :
    swProd d L K hd b x =
      (if b j then Equiv.swap (swA d L K hd j) (swB d L K hd j) else 1) x := by
  have hinj := swEndpoints_injective d L K hd hL
  have hmem : j ∈ List.finRange (nSw d L K) := List.mem_finRange j
  have hnodup : (List.finRange (nSw d L K)).Nodup := List.nodup_finRange _
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
  have hnot1 : j ∉ l1 := by
    rw [hsplit, List.nodup_append] at hnodup
    intro h1; exact hnodup.2.2 j h1 j (List.mem_cons_self ..) rfl
  have hnot2 : j ∉ l2 := by
    rw [hsplit, List.nodup_append] at hnodup
    exact (List.nodup_cons.mp hnodup.2.1).1
  have hfix_other : ∀ (k : Fin (nSw d L K)), k ≠ j → ∀ (y : Fin (nVert d L K)),
      (y = swA d L K hd j ∨ y = swB d L K hd j) →
      (if b k then Equiv.swap (swA d L K hd k) (swB d L K hd k) else 1) y = y := by
    intro k hkj y hy
    split_ifs
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro heq
        rcases hy with rfl | rfl
        · exact hkj (congr_arg Prod.fst (hinj (a₁ := (k, false)) (a₂ := (j, false)) (by simpa using heq.symm)))
        · exact Bool.false_ne_true (congr_arg Prod.snd (hinj (a₁ := (k, false)) (a₂ := (j, true)) (by simpa using heq.symm)))
      · intro heq
        rcases hy with rfl | rfl
        · exact Bool.false_ne_true.symm (congr_arg Prod.snd (hinj (a₁ := (k, true)) (a₂ := (j, false)) (by simpa using heq.symm)))
        · exact hkj (congr_arg Prod.fst (hinj (a₁ := (k, true)) (a₂ := (j, true)) (by simpa using heq.symm)))
    · rfl
  unfold swProd
  rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have h2 : (l2.map (fun k => if b k then Equiv.swap (swA d L K hd k) (swB d L K hd k) else 1)).prod x = x := by
    apply prod_disjoint_swaps_apply
    intro σ hσ
    rcases List.mem_map.mp hσ with ⟨k, hk, rfl⟩
    exact hfix_other k (fun h => hnot2 (h ▸ hk)) x hx
  rw [h2]
  set y := (if b j then Equiv.swap (swA d L K hd j) (swB d L K hd j) else 1) x
  have hy : y = swA d L K hd j ∨ y = swB d L K hd j := by
    dsimp only [y]
    split_ifs
    · rcases hx with rfl | rfl
      · right; simp
      · left; simp
    · simpa using hx
  apply prod_disjoint_swaps_apply
  intro σ hσ
  rcases List.mem_map.mp hσ with ⟨k, hk, rfl⟩
  exact hfix_other k (fun h => hnot1 (h ▸ hk)) y hy

lemma swProd_apply_other (hd : 0 < d) (b : Bits (nSw d L K)) (x : Fin (nVert d L K))
    (hother : ∀ j : Fin (nSw d L K), x ≠ swA d L K hd j ∧ x ≠ swB d L K hd j) :
    swProd d L K hd b x = x := by
  unfold swProd
  apply prod_disjoint_swaps_apply
  intro σ hσ
  rcases List.mem_map.mp hσ with ⟨j, _, rfl⟩
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne (hother j).1 (hother j).2
  · rfl

def layerSwap (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (ℓ : Fin (nS d L K)) :
    Equiv.Perm (Tor d L) :=
  if ωE ℓ then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) else 1

lemma netPerm_apply_layer (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K)) (v : Tor d L) :
    netPerm d L K hd (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v))) =
      vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, layerSwap d L K hd ω.1 ℓ v)) := by
  unfold netPerm
  rw [Equiv.Perm.mul_apply]
  set j := swEquiv d L K (Sum.inl ℓ)
  have hjA : swA d L K hd j = vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, (edgeAt d L K hd ℓ).1)) := by
    simp [swA, j]
  have hjB : swB d L K hd j = vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, torTip (edgeAt d L K hd ℓ))) := by
    simp [swB, j]
  have hbj : cfgEquiv d L K ω j = ω.1 ℓ := by simp [cfgEquiv, cfgToBits, j]
  have hsw : swProd d L K hd (cfgEquiv d L K ω)
      (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v))) =
      vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, layerSwap d L K hd ω.1 ℓ v)) := by
    by_cases hv : v = (edgeAt d L K hd ℓ).1 ∨ v = torTip (edgeAt d L K hd ℓ)
    · have hx : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v)) = swA d L K hd j ∨
          vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v)) = swB d L K hd j := by
        rcases hv with rfl | rfl
        · left; exact hjA.symm
        · right; exact hjB.symm
      rw [swProd_apply_eq d L K hd hL _ j _ hx, hbj]
      unfold layerSwap
      cases hbit : ω.1 ℓ
      · simp
      · simp only [↓reduceIte]
        rcases hv with rfl | rfl
        · rw [hjA, Equiv.swap_apply_left, Equiv.swap_apply_left, hjB]
        · rw [hjB, Equiv.swap_apply_right, Equiv.swap_apply_right, hjA]
    · push Not at hv
      have hother : ∀ k : Fin (nSw d L K),
          vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v)) ≠ swA d L K hd k ∧
          vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, v)) ≠ swB d L K hd k := by
        intro k
        constructor
        · intro heq
          have heq' := (vEquiv d L K).injective heq
          cases hk : (swEquiv d L K).symm k with
          | inl ℓ' =>
            simp only [hk] at heq'
            have h1 := congr_arg (fun z => match z with | Sum.inl p => p.1.val | Sum.inr _ => 0) heq'
            have h2 := congr_arg (fun z => match z with | Sum.inl p => p.2 | Sum.inr _ => v) heq'
            simp only at h1 h2
            have hℓ : ℓ = ℓ' := Fin.ext h1
            subst hℓ; exact hv.1 h2
          | inr u =>
            simp only [hk, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at heq'
            exact absurd heq'.1 (ne_of_lt ℓ.isLt)
        · intro heq
          have heq' := (vEquiv d L K).injective heq
          cases hk : (swEquiv d L K).symm k with
          | inl ℓ' =>
            simp only [hk] at heq'
            have h1 := congr_arg (fun z => match z with | Sum.inl p => p.1.val | Sum.inr _ => 0) heq'
            have h2 := congr_arg (fun z => match z with | Sum.inl p => p.2 | Sum.inr _ => v) heq'
            simp only at h1 h2
            have hℓ : ℓ = ℓ' := Fin.ext h1
            subst hℓ; exact hv.2 h2
          | inr u =>
            simp only [hk] at heq'
            exact Sum.inl_ne_inr heq'
      rw [swProd_apply_other d L K hd _ _ hother]
      unfold layerSwap
      cases ω.1 ℓ
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
  rw [hsw]
  simp [basePerm, basePermV, shiftLayer, ℓ.isLt]

lemma netPerm_apply_seam (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (v : Tor d L) :
    netPerm d L K hd (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (Fin.last (nS d L K), v))) =
      vEquiv d L K (if ω.2 v then Sum.inr v else Sum.inl (0, v)) := by
  unfold netPerm
  rw [Equiv.Perm.mul_apply]
  set j := swEquiv d L K (Sum.inr v)
  have hjA : swA d L K hd j = vEquiv d L K (Sum.inl (Fin.last (nS d L K), v)) := by
    simp [swA, j]
  have hjB : swB d L K hd j = vEquiv d L K (Sum.inr v) := by
    simp [swB, j]
  have hbj : cfgEquiv d L K ω j = ω.2 v := by simp [cfgEquiv, cfgToBits, j]
  rw [swProd_apply_eq d L K hd hL _ j _ (Or.inl hjA.symm), hbj]
  cases ω.2 v
  · simp [basePerm, basePermV, shiftLayer]
  · simp only [↓reduceIte]
    rw [hjA, Equiv.swap_apply_left, hjB]
    simp [basePerm, basePermV]

lemma netPerm_apply_aux (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (v : Tor d L) :
    netPerm d L K hd (cfgEquiv d L K ω) (vEquiv d L K (Sum.inr v)) =
      vEquiv d L K (if ω.2 v then Sum.inl (0, v) else Sum.inr v) := by
  unfold netPerm
  rw [Equiv.Perm.mul_apply]
  set j := swEquiv d L K (Sum.inr v)
  have hjA : swA d L K hd j = vEquiv d L K (Sum.inl (Fin.last (nS d L K), v)) := by
    simp [swA, j]
  have hjB : swB d L K hd j = vEquiv d L K (Sum.inr v) := by
    simp [swB, j]
  have hbj : cfgEquiv d L K ω j = ω.2 v := by simp [cfgEquiv, cfgToBits, j]
  rw [swProd_apply_eq d L K hd hL _ j _ (Or.inr hjB.symm), hbj]
  cases ω.2 v
  · simp [basePerm, basePermV]
  · simp only [↓reduceIte]
    rw [hjB, Equiv.swap_apply_right, hjA]
    simp [basePerm, basePermV, shiftLayer]

/-- Torus permutation across edge-switch layers `a ≤ ℓ < b` (applied in increasing order `a, a+1, ..., b-1`). -/
def torusPermRange (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (a b : ℕ) :
    Equiv.Perm (Tor d L) :=
  (((List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b))).reverse.map
    (layerSwap d L K hd ωE)).prod

def torusPerm (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) : Equiv.Perm (Tor d L) :=
  torusPermRange d L K hd ωE 0 (nS d L K)

lemma torusPermRange_self (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (a : ℕ) :
    torusPermRange d L K hd ωE a a = 1 := by
  unfold torusPermRange
  have hempty : (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ _ h; simp only [decide_eq_true_eq] at h; omega
  rw [hempty]; rfl

lemma torusPermRange_succ (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) {a b : ℕ}
    (hab : a ≤ b) (hb : b < nS d L K) :
    torusPermRange d L K hd ωE a (b + 1) =
      layerSwap d L K hd ωE ⟨b, hb⟩ * torusPermRange d L K hd ωE a b := by
  unfold torusPermRange
  have hsplit :
      (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b + 1)) =
      (List.finRange (nS d L K)).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b)) ++ [⟨b, hb⟩] := by
    have hfin : ∀ (m : ℕ) (hm : m ≤ nS d L K),
        ((List.finRange (nS d L K)).take m).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b + 1)) =
        ((List.finRange (nS d L K)).take m).filter (fun ℓ => decide (a ≤ ℓ.val ∧ ℓ.val < b)) ++
          (if b < m then [⟨b, hb⟩] else []) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlt : m < nS d L K := Nat.lt_of_succ_le hm
        have htake : (List.finRange (nS d L K)).take (m + 1) =
            (List.finRange (nS d L K)).take m ++ [⟨m, hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]
          simp
        rw [htake, List.filter_append, List.filter_append, ih (Nat.le_of_succ_le hm)]
        by_cases hbm : m = b
        · subst m
          have h2 : b < b + 1 := Nat.lt_succ_self b
          simp [h2, hab]
        · by_cases hlt' : b < m
          · have h1 : b < m + 1 := Nat.lt_succ_of_lt hlt'
            have h3 : ¬ m < b := by omega
            simp [hlt', h1, h3]
          · have h1 : ¬ b < m + 1 := by omega
            have hmb : m < b := by omega
            have hle : m ≤ b := le_of_lt hmb
            simp [hlt', h1, List.filter_cons, hmb, hle]
    have := hfin (nS d L K) le_rfl
    rw [List.take_of_length_le (by simp)] at this
    simpa [hb] using this
  rw [hsplit, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons]

lemma torusPermRange_mul (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ nS d L K) :
    torusPermRange d L K hd ωE b c * torusPermRange d L K hd ωE a b =
      torusPermRange d L K hd ωE a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hab.trans hbc)
    subst ha0; subst hb0; simp [torusPermRange_self]
  | succ c ih =>
    by_cases hbc' : b = c + 1
    · subst hbc'; simp [torusPermRange_self]
    · have hle : b ≤ c := by omega
      have hclt : c < nS d L K := Nat.lt_of_succ_le hc
      rw [torusPermRange_succ d L K hd ωE hle hclt,
        torusPermRange_succ d L K hd ωE (hab.trans hle) hclt,
        mul_assoc, ih hle (Nat.le_of_succ_le hc)]

lemma netPerm_iterate_layers (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K)
    {a r : ℕ} (har : a + r ≤ nS d L K) (v : Tor d L) :
    (netPerm d L K hd (cfgEquiv d L K ω))^[r]
        (vEquiv d L K (Sum.inl (⟨a, by omega⟩, v))) =
      vEquiv d L K (Sum.inl (⟨a + r, by omega⟩, torusPermRange d L K hd ω.1 a (a + r) v)) := by
  induction r with
  | zero =>
    simp [torusPermRange_self]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rw [ih (by omega)]
    have hlt : a + r < nS d L K := by omega
    have hstep := netPerm_apply_layer d L K hd hL ω ⟨a + r, hlt⟩
      (torusPermRange d L K hd ω.1 a (a + r) v)
    rw [hstep]
    congr 1; congr 1
    apply Prod.ext
    · exact Fin.ext (by dsimp; omega)
    · dsimp only
      have hsucc := torusPermRange_succ d L K hd ω.1 (by omega : a ≤ a + r) hlt
      rw [show a + (r + 1) = a + r + 1 by omega, hsucc, Equiv.Perm.mul_apply]

lemma netPerm_fullCycle_false (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (v : Tor d L)
    (hpin : ω.2 (torusPerm d L K hd ω.1 v) = false) :
    (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K + 1] (vEquiv d L K (Sum.inl (0, v))) =
      vEquiv d L K (Sum.inl (0, torusPerm d L K hd ω.1 v)) := by
  rw [Function.iterate_succ_apply']
  have h1 := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := nS d L K) (by simp) v
  simp only [zero_add] at h1
  have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
  have hlast : (⟨nS d L K, Nat.lt_succ_self _⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) := rfl
  rw [h0, hlast] at h1
  rw [h1, netPerm_apply_seam d L K hd hL ω]
  unfold torusPerm at hpin ⊢
  simp [hpin]

lemma netPerm_fullCycle_true (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (v : Tor d L)
    (hpin : ω.2 (torusPerm d L K hd ω.1 v) = true) :
    (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K + 1] (vEquiv d L K (Sum.inl (0, v))) =
      vEquiv d L K (Sum.inr (torusPerm d L K hd ω.1 v)) := by
  rw [Function.iterate_succ_apply']
  have h1 := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := nS d L K) (by simp) v
  simp only [zero_add] at h1
  have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
  have hlast : (⟨nS d L K, Nat.lt_succ_self _⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) := rfl
  rw [h0, hlast] at h1
  rw [h1, netPerm_apply_seam d L K hd hL ω]
  unfold torusPerm at hpin ⊢
  simp [hpin]

lemma netPerm_iter_cycles (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (v : Tor d L) (m : ℕ)
    (hpins : ∀ j < m, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] v) = false) :
    (netPerm d L K hd (cfgEquiv d L K ω))^[m * (nS d L K + 1)] (vEquiv d L K (Sum.inl (0, v))) =
      vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[m] v)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
    rw [ih (fun j hj => hpins j (Nat.lt_succ_of_lt hj))]
    have hlast := hpins m (Nat.lt_succ_self m)
    rw [Function.iterate_succ_apply' (torusPerm d L K hd ω.1)] at hlast ⊢
    exact netPerm_fullCycle_false d L K hd hL ω ((torusPerm d L K hd ω.1)^[m] v) hlast

/-! ## Section 4: Pin Sets, `torusHits`, `avoidSetE`, and Entropy/Avoidance Wrappers -/

def auxPins : Finset (Fin (nVert d L K)) :=
  Finset.univ.image (fun v : Tor d L => vEquiv d L K (Sum.inr v))

def testPins (T : Finset (Tor d L)) : Finset (Fin (nVert d L K)) :=
  T.image (fun v : Tor d L => vEquiv d L K (Sum.inl (0, v)))

def allPins (T : Finset (Tor d L)) : Finset (Fin (nVert d L K)) :=
  auxPins d L K ∪ testPins d L K T

lemma testPins_subset_allPins (T : Finset (Tor d L)) :
    testPins d L K T ⊆ allPins d L K T := Finset.subset_union_right

lemma disjoint_auxPins_testPins (T : Finset (Tor d L)) :
    Disjoint (auxPins d L K) (testPins d L K T) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  rcases Finset.mem_image.mp h1 with ⟨v1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v2, _, heq⟩
  exact Sum.inl_ne_inr ((vEquiv d L K).injective heq)

lemma sdiff_allPins_testPins (T : Finset (Tor d L)) :
    allPins d L K T \ testPins d L K T = auxPins d L K := by
  unfold allPins
  rw [Finset.union_sdiff_cancel_right (disjoint_auxPins_testPins d L K T)]

lemma card_testPins (T : Finset (Tor d L)) : (testPins d L K T).card = T.card := by
  apply Finset.card_image_of_injective
  intro x y h
  have := (vEquiv d L K).injective h
  simpa using this

lemma mem_allPins_layer_iff (T : Finset (Tor d L)) (ℓ : Fin (nS d L K + 1)) (v : Tor d L) :
    vEquiv d L K (Sum.inl (ℓ, v)) ∈ allPins d L K T ↔ ℓ = 0 ∧ v ∈ T := by
  unfold allPins auxPins testPins
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨u, hu⟩ | ⟨u, huT, hu⟩)
    · exact absurd ((vEquiv d L K).injective hu) Sum.inr_ne_inl
    · have h1 := (vEquiv d L K).injective hu
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
      exact ⟨h1.1.symm, h1.2 ▸ huT⟩
  · rintro ⟨rfl, hv⟩
    exact Or.inr ⟨v, hv, rfl⟩

lemma mem_auxPins_iff (z : VNet d L K) :
    vEquiv d L K z ∈ auxPins d L K ↔ ∃ v, z = Sum.inr v := by
  unfold auxPins
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, ((vEquiv d L K).injective hv).symm⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩

/-- `torusHits ω T`: points `x ∈ T` whose forward `torusPerm` orbit hits `T` before encountering any soft pin. -/
def torusHits (hd : 0 < d) (ω : Cfg d L K) (T : Finset (Tor d L)) : Finset (Tor d L) :=
  T.filter (fun x => ∃ i : ℕ, (torusPerm d L K hd ω.1)^[i + 1] x ∈ T ∧
    ∀ j ≤ i, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false)

/-- `avoidSetE ω k`: vertices at slice `k` whose full `netPerm`-cycle avoids all auxiliary soft pins `auxPins`. -/
def avoidSetE (hd : 0 < d) (ω : Cfg d L K) (k : Fin K) : Finset (Tor d L) :=
  Finset.univ.filter (fun x : Tor d L =>
    ∀ r : ℕ, (netPerm d L K hd (cfgEquiv d L K ω))^[r]
      (vEquiv d L K (Sum.inl (⟨k.val * nE d L, by
        have : k.val * nE d L < K * nE d L :=
          Nat.mul_lt_mul_of_pos_right k.isLt (nE_pos d L hd)
        unfold nS; omega⟩, x))) ∉ auxPins d L K)

/-- Exact matching of `nextPin` in `TothSwitchPathEntropyAndAvoidance` with `torusHits`. -/
def netHit (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K)) (z : Fin (nVert d L K)) : ℕ :=
  ((List.range (nVert d L K + 1)).filter (fun k => decide
    (0 < k ∧ ((fun v => netPerm d L K hd b v)^[k]) z ∈ allPins d L K T))).headD (nVert d L K)

def netNextPin (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K)) (z : Fin (nVert d L K)) :
    Fin (nVert d L K) :=
  ((fun v => netPerm d L K hd b v)^[netHit d L K hd T b z]) z

lemma netHit_spec (hd : 0 < d) (T : Finset (Tor d L)) (b : Bits (nSw d L K))
    (z : Fin (nVert d L K)) (hz : z ∈ allPins d L K T) :
    0 < netHit d L K hd T b z ∧
    ((fun v => netPerm d L K hd b v)^[netHit d L K hd T b z]) z ∈ allPins d L K T ∧
    ∀ k : ℕ, 0 < k → k < netHit d L K hd T b z →
      ((fun v => netPerm d L K hd b v)^[k]) z ∉ allPins d L K T := by
  -- The minimal positive return time to `allPins` exists and is `≤ nVert` since `netPerm` is a bijection on `Fin nVert`.
  have hex : ∃ k ∈ List.range (nVert d L K + 1),
      0 < k ∧ ((fun v => netPerm d L K hd b v)^[k]) z ∈ allPins d L K T := by
    have hcard : (Finset.univ : Finset (Fin (nVert d L K))).card = nVert d L K := Fintype.card_fin _
    have hper : ∃ k, 0 < k ∧ k ≤ nVert d L K ∧ ((fun v => netPerm d L K hd b v)^[k]) z = z := by
      have hnotinj : ¬ Function.Injective
          (fun i : Fin (nVert d L K + 1) => ((fun v => netPerm d L K hd b v)^[i.val]) z) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i1, i2, heq, hne⟩
      wlog hlt : i1.val < i2.val generalizing i1 i2
      · exact this i2 i1 heq.symm hne.symm (by omega)
      refine ⟨i2.val - i1.val, by omega, by omega, ?_⟩
      have hadd : i1.val + (i2.val - i1.val) = i2.val := by omega
      rw [← hadd, Function.iterate_add_apply] at heq
      exact ((netPerm d L K hd b).bijective.1.iterate i1.val) heq.symm
    rcases hper with ⟨k, hk0, hkle, hkz⟩
    exact ⟨k, List.mem_range.mpr (by omega), hk0, hkz.symm ▸ hz⟩
  set Lf := (List.range (nVert d L K + 1)).filter
    (fun k => decide (0 < k ∧ ((fun v => netPerm d L K hd b v)^[k]) z ∈ allPins d L K T))
  have hne : Lf ≠ [] := by
    rcases hex with ⟨k, hkr, hk1, hk2⟩
    intro hemp
    have hmem : k ∈ Lf := List.mem_filter.mpr ⟨hkr, by simp [hk1, hk2]⟩
    rw [hemp] at hmem; simp at hmem
  cases hLf : Lf with
  | nil => exact absurd hLf hne
  | cons k0 tl =>
    have hhead : netHit d L K hd T b z = k0 := by
      dsimp only [netHit]; change Lf.headD (nVert d L K) = k0; rw [hLf]; rfl
    rw [hhead]
    have hk0_mem : k0 ∈ Lf := by rw [hLf]; exact List.mem_cons_self ..
    have hk0_prop := (List.mem_filter.mp hk0_mem).2
    simp only [decide_eq_true_eq] at hk0_prop
    refine ⟨hk0_prop.1, hk0_prop.2, fun k hk0 hklt => ?_⟩
    intro hmemP
    have hkl : k ∈ Lf := List.mem_filter.mpr
      ⟨List.mem_range.mpr (lt_trans hklt (List.mem_range.mp (List.mem_filter.mp hk0_mem).1)),
        by simp [hk0, hmemP]⟩
    have hsorted : Lf.Pairwise (· < ·) :=
      (List.pairwise_lt_range (n := nVert d L K + 1)).filter _
    rw [hLf] at hsorted hkl
    rcases List.mem_cons.mp hkl with rfl | htl
    · exact Nat.lt_irrefl _ hklt
    · exact Nat.not_lt.mpr (le_of_lt ((List.pairwise_cons.mp hsorted).1 k htl)) hklt

lemma netNextPin_mem_testPins_iff (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L))
    (ω : Cfg d L K) {x : Tor d L} (hx : x ∈ T) :
    netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T ↔
      x ∈ torusHits d L K hd ω T := by
  have hxP : vEquiv d L K (Sum.inl (0, x)) ∈ allPins d L K T :=
    testPins_subset_allPins d L K T (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  obtain ⟨hpos, hmem, hmin⟩ := netHit_spec d L K hd T (cfgEquiv d L K ω) _ hxP
  set step := nS d L K + 1
  have hstep_pos : 0 < step := Nat.succ_pos _
  -- Helper: within cycle `m` (assuming previous `m` pins are false), steps `1..nS` are NOT in `allPins`.
  have hmid_notP : ∀ (m r : ℕ),
      (∀ j < m, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false) →
      0 < r → r ≤ nS d L K →
      ((fun v => netPerm d L K hd (cfgEquiv d L K ω) v)^[m * step + r])
        (vEquiv d L K (Sum.inl (0, x))) ∉ allPins d L K T := by
    intro m r hpins hr0 hrle
    rw [add_comm, Function.iterate_add_apply, netPerm_iter_cycles d L K hd hL ω x m hpins]
    have hlay := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := r) (by omega)
      ((torusPerm d L K hd ω.1)^[m] x)
    simp only [zero_add] at hlay
    have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
    rw [h0] at hlay
    rw [hlay, mem_allPins_layer_iff]
    rintro ⟨hzero, _⟩
    have : r = 0 := congr_arg Fin.val hzero
    omega
  constructor
  · intro htest
    -- Write `netHit = (i + 1) * step + r`? Actually `r` must be `0`, so `netHit = (i + 1) * step`!
    -- Show by strong induction on `j` that `ω.2 (π^[j+1] x) = false` while `(j+1)*step ≤ netHit`, and at `netHit` it lands in `testPins`.
    have hdiv : ∀ j : ℕ, (j + 1) * step ≤ netHit d L K hd T (cfgEquiv d L K ω)
        (vEquiv d L K (Sum.inl (0, x))) →
        ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false ∧
        ((j + 1) * step < netHit d L K hd T (cfgEquiv d L K ω)
          (vEquiv d L K (Sum.inl (0, x))) → (torusPerm d L K hd ω.1)^[j + 1] x ∉ T) := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hjle
        have hprev : ∀ j' < j, ω.2 ((torusPerm d L K hd ω.1)^[j' + 1] x) = false := fun j' hj' =>
          (ih j' hj' (le_trans (Nat.mul_le_mul_right step (by omega)) hjle)).1
        have hiter : (netPerm d L K hd (cfgEquiv d L K ω))^[j * step]
            (vEquiv d L K (Sum.inl (0, x))) =
            vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[j] x)) :=
          netPerm_iter_cycles d L K hd hL ω x j hprev
        have hpin_false : ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false := by
          by_contra htrue
          have htrue' : ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = true := by
            cases h : ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x)
            · exact absurd h htrue
            · rfl
          have hland : (netPerm d L K hd (cfgEquiv d L K ω))^[(j + 1) * step]
              (vEquiv d L K (Sum.inl (0, x))) =
              vEquiv d L K (Sum.inr ((torusPerm d L K hd ω.1)^[j + 1] x)) := by
            rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, hiter,
              Function.iterate_succ_apply' (torusPerm d L K hd ω.1)]
            exact netPerm_fullCycle_true d L K hd hL ω _ (by
              simpa [Function.iterate_succ_apply'] using htrue')
          by_cases heq : (j + 1) * step = netHit d L K hd T (cfgEquiv d L K ω)
              (vEquiv d L K (Sum.inl (0, x)))
          · unfold netNextPin at htest
            rw [← heq, hland] at htest
            exact Finset.disjoint_left.mp (disjoint_auxPins_testPins d L K T)
              ((mem_auxPins_iff d L K _).mpr ⟨_, rfl⟩) htest
          · exact hmin ((j + 1) * step) (by positivity) (lt_of_le_of_ne hjle heq)
              (by rw [hland]; exact Finset.subset_union_left ((mem_auxPins_iff d L K _).mpr ⟨_, rfl⟩))
        refine ⟨hpin_false, fun hjlt hmemT => ?_⟩
        have hland : (netPerm d L K hd (cfgEquiv d L K ω))^[(j + 1) * step]
            (vEquiv d L K (Sum.inl (0, x))) =
            vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[j + 1] x)) :=
          netPerm_iter_cycles d L K hd hL ω x (j + 1) (fun j' hj' => by
            by_cases h1 : j' < j
            · exact hprev j' h1
            · have : j' = j := by omega
              subst this; exact hpin_false)
        exact hmin ((j + 1) * step) (by positivity) hjlt
          (by rw [hland]; exact (mem_allPins_layer_iff d L K T _ _).mpr ⟨rfl, hmemT⟩)
    set H := netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x)))
    set qm := H / step
    set rm := H % step
    have hH : qm * step + rm = H := by rw [mul_comm]; exact Nat.div_add_mod H step
    have hrm_lt : rm < step := Nat.mod_lt H hstep_pos
    have hprev_qm : ∀ j < qm, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false := fun j hj =>
      (hdiv j (by
        have : (j + 1) * step ≤ qm * step := Nat.mul_le_mul_right step hj
        omega)).1
    have hrm0 : rm = 0 := by
      by_contra hr0
      exact hmid_notP qm rm hprev_qm (by omega) (by omega) (hH.symm ▸ hmem)
    have hqm_pos : 0 < qm := by
      by_contra hq0
      have hqm0 : qm = 0 := Nat.eq_zero_of_not_pos hq0
      have hH0 : H = 0 := by rw [← hH, hqm0, hrm0, zero_mul, add_zero]
      exact absurd hH0 (ne_of_gt hpos)
    refine Finset.mem_filter.mpr ⟨hx, qm - 1, ?_, fun j hj => hprev_qm j (by omega)⟩
    have hqm_eq : qm - 1 + 1 = qm := by omega
    rw [hqm_eq]
    have hland : netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) =
        vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[qm] x)) := by
      unfold netNextPin
      change (netPerm d L K hd (cfgEquiv d L K ω))^[H] _ = _
      have hHeq : H = qm * step := by omega
      rw [hHeq]
      exact netPerm_iter_cycles d L K hd hL ω x qm hprev_qm
    rw [hland] at htest
    have := (mem_allPins_layer_iff d L K T 0 _).mp (testPins_subset_allPins d L K T htest)
    exact this.2
  · intro hhits
    rcases Finset.mem_filter.mp hhits with ⟨_, i, hiT, hipins⟩
    -- Take the minimal `i0 ≤ i` with `π^[i0 + 1] x ∈ T`.
    have hex0 : ∃ i0 : ℕ, (torusPerm d L K hd ω.1)^[i0 + 1] x ∈ T ∧
        ∀ j ≤ i0, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false := ⟨i, hiT, hipins⟩
    let i0 := Nat.find hex0
    have hi0_spec := Nat.find_spec hex0
    have hi0_min : ∀ j < i0, (torusPerm d L K hd ω.1)^[j + 1] x ∉ T := fun j hj hT =>
      Nat.find_min hex0 hj ⟨hT, fun j' hj' => hi0_spec.2 j' (le_trans hj' (le_of_lt hj))⟩
    -- Show `netHit = (i0 + 1) * step`!
    have hhit_eq : netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) =
        (i0 + 1) * step := by
      have hland : ((fun v => netPerm d L K hd (cfgEquiv d L K ω) v)^[(i0 + 1) * step])
          (vEquiv d L K (Sum.inl (0, x))) =
          vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[i0 + 1] x)) :=
        netPerm_iter_cycles d L K hd hL ω x (i0 + 1) (fun j hj => hi0_spec.2 j (by omega))
      have hle : netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ≤
          (i0 + 1) * step := by
        by_contra hgt
        push Not at hgt
        exact hmin ((i0 + 1) * step) (by positivity) hgt
          (by rw [hland]; exact (mem_allPins_layer_iff d L K T _ _).mpr ⟨rfl, hi0_spec.1⟩)
      by_contra hne
      have hlt := lt_of_le_of_ne hle hne
      set H := netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x)))
      set qm := H / step
      set rm := H % step
      have hH : qm * step + rm = H := by rw [mul_comm]; exact Nat.div_add_mod H step
      have hrm_lt : rm < step := Nat.mod_lt H hstep_pos
      have hqm_le : qm ≤ i0 := by
        by_contra hbig; push Not at hbig
        have : (i0 + 1) * step ≤ qm * step := Nat.mul_le_mul_right step hbig
        omega
      by_cases hrm0 : rm = 0
      · have hqm_pos : 0 < qm := by
          by_contra h0
          have hqm0 : qm = 0 := Nat.eq_zero_of_not_pos h0
          have hH0 : H = 0 := by rw [← hH, hqm0, hrm0, zero_mul, add_zero]
          exact absurd hH0 (ne_of_gt hpos)
        have hEqH : H = qm * step := by omega
        have h1 : (netPerm d L K hd (cfgEquiv d L K ω))^[H] (vEquiv d L K (Sum.inl (0, x))) =
            vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[qm] x)) := by
          rw [hEqH]
          exact netPerm_iter_cycles d L K hd hL ω x qm (fun j hj => hi0_spec.2 j (by omega))
        have hmemT := ((mem_allPins_layer_iff d L K T _ _).mp (h1 ▸ hmem)).2
        have hqm_sub : qm - 1 < i0 := by omega
        have := hi0_min (qm - 1) hqm_sub
        rw [show qm - 1 + 1 = qm by omega] at this
        exact this hmemT
      · exact hmid_notP qm rm (fun j hj => hi0_spec.2 j (by omega)) (by omega) (by omega)
          (hH.symm ▸ hmem)
    unfold netNextPin
    rw [hhit_eq, netPerm_iter_cycles d L K hd hL ω x (i0 + 1) (fun j hj => hi0_spec.2 j (by omega))]
    exact Finset.mem_image.mpr ⟨_, hi0_spec.1, rfl⟩

/-- The torus permutation starting and ending at slice `k`: first `k → K`, then `0 → k`. -/
def torusPermSlice (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (k : Fin K) :
    Equiv.Perm (Tor d L) :=
  torusPermRange d L K hd ωE 0 (k.val * nE d L) *
    torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K)

lemma torusPermSlice_conj (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (k : Fin K) (m : ℕ) (x : Tor d L) :
    torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K)
      ((torusPermSlice d L K hd ωE k)^[m] x) =
    (torusPerm d L K hd ωE)^[m]
      (torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K) x) := by
  have hk_le : k.val * nE d L ≤ nS d L K := by
    unfold nS; exact Nat.mul_le_mul_right _ (le_of_lt k.isLt)
  have h1 : ∀ y : Tor d L,
      torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K) (torusPermSlice d L K hd ωE k y) =
      torusPerm d L K hd ωE (torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K) y) := by
    intro y
    unfold torusPermSlice torusPerm
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← mul_assoc,
      torusPermRange_mul d L K hd ωE (Nat.zero_le _) hk_le le_rfl]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]

lemma avoidSetE_iff (hd : 0 < d) (hL : 2 ≤ L) (ω : Cfg d L K) (k : Fin K) (x : Tor d L) :
    x ∈ avoidSetE d L K hd ω k ↔
      ∀ m : ℕ, ω.2 (torusPermRange d L K hd ω.1 (k.val * nE d L) (nS d L K)
        ((torusPermSlice d L K hd ω.1 k)^[m] x)) = false := by
  have hk_lt : k.val * nE d L < nS d L K := by
    unfold nS; exact Nat.mul_lt_mul_of_pos_right k.isLt (nE_pos d L hd)
  set a := k.val * nE d L
  set φ := torusPermRange d L K hd ω.1 a (nS d L K)
  set y0 := φ x
  set step := nS d L K + 1
  have hreach_seam : (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - a]
      (vEquiv d L K (Sum.inl (⟨a, by omega⟩, x))) =
      vEquiv d L K (Sum.inl (Fin.last (nS d L K), y0)) := by
    have h1 := netPerm_iterate_layers d L K hd hL ω (a := a) (r := nS d L K - a) (by omega) x
    have hsum : a + (nS d L K - a) = nS d L K := by omega
    rw [h1]
    congr 1; congr 1
    apply Prod.ext
    · exact Fin.ext (by simp [Fin.val_last, hsum])
    · dsimp only [y0, φ]; rw [hsum]
  constructor
  · intro hx m
    have hx' := (Finset.mem_filter.mp hx).2
    suffices h : ∀ n : ℕ, ω.2 ((torusPerm d L K hd ω.1)^[n] y0) = false by
      rw [torusPermSlice_conj d L K hd ω.1 k m x]
      exact h m
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra htrue
      have htrue' : ω.2 ((torusPerm d L K hd ω.1)^[n] y0) = true := by
        cases hc : ω.2 ((torusPerm d L K hd ω.1)^[n] y0)
        · exact absurd hc htrue
        · rfl
      cases n with
      | zero =>
        simp only [Function.iterate_zero_apply] at htrue'
        have hstep1 := hx' (nS d L K - a + 1)
        rw [Function.iterate_succ_apply', hreach_seam, netPerm_apply_seam d L K hd hL ω] at hstep1
        simp only [htrue', ↓reduceIte] at hstep1
        exact hstep1 ((mem_auxPins_iff d L K _).mpr ⟨y0, rfl⟩)
      | succ n' =>
        have h0false : ω.2 y0 = false := ih 0 (Nat.zero_lt_succ n')
        have hprev : ∀ j < n', ω.2 ((torusPerm d L K hd ω.1)^[j + 1] y0) = false :=
          fun j hj => ih (j + 1) (Nat.succ_lt_succ hj)
        have hland := hx' (nS d L K - a + 1 + (n' + 1) * step)
        rw [add_comm (nS d L K - a + 1), Function.iterate_add_apply,
          Function.iterate_succ_apply', hreach_seam, netPerm_apply_seam d L K hd hL ω] at hland
        simp only [h0false, Bool.false_eq_true, ↓reduceIte] at hland
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply,
          netPerm_iter_cycles d L K hd hL ω y0 n' hprev] at hland
        have hfull := netPerm_fullCycle_true d L K hd hL ω ((torusPerm d L K hd ω.1)^[n'] y0)
          (by simpa [Function.iterate_succ_apply'] using htrue')
        rw [hfull] at hland
        exact hland ((mem_auxPins_iff d L K _).mpr ⟨_, rfl⟩)
  · intro hall
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
    have hall' : ∀ m : ℕ, ω.2 ((torusPerm d L K hd ω.1)^[m] y0) = false := fun m => by
      rw [← torusPermSlice_conj d L K hd ω.1 k m x]; exact hall m
    by_cases hr : r ≤ nS d L K - a
    · have h1 := netPerm_iterate_layers d L K hd hL ω (a := a) (r := r) (by omega) x
      rw [h1, mem_auxPins_iff]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    · push Not at hr
      set r' := r - (nS d L K - a + 1)
      have hr_eq : r = r' + (nS d L K - a + 1) := by omega
      rw [hr_eq, Function.iterate_add_apply, Function.iterate_succ_apply', hreach_seam,
        netPerm_apply_seam d L K hd hL ω]
      have h0 : ω.2 y0 = false := hall' 0
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      set qm := r' / step
      set rm := r' % step
      have hr' : rm + qm * step = r' := by
        rw [add_comm, mul_comm]; exact Nat.div_add_mod r' step
      rw [← hr', Function.iterate_add_apply,
        netPerm_iter_cycles d L K hd hL ω y0 qm (fun j _ => hall' (j + 1))]
      have hrm_le : rm ≤ nS d L K := by
        have hlt := Nat.mod_lt r' (Nat.succ_pos (nS d L K))
        change rm < nS d L K + 1 at hlt
        omega
      have hlay := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := rm) (by omega)
        ((torusPerm d L K hd ω.1)^[qm] y0)
      have h0fin : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
      rw [h0fin] at hlay
      rw [hlay, mem_auxPins_iff]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h

lemma avoidSetE_zero_iff (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) (ω : Cfg d L K) (x : Tor d L) :
    x ∈ avoidSetE d L K hd ω ⟨0, hK⟩ ↔
      ∀ m : ℕ, ω.2 ((torusPerm d L K hd ω.1)^[m + 1] x) = false := by
  rw [avoidSetE_iff d L K hd hL ω ⟨0, hK⟩ x]
  simp only [Nat.zero_mul, torusPermSlice, torusPermRange_self, one_mul]
  change (∀ m, ω.2 (torusPerm d L K hd ω.1 ((torusPerm d L K hd ω.1)^[m] x)) = false) ↔ _
  simp_rw [← Function.iterate_succ_apply' (torusPerm d L K hd ω.1)]

lemma avoidSetE_zero_subset_iff_image_eq (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    (T : Finset (Tor d L)) (ω : Cfg d L K) :
    T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ ↔
      (testPins d L K T).image (netNextPin d L K hd T (cfgEquiv d L K ω)) = testPins d L K T := by
  have hT_sub := testPins_subset_allPins d L K T
  have hsw := (Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    (nVert d L K) (nSw d L K) (basePerm d L K) (swA d L K hd) (swB d L K hd)
    (swProb d L K 0 0) (allPins d L K T) (testPins d L K T)
    (swEndpoints_injective d L K hd hL) (fun _ => by unfold swProb; cases (swEquiv d L K).symm _ <;> norm_num) hT_sub).2.2.2.2.1 (cfgEquiv d L K ω)
  change (∀ i ∈ testPins d L K T, ∀ k : ℕ,
      ((fun v => netPerm d L K hd (cfgEquiv d L K ω) v)^[k]) i ∉ (allPins d L K T \ testPins d L K T)) ↔
      (testPins d L K T).image (netNextPin d L K hd T (cfgEquiv d L K ω)) = testPins d L K T at hsw
  rw [sdiff_allPins_testPins] at hsw
  rw [← hsw]
  have h0fin : (⟨(⟨0, hK⟩ : Fin K).val * nE d L, by
      have : (⟨0, hK⟩ : Fin K).val * nE d L < K * nE d L :=
        Nat.mul_lt_mul_of_pos_right hK (nE_pos d L hd)
      unfold nS; omega⟩ : Fin (nS d L K + 1)) = 0 := Fin.ext (by simp)
  constructor
  · intro hsub z hz k
    rcases Finset.mem_image.mp hz with ⟨x, hxT, rfl⟩
    have h1 := (Finset.mem_filter.mp (hsub hxT)).2 k
    rwa [h0fin] at h1
  · intro hall x hxT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
    rw [h0fin]
    exact hall (vEquiv d L K (Sum.inl (0, x))) (Finset.mem_image.mpr ⟨x, hxT, rfl⟩) r

/-- Cyclic slice shift on `Fin (nS d L K)` by `k` slices (each slice has length `nE d L`). -/
def shiftEdgeIdx (hd : 0 < d) (k : Fin K) : Equiv.Perm (Fin (nS d L K)) where
  toFun ℓ := ⟨(ℓ.val + k.val * nE d L) % nS d L K, Nat.mod_lt _ (nS_pos d L K hd (Nat.pos_of_ne_zero (by
    intro h0; subst h0; exact Fin.elim0 k)))⟩
  invFun ℓ := ⟨(ℓ.val + (K - k.val) * nE d L) % nS d L K, Nat.mod_lt _ (nS_pos d L K hd (Nat.pos_of_ne_zero (by
    intro h0; subst h0; exact Fin.elim0 k)))⟩
  left_inv ℓ := by
    apply Fin.ext
    simp only
    have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have h1 : (ℓ.val + k.val * nE d L) % nS d L K + (K - k.val) * nE d L ≡
        ℓ.val + k.val * nE d L + (K - k.val) * nE d L [MOD nS d L K] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : ℓ.val + k.val * nE d L + (K - k.val) * nE d L = ℓ.val + nS d L K := by
      unfold nS
      have hk := le_of_lt k.isLt
      have : k.val * nE d L + (K - k.val) * nE d L = K * nE d L := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hk]
      omega
    rw [h2] at h1
    rw [Nat.ModEq] at h1
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt]
  right_inv ℓ := by
    apply Fin.ext
    simp only
    have h1 : (ℓ.val + (K - k.val) * nE d L) % nS d L K + k.val * nE d L ≡
        ℓ.val + (K - k.val) * nE d L + k.val * nE d L [MOD nS d L K] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : ℓ.val + (K - k.val) * nE d L + k.val * nE d L = ℓ.val + nS d L K := by
      unfold nS
      have hk := le_of_lt k.isLt
      have : (K - k.val) * nE d L + k.val * nE d L = K * nE d L := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk]
      omega
    rw [h2] at h1
    rw [Nat.ModEq] at h1
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt]

lemma edgeAt_shiftEdgeIdx (hd : 0 < d) (k : Fin K) (ℓ : Fin (nS d L K)) :
    edgeAt d L K hd (shiftEdgeIdx d L K hd k ℓ) = edgeAt d L K hd ℓ := by
  unfold edgeAt shiftEdgeIdx
  congr 1; apply Fin.ext
  have hdvd : nE d L ∣ nS d L K := ⟨K, mul_comm _ _⟩
  show ((ℓ.val + k.val * nE d L) % nS d L K) % nE d L = ℓ.val % nE d L
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]

lemma torusPerm_comp_shiftEdgeIdx (hd : 0 < d) (k : Fin K) (ωE : Fin (nS d L K) → Bool) :
    torusPerm d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) =
      torusPermSlice d L K hd ωE k := by
  set a := k.val * nE d L
  set b := nS d L K - a
  have ha_le : a ≤ nS d L K := by unfold a nS; exact Nat.mul_le_mul_right _ (le_of_lt k.isLt)
  have hba : b + a = nS d L K := Nat.sub_add_cancel ha_le
  have hpart1 : ∀ r : ℕ, r ≤ b →
      torusPermRange d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) 0 r =
      torusPermRange d L K hd ωE a (a + r) := by
    intro r
    induction r with
    | zero => intro _; simp [torusPermRange_self]
    | succ r ih =>
      intro hr
      have hrlt : r < nS d L K := by omega
      have harlt : a + r < nS d L K := by omega
      rw [torusPermRange_succ d L K hd _ (Nat.zero_le _) hrlt,
        show a + (r + 1) = a + r + 1 by omega,
        torusPermRange_succ d L K hd ωE (by omega) harlt, ih (by omega)]
      congr 1
      have hidx : shiftEdgeIdx d L K hd k ⟨r, hrlt⟩ = ⟨a + r, harlt⟩ := by
        apply Fin.ext
        show (r + a) % nS d L K = a + r
        rw [add_comm, Nat.mod_eq_of_lt harlt]
      have hedge : edgeAt d L K hd ⟨r, hrlt⟩ = edgeAt d L K hd ⟨a + r, harlt⟩ := by
        rw [← hidx, edgeAt_shiftEdgeIdx]
      unfold layerSwap
      dsimp only
      simp only [hedge, hidx]
  have hpart2 : ∀ r : ℕ, r ≤ a →
      torusPermRange d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) b (b + r) =
      torusPermRange d L K hd ωE 0 r := by
    intro r
    induction r with
    | zero => intro _; simp [torusPermRange_self]
    | succ r ih =>
      intro hr
      have hbrlt : b + r < nS d L K := by omega
      have hrlt : r < nS d L K := by omega
      rw [show b + (r + 1) = b + r + 1 by omega,
        torusPermRange_succ d L K hd _ (by omega) hbrlt,
        torusPermRange_succ d L K hd ωE (Nat.zero_le _) hrlt, ih (by omega)]
      congr 1
      have hidx : shiftEdgeIdx d L K hd k ⟨b + r, hbrlt⟩ = ⟨r, hrlt⟩ := by
        apply Fin.ext
        have hsum : b + r + a = r + nS d L K := by omega
        simp [shiftEdgeIdx, a, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
      have hedge : edgeAt d L K hd ⟨b + r, hbrlt⟩ = edgeAt d L K hd ⟨r, hrlt⟩ := by
        rw [← hidx, edgeAt_shiftEdgeIdx]
      unfold layerSwap
      dsimp only
      simp only [hedge, hidx]
  unfold torusPerm torusPermSlice
  rw [← torusPermRange_mul d L K hd _ (Nat.zero_le b) (by omega) le_rfl]
  have h1 := hpart1 b le_rfl
  have h2 := hpart2 a le_rfl
  rw [show a + b = nS d L K by omega] at h1
  rw [hba] at h2
  rw [h1, h2]

private lemma sum_pinMass_subset_false (q : ℝ) (S : Finset (Tor d L)) :
    ∑ ωP : Tor d L → Bool, (if ∀ y ∈ S, ωP y = false then pinMass d L q ωP else 0) =
      (1 - q) ^ S.card := by
  have hterm : ∀ ωP : Tor d L → Bool,
      (if ∀ y ∈ S, ωP y = false then pinMass d L q ωP else 0) =
      ∏ y : Tor d L, if y ∈ S then (if ωP y = false then 1 - q else 0)
        else (if ωP y then q else 1 - q) := by
    intro ωP
    split_ifs with h
    · unfold pinMass
      refine Finset.prod_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp [hy, h y hy]
      · simp [hy]
    · push Not at h
      rcases h with ⟨y0, hy0, htrue⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ y0) ?_
      simp [hy0, htrue]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (y : Tor d L) (b : Bool) =>
    if y ∈ S then (if b = false then 1 - q else 0) else (if b then q else 1 - q))]
  have hfac : ∀ y : Tor d L,
      ∑ b : Bool, (if y ∈ S then (if b = false then 1 - q else 0) else (if b then q else 1 - q)) =
      if y ∈ S then 1 - q else 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [hy]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Exact Cyclic Slice-Shift Invariance**: `P(F ⊆ avoidSetE ω k)` is independent of `k : Fin K`. -/
theorem avoidSetE_slice_shift (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    (pE q : ℝ) (k : Fin K) (F : Finset (Tor d L)) :
    (∑ ω : Cfg d L K, if F ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0) =
    (∑ ω : Cfg d L K, if F ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) := by
  -- For fixed `ωE` and `k`, compute the inner sum over `ωP` = `(1 - q) ^ |orb(π^(k), F)|`.
  let orbOf : Equiv.Perm (Tor d L) → Finset (Tor d L) := fun π =>
    Finset.univ.filter (fun y => ∃ x ∈ F, ∃ m : ℕ, π^[m] x = y)
  have hinner : ∀ (ωE : Fin (nS d L K) → Bool) (k' : Fin K),
      (∑ ωP : Tor d L → Bool,
        if F ⊆ avoidSetE d L K hd (ωE, ωP) k' then pinMass d L q ωP else 0) =
      (1 - q) ^ (orbOf (torusPermSlice d L K hd ωE k')).card := by
    intro ωE k'
    set φ := torusPermRange d L K hd ωE (k'.val * nE d L) (nS d L K)
    set S := (orbOf (torusPermSlice d L K hd ωE k')).image φ
    have hcard : S.card = (orbOf (torusPermSlice d L K hd ωE k')).card :=
      Finset.card_image_of_injective _ φ.injective
    rw [← hcard, ← sum_pinMass_subset_false d L q S]
    refine Finset.sum_congr rfl fun ωP _ => ?_
    have hiff : F ⊆ avoidSetE d L K hd (ωE, ωP) k' ↔ ∀ z ∈ S, ωP z = false := by
      constructor
      · intro hsub z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨x, hxF, m, rfl⟩
        exact (avoidSetE_iff d L K hd hL (ωE, ωP) k' x).mp (hsub hxF) m
      · intro hall x hxF
        rw [avoidSetE_iff d L K hd hL (ωE, ωP) k' x]
        intro m
        apply hall
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxF, m, rfl⟩, rfl⟩
    exact if_congr hiff rfl rfl
  have hrew : ∀ k' : Fin K,
      (∑ ω : Cfg d L K, if F ⊆ avoidSetE d L K hd ω k' then cfgMass d L K pE q ω else 0) =
      ∑ ωE : Fin (nS d L K) → Bool,
        edgeMass d L K pE ωE * (1 - q) ^ (orbOf (torusPermSlice d L K hd ωE k')).card := by
    intro k'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ωE _ => ?_
    have h1 : ∀ ωP : Tor d L → Bool,
        (if F ⊆ avoidSetE d L K hd (ωE, ωP) k' then cfgMass d L K pE q (ωE, ωP) else 0) =
        edgeMass d L K pE ωE *
          (if F ⊆ avoidSetE d L K hd (ωE, ωP) k' then pinMass d L q ωP else 0) := by
      intro ωP; split_ifs <;> simp [cfgMass]
    simp_rw [h1, ← Finset.mul_sum, hinner]
  rw [hrew k, hrew ⟨0, hK⟩]
  -- Reindex the RHS `ωE ↦ ωE ∘ shiftEdgeIdx k`!
  let eShift : (Fin (nS d L K) → Bool) ≃ (Fin (nS d L K) → Bool) :=
    Equiv.arrowCongr (shiftEdgeIdx d L K hd k) (Equiv.refl Bool)
  conv_rhs => rw [← eShift.symm.sum_comp]
  refine Finset.sum_congr rfl fun ωE _ => ?_
  have hcomp : eShift.symm ωE = fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ) := rfl
  rw [hcomp]
  have hmass : edgeMass d L K pE (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) =
      edgeMass d L K pE ωE := by
    unfold edgeMass
    exact Equiv.prod_comp (shiftEdgeIdx d L K hd k) (fun ℓ => if ωE ℓ then pE else 1 - pE)
  have hperm : torusPermSlice d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) ⟨0, hK⟩ =
      torusPermSlice d L K hd ωE k := by
    have h0 : torusPermSlice d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) ⟨0, hK⟩ =
        torusPerm d L K hd (fun ℓ => ωE (shiftEdgeIdx d L K hd k ℓ)) := by
      unfold torusPermSlice torusPerm
      simp [torusPermRange_self]
    rw [h0, torusPerm_comp_shiftEdgeIdx]
  rw [hmass, hperm]

/-! ## Section 5: Return Rate, Exponential Moment Bound, and Avoidance Bound -/

def returnRate (hd : 0 < d) (pE q : ℝ) (T : Finset (Tor d L)) : ℝ :=
  (∑ x ∈ T, ∑ ω : Cfg d L K, if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0) /
    (T.card : ℝ)

lemma returnRate_nonneg (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : Finset (Tor d L)) :
    0 ≤ returnRate d L K hd pE q T := by
  unfold returnRate
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ω _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
  · exact le_rfl

/-- **Exponential Moment Bound** (from `TothSwitchPathEntropyAndAvoidance` + AM-GM):
`E[2^{|torusHits ω T|}] ≤ (1 + returnRate T)^{|T|}`. -/
theorem moment_torusHits_le (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (2 : ℝ) ^ (torusHits d L K hd ω T).card) ≤
      (1 + returnRate d L K hd pE q T) ^ T.card := by
  have hprob : ∀ j : Fin (nSw d L K), 0 ≤ swProb d L K pE q j ∧ swProb d L K pE q j ≤ 1 := by
    intro j; unfold swProb; cases (swEquiv d L K).symm j <;> exact ⟨by assumption, by assumption⟩
  have hsw := (Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    (nVert d L K) (nSw d L K) (basePerm d L K) (swA d L K hd) (swB d L K hd)
    (swProb d L K pE q) (allPins d L K T) (testPins d L K T)
    (swEndpoints_injective d L K hd hL) hprob (testPins_subset_allPins d L K T)).2.2.2.1
    (fun z => if z ∈ testPins d L K T then (2 : ℝ) else 1)
    (fun z => by split_ifs <;> norm_num)
  change (∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
      ∏ z ∈ testPins d L K T,
        if netNextPin d L K hd T b z ∈ testPins d L K T then (2 : ℝ) else 1) ≤
    ∏ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
      (if netNextPin d L K hd T b z ∈ testPins d L K T then (2 : ℝ) else 1) at hsw
  -- Translate LHS from `Bits` to `Cfg`:
  have hLHS : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (2 : ℝ) ^ (torusHits d L K hd ω T).card) =
      ∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
        ∏ z ∈ testPins d L K T, (if netNextPin d L K hd T b z ∈ testPins d L K T then (2 : ℝ) else 1) := by
    rw [← (cfgEquiv d L K).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [bitsMass_cfgEquiv]
    congr 1
    have hprod_img : (∏ z ∈ testPins d L K T,
        if netNextPin d L K hd T (cfgEquiv d L K ω) z ∈ testPins d L K T then (2 : ℝ) else 1) =
        ∏ x ∈ T,
        if netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T
          then (2 : ℝ) else 1 := by
      exact Finset.prod_image (fun x _ y _ h => by
        have := (vEquiv d L K).injective h; simpa using this)
    rw [hprod_img]
    have hprod : ∀ x ∈ T,
        (if netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T
          then (2 : ℝ) else 1) =
        (if x ∈ torusHits d L K hd ω T then (2 : ℝ) else 1) := fun x hx => by
      simp only [netNextPin_mem_testPins_iff d L K hd hL T ω hx]
    rw [Finset.prod_congr rfl hprod, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    congr 2
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun hx => ⟨(Finset.mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
  -- Translate RHS from `Bits` to `Cfg`:
  have hRHS : (∏ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
        (if netNextPin d L K hd T b z ∈ testPins d L K T then (2 : ℝ) else 1)) =
      ∏ x ∈ T, (1 + ∑ ω : Cfg d L K,
        if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0) := by
    have hprod_img : (∏ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
        (if netNextPin d L K hd T b z ∈ testPins d L K T then (2 : ℝ) else 1)) =
        ∏ x ∈ T, ∑ b : Bits (nSw d L K), bitsMass d L K pE q b *
        (if netNextPin d L K hd T b (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T
          then (2 : ℝ) else 1) :=
      Finset.prod_image (fun x _ y _ h => by
        have := (vEquiv d L K).injective h; simpa using this)
    rw [hprod_img]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [← (cfgEquiv d L K).sum_comp]
    have hterm : ∀ ω : Cfg d L K,
        bitsMass d L K pE q (cfgEquiv d L K ω) *
          (if netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T
            then (2 : ℝ) else 1) =
        cfgMass d L K pE q ω +
          (if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0) := fun ω => by
      rw [bitsMass_cfgEquiv]
      simp only [netNextPin_mem_testPins_iff d L K hd hL T ω hx]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, sum_cfgMass]
  rw [hLHS]
  refine le_trans hsw ?_
  rw [hRHS]
  -- Apply weighted AM-GM (`Real.geom_mean_le_arith_mean_weighted`) on `T`:
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hnonneg : ∀ x ∈ T,
      0 ≤ 1 + ∑ ω : Cfg d L K,
        if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0 := fun x _ => by
    have : 0 ≤ ∑ ω : Cfg d L K,
        if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0 :=
      Finset.sum_nonneg fun ω _ => by
        split_ifs
        · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
        · exact le_rfl
    linarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted T
    (fun _ => (T.card : ℝ)⁻¹)
    (fun x => 1 + ∑ ω : Cfg d L K,
      if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_pos.ne'])
    hnonneg
  have hsum_eq : (∑ x ∈ T, (T.card : ℝ)⁻¹ * (1 + ∑ ω : Cfg d L K,
      if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0)) =
      1 + returnRate d L K hd pE q T := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold returnRate
    field_simp [hcard_pos.ne']
  rw [hsum_eq] at hamgm
  have hprod_rpow : (∏ x ∈ T, (1 + ∑ ω : Cfg d L K,
      if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0)) ^ ((T.card : ℝ)⁻¹) =
      ∏ x ∈ T, (1 + ∑ ω : Cfg d L K,
        if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0) ^ ((T.card : ℝ)⁻¹) := by
    let f : Tor d L → ℝ := fun x => 1 + ∑ ω : Cfg d L K,
      if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0
    have hfin : ∀ S : Finset (Tor d L), (∀ x ∈ S, 0 ≤ f x) →
        (∏ x ∈ S, f x) ^ ((T.card : ℝ)⁻¹) = ∏ x ∈ S, (f x) ^ ((T.card : ℝ)⁻¹) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro hnn
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hnn a (Finset.mem_insert_self a S))
            (Finset.prod_nonneg fun x hx => hnn x (Finset.mem_insert_of_mem hx)),
          ih (fun x hx => hnn x (Finset.mem_insert_of_mem hx))]
    exact hfin T hnonneg
  rw [← hprod_rpow] at hamgm
  have hprod_nn : 0 ≤ ∏ x ∈ T, (1 + ∑ ω : Cfg d L K,
      if x ∈ torusHits d L K hd ω T then cfgMass d L K pE q ω else 0) :=
    Finset.prod_nonneg hnonneg
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm T.card
  rw [← Real.rpow_natCast _ T.card, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hcard_pos.ne',
    Real.rpow_one] at hpow
  exact hpow

/-- **Avoidance Probability Bound** (from `TothSwitchPathEntropyAndAvoidance` item 6):
`P(T ⊆ avoidSetE ω 0) ≤ (returnRate T)^{|T|}`. -/
theorem avoidSetE_prob_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) :
    (∑ ω : Cfg d L K, if T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) ≤
      (returnRate d L K hd pE q T) ^ T.card := by
  have hprob : ∀ j : Fin (nSw d L K), 0 ≤ swProb d L K pE q j ∧ swProb d L K pE q j ≤ 1 := by
    intro j; unfold swProb; cases (swEquiv d L K).symm j <;> exact ⟨by assumption, by assumption⟩
  have hTpins_ne : (testPins d L K T).Nonempty := hT.image _
  have hsw := (Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    (nVert d L K) (nSw d L K) (basePerm d L K) (swA d L K hd) (swB d L K hd)
    (swProb d L K pE q) (allPins d L K T) (testPins d L K T)
    (swEndpoints_injective d L K hd hL) hprob (testPins_subset_allPins d L K T)).2.2.2.2.2 hTpins_ne
  rw [card_testPins] at hsw
  change (∑ b : Bits (nSw d L K),
      if (testPins d L K T).image (netNextPin d L K hd T b) = testPins d L K T
      then bitsMass d L K pE q b else 0) ≤
    ((∑ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K),
      if netNextPin d L K hd T b z ∈ testPins d L K T then bitsMass d L K pE q b else 0) /
      (T.card : ℝ)) ^ T.card at hsw
  have hLHS : (∑ ω : Cfg d L K, if T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) =
      ∑ b : Bits (nSw d L K),
        if (testPins d L K T).image (netNextPin d L K hd T b) = testPins d L K T
        then bitsMass d L K pE q b else 0 := by
    rw [← (cfgEquiv d L K).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [bitsMass_cfgEquiv]
    simp only [avoidSetE_zero_subset_iff_image_eq d L K hd hL hK T ω]
  have hRHS : (∑ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K),
        if netNextPin d L K hd T b z ∈ testPins d L K T then bitsMass d L K pE q b else 0) /
        (T.card : ℝ) = returnRate d L K hd pE q T := by
    unfold returnRate
    congr 1
    have hsum_img : (∑ z ∈ testPins d L K T, ∑ b : Bits (nSw d L K),
        if netNextPin d L K hd T b z ∈ testPins d L K T then bitsMass d L K pE q b else 0) =
        ∑ x ∈ T, ∑ b : Bits (nSw d L K),
        if netNextPin d L K hd T b (vEquiv d L K (Sum.inl (0, x))) ∈ testPins d L K T
          then bitsMass d L K pE q b else 0 :=
      Finset.sum_image (fun x _ y _ h => by
        have := (vEquiv d L K).injective h; simpa using this)
    rw [hsum_img]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (cfgEquiv d L K).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [bitsMass_cfgEquiv]
    simp only [netNextPin_mem_testPins_iff d L K hd hL T ω hx]
  rw [hLHS, ← hRHS]
  exact hsw

theorem avoidSetE_prob_continuous (hd : 0 < d) (hK : 0 < K) (pE : ℝ) (T : Finset (Tor d L)) :
    Continuous (fun q : ℝ =>
      ∑ ω : Cfg d L K, if T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) := by
  refine continuous_finsetSum _ fun ω _ => ?_
  by_cases h : T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩
  · simp only [h, ↓reduceIte]
    unfold cfgMass pinMass
    refine continuous_const.mul (continuous_finsetProd _ fun v _ => ?_)
    cases ω.2 v
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem avoidSetE_prob_at_one (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    (pE : ℝ) (T : Finset (Tor d L)) (hT : T.Nonempty) :
    (∑ ω : Cfg d L K, if T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE 1 ω else 0) = 0 := by
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hsub
  · rcases hT with ⟨x, hxT⟩
    have h0 := (avoidSetE_zero_iff d L K hd hL hK ω x).mp (hsub hxT) 0
    simp only [zero_add, Function.iterate_one] at h0
    unfold cfgMass pinMass
    have hprod0 : (∏ v : Tor d L, if ω.2 v then (1 : ℝ) else 1 - 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (torusPerm d L K hd ω.1 x)) ?_
      simp [h0]
    rw [hprod0, mul_zero]
  · rfl

end LayeredNetwork

end TothCapstone

end

