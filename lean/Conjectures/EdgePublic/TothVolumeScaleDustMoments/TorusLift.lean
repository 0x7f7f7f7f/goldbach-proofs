import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ReturnKernelX
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.MatExpLimit
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ExposureKernel
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ExposureEnergy

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-! ### Section 1: Torus metric `zdelta`, `rhoT`, lattice reduction `redZ`, and canonical lift `liftAround` -/

/-- Raw modular coordinate gap on `ZMod (l + 3)` (matching `TothAdaptiveMultisourceFlowsAndDuality`). -/
def zdelta (l : ℕ) (u v : ZMod (l + 3)) : ℕ := ((u.val : ℤ) - (v.val : ℤ)).natAbs

/-- Circular coordinate distance on `ZMod (l + 3)`. -/
def circDist (l : ℕ) (u v : ZMod (l + 3)) : ℕ :=
  min (zdelta l u v) ((l + 3) - zdelta l u v)

/-- Torus `ℓ∞` metric on `X d l = Fin d → ZMod (l + 3)` (definitionally equal to `ρT` in `TothAdaptiveMultisourceFlowsAndDuality`). -/
noncomputable def rhoT (d l : ℕ) (x y : X d l) : ℝ :=
  ‖fun j : Fin d => (min (zdelta l (x j) (y j)) ((l + 3) - zdelta l (x j) (y j)) : ℝ)‖

/-- Reduction map `(Fin d → ℤ) → X d l`. -/
def redZ (d l : ℕ) (z : Fin d → ℤ) : X d l := fun j => (z j : ZMod (l + 3))

/-- Lattice `ℓ∞` metric on `Fin d → ℤ`. -/
noncomputable def rhoZ (d : ℕ) (x y : Fin d → ℤ) : ℝ :=
  ‖fun j : Fin d => (x j : ℝ) - (y j : ℝ)‖

/-- Torus `ℓ∞` ball of radius `A` around `x₀`. -/
noncomputable def ballT (d l : ℕ) (x₀ : X d l) (A : ℝ) : Finset (X d l) :=
  Finset.univ.filter fun x => rhoT d l x x₀ ≤ A

/-- Canonical coordinate lift of `u : ZMod (l + 3)` centered near `a : ℤ`. -/
def liftCoord (l : ℕ) (a : ℤ) (u : ZMod (l + 3)) : ℤ :=
  let r : ℕ := (u - (a : ZMod (l + 3))).val
  if 2 * r ≤ l + 3 then a + (r : ℤ) else a + (r : ℤ) - ((l + 3 : ℕ) : ℤ)

/-- Canonical lift of `x : X d l` into `Fin d → ℤ` centered near `z₀`. -/
def liftAround (d l : ℕ) (z₀ : Fin d → ℤ) (x : X d l) : Fin d → ℤ :=
  fun j => liftCoord l (z₀ j) (x j)

/-- Lifted finset around `z₀`. -/
noncomputable def liftSet (d l : ℕ) (z₀ : Fin d → ℤ) (B : Finset (X d l)) : Finset (Fin d → ℤ) :=
  B.image (liftAround d l z₀)

lemma zdelta_self (l : ℕ) (u : ZMod (l + 3)) : zdelta l u u = 0 := by
  simp [zdelta]

lemma zdelta_symm (l : ℕ) (u v : ZMod (l + 3)) : zdelta l u v = zdelta l v u := by
  unfold zdelta
  rw [← Int.natAbs_neg, neg_sub]

lemma zdelta_lt (l : ℕ) (u v : ZMod (l + 3)) : zdelta l u v < l + 3 := by
  unfold zdelta
  have hu := u.val_lt
  have hv := v.val_lt
  omega

lemma circDist_self (l : ℕ) (u : ZMod (l + 3)) : circDist l u u = 0 := by
  simp [circDist, zdelta_self]

lemma circDist_symm (l : ℕ) (u v : ZMod (l + 3)) : circDist l u v = circDist l v u := by
  simp [circDist, zdelta_symm]

lemma circDist_eq_val_diff (l : ℕ) (u v : ZMod (l + 3)) :
    circDist l u v = min (u - v).val ((l + 3) - (u - v).val) := by
  have hu := u.val_lt
  have hv := v.val_lt
  have hsub : (u - v).val = if v.val ≤ u.val then u.val - v.val else u.val + (l + 3) - v.val := by
    have h1 : (u - v).val = (u.val + (l + 3 - v.val)) % (l + 3) := by
      have hneg : (-v).val = (l + 3 - v.val) % (l + 3) := by
        by_cases hv0 : v.val = 0
        · have hvz : v = 0 := (ZMod.val_eq_zero v).mp hv0
          subst hvz; simp
        · rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
      rw [sub_eq_add_neg, ZMod.val_add, hneg, Nat.add_mod_mod]
    rw [h1]
    split_ifs with hle
    · have : u.val + (l + 3 - v.val) = (l + 3) + (u.val - v.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : u.val + (l + 3 - v.val) = u.val + (l + 3) - v.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  unfold circDist zdelta
  rw [hsub]
  split_ifs with hle <;> omega

lemma circDist_triangle (l : ℕ) (u v w : ZMod (l + 3)) :
    circDist l u w ≤ circDist l u v + circDist l v w := by
  unfold circDist zdelta
  have hu := u.val_lt
  have hv := v.val_lt
  have hw := w.val_lt
  omega

lemma circDist_add_one (l : ℕ) (u : ZMod (l + 3)) :
    circDist l (u + 1) u = 1 := by
  rw [circDist_eq_val_diff]
  have : Fact (1 < l + 3) := ⟨by omega⟩
  have h1 : (u + 1 - u).val = 1 := by
    rw [add_sub_cancel_left]
    exact ZMod.val_one (l + 3)
  rw [h1]
  omega

lemma rhoT_eq_circDist (d l : ℕ) (x y : X d l) :
    rhoT d l x y = ‖fun j : Fin d => (circDist l (x j) (y j) : ℝ)‖ := by
  unfold rhoT circDist
  congr 1; funext j
  rw [Nat.cast_min, Nat.cast_sub (zdelta_lt l (x j) (y j)).le]; push_cast; rfl

lemma rhoT_nonneg (d l : ℕ) (x y : X d l) : 0 ≤ rhoT d l x y := norm_nonneg _

lemma rhoT_self (d l : ℕ) (x : X d l) : rhoT d l x x = 0 := by
  rw [rhoT_eq_circDist]
  have h : (fun j : Fin d => (circDist l (x j) (x j) : ℝ)) = 0 := by
    funext j; simp [circDist_self]
  rw [h, norm_zero]

lemma rhoT_symm (d l : ℕ) (x y : X d l) : rhoT d l x y = rhoT d l y x := by
  unfold rhoT
  congr 1; funext j; simp [zdelta_symm]

lemma rhoT_le_iff {d l : ℕ} {x y : X d l} {r : ℝ} (hr : 0 ≤ r) :
    rhoT d l x y ≤ r ↔ ∀ j : Fin d, (circDist l (x j) (y j) : ℝ) ≤ r := by
  rw [rhoT_eq_circDist, pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

lemma rhoT_triangle (d l : ℕ) (x y z : X d l) :
    rhoT d l x z ≤ rhoT d l x y + rhoT d l y z := by
  rw [rhoT_le_iff (add_nonneg (rhoT_nonneg d l x y) (rhoT_nonneg d l y z))]
  intro j
  have h1 : (circDist l (x j) (y j) : ℝ) ≤ rhoT d l x y :=
    (rhoT_le_iff (rhoT_nonneg d l x y)).mp le_rfl j
  have h2 : (circDist l (y j) (z j) : ℝ) ≤ rhoT d l y z :=
    (rhoT_le_iff (rhoT_nonneg d l y z)).mp le_rfl j
  have htri : (circDist l (x j) (z j) : ℝ) ≤ (circDist l (x j) (y j) : ℝ) + (circDist l (y j) (z j) : ℝ) := by
    exact_mod_cast circDist_triangle l (x j) (y j) (z j)
  linarith

lemma rhoT_tip_le_one (d l : ℕ) (e : E d l) : rhoT d l (tip e) e.1 ≤ 1 := by
  rw [rhoT_le_iff zero_le_one]
  intro j
  unfold tip
  by_cases hj : j = e.2
  · subst hj; simp [circDist_add_one]
  · simp [hj, circDist_self]

lemma rhoT_step_le_one (d l : ℕ) (e : E d l) (x : X d l) :
    rhoT d l (step d l e x) x ≤ 1 := by
  unfold step
  by_cases h1 : x = e.1
  · subst h1; simp [Equiv.swap_apply_left, rhoT_tip_le_one]
  · by_cases h2 : x = tip e
    · subst h2; rw [Equiv.swap_apply_right, rhoT_symm]; exact rhoT_tip_le_one d l e
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, rhoT_self]; exact zero_le_one

lemma rhoZ_nonneg (d : ℕ) (x y : Fin d → ℤ) : 0 ≤ rhoZ d x y := norm_nonneg _

lemma rhoZ_self (d : ℕ) (x : Fin d → ℤ) : rhoZ d x x = 0 := by
  unfold rhoZ
  have h : (fun j : Fin d => (x j : ℝ) - (x j : ℝ)) = 0 := funext fun j => sub_self _
  rw [h, norm_zero]

lemma rhoZ_symm (d : ℕ) (x y : Fin d → ℤ) : rhoZ d x y = rhoZ d y x :=
  norm_sub_rev (fun j => (x j : ℝ)) (fun j => (y j : ℝ))

lemma rhoZ_le_iff {d : ℕ} {x y : Fin d → ℤ} {r : ℝ} (hr : 0 ≤ r) :
    rhoZ d x y ≤ r ↔ ∀ j : Fin d, |(x j : ℝ) - (y j : ℝ)| ≤ r := by
  unfold rhoZ
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

lemma liftCoord_cast (l : ℕ) (a : ℤ) (u : ZMod (l + 3)) :
    ((liftCoord l a u : ℤ) : ZMod (l + 3)) = u := by
  unfold liftCoord
  set r : ℕ := (u - (a : ZMod (l + 3))).val
  have hr : ((r : ℕ) : ZMod (l + 3)) = u - (a : ZMod (l + 3)) := ZMod.natCast_zmod_val _
  dsimp only
  split_ifs
  · push_cast; rw [hr]; ring
  · have hmod : (((l + 3 : ℕ) : ℤ) : ZMod (l + 3)) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_self]
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, hr, hmod]; ring

lemma redZ_liftAround (d l : ℕ) (z₀ : Fin d → ℤ) (x : X d l) :
    redZ d l (liftAround d l z₀ x) = x := by
  funext j; exact liftCoord_cast l (z₀ j) (x j)

lemma liftCoord_sub_abs (l : ℕ) (a : ℤ) (u : ZMod (l + 3)) :
    |(liftCoord l a u : ℝ) - (a : ℝ)| = (circDist l u (a : ZMod (l + 3)) : ℝ) := by
  rw [circDist_eq_val_diff]
  unfold liftCoord
  set r : ℕ := (u - (a : ZMod (l + 3))).val
  have hlt : r < l + 3 := ZMod.val_lt _
  dsimp only
  split_ifs with hle
  · have hmin : min r (l + 3 - r) = r := min_eq_left (by omega)
    rw [hmin]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg r)]
  · have hmin : min r (l + 3 - r) = l + 3 - r := min_eq_right (by omega)
    rw [hmin]
    have hsub : ((l + 3 - r : ℕ) : ℝ) = ((l + 3 : ℕ) : ℝ) - (r : ℝ) := Nat.cast_sub hlt.le
    rw [hsub]
    push_cast
    have hneg : (a : ℝ) + (r : ℝ) - ((l : ℝ) + 3) - (a : ℝ) = -(((l : ℝ) + 3) - (r : ℝ)) := by ring
    rw [hneg, abs_neg, abs_of_nonneg (by
      have : (r : ℝ) ≤ (l : ℝ) + 3 := by exact_mod_cast hlt.le
      linarith)]

lemma rhoZ_liftAround (d l : ℕ) (z₀ : Fin d → ℤ) (x : X d l) :
    rhoZ d (liftAround d l z₀ x) z₀ = rhoT d l x (redZ d l z₀) := by
  rw [rhoT_eq_circDist]
  unfold rhoZ liftAround redZ
  simp only [Pi.norm_def]
  congr 1; apply Finset.sup_congr rfl fun j _ => ?_
  ext
  simp only [coe_nnNorm, Real.norm_eq_abs, liftCoord_sub_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

lemma circDist_intCast_le_abs (l : ℕ) (k : ℤ) :
    (circDist l (k : ZMod (l + 3)) 0 : ℝ) ≤ |(k : ℝ)| := by
  have hcast : (circDist l (k : ZMod (l + 3)) 0 : ℤ) ≤ |k| := by
    have hmod : ((k : ZMod (l + 3)).val : ℤ) = k % (l + 3 : ℤ) := by
      rw [ZMod.val_intCast]; rfl
    have h0 : 0 ≤ k % (l + 3 : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (l + 3 : ℤ) < (l + 3 : ℤ) := Int.emod_lt_of_pos k (by omega)
    unfold circDist zdelta
    simp only [ZMod.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
    have hmin : ((min (k : ZMod (l + 3)).val (l + 3 - (k : ZMod (l + 3)).val) : ℕ) : ℤ) =
        min (k % (l + 3 : ℤ)) ((l + 3 : ℤ) - k % (l + 3 : ℤ)) := by
      have hle : (k : ZMod (l + 3)).val ≤ l + 3 := (ZMod.val_lt _).le
      rw [Nat.cast_min, Nat.cast_sub hle, hmod]; push_cast; rfl
    rw [hmin]
    set q := k / (l + 3 : ℤ)
    set r := k % (l + 3 : ℤ)
    have hq : k = (l + 3 : ℤ) * q + r := by
      change k = (l + 3 : ℤ) * (k / (l + 3 : ℤ)) + k % (l + 3 : ℤ)
      rw [Int.emod_def]; ring
    rcases le_or_gt 0 q with hq0 | hq0
    · have hk0 : 0 ≤ k := by nlinarith
      rw [abs_of_nonneg hk0]
      exact (min_le_left _ _).trans (by nlinarith)
    · have hk0 : k ≤ 0 := by nlinarith
      rw [abs_of_nonpos hk0]
      exact (min_le_right _ _).trans (by nlinarith)
  exact_mod_cast hcast

lemma rhoT_redZ_le_rhoZ (d l : ℕ) (x y : Fin d → ℤ) :
    rhoT d l (redZ d l x) (redZ d l y) ≤ rhoZ d x y := by
  rw [rhoT_eq_circDist]
  refine (pi_norm_le_iff_of_nonneg (rhoZ_nonneg d x y)).2 fun j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : circDist l (redZ d l x j) (redZ d l y j) =
      circDist l ((x j - y j : ℤ) : ZMod (l + 3)) 0 := by
    rw [circDist_eq_val_diff, circDist_eq_val_diff]
    simp [redZ, Int.cast_sub]
  rw [h1]
  have h2 := circDist_intCast_le_abs l (x j - y j)
  have h3 : ‖(x j : ℝ) - (y j : ℝ)‖ ≤ rhoZ d x y :=
    norm_le_pi_norm (fun i => (x i : ℝ) - (y i : ℝ)) j
  rw [Real.norm_eq_abs] at h3
  have h2' : (circDist l ((x j - y j : ℤ) : ZMod (l + 3)) 0 : ℝ) ≤ |(x j : ℝ) - (y j : ℝ)| := by
    simpa only [Int.cast_sub] using h2
  exact h2'.trans h3

lemma card_filter_liftSet_le (d l : ℕ) (z₀ z : Fin d → ℤ) (B : Finset (X d l)) (r : ℝ) :
    ((liftSet d l z₀ B).filter (fun y => rhoZ d y z ≤ r)).card ≤
      (B.filter (fun w => rhoT d l w (redZ d l z) ≤ r)).card := by
  refine Finset.card_le_card_of_injOn (redZ d l) ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, liftSet, Finset.mem_image] at hy ⊢
    rcases hy.1 with ⟨w, hwB, rfl⟩
    rw [redZ_liftAround]
    refine ⟨hwB, ?_⟩
    calc rhoT d l w (redZ d l z)
        = rhoT d l (redZ d l (liftAround d l z₀ w)) (redZ d l z) := by rw [redZ_liftAround]
      _ ≤ rhoZ d (liftAround d l z₀ w) z := rhoT_redZ_le_rhoZ d l _ _
      _ ≤ r := hy.2
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, liftSet, Finset.mem_image] at hy₁ hy₂
    rcases hy₁.1 with ⟨w₁, _, rfl⟩
    rcases hy₂.1 with ⟨w₂, _, rfl⟩
    rw [redZ_liftAround, redZ_liftAround] at heq
    subst heq; rfl

lemma liftCoord_redZ (l : ℕ) {a b : ℤ} (h : |(b : ℝ) - (a : ℝ)| < ((l + 3 : ℕ) : ℝ) / 2) :
    liftCoord l a (b : ZMod (l + 3)) = b := by
  have h2 : 2 * (b - a).natAbs < l + 3 := by
    have habs : ((b - a).natAbs : ℝ) = |(b : ℝ) - (a : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    have : ((2 * (b - a).natAbs : ℕ) : ℝ) < ((l + 3 : ℕ) : ℝ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast this
  unfold liftCoord
  have hcast : ((b : ZMod (l + 3)) - (a : ZMod (l + 3))) = ((b - a : ℤ) : ZMod (l + 3)) := by push_cast; rfl
  rw [hcast]
  by_cases hge : a ≤ b
  · set k : ℕ := (b - a).toNat
    have hk_eq : (b - a : ℤ) = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hk_lt : 2 * k < l + 3 := by omega
    have hval : (((b - a : ℤ) : ZMod (l + 3))).val = k := by
      rw [hk_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval, ite_eq_left (by omega)]
    omega
  · set k : ℕ := (a - b).toNat
    have hk_pos : 0 < k := by omega
    have hk_lt : 2 * k < l + 3 := by omega
    have hk_eq : (b - a : ℤ) = -((k : ℤ)) := by omega
    have hval : (((b - a : ℤ) : ZMod (l + 3))).val = l + 3 - k := by
      have hsub : ((b - a : ℤ) : ZMod (l + 3)) = (((l + 3 - k : ℕ) : ℕ) : ZMod (l + 3)) := by
        rw [hk_eq, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval, ite_eq_right (by omega)]
    omega

lemma liftAround_redZ {d l : ℕ} {z₀ z : Fin d → ℤ}
    (h : rhoZ d z z₀ < ((l + 3 : ℕ) : ℝ) / 2) :
    liftAround d l z₀ (redZ d l z) = z := by
  funext j
  apply liftCoord_redZ
  have h1 : |(z j : ℝ) - (z₀ j : ℝ)| ≤ rhoZ d z z₀ := by
    have := norm_le_pi_norm (fun i : Fin d => (z i : ℝ) - (z₀ i : ℝ)) j
    rw [Real.norm_eq_abs] at this
    exact this
  linarith

lemma rhoZ_liftAround_eq_rhoT {d l : ℕ} {z₀ : Fin d → ℤ} {x y : X d l}
    (h : rhoT d l x (redZ d l z₀) + rhoT d l y (redZ d l z₀) < ((l + 3 : ℕ) : ℝ) / 2) :
    rhoZ d (liftAround d l z₀ x) (liftAround d l z₀ y) = rhoT d l x y := by
  have hx := rhoZ_liftAround d l z₀ x
  have hy := rhoZ_liftAround d l z₀ y
  have hdiff_lt : rhoZ d (liftAround d l z₀ x) (liftAround d l z₀ y) < ((l + 3 : ℕ) : ℝ) / 2 := by
    have htri : rhoZ d (liftAround d l z₀ x) (liftAround d l z₀ y) ≤
        rhoZ d (liftAround d l z₀ x) z₀ + rhoZ d (liftAround d l z₀ y) z₀ := by
      have := norm_sub_le_norm_sub_add_norm_sub (fun j => (liftAround d l z₀ x j : ℝ))
        (fun j => (z₀ j : ℝ)) (fun j => (liftAround d l z₀ y j : ℝ))
      rw [norm_sub_rev (fun j => (z₀ j : ℝ))] at this
      exact this
    linarith
  have hlift : liftAround d l (liftAround d l z₀ y) x = liftAround d l z₀ x := by
    have h1 := liftAround_redZ hdiff_lt
    rwa [redZ_liftAround] at h1
  rw [← hlift, rhoZ_liftAround, redZ_liftAround]

lemma mem_liftSet_iff {d l : ℕ} {z₀ z : Fin d → ℤ} {B : Finset (X d l)}
    (h : rhoZ d z z₀ < ((l + 3 : ℕ) : ℝ) / 2) :
    z ∈ liftSet d l z₀ B ↔ redZ d l z ∈ B := by
  unfold liftSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [redZ_liftAround]
  · intro hz
    exact ⟨redZ d l z, hz, liftAround_redZ h⟩

lemma redZ_update_add_one (d l : ℕ) (z : Fin d → ℤ) (j : Fin d) :
    redZ d l (Function.update z j (z j + 1)) = tip (redZ d l z, j) := by
  funext i
  unfold redZ tip
  by_cases hi : i = j
  · subst hi; simp [Function.update_self]
  · simp [hi]

/-- Exact lattice-vs-torus energy and `L¹`/`L²` identity under the canonical lift around `z₀`. -/
lemma holeEnergy_eq_latticeEnergy {d l : ℕ} {z₀ : Fin d → ℤ} {A : ℝ}
    (hA0 : 0 ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    (B : Finset (X d l)) (v : X d l → ℝ)
    (hvB : ∀ x ∈ B, v x = 0)
    (hvA : ∀ x : X d l, x ∉ ballT d l (redZ d l z₀) A → v x = 0) :
    let vZ : (Fin d → ℤ) → ℝ := fun z => if rhoZ d z z₀ ≤ A then v (redZ d l z) else 0
    let BZ : Finset (Fin d → ℤ) := liftSet d l z₀ B
    (Function.support vZ).Finite ∧
    (∀ z ∈ BZ, vZ z = 0) ∧
    (∀ z : Fin d → ℤ, A < rhoZ d z z₀ → vZ z = 0) ∧
    (∑' z : Fin d → ℤ, |vZ z| ^ 2) = ipX v v ∧
    (∑' z : Fin d → ℤ, |vZ z|) = (∑ x : X d l, |v x|) ∧
    (∑' e : (Fin d → ℤ) × Fin d,
      if e.1 ∉ BZ ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ BZ
      then (vZ (Function.update e.1 e.2 (e.1 e.2 + 1)) - vZ e.1) ^ 2 else 0) =
      holeEnergy d l B v := by
  intro vZ BZ
  have hA_half : A + 1 < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
  let cubeA : Finset (Fin d → ℤ) := (ballT d l (redZ d l z₀) A).image (liftAround d l z₀)
  let cubeA1 : Finset (Fin d → ℤ) := (ballT d l (redZ d l z₀) (A + 1)).image (liftAround d l z₀)
  have hmem_cubeA (z : Fin d → ℤ) : z ∈ cubeA ↔ rhoZ d z z₀ ≤ A := by
    simp only [cubeA, Finset.mem_image, ballT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [rhoZ_liftAround]
    · intro hz
      refine ⟨redZ d l z, ?_, liftAround_redZ (by linarith)⟩
      rw [← rhoZ_liftAround, liftAround_redZ (by linarith)]; exact hz
  have hmem_cubeA1 (z : Fin d → ℤ) : z ∈ cubeA1 ↔ rhoZ d z z₀ ≤ A + 1 := by
    simp only [cubeA1, Finset.mem_image, ballT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [rhoZ_liftAround]
    · intro hz
      refine ⟨redZ d l z, ?_, liftAround_redZ (by linarith)⟩
      rw [← rhoZ_liftAround, liftAround_redZ (by linarith)]; exact hz
  have hlift_inj : Function.Injective (liftAround d l z₀) :=
    Function.LeftInverse.injective (redZ_liftAround d l z₀)
  have hfin : (Function.support vZ).Finite := by
    refine (cubeA.finite_toSet).subset fun z hz => ?_
    rw [Finset.mem_coe, hmem_cubeA]
    by_contra hgt
    exact hz (by simp [vZ, hgt])
  have hvZ_B : ∀ z ∈ BZ, vZ z = 0 := by
    intro z hz
    dsimp only [vZ]
    split_ifs with hle
    · exact hvB _ ((mem_liftSet_iff (by linarith)).mp hz)
    · rfl
  have hvZ_A : ∀ z : Fin d → ℤ, A < rhoZ d z z₀ → vZ z = 0 := fun z hz => by
    simp [vZ, not_le.mpr hz]
  have hL2 : (∑' z : Fin d → ℤ, |vZ z| ^ 2) = ipX v v := by
    rw [tsum_eq_sum (s := cubeA) (fun z hz => by
      have hgt : ¬ rhoZ d z z₀ ≤ A := mt (hmem_cubeA z).mpr hz
      simp [vZ, hgt])]
    rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
    unfold ipX
    rw [← Finset.sum_subset (Finset.subset_univ (ballT d l (redZ d l z₀) A))
      (fun x _ hx => by simp [hvA x hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : rhoZ d (liftAround d l z₀ x) z₀ ≤ A := by
      rw [rhoZ_liftAround]; exact (Finset.mem_filter.mp hx).2
    simp [vZ, hle, redZ_liftAround, sq]
  have hL1 : (∑' z : Fin d → ℤ, |vZ z|) = ∑ x : X d l, |v x| := by
    rw [tsum_eq_sum (s := cubeA) (fun z hz => by
      have hgt : ¬ rhoZ d z z₀ ≤ A := mt (hmem_cubeA z).mpr hz
      simp [vZ, hgt])]
    rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
    rw [← Finset.sum_subset (Finset.subset_univ (ballT d l (redZ d l z₀) A))
      (fun x _ hx => by simp [hvA x hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : rhoZ d (liftAround d l z₀ x) z₀ ≤ A := by
      rw [rhoZ_liftAround]; exact (Finset.mem_filter.mp hx).2
    simp [vZ, hle, redZ_liftAround]
  have hEn : (∑' e : (Fin d → ℤ) × Fin d,
      if e.1 ∉ BZ ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ BZ
      then (vZ (Function.update e.1 e.2 (e.1 e.2 + 1)) - vZ e.1) ^ 2 else 0) =
      holeEnergy d l B v := by
    let edgeFin : Finset ((Fin d → ℤ) × Fin d) := cubeA1 ×ˢ Finset.univ
    have hstep_dist (z : Fin d → ℤ) (j : Fin d) :
        rhoZ d (Function.update z j (z j + 1)) z ≤ 1 := by
      rw [rhoZ_le_iff zero_le_one]
      intro i
      by_cases hi : i = j
      · subst hi; simp [Function.update_self]
      · simp [Function.update_of_ne hi]
    have hrhoZ_tri (a b c : Fin d → ℤ) : rhoZ d a c ≤ rhoZ d a b + rhoZ d b c :=
      norm_sub_le_norm_sub_add_norm_sub (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ))
    rw [tsum_eq_sum (s := edgeFin) (fun e he => by
      have hnot : ¬ rhoZ d e.1 z₀ ≤ A + 1 := by
        intro hle; exact he (Finset.mem_product.mpr ⟨(hmem_cubeA1 e.1).mpr hle, Finset.mem_univ _⟩)
      have hgt1 : A < rhoZ d e.1 z₀ := by linarith
      have hgt2 : A < rhoZ d (Function.update e.1 e.2 (e.1 e.2 + 1)) z₀ := by
        have htri := hrhoZ_tri e.1 (Function.update e.1 e.2 (e.1 e.2 + 1)) z₀
        have hs : rhoZ d e.1 (Function.update e.1 e.2 (e.1 e.2 + 1)) ≤ 1 := by
          rw [rhoZ_symm]; exact hstep_dist e.1 e.2
        linarith
      simp [hvZ_A _ hgt1, hvZ_A _ hgt2])]
    -- Match `edgeFin` bijectively with `(ballT (A + 1)) ×ˢ univ` on the torus!
    let φ : E d l → (Fin d → ℤ) × Fin d := fun e => (liftAround d l z₀ e.1, e.2)
    have hφ_inj : Function.Injective φ := fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (hlift_inj h1) h2
    have himg : ((ballT d l (redZ d l z₀) (A + 1)) ×ˢ (Finset.univ : Finset (Fin d))).image φ = edgeFin := by
      ext ⟨z, j⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, edgeFin, cubeA1, φ, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, j'⟩, hx, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨(x, j), hx, rfl, rfl⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h => hφ_inj h)]
    unfold holeEnergy
    rw [← Finset.sum_subset (Finset.subset_univ ((ballT d l (redZ d l z₀) (A + 1)) ×ˢ Finset.univ))
      (fun e _ he => by
        have hnot1 : e.1 ∉ ballT d l (redZ d l z₀) (A + 1) := fun h1 =>
          he (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩)
        have hgt1 : A + 1 < rhoT d l e.1 (redZ d l z₀) := by
          simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot1; exact hnot1
        have hnotA1 : e.1 ∉ ballT d l (redZ d l z₀) A := by
          simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; linarith
        have hnotA2 : tip e ∉ ballT d l (redZ d l z₀) A := by
          simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          have htri := rhoT_triangle d l e.1 (tip e) (redZ d l z₀)
          have h1 : rhoT d l e.1 (tip e) ≤ 1 := by rw [rhoT_symm]; exact rhoT_tip_le_one d l e
          linarith
        simp [hvA _ hnotA1, hvA _ hnotA2])]
    refine Finset.sum_congr rfl fun e he => ?_
    have he1 : rhoT d l e.1 (redZ d l z₀) ≤ A + 1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
    have hz1 : rhoZ d (liftAround d l z₀ e.1) z₀ ≤ A + 1 := by rwa [rhoZ_liftAround]
    have hz2 : rhoZ d (Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1)) z₀ ≤ A + 2 := by
      have htri := hrhoZ_tri (Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1))
        (liftAround d l z₀ e.1) z₀
      have hs := hstep_dist (liftAround d l z₀ e.1) e.2
      linarith
    have hA2_half : A + 2 < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
    have hB1 : liftAround d l z₀ e.1 ∈ BZ ↔ e.1 ∈ B := by
      rw [mem_liftSet_iff (by linarith), redZ_liftAround]
    have hB2 : Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1) ∈ BZ ↔ tip e ∈ B := by
      rw [mem_liftSet_iff (by linarith), redZ_update_add_one, redZ_liftAround]
    have hv1 : vZ (liftAround d l z₀ e.1) = v e.1 := by
      dsimp only [vZ]
      rw [rhoZ_liftAround, redZ_liftAround]
      split_ifs with hle
      · rfl
      · exact (hvA e.1 (by simp [ballT, hle])).symm
    have hv2 : vZ (Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1)) = v (tip e) := by
      dsimp only [vZ]
      have hred : redZ d l (Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1)) = tip e := by
        rw [redZ_update_add_one, redZ_liftAround]
      have hrho : rhoZ d (Function.update (liftAround d l z₀ e.1) e.2 (liftAround d l z₀ e.1 e.2 + 1)) z₀ =
          rhoT d l (tip e) (redZ d l z₀) := by
        rw [← hred, ← rhoZ_liftAround, liftAround_redZ (by linarith)]
      rw [hred, hrho]
      split_ifs with hle
      · rfl
      · exact (hvA (tip e) (by simp [ballT, hle])).symm
    dsimp only [φ]
    simp only [hB1, hB2, hv1, hv2]
  exact ⟨hfin, hvZ_B, hvZ_A, hL2, hL1, hEn⟩

/-! ### Section 2: Killed Laplacian `projBall`, `killedLap`, `killedStep`, and `killedProp` -/

/-- Orthogonal projection matrix onto `ballT d l x₀ A`. -/
noncomputable def projBall (d l : ℕ) (x₀ : X d l) (A : ℝ) : Matrix (X d l) (X d l) ℝ :=
  Matrix.diagonal fun x => if x ∈ ballT d l x₀ A then 1 else 0

/-- Dirichlet-killed hole Laplacian on `ballT d l x₀ A`. -/
noncomputable def killedLap (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  projBall d l x₀ A * holeLap d l B * projBall d l x₀ A

/-- Killed heat semigroup step `P_A * exp(t • L_kill) * P_A`. -/
noncomputable def killedStep (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  projBall d l x₀ A * matExp (t • killedLap d l B x₀ A) * projBall d l x₀ A

lemma projBall_apply (d l : ℕ) (x₀ : X d l) (A : ℝ) (x y : X d l) :
    projBall d l x₀ A x y = if x = y ∧ x ∈ ballT d l x₀ A then 1 else 0 := by
  unfold projBall
  simp only [Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x ∈ ballT d l x₀ A <;> simp [hx]
  · simp [hxy]

lemma projBall_mul_projBall (d l : ℕ) (x₀ : X d l) (A : ℝ) :
    projBall d l x₀ A * projBall d l x₀ A = projBall d l x₀ A := by
  unfold projBall
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> ring

lemma projBall_transpose (d l : ℕ) (x₀ : X d l) (A : ℝ) :
    (projBall d l x₀ A).transpose = projBall d l x₀ A := by
  unfold projBall; exact Matrix.diagonal_transpose _

lemma projBall_mul_apply (d l : ℕ) (x₀ : X d l) (A : ℝ) (M : Matrix (X d l) (X d l) ℝ) (x y : X d l) :
    (projBall d l x₀ A * M) x y = if x ∈ ballT d l x₀ A then M x y else 0 := by
  unfold projBall
  rw [Matrix.diagonal_mul]
  split_ifs <;> simp

lemma mul_projBall_apply (d l : ℕ) (x₀ : X d l) (A : ℝ) (M : Matrix (X d l) (X d l) ℝ) (x y : X d l) :
    (M * projBall d l x₀ A) x y = if y ∈ ballT d l x₀ A then M x y else 0 := by
  unfold projBall
  rw [Matrix.mul_diagonal]
  split_ifs <;> simp

lemma projBall_mulVec (d l : ℕ) (x₀ : X d l) (A : ℝ) (v : X d l → ℝ) (x : X d l) :
    (projBall d l x₀ A).mulVec v x = if x ∈ ballT d l x₀ A then v x else 0 := by
  unfold projBall
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma killedLap_transpose (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) :
    (killedLap d l B x₀ A).transpose = killedLap d l B x₀ A := by
  unfold killedLap
  rw [Matrix.transpose_mul, Matrix.transpose_mul, projBall_transpose, holeLap_transpose, Matrix.mul_assoc]

lemma projBall_mul_killedLap (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) :
    projBall d l x₀ A * killedLap d l B x₀ A = killedLap d l B x₀ A := by
  unfold killedLap
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projBall_mul_projBall]

lemma killedLap_mul_projBall (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) :
    killedLap d l B x₀ A * projBall d l x₀ A = killedLap d l B x₀ A := by
  unfold killedLap
  rw [Matrix.mul_assoc, projBall_mul_projBall]

lemma commute_projBall_matExp_killedLap (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ) :
    projBall d l x₀ A * matExp (t • killedLap d l B x₀ A) =
      matExp (t • killedLap d l B x₀ A) * projBall d l x₀ A := by
  have hcomm : Commute (matToCLM (projBall d l x₀ A)) (matToCLM (t • killedLap d l B x₀ A)) := by
    change matToCLM (projBall d l x₀ A) * matToCLM (t • killedLap d l B x₀ A) =
      matToCLM (t • killedLap d l B x₀ A) * matToCLM (projBall d l x₀ A)
    rw [← matToCLM_mul, ← matToCLM_mul, Matrix.mul_smul, Matrix.smul_mul,
      projBall_mul_killedLap, killedLap_mul_projBall]
  -- Power series termwise commutation
  have hpow (n : ℕ) :
      matToCLM (projBall d l x₀ A) * (matToCLM (t • killedLap d l B x₀ A)) ^ n =
      (matToCLM (t • killedLap d l B x₀ A)) ^ n * matToCLM (projBall d l x₀ A) :=
    hcomm.pow_right n
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM (t • killedLap d l B x₀ A))
  have hL := hseries.mul_left (matToCLM (projBall d l x₀ A))
  have hR := hseries.mul_right (matToCLM (projBall d l x₀ A))
  have hterm : (fun n => matToCLM (projBall d l x₀ A) * ((n.factorial : ℝ)⁻¹ • (matToCLM (t • killedLap d l B x₀ A)) ^ n)) =
      fun n => ((n.factorial : ℝ)⁻¹ • (matToCLM (t • killedLap d l B x₀ A)) ^ n) * matToCLM (projBall d l x₀ A) := by
    funext n; rw [mul_smul_comm, smul_mul_assoc, hpow n]
  rw [hterm] at hL
  have heq := hL.unique hR
  have := congrArg clmToMat heq
  simpa only [matExp, clmToMat_mul, clmToMat_matToCLM] using this

lemma killedStep_zero (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) :
    killedStep d l B x₀ A 0 = projBall d l x₀ A := by
  unfold killedStep
  rw [zero_smul, matExp_zero, mul_one, projBall_mul_projBall]

lemma killedStep_add (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t₁ t₂ : ℝ) :
    killedStep d l B x₀ A t₁ * killedStep d l B x₀ A t₂ = killedStep d l B x₀ A (t₁ + t₂) := by
  unfold killedStep
  calc projBall d l x₀ A * matExp (t₁ • killedLap d l B x₀ A) * projBall d l x₀ A *
        (projBall d l x₀ A * matExp (t₂ • killedLap d l B x₀ A) * projBall d l x₀ A)
      = projBall d l x₀ A * matExp (t₁ • killedLap d l B x₀ A) *
          (projBall d l x₀ A * projBall d l x₀ A) * matExp (t₂ • killedLap d l B x₀ A) *
          projBall d l x₀ A := by simp only [Matrix.mul_assoc]
    _ = projBall d l x₀ A * (matExp (t₁ • killedLap d l B x₀ A) * projBall d l x₀ A) *
          matExp (t₂ • killedLap d l B x₀ A) * projBall d l x₀ A := by
          rw [projBall_mul_projBall]; simp only [Matrix.mul_assoc]
    _ = projBall d l x₀ A * (projBall d l x₀ A * matExp (t₁ • killedLap d l B x₀ A)) *
          matExp (t₂ • killedLap d l B x₀ A) * projBall d l x₀ A := by
          rw [commute_projBall_matExp_killedLap]
    _ = (projBall d l x₀ A * projBall d l x₀ A) *
          (matExp (t₁ • killedLap d l B x₀ A) * matExp (t₂ • killedLap d l B x₀ A)) *
          projBall d l x₀ A := by simp only [Matrix.mul_assoc]
    _ = projBall d l x₀ A * matExp ((t₁ + t₂) • killedLap d l B x₀ A) * projBall d l x₀ A := by
          rw [projBall_mul_projBall, matExp_add_smul]

lemma killedStep_transpose (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ) :
    (killedStep d l B x₀ A t).transpose = killedStep d l B x₀ A t := by
  unfold killedStep
  rw [Matrix.transpose_mul, Matrix.transpose_mul, projBall_transpose, matExp_transpose,
    Matrix.transpose_smul, killedLap_transpose, Matrix.mul_assoc]

lemma projBall_mul_killedStep (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ) :
    projBall d l x₀ A * killedStep d l B x₀ A t = killedStep d l B x₀ A t := by
  unfold killedStep; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projBall_mul_projBall]

lemma killedStep_mul_projBall (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ) :
    killedStep d l B x₀ A t * projBall d l x₀ A = killedStep d l B x₀ A t := by
  unfold killedStep; rw [Matrix.mul_assoc, projBall_mul_projBall]

lemma matExp_killedLap_eq_killedStep_of_support {d l : ℕ} (B : Finset (X d l))
    (x₀ : X d l) (A t : ℝ) {v : X d l → ℝ} (hv : ∀ x, x ∉ ballT d l x₀ A → v x = 0) :
    (killedStep d l B x₀ A t).mulVec v = (matExp (t • killedLap d l B x₀ A)).mulVec v := by
  have hPv : (projBall d l x₀ A).mulVec v = v := by
    funext x; rw [projBall_mulVec]; split_ifs with hx
    · rfl
    · exact (hv x hx).symm
  unfold killedStep
  rw [commute_projBall_matExp_killedLap, Matrix.mul_assoc, projBall_mul_projBall,
    ← Matrix.mulVec_mulVec, hPv]

lemma killedStep_mulVec_support (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ)
    (v : X d l → ℝ) {x : X d l} (hx : x ∉ ballT d l x₀ A) :
    (killedStep d l B x₀ A t).mulVec v x = 0 := by
  rw [← projBall_mul_killedStep, ← Matrix.mulVec_mulVec, projBall_mulVec, ite_eq_right hx]

lemma holeLap_diag_bound (d l : ℕ) (B : Finset (X d l)) (x y : X d l) :
    (x ≠ y → 0 ≤ holeLap d l B x y) ∧ -(2 * (d : ℝ)) ≤ holeLap d l B x x := by
  have hentry : ∀ a b : X d l, holeLap d l B a b =
      if b = a then -(∑ z : X d l, if holeAdj B a z then (1 : ℝ) else 0)
      else if holeAdj B a b then 1 else 0 := by
    intro a b
    have h1 := holeLap_mulVec B (fun w => if w = b then (1 : ℝ) else 0) a
    have hL : (holeLap d l B).mulVec (fun w => if w = b then (1 : ℝ) else 0) a = holeLap d l B a b := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single b]
      · simp
      · intro w _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    rw [hL] at h1
    rw [h1]
    by_cases hba : b = a
    · subst hba
      simp only [ite_true]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hzb : z = b
      · subst hzb
        have hnot : holeAdj B z z = false := by
          unfold holeAdj; rw [decide_eq_false_iff_not]
          rintro ⟨_, _, ⟨j, hj | hj⟩⟩
          · have h1 := congrFun hj j
            simp only [tip, ite_true] at h1
            exact zmod_add_one_ne_sub_one l (z j) (by linear_combination 2 * h1)
          · have h1 := congrFun hj j
            simp only [tip, ite_true] at h1
            exact zmod_add_one_ne_sub_one l (z j) (by linear_combination 2 * h1)
        simp [hnot]
      · by_cases hadj : holeAdj B b z = true <;> simp [hzb, hadj]
    · rw [ite_eq_right hba]
      have hab : a ≠ b := Ne.symm hba
      rw [Finset.sum_eq_single b]
      · by_cases hadj : holeAdj B a b = true <;> simp [hab, hadj]
      · intro z _ hzb
        by_cases hadj : holeAdj B a z = true <;> simp [hzb, hab, hadj]
      · intro hm; exact absurd (Finset.mem_univ b) hm
  constructor
  · intro hxy
    rw [hentry x y, ite_eq_right (Ne.symm hxy)]
    split_ifs <;> norm_num
  · rw [hentry x x, ite_eq_left rfl]
    -- Count of neighbors of `x` is at most `2 * d`
    have hdeg : (∑ z : X d l, if holeAdj B x z then (1 : ℝ) else 0) ≤ 2 * (d : ℝ) := by
      let S_pos : Finset (X d l) := Finset.univ.image fun j : Fin d => tip (x, j)
      let S_neg : Finset (X d l) := Finset.univ.image fun j : Fin d => Function.update x j (x j - 1)
      have hsub : Finset.univ.filter (fun z => holeAdj B x z = true) ⊆ S_pos ∪ S_neg := by
        intro z hz
        have hadj := (Finset.mem_filter.mp hz).2
        unfold holeAdj at hadj
        rcases (decide_eq_true_eq.mp hadj).2.2 with ⟨j, rfl | hzx⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
          funext i
          by_cases hi : i = j
          · subst hi
            have := congrFun hzx i
            simp only [tip, ite_true, Function.update_self] at this ⊢
            linear_combination -this
          · have := congrFun hzx i
            simp only [tip, ite_eq_right hi, add_zero, Function.update_of_ne hi] at this ⊢
            exact this.symm
      calc (∑ z : X d l, if holeAdj B x z then (1 : ℝ) else 0)
          = ((Finset.univ.filter fun z => holeAdj B x z = true).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ ((S_pos ∪ S_neg).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (S_pos.card : ℝ) + (S_neg.card : ℝ) := by exact_mod_cast Finset.card_union_le S_pos S_neg
        _ ≤ (d : ℝ) + (d : ℝ) := by
            have h1 : S_pos.card ≤ d := (Finset.card_image_le).trans (by simp)
            have h2 : S_neg.card ≤ d := (Finset.card_image_le).trans (by simp)
            exact add_le_add (by exact_mod_cast h1) (by exact_mod_cast h2)
        _ = 2 * (d : ℝ) := by ring
    linarith

lemma matrix_nonneg_mul_le {d l : ℕ} {A₁ A₂ B₁ B₂ : Matrix (X d l) (X d l) ℝ}
    (hA0 : ∀ x y, 0 ≤ A₁ x y) (hB0 : ∀ x y, 0 ≤ B₁ x y)
    (hA : ∀ x y, A₁ x y ≤ A₂ x y) (hB : ∀ x y, B₁ x y ≤ B₂ x y) :
    (∀ x y, 0 ≤ (A₁ * B₁) x y) ∧ (∀ x y, (A₁ * B₁) x y ≤ (A₂ * B₂) x y) := by
  refine ⟨fun x y => Finset.sum_nonneg fun z _ => mul_nonneg (hA0 x z) (hB0 z y), fun x y => ?_⟩
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul (hA x z) (hB z y) (hB0 z y) ((hA0 x z).trans (hA x z))

lemma matrix_nonneg_pow_le {d l : ℕ} {A B : Matrix (X d l) (X d l) ℝ}
    (hA0 : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) (k : ℕ) :
    (∀ x y, 0 ≤ (A ^ k) x y) ∧ (∀ x y, (A ^ k) x y ≤ (B ^ k) x y) := by
  induction k with
  | zero =>
    refine ⟨fun x y => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun x y => le_rfl⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact matrix_nonneg_mul_le ih.1 hA0 ih.2 hAB

/-- Entrywise bounds `0 ≤ killedStep ≤ matExp (t • holeLap)` for all `t ≥ 0`. -/
lemma killedStep_bounds {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x y : X d l, 0 ≤ killedStep d l B x₀ A t x y) ∧
    (∀ x y : X d l, killedStep d l B x₀ A t x y ≤ matExp (t • holeLap d l B) x y) := by
  let h : ℕ → ℝ := fun n => t / ((n + 1 : ℕ) : ℝ)
  let m : ℕ → ℕ := fun n => n + 1
  have hh0 (n : ℕ) : 0 ≤ h n := div_nonneg ht (by positivity)
  have hh_lim : Tendsto h atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h1.congr fun n => by push_cast; rfl
    simpa [h, div_eq_mul_inv] using hinv.const_mul t
  have hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds t) := by
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp only [m, h]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact (mul_div_cancel₀ t hpos.ne').symm
  let p : ℕ → ℝ := fun n => 1 - Real.exp (-(h n))
  have hp_lim : Tendsto p atTop (nhds 0) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hh_lim.neg
    simpa [p] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hp0 (n : ℕ) : 0 ≤ p n := by
    dsimp only [p]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 n))]
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * (d : ℝ) * p n ≤ 1 := by
    have h1 : Tendsto (fun n => 2 * (d : ℝ) * p n) atTop (nhds 0) := by
      simpa using hp_lim.const_mul (2 * (d : ℝ))
    exact h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- Product-formula convergence for `holeLap` and `killedLap`
  have hlim_mat (L : Matrix (X d l) (X d l) ℝ) :
      ∀ x y : X d l, Tendsto (fun n => ((1 + p n • L) ^ (m n)) x y) atTop (nhds (matExp (t • L) x y)) := by
    have hclm := tendsto_list_prod_pow_exp (𝔸 := (X d l → ℝ) →L[ℝ] (X d l → ℝ))
      ContinuousLinearMap.norm_id_le [matToCLM L] hh0 hh_lim hmh_lim
    simp only [List.map_singleton, List.prod_singleton, List.sum_singleton] at hclm
    intro x y
    have hcont : Continuous (fun T : (X d l → ℝ) →L[ℝ] (X d l → ℝ) => clmToMat T x y) := by
      change Continuous (fun T : (X d l → ℝ) →L[ℝ] (X d l → ℝ) => T (Pi.single y 1) x)
      exact (continuous_apply x).comp (ContinuousLinearMap.apply ℝ (X d l → ℝ) (Pi.single y 1)).continuous
    have h1 := (hcont.tendsto _).comp hclm
    have htar : clmToMat (NormedSpace.exp (t • matToCLM L)) x y = matExp (t • L) x y := by
      unfold matExp; rw [matToCLM_smul]
    rw [htar] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_def, p]
    have hpow_clm : ∀ k : ℕ, clmToMat ((1 + (1 - Real.exp (-(h n))) • matToCLM L) ^ k) =
        (1 + (1 - Real.exp (-(h n))) • L) ^ k := by
      intro k
      induction k with
      | zero => simp [clmToMat_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, clmToMat_mul, ih]
        congr 1
        rw [← matToCLM_one, ← matToCLM_smul, ← matToCLM_add, clmToMat_matToCLM]
    rw [hpow_clm]
  have hlim_full := hlim_mat (holeLap d l B)
  have hlim_kill := hlim_mat (killedLap d l B x₀ A)
  -- For `k ≥ 1`, `(projBall * (1 + p n • holeLap B) * projBall)^k = projBall * (1 + p n • killedLap)^k * projBall`
  have hpow_kill (n : ℕ) (k : ℕ) (hk : 1 ≤ k) :
      (projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) ^ k =
      projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ k) * projBall d l x₀ A := by
    have h1 : projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A =
        projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A := by
      simp only [Matrix.mul_add, Matrix.add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        projBall_mul_projBall, projBall_mul_killedLap, killedLap_mul_projBall]
      rfl
    rw [h1]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction k' with
    | zero => simp
    | succ k' ih =>
      rw [show k' + 1 + 1 = (k' + 1) + 1 by omega, pow_succ, ih, pow_succ]
      have hcomm : projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) =
          (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A := by
        simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
          projBall_mul_killedLap, killedLap_mul_projBall]
      calc projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k' + 1) * projBall d l x₀ A *
            (projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A)
          = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k' + 1) *
              (projBall d l x₀ A * projBall d l x₀ A) * (1 + p n • killedLap d l B x₀ A) *
              projBall d l x₀ A := by simp only [Matrix.mul_assoc]
        _ = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k' + 1) *
              (projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A)) * projBall d l x₀ A := by
              rw [projBall_mul_projBall]; simp only [Matrix.mul_assoc]
        _ = projBall d l x₀ A * (1 + p n • killedLap d l B x₀ A) ^ (k' + 1) *
              ((1 + p n • killedLap d l B x₀ A) * projBall d l x₀ A) * projBall d l x₀ A := by
              rw [hcomm]
        _ = projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (k' + 1) *
              (1 + p n • killedLap d l B x₀ A)) * (projBall d l x₀ A * projBall d l x₀ A) := by
              simp only [Matrix.mul_assoc]
        _ = projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (k' + 1) *
              (1 + p n • killedLap d l B x₀ A)) * projBall d l x₀ A := by
              rw [projBall_mul_projBall]
  -- Entrywise bounds for large `n`
  have hev_bds : ∀ᶠ n : ℕ in atTop, ∀ x y : X d l,
      0 ≤ (projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (m n)) * projBall d l x₀ A) x y ∧
      (projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (m n)) * projBall d l x₀ A) x y ≤
        ((1 + p n • holeLap d l B) ^ (m n)) x y := by
    filter_upwards [hsmall] with n hsm
    rw [← hpow_kill n (m n) (Nat.succ_pos n)]
    have hfull0 (x y : X d l) : 0 ≤ (1 + p n • holeLap d l B) x y := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left rfl]
        have hdg := (holeLap_diag_bound d l B x x).2
        nlinarith [hp0 n]
      · rw [ite_eq_right hxy, zero_add]
        exact mul_nonneg (hp0 n) ((holeLap_diag_bound d l B x y).1 hxy)
    have hstep0 (x y : X d l) :
        0 ≤ (projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) x y := by
      rw [mul_projBall_apply, projBall_mul_apply]
      split_ifs <;> [exact hfull0 x y; exact le_rfl; exact le_rfl]
    have hsteple (x y : X d l) :
        (projBall d l x₀ A * (1 + p n • holeLap d l B) * projBall d l x₀ A) x y ≤
          (1 + p n • holeLap d l B) x y := by
      rw [mul_projBall_apply, projBall_mul_apply]
      split_ifs <;> [exact le_rfl; exact hfull0 x y; exact hfull0 x y]
    have hpk := matrix_nonneg_pow_le hstep0 hsteple (m n)
    exact fun x y => ⟨hpk.1 x y, hpk.2 x y⟩
  have hlim_proj (x y : X d l) :
      Tendsto (fun n => (projBall d l x₀ A * ((1 + p n • killedLap d l B x₀ A) ^ (m n)) * projBall d l x₀ A) x y)
        atTop (nhds (killedStep d l B x₀ A t x y)) := by
    unfold killedStep
    simp only [mul_projBall_apply, projBall_mul_apply]
    by_cases hy : y ∈ ballT d l x₀ A
    · by_cases hx : x ∈ ballT d l x₀ A
      · simp only [ite_eq_left hy, ite_eq_left hx]; exact hlim_kill x y
      · simp only [ite_eq_left hy, ite_eq_right hx]; exact tendsto_const_nhds
    · simp only [ite_eq_right hy]; exact tendsto_const_nhds
  constructor
  · intro x y
    exact ge_of_tendsto (hlim_proj x y) (hev_bds.mono fun n hn => (hn x y).1)
  · intro x y
    exact le_of_tendsto_of_tendsto (hlim_proj x y) (hlim_full x y)
      (hev_bds.mono fun n hn => (hn x y).2)

/-- Derivative of `L²` energy along `killedStep`: `d/dt ‖killedStep t *ᵥ v‖₂² = -2 * holeEnergy B (killedStep t *ᵥ v)`. -/
lemma hasDerivAt_ipX_killedStep {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A : ℝ)
    {v : X d l → ℝ} (hv : ∀ x, x ∉ ballT d l x₀ A → v x = 0) (t : ℝ) :
    HasDerivAt (fun s => ipX ((killedStep d l B x₀ A s).mulVec v) ((killedStep d l B x₀ A s).mulVec v))
      (-2 * holeEnergy d l B ((killedStep d l B x₀ A t).mulVec v)) t := by
  have hfun : (fun s => ipX ((killedStep d l B x₀ A s).mulVec v) ((killedStep d l B x₀ A s).mulVec v)) =
      fun s => ∑ x : X d l, ((matExp (s • killedLap d l B x₀ A)).mulVec v x) *
        ((matExp (s • killedLap d l B x₀ A)).mulVec v x) := by
    funext s; unfold ipX; simp only [matExp_killedLap_eq_killedStep_of_support B x₀ A s hv]
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ x : X d l, ((matExp (s • killedLap d l B x₀ A)).mulVec v x) *
        ((matExp (s • killedLap d l B x₀ A)).mulVec v x))
      (∑ x : X d l,
        (((killedLap d l B x₀ A).mulVec ((matExp (t • killedLap d l B x₀ A)).mulVec v) x) *
          ((matExp (t • killedLap d l B x₀ A)).mulVec v x) +
        ((matExp (t • killedLap d l B x₀ A)).mulVec v x) *
          ((killedLap d l B x₀ A).mulVec ((matExp (t • killedLap d l B x₀ A)).mulVec v) x))) t := by
    have hfin : ∀ S : Finset (X d l),
        HasDerivAt (fun s => ∑ x ∈ S, ((matExp (s • killedLap d l B x₀ A)).mulVec v x) *
          ((matExp (s • killedLap d l B x₀ A)).mulVec v x))
        (∑ x ∈ S,
          (((killedLap d l B x₀ A).mulVec ((matExp (t • killedLap d l B x₀ A)).mulVec v) x) *
            ((matExp (t • killedLap d l B x₀ A)).mulVec v x) +
          ((matExp (t • killedLap d l B x₀ A)).mulVec v x) *
            ((killedLap d l B x₀ A).mulVec ((matExp (t • killedLap d l B x₀ A)).mulVec v) x))) t := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hasDerivAt_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hd := hasDerivAt_matExp_mulVec (killedLap d l B x₀ A) v t a
        exact (hd.mul hd).add ih
    exact hfin Finset.univ
  convert hsum using 1
  set w := (killedStep d l B x₀ A t).mulVec v
  have hw_eq : (matExp (t • killedLap d l B x₀ A)).mulVec v = w :=
    (matExp_killedLap_eq_killedStep_of_support B x₀ A t hv).symm
  rw [hw_eq]
  have hPw : (projBall d l x₀ A).mulVec w = w := by
    funext x; rw [projBall_mulVec]; split_ifs with hx
    · rfl
    · exact (killedStep_mulVec_support d l B x₀ A t v hx).symm
  -- `2 * ⟨w, killedLap *ᵥ w⟩ = 2 * ⟨w, holeLap *ᵥ w⟩ = -2 * holeEnergy B w`
  have h2 : (∑ x : X d l, ((killedLap d l B x₀ A).mulVec w x * w x + w x * (killedLap d l B x₀ A).mulVec w x)) =
      2 * ∑ x : X d l, w x * ((holeLap d l B).mulVec w x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hkw : (killedLap d l B x₀ A).mulVec w x =
        if x ∈ ballT d l x₀ A then (holeLap d l B).mulVec w x else 0 := by
      unfold killedLap
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw, projBall_mulVec]
    rw [hkw]
    by_cases hx : x ∈ ballT d l x₀ A
    · rw [ite_eq_left hx]; ring
    · have hw0 : w x = 0 := killedStep_mulVec_support d l B x₀ A t v hx
      rw [ite_eq_right hx, hw0]; ring
  rw [h2, ← holeHeat_eq_holeEnergy B w]
  -- Now prove `2 * ∑ x, w x * (holeLap B *ᵥ w x) = -2 * (1/2 * ∑ x, ∑ y, if holeAdj B x y then (w x - w y)^2 else 0)`
  have hsym : (∑ x : X d l, w x * ((holeLap d l B).mulVec w x)) =
      -(1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if holeAdj B x y then (w x - w y) ^ 2 else 0 := by
    simp_rw [holeLap_mulVec]
    have hsplit : (∑ x : X d l, w x * ∑ y : X d l, if holeAdj B x y then w y - w x else 0) =
        ∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w x * (w y - w x) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hswap : (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w x * (w y - w x) else 0) =
        ∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w y * (w x - w y) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [holeAdj_symm]
    have hadd : (2 : ℝ) * (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w x * (w y - w x) else 0) =
        -(∑ x : X d l, ∑ y : X d l, if holeAdj B x y then (w x - w y) ^ 2 else 0) := by
      have h1 : (2 : ℝ) * (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w x * (w y - w x) else 0) =
          (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w x * (w y - w x) else 0) +
          (∑ x : X d l, ∑ y : X d l, if holeAdj B x y then w y * (w x - w y) else 0) := by
        rw [← hswap]; ring
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hsplit]; linarith
  rw [hsym]; ring

/-- Killed propagator segment step on segment `j`. -/
noncomputable def killedSegStep (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) : Matrix (X d l) (X d l) ℝ :=
  let diffMat := killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 t₁ t₂ j.val)
  if h : j.val < ω.1.1 then
    (if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂
      then projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, h⟩) * projBall d l x₀ A
      else projBall d l x₀ A) * diffMat
  else diffMat

/-- Continuous-time killed propagator inside `ballT d l x₀ A`. -/
noncomputable def killedProp (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  if ω.1.2.1 ∈ simplex ω.1.1 β then
    ((List.finRange (ω.1.1 + 1)).reverse.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod
  else projBall d l x₀ A

lemma projBall_mul_killedSegStep (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (j : Fin (ω.1.1 + 1)) :
    projBall d l x₀ A * killedSegStep d l β T ω x₀ A t₁ t₂ j =
      killedSegStep d l β T ω x₀ A t₁ t₂ j := by
  unfold killedSegStep
  split_ifs
  · simp only [← Matrix.mul_assoc, projBall_mul_projBall]
  · simp only [← Matrix.mul_assoc, projBall_mul_projBall]
  · exact projBall_mul_killedStep _ _ _ _ _ _

lemma killedSegStep_mul_projBall (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (j : Fin (ω.1.1 + 1)) :
    killedSegStep d l β T ω x₀ A t₁ t₂ j * projBall d l x₀ A =
      killedSegStep d l β T ω x₀ A t₁ t₂ j := by
  unfold killedSegStep
  split_ifs
  · rw [Matrix.mul_assoc, killedStep_mul_projBall]
  · rw [Matrix.mul_assoc, killedStep_mul_projBall]
  · exact killedStep_mul_projBall _ _ _ _ _ _

lemma projBall_mul_killedProp (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) :
    projBall d l x₀ A * killedProp d l β T ω x₀ A t₁ t₂ = killedProp d l β T ω x₀ A t₁ t₂ := by
  unfold killedProp
  split_ifs
  · rw [finRange_reverse_succ, List.map_cons, List.prod_cons, ← Matrix.mul_assoc,
      projBall_mul_killedSegStep]
  · exact projBall_mul_projBall _ _ _ _

lemma killedProp_mul_projBall (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) :
    killedProp d l β T ω x₀ A t₁ t₂ * projBall d l x₀ A = killedProp d l β T ω x₀ A t₁ t₂ := by
  unfold killedProp
  split_ifs
  · have hlast : ∀ (L : List (Fin (ω.1.1 + 1))), L ≠ [] →
        (L.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod * projBall d l x₀ A =
        (L.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons a tl ih =>
        intro _
        cases tl with
        | nil => simp [killedSegStep_mul_projBall]
        | cons b tl' =>
          rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih (List.cons_ne_nil b tl')]
    exact hlast _ (by simp [List.finRange_succ])
  · exact projBall_mul_projBall _ _ _ _

lemma killedProp_eq_zero_of_notMem_left {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) {x y : X d l}
    (hx : x ∉ ballT d l x₀ A) :
    killedProp d l β T ω x₀ A t₁ t₂ x y = 0 := by
  rw [← projBall_mul_killedProp, projBall_mul_apply, ite_eq_right hx]

lemma killedProp_eq_zero_of_notMem_right {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) {x y : X d l}
    (hy : y ∉ ballT d l x₀ A) :
    killedProp d l β T ω x₀ A t₁ t₂ x y = 0 := by
  rw [← killedProp_mul_projBall, mul_projBall_apply, ite_eq_right hy]

lemma list_prod_projBall {d l : ℕ} (x₀ : X d l) (A : ℝ) (L : List (Matrix (X d l) (X d l) ℝ))
    (hne : L ≠ []) (hall : ∀ M ∈ L, M = projBall d l x₀ A) :
    L.prod = projBall d l x₀ A := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    have ha : a = projBall d l x₀ A := hall a List.mem_cons_self
    cases tl with
    | nil => simp [ha]
    | cons b tl' =>
      rw [List.prod_cons, ha, ih (List.cons_ne_nil b tl') (fun M hM => hall M (List.mem_cons_of_mem _ hM)),
        projBall_mul_projBall]

lemma killedProp_self (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t : ℝ) :
    killedProp d l β T ω x₀ A t t = projBall d l x₀ A := by
  unfold killedProp
  split_ifs
  · refine list_prod_projBall x₀ A _ (by simp [List.finRange_succ]) fun M hM => ?_
    rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    unfold killedSegStep segDur
    have hdur : max 0 (min t (ringTime β ω.1 (j.val + 1)) - max t (ringTime β ω.1 j.val)) = 0 := by
      refine max_eq_left ?_
      have h1 : min t (ringTime β ω.1 (j.val + 1)) ≤ t := min_le_left _ _
      have h2 : t ≤ max t (ringTime β ω.1 j.val) := le_max_left _ _
      linarith
    rw [hdur, killedStep_zero]
    split_ifs with h1 h2
    · exfalso; linarith [h2.1, h2.2]
    · exact projBall_mul_projBall _ _ _ _
    · rfl
  · rfl

/-- Semigroup law for `killedProp`: `killedProp u t₂ * killedProp t₁ u = killedProp t₁ t₂`. -/
lemma killedProp_mul {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A : ℝ) {t₁ u t₂ : ℝ}
    (ht1 : 0 ≤ t₁) (h1u : t₁ ≤ u) (hu2 : u ≤ t₂) (ht2 : t₂ ≤ β) :
    killedProp d l β T ω x₀ A u t₂ * killedProp d l β T ω x₀ A t₁ u =
      killedProp d l β T ω x₀ A t₁ t₂ := by
  unfold killedProp
  by_cases hsim : ω.1.2.1 ∈ simplex ω.1.1 β
  · rw [ite_eq_left hsim, ite_eq_left hsim, ite_eq_left hsim]
    let S_le : Finset (Fin (ω.1.1 + 1)) := Finset.univ.filter fun j => ringTime β ω.1 j.val ≤ u
    have hS_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.val_zero, ringTime_zero]; linarith⟩⟩
    let j0 : Fin (ω.1.1 + 1) := S_le.max' hS_ne
    have hj0_le : ringTime β ω.1 j0.val ≤ u := (Finset.mem_filter.mp (S_le.max'_mem hS_ne)).2
    have hu_le_next : u ≤ ringTime β ω.1 (j0.val + 1) := by
      by_cases hlast : j0.val = ω.1.1
      · rw [hlast, ringTime_last]; linarith
      · by_contra hgt; push Not at hgt
        let j1 : Fin (ω.1.1 + 1) := ⟨j0.val + 1, by omega⟩
        have hj1_mem : j1 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := S_le.le_max' j1 hj1_mem
        have : j1.val ≤ j0.val := hle
        dsimp only [j1] at this; omega
    let hi : List (Fin (ω.1.1 + 1)) := ((List.finRange (ω.1.1 + 1)).drop (j0.val + 1)).reverse
    let lo : List (Fin (ω.1.1 + 1)) := ((List.finRange (ω.1.1 + 1)).take j0.val).reverse
    have hsplit_fin : (List.finRange (ω.1.1 + 1)).reverse = hi ++ [j0] ++ lo := by
      have h1 : List.finRange (ω.1.1 + 1) =
          (List.finRange (ω.1.1 + 1)).take j0.val ++ [j0] ++ (List.finRange (ω.1.1 + 1)).drop (j0.val + 1) := by
        rw [List.append_assoc, List.singleton_append, ← list_drop_finRange j0, List.take_append_drop]
      conv_lhs => rw [h1]
      simp [hi, lo, List.reverse_append, List.append_assoc]
    have hhi_gt : ∀ j ∈ hi, j0.val < j.val := by
      intro j hj
      have hj' : j ∈ (List.finRange (ω.1.1 + 1)).drop (j0.val + 1) := List.mem_reverse.mp hj
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hj'
      simp only [List.getElem_drop, List.getElem_finRange] at hget
      have hval : j0.val + 1 + r = j.val := congrArg Fin.val hget
      omega
    have hlo_lt : ∀ j ∈ lo, j.val < j0.val := by
      intro j hj
      have hj' : j ∈ (List.finRange (ω.1.1 + 1)).take j0.val := List.mem_reverse.mp hj
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hj'
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hr
      simp only [List.getElem_take, List.getElem_finRange] at hget
      have hval : r = j.val := congrArg Fin.val hget
      omega
    have hhi_step (j : Fin (ω.1.1 + 1)) (hj : j ∈ hi) :
        killedSegStep d l β T ω x₀ A t₁ u j = projBall d l x₀ A := by
      have hgt := hhi_gt j hj
      have hru : u ≤ ringTime β ω.1 j.val :=
        hu_le_next.trans (ringTime_mono hβ hsim (by omega) (by omega))
      have hdur : segDur β ω.1 t₁ u j.val = 0 := by
        unfold segDur; refine max_eq_left ?_
        have h1 : min u (ringTime β ω.1 (j.val + 1)) ≤ u := min_le_left _ _
        have h2 : ringTime β ω.1 j.val ≤ max t₁ (ringTime β ω.1 j.val) := le_max_right _ _
        linarith
      unfold killedSegStep; rw [hdur, killedStep_zero]
      split_ifs with h1 h2
      · exfalso
        have hlt : ringTime β ω.1 j.val < ringTime β ω.1 (j.val + 1) :=
          ringTime_strictMono hβ hsim (by omega) (by omega)
        rw [ringTime_succ_of_lt β ω.1 h1] at hlt; linarith [h2.2]
      · exact projBall_mul_projBall _ _ _ _
      · rfl
    have hlo_step (j : Fin (ω.1.1 + 1)) (hj : j ∈ lo) :
        killedSegStep d l β T ω x₀ A u t₂ j = projBall d l x₀ A := by
      have hlt := hlo_lt j hj
      have hru : ringTime β ω.1 (j.val + 1) ≤ u :=
        (ringTime_mono hβ hsim (by omega) (by omega)).trans hj0_le
      have hdur : segDur β ω.1 u t₂ j.val = 0 := by
        unfold segDur; refine max_eq_left ?_
        have h1 : min t₂ (ringTime β ω.1 (j.val + 1)) ≤ ringTime β ω.1 (j.val + 1) := min_le_right _ _
        have h2 : u ≤ max u (ringTime β ω.1 j.val) := le_max_left _ _
        linarith
      unfold killedSegStep; rw [hdur, killedStep_zero]
      split_ifs with h1 h2
      · exfalso; rw [ringTime_succ_of_lt β ω.1 h1] at hru; linarith [h2.1]
      · exact projBall_mul_projBall _ _ _ _
      · rfl
    have hhi_eq : hi.map (killedSegStep d l β T ω x₀ A u t₂) = hi.map (killedSegStep d l β T ω x₀ A t₁ t₂) := by
      refine List.map_congr_left fun j hj => ?_
      have hgt := hhi_gt j hj
      have hru : u ≤ ringTime β ω.1 j.val :=
        hu_le_next.trans (ringTime_mono hβ hsim (by omega) (by omega))
      have hdur : segDur β ω.1 u t₂ j.val = segDur β ω.1 t₁ t₂ j.val := by
        unfold segDur; rw [max_eq_right hru, max_eq_right (h1u.trans hru)]
      unfold killedSegStep; rw [hdur]
      by_cases h1 : j.val < ω.1.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hlt : ringTime β ω.1 j.val < ω.1.2.1 ⟨j.val, h1⟩ := by
          rw [← ringTime_succ_of_lt β ω.1 h1]; exact ringTime_strictMono hβ hsim (by omega) (by omega)
        by_cases hc : ω.1.2.1 ⟨j.val, h1⟩ ≤ t₂
        · rw [ite_eq_left ⟨by linarith, hc⟩, ite_eq_left ⟨by linarith, hc⟩]
        · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
      · rw [dite_eq_right h1, dite_eq_right h1]
    have hlo_eq : lo.map (killedSegStep d l β T ω x₀ A t₁ u) = lo.map (killedSegStep d l β T ω x₀ A t₁ t₂) := by
      refine List.map_congr_left fun j hj => ?_
      have hlt := hlo_lt j hj
      have hru : ringTime β ω.1 (j.val + 1) ≤ u :=
        (ringTime_mono hβ hsim (by omega) (by omega)).trans hj0_le
      have hdur : segDur β ω.1 t₁ u j.val = segDur β ω.1 t₁ t₂ j.val := by
        unfold segDur; rw [min_eq_right hru, min_eq_right (hru.trans hu2)]
      unfold killedSegStep; rw [hdur]
      by_cases h1 : j.val < ω.1.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        rw [ringTime_succ_of_lt β ω.1 h1] at hru
        by_cases hc : t₁ < ω.1.2.1 ⟨j.val, h1⟩
        · rw [ite_eq_left ⟨hc, hru⟩, ite_eq_left ⟨hc, hru.trans hu2⟩]
        · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.1)]
      · rw [dite_eq_right h1, dite_eq_right h1]
    have hj0_mul : killedSegStep d l β T ω x₀ A u t₂ j0 * killedSegStep d l β T ω x₀ A t₁ u j0 =
        killedSegStep d l β T ω x₀ A t₁ t₂ j0 := by
      have hdur_add : segDur β ω.1 u t₂ j0.val + segDur β ω.1 t₁ u j0.val =
          segDur β ω.1 t₁ t₂ j0.val := by
        unfold segDur
        rw [max_eq_left hj0_le, min_eq_left hu_le_next]
        have h1 : 0 ≤ min t₂ (ringTime β ω.1 (j0.val + 1)) - u := by
          have := le_min hu2 hu_le_next; linarith
        have h2 : 0 ≤ u - max t₁ (ringTime β ω.1 j0.val) := by
          have := max_le h1u hj0_le; linarith
        have h3 : 0 ≤ min t₂ (ringTime β ω.1 (j0.val + 1)) - max t₁ (ringTime β ω.1 j0.val) := by linarith
        rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]; ring
      unfold killedSegStep
      by_cases hlt : j0.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
        have htj := ringTime_succ_of_lt β ω.1 hlt
        rw [htj] at hu_le_next
        rcases eq_or_lt_of_le hu_le_next with hueq | hult
        · have hdur0 : segDur β ω.1 u t₂ j0.val = 0 := by
            unfold segDur; rw [htj, ← hueq, min_eq_right hu2, max_eq_left hj0_le, sub_self, max_self]
          have hdur_eq : segDur β ω.1 t₁ u j0.val = segDur β ω.1 t₁ t₂ j0.val := by linarith
          have hnot_u : ¬ (u < ω.1.2.1 ⟨j0.val, hlt⟩ ∧ ω.1.2.1 ⟨j0.val, hlt⟩ ≤ t₂) := by
            intro h; linarith [h.1]
          rw [hdur0, killedStep_zero, ite_eq_right hnot_u, projBall_mul_projBall, hdur_eq]
          by_cases hc : t₁ < ω.1.2.1 ⟨j0.val, hlt⟩
          · rw [ite_eq_left ⟨hc, hueq.ge⟩, ite_eq_left ⟨hc, hueq ▸ hu2⟩]
            simp only [← Matrix.mul_assoc, projBall_mul_projBall]
          · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.1)]
            simp only [← Matrix.mul_assoc, projBall_mul_projBall]
        · have hnot_1u : ¬ (t₁ < ω.1.2.1 ⟨j0.val, hlt⟩ ∧ ω.1.2.1 ⟨j0.val, hlt⟩ ≤ u) := by
            intro h; linarith [h.2]
          rw [ite_eq_right hnot_1u, projBall_mul_killedStep, Matrix.mul_assoc, killedStep_add, hdur_add]
          congr 1
          by_cases hc : ω.1.2.1 ⟨j0.val, hlt⟩ ≤ t₂
          · rw [ite_eq_left ⟨hult, hc⟩, ite_eq_left ⟨lt_of_le_of_lt h1u hult, hc⟩]
          · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt, killedStep_add, hdur_add]
    have hhi_absorb (M : Matrix (X d l) (X d l) ℝ) (hM : projBall d l x₀ A * M = M) :
        (hi.map (killedSegStep d l β T ω x₀ A t₁ u)).prod * M = M := by
      cases hi_eq : hi with
      | nil => simp
      | cons a tl =>
        have hP : ((a :: tl).map (killedSegStep d l β T ω x₀ A t₁ u)).prod = projBall d l x₀ A :=
          list_prod_projBall x₀ A _ (by simp) fun X hX => by
            rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
            exact hhi_step j (hi_eq ▸ hj)
        rw [hP, hM]
    have hlo_absorb (M : Matrix (X d l) (X d l) ℝ) (hM : M * projBall d l x₀ A = M) :
        M * (lo.map (killedSegStep d l β T ω x₀ A u t₂)).prod = M := by
      cases lo_eq : lo with
      | nil => simp
      | cons a tl =>
        have hP : ((a :: tl).map (killedSegStep d l β T ω x₀ A u t₂)).prod = projBall d l x₀ A :=
          list_prod_projBall x₀ A _ (by simp) fun X hX => by
            rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
            exact hlo_step j (lo_eq ▸ hj)
        rw [hP, hM]
    rw [hsplit_fin]
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [hlo_absorb _ (by rw [Matrix.mul_assoc, killedSegStep_mul_projBall])]
    calc (hi.map (killedSegStep d l β T ω x₀ A u t₂)).prod * killedSegStep d l β T ω x₀ A u t₂ j0 *
          ((hi.map (killedSegStep d l β T ω x₀ A t₁ u)).prod * killedSegStep d l β T ω x₀ A t₁ u j0 *
            (lo.map (killedSegStep d l β T ω x₀ A t₁ u)).prod)
        = (hi.map (killedSegStep d l β T ω x₀ A u t₂)).prod *
            (killedSegStep d l β T ω x₀ A u t₂ j0 *
              ((hi.map (killedSegStep d l β T ω x₀ A t₁ u)).prod * killedSegStep d l β T ω x₀ A t₁ u j0)) *
            (lo.map (killedSegStep d l β T ω x₀ A t₁ u)).prod := by simp only [Matrix.mul_assoc]
      _ = (hi.map (killedSegStep d l β T ω x₀ A u t₂)).prod *
            (killedSegStep d l β T ω x₀ A u t₂ j0 * killedSegStep d l β T ω x₀ A t₁ u j0) *
            (lo.map (killedSegStep d l β T ω x₀ A t₁ u)).prod := by
            rw [hhi_absorb _ (projBall_mul_killedSegStep d l β T ω x₀ A t₁ u j0)]
      _ = (hi.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod * killedSegStep d l β T ω x₀ A t₁ t₂ j0 *
            (lo.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod := by
            rw [hj0_mul, hhi_eq, hlo_eq]
  · rw [ite_eq_right hsim, ite_eq_right hsim, ite_eq_right hsim, projBall_mul_projBall]

/-- Entrywise bounds `0 ≤ killedProp ≤ contProp`. -/
lemma killedProp_bounds (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) :
    (∀ x y : X d l, 0 ≤ killedProp d l β T ω x₀ A t₁ t₂ x y) ∧
    (∀ x y : X d l, killedProp d l β T ω x₀ A t₁ t₂ x y ≤ contProp d l β T ω t₁ t₂ x y) := by
  unfold killedProp contProp
  split_ifs
  · have hstep (j : Fin (ω.1.1 + 1)) :
        (∀ x y, 0 ≤ killedSegStep d l β T ω x₀ A t₁ t₂ j x y) ∧
        (∀ x y, killedSegStep d l β T ω x₀ A t₁ t₂ j x y ≤ segStep d l β T ω t₁ t₂ j x y) := by
      unfold killedSegStep segStep
      have hdiff := killedStep_bounds (segBlocked d l T ω j.val) x₀ A
        (t := segDur β ω.1 t₁ t₂ j.val) (le_max_left 0 _)
      by_cases hlt : j.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hc : t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hP0 (x y : X d l) : 0 ≤ permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) x y := by
            unfold permMatX; split_ifs <;> norm_num
          have hA0 (x y : X d l) :
              0 ≤ (projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) * projBall d l x₀ A) x y := by
            rw [mul_projBall_apply, projBall_mul_apply]; split_ifs <;> [exact hP0 x y; exact le_rfl; exact le_rfl]
          have hAle (x y : X d l) :
              (projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) * projBall d l x₀ A) x y ≤
                permMatX (jumpPerm d l T ω ⟨j.val, hlt⟩) x y := by
            rw [mul_projBall_apply, projBall_mul_apply]; split_ifs <;> [exact le_rfl; exact hP0 x y; exact hP0 x y]
          exact matrix_nonneg_mul_le hA0 hdiff.1 hAle hdiff.2
        · rw [ite_eq_right hc, ite_eq_right hc, projBall_mul_killedStep, one_mul]
          exact hdiff
      · rw [dite_eq_right hlt, dite_eq_right hlt]; exact hdiff
    have hgen : ∀ (L : List (Fin (ω.1.1 + 1))),
        (∀ x y, 0 ≤ (L.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod x y) ∧
        (∀ x y, (L.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod x y ≤
          (L.map (segStep d l β T ω t₁ t₂)).prod x y) := by
      intro L
      induction L with
      | nil =>
        refine ⟨fun x y => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun x y => le_rfl⟩
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact matrix_nonneg_mul_le (hstep a).1 ih.1 (hstep a).2 ih.2
    exact hgen _
  · refine ⟨fun x y => by rw [projBall_apply]; split_ifs <;> norm_num,
      fun x y => by rw [projBall_apply, Matrix.one_apply]; split_ifs <;> simp_all⟩

lemma killedProp_sum_col_le_one (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (x : X d l) :
    (∑ y : X d l, killedProp d l β T ω x₀ A t₁ t₂ y x) ≤ 1 := by
  have hb := (killedProp_bounds d l β T ω x₀ A t₁ t₂).2
  calc (∑ y : X d l, killedProp d l β T ω x₀ A t₁ t₂ y x)
      ≤ ∑ y : X d l, contProp d l β T ω t₁ t₂ y x := Finset.sum_le_sum fun y _ => hb y x
    _ = 1 := (isDoublyStoch_contProp β T ω t₁ t₂).2.2 x

lemma killedProp_sum_row_le_one (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (y : X d l) :
    (∑ x : X d l, killedProp d l β T ω x₀ A t₁ t₂ y x) ≤ 1 := by
  have hb := (killedProp_bounds d l β T ω x₀ A t₁ t₂).2
  calc (∑ x : X d l, killedProp d l β T ω x₀ A t₁ t₂ y x)
      ≤ ∑ x : X d l, contProp d l β T ω t₁ t₂ y x := Finset.sum_le_sum fun x _ => hb y x
    _ = 1 := (isDoublyStoch_contProp β T ω t₁ t₂).2.1 y

/-! ### Section 3: Invariance of the blocked set under `killedStep` and `jumpPerm`, and measurability -/

lemma jumpPerm_mem_segBlocked_iff {d l : ℕ} (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin ω.1.1) (x : X d l) :
    jumpPerm d l T ω i x ∈ segBlocked d l T ω (i.val + 1) ↔ x ∈ segBlocked d l T ω i.val := by
  -- First show `confPermPrefix (i + 1) = step (e_i) * confPermPrefix i`
  have hpref : confPermPrefix d l ω.1 (i.val + 1) =
      step d l (ω.1.2.2 i) * confPermPrefix d l ω.1 i.val := by
    unfold confPermPrefix
    have hmin1 : min (i.val + 1) ω.1.1 = i.val + 1 := min_eq_left (Nat.succ_le_of_lt i.isLt)
    have hmin0 : min i.val ω.1.1 = i.val := min_eq_left i.isLt.le
    have hlist : ((List.finRange (min (i.val + 1) ω.1.1)).reverse.map fun j =>
        step d l (ω.1.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)) =
        step d l (ω.1.2.2 i) :: ((List.finRange (min i.val ω.1.1)).reverse.map fun j =>
        step d l (ω.1.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)) := by
      apply List.ext_getElem
      · simp [hmin1, hmin0]
      · intro k hk1 hk2
        simp only [List.length_map, List.length_reverse, List.length_finRange, hmin1] at hk1
        cases k with
        | zero =>
          simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
            List.getElem_finRange, List.getElem_cons_zero]
          have hfin : (⟨min (i.val + 1) ω.1.1 - 1 - 0, by omega⟩ : Fin ω.1.1) = i := by
            ext; simp [hmin1]
          exact congrArg (fun idx => step d l (ω.1.2.2 idx)) hfin
        | succ k =>
          simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
            List.getElem_finRange, List.getElem_cons_succ]
          have hfin : (⟨min (i.val + 1) ω.1.1 - 1 - (k + 1), by omega⟩ : Fin ω.1.1) =
              ⟨min i.val ω.1.1 - 1 - k, by omega⟩ := by
            ext; simp [hmin1, hmin0]; omega
          exact congrArg (fun idx => step d l (ω.1.2.2 idx)) hfin
    rw [hlist, List.prod_cons]
  have hstep_iff (y : X d l) :
      step d l (ω.1.2.2 i) y ∈ segBlocked d l T ω (i.val + 1) ↔ y ∈ segBlocked d l T ω i.val := by
    have hrev : ∀ a b : Equiv.Perm (X d l), (a * b)⁻¹ = b⁻¹ * a⁻¹ := fun a b =>
      (eq_inv_of_mul_eq_one_left (by simp [mul_assoc])).symm
    simp only [segBlocked, Finset.mem_filter, Finset.mem_univ, true_and, hpref, hrev,
      Equiv.Perm.mul_apply]
    have hinv : (step d l (ω.1.2.2 i))⁻¹ (step d l (ω.1.2.2 i) y) = y := Equiv.symm_apply_apply _ y
    rw [hinv]
  unfold jumpPerm
  by_cases hexp : isExposedRing d l T ω i
  · rw [ite_eq_left hexp]; exact hstep_iff x
  · rw [ite_eq_right hexp, Equiv.Perm.one_apply]
    have hnot1 : (ω.1.2.2 i).1 ∉ segBlocked d l T ω i.val := fun h => hexp (Or.inl h)
    have hnot2 : tip (ω.1.2.2 i) ∉ segBlocked d l T ω i.val := fun h => hexp (Or.inr h)
    by_cases hx1 : x = (ω.1.2.2 i).1
    · subst hx1
      have h1 : (ω.1.2.2 i).1 ∉ segBlocked d l T ω (i.val + 1) := by
        have := (hstep_iff (tip (ω.1.2.2 i))).not.mpr hnot2
        simpa [step, Equiv.swap_apply_right] using this
      simp [h1, hnot1]
    · by_cases hx2 : x = tip (ω.1.2.2 i)
      · subst hx2
        have h2 : tip (ω.1.2.2 i) ∉ segBlocked d l T ω (i.val + 1) := by
          have := (hstep_iff (ω.1.2.2 i).1).not.mpr hnot1
          simpa [step, Equiv.swap_apply_left] using this
        simp [h2, hnot2]
      · have hfix : step d l (ω.1.2.2 i) x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
        have h := hstep_iff x
        rwa [hfix] at h

lemma holeLap_eq_zero_of_mem_B {d l : ℕ} (B : Finset (X d l)) {x y : X d l}
    (h : x ∈ B ∨ y ∈ B) : holeLap d l B x y = 0 := by
  have h1 := holeLap_mulVec B (fun w => if w = y then (1 : ℝ) else 0) x
  have hL : (holeLap d l B).mulVec (fun w => if w = y then (1 : ℝ) else 0) x = holeLap d l B x y := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  rw [hL] at h1
  rw [h1]
  rcases h with hx | hy
  · refine Finset.sum_eq_zero fun z _ => ?_
    have hnot : holeAdj B x z = false := by
      unfold holeAdj; rw [decide_eq_false_iff_not]; exact fun hc => hc.1 hx
    simp [hnot]
  · refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzy : z = y
    · subst hzy
      have hnot : holeAdj B x z = false := by
        unfold holeAdj; rw [decide_eq_false_iff_not]; exact fun hc => hc.2.1 hy
      simp [hnot]
    · by_cases hxy : x = y
      · subst hxy
        have hnot : holeAdj B x z = false := by
          unfold holeAdj; rw [decide_eq_false_iff_not]; exact fun hc => hc.1 hy
        simp [hnot]
      · simp [hzy, hxy]

lemma killedStep_eq_zero_of_mem_notMem {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ)
    {x y : X d l} (h : (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)) :
    killedStep d l B x₀ A t x y = 0 := by
  have hpow (k : ℕ) : (t • killedLap d l B x₀ A) ^ k =
      Matrix.of fun a b => if (a ∈ B ∧ b ∉ B) ∨ (a ∉ B ∧ b ∈ B) then 0 else ((t • killedLap d l B x₀ A) ^ k) a b := by
    induction k with
    | zero =>
      ext a b; simp only [pow_zero, Matrix.of_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [ite_eq_right (show ¬ (a ∈ B ∧ a ∉ B ∨ a ∉ B ∧ a ∈ B) by tauto)]
      · simp [hab]
    | succ k ih =>
      ext a b; simp only [Matrix.of_apply]
      split_ifs with hc
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hzb : z ∈ B
        · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have h2 : (t • killedLap d l B x₀ A) z b = 0 := by
              simp only [Matrix.smul_apply, smul_eq_mul, killedLap, mul_projBall_apply, projBall_mul_apply]
              split_ifs <;> simp [holeLap_eq_zero_of_mem_B B (Or.inl hzb)]
            rw [h2, mul_zero]
          · have h1 : ((t • killedLap d l B x₀ A) ^ k) a z = 0 := by
              have h' := congrFun (congrFun ih a) z
              simp only [Matrix.of_apply, ite_eq_left (show a ∈ B ∧ z ∉ B ∨ a ∉ B ∧ z ∈ B from Or.inr ⟨ha, hzb⟩)] at h'
              exact h'
            rw [h1, zero_mul]
        · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have h1 : ((t • killedLap d l B x₀ A) ^ k) a z = 0 := by
              have h' := congrFun (congrFun ih a) z
              simp only [Matrix.of_apply, ite_eq_left (show a ∈ B ∧ z ∉ B ∨ a ∉ B ∧ z ∈ B from Or.inl ⟨ha, hzb⟩)] at h'
              exact h'
            rw [h1, zero_mul]
          · have h2 : (t • killedLap d l B x₀ A) z b = 0 := by
              simp only [Matrix.smul_apply, smul_eq_mul, killedLap, mul_projBall_apply, projBall_mul_apply]
              split_ifs <;> simp [holeLap_eq_zero_of_mem_B B (Or.inr hb)]
            rw [h2, mul_zero]
      · rfl
  -- Sum the exponential power series entrywise
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM (t • killedLap d l B x₀ A))
  have hentry : matExp (t • killedLap d l B x₀ A) x y = 0 := by
    let hclm_eval : ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) x).comp
        (ContinuousLinearMap.apply ℝ (X d l → ℝ) (Pi.single y 1))
    have hclm_eval_eq (T : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) : hclm_eval T = clmToMat T x y := by
      simp [hclm_eval, clmToMat]
    have hs' := hseries.map hclm_eval hclm_eval.continuous
    have hzero_terms : ∀ k : ℕ, hclm_eval ((k.factorial : ℝ)⁻¹ • (matToCLM (t • killedLap d l B x₀ A)) ^ k) = 0 := by
      intro k
      rw [map_smul, smul_eq_mul, hclm_eval_eq]
      have hp : clmToMat ((matToCLM (t • killedLap d l B x₀ A)) ^ k) = (t • killedLap d l B x₀ A) ^ k := by
        induction k with
        | zero => simp [clmToMat_one]
        | succ k ihk => rw [pow_succ, pow_succ, clmToMat_mul, ihk, clmToMat_matToCLM]
      rw [hp]
      have h0 := congrFun (congrFun (hpow k) x) y
      simp only [Matrix.of_apply, ite_eq_left h] at h0
      rw [h0, mul_zero]
    have hev_exp : hclm_eval (NormedSpace.exp (matToCLM (t • killedLap d l B x₀ A))) =
        matExp (t • killedLap d l B x₀ A) x y := hclm_eval_eq _
    rw [← hev_exp]
    have hs0 : HasSum (fun _ : ℕ => (0 : ℝ)) (hclm_eval (NormedSpace.exp (matToCLM (t • killedLap d l B x₀ A)))) := by
      simpa [Function.comp_def, hzero_terms] using hs'
    exact (hasSum_zero.unique hs0).symm
  unfold killedStep
  rw [mul_projBall_apply, projBall_mul_apply]
  split_ifs <;> simp [hentry]

lemma killedStep_mulVec_eq_zero_on_B {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A t : ℝ)
    {v : X d l → ℝ} (hv : ∀ z ∈ B, v z = 0) {x : X d l} (hx : x ∈ B) :
    (killedStep d l B x₀ A t).mulVec v x = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ B
  · rw [hv y hy, mul_zero]
  · rw [killedStep_eq_zero_of_mem_notMem B x₀ A t (Or.inl ⟨hx, hy⟩), zero_mul]

/-- Number of rings occurring at or before time `t`. -/
noncomputable def segIdxLe {d l : ℕ} (ωc : TimedConf (E d l)) (t : ℝ) : ℕ :=
  ((List.finRange ωc.1).filter fun i => decide (ωc.2.1 i ≤ t)).length

lemma segIdxLe_le_card {d l : ℕ} (ωc : TimedConf (E d l)) (t : ℝ) :
    segIdxLe ωc t ≤ ωc.1 := by
  simpa [segIdxLe] using List.length_filter_le (fun i => decide (ωc.2.1 i ≤ t)) (List.finRange ωc.1)

lemma segIdxLe_zero {d l : ℕ} {β : ℝ} {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β) :
    segIdxLe ωc 0 = 0 := by
  unfold segIdxLe
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i _
  rw [decide_eq_true_eq, not_le]
  exact (hsim.2 i).1

lemma segIdxLe_beta {d l : ℕ} {β : ℝ} {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β) :
    segIdxLe ωc β = ωc.1 := by
  unfold segIdxLe
  have hflt : ((List.finRange ωc.1).filter fun i => decide (ωc.2.1 i ≤ β)) = List.finRange ωc.1 :=
    List.filter_eq_self.mpr fun i _ => decide_eq_true (hsim.2 i).2.le
  rw [hflt, List.length_finRange]

lemma segIdxLe_iff_lt {d l : ℕ} {β : ℝ} {ωc : TimedConf (E d l)}
    (hsim : ωc.2.1 ∈ simplex ωc.1 β) (t : ℝ) (i : Fin ωc.1) :
    ωc.2.1 i ≤ t ↔ i.val < segIdxLe ωc t := by
  let S : Finset (Fin ωc.1) := Finset.univ.filter fun r => ωc.2.1 r ≤ t
  have hScard : S.card = segIdxLe ωc t := by
    have hto : ((List.finRange ωc.1).filter fun r => decide (ωc.2.1 r ≤ t)).toFinset = S := by
      ext r; simp [S]
    rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    rfl
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun r : Fin ωc.1 => r.val ≤ i.val) ⊆ S := fun r hr => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases eq_or_lt_of_le (Finset.mem_filter.mp hr).2 with heq | hlt
      · exact (Fin.ext heq : r = i) ▸ hi
      · exact (hsim.1 hlt).le.trans hi
    have hcnt : (Finset.univ.filter fun r : Fin ωc.1 => r.val ≤ i.val).card = i.val + 1 := by
      have heq' : (Finset.univ.filter fun r : Fin ωc.1 => r.val ≤ i.val) =
          (Finset.range (i.val + 1)).attach.image fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff]
        constructor
        · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr (by omega)⟩, rfl⟩
        · rintro ⟨⟨a, ha⟩, rfl⟩; have := Finset.mem_range.mp ha; omega
      rw [heq', Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hle' := Finset.card_le_card hsub
    omega
  · intro hilt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun a : Fin ωc.1 => a.val < i.val := fun a ha => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact hnot ((Fin.ext heq : i = a) ▸ (Finset.mem_filter.mp ha).2)
      · exact hnot ((hsim.1 hlt).le.trans (Finset.mem_filter.mp ha).2)
    have hcnt : (Finset.univ.filter fun a : Fin ωc.1 => a.val < i.val).card = i.val := by
      have heq' : (Finset.univ.filter fun a : Fin ωc.1 => a.val < i.val) =
          (Finset.range i.val).attach.image fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff]
        constructor
        · intro ha; exact ⟨⟨a.val, Finset.mem_range.mpr ha⟩, rfl⟩
        · rintro ⟨⟨b, hb⟩, rfl⟩; exact Finset.mem_range.mp hb
      rw [heq', Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hle' := Finset.card_le_card hsub
    omega

lemma segBlocked_zero_eq_contBlocked0 (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) :
    segBlocked d l T ω 0 = contBlocked0 d l T ω := by
  have hpref : confPermPrefix d l ω.1 0 = 1 := by
    unfold confPermPrefix
    have hnil : List.finRange (min 0 ω.1.1) = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil]; simp
  ext x; simp [segBlocked, hpref]

lemma confPermPrefix_last (d l : ℕ) (ωc : TimedConf (E d l)) :
    confPermPrefix d l ωc ωc.1 = confPerm ωc := by
  unfold confPermPrefix confPerm netFwd net
  have hlist : ((List.finRange (min ωc.1 ωc.1)).reverse.map fun j =>
      step d l (ωc.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)) =
      (List.finRange ωc.1).reverse.map fun j => step d l (ωc.2.2 j) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_reverse, List.length_finRange, min_self] at hk1
      simp only [List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
      have hfin : (⟨min ωc.1 ωc.1 - 1 - k, by omega⟩ : Fin ωc.1) = ⟨ωc.1 - 1 - k, by omega⟩ := by
        ext; simp
      exact congrArg (fun idx => step d l (ωc.2.2 idx)) hfin
  rw [hlist]
  have hrev : (List.finRange ωc.1).reverse = (List.finRange ωc.1).map Fin.rev := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_reverse, List.length_finRange] at hk1
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, List.getElem_map]
      ext; simp [Fin.val_rev]; omega
  rw [hrev, List.map_map]; rfl

lemma segBlocked_last_eq_contBlocked0 (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) :
    segBlocked d l T ω ω.1.1 = contBlocked0 d l T ω := by
  have hperm := confPermPrefix_last d l ω.1
  ext x
  simp only [segBlocked, Finset.mem_filter, Finset.mem_univ, true_and, hperm]
  unfold contBlocked0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcyc : cycleSet d l (confPerm ω.1) ((confPerm ω.1)⁻¹ x) = cycleSet d l (confPerm ω.1) x := by
    ext y
    simp only [mem_cycleSet_iff_iterate]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hk
        subst hk
        obtain ⟨m, hmpos, _, hm⟩ := exists_pos_iterate_eq_of_perm (confPerm ω.1) x
        refine ⟨m - 1, ?_⟩
        have h1 : (confPerm ω.1 : X d l → X d l) ((confPerm ω.1 : X d l → X d l)^[m - 1] x) = x := by
          rw [← Function.iterate_succ_apply' (confPerm ω.1), show (m - 1).succ = m by omega]; exact hm
        have h2 := congrArg (fun z => (confPerm ω.1)⁻¹ z) h1
        have hsymm : (confPerm ω.1)⁻¹ ((confPerm ω.1) ((confPerm ω.1 : X d l → X d l)^[m - 1] x)) =
            (confPerm ω.1 : X d l → X d l)^[m - 1] x := Equiv.symm_apply_apply (confPerm ω.1) _
        rw [hsymm] at h2; exact h2
      | succ k =>
        refine ⟨k, ?_⟩
        rw [Function.iterate_succ_apply] at hk
        have happ : (confPerm ω.1) ((confPerm ω.1)⁻¹ x) = x := Equiv.apply_symm_apply (confPerm ω.1) x
        rwa [happ] at hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have happ : (confPerm ω.1) ((confPerm ω.1)⁻¹ x) = x := Equiv.apply_symm_apply (confPerm ω.1) x
      rw [Function.iterate_succ_apply, happ]
      exact hk
  have havoid : (confPerm ω.1)⁻¹ x ∈ avoidSet d l (confPerm ω.1) ω.2 ↔ x ∈ avoidSet d l (confPerm ω.1) ω.2 := by
    simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, hcyc]
  simp only [havoid, hcyc]

lemma segBlocked_segIdxLe_eq_contBlockedAt {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    {u : ℝ} (hu0 : 0 ≤ u) (huβ : u ≤ β) (hnot : ∀ i : Fin ω.1.1, ω.1.2.1 i ≠ u) :
    segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω := by
  let j : Fin (ω.1.1 + 1) := ⟨segIdxLe ω.1 u, Nat.lt_succ_of_le (segIdxLe_le_card ω.1 u)⟩
  by_cases hu_zero : u = 0
  · subst hu_zero
    rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
    ext x
    have hcb : confPermBefore (0 : ℝ) ω.1 = 1 := by
      unfold confPermBefore
      have hflt : (List.finRange ω.1.1).filter (fun i => decide (ω.1.2.1 i < 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun i _ => by
          rw [decide_eq_true_eq, not_lt]; exact (hsim.2 i).1.le
      rw [hflt]; simp
    simp [contBlockedAt, hcb]
  · by_cases hu_beta : u = β
    · rw [hu_beta, segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
      have hcb : confPermBefore β ω.1 = confPerm ω.1 := by
        unfold confPermBefore confPerm netFwd net
        have hflt : (List.finRange ω.1.1).filter (fun i => decide (ω.1.2.1 i < β)) = List.finRange ω.1.1 :=
          List.filter_eq_self.mpr fun i _ => decide_eq_true (hsim.2 i).2
        rw [hflt]
        have hrev : (List.finRange ω.1.1).reverse = (List.finRange ω.1.1).map Fin.rev := by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.length_reverse, List.length_finRange] at hk1
            simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, List.getElem_map]
            ext; simp [Fin.val_rev]; omega
        rw [hrev, List.map_map]; rfl
      have h1 : contBlockedAt d l T β ω = segBlocked d l T ω ω.1.1 := by
        ext x; simp [contBlockedAt, segBlocked, hcb, confPermPrefix_last]
      rw [h1, segBlocked_last_eq_contBlocked0]
    · have hu1 : ringTime β ω.1 j.val < u := by
        unfold ringTime
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0]; exact lt_of_le_of_ne hu0 (Ne.symm hu_zero)
        · have hjn : j.val ≤ ω.1.1 := segIdxLe_le_card ω.1 u
          rw [dite_eq_right hj0, dite_eq_left hjn]
          have hj_gt : 0 < j.val := Nat.pos_of_ne_zero hj0
          have hle : ω.1.2.1 ⟨j.val - 1, by omega⟩ ≤ u :=
            (segIdxLe_iff_lt hsim u ⟨j.val - 1, by omega⟩).mpr (by dsimp only [j] at hj_gt ⊢; omega)
          exact lt_of_le_of_ne hle (hnot _)
      have hu2 : u < ringTime β ω.1 (j.val + 1) := by
        by_cases hjn : j.val < ω.1.1
        · rw [ringTime_succ_of_lt β ω.1 hjn]
          have hgt : ¬ ω.1.2.1 ⟨j.val, hjn⟩ ≤ u := fun hle => by
            have := (segIdxLe_iff_lt hsim u ⟨j.val, hjn⟩).mp hle
            dsimp only [j] at this; omega
          exact lt_of_not_ge hgt
        · have hjeq : j.val = ω.1.1 := by have := segIdxLe_le_card ω.1 u; dsimp only [j] at hjn ⊢; omega
          rw [hjeq, ringTime_last]
          exact lt_of_le_of_ne huβ hu_beta
      exact (contBlockedAt_eq_segBlocked hβ T hsim j hu1 hu2).symm

/-- Exact blocked-set invariance for `killedProp`: if `v` vanishes on `segBlocked (segIdxLe t₁)`,
    then `killedProp t₁ t₂ *ᵥ v` vanishes on `segBlocked (segIdxLe t₂)`. -/
lemma killedProp_mulVec_vanishes_on_segBlocked {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    {v : X d l → ℝ} (hv : ∀ x ∈ segBlocked d l T ω (segIdxLe ω.1 t₁), v x = 0) :
    ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), (killedProp d l β T ω x₀ A t₁ t₂).mulVec v y = 0 := by
  set k₁ := segIdxLe ω.1 t₁
  set k₂ := segIdxLe ω.1 t₂
  have hk12 : k₁ ≤ k₂ := by
    by_contra hgt; push Not at hgt
    have hk2_lt : k₂ < ω.1.1 := lt_of_lt_of_le hgt (segIdxLe_le_card ω.1 t₁)
    have h1 := (segIdxLe_iff_lt hsim t₁ ⟨k₂, hk2_lt⟩).mpr hgt
    have h2 : k₂ < k₂ := (segIdxLe_iff_lt hsim t₂ ⟨k₂, hk2_lt⟩).mp (h1.trans h12)
    exact lt_irrefl _ h2
  -- Induct on initial segment `r = 0, ..., ω.1.1 + 1` of the product in `killedProp`!
  have hprefix : ∀ (r : ℕ) (hr : r ≤ ω.1.1 + 1),
      ∀ y ∈ segBlocked d l T ω (min (max k₁ r) k₂),
        ((((List.finRange r).reverse.map fun j : Fin r =>
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod).mulVec v y = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ y hy
      change (1 : Matrix (X d l) (X d l) ℝ).mulVec v y = 0
      rw [Matrix.one_mulVec]
      have hidx : min (max k₁ 0) k₂ = k₁ := by omega
      rw [hidx] at hy
      exact hv y hy
    | succ r ih =>
      intro hr
      have hr' : r ≤ ω.1.1 + 1 := Nat.le_of_succ_le hr
      have hprod : (((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod =
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ *
          (((List.finRange r).reverse.map fun j : Fin r =>
            killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩)).prod := by
        rw [finRange_reverse_succ, List.map_cons, List.prod_cons, List.map_map]; rfl
      intro y hy
      change (((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
        killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod.mulVec v y = 0
      rw [hprod, ← Matrix.mulVec_mulVec]
      set w := (((List.finRange r).reverse.map fun j : Fin r =>
        killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩)).prod.mulVec v
      have hw : ∀ z ∈ segBlocked d l T ω (min (max k₁ r) k₂), w z = 0 := ih hr'
      by_cases hlt1 : r < k₁
      · -- `r < k₁`: `segDur = 0` and ring `r` is `≤ t₁`, so `killedSegStep r = projBall`!
        have hr_lt_n : r < ω.1.1 := lt_of_lt_of_le hlt1 (segIdxLe_le_card ω.1 t₁)
        have hring_le : ω.1.2.1 ⟨r, hr_lt_n⟩ ≤ t₁ := (segIdxLe_iff_lt hsim t₁ ⟨r, hr_lt_n⟩).mpr hlt1
        have hdur0 : segDur β ω.1 t₁ t₂ r = 0 := by
          unfold segDur; refine max_eq_left ?_
          have h1 : min t₂ (ringTime β ω.1 (r + 1)) ≤ ringTime β ω.1 (r + 1) := min_le_right _ _
          have h2 : t₁ ≤ max t₁ (ringTime β ω.1 r) := le_max_left _ _
          rw [ringTime_succ_of_lt β ω.1 hr_lt_n] at h1 ⊢; linarith
        have hstepP : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ = projBall d l x₀ A := by
          unfold killedSegStep; rw [hdur0, killedStep_zero, dite_eq_left hr_lt_n,
            ite_eq_right (by intro h; linarith [h.1]), projBall_mul_projBall]
        rw [hstepP, projBall_mulVec]
        have hidx : min (max k₁ (r + 1)) k₂ = min (max k₁ r) k₂ := by omega
        rw [hidx] at hy
        split_ifs <;> [exact hw y hy; rfl]
      · by_cases hge2 : k₂ ≤ r
        · -- `k₂ ≤ r`: either `r = k₂` (no jump since `t_r > t₂`, diffusion on `segBlocked k₂`!), or `r > k₂` (`segDur = 0`, no jump)
          have hidx1 : min (max k₁ r) k₂ = k₂ := by omega
          have hidx2 : min (max k₁ (r + 1)) k₂ = k₂ := by omega
          rw [hidx1] at hw; rw [hidx2] at hy
          by_cases heq2 : r = k₂
          · have hstepD : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ =
                killedStep d l (segBlocked d l T ω r) x₀ A (segDur β ω.1 t₁ t₂ r) := by
              unfold killedSegStep
              by_cases hrn : r < ω.1.1
              · rw [dite_eq_left hrn, ite_eq_right (by
                  intro h; have := (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mp h.2; dsimp only at this; omega),
                  projBall_mul_killedStep]
              · rw [dite_eq_right hrn]
            rw [hstepD, heq2]
            exact killedStep_mulVec_eq_zero_on_B _ _ _ _ hw hy
          · -- `r > k₂`: `ringTime r ≥ ringTime (k₂ + 1) > t₂`, so `segDur = 0` and no jump!
            have hgt2 : k₂ < r := by omega
            have hk2n : k₂ < ω.1.1 := by omega
            have hrt_gt : t₂ < ringTime β ω.1 r := by
              have h1 : t₂ < ω.1.2.1 ⟨k₂, hk2n⟩ := lt_of_not_ge fun hle => by
                have := (segIdxLe_iff_lt hsim t₂ ⟨k₂, hk2n⟩).mp hle; dsimp only at this; omega
              rw [← ringTime_succ_of_lt β ω.1 hk2n] at h1
              exact lt_of_lt_of_le h1 (ringTime_mono hβ hsim (by omega) (by omega))
            have hdur0 : segDur β ω.1 t₁ t₂ r = 0 := by
              unfold segDur; refine max_eq_left ?_
              have h1 : min t₂ (ringTime β ω.1 (r + 1)) ≤ t₂ := min_le_left _ _
              have h2 : ringTime β ω.1 r ≤ max t₁ (ringTime β ω.1 r) := le_max_right _ _
              linarith
            have hstepP : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ = projBall d l x₀ A := by
              unfold killedSegStep; rw [hdur0, killedStep_zero]
              by_cases hrn : r < ω.1.1
              · rw [dite_eq_left hrn, ite_eq_right (by
                  intro h; have := (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mp h.2; dsimp only at this; omega),
                  projBall_mul_projBall]
              · rw [dite_eq_right hrn]
            rw [hstepP, projBall_mulVec]
            split_ifs <;> [exact hw y hy; rfl]
        · -- `k₁ ≤ r < k₂`: diffusion on `segBlocked r`, followed by `projBall * permMatX (jumpPerm r) * projBall`!
          have hrn : r < ω.1.1 := lt_of_lt_of_le (by omega) (segIdxLe_le_card ω.1 t₂)
          have hidx1 : min (max k₁ r) k₂ = r := by omega
          have hidx2 : min (max k₁ (r + 1)) k₂ = r + 1 := by omega
          rw [hidx1] at hw; rw [hidx2] at hy
          have ht_in : t₁ < ω.1.2.1 ⟨r, hrn⟩ ∧ ω.1.2.1 ⟨r, hrn⟩ ≤ t₂ := by
            refine ⟨lt_of_not_ge fun hle => ?_, (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mpr (by dsimp only; omega)⟩
            have := (segIdxLe_iff_lt hsim t₁ ⟨r, hrn⟩).mp hle; dsimp only at this; omega
          have hstepJ : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ =
              projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨r, hrn⟩) * projBall d l x₀ A *
                killedStep d l (segBlocked d l T ω r) x₀ A (segDur β ω.1 t₁ t₂ r) := by
            unfold killedSegStep; rw [dite_eq_left hrn, ite_eq_left ht_in]
          rw [hstepJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            projBall_mulVec]
          split_ifs with hyA
          · rw [permMatX_jumpPerm_mulVec, projBall_mulVec]
            split_ifs with hjA
            · have hj_mem : jumpPerm d l T ω ⟨r, hrn⟩ y ∈ segBlocked d l T ω r := by
                have hsq : jumpPerm d l T ω ⟨r, hrn⟩ (jumpPerm d l T ω ⟨r, hrn⟩ y) = y := by
                  unfold jumpPerm; split_ifs
                  · exact Equiv.swap_apply_self _ _ _
                  · rfl
                exact (jumpPerm_mem_segBlocked_iff T ω ⟨r, hrn⟩ _).mp (hsq.symm ▸ hy)
              exact killedStep_mulVec_eq_zero_on_B _ _ _ _ hw hj_mem
            · rfl
          · rfl
  have hfull := hprefix (ω.1.1 + 1) le_rfl
  have hidx : min (max k₁ (ω.1.1 + 1)) k₂ = k₂ := by
    have := segIdxLe_le_card ω.1 t₂; omega
  rw [hidx] at hfull
  intro y hy
  have hkp : killedProp d l β T ω x₀ A t₁ t₂ =
      ((List.finRange (ω.1.1 + 1)).reverse.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod := by
    unfold killedProp; rw [ite_eq_left hsim]
  rw [hkp]
  exact hfull y hy

/-- Entrywise zero on mixed blocked/unblocked endpoints: `killedProp t₁ t₂ y x = 0`
    whenever `x ∉ segBlocked (segIdxLe t₁)` and `y ∈ segBlocked (segIdxLe t₂)` (or vice versa!). -/
lemma killedProp_eq_zero_of_notMem_mem_segBlocked {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    {x y : X d l}
    (hx : x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁))
    (hy : y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂)) :
    killedProp d l β T ω x₀ A t₁ t₂ y x = 0 := by
  have hmv := killedProp_mulVec_vanishes_on_segBlocked hβ T hsim x₀ A ht1 h12 ht2
    (v := fun z => if z = x then (1 : ℝ) else 0)
    (fun z hz => ite_eq_right fun h : z = x => hx (h ▸ hz)) y hy
  simpa [Matrix.mulVec, dotProduct] using hmv

/-- Dual blocked-set invariance for `(killedProp t₁ t₂)ᵀ`: if `v` vanishes on `segBlocked (segIdxLe t₂)`,
    then `(killedProp t₁ t₂)ᵀ *ᵥ v` vanishes on `segBlocked (segIdxLe t₁)` (by symmetry!). -/
lemma killedProp_transpose_mulVec_vanishes_on_segBlocked {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (x₀ : X d l) (A : ℝ) {t₁ t₂ : ℝ}
    (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    {v : X d l → ℝ} (hv : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), v y = 0) :
    ∀ x ∈ segBlocked d l T ω (segIdxLe ω.1 t₁),
      (killedProp d l β T ω x₀ A t₁ t₂).transpose.mulVec v x = 0 := by
  -- Prove the complementary entrywise vanishing: `x ∈ segBlocked k₁ ∧ y ∉ segBlocked k₂ → killedProp y x = 0`
  have hentry : ∀ x ∈ segBlocked d l T ω (segIdxLe ω.1 t₁), ∀ y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂),
      killedProp d l β T ω x₀ A t₁ t₂ y x = 0 := by
    intro x hx y hy
    -- Same induction as `killedProp_mulVec_vanishes_on_segBlocked`, with `B` replaced by `Bᶜ`!
    set k₁ := segIdxLe ω.1 t₁
    set k₂ := segIdxLe ω.1 t₂
    have hk12 : k₁ ≤ k₂ := by
      by_contra hgt; push Not at hgt
      have hk2_lt : k₂ < ω.1.1 := lt_of_lt_of_le hgt (segIdxLe_le_card ω.1 t₁)
      have h1 := (segIdxLe_iff_lt hsim t₁ ⟨k₂, hk2_lt⟩).mpr hgt
      have h2 : k₂ < k₂ := (segIdxLe_iff_lt hsim t₂ ⟨k₂, hk2_lt⟩).mp (h1.trans h12)
      exact lt_irrefl _ h2
    let δ : X d l → ℝ := fun z => if z = x then 1 else 0
    have hδ : ∀ z ∉ segBlocked d l T ω k₁, δ z = 0 := fun z hz => ite_eq_right fun h : z = x => hz (h ▸ hx)
    have hprefix : ∀ (r : ℕ) (hr : r ≤ ω.1.1 + 1),
        ∀ z ∉ segBlocked d l T ω (min (max k₁ r) k₂),
          ((((List.finRange r).reverse.map fun j : Fin r =>
            killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod).mulVec δ z = 0 := by
      intro r
      induction r with
      | zero =>
        intro _ z hz
        change (1 : Matrix (X d l) (X d l) ℝ).mulVec δ z = 0
        rw [Matrix.one_mulVec]
        have hidx : min (max k₁ 0) k₂ = k₁ := by omega
        rw [hidx] at hz; exact hδ z hz
      | succ r ih =>
        intro hr
        have hr' : r ≤ ω.1.1 + 1 := Nat.le_of_succ_le hr
        have hprod : (((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
            killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod =
            killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ *
            (((List.finRange r).reverse.map fun j : Fin r =>
              killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩)).prod := by
          rw [finRange_reverse_succ, List.map_cons, List.prod_cons, List.map_map]; rfl
        intro z hz
        change (((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)).prod.mulVec δ z = 0
        rw [hprod, ← Matrix.mulVec_mulVec]
        set w := (((List.finRange r).reverse.map fun j : Fin r =>
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩)).prod.mulVec δ
        have hw : ∀ a ∉ segBlocked d l T ω (min (max k₁ r) k₂), w a = 0 := ih hr'
        have hstep_compl (B : Finset (X d l)) (t : ℝ) {u : X d l → ℝ} (hu : ∀ a ∉ B, u a = 0)
            {a : X d l} (ha : a ∉ B) : (killedStep d l B x₀ A t).mulVec u a = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b ∈ B
          · rw [killedStep_eq_zero_of_mem_notMem B x₀ A t (Or.inr ⟨ha, hb⟩), zero_mul]
          · rw [hu b hb, mul_zero]
        by_cases hlt1 : r < k₁
        · have hr_lt_n : r < ω.1.1 := lt_of_lt_of_le hlt1 (segIdxLe_le_card ω.1 t₁)
          have hring_le : ω.1.2.1 ⟨r, hr_lt_n⟩ ≤ t₁ := (segIdxLe_iff_lt hsim t₁ ⟨r, hr_lt_n⟩).mpr hlt1
          have hdur0 : segDur β ω.1 t₁ t₂ r = 0 := by
            unfold segDur; refine max_eq_left ?_
            have h1 : min t₂ (ringTime β ω.1 (r + 1)) ≤ ringTime β ω.1 (r + 1) := min_le_right _ _
            have h2 : t₁ ≤ max t₁ (ringTime β ω.1 r) := le_max_left _ _
            rw [ringTime_succ_of_lt β ω.1 hr_lt_n] at h1 ⊢; linarith
          have hstepP : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ = projBall d l x₀ A := by
            unfold killedSegStep; rw [hdur0, killedStep_zero, dite_eq_left hr_lt_n,
              ite_eq_right (by intro h; linarith [h.1]), projBall_mul_projBall]
          rw [hstepP, projBall_mulVec]
          have hidx : min (max k₁ (r + 1)) k₂ = min (max k₁ r) k₂ := by omega
          rw [hidx] at hz; split_ifs <;> [exact hw z hz; rfl]
        · by_cases hge2 : k₂ ≤ r
          · have hidx1 : min (max k₁ r) k₂ = k₂ := by omega
            have hidx2 : min (max k₁ (r + 1)) k₂ = k₂ := by omega
            rw [hidx1] at hw; rw [hidx2] at hz
            by_cases heq2 : r = k₂
            · have hstepD : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ =
                  killedStep d l (segBlocked d l T ω r) x₀ A (segDur β ω.1 t₁ t₂ r) := by
                unfold killedSegStep
                by_cases hrn : r < ω.1.1
                · rw [dite_eq_left hrn, ite_eq_right (by
                    intro h; have := (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mp h.2; dsimp only at this; omega),
                    projBall_mul_killedStep]
                · rw [dite_eq_right hrn]
              rw [hstepD, heq2]; exact hstep_compl _ _ hw hz
            · have hgt2 : k₂ < r := by omega
              have hk2n : k₂ < ω.1.1 := by omega
              have hrt_gt : t₂ < ringTime β ω.1 r := by
                have h1 : t₂ < ω.1.2.1 ⟨k₂, hk2n⟩ := lt_of_not_ge fun hle => by
                  have := (segIdxLe_iff_lt hsim t₂ ⟨k₂, hk2n⟩).mp hle; dsimp only at this; omega
                rw [← ringTime_succ_of_lt β ω.1 hk2n] at h1
                exact lt_of_lt_of_le h1 (ringTime_mono hβ hsim (by omega) (by omega))
              have hdur0 : segDur β ω.1 t₁ t₂ r = 0 := by
                unfold segDur; refine max_eq_left ?_
                have h1 : min t₂ (ringTime β ω.1 (r + 1)) ≤ t₂ := min_le_left _ _
                have h2 : ringTime β ω.1 r ≤ max t₁ (ringTime β ω.1 r) := le_max_right _ _
                linarith
              have hstepP : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ = projBall d l x₀ A := by
                unfold killedSegStep; rw [hdur0, killedStep_zero]
                by_cases hrn : r < ω.1.1
                · rw [dite_eq_left hrn, ite_eq_right (by
                    intro h; have := (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mp h.2; dsimp only at this; omega),
                    projBall_mul_projBall]
                · rw [dite_eq_right hrn]
              rw [hstepP, projBall_mulVec]; split_ifs <;> [exact hw z hz; rfl]
          · have hrn : r < ω.1.1 := lt_of_lt_of_le (by omega) (segIdxLe_le_card ω.1 t₂)
            have hidx1 : min (max k₁ r) k₂ = r := by omega
            have hidx2 : min (max k₁ (r + 1)) k₂ = r + 1 := by omega
            rw [hidx1] at hw; rw [hidx2] at hz
            have ht_in : t₁ < ω.1.2.1 ⟨r, hrn⟩ ∧ ω.1.2.1 ⟨r, hrn⟩ ≤ t₂ := by
              refine ⟨lt_of_not_ge fun hle => ?_, (segIdxLe_iff_lt hsim t₂ ⟨r, hrn⟩).mpr (by dsimp only; omega)⟩
              have := (segIdxLe_iff_lt hsim t₁ ⟨r, hrn⟩).mp hle; dsimp only at this; omega
            have hstepJ : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨r, hr⟩ =
                projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨r, hrn⟩) * projBall d l x₀ A *
                  killedStep d l (segBlocked d l T ω r) x₀ A (segDur β ω.1 t₁ t₂ r) := by
              unfold killedSegStep; rw [dite_eq_left hrn, ite_eq_left ht_in]
            rw [hstepJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              projBall_mulVec]
            split_ifs with hzA
            · rw [permMatX_jumpPerm_mulVec, projBall_mulVec]
              split_ifs with hjA
              · have hj_not : jumpPerm d l T ω ⟨r, hrn⟩ z ∉ segBlocked d l T ω r := by
                  intro hmem
                  have hsq : jumpPerm d l T ω ⟨r, hrn⟩ (jumpPerm d l T ω ⟨r, hrn⟩ z) = z := by
                    unfold jumpPerm; split_ifs
                    · exact Equiv.swap_apply_self _ _ _
                    · rfl
                  exact hz (hsq ▸ (jumpPerm_mem_segBlocked_iff T ω ⟨r, hrn⟩ _).mpr hmem)
                exact hstep_compl _ _ hw hj_not
              · rfl
            · rfl
    have hfull := hprefix (ω.1.1 + 1) le_rfl
    have hidx : min (max k₁ (ω.1.1 + 1)) k₂ = k₂ := by
      have := segIdxLe_le_card ω.1 t₂; omega
    rw [hidx] at hfull
    have hkp : killedProp d l β T ω x₀ A t₁ t₂ =
        ((List.finRange (ω.1.1 + 1)).reverse.map (killedSegStep d l β T ω x₀ A t₁ t₂)).prod := by
      unfold killedProp; rw [ite_eq_left hsim]
    have hmv := hfull y hy
    rw [← hkp] at hmv
    simpa [δ, Matrix.mulVec, dotProduct] using hmv
  intro x hx
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂)
  · rw [hv y hy, mul_zero]
  · rw [hentry x hx y hy, zero_mul]

/-- Direct measurability of every entry of `killedProp d l β T ω x₀ A t₁ t₂`. -/
lemma measurable_killedProp_entry {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (x₀ : X d l) (A t₁ t₂ : ℝ) (x y : X d l) :
    Measurable (fun ω : TimedConf (E d l) × (X d l → Bool) =>
      killedProp d l β T ω x₀ A t₁ t₂ x y) := by
  refine measurable_of_finite_snd fun ωp => ?_
  refine measurable_from_sigma' fun n => ?_
  refine measurable_of_finite_snd fun e => ?_
  have heq : (fun t : Fin n → ℝ => killedProp d l β T (⟨n, (t, e)⟩, ωp) x₀ A t₁ t₂ x y) =
      fun t => if t ∈ simplex n β then
        ((List.finRange (n + 1)).reverse.map
          (fun j => killedSegStep d l β T (⟨n, (t, e)⟩, ωp) x₀ A t₁ t₂ j)).prod x y
      else projBall d l x₀ A x y := by
    funext t; unfold killedProp; split_ifs <;> rfl
  rw [heq]
  refine Measurable.ite (measurableSet_simplex n β) ?_ measurable_const
  have hseg (j : Fin (n + 1)) (a b : X d l) :
      Measurable (fun t : Fin n → ℝ => killedSegStep d l β T (⟨n, (t, e)⟩, ωp) x₀ A t₁ t₂ j a b) := by
    have hring (k : ℕ) : Measurable (fun t : Fin n → ℝ => ringTime (d := d) (l := l) β ⟨n, (t, e)⟩ k) := by
      unfold ringTime
      by_cases hk : k = 0
      · simp only [dite_eq_left hk]; exact measurable_const
      · by_cases hkn : k ≤ n
        · simp only [dite_eq_right hk, dite_eq_left hkn]
          exact measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)
        · simp only [dite_eq_right hk, dite_eq_right hkn]; exact measurable_const
    have hdur : Measurable (fun t : Fin n → ℝ => segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) := by
      unfold segDur
      exact measurable_const.max ((measurable_const.min (hring (j.val + 1))).sub
        (measurable_const.max (hring j.val)))
    let B : Finset (X d l) := segBlocked d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) j.val
    have hB_const (t : Fin n → ℝ) : segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val = B := by
      ext z; simp only [B, segBlocked, contBlocked0, confPerm, confPermPrefix]; rfl
    have hdiff (u v : X d l) :
        Measurable (fun t : Fin n → ℝ =>
          killedStep d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val) x₀ A
            (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) u v) := by
      have heq' : (fun t : Fin n → ℝ =>
          killedStep d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val) x₀ A
            (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) u v) =
          (fun s : ℝ => if v ∈ ballT d l x₀ A ∧ u ∈ ballT d l x₀ A then
            (matExp (s • killedLap d l B x₀ A)).mulVec (fun w => if w = v then 1 else 0) u else 0) ∘
            (fun t : Fin n → ℝ => segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) := by
        funext t
        rw [hB_const t]
        dsimp only [Function.comp_def, killedStep]
        rw [mul_projBall_apply, projBall_mul_apply]
        by_cases hv : v ∈ ballT d l x₀ A
        · by_cases hu : u ∈ ballT d l x₀ A
          · have hvu : v ∈ ballT d l x₀ A ∧ u ∈ ballT d l x₀ A := ⟨hv, hu⟩
            simp only [ite_eq_left hv, ite_eq_left hu, ite_eq_left hvu, Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single v]
            · simp
            · intro w _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ v) hm
          · simp [hv, hu]
        · simp [hv]
      rw [heq']
      by_cases huv : v ∈ ballT d l x₀ A ∧ u ∈ ballT d l x₀ A
      · have hbase : Continuous fun s : ℝ =>
            (matExp (s • killedLap d l B x₀ A)).mulVec (fun w => if w = v then 1 else 0) u :=
          (continuous_apply u).comp (continuous_matExp_mulVec (killedLap d l B x₀ A) _)
        have hcont : Continuous (fun s : ℝ => if v ∈ ballT d l x₀ A ∧ u ∈ ballT d l x₀ A then
            (matExp (s • killedLap d l B x₀ A)).mulVec (fun w => if w = v then 1 else 0) u else 0) := by
          simpa [huv] using hbase
        exact hcont.measurable.comp hdur
      · have hcont : Continuous (fun s : ℝ => if v ∈ ballT d l x₀ A ∧ u ∈ ballT d l x₀ A then
            (matExp (s • killedLap d l B x₀ A)).mulVec (fun w => if w = v then 1 else 0) u else 0) := by
          simpa [huv] using continuous_const
        exact hcont.measurable.comp hdur
    unfold killedSegStep
    by_cases hlt : j.val < n
    · simp only [dite_eq_left hlt]
      let P : Matrix (X d l) (X d l) ℝ :=
        projBall d l x₀ A * permMatX (jumpPerm d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩) *
          projBall d l x₀ A
      have hP_const (t : Fin n → ℝ) :
          projBall d l x₀ A * permMatX (jumpPerm d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩) *
            projBall d l x₀ A = P := by
        have h1 : isExposedRing d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩ ↔
            isExposedRing d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩ := by
          unfold isExposedRing; rw [hB_const t]
        dsimp only [P, jumpPerm]; simp only [h1]
      have hcond : MeasurableSet {t : Fin n → ℝ | t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂} :=
        (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
          (measurableSet_le (measurable_pi_apply _) measurable_const)
      have hmul_eq : (fun t : Fin n → ℝ =>
          ((if t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
            then projBall d l x₀ A * permMatX (jumpPerm d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩) * projBall d l x₀ A
            else projBall d l x₀ A) *
            killedStep d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val) x₀ A
              (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val)) a b) =
          fun t => if t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
            then ∑ z : X d l, P a z * killedStep d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val) x₀ A
              (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) z b
            else killedStep d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val) x₀ A
              (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) a b := by
        funext t
        by_cases hc : t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hc, ite_eq_left hc, hP_const t, Matrix.mul_apply]
        · rw [ite_eq_right hc, ite_eq_right hc, projBall_mul_killedStep]
      rw [hmul_eq]
      exact Measurable.ite hcond
        (Finset.measurable_sum Finset.univ fun z _ => measurable_const.mul (hdiff z b))
        (hdiff a b)
    · simp only [dite_eq_right hlt]; exact hdiff a b
  have hprod := measurable_matrix_list_prod_entry
    (L := (List.finRange (n + 1)).reverse.map fun j (t : Fin n → ℝ) =>
      killedSegStep d l β T (⟨n, (t, e)⟩, ωp) x₀ A t₁ t₂ j)
    (fun M hM => by
      rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
      exact hseg j) x y
  simpa [List.map_map, Function.comp_def] using hprod

end TothDust

