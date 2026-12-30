import Conjectures.Bsd.S1P751XtrLiveScores.M05cLabCablesAndDp

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Dither core engine (Tilt, cone, Corner, Rank, Stable, cost_bound) adapted to
   pure HXSysGlobal + EngineHxLaws with zero Writes O and zero deferred helpers. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open W3.XTR (hpermApply)
open DpCore SubtotalOps DpGraph
open LabCore LabCore.Lab LabChannels LabCablesAndDp
open scoped Classical

namespace DitherCore

private theorem nat_lt_of_lt_succ_ne {a b : Hy ℕ} (h1 : a < b + 1) (h2 : a ≠ b) : a < b := by
  obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ a b
  rw [← ha, ← hb] at h1 h2 ⊢
  rw [show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm] at h1
  have h1' : ∀ᶠ k in base j, fa k < fb k + 1 :=
    (hyPred₂_iff (· < ·)).mp (by change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _) at h1; rwa [hyMap₂_germ] at h1)
  have hne : ∀ᶠ k in base j, fa k ≠ fb k :=
    ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => Classical.em (fa k = fb k))).resolve_left (fun heq => h2 (germ_eq.mpr heq))
  exact (hyPred₂_iff (· < ·)).mpr (h1'.and hne |>.mono fun _ ⟨hlt, hne⟩ => by omega)

/-! ## 1. `Tilt` and the 2D Rank-Profile `cone` Inequality -/

structure Tilt (G : Scale) where
  b : Hy ℕ
  mod : G.Mod (hnatToReal b)
  one : (1 : Hy ℕ) ≤ b

namespace Tilt
variable {G : Scale} (t : Tilt G)

def m : Hy ℕ := t.b + t.b * t.b
abbrev Row : Obj.{0} := HFin t.m
abbrev Col : Obj.{0} := HFin (2 * t.m)

def B : G.R := res G (hnatToReal t.b)
def M : G.R := res G (hnatToReal t.m)

theorem mod_b2 : G.Mod (hnatToReal (t.b * t.b)) := by
  rw [real_mul_nat]; exact mod_mul t.mod t.mod

theorem mod_m : G.Mod (hnatToReal t.m) := by
  unfold m; rw [real_add_nat]; exact mod_add t.mod t.mod_b2

private theorem real_two_nat : hnatToReal (2 : Hy ℕ) = (2 : Hy ℝ) := by
  change hyMap (fun n : ℕ => (n : ℝ)) (std 2) = std 2
  rw [hyMap_std]; norm_num

private theorem real_le_of_nat_le {a b : Hy ℕ} (h : a ≤ b) : hnatToReal a ≤ hnatToReal b := by
  obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ a b
  rw [← ha, ← hb] at h ⊢
  change hyPred₂ (· ≤ ·) (hyMap (fun n : ℕ => (n : ℝ)) (germ j fa)) (hyMap (fun n : ℕ => (n : ℝ)) (germ j fb))
  rw [hyMap_germ, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => Nat.cast_le.mpr hk)

theorem mod_2m : G.Mod (hnatToReal (2 * t.m)) := by
  rw [real_mul_nat, real_two_nat]; exact mod_mul (mod_two G) t.mod_m

theorem smB : G.Small (HFin t.b) := ⟨(finite_fin t.b).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact t.mod⟩
theorem smB2 : G.Small (HFin (t.b * t.b)) := ⟨(finite_fin _).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact t.mod_b2⟩
theorem smRow : G.Small t.Row := ⟨(finite_fin t.m).out, by change G.Mod (hnatToReal (hcard (HFin _))); rw [card_fin]; exact t.mod_m⟩
theorem smCol : G.Small t.Col := ⟨(finite_fin (2 * t.m)).out, by change G.Mod (hnatToReal (hcard (HFin _))); rw [card_fin]; exact t.mod_2m⟩

theorem B_pos : 0 < t.B := by
  have h1 : (1 : G.R) ≤ t.B := by
    rw [← res_one]; exact res_mono (mod_one G) t.mod (by rw [← real_one_nat]; exact real_le_of_nat_le t.one)
  linarith

theorem M_pos : 0 < t.M := by
  have hmb : t.B ≤ t.M := res_mono t.mod t.mod_m (real_le_of_nat_le (by
    obtain ⟨j, fb, hfb⟩ := hy_single_germ t.b
    unfold Tilt.m; rw [← hfb]
    change hyPred₂ (· ≤ ·) (germ j fb) (hyMap₂ (· + ·) (germ j fb) (hyMap₂ (· * ·) (germ j fb) (germ j fb)))
    rw [hyMap₂_germ, hyMap₂_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.le_add_right _ _)))
  linarith [t.B_pos]

theorem MB : t.M = t.B + t.B * t.B := by
  unfold M B m
  rw [real_add_nat, real_mul_nat, res_add_of_mod t.mod (mod_mul t.mod t.mod), res_mul_of_mod t.mod t.mod]

theorem count : res G (hnatToReal (hcard t.Col)) = 2 * t.M := by
  unfold Col M
  rw [card_fin, real_mul_nat, real_two_nat, res_mul_of_mod (mod_two G) t.mod_m, res_two]

end Tilt

set_option maxHeartbeats 600000 in
/-- Deterministic 2D rank-profile cone inequality (`Dither/Cone.lean`). -/
theorem cone {G : Scale} (t : Tilt G)
    (r : Hy ℕ → Hy ℕ → G.R)
    (hr_app : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ i j, G.EqMod (ieval u (zip i j)) (r i j).val)
    (D e : G.R) (he : 0 ≤ e)
    (lo : ∀ i j, 0 ≤ r i j)
    (cap : ∀ j, r t.m j ≤ r t.m (2 * t.m))
    (inc : ∀ i, i < t.m → ∀ j, 0 ≤ r (i + 1) j - r i j ∧ r (i + 1) j - r i j ≤ D)
    (step : ∀ i, i < t.m → ∀ j, j < 2 * t.m →
      D / 2 - e + (r (i + 1) j - r i j) / 2 ≤
        (r (i + 1) (j + 1) - r i (j + 1)) + (r (i + 1) (j + 1) - r (i + 1) j)) :
    t.M * (D - 2 * e) - 4 * t.B * D ≤ r t.m (2 * t.m) := by
  obtain ⟨ur, hur⟩ := hr_app
  let R (i : Hy ℕ) : G.R := hsum (I := HFin t.b) (fun j => r (t.b + i) (2 * i + hval j))
  have hR_arg_app (i : Hy ℕ) : ∃ u, Approx (I := HFin t.b) (fun j => r (t.b + i) (2 * i + hval j)) u := by
    have harg : IsInternal (A := HFin t.b) (B := ProdObj (fixed ℕ) (fixed ℕ))
        (fun j => zip (t.b + i) (2 * i + hval j)) :=
      zip_internal (internalConst (HFin t.b) (B := fixed ℕ) (t.b + i))
        (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y)
          (internalConst (HFin t.b) (B := fixed ℕ) (2 * i)) (hval_internal t.b))
    obtain ⟨w, hw⟩ := internalComp ⟨ur, rfl⟩ harg
    exact ⟨w, fun j => by rw [← congrFun hw j]; exact hur _ _⟩
  have hR_nat_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ i : Hy ℕ, i ≤ t.b * t.b → G.EqMod (ieval u i) (R i).val := by
    have hpair : ∃ u, Approx (I := ProdObj (fixed ℕ) (HFin t.b))
        (fun p => r (t.b + left p) (2 * left p + hval (right p))) u := by
      have harg : IsInternal (A := ProdObj (fixed ℕ) (HFin t.b)) (B := ProdObj (fixed ℕ) (fixed ℕ))
          (fun p => zip (t.b + left p) (2 * left p + hval (right p))) :=
        zip_internal
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y)
            (internalConst _ (B := fixed ℕ) t.b) in_left)
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y)
            (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x * y)
              (internalConst _ (B := fixed ℕ) 2) in_left)
            (internalComp (hval_internal t.b) in_right))
      obtain ⟨w, hw⟩ := internalComp ⟨ur, rfl⟩ harg
      exact ⟨w, fun p => by rw [← congrFun hw p]; exact hur _ _⟩
    obtain ⟨u, hu⟩ := approx_hsum t.smB hpair
    exact ⟨u, fun i _ => by simpa only [left_zip, right_zip] using hu i⟩
  let c : G.R := t.B * (D - 2 * e) - 3 * D
  have hdrift (i : Hy ℕ) (hi : i < t.b * t.b) : c ≤ R (i + 1) - R i := by
    have hu : t.b + i < t.m := by
      obtain ⟨j, fb, fi, hfb, hfi⟩ := hy_pair_germ t.b i
      unfold Tilt.m
      rw [← hfb, ← hfi] at hi ⊢
      change hyPred₂ (· < ·) (hyMap₂ (· + ·) _ _) (hyMap₂ (· + ·) _ (hyMap₂ (· * ·) _ _))
      rw [hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
      have hi' := (hyPred₂_iff (· < ·)).mp (by change hyPred₂ (· < ·) _ (hyMap₂ (· * ·) _ _) at hi; rwa [hyMap₂_germ] at hi)
      exact (hyPred₂_iff (· < ·)).mpr (hi'.mono fun _ h => by omega)
    let v (j : Hy ℕ) : G.R := r (t.b + i + 1) (2 * i + j) - r (t.b + i) (2 * i + j)
    let w (j : Hy ℕ) : G.R := v j * 3 / 2 + v (j + 1)
    have hv_app (sh : Hy ℕ) : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ j : Hy ℕ, G.EqMod (ieval u j) (v (j + sh)).val := by
      have ha1 : IsInternal (A := fixed ℕ) (B := ProdObj (fixed ℕ) (fixed ℕ))
          (fun j => zip (t.b + i + 1) (2 * i + (j + sh))) :=
        zip_internal (internalConst _ (B := fixed ℕ) (t.b + i + 1))
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y) (internalConst _ (B := fixed ℕ) (2 * i))
            (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y) (internalId (fixed ℕ)) (internalConst _ (B := fixed ℕ) sh)))
      have ha2 : IsInternal (A := fixed ℕ) (B := ProdObj (fixed ℕ) (fixed ℕ))
          (fun j => zip (t.b + i) (2 * i + (j + sh))) :=
        zip_internal (internalConst _ (B := fixed ℕ) (t.b + i))
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y) (internalConst _ (B := fixed ℕ) (2 * i))
            (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x + y) (internalId (fixed ℕ)) (internalConst _ (B := fixed ℕ) sh)))
      obtain ⟨u1, hu1⟩ := internalComp ⟨ur, rfl⟩ ha1
      obtain ⟨u2, hu2⟩ := internalComp ⟨ur, rfl⟩ ha2
      obtain ⟨u, hu⟩ := approx_sub (I := fixed ℕ) ⟨u1, fun j => by rw [← congrFun hu1 j]; exact hur _ _⟩
        ⟨u2, fun j => by rw [← congrFun hu2 j]; exact hur _ _⟩
      exact ⟨u, hu⟩
    have hw_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ j : Hy ℕ, j ≤ t.b → G.EqMod (ieval u j) (w j).val := by
      obtain ⟨u0, hu0⟩ := hv_app 0
      obtain ⟨u1, hu1⟩ := hv_app 1
      have ha0 : ∃ u, Approx (I := fixed ℕ) (fun j => v j * 3 / 2) u := by
        obtain ⟨u, hu⟩ := approx_mul (3 / 2 : G.R) ⟨u0, fun j => by simpa only [add_zero] using hu0 j⟩
        exact ⟨u, fun j => by dsimp only; rw [show v j * 3 / 2 = 3 / 2 * v j by ring]; exact hu j⟩
      obtain ⟨u, hu⟩ := approx_add ha0 ⟨u1, hu1⟩
      exact ⟨u, fun j _ => hu j⟩
    have hvb (j : Hy ℕ) : 0 ≤ v j ∧ v j ≤ D := inc (t.b + i) hu (2 * i + j)
    have hwb : w t.b - w 0 ≤ 3 * D := by
      dsimp only [w]
      have h0 := hvb 0; have h1 := hvb (0 + 1); have hb := hvb t.b; have hb1 := hvb (t.b + 1)
      have hD : 0 ≤ D := h0.1.trans h0.2
      have h2 : (3 / 2 : G.R) * v t.b ≤ (3 / 2 : G.R) * D :=
        mul_le_mul_of_nonneg_left hb.2 (by norm_num)
      have h3 : (0 : G.R) ≤ (3 / 2 : G.R) * v 0 :=
        mul_nonneg (by norm_num) h0.1
      have h4 : (0 : G.R) ≤ (1 / 2 : G.R) * D :=
        mul_nonneg (by norm_num) hD
      calc (v t.b * 3 / 2 + v (t.b + 1)) - (v 0 * 3 / 2 + v (0 + 1))
          = (3 / 2 : G.R) * v t.b - (3 / 2 : G.R) * v 0 + v (t.b + 1) - v (0 + 1) := by ring
        _ ≤ (3 / 2 : G.R) * D - 0 + D - 0 := sub_le_sub (add_le_add (sub_le_sub h2 h3) hb1.2) h1.1
        _ = 3 * D - (1 / 2 : G.R) * D := by ring
        _ ≤ 3 * D := by linarith only [h4]
    have ho : t.B = res G (hnatToReal (hcard (HFin t.b))) := by rw [card_fin]; rfl
    suffices hgoal : t.B * (D - 2 * e) ≤ R (i + 1) - R i + (w t.b - w 0) by
      dsimp only [c]; linarith only [hgoal, hwb]
    obtain ⟨uw, huw⟩ := hw_app
    have htel := hsum_hFin_step t.mod (f := w) huw
    have hw_step_app : ∃ u, Approx (I := HFin t.b) (fun j => w (hval j + 1) - w (hval j)) u := by
      obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal t.b) (internalConst (HFin t.b) (B := fixed ℕ) 1)
      obtain ⟨u1, hu1⟩ := internalComp ⟨uw, rfl⟩ ⟨us, rfl⟩
      obtain ⟨u0, hu0⟩ := internalComp ⟨uw, rfl⟩ (hval_internal t.b)
      exact approx_sub ⟨u1, fun j => by rw [← congrFun hu1 j, ← congrFun hus j]; exact huw _ (nat_succ_le_of_lt (hFin_val_lt j))⟩
        ⟨u0, fun j => by rw [← congrFun hu0 j]; exact huw _ (hFin_val_lt j).le⟩
    rw [ho, ← hsum_const t.smB (D - 2 * e), ← htel]
    unfold R
    rw [← hsum_sub t.smB (hR_arg_app (i + 1)) (hR_arg_app i),
      ← hsum_add t.smB (approx_sub (hR_arg_app (i + 1)) (hR_arg_app i)) hw_step_app]
    refine hsum_le t.smB (approx_const (HFin t.b) (D - 2 * e))
      (approx_add (approx_sub (hR_arg_app (i + 1)) (hR_arg_app i)) hw_step_app) fun j => ?_
    have hzj : 2 * i + hval j + 1 < 2 * t.m := by
      have hj : hval j < t.b := hFin_val_lt j
      generalize hval j = x at hj ⊢
      obtain ⟨j0, fb, fi, fx, hfb, hfi, hfx⟩ := hy_triple_germ t.b i x
      unfold Tilt.m
      rw [← hfb, ← hfi] at hi
      rw [← hfb, ← hfx] at hj
      rw [← hfb, ← hfi, ← hfx]
      have hi' := (hyPred₂_iff (· < ·)).mp (by change hyPred₂ (· < ·) _ (hyMap₂ (· * ·) _ _) at hi; rwa [hyMap₂_germ] at hi)
      have hj' := (hyPred₂_iff (· < ·)).mp hj
      rw [show (2 : Hy ℕ) = germ j0 (fun _ => (2 : ℕ)) from (germ_const _ _).symm,
          show (1 : Hy ℕ) = germ j0 (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
      change hyPred₂ (· < ·) (hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap₂ (· * ·) _ _) _) _)
        (hyMap₂ (· * ·) _ (hyMap₂ (· + ·) _ (hyMap₂ (· * ·) _ _)))
      rw [hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
      exact (hyPred₂_iff (· < ·)).mpr (hi'.and hj' |>.mono fun _ ⟨h1, h2⟩ => by omega)
    have hyj : 2 * i + hval j < 2 * t.m := (nat_lt_succ _).trans hzj
    have hs1 := step (t.b + i) hu (2 * i + hval j) hyj
    have hs2 := step (t.b + i) hu (2 * i + hval j + 1) hzj
    dsimp only [w, v]
    have heq1 : t.b + (i + 1) = t.b + i + 1 := (add_assoc t.b i 1).symm
    have heq2 : 2 * (i + 1) + hval j = 2 * i + hval j + 1 + 1 := by
      rw [mul_add, mul_one, add_right_comm (2 * i) 2 (hval j), show (2 : Hy ℕ) = 1 + 1 from by norm_num, ← add_assoc]
    have heq3 : 2 * i + (hval j + 1) = 2 * i + hval j + 1 := (add_assoc (2 * i) (hval j) 1).symm
    have heq4 : 2 * i + (hval j + 1 + 1) = 2 * i + hval j + 1 + 1 := by
      rw [← add_assoc (2 * i) (hval j + 1) 1, ← add_assoc (2 * i) (hval j) 1]
    rw [heq1, heq2, heq3, heq4]
    have hsum := add_le_add hs1 hs2
    have hL : D - 2 * e =
        (D / 2 - e + (r (t.b + i + 1) (2 * i + hval j) - r (t.b + i) (2 * i + hval j)) / 2) +
        (D / 2 - e + (r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)) / 2) -
        ((r (t.b + i + 1) (2 * i + hval j) - r (t.b + i) (2 * i + hval j)) / 2 +
         (r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)) / 2) := by ring
    have hR : (r (t.b + i + 1) (2 * i + hval j + 1 + 1) - r (t.b + i) (2 * i + hval j)) +
        (((r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)) * 3 / 2 +
          (r (t.b + i + 1) (2 * i + hval j + 1 + 1) - r (t.b + i) (2 * i + hval j + 1 + 1))) -
         ((r (t.b + i + 1) (2 * i + hval j) - r (t.b + i) (2 * i + hval j)) * 3 / 2 +
          (r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)))) =
        ((r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)) +
         (r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i + 1) (2 * i + hval j))) +
        ((r (t.b + i + 1) (2 * i + hval j + 1 + 1) - r (t.b + i) (2 * i + hval j + 1 + 1)) +
         (r (t.b + i + 1) (2 * i + hval j + 1 + 1) - r (t.b + i + 1) (2 * i + hval j + 1))) -
        ((r (t.b + i + 1) (2 * i + hval j) - r (t.b + i) (2 * i + hval j)) / 2 +
         (r (t.b + i + 1) (2 * i + hval j + 1) - r (t.b + i) (2 * i + hval j + 1)) / 2) := by ring
    linarith only [hsum, hL, hR]
  have ho2 : t.B * t.B = res G (hnatToReal (hcard (HFin (t.b * t.b)))) := by
    rw [card_fin, real_mul_nat, res_mul_of_mod t.mod t.mod]; rfl
  obtain ⟨uR, huR⟩ := hR_nat_app
  have hR_step_app : ∃ u, Approx (I := HFin (t.b * t.b)) (fun i => R (hval i + 1) - R (hval i)) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal (t.b * t.b)) (internalConst (HFin (t.b * t.b)) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨uR, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u0, hu0⟩ := internalComp ⟨uR, rfl⟩ (hval_internal (t.b * t.b))
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact huR _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact huR _ (hFin_val_lt i).le⟩
  have hdiag : t.B * t.B * c ≤ R (t.b * t.b) - R 0 := by
    rw [ho2, ← hsum_const t.smB2 c, ← hsum_hFin_step t.mod_b2 (f := R) huR]
    exact hsum_le t.smB2 (approx_const _ c) hR_step_app fun i => hdrift (hval i) (hFin_val_lt i)
  have hlow : t.B * t.B * c ≤ t.B * r t.m (2 * t.m) := by
    refine hdiag.trans ?_
    rw [show t.B = res G (hnatToReal (hcard (HFin t.b))) from by rw [card_fin]; rfl,
      ← hsum_const t.smB (r t.m (2 * t.m))]
    unfold R
    rw [← hsum_sub t.smB (hR_arg_app (t.b * t.b)) (hR_arg_app 0)]
    refine hsum_le t.smB (approx_sub (hR_arg_app (t.b * t.b)) (hR_arg_app 0)) (approx_const _ _) fun j => ?_
    have hnn := lo (t.b + 0) (2 * 0 + hval j)
    have hcap := cap (2 * (t.b * t.b) + hval j)
    change r t.m (2 * (t.b * t.b) + hval j) - r (t.b + 0) (2 * 0 + hval j) ≤ r t.m (2 * t.m)
    linarith
  rw [t.MB]
  have hmul : t.B * c ≤ r t.m (2 * t.m) :=
    (mul_le_mul_iff_right₀ t.B_pos).mp (by rw [mul_assoc] at hlow; exact hlow)
  unfold c at hmul
  nlinarith only [hmul, mul_nonneg t.B_pos.le he]

/-! ## 2. Corner Rank-Gain Geometry in `HXSysGlobal` (`Dither/Corner.lean`) -/

section Corner
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj} {t : Tilt G}

abbrev Coin : Obj.{0} := fixed Bool
abbrev Tilt.Mat (t : Tilt G) : Obj.{0} := Arr t.Col (Arr t.Row Coin)
abbrev Tilt.Goal (t : Tilt G) (V : C.Obj) : C.Obj := objPow t.smRow V
abbrev Tilt.Deck (t : Tilt G) (V : C.Obj) : C.Obj := objPow t.smCol V

private theorem legalFam_ite_lt {I : Obj.{0}} {W : C.Obj} {f g : I → Hy ℕ}
    (hf : IsInternal (A := I) (B := fixed ℕ) f) (hg : IsInternal (A := I) (B := fixed ℕ) g)
    {U Z : I → W.Sub} (hU : LegalFam (fun i => (U i).zone)) (hZ : LegalFam (fun i => (Z i).zone)) :
    LegalFam (fun i => (if f i < g i then U i else Z i).zone) := by
  have h := legalFam_ite_sub (LabCore.Lab.internal_nat_lt hf hg) hU hZ
  convert h using 1; funext i; split_ifs <;> rfl

theorem legal_tail_fam (t : Tilt G) (V : C.Obj) (i : Hy ℕ) :
    LegalFam (fun k : t.Row => (if hval k < i then (⊥ : V.Sub) else ⊤).zone) :=
  legalFam_ite_lt (hval_internal t.m) (internalConst t.Row (B := fixed ℕ) i)
    (legalFam_const_sub ⊥) (legalFam_const_sub ⊤)

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem view_sub_eq {X : C.Obj} {s : Obs G} {a b : C.Pin s X.wire}
    (ha : a ∈ C.repr s X.num) (hb : b ∈ C.repr s X.num) :
    X.view a ha - X.view b hb = X.view (a - b) ((C.repr s X.num).sub_mem ha hb) := by
  rw [sub_eq_add_neg]
  change X.view (a + -b) _ = X.view (a - b) _
  rw [view_eq_iff, ← sub_eq_add_neg, sub_self]
  exact (C.repr s X.den).zero_mem

private theorem pi_num_eq {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) :
    (HXSysGlobal.Obj.pi sm F).num = C.piZone sm (fun i => (F i).num) :=
  HXSysGlobal.Obj.piNum_eq sm F hF

private theorem pi_den_eq {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F) :
    (HXSysGlobal.Obj.pi sm F).den = C.piZone sm (fun i => (F i).den) :=
  HXSysGlobal.Obj.piDen_eq sm F hF

private theorem pi_num_mem {I : Obj.{0}} (sm : G.Small I) (W : C.Obj) (p : C.Pin ⊤ (objPow sm W).wire) :
    p ∈ C.repr ⊤ (objPow sm W).num ↔ ∀ i : I, C.act (Knobs.eval (fun j : I => ((fun _ : I => W) j).wire) i) p ∈ C.repr ⊤ W.num := by
  have hW : LegalFam (fun j : I => ((fun _ : I => W) j).wire) := fun Q _ => κ.allWire.legal_all W.wire Q
  have hN : LegalFam (fun _ : I => W.num) := fun Q _ => (C.zoneAll W.wire).legal_all W.num Q
  rw [pi_num_eq sm (HXSysGlobal.Obj.legal_const W)]
  exact C.repr_pi (s := ⊤) sm sm hW hN p

private theorem pi_den_mem {I : Obj.{0}} (sm : G.Small I) (W : C.Obj) (p : C.Pin ⊤ (objPow sm W).wire) :
    p ∈ C.repr ⊤ (objPow sm W).den ↔ ∀ i : I, C.act (Knobs.eval (fun j : I => ((fun _ : I => W) j).wire) i) p ∈ C.repr ⊤ W.den := by
  have hW : LegalFam (fun j : I => ((fun _ : I => W) j).wire) := fun Q _ => κ.allWire.legal_all W.wire Q
  have hD : LegalFam (fun _ : I => W.den) := fun Q _ => (C.zoneAll W.wire).legal_all W.den Q
  rw [pi_den_eq sm (HXSysGlobal.Obj.legal_const W)]
  exact C.repr_pi (s := ⊤) sm sm hW hD p

private theorem subPi_mono {I : Obj.{0}} (sm : G.Small I) {F : I → C.Obj} (hF : Legal F)
    {U W : ∀ i, (F i).Sub} {hU : LegalFam (fun i => (U i).zone)} {hW : LegalFam (fun i => (W i).zone)}
    (h : ∀ i, U i ≤ W i) : subPi sm hF U hU ≤ subPi sm hF W hW := by
  apply Sub.cut5_zone_le.mp; apply subzone_top; intro x hx
  have hWir := (HXSysGlobal.legal_obj_iff.mp hF).1
  exact (C.repr_pi (s := ⊤) sm sm hWir hW x).mpr fun i =>
    (Sub.cut5_zone_le.mpr (h i)) ⊤ ((C.repr_pi (s := ⊤) sm sm hWir hU x).mp hx i)

private theorem pi_el_ext {I : Obj.{0}} (sm : G.Small I) (W : C.Obj) {x y : (objPow sm W).El ⊤}
    (h : ∀ i : I, (evalHom sm (HXSysGlobal.Obj.legal_const W) i) x =
      (evalHom sm (HXSysGlobal.Obj.legal_const W) i) y) : x = y := by
  obtain ⟨px, hpx, rfl⟩ := view_exists x
  obtain ⟨py, hpy, rfl⟩ := view_exists y
  apply sub_eq_zero.mp
  have hdiff := view_sub_eq hpx hpy
  rw [hdiff]
  apply sub_mem_bot.mp
  rw [Sub.view_mem]
  refine (pi_den_mem sm W (px - py)).mpr fun i => ?_
  have hi := sub_eq_zero.mpr (h i)
  rw [← map_sub, hdiff] at hi
  exact (Sub.view_mem ⊥ _).mp (sub_mem_bot.mpr hi)

private theorem eval_single_self_or_ne {I : Obj.{0}} (sm : G.Small I) (W : C.Obj) (i k : I) (x : W.El ⊤) :
    (evalHom sm (HXSysGlobal.Obj.legal_const W) k) (singleHom sm (HXSysGlobal.Obj.legal_const W) i x) =
      if k = i then x else 0 := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  letI : κ.toKnobs.Ar I := κ.arity sm
  have hW : LegalFam (fun j : I => ((fun _ : I => W) j).wire) := fun Q _ => κ.allWire.legal_all W.wire Q
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]
    change W.view (C.act (Knobs.eval (fun j : I => ((fun _ : I => W) j).wire) k)
      (C.act (Knobs.single (fun j : I => ((fun _ : I => W) j).wire) k) p)) _ = W.view p hp
    exact view_eq_iff.mpr (by
      rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id, sub_self]
      exact (C.repr ⊤ W.den).zero_mem)
  · rw [ite_eq_right hki]
    change W.view (C.act (Knobs.eval (fun j : I => ((fun _ : I => W) j).wire) k)
      (C.act (Knobs.single (fun j : I => ((fun _ : I => W) j).wire) i) p)) _ = 0
    exact view_eq_zero_iff.mpr (by
      rw [← C.act_comp, κ.coherent.eval_single_of_ne hki hW, C.act_zero_map]
      exact (C.repr ⊤ W.den).zero_mem)

private theorem singleHom_mem_subPi {I : Obj.{0}} (sm : G.Small I) (W : C.Obj)
    (T : I → W.Sub) (hT : LegalFam (fun j => (T j).zone)) (j : I) {x : W.El ⊤} (hx : (T j).contains x) :
    (subPi sm (HXSysGlobal.Obj.legal_const W) T hT).contains (singleHom sm (HXSysGlobal.Obj.legal_const W) j x) := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  have hpm := (Sub.view_mem (T j) hp).mp hx
  letI : κ.toKnobs.Ar I := κ.arity sm
  have hW : LegalFam (fun i : I => ((fun _ : I => W) i).wire) := fun Q _ => κ.allWire.legal_all W.wire Q
  change (subPi sm (HXSysGlobal.Obj.legal_const W) T hT).contains
    ((objPow sm W).view (C.act (Knobs.single (fun i : I => ((fun _ : I => W) i).wire) j) p) _)
  rw [Sub.view_mem]
  refine (C.repr_pi (s := ⊤) sm sm hW hT _).mpr fun k => ?_
  change C.act (Knobs.eval (fun i : I => ((fun _ : I => W) i).wire) k)
      (C.act (Knobs.single (fun i : I => ((fun _ : I => W) i).wire) j) p) ∈ C.repr ⊤ (T k).zone
  by_cases hkj : k = j
  · subst hkj; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact hpm
  · rw [← C.act_comp, κ.coherent.eval_single_of_ne hkj hW, C.act_zero_map]; exact (C.repr ⊤ (T k).zone).zero_mem

private theorem sub_mem_sub_el {X : C.Obj} (U : X.Sub) {a b : X.El ⊤}
    (ha : U.contains a) (hb : U.contains b) : U.contains (a - b) := by
  obtain ⟨pa, hpa, rfl⟩ := view_exists a
  obtain ⟨pb, hpb, rfl⟩ := view_exists b
  rw [view_sub_eq hpa hpb, Sub.view_mem]
  exact (C.repr ⊤ U.zone).sub_mem ((Sub.view_mem U hpa).mp ha) ((Sub.view_mem U hpb).mp hb)

private theorem sub_le_of_subLeak_zero {X : C.Obj} {A B : X.Sub} (h : subLeak A B = 0) : A ≤ B :=
  subLeak_eq_zero.mp h

def Tilt.tail (t : Tilt G) (V : C.Obj) (i : Hy ℕ) : (t.Goal V).Sub :=
  subPi t.smRow (HXSysGlobal.Obj.legal_const V) (fun k => if hval k < i then ⊥ else ⊤) (legal_tail_fam t V i)

def inj (V : C.Obj) (i : t.Row) : Hom V (t.Goal V) :=
  singleHom t.smRow (HXSysGlobal.Obj.legal_const V) i

theorem tail_disjoint (i : t.Row) :
    (inj (t := t) V i).preimage (t.tail V (hval i + 1)) = ⊥ := by
  apply bot_unique; apply sub_le_iff_top.mpr; intro x hx
  have h1 := (Hom.mem_preimage (inj (t := t) V i) _ x).mp hx
  obtain ⟨p, hp, rfl⟩ := view_exists x
  let _ : κ.toKnobs.Ar t.Row := κ.arity t.smRow
  have hmem : C.act (Knobs.single (fun _ : t.Row => V.wire) i) p ∈ C.repr ⊤ (t.tail V (hval i + 1)).zone :=
    (Sub.view_mem (t.tail V (hval i + 1)) _).mp h1
  have hW : LegalFam (fun _ : t.Row => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hi := ((C.repr_pi (s := ⊤) t.smRow t.smRow hW (legal_tail_fam t V (hval i + 1)) _).mp hmem) i
  rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id, ite_eq_left (nat_lt_succ _)] at hi
  exact (Sub.view_mem ⊥ hp).mpr hi

theorem tail_step (i : t.Row) :
    t.tail V (hval i) = (inj (t := t) V i).image ⊤ ⊔ t.tail V (hval i + 1) := by
  apply le_antisymm
  · apply sub_le_iff_top.mpr; intro x hx
    obtain ⟨px, hpx, rfl⟩ := view_exists x
    letI : κ.toKnobs.Ar t.Row := κ.arity t.smRow
    have hW : LegalFam (fun j : t.Row => ((fun _ : t.Row => V) j).wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hmem := (Sub.view_mem (t.tail V (hval i)) hpx).mp hx
    have hxi : C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) px ∈ C.repr ⊤ V.num :=
      (pi_num_mem t.smRow V px).mp hpx i
    let xi : V.El ⊤ := V.view (C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) px) hxi
    refine sub_mem_sup.mpr ⟨(inj (t := t) V i) xi,
      (Hom.mem_image _ _ _).mpr ⟨xi, sub_mem_top xi, rfl⟩,
      (t.Goal V).view px hpx - (inj (t := t) V i) xi, ?_, by abel⟩
    let px' : C.Pin ⊤ (Knobs.pi (fun j : t.Row => ((fun _ : t.Row => V) j).wire)) := px
    have hsing : C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i)
        (C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) px') ∈ C.repr ⊤ (t.Goal V).num := by
      refine (pi_num_mem t.smRow V _).mpr fun k => ?_
      change C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) k)
        (C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) _) ∈ C.repr ⊤ V.num
      by_cases heq : k = i
      · subst heq; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact hxi
      · rw [← C.act_comp, κ.coherent.eval_single_of_ne heq hW, C.act_zero_map]; exact (C.repr ⊤ V.num).zero_mem
    have hsub : (t.Goal V).view px hpx - (inj (t := t) V i) xi =
        (t.Goal V).view (px' - C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i)
          (C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) px'))
          ((C.repr ⊤ (t.Goal V).num).sub_mem hpx hsing) :=
      view_sub_eq hpx hsing
    rw [hsub]; refine (Sub.view_mem (t.tail V (hval i + 1)) _).mpr ?_
    refine (C.repr_pi (s := ⊤) t.smRow t.smRow hW (legal_tail_fam t V (hval i + 1)) _).mpr fun k => ?_
    change C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) k)
        (px' - C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i)
          (C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) px')) ∈ _
    rw [C.act_sub]
    split_ifs with hk
    · by_cases heq : k = i
      · subst heq; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id, sub_self]
        exact (C.repr ⊤ V.den).zero_mem
      · rw [← C.act_comp, κ.coherent.eval_single_of_ne heq hW, C.act_zero_map, sub_zero]
        have hlt : hval k < hval i := nat_lt_of_lt_succ_ne hk (fun h => heq (hFin_val_inj h))
        have h1 := ((C.repr_pi (s := ⊤) t.smRow t.smRow hW (legal_tail_fam t V (hval i)) px).mp hmem) k
        rwa [ite_eq_left hlt] at h1
    · exact (C.repr ⊤ V.num).sub_mem
        ((pi_num_mem t.smRow V px).mp hpx k)
        (by
          by_cases heq : k = i
          · subst heq; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact hxi
          · rw [← C.act_comp, κ.coherent.eval_single_of_ne heq hW, C.act_zero_map]; exact (C.repr ⊤ V.num).zero_mem)
  · refine sup_le ?_ (subPi_mono t.smRow (HXSysGlobal.Obj.legal_const V) fun k => by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact bot_le
      · exact (h1 (h2.trans (nat_lt_succ _))).elim
      · exact le_rfl)
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro x _
    obtain ⟨p, hp, rfl⟩ := view_exists x
    letI : κ.toKnobs.Ar t.Row := κ.arity t.smRow
    have hW : LegalFam (fun j : t.Row => ((fun _ : t.Row => V) j).wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    rw [Hom.mem_preimage]
    change (t.tail V (hval i)).contains ((t.Goal V).view (C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) p) _)
    rw [Sub.view_mem]
    refine (C.repr_pi (s := ⊤) t.smRow t.smRow hW (legal_tail_fam t V (hval i)) _).mpr fun k => ?_
    change C.act (Knobs.eval (fun j : t.Row => ((fun _ : t.Row => V) j).wire) k)
        (C.act (Knobs.single (fun j : t.Row => ((fun _ : t.Row => V) j).wire) i) p) ∈ _
    by_cases heq : k = i
    · subst heq; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id, ite_eq_right (lt_irrefl _)]; exact hp
    · rw [← C.act_comp, κ.coherent.eval_single_of_ne heq hW, C.act_zero_map]
      split_ifs
      · exact (C.repr ⊤ V.den).zero_mem
      · exact (C.repr ⊤ V.num).zero_mem

def through (X : (t.Goal V).Sub) (i : Hy ℕ) : G.R := subLeak X (t.tail V i)

def line (X : (t.Goal V).Sub) (i : t.Row) : V.Sub :=
  (inj (t := t) V i).preimage (X ⊔ t.tail V (hval i + 1))

theorem jump (X : (t.Goal V).Sub) (i : t.Row) :
    through X (hval i + 1) - through X (hval i) = (line X i).dim := by
  have h1 := HomOps.leak_image (inj (t := t) V i) ⊤ (t.tail V (hval i + 1))
  have h2 := HomOps.leak_image (inj (t := t) V i) ⊤ (X ⊔ t.tail V (hval i + 1))
  rw [tail_disjoint, subLeak_bot, sub_top_dim, subLeak_eq, ← tail_step] at h1
  rw [top_subLeak, subLeak_eq, sup_left_comm, ← tail_step] at h2
  unfold through line
  rw [subLeak_eq, subLeak_eq]
  linarith only [h1, h2]

theorem final_rank (X : (t.Goal V).Sub) : through X t.m = X.dim := by
  have hbot : t.tail V t.m = ⊥ := by
    apply bot_unique; apply sub_le_iff_top.mpr; intro x hx
    obtain ⟨p, hp, rfl⟩ := view_exists x
    have hW : LegalFam (fun _ : t.Row => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    have hmem := (Sub.view_mem (t.tail V t.m) hp).mp hx
    rw [Sub.view_mem]
    refine (pi_den_mem t.smRow V p).mpr fun k => ?_
    have hk := ((C.repr_pi (s := ⊤) t.smRow t.smRow hW (legal_tail_fam t V t.m) p).mp hmem) k
    rwa [ite_eq_left (hFin_val_lt k)] at hk
  rw [through, hbot, subLeak_bot]

theorem cross (X Y Z : (t.Goal V).Sub) (i : t.Row) (U : V.Sub)
    (common : Z ≤ X ⊓ Y) (add : (inj (t := t) V i).image U ≤ X ⊔ Y) :
    (U ⊔ line Z i).dim ≤
      (through X (hval i + 1) - through X (hval i)) +
      (through Y (hval i + 1) - through Z (hval i + 1)) := by
  have zx : Z ≤ X := common.trans inf_le_left
  have zy : Z ≤ Y := common.trans inf_le_right
  have ha : U ⊔ line Z i ≤ line (X ⊔ Y) i :=
    sup_le ((image_le_iff _).mp (add.trans le_sup_left))
      (preimage_mono _ (sup_le_sup_right (zx.trans le_sup_left) _))
  refine (sub_dim_mono ha).trans ?_
  rw [← jump]
  have hb : through X (hval i) ≤ through (X ⊔ Y) (hval i) := subLeak_mono_left le_sup_left _
  let T := t.tail V (hval i + 1)
  have hs := sub_dim_inf_add_sup (X ⊔ T) (Y ⊔ T)
  have hq := sub_dim_mono (le_inf (sup_le_sup_right zx T) (sup_le_sup_right zy T))
  rw [sup_sup_sup_comm, sup_idem] at hs
  unfold through at hb ⊢
  simp only [subLeak_eq] at hb ⊢
  linarith

private def codiagWireMap {I : Obj.{0}} (sm : G.Small I) (X : C.Obj) : WireMap (objPow sm X) X where
  op := let _ : κ.toKnobs.Ar I := κ.arity sm; Knobs.codiag I X.wire
  n := fun {s p} hp => by
    let _ : κ.toKnobs.Ar I := κ.arity sm
    have htop : C.imageZone (objPow sm X).num (Knobs.codiag I X.wire) ≤ X.num := by
      rw [pi_num_eq sm (HXSysGlobal.Obj.legal_const X)]
      exact zone_image_codiag_le sm X.num
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)
  d := fun {s p} hp => by
    let _ : κ.toKnobs.Ar I := κ.arity sm
    have htop : C.imageZone (objPow sm X).den (Knobs.codiag I X.wire) ≤ X.den := by
      rw [pi_den_eq sm (HXSysGlobal.Obj.legal_const X)]
      exact zone_image_codiag_le sm X.den
    exact htop s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)

private def idWireMap (V : C.Obj) : WireMap V V where
  op := Knobs.id V.wire
  n := fun {s p} hp => by rwa [C.act_id]
  d := fun {s p} hp => by rwa [C.act_id]

private def zeroWireMap (X Y : C.Obj) : WireMap X Y where
  op := 0
  n := fun {s p} _ => by rw [C.act_zero_map]; exact (C.repr s Y.num).zero_mem
  d := fun {s p} _ => by rw [C.act_zero_map]; exact (C.repr s Y.den).zero_mem

private theorem idWireMap_apply (V : C.Obj) {s : Obs G} (x : V.El s) : (idWireMap V).hom x = x := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  change V.view (C.act (idWireMap V).op p) _ = V.view p hp
  exact view_eq_iff.mpr (by dsimp only [idWireMap]; rw [C.act_id, sub_self]; exact (C.repr s V.den).zero_mem)

private theorem zeroWireMap_apply (X Y : C.Obj) {s : Obs G} (x : X.El s) : (zeroWireMap X Y).hom x = 0 := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  change Y.view (C.act (zeroWireMap X Y).op p) _ = 0
  exact view_eq_zero_iff.mpr (by dsimp only [zeroWireMap]; rw [C.act_zero_map]; exact (C.repr s Y.den).zero_mem)

private theorem legal_subSup_plot {X : C.Obj} {Q : Probe} {U W : Q → X.Sub}
    (hU : C.zoneSpace.plot (I := Q) (fun q => Law.code (U q).zone))
    (hW : C.zoneSpace.plot (I := Q) (fun q => Law.code (W q).zone)) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code (U q ⊔ W q).zone) := by
  have hX := κ.allWire.legal_all X.wire Q
  have hp := C.legal_prodZone (fun _ => X.wire) (fun _ => X.wire) _ _ hX hX hU hW
  exact C.legal_imageZone (fun _ => Knobs.prod X.wire X.wire) (fun _ => X.wire) _
    (fun _ => Knobs.add X.wire) (κ.allWire.legal_all _ Q) hX hp ((κ.allArr _ _).legal_all _ Q)

private theorem legal_wireMap_image_plot {X Y : C.Obj} {Q : Probe}
    {f : Q → WireMap X Y} (hf : Plot (I := Q) (fun q => (f q).op))
    {U : Q → X.Sub} (hU : C.zoneSpace.plot (I := Q) (fun q => Law.code (U q).zone)) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code ((f q).hom.image (U q)).zone) := by
  have hX := κ.allWire.legal_all X.wire Q
  have hY := κ.allWire.legal_all Y.wire Q
  have him := C.legal_imageZone (fun _ => X.wire) (fun _ => Y.wire) _ (fun q => (f q).op) hX hY hU hf
  have hp := C.legal_prodZone (fun _ => Y.wire) (fun _ => Y.wire) _ (fun _ => Y.den) hY hY him ((C.zoneAll _).legal_all _ Q)
  have hsum := C.legal_imageZone (fun _ => Knobs.prod Y.wire Y.wire) (fun _ => Y.wire) _
    (fun _ => Knobs.add Y.wire) (κ.allWire.legal_all _ Q) hY hp ((κ.allArr _ _).legal_all _ Q)
  convert hsum using 1; funext q; congr 1; exact Hom.wireMap_image_zone (f q) (U q)

private theorem legal_preimage_fixed_plot {X Y : C.Obj} (f : Hom X Y) {Q : Probe}
    {U : Q → Y.Sub} (hU : C.zoneSpace.plot (I := Q) (fun q => Law.code (U q).zone)) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code (f.preimage (U q)).zone) := by
  have hp1 := C.legal_prodZone (fun _ => X.wire) (fun _ => Y.wire) (fun _ => X.num) (fun q => (U q).zone)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hU
  have hp2 := C.legal_prodZone (fun _ => Knobs.prod X.wire Y.wire) (fun _ => Knobs.prod X.wire Y.wire)
    (fun _ => f.graph.zone) _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all _ Q) hp1
  have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod X.wire Y.wire))
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
  have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have hpre := C.legal_imageZone _ _ _ (fun _ => Knobs.fst X.wire Y.wire)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hrg ((κ.allArr _ _).legal_all _ Q)
  convert hpre using 1; funext q; congr 1; exact Hom.preimage_zone f (U q)

private theorem hFinOfClamp_internal (n : Hy ℕ) :
    IsInternal (A := fixed ℕ) (B := HFin (n + 1)) (fun k => hFinOfClamp n k) := by
  obtain ⟨j0, fm, hfm⟩ := hy_single_germ n
  have hlen : n + 1 = germ j0 (fun s => fm s + 1) := by
    rw [← hfm, show (1 : Hy ℕ) = germ j0 (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) j0 fm _
  let cl : Arr (fixed ℕ) (HFin (n + 1)) := pack (arrTok (fixedTok ℕ j0) (fin_token hlen))
    (fun s (k : ℕ) => (⟨min k (fm s), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fm s + 1)))
  have hcl_pay : payload cl = pay j0 (fun s (k : ℕ) => (⟨min k (fm s), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fm s + 1))) :=
    payPack _ _
  refine ⟨cl, funext fun k => hFin_val_inj ?_⟩
  obtain ⟨q, ks, hks⟩ := exists_pay ((tok_payload (I := fixed ℕ) k).trans (fixedTok ℕ j0))
  have hev := evalPay (atStage (fin_token hlen) q) (payAt hcl_pay q) hks.symm
  rw [valPay (reindexNat hlen q) hev, hFinOfClamp_val, fixedPay (x := (k : fixed ℕ)) hks.symm,
    reindexGerm hfm.symm q]
  exact hyMap₂_germ min q.stage ks (fun s => fm (q s))

/-- Unary internal map `i ↦ hyMap f (x i)`. -/
theorem unaryInternal {I : Obj.{0}} {A B : Type} (f : A → B) {x : I → Hy A}
    (hx : IsInternal (A := I) (B := fixed A) x) :
    IsInternal (A := I) (B := fixed B) (fun i => hyMap f (x i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (a : A) (_ : Unit) => f a) hx
    (internalConst I (B := fixed Unit) (std ()))
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, hfa⟩ := hy_single_germ (x i)
  rw [← hfa, show (std () : Hy Unit) = germ j (fun _ => ()) from (germ_const _ _).symm,
    hyMap₂_germ, hyMap_germ]

/-- Internal function application `p ↦ ieval (f p) (g p)` for internal `f, g`. -/
theorem internal_eval₂ {P A B : Obj.{0}} {f : P → Arr A B} {g : P → A}
    (hf : IsInternal (A := P) f) (hg : IsInternal (A := P) g) :
    IsInternal (A := P) (B := B) (fun p => ieval (f p) (g p)) := by
  obtain ⟨uf, huf⟩ := hf
  obtain ⟨ug, hug⟩ := hg
  obtain ⟨j1, αP, αA, hP, hA⟩ := obj_pair_tok P A
  obtain ⟨j2, αB, hB⟩ := obj_single_tok B
  let jm := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hPm := atStage hP q1; have hAm := atStage hA q1; have hBm := atStage hB q2
  obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload uf).trans (arrTok hPm (arrTok hAm hBm)))
  obtain ⟨r2, gs, hgs⟩ := exists_pay ((tok_payload ug).trans (arrTok (atStage hPm r1) (atStage hAm r1)))
  let hP' := atStage (atStage hPm r1) r2
  let hA' := atStage (atStage hAm r1) r2
  let hB' := atStage (atStage hBm r1) r2
  let w : Arr P B := pack (arrTok hP' hB') (fun s p => fs (r2 s) p (gs s p))
  have hw_pay : payload w = pay r2.stage (fun s p => fs (r2 s) p (gs s p)) := payPack _ _
  refine ⟨w, funext fun p => ?_⟩
  obtain ⟨r3, ps, hps⟩ := exists_pay ((tok_payload p).trans hP')
  have h1 := evalPay (atStage hB' r3) (payAt hw_pay r3) hps.symm
  have h2 := evalPay (arrTok (atStage hA' r3) (atStage hB' r3)) (payAt (payAt hfs.symm r2) r3) hps.symm
  have h3 := evalPay (atStage hA' r3) (payAt hgs.symm r3) hps.symm
  have h4 := evalPay (atStage hB' r3) h2 h3
  rw [congrFun huf p, congrFun hug p]
  exact payload_inj (h4.trans h1.symm)

/-- Internal currying `(ProdObj A B → C) → Arr A (Arr B C)`. -/
theorem internal_curry {A B C : Obj.{0}} {f : A → B → C}
    (hf : IsInternal (A := ProdObj A B) (fun p => f (left p) (right p))) :
    ∃ u : Arr A (Arr B C), ∀ a b, ieval (ieval u a) b = f a b := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨j0, αA, αB, hA, hB⟩ := obj_pair_tok A B
  obtain ⟨jC, αC, hC⟩ := obj_single_tok C
  let jm := j0.joint jC
  let q0 := Reidx.grow (Stage.le_joint_left j0 jC)
  let qC := Reidx.grow (Stage.le_joint_right j0 jC)
  have hAm := atStage hA q0; have hBm := atStage hB q0; have hCm := atStage hC qC
  have hp := prodTok hAm hBm
  let l0 : Arr (ProdObj A B) A := pack (arrTok hp hAm) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj A B) B := pack (arrTok hp hBm) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay jm (fun k => @Prod.fst (αA (q0 k)) (αB (q0 k))) := payPack _ _
  have hr0 : payload r0 = pay jm (fun k => @Prod.snd (αA (q0 k)) (αB (q0 k))) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let v' : Arr (ProdObj A B) C := icomp v φ
  obtain ⟨r, vs, hvs⟩ := exists_pay ((tok_payload v').trans (arrTok hp hCm))
  let hA' := atStage hAm r; let hB' := atStage hBm r; let hC' := atStage hCm r
  let u : Arr A (Arr B C) := pack (arrTok hA' (arrTok hB' hC')) (fun s a b => vs s (a, b))
  have hu_pay : payload u = pay r.stage (fun s a b => vs s (a, b)) := payPack _ _
  refine ⟨u, fun a b => ?_⟩
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload a).trans hA')
  obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload b).trans (atStage hB' q1))
  let q := q1.comp q2
  have h1 := evalPay (arrTok (atStage hB' q) (atStage hC' q)) (payAt hu_pay q) (payAt has.symm q2)
  have h2 := evalPay (atStage hC' q) h1 hbs.symm
  let p0 : ProdObj A B := pack (prodTok (atStage hA' q) (atStage hB' q)) (fun s => (as (q2 s), bs s))
  have hp0 : payload p0 = pay q.stage (fun s => (as (q2 s), bs s)) := payPack _ _
  have hlp0 : ieval l0 p0 = a := payload_inj (
    (evalPay (atStage hA' q) (payAt (payAt hl0 r) q) hp0).trans (payAt has.symm q2).symm)
  have hrp0 : ieval r0 p0 = b := payload_inj (
    (evalPay (atStage hB' q) (payAt (payAt hr0 r) q) hp0).trans hbs)
  have h3 := evalPay (atStage hC' q) (payAt hvs.symm q) hp0
  have heq : ieval (ieval u a) b = ieval v' p0 := payload_inj (h2.trans h3.symm)
  rw [heq, compEval, ← congrFun hφ p0, hlp0, hrp0, ← congrFun hv (zip a b), left_zip, right_zip]

/-- Column `WireMap` `colWireMap V A j : V → t.Goal V`. -/
def colWireMap (V : C.Obj) (A : t.Mat) (j : t.Col) : WireMap V (t.Goal V) :=
  tupleWireMap t.smRow
    (fun i => if ieval (ieval A j) i = std true then idWireMap V else zeroWireMap V V)
    (by
      intro Q u
      obtain ⟨p, hp⟩ := ErXtrClean.XTR.Player.internal_equal (Q := Q)
        (internalComp (internal_eval (ieval A j)) ⟨u, rfl⟩) (std true)
      exact κ.arrSpace.patch p ((κ.allArr _ _).legal_all (idWireMap V).op Q)
        ((κ.allArr _ _).legal_all (zeroWireMap V V).op Q)
        (fun q hq => by dsimp only; rw [ite_eq_left ((hp q).mp hq)])
        (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq ((hp q).mpr h))]))

def col (V : C.Obj) (A : t.Mat) (j : t.Col) : Hom V (t.Goal V) := (colWireMap V A j).hom

theorem eval_col (A : t.Mat) (j : t.Col) (i : t.Row) (x : V.El ⊤) :
    (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) i) (col V A j x) =
      if ieval (ieval A j) i = std true then x else 0 := by
  unfold col colWireMap
  refine (tupleWireMap_eval t.smRow
    (fun k => if ieval (ieval A j) k = std true then idWireMap V else zeroWireMap V V) _ i x).trans ?_
  split_ifs
  · exact idWireMap_apply V x
  · exact zeroWireMap_apply V V x

/-- Internal family of row masks `rowMaskArr A : Arr t.Row (IPred t.Col)`. -/
def rowMaskArr (A : t.Mat) : Arr t.Row (IPred t.Col) :=
  let st := obj_pair_tok t.Col t.Row
  let j0 := st.choose
  let hC := st.choose_spec.choose_spec.choose_spec.1
  let hR := st.choose_spec.choose_spec.choose_spec.2
  let pA := exists_pay ((tok_payload A).trans (arrTok hC (arrTok hR (fixedTok Bool j0))))
  let r1 := pA.choose
  let as := pA.choose_spec.choose
  pack (arrTok (atStage hR r1) (arrTok (atStage hC r1) (fixedTok Prop r1.stage)))
    (fun k r c => as k c r = true)

/-- Row mask `rowMask A i : IPred t.Col` selecting columns `j` with `A j i = true`. -/
def rowMask (A : t.Mat) (i : t.Row) : IPred t.Col := ieval (rowMaskArr A) i

theorem rowMask_iff (A : t.Mat) (i : t.Row) (j : t.Col) :
    Truth (ieval (rowMask A i) j) ↔ ieval (ieval A j) i = std true := by
  unfold rowMask rowMaskArr
  set st := obj_pair_tok t.Col t.Row
  set j0 := st.choose; set α := st.choose_spec.choose; set β := st.choose_spec.choose_spec.choose
  set hC := st.choose_spec.choose_spec.choose_spec.1; set hR := st.choose_spec.choose_spec.choose_spec.2
  set pA := exists_pay ((tok_payload A).trans (arrTok hC (arrTok hR (fixedTok Bool j0))))
  obtain ⟨q1, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hR pA.choose))
  obtain ⟨q2, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage (atStage hC pA.choose) q1))
  let q := q1.comp q2
  have hrm_pay : payload (pack (arrTok (atStage hR pA.choose) (arrTok (atStage hC pA.choose) (fixedTok Prop pA.choose.stage)))
      (fun k r c => pA.choose_spec.choose k c r = true)) =
      pay pA.choose.stage (fun k r c => pA.choose_spec.choose k c r = true) := payPack _ _
  have he1a := evalPay (arrTok (atStage (atStage hC pA.choose) q) (fixedTok Prop q.stage))
    (payAt hrm_pay q) (payAt his.symm q2)
  have he1 := fixedPay (evalPay (fixedTok Prop q.stage) he1a hjs.symm)
  have heA := evalPay (arrTok (atStage (atStage hR pA.choose) q) (fixedTok Bool q.stage))
    (payAt pA.choose_spec.choose_spec.symm q) hjs.symm
  have he2 := fixedPay (evalPay (fixedTok Bool q.stage) heA (payAt his.symm q2))
  rw [he1, he2, show (std true : Hy Bool) = germ q.stage (fun _ => true) from (germ_const _ _).symm]
  rw [truth_germ, germ_eq]; rfl

/-- Matrix folding map `foldWireMap V A : t.Deck V → t.Goal V` via `tupleWireMap` of `subtotalWireMap`! -/
def foldWireMap (V : C.Obj) (A : t.Mat) : WireMap (t.Deck V) (t.Goal V) :=
  tupleWireMap t.smRow (fun i => subtotalWireMap t.smCol V (rowMask A i))
    (fun Q u =>
      EnginePlot.Coherent.legal_subtotal (indexPlot_const Q t.Col) (fun _ => κ.arity t.smCol)
        (κ.allWire.legal_all V.wire Q)
        (boxedU_of_internal (internalComp (internal_eval (rowMaskArr A)) ⟨u, rfl⟩)))

def fold (V : C.Obj) (A : t.Mat) : Hom (t.Deck V) (t.Goal V) := (foldWireMap V A).hom

/-- Toggle entry `(i, j)` of binary matrix `A : t.Mat`. -/
def toggleMat (t : Tilt G) (i : t.Row) (j : t.Col) (A : t.Mat) : t.Mat :=
  let st := obj_pair_tok t.Col t.Row
  let j0 := st.choose
  let hC := st.choose_spec.choose_spec.choose_spec.1
  let hR := st.choose_spec.choose_spec.choose_spec.2
  let pA := exists_pay ((tok_payload A).trans (arrTok hC (arrTok hR (fixedTok Bool j0))))
  let pI := exists_pay ((tok_payload i).trans (atStage hR pA.choose))
  let pJ := exists_pay ((tok_payload j).trans (atStage (atStage hC pA.choose) pI.choose))
  let hC' := atStage (atStage (atStage hC pA.choose) pI.choose) pJ.choose
  let hR' := atStage (atStage (atStage hR pA.choose) pI.choose) pJ.choose
  pack (arrTok hC' (arrTok hR' (fixedTok Bool pJ.choose.stage)))
    (fun k c r => if c = pJ.choose_spec.choose k ∧ r = pI.choose_spec.choose (pJ.choose k) then
      !(pA.choose_spec.choose (pI.choose (pJ.choose k)) c r) else pA.choose_spec.choose (pI.choose (pJ.choose k)) c r)

set_option maxHeartbeats 600000 in
theorem toggleMat_eval (i : t.Row) (j : t.Col) (A : t.Mat) (k : t.Col) (l : t.Row) :
    ieval (ieval (toggleMat t i j A) k) l =
      if k = j ∧ l = i then hyMap Bool.not (ieval (ieval A k) l) else ieval (ieval A k) l := by
  unfold toggleMat
  set st := obj_pair_tok t.Col t.Row
  set j0 := st.choose; set α := st.choose_spec.choose; set β := st.choose_spec.choose_spec.choose
  set hC := st.choose_spec.choose_spec.choose_spec.1; set hR := st.choose_spec.choose_spec.choose_spec.2
  set pA := exists_pay ((tok_payload A).trans (arrTok hC (arrTok hR (fixedTok Bool j0))))
  set pI := exists_pay ((tok_payload i).trans (atStage hR pA.choose))
  set pJ := exists_pay ((tok_payload j).trans (atStage (atStage hC pA.choose) pI.choose))
  let hC' := atStage (atStage (atStage hC pA.choose) pI.choose) pJ.choose
  let hR' := atStage (atStage (atStage hR pA.choose) pI.choose) pJ.choose
  obtain ⟨q1, ks, hks⟩ := exists_pay ((tok_payload k).trans hC')
  obtain ⟨q2, ls, hls⟩ := exists_pay ((tok_payload l).trans (atStage hR' q1))
  let q := q1.comp q2
  have hT_pay : payload (pack (arrTok hC' (arrTok hR' (fixedTok Bool pJ.choose.stage)))
      (fun s c r => if c = pJ.choose_spec.choose s ∧ r = pI.choose_spec.choose (pJ.choose s) then
        !(pA.choose_spec.choose (pI.choose (pJ.choose s)) c r) else pA.choose_spec.choose (pI.choose (pJ.choose s)) c r)) =
      pay pJ.choose.stage (fun s c r => if c = pJ.choose_spec.choose s ∧ r = pI.choose_spec.choose (pJ.choose s) then
        !(pA.choose_spec.choose (pI.choose (pJ.choose s)) c r) else pA.choose_spec.choose (pI.choose (pJ.choose s)) c r) := payPack _ _
  have heT1 := evalPay (arrTok (atStage hR' q) (fixedTok Bool q.stage)) (payAt hT_pay q) (payAt hks.symm q2)
  have heT := fixedPay (evalPay (fixedTok Bool q.stage) heT1 hls.symm)
  have heA1 := evalPay (arrTok (atStage hR' q) (fixedTok Bool q.stage))
    (payAt pA.choose_spec.choose_spec.symm ((pI.choose.comp pJ.choose).comp q)) (payAt hks.symm q2)
  have heA := fixedPay (evalPay (fixedTok Bool q.stage) heA1 hls.symm)
  rw [heT, heA, hyMap_germ]
  have hkj : k = j ↔ ∀ᶠ s in base q.stage, ks (q2 s) = pJ.choose_spec.choose (q s) := by
    constructor
    · intro h; exact pay_eq.mp ((payAt hks.symm q2).symm.trans ((congrArg payload h).trans (payAt pJ.choose_spec.choose_spec.symm q)))
    · intro h; apply payload_inj; exact (payAt hks.symm q2).trans ((pay_eq.mpr h).trans (payAt pJ.choose_spec.choose_spec.symm q).symm)
  have hli : l = i ↔ ∀ᶠ s in base q.stage, ls s = pI.choose_spec.choose (pJ.choose (q s)) := by
    constructor
    · intro h; exact pay_eq.mp (hls.symm.symm.trans ((congrArg payload h).trans (payAt pI.choose_spec.choose_spec.symm (pJ.choose.comp q))))
    · intro h; apply payload_inj; exact hls.symm.trans ((pay_eq.mpr h).trans (payAt pI.choose_spec.choose_spec.symm (pJ.choose.comp q)).symm)
  split_ifs with h
  · exact germ_eq.mpr (((hkj.mp h.1).and (hli.mp h.2)).mono fun _ hs => ite_eq_left hs)
  · have hnot : ∀ᶠ s in base q.stage, ¬ (ks (q2 s) = pJ.choose_spec.choose (q s) ∧ ls s = pI.choose_spec.choose (pJ.choose (q s))) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun s => Classical.em _)).resolve_left fun hall =>
          h ⟨hkj.mpr (hall.mono fun _ p => p.1), hli.mpr (hall.mono fun _ p => p.2)⟩
    exact germ_eq.mpr (hnot.mono fun _ hs => ite_eq_right hs)

theorem toggleMat_involutive (i : t.Row) (j : t.Col) :
    Function.Involutive (toggleMat t i j) := fun A => by
  apply arr_ext; intro k; apply arr_ext; intro l
  rw [toggleMat_eval, toggleMat_eval]
  split_ifs with h
  · obtain ⟨j0, bs, hbs⟩ := hy_single_germ (ieval (ieval A k) l)
    rw [← hbs, hyMap_germ, hyMap_germ]; exact germ_eq.mpr (Eventually.of_forall fun _ => Bool.not_not _)
  · rfl

theorem toggleMat_col (i : t.Row) (j : t.Col) (A : t.Mat) (k : t.Col) (h : k ≠ j) :
    col V (toggleMat t i j A) k = col V A k := by
  have heq : ieval (toggleMat t i j A) k = ieval A k :=
    arr_ext fun l => by rw [toggleMat_eval, ite_eq_right (fun hk => h hk.1)]
  unfold col colWireMap; simp only [heq]

theorem toggle_span (i : t.Row) (j : t.Col) (A : t.Mat) (U : V.Sub) :
    (inj (t := t) V i).image U ≤ (col V A j).image U ⊔ (col V (toggleMat t i j A) j).image U := by
  apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro x hx
  rw [Hom.mem_preimage]
  let a := col V A j x
  let b := col V (toggleMat t i j A) j x
  let W := (col V A j).image U ⊔ (col V (toggleMat t i j A) j).image U
  have ha : W.contains a := sub_le_iff_top.mp le_sup_left a ((Hom.mem_image _ _ _).mpr ⟨x, hx, rfl⟩)
  have hb : W.contains b := sub_le_iff_top.mp le_sup_right b ((Hom.mem_image _ _ _).mpr ⟨x, hx, rfl⟩)
  have heq : inj (t := t) V i x = if ieval (ieval A j) i = std true then a - b else b - a := by
    apply pi_el_ext t.smRow V; intro k
    have hinv : ieval (ieval (toggleMat t i j A) j) i = std true ↔ ieval (ieval A j) i ≠ std true := by
      rw [toggleMat_eval, ite_eq_left ⟨rfl, rfl⟩]
      obtain ⟨j0, bs, hbs⟩ := hy_single_germ (ieval (ieval A j) i)
      rw [← hbs, hyMap_germ, show (std true : Hy Bool) = germ j0 (fun _ => true) from (germ_const _ _).symm,
        germ_eq, ne_eq, germ_eq]
      constructor
      · intro h1 h2; obtain ⟨k0, hk1, hk2⟩ := (h1.and h2).exists; dsimp only at hk1 hk2; rw [hk2] at hk1; exact Bool.noConfusion hk1
      · intro hne
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim j0))).mp
          (Eventually.of_forall fun k0 => Classical.em (bs k0 = true))
        exact (hor.resolve_left hne).mono fun k0 hk => by cases h : bs k0 <;> simp_all
    split_ifs with h1
    · change (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k).fn (inj (t := t) V i x) =
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k).fn (a - b)
      rw [map_sub]
      change (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) (inj (t := t) V i x) =
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) a -
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) b
      rw [eval_col, eval_col]; unfold inj; rw [eval_single_self_or_ne]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right (fun h2 => (hinv.mp h2) h1), sub_zero]
      · rw [ite_eq_right hki, toggleMat_eval]
        rw [ite_eq_right (fun h : j = j ∧ k = i => hki h.2), sub_self]
    · change (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k).fn (inj (t := t) V i x) =
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k).fn (b - a)
      rw [map_sub]
      change (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) (inj (t := t) V i x) =
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) b -
        (evalHom t.smRow (HXSysGlobal.Obj.legal_const V) k) a
      rw [eval_col, eval_col]; unfold inj; rw [eval_single_self_or_ne]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl, ite_eq_left (hinv.mpr h1), ite_eq_right h1, sub_zero]
      · rw [ite_eq_right hki, toggleMat_eval]
        rw [ite_eq_right (fun h : j = j ∧ k = i => hki h.2), sub_self]
  rw [heq]; split_ifs
  · exact sub_mem_sub_el W ha hb
  · exact sub_mem_sub_el W hb ha

private theorem col_op_legal (V : C.Obj) (A : t.Mat) :
    LegalFam (fun j : t.Col => (colWireMap V A j).op) := fun Q u => by
  refine EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all V.wire Q) (indexPlot_const Q t.Row)
    (fun _ => κ.arity t.smRow) (row_const V.wire) (fun P v k hk => ?_)
  by_cases hne : Nonempty P
  · obtain ⟨p0⟩ := hne
    obtain ⟨a, ha⟩ := hk.2 p0 (fun _ => rfl)
    have hkeq (p : P) : k p = ieval a p := payload_inj (ha p)
    have hev_eq : IsInternal (A := P.obj) (B := Coin) (fun p => ieval (ieval A (ieval u (ieval v p))) (k p)) := by
      have h1 : IsInternal (A := P.obj) (B := Arr t.Row Coin) (fun p => ieval A (ieval u (ieval v p))) :=
        internalComp (internal_eval A) (internalComp (internal_eval u) (internal_eval v))
      have h2 : IsInternal (A := P.obj) (B := t.Row) k := ⟨a, funext fun p => hkeq p⟩
      exact internal_eval₂ h1 h2
    obtain ⟨pred, hpred⟩ := ErXtrClean.XTR.Player.internal_equal (Q := P) hev_eq (std true)
    exact κ.arrSpace.patch pred ((κ.allArr _ _).legal_all (idWireMap V).op P)
      ((κ.allArr _ _).legal_all (zeroWireMap V V).op P)
      (fun p hp => by dsimp only; rw [ite_eq_left ((hpred p).mp hp)])
      (fun p hp => by dsimp only; rw [ite_eq_right (fun h => hp ((hpred p).mpr h))])
  · exact κ.arrSpace.empty hne _

theorem legal_fan_fam (t : Tilt G) (V : C.Obj) (A : t.Mat) (T : t.Col → V.Sub)
    (hT : LegalFam (fun j => (T j).zone)) (n : Hy ℕ) :
    LegalFam (fun j : t.Col => (if hval j < n then (col V A j).image (T j) else ⊥).zone) := by
  refine legalFam_ite_lt (hval_internal (2 * t.m)) (internalConst t.Col (B := fixed ℕ) n)
    (fun Q u => legal_wireMap_image_plot (col_op_legal V A Q u) (hT Q u)) (legalFam_const_sub ⊥)

private theorem act_subtotal_single {I : Obj.{0}} (sm : G.Small I) (W : C.Obj) (p : IPred I) (j : I)
    {x : C.Pin ⊤ W.wire} (hx : x ∈ C.repr ⊤ W.num) :
    C.act (Knobs.subtotal W.wire p) (C.act (Knobs.single (fun _ : I => W.wire) j) x) =
      if Truth (ieval p j) then x else 0 := by
  let _ : κ.toKnobs.Ar I := κ.arity sm
  have hW : LegalFam (fun _ : I => W.wire) := fun Q _ => κ.allWire.legal_all W.wire Q
  let U : I → C.Zone W.wire := fun i => if i = j then W.num else C.botZone W.wire
  have hU : LegalFam U := fun Q u => by
    obtain ⟨eqp, heqp⟩ := ErXtrClean.XTR.Player.internal_equal (Q := Q) (internal_eval u) j
    exact C.zoneSpace.patch eqp ((C.zoneAll W.wire).legal_all W.num Q)
      ((C.zoneAll W.wire).legal_all (C.botZone W.wire) Q)
      (fun q hq => by dsimp only [U]; rw [ite_eq_left ((heqp q).mp hq)])
      (fun q hq => by dsimp only [U]; rw [ite_eq_right (fun h => hq ((heqp q).mpr h))])
  have hsx : C.act (Knobs.single (fun _ : I => W.wire) j) x ∈ C.repr ⊤ (C.piZone sm U) := by
    refine (C.repr_pi (s := ⊤) sm sm hW hU _).mpr fun i => ?_
    by_cases hij : i = j
    · subst hij; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]
      dsimp only [U]; rw [ite_eq_left rfl]; exact hx
    · rw [← C.act_comp, κ.coherent.eval_single_of_ne hij hW, C.act_zero_map]
      exact (C.repr ⊤ (U i)).zero_mem
  by_cases hpj : Truth (ieval p j)
  · rw [ite_eq_left hpj]
    let QI : Probe := ⟨I, small_testable sm⟩
    obtain ⟨neqp, hneqp⟩ := ErXtrClean.XTR.Player.internal_equal (Q := QI) (internalId I) j
    obtain ⟨notp, hnotp⟩ := unaryInternal (fun b : Prop => ¬ b) (internal_eval neqp)
    let q : IPred I := ipredAnd p notp
    have hq_iff (i : I) : Truth (ieval q i) ↔ Truth (ieval p i) ∧ i ≠ j := by
      rw [truth_ipredAnd, ← congrFun hnotp i]
      obtain ⟨j0, fp, hfp⟩ := hy_single_germ (ieval neqp i)
      have hne_iff : Truth (hyMap (fun b : Prop => ¬ b) (ieval neqp i)) ↔ ¬ Truth (ieval neqp i) := by
        rw [← hfp, hyMap_germ, truth_germ, truth_germ]
        exact ⟨fun h1 h2 => (h1.and h2).exists.choose_spec.1 (h1.and h2).exists.choose_spec.2,
          fun hnot => ((Ultrafilter.eventually_or (f := uf.map (trim j0))).mp
            (Eventually.of_forall fun _ => Classical.em _)).resolve_left hnot⟩
      rw [hne_iff, hneqp i]
    have hnqj : ¬ Truth (ieval q j) := fun h => (hq_iff j).mp h |>.2 rfl
    have hpeq : p = Knobs.plusIPred j q := by
      apply ipred_ext; intro i; rw [truth_plusIPred, hq_iff i]
      by_cases hij : i = j
      · subst hij; simp [hpj]
      · simp [hij]
    rw [hpeq, κ.coherent.subtotal_plus W.wire hnqj, C.act_add_map, ← C.act_comp,
      κ.coherent.eval_single_self hW, C.act_id]
    have hq0 : C.imageZone (C.piZone sm U) (Knobs.subtotal W.wire q) ≤ C.botZone W.wire :=
      zone_image_subtotal_mask_le sm hU q (C.botZone W.wire) fun i hi => by
        dsimp only [U]; rw [ite_eq_right ((hq_iff i).mp hi).2]
    have hmem0 := hq0 ⊤ ((C.repr_image _ _ _).mpr ⟨_, hsx, rfl⟩)
    rw [C.repr_bot, AddSubgroup.mem_bot] at hmem0
    rw [hmem0, add_zero]
  · rw [ite_eq_right hpj]
    have hp0 : C.imageZone (C.piZone sm U) (Knobs.subtotal W.wire p) ≤ C.botZone W.wire :=
      zone_image_subtotal_mask_le sm hU p (C.botZone W.wire) fun i hi => by
        have hij : i ≠ j := fun h => hpj (h ▸ hi)
        dsimp only [U]; rw [ite_eq_right hij]
    have hmem0 := hp0 ⊤ ((C.repr_image _ _ _).mpr ⟨_, hsx, rfl⟩)
    rwa [C.repr_bot, AddSubgroup.mem_bot] at hmem0

theorem fold_single_eq (t : Tilt G) (V : C.Obj) (A : t.Mat) (j : t.Col) (x : V.El ⊤) :
    fold V A (singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j x) = col V A j x := by
  apply pi_el_ext t.smRow V; intro i
  rw [eval_col]
  unfold fold foldWireMap
  refine (tupleWireMap_eval t.smRow (fun i => subtotalWireMap t.smCol V (rowMask A i)) _ i
    (singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j x)).trans ?_
  obtain ⟨p, hp, rfl⟩ := view_exists x
  letI : κ.toKnobs.Ar t.Col := κ.arity t.smCol
  have hact := act_subtotal_single t.smCol V (rowMask A i) j hp
  by_cases hij : ieval (ieval A j) i = std true
  · rw [ite_eq_left hij]
    rw [ite_eq_left ((rowMask_iff A i j).mpr hij)] at hact
    change V.view (C.act (Knobs.subtotal V.wire (rowMask A i)) (C.act (Knobs.single (fun _ : t.Col => V.wire) j) p)) _ = V.view p hp
    exact view_eq_iff.mpr (by rw [hact, sub_self]; exact (C.repr ⊤ V.den).zero_mem)
  · rw [ite_eq_right hij]
    rw [ite_eq_right (mt (rowMask_iff A i j).mp hij)] at hact
    change V.view (C.act (Knobs.subtotal V.wire (rowMask A i)) (C.act (Knobs.single (fun _ : t.Col => V.wire) j) p)) _ = 0
    exact view_eq_zero_iff.mpr (by rw [hact]; exact (C.repr ⊤ V.den).zero_mem)

/-- Image on first `n` columns `fan A T n`. -/
def fan (A : t.Mat) (T : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone)) (n : Hy ℕ) :
    (t.Goal V).Sub :=
  subJoin t.smCol (fun j => if hval j < n then (col V A j).image (T j) else ⊥)
    (legal_fan_fam t V A T hT n)

theorem fan_part (A : t.Mat) (T : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone))
    (j : t.Col) {n : Hy ℕ} (h : hval j < n) :
    (col V A j).image (T j) ≤ fan A T hT n := by
  unfold fan
  have h1 := le_subJoin t.smCol _ (legal_fan_fam t V A T hT n) j
  rwa [ite_eq_left h] at h1

theorem fan_early (A : t.Mat) (T S : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone))
    (hS : LegalFam (fun j => (S j).zone)) (n : Hy ℕ) (h : ∀ j, hval j < n → T j = S j) :
    fan A T hT n = fan A S hS n := by
  apply le_antisymm
  · apply subJoin_le t.smCol; intro j; split_ifs with hj
    · rw [h j hj]; exact fan_part A S hS j hj
    · exact bot_le
  · apply subJoin_le t.smCol; intro j; split_ifs with hj
    · rw [← h j hj]; exact fan_part A T hT j hj
    · exact bot_le

theorem fan_cap (A : t.Mat) (T : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone)) (n : Hy ℕ) :
    fan A T hT n ≤ fan A T hT (2 * t.m) := by
  apply subJoin_le t.smCol; intro j; split_ifs with hj
  · exact fan_part A T hT j (hFin_val_lt j)
  · exact bot_le

theorem fold_mem_fan_last (t : Tilt G) (V : C.Obj) (A : t.Mat) (T : t.Col → V.Sub)
    (hT : LegalFam (fun j => (T j).zone)) :
    (fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V) T hT) ≤ fan A T hT (2 * t.m) := by
  let W := fan A T hT (2 * t.m)
  let hTk (k : Hy ℕ) : LegalFam (fun j : t.Col => (if hval j < k then T j else ⊥).zone) :=
    legalFam_ite_lt (hval_internal (2 * t.m)) (internalConst t.Col (B := fixed ℕ) k)
      hT (legalFam_const_sub ⊥)
  let U (k : Hy ℕ) : (t.Deck V).Sub := subPi t.smCol (HXSysGlobal.Obj.legal_const V) (fun j => if hval j < k then T j else ⊥) (hTk k)
  let f (k : Hy ℕ) : G.R := subLeak ((fold V A).image (U k)) W
  have hU0 : U 0 = ⊥ := by
    apply bot_unique; apply Sub.cut5_zone_le.mp; apply subzone_top; intro p hp
    have hW : LegalFam (fun _ : t.Col => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    refine (pi_den_mem t.smCol V p).mpr fun j => ?_
    have hj := ((C.repr_pi (s := ⊤) t.smCol t.smCol hW (hTk 0) p).mp hp) j
    rwa [ite_eq_right (not_lt.mpr (nat_zero_le (hval j)))] at hj
  have hUend : U (2 * t.m) = subPi t.smCol (HXSysGlobal.Obj.legal_const V) T hT := by
    apply le_antisymm
    · exact subPi_mono t.smCol (HXSysGlobal.Obj.legal_const V) fun j => by rw [ite_eq_left (hFin_val_lt j)]
    · exact subPi_mono t.smCol (HXSysGlobal.Obj.legal_const V) fun j => by rw [ite_eq_left (hFin_val_lt j)]
  have hUstep (j : t.Col) : U (hval j + 1) = U (hval j) ⊔ (singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j).image (T j) := by
    apply le_antisymm
    · apply sub_le_iff_top.mpr; intro x hx
      obtain ⟨px, hpx, rfl⟩ := view_exists x
      letI : κ.toKnobs.Ar t.Col := κ.arity t.smCol
      have hW : LegalFam (fun k : t.Col => ((fun _ : t.Col => V) k).wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      have hmem := (Sub.view_mem (U (hval j + 1)) hpx).mp hx
      have hxj : C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) px ∈ C.repr ⊤ (T j).zone := by
        have h1 := ((C.repr_pi (s := ⊤) t.smCol t.smCol hW (hTk (hval j + 1)) px).mp hmem) j
        rwa [ite_eq_left (nat_lt_succ _)] at h1
      let xj : V.El ⊤ := V.view (C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) px) ((T j).hi ⊤ hxj)
      refine sub_mem_sup.mpr ⟨(t.Deck V).view px hpx - singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j xj, ?_,
        singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j xj,
        (Hom.mem_image _ _ _).mpr ⟨xj, (Sub.view_mem (T j) _).mpr hxj, rfl⟩, by abel⟩
      let px' : C.Pin ⊤ (Knobs.pi (fun k : t.Col => ((fun _ : t.Col => V) k).wire)) := px
      have hsing : C.act (Knobs.single (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j)
          (C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) px') ∈ C.repr ⊤ (t.Deck V).num := by
        refine (pi_num_mem t.smCol V _).mpr fun k => ?_
        change C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) k)
          (C.act (Knobs.single (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) _) ∈ C.repr ⊤ V.num
        by_cases hkj : k = j
        · subst hkj; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id]; exact (T k).hi ⊤ hxj
        · rw [← C.act_comp, κ.coherent.eval_single_of_ne hkj hW, C.act_zero_map]; exact (C.repr ⊤ V.num).zero_mem
      have hsub : (t.Deck V).view px hpx - singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j xj =
          (t.Deck V).view (px' - C.act (Knobs.single (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j)
            (C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) px'))
            ((C.repr ⊤ (t.Deck V).num).sub_mem hpx hsing) :=
        view_sub_eq hpx hsing
      rw [hsub]; refine (Sub.view_mem (U (hval j)) _).mpr ?_
      refine (C.repr_pi (s := ⊤) t.smCol t.smCol hW (hTk (hval j)) _).mpr fun k => ?_
      change C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) k)
          (px' - C.act (Knobs.single (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j)
            (C.act (Knobs.eval (fun k : t.Col => ((fun _ : t.Col => V) k).wire) j) px')) ∈ _
      rw [C.act_sub]
      by_cases hkj : k = j
      · subst hkj; rw [← C.act_comp, κ.coherent.eval_single_self hW, C.act_id, sub_self]
        exact (C.repr ⊤ _).zero_mem
      · rw [← C.act_comp, κ.coherent.eval_single_of_ne hkj hW, C.act_zero_map, sub_zero]
        have h1 := ((C.repr_pi (s := ⊤) t.smCol t.smCol hW (hTk (hval j + 1)) px).mp hmem) k
        split_ifs with hk
        · rwa [ite_eq_left (hk.trans (nat_lt_succ _))] at h1
        · have hnot : ¬ hval k < hval j + 1 := fun h => hk (nat_lt_of_lt_succ_ne h (fun he => hkj (hFin_val_inj he)))
          rwa [ite_eq_right hnot] at h1
    · refine sup_le (subPi_mono t.smCol (HXSysGlobal.Obj.legal_const V) fun k => by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (h2 (h1.trans (nat_lt_succ _))).elim
        · exact bot_le
        · exact le_rfl) ?_
      apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro x hx
      rw [Hom.mem_preimage]
      exact singleHom_mem_subPi t.smCol V (fun k => if hval k < hval j + 1 then T k else ⊥) (hTk (hval j + 1)) j
        (by rw [ite_eq_left (nat_lt_succ _)]; exact hx)
  have hstep_eq (j : t.Col) : f (hval j + 1) = f (hval j) := by
    unfold f
    rw [hUstep j, image_sup]
    have him_col : (fold V A).image ((singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j).image (T j)) ≤ W := by
      refine le_trans ?_ (fan_part A T hT j (hFin_val_lt j))
      apply sub_le_iff_top.mpr; intro y hy
      obtain ⟨z, hz, rfl⟩ := (Hom.mem_image _ _ _).mp hy
      obtain ⟨x, hx, rfl⟩ := (Hom.mem_image _ _ _).mp hz
      rw [fold_single_eq]; exact (Hom.mem_image _ _ _).mpr ⟨x, hx, rfl⟩
    apply le_antisymm
    · have hs := subLeak_sup_le ((fold V A).image (U (hval j)))
        ((fold V A).image ((singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j).image (T j))) W W
      rw [sup_idem, subLeak_eq_zero.mpr him_col, add_zero] at hs
      exact hs
    · exact subLeak_mono_left le_sup_left W
  have hf_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ 2 * t.m → G.EqMod (ieval u k) (f k).val := by
    let Q0 : Probe := ⟨HFin (2 * t.m + 1), small_testable ⟨(finite_fin _).out,
      by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add t.mod_2m (mod_one G)⟩⟩
    have hU_leg : C.zoneSpace.plot (I := Q0) (fun q => Law.code (U (hval q)).zone) := by
      have hW_leg : LegalFam (fun _ : t.Col => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      apply C.legal_piZone (indexPlot_const_rc Q0 t.Col) (fun _ => t.smCol)
      · exact row_of_legalFam hW_leg
      · intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne; obtain ⟨a, ha⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq (p : P) : k p = ieval a p := payload_inj (ha p)
          obtain ⟨pred, hpred⟩ := LabCore.Lab.internal_nat_lt
            (internalComp (hval_internal (2 * t.m)) ⟨a, rfl⟩)
            (internalComp (hval_internal (2 * t.m + 1)) ⟨v, rfl⟩)
          exact C.zoneSpace.patch pred (hT P a) ((C.zoneAll V.wire).legal_all V.den P)
            (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hpred p).mp hp)])
            (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (fun h => hp ((hpred p).mpr h))]; rfl)
        · exact C.zoneSpace.empty hne _
    have hIm_leg : C.zoneSpace.plot (I := Q0) (fun q => Law.code ((fold V A).image (U (hval q))).zone) :=
      legal_wireMap_image_plot ((κ.allArr _ _).legal_all (foldWireMap V A).op Q0) hU_leg
    have hSup_leg : C.zoneSpace.plot (I := Q0) (fun q => Law.code (((fold V A).image (U (hval q)) ⊔ W).zone)) :=
      legal_subSup_plot hIm_leg ((C.zoneAll (t.Goal V).wire).legal_all W.zone Q0)
    obtain ⟨u1, hu1⟩ := C.legal_length (P := Q0) _ _ (κ.allWire.legal_all (t.Goal V).wire Q0) hSup_leg
    obtain ⟨u2, hu2⟩ := approx_sub ⟨u1, hu1⟩ (approx_const Q0.obj (C.length W.zone))
    obtain ⟨clamp, hclamp⟩ := hFinOfClamp_internal (2 * t.m)
    obtain ⟨uf, huf⟩ := internalComp ⟨u2, rfl⟩ ⟨clamp, hclamp⟩
    refine ⟨uf, fun k hk => ?_⟩
    rw [← congrFun huf k]
    have hkeq : hval (hFinOfClamp (2 * t.m) k) = k := by rw [hFinOfClamp_val, min_eq_left hk]
    have h2 := hu2 (hFinOfClamp (2 * t.m) k)
    dsimp only at h2
    rw [hkeq] at h2
    simpa only [f, subLeak_eq, Sub.dim, sub_sub_sub_cancel_right] using h2
  obtain ⟨uf, huf⟩ := hf_app
  have htel := hsum_hFin_step t.mod_2m (f := f) huf
  have hstep0 : (fun j : t.Col => f (hval j + 1) - f (hval j)) = fun _ => 0 :=
    funext fun j => by rw [hstep_eq j, sub_self]
  rw [hstep0, hsum_zero t.smCol] at htel
  have hf0 : f 0 = 0 := by
    unfold f; rw [hU0]
    have hbot : (fold V A).image ⊥ = ⊥ := by
      apply bot_unique; apply sub_le_iff_top.mpr; intro y hy
      obtain ⟨x, hx, rfl⟩ := (Hom.mem_image _ _ _).mp hy
      rw [sub_mem_bot.mp hx]
      exact sub_mem_bot.mpr (map_zero (fold V A).fn)
    rw [hbot, bot_subLeak]
  have hfend : f (2 * t.m) = 0 := by linarith only [htel, hf0]
  unfold f at hfend; rw [hUend] at hfend
  exact sub_le_of_subLeak_zero hfend

theorem fan_last (A : t.Mat) (T : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone)) :
    fan A T hT (2 * t.m) = (fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V) T hT) := by
  apply le_antisymm
  · apply subJoin_le t.smCol; intro j
    rw [ite_eq_left (hFin_val_lt j)]
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro x hx
    rw [Hom.mem_preimage]
    refine (Hom.mem_image _ _ _).mpr ⟨singleHom t.smCol (HXSysGlobal.Obj.legal_const V) j x, ?_, ?_⟩
    · exact singleHom_mem_subPi t.smCol V T hT j hx
    · exact fold_single_eq t V A j x
  · exact fold_mem_fan_last t V A T hT

theorem corner (A : t.Mat) (T : t.Col → V.Sub) (hT : LegalFam (fun j => (T j).zone))
    (i : t.Row) (j : t.Col) :
    (T j ⊔ line (fan A T hT (hval j)) i).dim ≤
      (through (fan A T hT (hval j + 1)) (hval i + 1) -
        through (fan A T hT (hval j + 1)) (hval i)) +
      (through (fan (toggleMat t i j A) T hT (hval j + 1)) (hval i + 1) -
        through (fan A T hT (hval j)) (hval i + 1)) := by
  have h : hval j < hval j + 1 := nat_lt_succ _
  apply cross
  · unfold fan; apply subJoin_le t.smCol; intro k; split_ifs with e
    · refine le_inf (fan_part A T hT k (e.trans h)) ?_
      rw [← toggleMat_col i j A k (fun heq => by subst heq; exact lt_irrefl _ e)]
      exact fan_part (toggleMat t i j A) T hT k (e.trans h)
    · exact bot_le
  · exact (toggle_span i j A (T j)).trans (sup_le_sup (fan_part A T hT j h) (fan_part _ T hT j h))

end Corner

/-! ## 3. Half-Density `Stable` and Expected `cost_bound` (`Dither/Rank.lean`) -/

section Rank
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}
variable {t : Tilt G}

theorem arr_nonempty {I J : Obj.{0}} [ne : Nonempty J] : Nonempty (Arr I J) :=
  ⟨iconst I ne.some⟩

theorem arr_finite {I J : Obj.{0}} [finI : HFinite I] [finJ : HFinite J] : HFinite (Arr I J) := by
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  have h1 := (finiteAt hI).mp finI.out
  have h2 := (finiteAt hJ).mp finJ.out
  exact ⟨(finiteAt (arrTok hI hJ)).mpr ((h1.and h2).mono fun _ ⟨ha, hb⟩ => by
    letI := ha; letI := hb; infer_instance)⟩

/-- Product Fubini for `ErXtrClean.ravg`. -/
theorem ravg_prod {I J : Obj.{0}} [finI : HFinite I] [neI : Nonempty I]
    [finJ : HFinite J] [neJ : Nonempty J] {f : ProdObj I J → G.R}
    (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg f = ErXtrClean.ravg (fun i : I => ErXtrClean.ravg (fun j : J => f (zip i j))) := by
  have hneP : Nonempty (ProdObj I J) := ⟨zip neI.some neJ.some⟩
  have hfinP : HFinite (ProdObj I J) := finite_prod
  obtain ⟨u, hu⟩ := hf
  have hpair : ∃ u, Approx (I := ProdObj I J) (fun p => f (zip (left p) (right p))) u :=
    ⟨u, fun p => by dsimp only; rw [prod_eta]; exact hu p⟩
  obtain ⟨w, hw⟩ := approx_ravg_of_pair (f := fun i j => f (zip i j)) hpair
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  have hp := prodTok hI hJ
  let l0 : Arr (ProdObj I J) I := pack (arrTok hp hI) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj I J) J := pack (arrTok hp hJ) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (A k) (B k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (A k) (B k)) := payPack _ _
  have huniq : ∀ x y : ProdObj I J, ieval l0 x = ieval l0 y → ieval r0 x = ieval r0 y → x = y := by
    intro x y hx hy
    obtain ⟨a, xs, hxs⟩ := exists_pay ((tok_payload x).trans hp)
    obtain ⟨b, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hp a))
    have tx := payAt (x := x) hxs.symm b
    have el := pay_eq.mp ((evalPay (atStage (atStage hI a) b) (payAt (payAt hl0 a) b) tx).symm.trans
      ((congrArg payload hx).trans (evalPay (atStage (atStage hI a) b) (payAt (payAt hl0 a) b) hys.symm)))
    have er := pay_eq.mp ((evalPay (atStage (atStage hJ a) b) (payAt (payAt hr0 a) b) tx).symm.trans
      ((congrArg payload hy).trans (evalPay (atStage (atStage hJ a) b) (payAt (payAt hr0 a) b) hys.symm)))
    exact payload_inj (tx.trans ((pay_eq.mpr ((el.and er).mono fun _ hk => Prod.ext hk.1 hk.2)).trans hys))
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  have hinj : Function.Injective (ieval φ) := by
    intro x y hxy
    have h1 : ieval l0 x = ieval l0 y := by
      have := congrArg left hxy; rwa [← congrFun hφ x, ← congrFun hφ y, left_zip, left_zip] at this
    have h2 : ieval r0 x = ieval r0 y := by
      have := congrArg right hxy; rwa [← congrFun hφ x, ← congrFun hφ y, right_zip, right_zip] at this
    exact huniq x y h1 h2
  have hbij : Function.Bijective (ieval φ) := ⟨hinj, internal_surjective_of_injective φ hinj⟩
  let u' : Arr (ProdObj I J) (fixed ℝ) := icomp u φ
  have hu' : Approx (fun p => f (ieval φ p)) u' := fun p => by rw [compEval]; exact hu (ieval φ p)
  rw [← ravg_reindex φ hbij ⟨u, hu⟩, approx_ravg_eq hu', approx_ravg_eq hw]
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hp (fixedTok ℝ j0)))
  let hI' := atStage hI r; let hJ' := atStage hJ r; let hp' := atStage hp r
  let ws : ∀ s, A (r s) → ℝ := fun s a => (∑' b : B (r s), us s (a, b)) / Nat.card (B (r s))
  let w' : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r.stage)) ws
  have hw'_pay : payload w' = pay r.stage ws := payPack _ _
  have hw'_app : Approx (fun i : I => ErXtrClean.ravg (fun j : J => f (zip i j))) w' := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw'_pay q) his.symm)
    let ui : Arr J (fixed ℝ) := pack (arrTok (atStage hJ' q) (fixedTok ℝ q.stage)) (fun s b => us (q s) (is s, b))
    have hui_pay : payload ui = pay q.stage (fun s b => us (q s) (is s, b)) := payPack _ _
    have hui_app : Approx (fun j : J => f (zip i j)) ui := fun j => by
      obtain ⟨q2, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hJ' q))
      have he1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt hui_pay q2) hjs.symm)
      let p0 : ProdObj I J := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hJ' q) q2))
        (fun s => (is (q2 s), js s))
      have hp0 : payload p0 = pay q2.stage (fun s => (is (q2 s), js s)) := payPack _ _
      have hlp0 : ieval l0 p0 = i := payload_inj (
        (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0).trans (payAt his.symm q2).symm)
      have hrp0 : ieval r0 p0 = j := payload_inj (
        (evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0).trans hjs)
      have hphi_p0 : ieval φ p0 = zip i j := by rw [← congrFun hφ p0, hlp0, hrp0]
      have he2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0)
      rw [he1, ← he2, compEval, hphi_p0]; exact hu (zip i j)
    dsimp only
    rw [approx_ravg_eq hui_app, hev]
    have hm_eq : meanInternal ui = germ q.stage (fun s => ws (q s) (is s)) := by
      rw [meanAt (atStage hJ' q) hui_pay]
    rw [← hm_eq]; exact res_approx hui_app.mean_mod
  have hmean_ww' : res G (meanInternal w) = res G (meanInternal w') := by
    rw [← approx_ravg_eq hw, ← approx_ravg_eq hw'_app]
  have hmean_eq : meanInternal u' = meanInternal w' := by
    rw [meanAt hp' hus.symm, meanAt hI' hw'_pay]
    have hfinI := (finiteAt hI').mp finI.out
    have hfinJ := (finiteAt hJ').mp finJ.out
    apply germ_eq.mpr
    filter_upwards [hfinI, hfinJ] with s hA hB
    let _ := Fintype.ofFinite (A (r s))
    let _ := Fintype.ofFinite (B (r s))
    dsimp only [ws]
    rw [tsum_fintype, tsum_fintype]
    simp_rw [tsum_fintype]
    rw [← Finset.sum_div, div_div, ← Nat.cast_mul, mul_comm (Nat.card (B (r s))), ← Nat.card_prod]
    congr 1
    rw [Fintype.sum_prod_type]
  rw [hmean_eq, hmean_ww']

/-- Fresh-coordinate update `fresh x i y : Arr I J`. -/
def fresh {I J : Obj.{0}} (x : Arr I J) (i : I) (y : J) : Arr I J :=
  let st := obj_pair_tok I J
  let hI := st.choose_spec.choose_spec.choose_spec.1
  let hJ := st.choose_spec.choose_spec.choose_spec.2
  let pX := exists_pay ((tok_payload x).trans (arrTok hI hJ))
  let pI := exists_pay ((tok_payload i).trans (atStage hI pX.choose))
  let pY := exists_pay ((tok_payload y).trans (atStage (atStage hJ pX.choose) pI.choose))
  let hI' := atStage (atStage (atStage hI pX.choose) pI.choose) pY.choose
  let hJ' := atStage (atStage (atStage hJ pX.choose) pI.choose) pY.choose
  pack (arrTok hI' hJ') (fun k a =>
    if a = pI.choose_spec.choose (pY.choose k) then pY.choose_spec.choose k
    else pX.choose_spec.choose (pI.choose (pY.choose k)) a)

theorem fresh_eval {I J : Obj.{0}} (x : Arr I J) (i : I) (y : J) (k : I) :
    ieval (fresh x i y) k = if k = i then y else ieval x k := by
  unfold fresh
  set st := obj_pair_tok I J
  set j0 := st.choose; set A := st.choose_spec.choose; set B := st.choose_spec.choose_spec.choose
  set hI := st.choose_spec.choose_spec.choose_spec.1; set hJ := st.choose_spec.choose_spec.choose_spec.2
  set pX := exists_pay ((tok_payload x).trans (arrTok hI hJ))
  set pI := exists_pay ((tok_payload i).trans (atStage hI pX.choose))
  set pY := exists_pay ((tok_payload y).trans (atStage (atStage hJ pX.choose) pI.choose))
  let hI' := atStage (atStage (atStage hI pX.choose) pI.choose) pY.choose
  let hJ' := atStage (atStage (atStage hJ pX.choose) pI.choose) pY.choose
  obtain ⟨q, ks, hks⟩ := exists_pay ((tok_payload k).trans hI')
  have hf_pay : payload (pack (arrTok hI' hJ') (fun s a =>
      if a = pI.choose_spec.choose (pY.choose s) then pY.choose_spec.choose s
      else pX.choose_spec.choose (pI.choose (pY.choose s)) a)) =
      pay pY.choose.stage (fun s a =>
      if a = pI.choose_spec.choose (pY.choose s) then pY.choose_spec.choose s
      else pX.choose_spec.choose (pI.choose (pY.choose s)) a) := payPack _ _
  have heF := evalPay (atStage hJ' q) (payAt hf_pay q) hks.symm
  have heX := evalPay (atStage hJ' q) (payAt pX.choose_spec.choose_spec.symm ((pI.choose.comp pY.choose).comp q)) hks.symm
  have hki : k = i ↔ ∀ᶠ s in base q.stage, ks s = pI.choose_spec.choose (pY.choose (q s)) := by
    constructor
    · intro h; exact pay_eq.mp (hks.trans ((congrArg payload h).trans (payAt pI.choose_spec.choose_spec.symm (pY.choose.comp q))))
    · intro h; apply payload_inj; exact hks.symm.trans ((pay_eq.mpr h).trans (payAt pI.choose_spec.choose_spec.symm (pY.choose.comp q)).symm)
  apply payload_inj; rw [heF]
  split_ifs with h
  · exact (pay_eq.mpr ((hki.mp h).mono fun _ hs => ite_eq_left hs)).trans (payAt pY.choose_spec.choose_spec.symm q).symm
  · rw [heX]
    have hnot : ∀ᶠ s in base q.stage, ks s ≠ pI.choose_spec.choose (pY.choose (q s)) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun s => Classical.em _)).resolve_left (fun hall => h (hki.mpr hall))
    exact pay_eq.mpr (hnot.mono fun _ hs => ite_eq_right hs)

theorem fresh_hit {I J : Obj.{0}} (x : Arr I J) (i : I) (y : J) : ieval (fresh x i y) i = y := by
  rw [fresh_eval, ite_eq_left rfl]

theorem fresh_ne {I J : Obj.{0}} (x : Arr I J) (i : I) (y : J) {k : I} (h : k ≠ i) :
    ieval (fresh x i y) k = ieval x k := by
  rw [fresh_eval, ite_eq_right h]

private theorem fresh_swap_internal {I J : Obj.{0}} (i : I) :
    IsInternal (A := ProdObj (Arr I J) J) (B := ProdObj (Arr I J) J)
      (fun z => zip (fresh (left z) i (right z)) (ieval (left z) i)) := by
  have hev_i : IsInternal (A := ProdObj (Arr I J) J) (B := J) (fun z => ieval (left z) i) :=
    internal_eval₂ in_left (internalConst _ i)
  have hfr : IsInternal (A := ProdObj (Arr I J) J) (B := Arr I J) (fun z => fresh (left z) i (right z)) := by
    obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
    obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans hI)
    let hI' := atStage hI r; let hJ' := atStage hJ r
    let upd : Arr (Arr I J) (Arr J (Arr I J)) :=
      pack (arrTok (arrTok hI' hJ') (arrTok hJ' (arrTok hI' hJ')))
        (fun s (f : A (r s) → B (r s)) (y : B (r s)) (a : A (r s)) => if a = is s then y else f a)
    have hupd_pay : payload upd =
        pay r.stage (fun s (f : A (r s) → B (r s)) (y : B (r s)) (a : A (r s)) => if a = is s then y else f a) :=
      payPack _ _
    have hupd_eq (x : Arr I J) (y : J) : ieval (ieval upd x) y = fresh x i y := by
      apply arr_ext; intro k
      obtain ⟨q1, xs, hxs⟩ := exists_pay ((tok_payload x).trans (arrTok hI' hJ'))
      obtain ⟨q2, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hJ' q1))
      obtain ⟨q3, ks, hks⟩ := exists_pay ((tok_payload k).trans (atStage (atStage hI' q1) q2))
      let q := (q1.comp q2).comp q3
      have h1 := evalPay (arrTok (atStage hJ' q) (arrTok (atStage hI' q) (atStage hJ' q)))
        (payAt hupd_pay q) (payAt (payAt hxs.symm q2) q3)
      have h2 := evalPay (arrTok (atStage hI' q) (atStage hJ' q)) h1 (payAt hys.symm q3)
      have h3 := evalPay (atStage hJ' q) h2 hks.symm
      have heX := evalPay (atStage hJ' q) (payAt (payAt hxs.symm q2) q3) hks.symm
      have hki : k = i ↔ ∀ᶠ s in base q.stage, ks s = is (q s) := by
        constructor
        · intro h; exact pay_eq.mp (hks.trans ((congrArg payload h).trans (payAt his.symm q)))
        · intro h; apply payload_inj; exact hks.symm.trans ((pay_eq.mpr h).trans (payAt his.symm q).symm)
      rw [fresh_eval]; apply payload_inj; rw [h3]
      split_ifs with h
      · rw [payAt hys.symm q3]; exact pay_eq.mpr ((hki.mp h).mono fun _ hs => ite_eq_left hs)
      · rw [heX]
        have hnot : ∀ᶠ s in base q.stage, ks s ≠ is (q s) :=
          ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
            (Eventually.of_forall fun s => Classical.em _)).resolve_left (fun hall => h (hki.mpr hall))
        exact pay_eq.mpr (hnot.mono fun _ hs => ite_eq_right hs)
    have hstep := internal_eval₂ (internalComp (internal_eval upd) in_left) (in_right (I := Arr I J) (J := J))
    obtain ⟨w, hw⟩ := hstep
    exact ⟨w, funext fun z => by rw [← congrFun hw z, hupd_eq]⟩
  exact in_zip hfr hev_i

/-- Internal swap involution `(x, y) ↦ (fresh x i y, ieval x i)`. -/
def freshSwapArr {I J : Obj.{0}} (i : I) : Arr (ProdObj (Arr I J) J) (ProdObj (Arr I J) J) :=
  (fresh_swap_internal i).choose

theorem freshSwapArr_eval {I J : Obj.{0}} (i : I) (x : Arr I J) (y : J) :
    ieval (freshSwapArr i) (zip x y) = zip (fresh x i y) (ieval x i) := by
  have h := congrFun (fresh_swap_internal (J := J) i).choose_spec (zip x y)
  simpa only [freshSwapArr, left_zip, right_zip] using h.symm

theorem freshSwapArr_bij {I J : Obj.{0}} [HFinite I] [HFinite J] (i : I) :
    Function.Bijective (ieval (freshSwapArr (J := J) i)) := by
  haveI : HFinite (Arr I J) := arr_finite
  apply Function.Involutive.bijective; intro z
  rw [← prod_eta z, freshSwapArr_eval, freshSwapArr_eval, fresh_hit]
  congr 1; apply arr_ext; intro k; rw [fresh_eval]; split_ifs with h
  · subst h; rfl
  · rw [fresh_ne _ _ _ h]

theorem ravg_fresh {I J : Obj.{0}} [HFinite I] [HFinite J] [Nonempty J]
    (i : I) {f : Arr I J → G.R} (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg f = ErXtrClean.ravg (fun x : Arr I J => ErXtrClean.ravg (fun y : J => f (fresh x i y))) := by
  haveI : HFinite (Arr I J) := arr_finite
  haveI : Nonempty (Arr I J) := arr_nonempty
  haveI : HFinite (ProdObj (Arr I J) J) := finite_prod
  haveI : Nonempty (ProdObj (Arr I J) J) := ⟨zip arr_nonempty.some ‹Nonempty J›.some⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨ul, hul⟩ := internalComp ⟨u, rfl⟩ (in_left (I := Arr I J) (J := J))
  have hfP : ∃ v, Approx (I := ProdObj (Arr I J) J) (fun z => f (left z)) v :=
    ⟨ul, fun z => by rw [← congrFun hul z]; exact hu (left z)⟩
  have hr := ravg_reindex (freshSwapArr (J := J) i) (freshSwapArr_bij i) hfP
  obtain ⟨us, hus⟩ := internalComp ⟨ul, rfl⟩ ⟨freshSwapArr i, rfl⟩
  have hfS : ∃ v, Approx (I := ProdObj (Arr I J) J) (fun z => f (left (ieval (freshSwapArr i) z))) v :=
    ⟨us, fun z => by rw [← congrFun hus z, ← congrFun hul _]; exact hu _⟩
  rw [ravg_prod hfS, ravg_prod hfP] at hr
  have hl : (fun x : Arr I J => ErXtrClean.ravg (fun y : J => f (left (zip x y)))) = f :=
    funext fun x => by simp only [left_zip, ravg_const]
  have hr' : (fun x : Arr I J => ErXtrClean.ravg (fun y : J => f (left (ieval (freshSwapArr i) (zip x y))))) =
      fun x => ErXtrClean.ravg (fun y : J => f (fresh x i y)) :=
    funext fun x => congrArg ErXtrClean.ravg (funext fun y => by rw [freshSwapArr_eval, left_zip])
  rw [hl, hr'] at hr; exact hr.symm

theorem ravg_coord {I J : Obj.{0}} [HFinite I] [HFinite J] [Nonempty J]
    (i : I) {f : J → G.R} (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg (fun x : Arr I J => f (ieval x i)) = ErXtrClean.ravg f := by
  haveI : HFinite (Arr I J) := arr_finite
  haveI : Nonempty (Arr I J) := arr_nonempty
  obtain ⟨u, hu⟩ := hf
  have hev_i : IsInternal (A := Arr I J) (B := J) (fun x => ieval x i) :=
    internal_eval₂ (internalId (Arr I J)) (internalConst (Arr I J) i)
  obtain ⟨v, hv⟩ := internalComp ⟨u, rfl⟩ hev_i
  have hf_arr : ∃ w, Approx (I := Arr I J) (fun x => f (ieval x i)) w :=
    ⟨v, fun x => by rw [← congrFun hv x]; exact hu (ieval x i)⟩
  rw [ravg_fresh i hf_arr]
  have hconst : (fun x : Arr I J => ErXtrClean.ravg (fun y : J => f (ieval (fresh x i y) i))) =
      fun _ => ErXtrClean.ravg f := funext fun x => congrArg ErXtrClean.ravg (funext fun y => by rw [fresh_hit])
  rw [hconst, ravg_const]

/-- Internal toggle involution on matrices `toggleArr t i j : Arr t.Mat t.Mat`. -/
def toggleArr (t : Tilt G) (i : t.Row) (j : t.Col) : Arr t.Mat t.Mat :=
  let st := obj_pair_tok t.Col t.Row
  let hC := st.choose_spec.choose_spec.choose_spec.1
  let hR := st.choose_spec.choose_spec.choose_spec.2
  let pI := exists_pay ((tok_payload i).trans hR)
  let pJ := exists_pay ((tok_payload j).trans (atStage hC pI.choose))
  let hC' := atStage (atStage hC pI.choose) pJ.choose
  let hR' := atStage (atStage hR pI.choose) pJ.choose
  let hM := arrTok hC' (arrTok hR' (fixedTok Bool pJ.choose.stage))
  pack (arrTok hM hM) (fun k A c r =>
    if c = pJ.choose_spec.choose k ∧ r = pI.choose_spec.choose (pJ.choose k) then !(A c r) else A c r)

theorem toggleArr_eval (t : Tilt G) (i : t.Row) (j : t.Col) (A : t.Mat) :
    ieval (toggleArr t i j) A = toggleMat t i j A := by
  unfold toggleArr
  set st := obj_pair_tok t.Col t.Row
  set j0 := st.choose; set α := st.choose_spec.choose; set β := st.choose_spec.choose_spec.choose
  set hC := st.choose_spec.choose_spec.choose_spec.1; set hR := st.choose_spec.choose_spec.choose_spec.2
  set pI := exists_pay ((tok_payload i).trans hR)
  set pJ := exists_pay ((tok_payload j).trans (atStage hC pI.choose))
  let hC' := atStage (atStage hC pI.choose) pJ.choose
  let hR' := atStage (atStage hR pI.choose) pJ.choose
  let hM := arrTok hC' (arrTok hR' (fixedTok Bool pJ.choose.stage))
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload A).trans hM)
  have ht_pay : payload (pack (arrTok hM hM) (fun k (A : α (pI.choose (pJ.choose k)) → β (pI.choose (pJ.choose k)) → Bool) c r =>
      if c = pJ.choose_spec.choose k ∧ r = pI.choose_spec.choose (pJ.choose k) then !(A c r) else A c r)) =
      pay pJ.choose.stage (fun k (A : α (pI.choose (pJ.choose k)) → β (pI.choose (pJ.choose k)) → Bool) c r =>
      if c = pJ.choose_spec.choose k ∧ r = pI.choose_spec.choose (pJ.choose k) then !(A c r) else A c r) := payPack _ _
  have hev := evalPay (atStage hM q1) (payAt ht_pay q1) has.symm
  apply arr_ext; intro k; apply arr_ext; intro l
  rw [toggleMat_eval]
  obtain ⟨q2, ks, hks⟩ := exists_pay ((tok_payload k).trans (atStage hC' q1))
  obtain ⟨q3, ls, hls⟩ := exists_pay ((tok_payload l).trans (atStage (atStage hR' q1) q2))
  let q := q2.comp q3
  have he1 := evalPay (atStage (arrTok (atStage hR' q1) (fixedTok Bool q1.stage)) q) (payAt hev q) (payAt hks.symm q3)
  have heL := fixedPay (evalPay (fixedTok Bool q3.stage) he1 hls.symm)
  have heA1 := evalPay (atStage (arrTok (atStage hR' q1) (fixedTok Bool q1.stage)) q) (payAt has.symm q) (payAt hks.symm q3)
  have heR := fixedPay (evalPay (fixedTok Bool q3.stage) heA1 hls.symm)
  rw [heL, heR, hyMap_germ]
  have hkj : k = j ↔ ∀ᶠ s in base q3.stage, ks (q3 s) = pJ.choose_spec.choose (q1 (q s)) := by
    constructor
    · intro h; exact pay_eq.mp ((payAt hks.symm q3).symm.trans ((congrArg payload h).trans (payAt pJ.choose_spec.choose_spec.symm (q1.comp q))))
    · intro h; apply payload_inj; exact (payAt hks.symm q3).trans ((pay_eq.mpr h).trans (payAt pJ.choose_spec.choose_spec.symm (q1.comp q)).symm)
  have hli : l = i ↔ ∀ᶠ s in base q3.stage, ls s = pI.choose_spec.choose (pJ.choose (q1 (q s))) := by
    constructor
    · intro h; exact pay_eq.mp (hls.trans ((congrArg payload h).trans (payAt pI.choose_spec.choose_spec.symm (pJ.choose.comp (q1.comp q)))))
    · intro h; apply payload_inj; exact hls.symm.trans ((pay_eq.mpr h).trans (payAt pI.choose_spec.choose_spec.symm (pJ.choose.comp (q1.comp q))).symm)
  split_ifs with h
  · exact germ_eq.mpr (((hkj.mp h.1).and (hli.mp h.2)).mono fun _ hs => ite_eq_left hs)
  · have hnot : ∀ᶠ s in base q3.stage, ¬ (ks (q3 s) = pJ.choose_spec.choose (q1 (q s)) ∧ ls s = pI.choose_spec.choose (pJ.choose (q1 (q s)))) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q3.stage))).mp
        (Eventually.of_forall fun s => Classical.em _)).resolve_left fun hall =>
          h ⟨hkj.mpr (hall.mono fun _ p => p.1), hli.mpr (hall.mono fun _ p => p.2)⟩
    exact germ_eq.mpr (hnot.mono fun _ hs => ite_eq_right hs)

theorem toggleArr_bij (t : Tilt G) (i : t.Row) (j : t.Col) :
    Function.Bijective (ieval (toggleArr t i j)) := by
  apply Function.Involutive.bijective; intro A
  rw [toggleArr_eval, toggleArr_eval, toggleMat_involutive]

variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]

abbrev Tilt.Hand (t : Tilt G) (Ω : Obj.{0}) : Obj.{0} := Arr t.Col Ω

/-- Approximate half-density semistability `Stable T ε`. -/
structure Stable (T : Ω → V.Sub) (ε : G.R) : Prop where
  leg : LegalFam (fun x => (T x).zone)
  mass : V.dim / 2 - ε ≤ ErXtrClean.ravg (fun x => (T x).dim)
  test (Z : V.Sub) : ErXtrClean.ravg (fun x => (T x ⊓ Z).dim) ≤ Z.dim / 2 + ε

theorem Stable.upper {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε) :
    ErXtrClean.ravg (fun x => (T x).dim) ≤ V.dim / 2 + ε := by
  have h := s.test ⊤; simpa only [inf_top_eq, sub_top_dim] using h

theorem Stable.nonneg {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε) : 0 ≤ ε := by
  linarith [s.mass, s.upper]

theorem Stable.sup {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε) (Z : V.Sub) :
    V.dim / 2 - 2 * ε + Z.dim / 2 ≤ ErXtrClean.ravg (fun x => (T x ⊔ Z).dim) := by
  have he : ErXtrClean.ravg (fun x => (T x ⊓ Z).dim) + ErXtrClean.ravg (fun x => (T x ⊔ Z).dim) =
      ErXtrClean.ravg (fun x => (T x).dim) + Z.dim := by
    rw [← ravg_add (approx_dim_of_legal ‹Testable Ω› (legalFam_inf_sub s.leg (legalFam_const_sub Z)))
        (approx_dim_of_legal ‹Testable Ω› (legalFam_sup_sub s.leg (legalFam_const_sub Z))),
      ← ravg_const Ω Z.dim, ← ravg_add (approx_dim_of_legal ‹Testable Ω› s.leg) (approx_const Ω Z.dim)]
    congr 1; funext x; exact sub_dim_inf_add_sup (T x) Z
  linarith [he, s.mass, s.test Z]

/-- Kernel + cokernel loss `cost f U` of a morphism `f : V → W` on `U`. -/
def cost {W : C.Obj} (f : Hom V W) (U : V.Sub) : G.R :=
  (U.dim - (f.image U).dim) + (W.dim - (f.image U).dim)

theorem cost_nonneg {W : C.Obj} (f : Hom V W) (U : V.Sub) : 0 ≤ cost f U := by
  exact add_nonneg (sub_nonneg.mpr (dim_image_le f U)) (sub_nonneg.mpr (sub_dim_le _))

theorem cost_bounds {W : C.Obj} (f : Hom V W) (U : V.Sub) :
    (U ⊓ ker f).dim ≤ cost f U ∧ W.dim - (f.image U).dim ≤ cost f U ∧ |U.dim - W.dim| ≤ cost f U := by
  have hr := dim_inf_ker_add_image f U
  have h1 := dim_image_le f U
  have h2 := sub_dim_le (f.image U)
  unfold cost
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Legality of `fan` parameterized over any probe `Q`. -/
theorem legal_fan_plot {T : Ω → V.Sub} (hT : LegalFam (fun w => (T w).zone))
    (Q : Probe) (A : Q → t.Mat) (hA : IsInternal (A := Q.obj) A)
    (x : Q → t.Hand Ω) (hx : IsInternal (A := Q.obj) x)
    (n : Q → Hy ℕ) (hn : IsInternal (A := Q.obj) (B := fixed ℕ) n) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code (fan (A q) (fun k => T (ieval (x q) k))
      (fun P u => by
        obtain ⟨w, hw⟩ : IsInternal (A := P.obj) (B := Ω) (fun p => ieval (x q) (ieval u p)) :=
          internalComp (internal_eval (x q)) ⟨u, rfl⟩
        have h1 := hT P w; convert h1 using 1; funext p; rw [← congrFun hw p]) (n q)).zone) := by
  obtain ⟨uA, huA⟩ := hA; obtain ⟨uX, huX⟩ := hx; obtain ⟨uN, huN⟩ := hn
  have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code (C.piZone t.smCol
      (fun j : t.Col => (if hval j < n q then (col V (A q) j).image (T (ieval (x q) j)) else ⊥).zone))) := by
    have hW_leg : LegalFam (fun _ : t.Col => (t.Goal V).wire) := fun P _ => κ.allWire.legal_all (t.Goal V).wire P
    apply C.legal_piZone (indexPlot_const_rc Q t.Col) (fun _ => t.smCol)
    · exact row_of_legalFam hW_leg
    · intro P v k hk
      by_cases hne : Nonempty P
      · obtain ⟨p0⟩ := hne; obtain ⟨a, ha⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq (p : P) : k p = ieval a p := payload_inj (ha p)
        have hk_int : IsInternal (A := P.obj) (B := t.Col) k := ⟨a, funext fun p => hkeq p⟩
        have hxv : IsInternal (A := P.obj) (B := t.Hand Ω) (fun p => x (ieval v p)) := by
          obtain ⟨vx, hvx⟩ := internalComp (internal_eval uX) (internal_eval v)
          exact ⟨vx, funext fun p => by rw [← congrFun hvx p, congrFun huX (ieval v p)]⟩
        obtain ⟨wx, hwx⟩ := internal_eval₂ hxv hk_int
        have hT_p : C.zoneSpace.plot (I := P) (fun p => Law.code (T (ieval (x (ieval v p)) (k p))).zone) := by
          have h1 := hT P wx; convert h1 using 1; funext p; rw [← congrFun hwx p]
        have hcol_p : Plot (I := P) (fun p => (colWireMap V (A (ieval v p)) (k p)).op) := by
          refine EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all V.wire P) (indexPlot_const P t.Row)
            (fun _ => κ.arity t.smRow) (row_const V.wire) (fun P2 v2 r2 hr2 => ?_)
          by_cases hne2 : Nonempty P2
          · obtain ⟨p20⟩ := hne2; obtain ⟨ar, har⟩ := hr2.2 p20 (fun _ => rfl)
            have hreq (p : P2) : r2 p = ieval ar p := payload_inj (har p)
            have hAv : IsInternal (A := P2.obj) (B := t.Mat) (fun p => A (ieval v (ieval v2 p))) := by
              obtain ⟨vA, hvA⟩ := internalComp (internal_eval uA) (internalComp (internal_eval v) (internal_eval v2))
              exact ⟨vA, funext fun p => by rw [← congrFun hvA p, congrFun huA (ieval v (ieval v2 p))]⟩
            have hk2 : IsInternal (A := P2.obj) (B := t.Col) (fun p => k (ieval v2 p)) :=
              internalComp hk_int (internal_eval v2)
            have hr2_int : IsInternal (A := P2.obj) (B := t.Row) r2 := ⟨ar, funext fun p => hreq p⟩
            have hev_int : IsInternal (A := P2.obj) (B := Coin)
                (fun p => ieval (ieval (A (ieval v (ieval v2 p))) (k (ieval v2 p))) (r2 p)) :=
              internal_eval₂ (internal_eval₂ hAv hk2) hr2_int
            obtain ⟨pred, hpred⟩ := ErXtrClean.XTR.Player.internal_equal (Q := P2) hev_int (std true)
            exact κ.arrSpace.patch pred ((κ.allArr _ _).legal_all (idWireMap V).op P2)
              ((κ.allArr _ _).legal_all (zeroWireMap V V).op P2)
              (fun p hp => by dsimp only; rw [ite_eq_left ((hpred p).mp hp)])
              (fun p hp => by dsimp only; rw [ite_eq_right (fun h => hp ((hpred p).mpr h))])
          · exact κ.arrSpace.empty hne2 _
        have him_p : C.zoneSpace.plot (I := P) (fun p => Law.code ((col V (A (ieval v p)) (k p)).image (T (ieval (x (ieval v p)) (k p)))).zone) :=
          legal_wireMap_image_plot hcol_p hT_p
        obtain ⟨vn, hvn⟩ := internalComp ⟨uN, rfl⟩ ⟨v, rfl⟩
        have hn_int : IsInternal (A := P.obj) (B := fixed ℕ) (fun p => n (ieval v p)) :=
          ⟨vn, funext fun p => by rw [← congrFun hvn p, congrFun huN _]⟩
        obtain ⟨pred, hpred⟩ := LabCore.Lab.internal_nat_lt
          (internalComp (hval_internal (2 * t.m)) ⟨a, rfl⟩) hn_int
        exact C.zoneSpace.patch pred him_p ((C.zoneAll (t.Goal V).wire).legal_all (t.Goal V).den P)
          (fun p hp => by rw [hkeq p, ite_eq_left ((hpred p).mp hp)])
          (fun p hp => by rw [hkeq p, ite_eq_right (fun h => hp ((hpred p).mpr h))]; rfl)
      · exact C.zoneSpace.empty hne _
  have hcod : Plot (I := Q) (fun _ : Q => (codiagWireMap t.smCol (t.Goal V)).op) :=
    (κ.allArr _ _).legal_all (codiagWireMap t.smCol (t.Goal V)).op Q
  have h1 := legal_wireMap_image_plot (f := fun _ : Q => codiagWireMap t.smCol (t.Goal V)) hcod
    (U := fun q => subPi t.smCol (HXSysGlobal.Obj.legal_const (t.Goal V))
      (fun j => if hval j < n q then (col V (A q) j).image (T (ieval (x q) j)) else ⊥)
      (legal_fan_fam t V (A q) (fun k => T (ieval (x q) k))
        (fun P u => by
          obtain ⟨w, hw⟩ : IsInternal (A := P.obj) (B := Ω) (fun p => ieval (x q) (ieval u p)) :=
            internalComp (internal_eval (x q)) ⟨u, rfl⟩
          have h1 := hT P w; convert h1 using 1; funext p; rw [← congrFun hw p]) (n q))) hpi
  convert h1 using 1; funext q; rfl

theorem legal_tail_plot (Q : Probe) (i : Q → Hy ℕ) (hi : IsInternal (A := Q.obj) (B := fixed ℕ) i) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code (t.tail V (i q)).zone) := by
  obtain ⟨uI, huI⟩ := hi
  have hW_leg : LegalFam (fun _ : t.Row => V.wire) := fun P _ => κ.allWire.legal_all V.wire P
  apply C.legal_piZone (indexPlot_const_rc Q t.Row) (fun _ => t.smRow)
  · exact row_of_legalFam hW_leg
  · intro P v k hk
    by_cases hne : Nonempty P
    · obtain ⟨p0⟩ := hne; obtain ⟨a, ha⟩ := hk.2 p0 (fun _ => rfl)
      have hkeq (p : P) : k p = ieval a p := payload_inj (ha p)
      obtain ⟨vi, hvi⟩ := internalComp ⟨uI, rfl⟩ ⟨v, rfl⟩
      have hi_int : IsInternal (A := P.obj) (B := fixed ℕ) (fun p => i (ieval v p)) :=
        ⟨vi, funext fun p => by rw [← congrFun hvi p, congrFun huI _]⟩
      obtain ⟨pred, hpred⟩ := LabCore.Lab.internal_nat_lt
        (internalComp (hval_internal t.m) ⟨a, rfl⟩) hi_int
      exact C.zoneSpace.patch pred ((C.zoneAll V.wire).legal_all V.den P) ((C.zoneAll V.wire).legal_all V.num P)
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hpred p).mp hp)]; rfl)
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (fun h => hp ((hpred p).mpr h))]; rfl)
    · exact C.zoneSpace.empty hne _

theorem approx_through_fan {T : Ω → V.Sub} (hT : LegalFam (fun w => (T w).zone))
    {I : Obj.{0}} (tI : Testable I)
    (A : I → t.Mat) (hA : IsInternal (A := I) A)
    (x : I → t.Hand Ω) (hx : IsInternal (A := I) x)
    (i j : I → Hy ℕ) (hi : IsInternal (A := I) (B := fixed ℕ) i) (hj : IsInternal (A := I) (B := fixed ℕ) j) :
    ∃ u, Approx (I := I) (fun q => through (fan (A q) (fun k => T (ieval (x q) k))
      (fun P u => by
        obtain ⟨w, hw⟩ := internalComp (internal_eval (x q)) ⟨u, rfl⟩
        have h1 := hT P w; convert h1 using 1; funext p; rw [← congrFun hw p]) (j q)) (i q)) u := by
  let P : Probe := ⟨I, tI⟩
  have h1 := legal_fan_plot hT P A hA x hx j hj
  have h2 := legal_tail_plot (t := t) (V := V) P i hi
  have hW := κ.allWire.legal_all (t.Goal V).wire P
  have hsup := legal_subSup_plot h1 h2
  obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ hW hsup
  obtain ⟨u2, hu2⟩ := C.legal_length (P := P) _ _ hW h2
  obtain ⟨u, hu⟩ := approx_sub ⟨u1, hu1⟩ ⟨u2, hu2⟩
  exact ⟨u, fun q => by
    have hq := hu q; dsimp only at hq ⊢
    simpa only [through, subLeak_eq, Sub.dim, sub_sub_sub_cancel_right] using hq⟩

/-- Expected image rank for the first `i` rows and `j` columns (`Dither/Rank.lean`). -/
def probe (T : Ω → V.Sub) (hT : LegalFam (fun w => (T w).zone)) (A : t.Mat) (i j : Hy ℕ) : G.R :=
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  ErXtrClean.ravg (fun x : t.Hand Ω =>
    through (fan A (fun k => T (ieval x k))
      (fun P u => by
        obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
        have h1 := hT P w; convert h1 using 1; funext p; rw [← congrFun hw p]) j) i)

theorem Stable.shift [Testable (t.Hand Ω)] {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε)
    (A : t.Mat) (i : t.Row) (j : t.Col) :
    V.dim / 2 - 2 * ε + (probe T s.leg A (hval i + 1) (hval j) - probe T s.leg A (hval i) (hval j)) / 2 ≤
      (probe T s.leg A (hval i + 1) (hval j + 1) - probe T s.leg A (hval i) (hval j + 1)) +
      (probe T s.leg (toggleMat t i j A) (hval i + 1) (hval j + 1) - probe T s.leg A (hval i + 1) (hval j)) := by
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  let hTx (x : t.Hand Ω) : LegalFam (fun k => (T (ieval x k)).zone) := fun P u => by
    obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
    have h1 := s.leg P w; convert h1 using 1; funext p; rw [← congrFun hw p]
  let Z (x : t.Hand Ω) : V.Sub := line (fan A (fun k => T (ieval x k)) (hTx x) (hval j)) i
  have hZ_fresh (x : t.Hand Ω) (y : Ω) : Z (fresh x j y) = Z x := by
    unfold Z; congr 1
    exact fan_early A _ _ _ _ (hval j) fun k hk => by
      have hkj : k ≠ j := fun h => by subst h; exact lt_irrefl _ hk
      rw [fresh_ne x j y hkj]
  have hT_x_app : ∃ u, Approx (I := t.Hand Ω) (fun x => (T (ieval x j) ⊔ Z x).dim) u := by
    let P : Probe := ⟨t.Hand Ω, ‹Testable (t.Hand Ω)›⟩
    have hfan := legal_fan_plot s.leg P (fun _ => A) (internalConst _ A)
      (fun x => x) (internalId _) (fun _ => hval j) (internalConst _ (B := fixed ℕ) (hval j))
    have htail := legal_tail_plot (t := t) (V := V) P (fun _ => hval i + 1) (internalConst _ (B := fixed ℕ) (hval i + 1))
    have hZ_plot : C.zoneSpace.plot (I := P) (fun x => Law.code (Z x).zone) :=
      legal_preimage_fixed_plot (inj (t := t) V i) (legal_subSup_plot hfan htail)
    obtain ⟨ej, hej⟩ := internal_eval₂ (internalId (t.Hand Ω)) (internalConst (t.Hand Ω) j)
    have hTj_plot : C.zoneSpace.plot (I := P) (fun x => Law.code (T (ieval x j)).zone) := by
      have h1 := s.leg P ej; convert h1 using 1; funext x; rw [← congrFun hej x]
    have hWV := κ.allWire.legal_all V.wire P
    have hsupV := legal_subSup_plot hTj_plot hZ_plot
    obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ hWV hsupV
    exact approx_sub ⟨u1, hu1⟩ (approx_const (t.Hand Ω) (C.length V.den))
  have ha1 := approx_through_fan s.leg ‹Testable (t.Hand Ω)› (fun _ => A) (internalConst _ A)
    (fun x => x) (internalId _) (fun _ => hval i + 1) (fun _ => hval j)
    (internalConst _ (B := fixed ℕ) (hval i + 1)) (internalConst _ (B := fixed ℕ) (hval j))
  have ha2 := approx_through_fan s.leg ‹Testable (t.Hand Ω)› (fun _ => A) (internalConst _ A)
    (fun x => x) (internalId _) (fun _ => hval i) (fun _ => hval j)
    (internalConst _ (B := fixed ℕ) (hval i)) (internalConst _ (B := fixed ℕ) (hval j))
  have ha3 := approx_through_fan s.leg ‹Testable (t.Hand Ω)› (fun _ => A) (internalConst _ A)
    (fun x => x) (internalId _) (fun _ => hval i + 1) (fun _ => hval j + 1)
    (internalConst _ (B := fixed ℕ) (hval i + 1)) (internalConst _ (B := fixed ℕ) (hval j + 1))
  have ha4 := approx_through_fan s.leg ‹Testable (t.Hand Ω)› (fun _ => A) (internalConst _ A)
    (fun x => x) (internalId _) (fun _ => hval i) (fun _ => hval j + 1)
    (internalConst _ (B := fixed ℕ) (hval i)) (internalConst _ (B := fixed ℕ) (hval j + 1))
  have ha5 := approx_through_fan s.leg ‹Testable (t.Hand Ω)› (fun _ => toggleMat t i j A) (internalConst _ _)
    (fun x => x) (internalId _) (fun _ => hval i + 1) (fun _ => hval j + 1)
    (internalConst _ (B := fixed ℕ) (hval i + 1)) (internalConst _ (B := fixed ℕ) (hval j + 1))
  unfold probe
  refine le_trans (b := ErXtrClean.ravg (fun x : t.Hand Ω => (T (ieval x j) ⊔ Z x).dim)) ?_ ?_
  · rw [ravg_fresh j hT_x_app]
    have hrew : (fun x : t.Hand Ω => ErXtrClean.ravg (fun y : Ω => (T (ieval (fresh x j y) j) ⊔ Z (fresh x j y)).dim)) =
        fun x => ErXtrClean.ravg (fun y : Ω => (T y ⊔ Z x).dim) :=
      funext fun x => congrArg ErXtrClean.ravg (funext fun y => by rw [fresh_hit, hZ_fresh])
    rw [hrew]
    have hpair_T : ∃ u, Approx (I := ProdObj (t.Hand Ω) Ω) (fun p => (T (right p) ⊔ Z (left p)).dim) u := by
      let P : Probe := ⟨ProdObj (t.Hand Ω) Ω, testable_prod ‹Testable (t.Hand Ω)› ‹Testable Ω›⟩
      have hfan := legal_fan_plot s.leg P (fun _ => A) (internalConst _ A)
        (fun p => left p) in_left (fun _ => hval j) (internalConst _ (B := fixed ℕ) (hval j))
      have htail := legal_tail_plot (t := t) (V := V) P (fun _ => hval i + 1) (internalConst _ (B := fixed ℕ) (hval i + 1))
      have hZ_plot : C.zoneSpace.plot (I := P) (fun p => Law.code (Z (left p)).zone) :=
        legal_preimage_fixed_plot (inj (t := t) V i) (legal_subSup_plot hfan htail)
      obtain ⟨uR, huR⟩ := in_right (I := t.Hand Ω) (J := Ω)
      have hT_plot : C.zoneSpace.plot (I := P) (fun p => Law.code (T (right p)).zone) := by
        have h1 := s.leg P uR; convert h1 using 1; funext p; rw [congrFun huR p]
      have hWV := κ.allWire.legal_all V.wire P
      have hsupV := legal_subSup_plot hT_plot hZ_plot
      obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ hWV hsupV
      exact approx_sub ⟨u1, hu1⟩ (approx_const P.obj (C.length V.den))
    have hr_pair := approx_ravg_of_pair (f := fun x y => (T y ⊔ Z x).dim) hpair_T
    have hlhs : V.dim / 2 - 2 * ε + (ErXtrClean.ravg (fun x : t.Hand Ω => through (fan A (fun k => T (ieval x k)) (hTx x) (hval j)) (hval i + 1)) -
        ErXtrClean.ravg (fun x : t.Hand Ω => through (fan A (fun k => T (ieval x k)) (hTx x) (hval j)) (hval i))) / 2 =
        ErXtrClean.ravg (fun x : t.Hand Ω => V.dim / 2 - 2 * ε + (Z x).dim / 2) := by
      have ha1' : ∃ u, Approx (I := t.Hand Ω) (fun x => through (fan A (fun k => T (ieval x k)) (hTx x) (hval j)) (hval i + 1)) u := ha1
      have ha2' : ∃ u, Approx (I := t.Hand Ω) (fun x => through (fan A (fun k => T (ieval x k)) (hTx x) (hval j)) (hval i)) u := ha2
      have hZ_app : ∃ u, Approx (I := t.Hand Ω) (fun x => (Z x).dim / 2) u := by
        obtain ⟨u, hu⟩ := approx_div 2 (approx_sub ha1' ha2')
        exact ⟨u, fun x => by dsimp only; rw [← jump]; exact hu x⟩
      symm
      rw [ravg_add (approx_const (t.Hand Ω) (V.dim / 2 - 2 * ε)) hZ_app, ravg_const]
      congr 1
      rw [← ravg_sub ha1' ha2', ← ravg_div 2 (approx_sub ha1' ha2')]
      congr 1; funext x; rw [jump]
    rw [hlhs]
    refine ravg_mono (approx_add (approx_const _ _) (approx_div 2 (approx_sub ha1 ha2) |> fun h => by
      obtain ⟨u, hu⟩ := h; exact ⟨u, fun x => by dsimp only; rw [← jump]; exact hu x⟩)) hr_pair fun x => s.sup (Z x)
  · rw [← ravg_sub ha3 ha4, ← ravg_sub ha5 ha1, ← ravg_add (approx_sub ha3 ha4) (approx_sub ha5 ha1)]
    refine ravg_mono hT_x_app (approx_add (approx_sub ha3 ha4) (approx_sub ha5 ha1)) fun x => ?_
    exact corner A (fun k => T (ieval x k)) (hTx x) i j

theorem Tilt.dim_goal (t : Tilt G) (V : C.Obj) : (t.Goal V).dim = t.M * V.dim := by
  have h1 : (t.Goal V).dim = (⊤ : (t.Goal V).Sub).dim := rfl
  have htop : (⊤ : (t.Goal V).Sub) = subPi t.smRow (HXSysGlobal.Obj.legal_const V) (fun _ => ⊤) (legalFam_const_sub ⊤) := by
    apply le_antisymm
    · apply Sub.cut5_zone_le.mp; apply subzone_top; intro p hp
      have hW : LegalFam (fun _ : t.Row => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
      exact (C.repr_pi (s := ⊤) t.smRow t.smRow hW (legalFam_const_sub ⊤) p).mpr fun i => (pi_num_mem t.smRow V p).mp hp i
    · exact le_top
  rw [h1, htop, subPi_dim, hsum_const t.smRow, card_fin]; rfl

set_option maxHeartbeats 600000 in
theorem input_dim [HFinite (t.Hand Ω)] [Nonempty (t.Hand Ω)] [Testable (t.Hand Ω)]
    (T : Ω → V.Sub) (hT : LegalFam (fun w => (T w).zone)) :
    ErXtrClean.ravg (fun x : t.Hand Ω => (subPi t.smCol (HXSysGlobal.Obj.legal_const V) (fun k => T (ieval x k))
      (fun P u => by
        obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
        have h1 := hT P w; convert h1 using 1; funext p; rw [← congrFun hw p])).dim) =
      2 * t.M * ErXtrClean.ravg (fun w => (T w).dim) := by
  refine (congrArg ErXtrClean.ravg (funext fun x => subPi_dim _ _ _ _)).trans ?_
  have hpair : ∃ u, Approx (I := ProdObj t.Col (t.Hand Ω)) (fun p => (T (ieval (right p) (left p))).dim) u := by
    let P : Probe := ⟨ProdObj t.Col (t.Hand Ω), testable_prod (small_testable t.smCol) ‹Testable (t.Hand Ω)›⟩
    obtain ⟨ev, hev⟩ := internal_eval₂ (in_right (I := t.Col) (J := t.Hand Ω)) (in_left (I := t.Col) (J := t.Hand Ω))
    have hleg : C.zoneSpace.plot (I := P) (fun p => Law.code (T (ieval (right p) (left p))).zone) := by
      have heq : (fun p : P => Law.code (T (ieval (right p) (left p))).zone) =
          fun p : P => Law.code (T (ieval ev p)).zone := funext fun p => by rw [← congrFun hev p]
      rw [heq]; exact hT P ev
    have hWV := κ.allWire.legal_all V.wire P
    obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ hWV hleg
    exact approx_sub ⟨u1, hu1⟩ (approx_const P.obj (C.length V.den))
  rw [← ravg_hsum_comm (f := fun k x => (T (ieval x k)).dim) t.smCol hpair]
  have hc : (fun k : t.Col => ErXtrClean.ravg (fun x : t.Hand Ω => (T (ieval x k)).dim)) =
      fun _ => ErXtrClean.ravg (fun w => (T w).dim) :=
    funext fun k => @ravg_coord G t.Col Ω ⟨t.smCol.1⟩ ‹HFinite Ω› ‹Nonempty Ω› k (fun w => (T w).dim)
      (approx_dim_of_legal ‹Testable Ω› hT)
  rw [hc, hsum_const t.smCol, t.count]

theorem hfinite_coin : HFinite Coin :=
  ⟨(finiteAt (fixedTok Bool Stage.first)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

theorem nonempty_coin : Nonempty Coin := ⟨std true⟩

theorem hfinite_mat (t : Tilt G) : HFinite t.Mat := by
  haveI : HFinite Coin := hfinite_coin
  haveI : HFinite (Arr t.Row Coin) := arr_finite
  exact arr_finite

theorem nonempty_mat (t : Tilt G) : Nonempty t.Mat := by
  haveI : Nonempty Coin := nonempty_coin
  haveI : Nonempty (Arr t.Row Coin) := arr_nonempty
  exact arr_nonempty

theorem Stable.rank [Testable (t.Hand Ω)] [Testable t.Mat] {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    haveI : HFinite t.Mat := hfinite_mat t
    haveI : Nonempty t.Mat := nonempty_mat t
    t.M * (V.dim - 2 * (2 * ε)) - 4 * t.B * V.dim ≤
      ErXtrClean.ravg (fun A : t.Mat => ErXtrClean.ravg (fun x : t.Hand Ω =>
        ((fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V) (fun k => T (ieval x k))
          (fun P u => by
            obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
            have h1 := s.leg P w; convert h1 using 1; funext p; rw [← congrFun hw p]))).dim)) := by
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  haveI : HFinite t.Mat := hfinite_mat t
  haveI : Nonempty t.Mat := nonempty_mat t
  haveI : HFinite (ProdObj t.Mat (t.Hand Ω)) := finite_prod
  haveI : Nonempty (ProdObj t.Mat (t.Hand Ω)) := ⟨zip (nonempty_mat t).some arr_nonempty.some⟩
  let hTx (x : t.Hand Ω) : LegalFam (fun k => (T (ieval x k)).zone) := fun P u => by
    obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
    have h1 := s.leg P w; convert h1 using 1; funext p; rw [← congrFun hw p]
  have hprobe_pair (i j : Hy ℕ) :
      ∃ u, Approx (I := ProdObj t.Mat (t.Hand Ω))
        (fun p => through (fan (left p) (fun k => T (ieval (right p) k)) (hTx (right p)) j) i) u :=
    approx_through_fan s.leg (testable_prod ‹Testable t.Mat› ‹Testable (t.Hand Ω)›)
      left in_left right in_right (fun _ => i) (fun _ => j)
      (internalConst _ (B := fixed ℕ) i) (internalConst _ (B := fixed ℕ) j)
  have hprobe_A (i j : Hy ℕ) : ∃ u, Approx (I := t.Mat) (fun A => probe T s.leg A i j) u :=
    approx_ravg_of_pair (f := fun A x => through (fan A (fun k => T (ieval x k)) (hTx x) j) i) (hprobe_pair i j)
  have hprobe_x (A : t.Mat) (i j : Hy ℕ) :
      ∃ u, Approx (I := t.Hand Ω) (fun x => through (fan A (fun k => T (ieval x k)) (hTx x) j) i) u :=
    approx_slice_left (f := fun A x => through (fan A (fun k => T (ieval x k)) (hTx x) j) i) (hprobe_pair i j) A
  have hr_app : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ i j, G.EqMod (ieval u (zip i j)) (ErXtrClean.ravg (fun A : t.Mat => probe T s.leg A i j)).val := by
    let Q0 := ProdObj (HFin (t.m + 1)) (HFin (2 * t.m + 1))
    have tQ0 : Testable Q0 := testable_prod
      (small_testable ⟨(finite_fin _).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add t.mod_m (mod_one G)⟩)
      (small_testable ⟨(finite_fin _).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add t.mod_2m (mod_one G)⟩)
    let P_all := ProdObj Q0 (ProdObj t.Mat (t.Hand Ω))
    have hP_all := approx_through_fan s.leg (testable_prod tQ0 (testable_prod ‹Testable t.Mat› ‹Testable (t.Hand Ω)›))
      (fun p => left (right p)) (internalComp in_left in_right)
      (fun p => right (right p)) (internalComp in_right in_right)
      (fun p => hval (left (left p))) (fun p => hval (right (left p)))
      (internalComp (hval_internal (t.m + 1)) (internalComp in_left in_left))
      (internalComp (hval_internal (2 * t.m + 1)) (internalComp in_right in_left))
    have hP_avg : ∃ u, Approx (I := Q0) (fun q => ErXtrClean.ravg (fun A : t.Mat => probe T s.leg A (hval (left q)) (hval (right q)))) u := by
      obtain ⟨u, hu⟩ := approx_ravg_of_pair (f := fun q ax =>
        through (fan (left ax) (fun k => T (ieval (right ax) k)) (hTx (right ax)) (hval (right q))) (hval (left q))) hP_all
      refine ⟨u, fun q => ?_⟩
      have hfq := ravg_prod (hprobe_pair (hval (left q)) (hval (right q)))
      simp only [left_zip, right_zip] at hfq
      dsimp only; unfold probe; rw [← hfq]; exact hu q
    obtain ⟨u0, hu0⟩ := hP_avg
    have hcl_i := hFinOfClamp_internal t.m
    have hcl_j := hFinOfClamp_internal (2 * t.m)
    obtain ⟨u, hu⟩ := internalComp ⟨u0, rfl⟩ (zip_internal (internalComp hcl_i in_left) (internalComp hcl_j in_right))
    refine ⟨u, fun i j => ?_⟩
    rw [← congrFun hu (zip i j), left_zip, right_zip]
    have hq := hu0 (zip (hFinOfClamp t.m i) (hFinOfClamp (2 * t.m) j))
    dsimp only at hq
    rw [left_zip, right_zip, hFinOfClamp_val, hFinOfClamp_val] at hq
    have htail_clamp (i : Hy ℕ) : t.tail V (min i t.m) = t.tail V i := by
      apply le_antisymm <;> (apply subPi_mono t.smRow (HXSysGlobal.Obj.legal_const V); intro k; split_ifs with h1 h2 h2)
      · exact le_rfl
      · exact (h2 (h1.trans_le (min_le_left i t.m))).elim
      · exact (h1 (lt_min h2 (hFin_val_lt k))).elim
      · exact le_rfl
      · exact le_rfl
      · exact (h2 (lt_min h1 (hFin_val_lt k))).elim
      · exact (h1 (h2.trans_le (min_le_left i t.m))).elim
      · exact le_rfl
    have hfan_clamp (A : t.Mat) (x : t.Hand Ω) (j : Hy ℕ) :
        fan (t := t) (V := V) A (fun k => T (ieval x k)) (hTx x) (min j (2 * t.m)) =
        fan (t := t) (V := V) A (fun k => T (ieval x k)) (hTx x) j := by
      apply le_antisymm <;> (apply subJoin_le t.smCol; intro k; split_ifs with h1)
      · exact fan_part (t := t) (V := V) A (fun k => T (ieval x k)) (hTx x) k (h1.trans_le (min_le_left j (2 * t.m)))
      · exact bot_le
      · exact fan_part (t := t) (V := V) A (fun k => T (ieval x k)) (hTx x) k (lt_min h1 (hFin_val_lt k))
      · exact bot_le
    have hp_eq (A : t.Mat) : probe T s.leg A (min i t.m) (min j (2 * t.m)) = probe T s.leg A i j := by
      unfold probe; congr 1; funext x; unfold through; rw [htail_clamp, hfan_clamp]
    simpa only [hp_eq] using hq
  refine le_trans (cone t (fun i j => ErXtrClean.ravg (fun A : t.Mat => probe T s.leg A i j))
    hr_app V.dim (2 * ε) (by linarith [s.nonneg]) ?_ ?_ ?_ ?_) ?_
  · intro i j
    refine ravg_nonneg (hprobe_A i j) fun A => ravg_nonneg (hprobe_x A i j) fun x => subLeak_nonneg _ _
  · intro j
    refine ravg_mono (hprobe_A t.m j) (hprobe_A t.m (2 * t.m)) fun A =>
      ravg_mono (hprobe_x A t.m j) (hprobe_x A t.m (2 * t.m)) fun x =>
        subLeak_mono_left (fan_cap A _ _ j) _
  · intro i hi j
    obtain ⟨i, rfl⟩ := hFin_of_lt hi
    constructor
    · rw [sub_nonneg]
      refine ravg_mono (hprobe_A (hval i) j) (hprobe_A (hval i + 1) j) fun A =>
        ravg_mono (hprobe_x A (hval i) j) (hprobe_x A (hval i + 1) j) fun x => by
          have h := jump (fan A (fun k => T (ieval x k)) (hTx x) j) i
          linarith [sub_dim_nonneg (line (fan A (fun k => T (ieval x k)) (hTx x) j) i)]
    · rw [← ravg_sub (hprobe_A (hval i + 1) j) (hprobe_A (hval i) j), ← ravg_const t.Mat V.dim]
      refine ravg_mono (approx_sub (hprobe_A (hval i + 1) j) (hprobe_A (hval i) j)) (approx_const _ _) fun A => ?_
      unfold probe; rw [← ravg_sub (hprobe_x A (hval i + 1) j) (hprobe_x A (hval i) j), ← ravg_const (t.Hand Ω) V.dim]
      refine ravg_mono (approx_sub (hprobe_x A (hval i + 1) j) (hprobe_x A (hval i) j)) (approx_const _ _) fun x => ?_
      rw [jump]; exact sub_dim_le _
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := hFin_of_lt hi
    obtain ⟨j, rfl⟩ := hFin_of_lt hj
    have hre := ravg_reindex (toggleArr t i j) (toggleArr_bij t i j) (hprobe_A (hval i + 1) (hval j + 1))
    simp_rw [toggleArr_eval] at hre
    have htoggle_app : ∃ u, Approx (I := t.Mat) (fun A => probe T s.leg (toggleMat t i j A) (hval i + 1) (hval j + 1)) u := by
      obtain ⟨u, hu⟩ := hprobe_A (hval i + 1) (hval j + 1)
      obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨toggleArr t i j, rfl⟩
      exact ⟨w, fun A => by rw [← congrFun hw A, toggleArr_eval]; exact hu _⟩
    have hlhs : V.dim / 2 - 2 * ε + (ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i + 1) (hval j)) -
        ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i) (hval j))) / 2 =
        ErXtrClean.ravg (fun A : t.Mat => V.dim / 2 - 2 * ε + (probe (t := t) T s.leg A (hval i + 1) (hval j) -
          probe (t := t) T s.leg A (hval i) (hval j)) / 2) := by
      rw [← ravg_sub (hprobe_A (hval i + 1) (hval j)) (hprobe_A (hval i) (hval j)),
        ← ravg_div 2 (approx_sub (hprobe_A (hval i + 1) (hval j)) (hprobe_A (hval i) (hval j)))]
      symm
      rw [ravg_add (approx_const t.Mat (V.dim / 2 - 2 * ε))
          (approx_div 2 (approx_sub (hprobe_A (hval i + 1) (hval j)) (hprobe_A (hval i) (hval j)))),
        ravg_const]
    have hrhs : (ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i + 1) (hval j + 1)) -
        ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i) (hval j + 1))) +
        (ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i + 1) (hval j + 1)) -
        ErXtrClean.ravg (fun A : t.Mat => probe (t := t) T s.leg A (hval i + 1) (hval j))) =
        ErXtrClean.ravg (fun A : t.Mat => (probe (t := t) T s.leg A (hval i + 1) (hval j + 1) - probe (t := t) T s.leg A (hval i) (hval j + 1)) +
          (probe (t := t) T s.leg (toggleMat t i j A) (hval i + 1) (hval j + 1) - probe (t := t) T s.leg A (hval i + 1) (hval j))) := by
      conv_lhs => rhs; lhs; rw [← hre]
      rw [← ravg_sub (hprobe_A (hval i + 1) (hval j + 1)) (hprobe_A (hval i) (hval j + 1)),
        ← ravg_sub htoggle_app (hprobe_A (hval i + 1) (hval j)),
        ← ravg_add (approx_sub (hprobe_A (hval i + 1) (hval j + 1)) (hprobe_A (hval i) (hval j + 1)))
          (approx_sub htoggle_app (hprobe_A (hval i + 1) (hval j)))]
    rw [hlhs, hrhs]
    refine ravg_mono
      (approx_add (approx_const _ _) (approx_div 2 (approx_sub (hprobe_A (hval i + 1) (hval j)) (hprobe_A (hval i) (hval j)))))
      (approx_add (approx_sub (hprobe_A (hval i + 1) (hval j + 1)) (hprobe_A (hval i) (hval j + 1)))
        (approx_sub htoggle_app (hprobe_A (hval i + 1) (hval j))))
      fun A => s.shift A i j
  · apply le_of_eq; congr 1; funext A; unfold probe; congr 1; funext x
    rw [final_rank, fan_last (t := t) (V := V) A _ (hTx x)]

theorem Stable.cost_bound [Testable (t.Hand Ω)] [Testable t.Mat] {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε) :
    haveI : HFinite (t.Hand Ω) := arr_finite
    haveI : Nonempty (t.Hand Ω) := arr_nonempty
    haveI : HFinite t.Mat := hfinite_mat t
    haveI : Nonempty t.Mat := nonempty_mat t
    ErXtrClean.ravg (fun A : t.Mat => ErXtrClean.ravg (fun x : t.Hand Ω =>
      cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V) (fun k => T (ieval x k))
        (fun P u => by
          obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
          have h1 := s.leg P w; convert h1 using 1; funext p; rw [← congrFun hw p])))) ≤
      8 * t.B * V.dim + 10 * t.M * ε := by
  haveI : HFinite (t.Hand Ω) := arr_finite
  haveI : Nonempty (t.Hand Ω) := arr_nonempty
  haveI : HFinite t.Mat := hfinite_mat t
  haveI : Nonempty t.Mat := nonempty_mat t
  let hTx (x : t.Hand Ω) : LegalFam (fun k => (T (ieval x k)).zone) := fun P u => by
    obtain ⟨w, hw⟩ := internalComp (internal_eval x) ⟨u, rfl⟩
    have h1 := s.leg P w; convert h1 using 1; funext p; rw [← congrFun hw p]
  have him_pair : ∃ u, Approx (I := ProdObj t.Mat (t.Hand Ω))
      (fun p => ((fold V (left p)).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => T (ieval (right p) k)) (hTx (right p)))).dim) u := by
    obtain ⟨u, hu⟩ := approx_through_fan s.leg (testable_prod ‹Testable t.Mat› ‹Testable (t.Hand Ω)›)
      left in_left right in_right (fun _ => t.m) (fun _ => 2 * t.m)
      (internalConst _ (B := fixed ℕ) t.m) (internalConst _ (B := fixed ℕ) (2 * t.m))
    exact ⟨u, fun p => by
      have hp := hu p; dsimp only at hp ⊢
      rw [final_rank, fan_last (t := t) (V := V) (left p) (fun k => T (ieval (right p) k)) (hTx (right p))] at hp
      exact hp⟩
  have hin_app : ∃ u, Approx (I := t.Hand Ω) (fun x => (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => T (ieval x k)) (hTx x)).dim) u := by
    have hpair : ∃ u, Approx (I := ProdObj t.Col (t.Hand Ω)) (fun p => (T (ieval (right p) (left p))).dim) u := by
      let P : Probe := ⟨ProdObj t.Col (t.Hand Ω), testable_prod (small_testable t.smCol) ‹Testable (t.Hand Ω)›⟩
      obtain ⟨ev, hev⟩ := internal_eval₂ (in_right (I := t.Col) (J := t.Hand Ω)) (in_left (I := t.Col) (J := t.Hand Ω))
      have hleg : C.zoneSpace.plot (I := P) (fun p => Law.code (T (ieval (right p) (left p))).zone) := by
        have h1 := s.leg P ev; convert h1 using 1; funext p; rw [← congrFun hev p]
      obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ (κ.allWire.legal_all V.wire P) hleg
      exact approx_sub ⟨u1, hu1⟩ (approx_const P.obj (C.length V.den))
    obtain ⟨u, hu⟩ := approx_hsum_right (f := fun k x => (T (ieval x k)).dim) t.smCol hpair
    exact ⟨u, fun x => by dsimp only; rw [subPi_dim]; exact hu x⟩
  have hcost_eq (A : t.Mat) :
      ErXtrClean.ravg (fun x : t.Hand Ω => cost (fold V A) (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
        (fun k => T (ieval x k)) (hTx x))) =
      (2 * t.M * ErXtrClean.ravg (fun w => (T w).dim) -
        ErXtrClean.ravg (fun x : t.Hand Ω => ((fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
          (fun k => T (ieval x k)) (hTx x))).dim)) +
      (t.M * V.dim -
        ErXtrClean.ravg (fun x : t.Hand Ω => ((fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
          (fun k => T (ieval x k)) (hTx x))).dim)) := by
    have himA := approx_slice_left (f := fun A x => ((fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
      (fun k => T (ieval x k)) (hTx x))).dim) him_pair A
    unfold cost
    rw [ravg_add (approx_sub hin_app himA) (approx_sub (approx_const _ _) himA),
      ravg_sub hin_app himA, ravg_sub (approx_const _ _) himA, ravg_const, t.dim_goal V, input_dim T s.leg]
  simp_rw [hcost_eq]
  have him_A := approx_ravg_of_pair (f := fun A x => ((fold V A).image (subPi t.smCol (HXSysGlobal.Obj.legal_const V)
    (fun k => T (ieval x k)) (hTx x))).dim) him_pair
  rw [ravg_add (approx_sub (approx_const _ _) him_A) (approx_sub (approx_const _ _) him_A),
    ravg_sub (approx_const _ _) him_A, ravg_sub (approx_const _ _) him_A, ravg_const, ravg_const]
  linarith only [s.rank (t := t), mul_le_mul_of_nonneg_left s.upper t.M_pos.le]

end Rank

end DitherCore

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
