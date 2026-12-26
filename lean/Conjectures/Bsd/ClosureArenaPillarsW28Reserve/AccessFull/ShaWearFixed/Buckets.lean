import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Ported for Goldbach-Proofs by BSD-upstreamport.
Source: openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
  `OAI/NumberTheory/ShaFiniteness/Gauge/Buckets.lean` (`bucketStd`, `bucket`) and the
  internal arrow composition `icomp` used by `Gauge/Ramp.lean`.

# Hyperfinite buckets over the merged germ kit

Copied without change from the workspace chain `ShaInitialWear.TiltAndBuckets`
(`bucketStd`, `bucket`, `arrComp`) so that the `ShaWearFixed` chain depends on merged
mirror modules only.
-/

noncomputable section

namespace Conjectures.Bsd.ShaWearFixed.Buckets

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

/-- Equal-interval bucket assignment `Fin k → Fin N` (verbatim `bucketStd`). -/
def bucketStd (N : ℕ) [NeZero N] (k : ℕ) (j : Fin k) : Fin N :=
  ⟨j.val * N / k, by
    have hk : 0 < k := Fin.pos j
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm N k]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos N)⟩


/-! ## Pure-germ hyperfinite bucket map (zero `W1.std` with free vars) -/

/-- Pure-germ hyperfinite bucket arrow `HFin k ⟶ᵢ HFin (std N)`. -/
def bucket (N : ℕ) [NeZero N] (k : Hy ℕ) : Arr (HFin k) (HFin (std N)) := by
  classical
  let s := support (germEquiv ℕ k)
  let kv := (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose
  have hk : GermKit.g s kv = germEquiv ℕ k :=
    (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose_spec
  have hH1 : (HFin k).token = GermKit.g s (fun m => Fin (kv m)) := by
    rw [HFin, Obj.token_ofToken, ← hk]; rfl
  have hH2 : (HFin (std N)).token = GermKit.g s (fun _ => Fin N) := by
    rw [HFin, Obj.token_ofToken]
    exact Subtype.ext rfl
  have hArr : (Arr (HFin k) (HFin (std N))).token =
      GermKit.g s (fun m => Fin (kv m) → Fin N) := by
    rw [Arr, obj₂, Obj.token_ofToken, hH1, hH2]; rfl
  let d := pay s (fun m => bucketStd N (kv m))
  exact fromPayload _ d ((tok_pay ..).trans hArr.symm)

/-- Pure-germ arrow composition `A ⟶ᵢ B` and `B ⟶ᵢ C` (used for `icomp (bucket ..) (hpGet ..)`). -/
def arrComp {A B C : Obj.{0}} (f : Arr B C) (g : Arr A B) : Arr A C := by
  classical
  let s := (support A.token).joint ((support B.token).joint ((support C.token).joint
    ((support (payload f)).joint (support (payload g)))))
  let α := (support_le (d := A.token) (j := s) (Stage.le_joint_left ..)).choose
  have hA : GermKit.g s α = A.token :=
    (support_le (d := A.token) (j := s) (Stage.le_joint_left ..)).choose_spec
  let β := (support_le (d := B.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  have hB : GermKit.g s β = B.token :=
    (support_le (d := B.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  let γ := (support_le (d := C.token) (j := s) ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))).choose
  have hC : GermKit.g s γ = C.token :=
    (support_le (d := C.token) (j := s) ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))).choose_spec
  let fv := (support_le (d := payload f) (j := s) ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))).choose
  have hf : GermKit.g s fv = payload f :=
    (support_le (d := payload f) (j := s) ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))).choose_spec
  let gv := (support_le (d := payload g) (j := s) ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))).choose
  have hg : GermKit.g s gv = payload g :=
    (support_le (d := payload g) (j := s) ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))).choose_spec
  have hf' : ∀ᶠ m in base s, (fv m).type = (β m → γ m) := by
    have := (tok_payload f).trans (by rw [Arr, obj₂, Obj.token_ofToken, ← hB, ← hC, GermKit.G.map₂_g])
    rw [← hf] at this; exact geq.mp this
  have hg' : ∀ᶠ m in base s, (gv m).type = (α m → β m) := by
    have := (tok_payload g).trans (by rw [Arr, obj₂, Obj.token_ofToken, ← hA, ← hB, GermKit.G.map₂_g])
    rw [← hg] at this; exact geq.mp this
  let d := GermKit.g s (fun m =>
    if h : (fv m).type = (β m → γ m) ∧ (gv m).type = (α m → β m) then
      (⟨α m → γ m, fun a => (cast h.1 (fv m).val) ((cast h.2 (gv m).val) a)⟩ : D.{0})
    else ⟨Unit, ()⟩)
  have hd : tok d = (Arr A C).token := by
    rw [Arr, obj₂, Obj.token_ofToken, ← hA, ← hC, GermKit.G.map₂_g]
    change tok (GermKit.g s _) = _
    rw [tok, GermKit.G.map_g]
    exact geq.mpr ((hf'.and hg').mono fun m hm => by dsimp only; rw [dite_eq_left hm])
  exact fromPayload _ d hd


end Conjectures.Bsd.ShaWearFixed.Buckets
