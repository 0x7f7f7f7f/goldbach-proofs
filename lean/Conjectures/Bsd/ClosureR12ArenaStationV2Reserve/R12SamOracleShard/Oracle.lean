import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP02OraclePartA2
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Adapted from InitialFixedIntegrator.OracleReadyAdapter for the merged p691 provider.
Unconditional zero-assumption transport of `OraclePlateProof.Run.oracle_ready`
(`O06cOracleReady.lean`, preserving `u ⊆ w` and `★(m ∈ s)` verbatim) onto
`Conjectures.Bsd.ShaInitialV2.W2.Oracle.Ready` (`W2bLawRichOracle.lean`).

Zero `p283`, zero placeholders, pure standard axioms.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.R12SamOracleShard.Oracle

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2.W1 (horizonH horizonN)
open Conjectures.Bsd.OraclePlateProof.PlaneExt (hyPred₃ hyPred₃_iff)

/-! ## 1. Exact horizon and parameter equality -/

private theorem hHorizonN_eq :
    Conjectures.Bsd.OraclePlateProof.PlaneExt.hHorizonN = horizonN := by
  change hyMap (fun i => max i (horizonCount i)) (germ Stage.first fun s => s.head.idx) =
    germ Stage.first (fun s => max s.head.idx (horizonCount s.head.idx))
  rw [hyMap_germ]

private theorem hHorizonH_eq :
    Conjectures.Bsd.OraclePlateProof.PlaneExt.hHorizonH = horizonH := by
  change hnatToReal Conjectures.Bsd.OraclePlateProof.PlaneExt.hHorizonN = hnatToReal horizonN
  rw [hHorizonN_eq]

private theorem width_eq :
    Conjectures.Bsd.OraclePlateProof.Oracle.width =
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.width := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.width Conjectures.Bsd.ShaInitialV2.W2.Oracle.width
  rw [hHorizonH_eq]

private theorem precision_eq :
    Conjectures.Bsd.OraclePlateProof.Oracle.precision =
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.precision := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.precision
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.precision
  rw [hHorizonH_eq]

private theorem ceiling_eq :
    Conjectures.Bsd.OraclePlateProof.Oracle.ceiling =
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.ceiling := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.ceiling
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.ceiling
  rw [precision_eq]

private theorem box_iff (x : Hy ℝ) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Box x ↔
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Box x := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.Box Conjectures.Bsd.ShaInitialV2.W2.Oracle.Box
  rw [precision_eq, ceiling_eq]

private theorem wins_iff (x y : Hy ℝ) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Wins x y ↔
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Wins x y := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.Wins Conjectures.Bsd.ShaInitialV2.W2.Oracle.Wins
  rw [precision_eq]

/-! ## 2. Exact `Ticket` / `World` / `Reader` / `Form` equivalences -/

private def ticketEquiv :
    Conjectures.Bsd.OraclePlateProof.Oracle.Ticket ≃
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Ticket where
  toFun t := ⟨t.code⟩
  invFun t := ⟨t.code⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def worldEquiv :
    Conjectures.Bsd.OraclePlateProof.Oracle.World ≃
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.World where
  toFun := Finset.map ticketEquiv.toEmbedding
  invFun := Finset.map ticketEquiv.symm.toEmbedding
  left_inv s := by ext t; simp
  right_inv s := by ext t; simp

private def readerEquiv :
    Conjectures.Bsd.OraclePlateProof.Oracle.Reader ≃ₗ[ℝ]
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader where
  toFun r w := r (worldEquiv.symm w)
  invFun r w := r (worldEquiv w)
  left_inv r := by funext w; simp
  right_inv r := by funext w; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def formEquiv :
    Conjectures.Bsd.OraclePlateProof.Oracle.Form ≃ₗ[ℝ]
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Form where
  toFun φ := φ.comp readerEquiv.symm.toLinearMap
  invFun φ := φ.comp readerEquiv.toLinearMap
  left_inv φ := by ext r; simp
  right_inv φ := by ext r; simp
  map_add' _ _ := by ext r; simp
  map_smul' _ _ := by ext r; simp

private def menuPredEquiv :
    (Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop) ≃
    (Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader → Prop) where
  toFun m r := m (readerEquiv.symm r)
  invFun m r := m (readerEquiv r)
  left_inv m := by funext r; simp
  right_inv m := by funext r; simp

private theorem supports_mono_W
    {σ : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Form}
    {P Q : Conjectures.Bsd.ShaInitialV2.W2.Oracle.World → Prop}
    (h : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Supports σ P)
    (hPQ : ∀ w, P w → Q w) :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Supports σ Q :=
  ⟨h.const, fun f B hb hp => h.positive f B hb (fun w hw => hp w (hPQ w hw))⟩

private theorem supports_formEquiv
    {σ : Conjectures.Bsd.OraclePlateProof.Oracle.Form}
    {P : Conjectures.Bsd.OraclePlateProof.Oracle.World → Prop} :
    Conjectures.Bsd.OraclePlateProof.Oracle.Supports σ P →
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Supports (formEquiv σ)
      (fun w => P (worldEquiv.symm w)) := by
  intro h
  refine ⟨fun x => h.const x, fun f B hb hp => h.positive (readerEquiv.symm f) B ?_ ?_⟩
  · intro w; exact hb (worldEquiv w)
  · intro w hw; exact hp (worldEquiv w) (by simpa using hw)

private theorem fits_eq_iff {α : Type} (s : Hy (Finset α)) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Fits s ↔
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Fits s := by
  unfold Conjectures.Bsd.OraclePlateProof.Oracle.Fits
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Fits
    Conjectures.Bsd.OraclePlateProof.Oracle.rcard
  rw [hHorizonH_eq]

private theorem fits_map_equiv {α β : Type} (e : α ≃ β) (s : Hy (Finset α)) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Fits s ↔
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Fits (hyMap (Finset.map e.toEmbedding) s) := by
  rw [fits_eq_iff]
  unfold Conjectures.Bsd.ShaInitialV2.W2.Oracle.Fits
  have hcard : hyMap Finset.card (hyMap (Finset.map e.toEmbedding) s) = hyMap Finset.card s := by
    obtain ⟨j, a, rfl⟩ := hy_single_germ s
    simp only [hyMap_germ, Finset.card_map]
  rw [hcard]

/-! ## 3. Payload and evaluation helpers (self-contained) -/

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G GermKit.D.{0})
    (hd : GermKit.tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem germ_eq_of_pay_fixed {α : Type} {x : fixed α} {j : Stage}
    {xv : Sample → α} (hx : payload x = GermKit.pay j xv) :
    (x : Hy α) = germ j xv := by
  apply (germEquiv α).injective
  rw [show germEquiv α (germ j xv) = GermKit.g j xv from (germEquiv α).apply_symm_apply _]
  apply (GermKit.payCEquiv α).injective
  apply Subtype.ext
  exact hx

private theorem germ_reidx_local {α : Type*} (j k : Stage) (h : j ≤ k) (v : Sample → α) :
    germ j v = germ k (fun s => v (Reidx.grow h s)) :=
  Conjectures.Bsd.OraclePlateProof.PlaneExt.germ_reidx j k h v

private theorem first_le (j : Stage) : Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim .first x.head, 0⟩,
    Filter.Eventually.of_forall fun _ => by
      simp [trim, Stage.first, Stage.bare, Plane.trim, Plane.Stage.at, Plane.Stage.first]⟩

private theorem fixed_tok (α : Type) :
    (fixed α).token = GermKit.g Stage.first (fun _ => α) := rfl

private theorem read_tok_P :
    Conjectures.Bsd.OraclePlateProof.Oracle.Read.token =
    GermKit.g Stage.first (fun _ => Conjectures.Bsd.OraclePlateProof.Oracle.Reader) := by
  rw [Conjectures.Bsd.OraclePlateProof.Oracle.Read, Arr, obj₂, Obj.token_ofToken,
    fixed_tok, fixed_tok]; rfl

private theorem read_tok_W :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read.token =
    GermKit.g Stage.first (fun _ => Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader) := by
  rw [Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read, Arr, obj₂, Obj.token_ofToken,
    fixed_tok, fixed_tok]; rfl

private theorem menu_tok_P :
    Conjectures.Bsd.OraclePlateProof.Oracle.Menu.token =
    GermKit.g Stage.first (fun _ => Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop) := by
  rw [Conjectures.Bsd.OraclePlateProof.Oracle.Menu, IPred, Arr, obj₂, Obj.token_ofToken,
    read_tok_P, fixed_tok]; rfl

private theorem menu_tok_W :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu.token =
    GermKit.g Stage.first (fun _ => Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader → Prop) := by
  rw [Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu, IPred, Arr, obj₂, Obj.token_ofToken,
    read_tok_W, fixed_tok]; rfl

private def mkOfPay {A : Obj.{0}} {α : Type}
    (hA : A.token = GermKit.g Stage.first (fun _ => α)) (j : Stage) (v : Sample → α) :
    {x : A // payload x = GermKit.pay j v} :=
  ⟨fromPayload A (GermKit.pay j v) ((GermKit.tok_pay j v).trans
    ((GermKit.g_reidx (Reidx.grow (first_le j)) (fun _ => α)).trans hA.symm)),
    payload_fromPayload _ _⟩

private theorem g_eq_of_pay_eq {j1 j2 : Stage} {α : Type} {v1 v2 : Sample → α}
    (h : GermKit.pay j1 v1 = GermKit.pay j2 v2) :
    germ j1 v1 = germ j2 v2 := by
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hp : GermKit.pay j (fun s => v1 (r1 s)) = GermKit.pay j (fun s => v2 (r2 s)) :=
    (GermKit.pay_reidx r1 v1).trans (h.trans (GermKit.pay_reidx r2 v2).symm)
  rw [germ_reidx_local j1 j (Stage.le_joint_left j1 j2) v1,
      germ_reidx_local j2 j (Stage.le_joint_right j1 j2) v2]
  apply (germEquiv α).injective
  simp only [germ, Equiv.apply_symm_apply]
  apply GermKit.geq.mpr
  exact (GermKit.geq.mp hp).mono fun _ hs => GermKit.dyn_inj hs

private theorem pay_eq_of_g_eq {j1 j2 : Stage} {α : Type} {v1 v2 : Sample → α}
    (h : germ j1 v1 = germ j2 v2) :
    GermKit.pay j1 v1 = GermKit.pay j2 v2 := by
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  rw [← GermKit.pay_reidx r1 v1, ← GermKit.pay_reidx r2 v2]
  apply GermKit.geq.mpr
  rw [germ_reidx_local j1 j (Stage.le_joint_left j1 j2) v1,
      germ_reidx_local j2 j (Stage.le_joint_right j1 j2) v2] at h
  have hg : GermKit.g j (fun s => v1 (r1 s)) = GermKit.g j (fun s => v2 (r2 s)) := by
    simpa [germ] using congrArg (germEquiv α) h
  exact (GermKit.geq.mp hg).mono fun _ hs => congrArg (fun a : α => (⟨α, a⟩ : GermKit.D)) hs

private theorem ieval_const_pay {A B : Obj.{0}} {α β : Type}
    (hA : A.token = GermKit.g Stage.first (fun _ => α))
    (hB : B.token = GermKit.g Stage.first (fun _ => β))
    (f : Arr A B) (x : A) {j : Stage} {fv : Sample → α → β} {xv : Sample → α}
    (hf : payload f = GermKit.pay j fv)
    (hx : payload x = GermKit.pay j xv) :
    payload (ieval f x) = GermKit.pay j (fun k => fv k (xv k)) := by
  classical
  dsimp only [ieval]
  rw [payload_fromPayload]
  let pt := obj_pair_tok A B
  let j0 := pt.choose
  let α0 := pt.choose_spec.choose
  let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hB0 : B.token = GermKit.g j0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hF0 : (Arr A B).token = GermKit.g j0 (fun i => α0 i → β0 i) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA0, hB0]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF0)
  let rf0 := pf.choose
  let fv0 := pf.choose_spec.choose
  have hf0 : GermKit.pay rf0.stage fv0 = payload f := pf.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans (hA0.trans (GermKit.g_reidx rf0 α0).symm))
  let rx0 := px.choose
  let xv0 := px.choose_spec.choose
  have hx0 : GermKit.pay rx0.stage xv0 = payload x := px.choose_spec.choose_spec
  let m := rx0.stage.joint j
  let q0 : Reidx rx0.stage := Reidx.grow (Stage.le_joint_left rx0.stage j)
  let q : Reidx j := Reidx.grow (Stage.le_joint_right rx0.stage j)
  let rf : Reidx Stage.first := Reidx.grow (first_le j)
  have hα_eq : (fun k => α0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun _ => α) :=
    GermKit.geq.mp (by
      calc GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => α0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => α0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => α0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => α0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => α0 (rf0 k))
        _ = GermKit.g j0 α0 := GermKit.g_reidx rf0 α0
        _ = A.token := hA0.symm
        _ = GermKit.g Stage.first (fun _ => α) := hA
        _ = GermKit.g m (fun _ => α) := (GermKit.g_reidx (Reidx.grow (first_le m)) _).symm)
  have hβ_eq : (fun k => β0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun _ => β) :=
    GermKit.geq.mp (by
      calc GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => β0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => β0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => β0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => β0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => β0 (rf0 k))
        _ = GermKit.g j0 β0 := GermKit.g_reidx rf0 β0
        _ = B.token := hB0.symm
        _ = GermKit.g Stage.first (fun _ => β) := hB
        _ = GermKit.g m (fun _ => β) := (GermKit.g_reidx (Reidx.grow (first_le m)) _).symm)
  have hf_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))) → β0 (rf0 (rx0 (q0 k))), fv0 (rx0 (q0 k))⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α → β, fv (q k)⟩) :=
    GermKit.geq.mp (by
      calc GermKit.pay m (fun k => fv0 (rx0 (q0 k)))
          = GermKit.pay q0.stage (fun k => fv0 (rx0 (q0 k))) := rfl
        _ = GermKit.pay rx0.stage (fun k => fv0 (rx0 k)) :=
            GermKit.pay_reidx q0 (fun k => fv0 (rx0 k))
        _ = GermKit.pay rf0.stage fv0 := GermKit.pay_reidx rx0 fv0
        _ = payload f := hf0
        _ = GermKit.pay j fv := hf
        _ = GermKit.pay q.stage (fun k => fv (q k)) := (GermKit.pay_reidx q fv).symm
        _ = GermKit.pay m (fun k => fv (q k)) := rfl)
  have hx_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))), xv0 (q0 k)⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α, xv (q k)⟩) :=
    GermKit.geq.mp (by
      calc GermKit.pay m (fun k => xv0 (q0 k))
          = GermKit.pay q0.stage _ := rfl
        _ = GermKit.pay rx0.stage xv0 := GermKit.pay_reidx q0 xv0
        _ = payload x := hx0
        _ = GermKit.pay j xv := hx
        _ = GermKit.pay q.stage (fun k => xv (q k)) := (GermKit.pay_reidx q xv).symm
        _ = GermKit.pay m (fun k => xv (q k)) := rfl)
  change GermKit.pay rx0.stage (fun k => fv0 (rx0 k) (xv0 k)) = _
  rw [← GermKit.pay_reidx q0, ← GermKit.pay_reidx q]
  apply GermKit.geq.mpr
  refine ((hα_eq.and hβ_eq).and (hf_eq.and hx_eq)).mono fun k ⟨⟨hαk, hβk⟩, hfk, hxk⟩ => ?_
  have hd_app : ∀ {A1 B1 A2 B2 : Type} {f1 : A1 → B1} {f2 : A2 → B2} {a1 : A1} {a2 : A2},
      A1 = A2 → B1 = B2 →
      (⟨A1 → B1, f1⟩ : GermKit.D) = ⟨A2 → B2, f2⟩ →
      (⟨A1, a1⟩ : GermKit.D) = ⟨A2, a2⟩ →
      (⟨B1, f1 a1⟩ : GermKit.D) = ⟨B2, f2 a2⟩ := by
    rintro A1 B1 _ _ f1 f2 a1 a2 rfl rfl h1 h2
    rw [GermKit.dyn_inj h1, GermKit.dyn_inj h2]
  exact hd_app hαk hβk hfk hxk

private def readToP (f : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Read := by
  let pf := GermKit.exists_pay ((tok_payload f).trans read_tok_W)
  exact (mkOfPay read_tok_P pf.choose.stage
    (fun s => readerEquiv.symm (pf.choose_spec.choose s))).val

private def readToW (f : Conjectures.Bsd.OraclePlateProof.Oracle.Read) :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read := by
  let pf := GermKit.exists_pay ((tok_payload f).trans read_tok_P)
  exact (mkOfPay read_tok_W pf.choose.stage
    (fun s => readerEquiv (pf.choose_spec.choose s))).val

private theorem readToP_pay (f : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read) :
    ∃ (j : Stage) (fv : Sample → Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader),
      payload f = GermKit.pay j fv ∧
      payload (readToP f) = GermKit.pay j (fun s => readerEquiv.symm (fv s)) := by
  let pf := GermKit.exists_pay ((tok_payload f).trans read_tok_W)
  exact ⟨pf.choose.stage, pf.choose_spec.choose, pf.choose_spec.choose_spec.symm,
    payload_fromPayload _ _⟩

private theorem readToW_pay (f : Conjectures.Bsd.OraclePlateProof.Oracle.Read) :
    ∃ (j : Stage) (fv : Sample → Conjectures.Bsd.OraclePlateProof.Oracle.Reader),
      payload f = GermKit.pay j fv ∧
      payload (readToW f) = GermKit.pay j (fun s => readerEquiv (fv s)) := by
  let pf := GermKit.exists_pay ((tok_payload f).trans read_tok_P)
  exact ⟨pf.choose.stage, pf.choose_spec.choose, pf.choose_spec.choose_spec.symm,
    payload_fromPayload _ _⟩

private theorem readAsReader_readToP (f : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read) :
    Conjectures.Bsd.OraclePlateProof.Oracle.readAsReader (readToP f) =
    hyMap readerEquiv.symm (Conjectures.Bsd.ShaInitialV2.W2.Oracle.readAsReader f) := by
  obtain ⟨j, fv, hf, hfp⟩ := readToP_pay f
  let pfW := GermKit.exists_pay ((tok_payload f).trans read_tok_W)
  let pfP := GermKit.exists_pay ((tok_payload (readToP f)).trans read_tok_P)
  have hW : Conjectures.Bsd.ShaInitialV2.W2.Oracle.readAsReader f = germ j fv :=
    g_eq_of_pay_eq (pfW.choose_spec.choose_spec.trans hf)
  have hP : Conjectures.Bsd.OraclePlateProof.Oracle.readAsReader (readToP f) =
      germ j (fun s => readerEquiv.symm (fv s)) :=
    g_eq_of_pay_eq (pfP.choose_spec.choose_spec.trans hfp)
  rw [hW, hP, hyMap_germ]

private theorem readToP_readToW (f : Conjectures.Bsd.OraclePlateProof.Oracle.Read) :
    readToP (readToW f) = f := by
  obtain ⟨j1, fv1, hf1, hfw⟩ := readToW_pay f
  obtain ⟨j2, fv2, hf2, hfp⟩ := readToP_pay (readToW f)
  apply payload_inj
  have hg := g_eq_of_pay_eq (hfw.symm.trans hf2)
  have hg' : germ j2 (fun s => readerEquiv.symm (fv2 s)) = germ j1 fv1 := by
    have := congrArg (hyMap readerEquiv.symm) hg
    simpa [hyMap_germ] using this.symm
  rw [hfp, hf1, pay_eq_of_g_eq hg']

private def menuToP (m : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu) :
    Conjectures.Bsd.OraclePlateProof.Oracle.Menu := by
  let pm := GermKit.exists_pay ((tok_payload m).trans menu_tok_W)
  exact (mkOfPay menu_tok_P pm.choose.stage
    (fun s => menuPredEquiv.symm (pm.choose_spec.choose s))).val

private def menuToW (m : Conjectures.Bsd.OraclePlateProof.Oracle.Menu) :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu := by
  let pm := GermKit.exists_pay ((tok_payload m).trans menu_tok_P)
  exact (mkOfPay menu_tok_W pm.choose.stage
    (fun s => menuPredEquiv (pm.choose_spec.choose s))).val

private theorem menuToP_pay (m : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu) :
    ∃ (j : Stage) (mv : Sample → Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader → Prop),
      payload m = GermKit.pay j mv ∧
      payload (menuToP m) = GermKit.pay j (fun s => menuPredEquiv.symm (mv s)) := by
  let pm := GermKit.exists_pay ((tok_payload m).trans menu_tok_W)
  exact ⟨pm.choose.stage, pm.choose_spec.choose, pm.choose_spec.choose_spec.symm,
    payload_fromPayload _ _⟩

private theorem menuToW_pay (m : Conjectures.Bsd.OraclePlateProof.Oracle.Menu) :
    ∃ (j : Stage) (mv : Sample → Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop),
      payload m = GermKit.pay j mv ∧
      payload (menuToW m) = GermKit.pay j (fun s => menuPredEquiv (mv s)) := by
  let pm := GermKit.exists_pay ((tok_payload m).trans menu_tok_P)
  exact ⟨pm.choose.stage, pm.choose_spec.choose, pm.choose_spec.choose_spec.symm,
    payload_fromPayload _ _⟩

private theorem menuToP_menuToW (m : Conjectures.Bsd.OraclePlateProof.Oracle.Menu) :
    menuToP (menuToW m) = m := by
  obtain ⟨j1, mv1, hm1, hmw⟩ := menuToW_pay m
  obtain ⟨j2, mv2, hm2, hmp⟩ := menuToP_pay (menuToW m)
  apply payload_inj
  have hg := g_eq_of_pay_eq (hmw.symm.trans hm2)
  have hg' : germ j2 (fun s => menuPredEquiv.symm (mv2 s)) = germ j1 mv1 := by
    have := congrArg (hyMap menuPredEquiv.symm) hg
    simpa [hyMap_germ] using this.symm
  rw [hmp, hm1, pay_eq_of_g_eq hg']

private theorem truth_ieval_menu_iff
    (m : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu)
    (f : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read) :
    Truth (ieval (menuToP m) (readToP f)) ↔ Truth (ieval m f) := by
  obtain ⟨j1, mv, hm, hmp⟩ := menuToP_pay m
  obtain ⟨j2, fv, hf, hfp⟩ := readToP_pay f
  let j := j1.joint j2
  have h1 : j1 ≤ j := Stage.le_joint_left j1 j2
  have h2 : j2 ≤ j := Stage.le_joint_right j1 j2
  have heW : (ieval m f : Hy Prop) =
      germ j (fun s => mv (Reidx.grow h1 s) (fv (Reidx.grow h2 s))) :=
    germ_eq_of_pay_fixed (ieval_const_pay read_tok_W (fixed_tok Prop) m f
      (hm.trans (GermKit.pay_reidx (Reidx.grow h1) mv).symm)
      (hf.trans (GermKit.pay_reidx (Reidx.grow h2) fv).symm))
  have heP : (ieval (menuToP m) (readToP f) : Hy Prop) =
      germ j (fun s => menuPredEquiv.symm (mv (Reidx.grow h1 s))
        (readerEquiv.symm (fv (Reidx.grow h2 s)))) :=
    germ_eq_of_pay_fixed (ieval_const_pay read_tok_P (fixed_tok Prop) (menuToP m) (readToP f)
      (hmp.trans (GermKit.pay_reidx (Reidx.grow h1) _).symm)
      (hfp.trans (GermKit.pay_reidx (Reidx.grow h2) _).symm))
  rw [heP, heW]
  simp only [menuPredEquiv, Equiv.coe_fn_symm_mk, LinearEquiv.apply_symm_apply]

private theorem worlds_pay (t : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Worlds) :
    ∃ (j : Stage) (tv : Sample → Conjectures.Bsd.ShaInitialV2.W2.Oracle.World),
      payload t = GermKit.pay j tv ∧
      Conjectures.Bsd.ShaInitialV2.W2.Oracle.worldsAsWorld t = germ j tv := by
  let pt := GermKit.exists_pay ((tok_payload t).trans
    (fixed_tok Conjectures.Bsd.ShaInitialV2.W2.Oracle.World))
  exact ⟨pt.choose.stage, pt.choose_spec.choose, pt.choose_spec.choose_spec.symm, rfl⟩

/-! ## 4. Main Unconditional Transport Theorem: `W2.Oracle.Ready` -/

private def obsToW
    (ω : Conjectures.Bsd.OraclePlateProof.Oracle.Observer True) :
    Conjectures.Bsd.ShaInitialV2.W2.Oracle.Observer True where
  eval f := ω.eval (readToP f)
  realize s t hs ht := by
    let sP : Hy (Finset Conjectures.Bsd.OraclePlateProof.Oracle.Reader) :=
      hyMap (Finset.map readerEquiv.symm.toEquiv.toEmbedding) s
    let jt := (worlds_pay t).choose
    let tv := (worlds_pay t).choose_spec.choose
    have ht_pay : payload t = GermKit.pay jt tv := (worlds_pay t).choose_spec.choose_spec.1
    have ht_w : Conjectures.Bsd.ShaInitialV2.W2.Oracle.worldsAsWorld t = germ jt tv :=
      (worlds_pay t).choose_spec.choose_spec.2
    let tP_sub := mkOfPay (fixed_tok Conjectures.Bsd.OraclePlateProof.Oracle.World) jt
      (fun w => Finset.map ticketEquiv.symm.toEmbedding (tv w))
    have htP_g : (tP_sub.val : Hy Conjectures.Bsd.OraclePlateProof.Oracle.World) =
        germ jt (fun w => Finset.map ticketEquiv.symm.toEmbedding (tv w)) :=
      germ_eq_of_pay_fixed tP_sub.property
    have hsP : Conjectures.Bsd.OraclePlateProof.Oracle.Fits sP :=
      (fits_eq_iff sP).mpr ((fits_map_equiv readerEquiv.symm.toEquiv s).mp ((fits_eq_iff s).mpr hs))
    have htP : Conjectures.Bsd.OraclePlateProof.Oracle.Fits tP_sub.val := by
      have ht_g : (t : Hy Conjectures.Bsd.ShaInitialV2.W2.Oracle.World) = germ jt tv :=
        germ_eq_of_pay_fixed ht_pay
      have hcard : hyMap Finset.card (tP_sub.val : Hy Conjectures.Bsd.OraclePlateProof.Oracle.World) =
          hyMap Finset.card (t : Hy Conjectures.Bsd.ShaInitialV2.W2.Oracle.World) := by
        rw [htP_g, ht_g]
        simp only [hyMap_germ, Finset.card_map]
      unfold Conjectures.Bsd.OraclePlateProof.Oracle.Fits
        Conjectures.Bsd.OraclePlateProof.Oracle.rcard
      rw [hHorizonH_eq, hcard]
      exact ht
    obtain ⟨σ, h1, h2, h3⟩ := ω.realize sP tP_sub.val hsP htP
    refine ⟨hyMap formEquiv σ, ?_, fun _ => ?_, fun f hf => ?_⟩
    · obtain ⟨j, φ, rfl⟩ := hy_single_germ σ
      rw [hyMap_germ, hyPred_iff]
      exact ((hyPred_iff _).mp h1).mono fun _ hφ => supports_formEquiv hφ
    · have h2' := h2 trivial
      obtain ⟨j, φ, w0, rfl, hw0⟩ := hy_pair_germ σ Conjectures.Bsd.ShaInitialV2.W2.Oracle.width
      let m := j.joint jt
      have hm1 : j ≤ m := Stage.le_joint_left j jt
      have hm2 : jt ≤ m := Stage.le_joint_right j jt
      rw [width_eq, ← hw0, htP_g, germ_reidx_local j m hm1 φ, germ_reidx_local j m hm1 w0,
        germ_reidx_local jt m hm2 _, hyPred₃_iff] at h2'
      rw [← hw0, ht_w, hyMap_germ, germ_reidx_local j m hm1 _, germ_reidx_local j m hm1 w0,
        germ_reidx_local jt m hm2 _, hyMap₂_germ, hyPred₂_iff]
      exact h2'.mono fun w hw =>
        supports_mono_W (supports_formEquiv hw) fun z hz => by
          refine ⟨?_, ?_⟩
          · simpa [worldEquiv, Finset.card_map] using hz.1
          · intro x hx
            have hx' : ticketEquiv.symm x ∈
                Finset.map ticketEquiv.symm.toEmbedding (tv (Reidx.grow hm2 w)) :=
              Finset.mem_map.mpr ⟨x, hx, rfl⟩
            exact (by simpa [worldEquiv] using hz.2 hx' : x ∈ z)
    · have hfP : hyPred₂ (fun (r : Conjectures.Bsd.OraclePlateProof.Oracle.Reader)
            (sf : Finset Conjectures.Bsd.OraclePlateProof.Oracle.Reader) => r ∈ sf)
          (Conjectures.Bsd.OraclePlateProof.Oracle.readAsReader (readToP f)) sP := by
        rw [readAsReader_readToP]
        obtain ⟨j, r0, s0, hr0, hs0⟩ :=
          hy_pair_germ (Conjectures.Bsd.ShaInitialV2.W2.Oracle.readAsReader f) s
        rw [← hr0, ← hs0] at hf
        dsimp only [sP]
        rw [← hr0, ← hs0, hyMap_germ, hyMap_germ]
        exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hf).mono fun _ hk =>
          Finset.mem_map.mpr ⟨_, hk, rfl⟩)
      rw [h3 (readToP f) hfP, readAsReader_readToP]
      obtain ⟨j, φ, r0, rfl, hr0⟩ :=
        hy_pair_germ σ (Conjectures.Bsd.ShaInitialV2.W2.Oracle.readAsReader f)
      rw [← hr0]
      simp only [hyMap_germ, hyMap₂_germ]
      rfl

/-- Unconditional zero-assumption proof of `Conjectures.Bsd.ShaInitialV2.W2.Oracle.Ready`
preserving both `u ⊆ w` (`Observer.realize`) and `★(m ∈ s)` (`Spec.opt`) verbatim! -/
theorem oracle_ready_w2 : Conjectures.Bsd.ShaInitialV2.W2.Oracle.Ready := by
  obtain ⟨ω, hspec⟩ := Conjectures.Bsd.OraclePlateProof.Run.oracle_ready
  refine ⟨obsToW ω, { opt := fun s hs hopt => ?_ }⟩
  let sP : Hy (Finset (Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop)) :=
    hyMap (Finset.map menuPredEquiv.symm.toEmbedding) s
  have hsP : Conjectures.Bsd.OraclePlateProof.Oracle.Fits sP :=
    (fits_eq_iff sP).mpr ((fits_map_equiv menuPredEquiv.symm s).mp ((fits_eq_iff s).mpr hs))
  obtain ⟨s0, hs0, hall⟩ := hopt
  let s0P : Hy (Finset Conjectures.Bsd.OraclePlateProof.Oracle.Reader) :=
    hyMap (Finset.map readerEquiv.symm.toEquiv.toEmbedding) s0
  have hs0P : Conjectures.Bsd.OraclePlateProof.Oracle.Fits s0P :=
    (fits_eq_iff s0P).mpr ((fits_map_equiv readerEquiv.symm.toEquiv s0).mp ((fits_eq_iff s0).mpr hs0))
  have hoptP : ∀ᶠ t in ω.around, ∀ m : Conjectures.Bsd.OraclePlateProof.Oracle.Menu,
      hyPred₂ (fun (mp : Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop)
        (sf : Finset (Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop)) => mp ∈ sf)
        (by
          exact germ (GermKit.exists_pay ((tok_payload m).trans menu_tok_P)).choose.stage
            (GermKit.exists_pay ((tok_payload m).trans menu_tok_P)).choose_spec.choose) sP →
      (∃ f, Truth (ieval m f)) ∧
      ∀ f, Truth (ieval m f) → Conjectures.Bsd.OraclePlateProof.Oracle.Box (t.eval f) := by
    refine ⟨s0P, hs0P, fun t ht => ?_⟩
    have htW := hall (obsToW t) (fun f hf => by
      apply ht (readToP f)
      rw [readAsReader_readToP]
      obtain ⟨j, r0, a0, hr0, ha0⟩ :=
        hy_pair_germ (Conjectures.Bsd.ShaInitialV2.W2.Oracle.readAsReader f) s0
      rw [← hr0, ← ha0] at hf
      dsimp only [s0P]
      rw [← hr0, ← ha0, hyMap_germ, hyMap_germ]
      exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hf).mono fun _ hk =>
        Finset.mem_map.mpr ⟨_, hk, rfl⟩))
    intro mP hmP
    let mW := menuToW mP
    have hmW : Conjectures.Bsd.ShaInitialV2.W2.Oracle.memMenu mW s := by
      obtain ⟨j, mv, hmp, hmw⟩ := menuToW_pay mP
      let pmP := GermKit.exists_pay ((tok_payload mP).trans menu_tok_P)
      let pmW := GermKit.exists_pay ((tok_payload mW).trans menu_tok_W)
      have hgP : germ pmP.choose.stage pmP.choose_spec.choose = germ j mv :=
        g_eq_of_pay_eq (pmP.choose_spec.choose_spec.trans hmp)
      have hgW : Conjectures.Bsd.ShaInitialV2.W2.Oracle.menuAsPred mW =
          germ j (fun w => menuPredEquiv (mv w)) :=
        g_eq_of_pay_eq (pmW.choose_spec.choose_spec.trans hmw)
      rw [hgP] at hmP
      unfold Conjectures.Bsd.ShaInitialV2.W2.Oracle.memMenu
      rw [hgW]
      obtain ⟨j2, s2, hs2⟩ := hy_single_germ s
      let k := j.joint j2
      have hk1 : j ≤ k := Stage.le_joint_left j j2
      have hk2 : j2 ≤ k := Stage.le_joint_right j j2
      dsimp only [sP] at hmP
      rw [← hs2, hyMap_germ, germ_reidx_local j k hk1 _, germ_reidx_local j2 k hk2 _] at hmP
      rw [← hs2, germ_reidx_local j k hk1 _, germ_reidx_local j2 k hk2 _]
      exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hmP).mono fun w hw => by
        obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hw
        have : menuPredEquiv (mv (Reidx.grow hk1 w)) = u := by
          have := congrArg menuPredEquiv heq
          simpa using this.symm
        exact this ▸ hu)
    obtain ⟨⟨fW, hfW⟩, hbox⟩ := htW mW hmW
    have hm_eq : menuToP mW = mP := menuToP_menuToW mP
    constructor
    · exact ⟨readToP fW, hm_eq ▸ (truth_ieval_menu_iff mW fW).mpr hfW⟩
    · intro fP hfP
      have h1 : Truth (ieval mW (readToW fP)) := by
        have := (truth_ieval_menu_iff mW (readToW fP)).mp
        rw [hm_eq, readToP_readToW] at this
        exact this hfP
      have hbx := (box_iff _).mpr (hbox (readToW fP) h1)
      change Conjectures.Bsd.OraclePlateProof.Oracle.Box (t.eval (readToP (readToW fP))) at hbx
      rwa [readToP_readToW] at hbx
  obtain ⟨pP, hpP⟩ := hspec.opt sP hsP hoptP
  have hpick_tok_P :
      (Arr Conjectures.Bsd.OraclePlateProof.Oracle.Menu
        Conjectures.Bsd.OraclePlateProof.Oracle.Read).token =
      GermKit.g Stage.first (fun _ =>
        (Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop) →
        Conjectures.Bsd.OraclePlateProof.Oracle.Reader) := by
    rw [Arr, obj₂, Obj.token_ofToken, menu_tok_P, read_tok_P]; rfl
  have hpick_tok_W :
      (Arr Conjectures.Bsd.ShaInitialV2.W2.Oracle.Menu
        Conjectures.Bsd.ShaInitialV2.W2.Oracle.Read).token =
      GermKit.g Stage.first (fun _ =>
        (Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader → Prop) →
        Conjectures.Bsd.ShaInitialV2.W2.Oracle.Reader) := by
    rw [Arr, obj₂, Obj.token_ofToken, menu_tok_W, read_tok_W]; rfl
  let pp := GermKit.exists_pay ((tok_payload pP).trans hpick_tok_P)
  let pW_sub := mkOfPay hpick_tok_W pp.choose.stage
    (fun w m => readerEquiv (pp.choose_spec.choose w (menuPredEquiv.symm m)))
  refine ⟨pW_sub.val, fun mW hmW => ?_⟩
  have hmP_mem : hyPred₂ (fun (mp : Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop)
        (sf : Finset (Conjectures.Bsd.OraclePlateProof.Oracle.Reader → Prop)) => mp ∈ sf)
      (by
        exact germ (GermKit.exists_pay ((tok_payload (menuToP mW)).trans menu_tok_P)).choose.stage
          (GermKit.exists_pay ((tok_payload (menuToP mW)).trans menu_tok_P)).choose_spec.choose)
      sP := by
    obtain ⟨j, mv, hm, hmp⟩ := menuToP_pay mW
    let pmW := GermKit.exists_pay ((tok_payload mW).trans menu_tok_W)
    let pmP := GermKit.exists_pay ((tok_payload (menuToP mW)).trans menu_tok_P)
    have hgW : Conjectures.Bsd.ShaInitialV2.W2.Oracle.menuAsPred mW = germ j mv :=
      g_eq_of_pay_eq (pmW.choose_spec.choose_spec.trans hm)
    have hgP : germ pmP.choose.stage pmP.choose_spec.choose =
        germ j (fun w => menuPredEquiv.symm (mv w)) :=
      g_eq_of_pay_eq (pmP.choose_spec.choose_spec.trans hmp)
    unfold Conjectures.Bsd.ShaInitialV2.W2.Oracle.memMenu at hmW
    rw [hgW] at hmW
    rw [hgP]
    obtain ⟨j2, s2, hs2⟩ := hy_single_germ s
    let k := j.joint j2
    have hk1 : j ≤ k := Stage.le_joint_left j j2
    have hk2 : j2 ≤ k := Stage.le_joint_right j j2
    dsimp only [sP]
    rw [← hs2, germ_reidx_local j k hk1 _, germ_reidx_local j2 k hk2 _] at hmW
    rw [← hs2, hyMap_germ, germ_reidx_local j k hk1 _, germ_reidx_local j2 k hk2 _]
    exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hmW).mono fun w hw =>
      Finset.mem_map.mpr ⟨_, hw, rfl⟩)
  obtain ⟨hwin_mem, hwin_le⟩ := hpP (menuToP mW) hmP_mem
  have hread_eq : readToP (ieval pW_sub.val mW) = ieval pP (menuToP mW) := by
    obtain ⟨j1, mv, hm, hmp⟩ := menuToP_pay mW
    let j := pp.choose.stage.joint j1
    have h1 : pp.choose.stage ≤ j := Stage.le_joint_left _ _
    have h2 : j1 ≤ j := Stage.le_joint_right _ _
    have hpW_res : payload (ieval pW_sub.val mW) =
        GermKit.pay j (fun w => readerEquiv
          (pp.choose_spec.choose (Reidx.grow h1 w) (menuPredEquiv.symm (mv (Reidx.grow h2 w))))) :=
      ieval_const_pay menu_tok_W read_tok_W pW_sub.val mW
        (pW_sub.property.trans (GermKit.pay_reidx (Reidx.grow h1) _).symm)
        (hm.trans (GermKit.pay_reidx (Reidx.grow h2) _).symm)
    have hpP_res : payload (ieval pP (menuToP mW)) =
        GermKit.pay j (fun w => pp.choose_spec.choose (Reidx.grow h1 w)
          (menuPredEquiv.symm (mv (Reidx.grow h2 w)))) :=
      ieval_const_pay menu_tok_P read_tok_P pP (menuToP mW)
        (pp.choose_spec.choose_spec.symm.trans (GermKit.pay_reidx (Reidx.grow h1) _).symm)
        (hmp.trans (GermKit.pay_reidx (Reidx.grow h2) _).symm)
    obtain ⟨j3, rv, hrv, hrt⟩ := readToP_pay (ieval pW_sub.val mW)
    apply payload_inj
    have hg := g_eq_of_pay_eq (hpW_res.symm.trans hrv)
    have hg' : germ j3 (fun s => readerEquiv.symm (rv s)) =
        germ j (fun w => pp.choose_spec.choose (Reidx.grow h1 w)
          (menuPredEquiv.symm (mv (Reidx.grow h2 w)))) := by
      have := congrArg (hyMap readerEquiv.symm) hg
      simpa [hyMap_germ] using this.symm
    rw [hrt, hpP_res, pay_eq_of_g_eq hg']
  constructor
  · exact (truth_ieval_menu_iff mW (ieval pW_sub.val mW)).mp (hread_eq.symm ▸ hwin_mem)
  · intro fW hfW
    have hfP : Truth (ieval (menuToP mW) (readToP fW)) := (truth_ieval_menu_iff mW fW).mpr hfW
    have hw := (wins_iff _ _).mp (hwin_le (readToP fW) hfP)
    simpa [obsToW, hread_eq] using hw

end Conjectures.Bsd.R12SamOracleShard.Oracle
