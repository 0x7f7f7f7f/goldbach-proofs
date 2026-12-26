import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF03PavingAndHN
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section P06bTapeMotionAndPrice

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Operator gate laws, tape motion equivariance, and tape HN price flags
anchored directly on `ClosureShaAvImpossibleV1.TapeFull.Valid`, reusing
`ShowCurtain.OpBase` and `ShowCurtain.TapeProfile`.
Adapted from `OAI/NumberTheory/ShaFiniteness/TapeFull/{Cuts,Motion,Profile,Price,API}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvCoarseV1 (Arch)
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShowCurtain

/-! ## 1. `Op.gate` payload, algebra, goodness, and zero cost -/

section OpGateSec
open scoped Classical

private theorem germEquiv_germ_g (j : ShelfModel.Stage) {α : Type} (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply _

private theorem hasSt_zero_of_all {c : ℝ} (h : HasSt (0 : Hy ℝ) c) : c = 0 := by
  by_contra hc
  have hε : 0 < |c| := abs_pos.mpr hc
  have hlt := (hasSt_iff.mp h) |c| hε
  rw [zero_sub, abs_neg] at hlt
  have h1 : std |c| ≤ |std c| := by
    rcases le_or_gt 0 c with hcp | hcn
    · rw [abs_of_nonneg hcp]; exact le_abs_self _
    · rw [abs_of_neg hcn]
      have : std (-c) = -std c := by
        have := std_add (-c) c
        rw [neg_add_cancel, show std (0 : ℝ) = (0 : Hy ℝ) from rfl] at this
        linarith
      rw [this]; exact neg_le_abs _
  have hlt2 : std |c| < std |c| := h1.trans_lt hlt
  rw [show std |c| = germ .first (fun _ => |c|) from (germ_const .first _).symm] at hlt2
  obtain ⟨_, hk⟩ := ((hyPred₂_iff (· < ·)).mp hlt2).exists
  exact lt_irrefl _ hk

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private theorem gate_payload_eq (g₀ : G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (d0 : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      payload (Op.gate (S := S) (K := K) g₀) =
        g j (fun k =>
          if h : (d0 k).type = DecidableEq (α k) then
            letI := cast h (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  let hS := (inferInstance : HIdx S)
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = g s α := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = g s (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, htok]; rfl
  have hD : (DecEqObj S).token = g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, htok]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF)
  let rf := pf.choose
  let pd := exists_pay ((tok_payload hS.idxDec).trans (hD.trans (g_reidx rf _).symm))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let r1 := rf.comp rd
  refine ⟨rd.stage, fun k => α (r1 k), fun k => ⟨DecidableEq (α (r1 k)), dv k⟩, ?_, ?_, ?_, ?_⟩
  · exact (htok.trans (g_reidx rf α).symm).trans (g_reidx rd (fun k => α (rf k))).symm
  · exact pd.choose_spec.choose_spec.symm
  · exact Eventually.of_forall fun _ => rfl
  · have hpay : payload (Op.gate (S := S) (K := K) g₀) =
        pay r1.stage (fun k =>
          letI := dv k
          Matrix.diagonal (fun _ : α (r1 k) => MonoidAlgebra.single g₀ (1 : K))) :=
      congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
    rw [hpay]
    apply geq.mpr; exact Eventually.of_forall fun k => by
      dsimp only [pay, r1, Reidx.comp]
      refine Eq.symm (Eq.trans (dite_eq_left rfl) ?_)
      exact congrArg (fun M => ({ type := Matrix (α (rf.run (rd.run k))) (α (rf.run (rd.run k))) (MonoidAlgebra K G), val := M } : D.{0}))
        (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [Matrix.diagonal, hij])

private theorem gate_payload_rep (g₀ : G) {j : ShelfModel.Stage} {α : Sample → Type}
    {d0 : Sample → D.{0}}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (Op.gate (S := S) (K := K) g₀) =
      g j (fun k =>
        if h : (d0 k).type = DecidableEq (α k) then
          letI := cast h (d0 k).val
          ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩
        else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  obtain ⟨j1, α1, d1, hα1, hd1, _, hp1⟩ := gate_payload_eq (S := S) (K := K) g₀
  let j2 := j.joint j1
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j j1)
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_right j j1)
  have hαeq : ∀ᶠ k in base j2, α (r k) = α1 (r1 k) :=
    geq.mp (((g_reidx r α).trans hα.symm).trans (hα1.trans (g_reidx r1 α1).symm))
  have hd_eq : ∀ᶠ k in base j2, d0 (r k) = d1 (r1 k) :=
    geq.mp (((g_reidx r d0).trans hd0.symm).trans (hd1.trans (g_reidx r1 d1).symm))
  have hlhs : payload (Op.gate (S := S) (K := K) g₀) =
      g j2 (fun k =>
        if h : (d1 (r1 k)).type = DecidableEq (α1 (r1 k)) then
          letI := cast h (d1 (r1 k)).val
          (⟨Matrix (α1 (r1 k)) (α1 (r1 k)) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α1 (r1 k) => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0})
        else ⟨Matrix (α1 (r1 k)) (α1 (r1 k)) (MonoidAlgebra K G), 0⟩) :=
    hp1.trans (g_reidx r1 _).symm
  have hrhs : g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
          Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) =
      g j2 (fun k =>
        if h : (d0 (r k)).type = DecidableEq (α (r k)) then
          letI := cast h (d0 (r k)).val
          (⟨Matrix (α (r k)) (α (r k)) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0})
        else ⟨Matrix (α (r k)) (α (r k)) (MonoidAlgebra K G), 0⟩) :=
    (g_reidx r _).symm
  rw [hlhs, hrhs]
  apply geq.mpr
  exact (hαeq.and hd_eq).mono fun k ⟨ha, hd⟩ => by
    dsimp only; rw [← ha, ← hd]

private theorem payload_fromPayload_gate {I : NSA.Obj.{0}} (d : GermKit.G D.{0})
    (hd : tok d = I.token) : payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem payload_op_one_gate {j : ShelfModel.Stage} {α : Sample → Type}
    {d0 : Sample → D.{0}}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0) :
    payload (1 : Op S K G) = g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra K G), 1⟩ : D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  let hS := (inferInstance : HIdx S)
  let d := GermKit.G.map₂ (fun (β : Type) (ed : D.{0}) =>
    if h : ed.type = DecidableEq β then
      letI := cast h ed.val
      (⟨Matrix β β (MonoidAlgebra K G), (1 : Matrix β β (MonoidAlgebra K G))⟩ : D.{0})
    else ⟨Matrix β β (MonoidAlgebra K G), 0⟩) S.token (payload hS.idxDec)
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d]
    rw [opObj, hmat_tok S (MonoidAlgebra K G), hα, hd0, GermKit.G.map₂_g, GermKit.G.map_g]
    change GermKit.G.map D.type _ = _
    rw [GermKit.G.map_g]
    exact geq.mpr (Eventually.of_forall fun k => by dsimp only; split <;> rfl)
  have h1 : (1 : Op S K G) = fromPayload (opObj S K G) d hd := rfl
  rw [h1, payload_fromPayload_gate]; dsimp only [d]; rw [hα, hd0, GermKit.G.map₂_g]

private theorem payload_op_mul_gate (A B : Op S K G) {j : ShelfModel.Stage} {α : Sample → Type}
    {f0 d0 a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α) (hf : payload (inferInstance : HIdx S).idxFin = g j f0)
    (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (ha : payload A = g j a0) (hb : payload B = g j b0) :
    payload (A * B) = g j (fun k =>
      if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
        letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
          dToMat (α k) (MonoidAlgebra K G) (a0 k) * dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩ : D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  let hS := (inferInstance : HIdx S)
  let hidx := NSA.G.map₃ (fun β f ed =>
    if h : f.type = Fintype β ∧ ed.type = DecidableEq β then
      (⟨β, cast h.1 f.val, cast h.2 ed.val⟩ : Σ β : Type, Fintype β × DecidableEq β)
    else ⟨PUnit, inferInstance, inferInstance⟩)
    S.token (payload hS.idxFin) (payload hS.idxDec)
  let d := GermKit.G.map₂ (fun (p : Σ β : Type, Fintype β × DecidableEq β) (ab : D.{0} × D.{0}) =>
    letI := p.2.1; letI := p.2.2
    (⟨Matrix p.1 p.1 (MonoidAlgebra K G), dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
    hidx (GermKit.G.map₂ Prod.mk (payload A) (payload B))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, NSA.Obj.token_ofToken, hα, GermKit.G.map_g])
    rw [hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα, GermKit.G.map_g])
    rw [hd0] at this; exact geq.mp this
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d, hidx]; change tok _ = (HMatrix S S (MonoidAlgebra K G)).token
    rw [hmat_tok S (MonoidAlgebra K G), hα, hf, hd0, ha, hb]
    simp only [tok, GermKit.G.map_g, GermKit.G.map₂_g, NSA.G.map₃_g]
    exact geq.mpr ((hF'.and hD').mono fun k hfd => by dsimp only; rw [dif_pos hfd])
  have hmul : A * B = fromPayload (opObj S K G) d hd := rfl
  rw [hmul, payload_fromPayload_gate]; dsimp only [d, hidx]
  rw [hα, hf, hd0, ha, hb]
  simp only [GermKit.G.map₂_g, NSA.G.map₃_g]
  exact geq.mpr ((hF'.and hD').mono fun k hfd => by dsimp only; rw [dif_pos hfd, dif_pos hfd])

theorem op_gate_one : Op.gate (S := S) (K := K) (1 : G) = 1 := by
  obtain ⟨j, α, d0, hα, hd0, hD', hp⟩ := gate_payload_eq (S := S) (K := K) (1 : G)
  have h1 := payload_op_one_gate (S := S) (K := K) (G := G) hα hd0
  apply (opObj S K G).store.injective; apply Subtype.ext
  change payload (Op.gate (S := S) (K := K) (1 : G)) = payload (1 : Op S K G)
  rw [hp, h1]
  apply geq.mpr
  exact hD'.mono fun k hdk => by
    dsimp only; rw [dif_pos hdk, dif_pos hdk]
    letI := cast hdk (d0 k).val
    change (⟨_, Matrix.diagonal (fun _ : α k => (1 : MonoidAlgebra K G))⟩ : D.{0}) = ⟨_, 1⟩
    simp [Matrix.diagonal_one]

theorem op_gate_mul (g₁ g₂ : G) :
    Op.gate (S := S) (K := K) (g₁ * g₂) =
      Op.gate (S := S) (K := K) g₁ * Op.gate (S := S) (K := K) g₂ := by
  let hS := (inferInstance : HIdx S)
  obtain ⟨j1, α1, d1, hα1, hd1, hD1, _⟩ := gate_payload_eq (S := S) (K := K) g₁
  have hFtok : tok (payload hS.idxFin) = g j1 (fun k => Fintype (α1 k)) :=
    (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, NSA.Obj.token_ofToken, hα1]; rfl)
  obtain ⟨rf, fv, hfv⟩ := exists_pay hFtok
  let j := rf.stage
  let α k := α1 (rf k); let d0 k := d1 (rf k)
  let f0 k : D.{0} := ⟨Fintype (α k), fv k⟩
  have hα : S.token = g j α := hα1.trans (g_reidx rf α1).symm
  have hd0 : payload hS.idxDec = g j d0 := hd1.trans (g_reidx rf d1).symm
  have hf0 : payload hS.idxFin = g j f0 := hfv.symm
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα, GermKit.G.map_g])
    rw [hd0] at this; exact geq.mp this
  have hp1 := gate_payload_rep (S := S) (K := K) g₁ hα hd0 hD'
  have hp2 := gate_payload_rep (S := S) (K := K) g₂ hα hd0 hD'
  have hp12 := gate_payload_rep (S := S) (K := K) (g₁ * g₂) hα hd0 hD'
  have hpmul := payload_op_mul_gate (S := S) (K := K) (G := G)
    (Op.gate g₁) (Op.gate g₂) hα hf0 hd0 hp1 hp2
  apply (opObj S K G).store.injective; apply Subtype.ext
  change payload (Op.gate (S := S) (K := K) (g₁ * g₂)) =
    payload (Op.gate (S := S) (K := K) g₁ * Op.gate (S := S) (K := K) g₂)
  rw [hp12, hpmul]
  apply geq.mpr
  exact hD'.mono fun k hdk => by
    dsimp only
    rw [dite_eq_left hdk, dite_eq_left ⟨rfl, hdk⟩, dite_eq_left hdk, dite_eq_left hdk,
      dToMat_mk, dToMat_mk]
    letI := cast hdk (d0 k).val
    letI := fv k
    change (⟨_, Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (g₁ * g₂) (1 : K))⟩ : D.{0}) =
      ⟨_, Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₁ (1 : K)) *
          Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₂ (1 : K))⟩
    congr 1
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun _ => ?_)
    rw [MonoidAlgebra.single_mul_single, one_mul]

private theorem op_pred_iff_at (M : Op S K G)
    (p : ∀ {α : Type}, Matrix α α (MonoidAlgebra K G) → Prop)
    (hp_congr : ∀ {α β : Type} (e : α = β) {m : D.{0}} {M0 : Matrix β β (MonoidAlgebra K G)},
      m = ⟨Matrix β β (MonoidAlgebra K G), M0⟩ → (p M0 ↔ p (dToMat α (MonoidAlgebra K G) m)))
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    (let ps := obj_single_tok S
     let s := ps.choose
     let α0 := ps.choose_spec.choose
     have hS0 : S.token = g s α0 := ps.choose_spec.choose_spec
     have hM0 : (opObj S K G).token = g s (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
       rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0]; rfl
     let pm := exists_pay ((tok_payload M).trans hM0)
     ∀ᶠ k in base pm.choose.stage, p (pm.choose_spec.choose k)) ↔
    ∀ᶠ k in base j, p (dToMat (α k) (MonoidAlgebra K G) (mv k)) := by
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx r α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx r0 _).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx r mv).trans (hm.symm.trans (hp0.trans (g_reidx r0 _).symm)))
  have hev_reidx : ∀ {j' : ShelfModel.Stage} {r' : Reidx j'} {Q : Sample → Prop},
      (∀ᶠ k in base j', Q k) → ∀ᶠ k in base r'.stage, Q (r' k) := fun {j' r' Q} h => by
    change ∀ᶠ k in full, Q (trim j' k) at h
    change ∀ᶠ k in full, Q (r'.run (trim r'.stage k))
    exact (r'.eqv.and h).mono fun k ⟨ek, hk⟩ => by
      have h' : r'.run (trim r'.stage k) = trim j' k := ek
      rw [h']; exact hk
  have hev_of_reidx : ∀ {j' : ShelfModel.Stage} {r' : Reidx j'} {Q : Sample → Prop},
      (∀ᶠ k in base r'.stage, Q (r' k)) → ∀ᶠ k in base j', Q k := fun {j' r' Q} h => by
    change ∀ᶠ k in full, Q (r'.run (trim r'.stage k)) at h
    change ∀ᶠ k in full, Q (trim j' k)
    exact (r'.eqv.and h).mono fun k ⟨ek, hk⟩ => by
      have h' : r'.run (trim r'.stage k) = trim j' k := ek
      rwa [h'] at hk
  constructor
  · intro h
    refine hev_of_reidx (r' := r) ?_
    filter_upwards [eα, em, hev_reidx (r' := r0) h] with k ea emk hk
    exact (hp_congr ea emk).mp hk
  · intro h
    refine hev_of_reidx (r' := r0) ?_
    filter_upwards [eα, em, hev_reidx (r' := r) h] with k ea emk hk
    exact (hp_congr ea emk).mpr hk

theorem op_good_gate [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (g₀ : G) :
    (Op.gate (S := S) (K := K) g₀).Good n ∧ Op.cost n (Op.gate (S := S) (K := K) g₀) = 0 := by
  obtain ⟨j, α, d0, hα, hd0, hD', hp⟩ := gate_payload_eq (S := S) (K := K) g₀
  let mv (k : Sample) : D.{0} :=
    if h : (d0 k).type = DecidableEq (α k) then
      letI := cast h (d0 k).val
      ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩
    else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩
  have htok : (opObj S K G).token = g j (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  -- Use `ShowCurtain.OpBase`'s `op_good_of_bdd` via `op_supported_iff_at`? They are private in `OpBase`.
  -- Prove directly using `Holds` + `hyPred₂_iff`!
  have hs : (Op.gate (S := S) (K := K) g₀).FiniteSupport := by
    refine ⟨{g₀}, Set.finite_singleton g₀, ?_⟩
    rw [Op.Supported]
    refine (op_pred_iff_at (Op.gate g₀)
      (fun A => ∀ i i' g, (A i i').coeff g ≠ 0 → g ∈ ({g₀} : Set G))
      (fun {α β} ea {m M0} em => by subst ea; rw [em, dToMat_mk]) hα hp).mpr ?_
    refine hD'.mono fun k hdk i i' g hg => ?_
    rw [dite_eq_left hdk, dToMat_mk] at hg
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq] at hg
      by_contra hne
      exact hg (by
        change Finsupp.single g₀ (1 : K) g = 0
        rw [Finsupp.single_apply, if_neg (fun e => hne (by simp [e]))])
    · simp [Matrix.diagonal_apply_ne _ he] at hg
  have hi : (Op.gate (S := S) (K := K) g₀).Integral := by
    rw [Op.Integral]
    refine (op_pred_iff_at (Op.gate g₀)
      (fun A => ∀ i i' g, IsIntegral ℤ ((A i i').coeff g))
      (fun {α β} ea {m M0} em => by subst ea; rw [em, dToMat_mk]) hα hp).mpr ?_
    refine hD'.mono fun k hdk i i' g => ?_
    rw [dite_eq_left hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = g₀
      · subst hg; simpa [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] using isIntegral_one
      · change IsIntegral ℤ (Finsupp.single g₀ (1 : K) g)
        rw [Finsupp.single_apply, if_neg (fun e => hg e.symm)]
        exact isIntegral_zero
    · simp [Matrix.diagonal_apply_ne _ he, isIntegral_zero]
  have hlog_eq : (Op.gate (S := S) (K := K) g₀).logHouse =
      germ j (fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}) := by
    let pt := obj_single_tok S
    let st := pt.choose
    let α0 := pt.choose_spec.choose
    have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
    let pm := exists_pay ((tok_payload (Op.gate (S := S) (K := K) g₀)).trans
      (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
    let rm := pm.choose
    let mv0 := pm.choose_spec.choose
    have hp0 : payload (Op.gate (S := S) (K := K) g₀) = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
    let j2 := j.joint rm.stage
    let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
    let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
    have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
      geq.mp ((g_reidx r α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx r0 _).symm))))
    have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
      geq.mp ((g_reidx r mv).trans (hp.symm.trans (hp0.trans (g_reidx r0 _).symm)))
    apply (germEquiv ℝ).injective
    rw [germEquiv_germ_g]
    change germEquiv ℝ (germ rm.stage _) = _
    rw [germEquiv_germ_g]
    refine (g_reidx r0 _).symm.trans ((geq.mpr ?_).trans (g_reidx r _))
    filter_upwards [eα, em] with k ea emk
    rw [ea, emk, dToMat_mk]
  have hle0 : (Op.gate (S := S) (K := K) g₀).logHouse ≤ (0 : Hy ℝ) := by
    rw [hlog_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    have hlog_k : ∀ k, (d0 k).type = DecidableEq (α k) →
        sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
          ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c} ≤ 0 :=
      fun k hdk => csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨le_rfl, fun i i' g v => by
        rw [Real.exp_zero]; dsimp only [mv]; rw [dite_eq_left hdk, dToMat_mk]
        letI := cast hdk (d0 k).val
        by_cases he : i = i'
        · subst he; simp only [Matrix.diagonal_apply_eq]
          by_cases hg : g = g₀
          · subst hg; simp [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          · change ‖v (Finsupp.single g₀ (1 : K) g)‖ ≤ 1
            rw [Finsupp.single_apply, if_neg (fun e => hg e.symm), map_zero, norm_zero]
            exact zero_le_one
        · simp [Matrix.diagonal_apply_ne _ he]⟩
    exact (hyPred₂_iff (· ≤ ·)).mpr (hD'.mono hlog_k)
  have h0nn : (0 : Hy ℝ) ≤ (Op.gate (S := S) (K := K) g₀).logHouse := by
    rw [hlog_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ =>
      Real.sInf_nonneg fun _ hc => hc.1)
  have hlog0 : (Op.gate (S := S) (K := K) g₀).logHouse = 0 := le_antisymm hle0 h0nn
  have hG : (Op.gate (S := S) (K := K) g₀).Good n := by
    refine ⟨hs, hi, ?_⟩
    rw [hlog0]
    exact ⟨0, by
      rw [abs_zero]
      exact mul_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) (abs_nonneg _)⟩
  have hcost : Op.cost n (Op.gate (S := S) (K := K) g₀) = 0 := by
    have hst := op_good_hasSt hn hG
    rw [hlog0, zero_div] at hst
    exact hasSt_zero_of_all hst
  exact ⟨hG, hcost⟩

theorem op_rat_gate [NumberField K] {n : Hy ℕ} [Fits S n] (g₀ : G) :
    Op.Rat n (Op.gate (S := S) (K := K) g₀) :=
  op_good_rat (op_good_gate (Fits.large S (n := n)) g₀).1

end OpGateSec

/-! ## 2. TapeFull Helpers (`Tp`), Motion, and HN Price -/

namespace Tp

variable {D : Script} {S : SquareFull D} (t : TapeFull S) {X Y : t.Cut}

lemma deg_nil' (X : t.Cut) : t.deg [] X = -t.ht X := tape_deg_nil t X

lemma lat_cons_of_ne' {m : Move D.K t.Cut} {v : AllVPlace D.K} (h : m.v ≠ v) (B : t.Hist) :
    t.lat (m :: B) v = t.lat B v := by
  rw [tape_lat_cons, ite_eq_right h]

lemma lat_append' (B : t.Hist) {A : t.Hist} {v : AllVPlace D.K} (h : History.At (· ≠ v) A) :
    t.lat (A ++ B) v = t.lat B v := by
  induction A with
  | nil => rfl
  | cons m A ih =>
    rw [List.cons_append, lat_cons_of_ne' t (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma deg_sub' (A B : t.Hist) (X : t.Cut) :
    t.deg A X - t.deg B X =
      ∑ᶠ v : AllVPlace D.K, VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [TapeFull.deg, TapeFull.deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (tape_wloss_support_finite t ..) (tape_wloss_support_finite t ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, TapeFull.loss, TapeFull.loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v)]
  ring

lemma lat_cons_le' (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical rw [tape_lat_cons]; split
  · intro x hx
    obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact add_mem ha.1 ((t.lat B v).down_le m.nonneg hb)
  · exact le_rfl

lemma lat_append_le' (A B : t.Hist) (v : AllVPlace D.K) :
    t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (lat_cons_le' t m _ _).trans ih

lemma deg_mono' {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (X : t.Cut) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, deg_sub']
  exact finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Tower.Sub.idx_nonneg _ (h v))

lemma deg_le_neg_ht' (B : t.Hist) (X : t.Cut) : t.deg B X ≤ -t.ht X := by
  have := deg_mono' t (A := B ++ []) (B := []) (lat_append_le' t B []) X
  simpa only [List.append_nil, deg_nil' t] using this

lemma deg_nonpos' (hv : t.Valid) (h : t.Small X) (B : t.Hist) : t.deg B X ≤ 0 :=
  (deg_le_neg_ht' t B X).trans (neg_nonpos.mpr (tape_ht_nonneg t hv h))

lemma red_bot' (hv : t.Valid) (v : AllVPlace D.K) : t.red v ⊥ = ⊥ :=
  (Tower.Sub.eq_of_rank bot_le (by
    rw [hv.rank_red _ (subset_closure (tape_small_bot t hv)), len_bot, Tower.Sub.rank_bot])).symm

lemma red_top' (hv : t.Valid) (v : AllVPlace D.K) : t.red v ⊤ = ⊤ :=
  Tower.Sub.eq_of_rank le_top (by
    rw [hv.rank_red _ (subset_closure (tape_small_top t hv)), tape_len_top t hv,
      Tower.Sub.rank_top, hv.vert_rank])

lemma deg_bot' (hv : t.Valid) (B : t.Hist) : t.deg B ⊥ = 0 := by
  have hht : t.ht ⊥ = 0 := by
    refine le_antisymm ?_ (tape_ht_nonneg t hv (tape_small_bot t hv))
    refine ciSup_le fun w => ?_
    rw [len_bot, mul_zero, zero_sub, neg_nonpos]
    exact Stage.Obj.Cut.len_nonneg _
  simp [TapeFull.deg, TapeFull.loss, red_bot' t hv, Tower.Sub.idx_bot, hht]

lemma small_inf' (hv : t.Valid) (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) :=
  (hv.delay_good []).inf h k

lemma small_sup' (hv : t.Valid) (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) :=
  (hv.delay_good []).sup h k

lemma ht_grade' (hv : t.Valid) {f : D.R} (hf : Op.Good D.n f) (h : t.Small X) (k : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.ht K + t.ht I ≤ t.ht X + t.ht Y + Op.cost D.n f * (len I - len Y) := by
  have H := hv.deg_grade (B := []) hf (by simp [History.On]) h k
  simp only [deg_nil' t] at H
  dsimp only; linarith

private lemma hom_id_map {C : ShaAvImpossibleV1.Stage} {A : C.Obj} (U : A.Cut) :
    (Stage.Obj.id A).map U = U := by
  apply le_antisymm
  · exact ((Stage.Obj.id A).gc U U).mpr le_rfl
  · exact ((Stage.Obj.id A).gc U _).mp le_rfl

lemma ht_submodular' (hv : t.Valid) (h : t.Small X) (k : t.Small Y) :
    t.ht (X ⊓ Y) + t.ht (X ⊔ Y) ≤ t.ht X + t.ht Y := by
  have h1 := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  have H := ht_grade' t hv h1.1 h k
  dsimp only at H
  rw [hv.act_one, h1.2, zero_mul, add_zero] at H
  have hmap : ∀ Z : t.Cut, (Stage.Obj.id t.Reg).map Z = Z := hom_id_map
  have hcomap : (Stage.Obj.id t.Reg).comap Y = Y := by
    apply le_antisymm
    · have := ((Stage.Obj.id t.Reg).gc ((Stage.Obj.id t.Reg).comap Y) Y).mpr le_rfl
      rwa [hmap] at this
    · exact ((Stage.Obj.id t.Reg).gc Y Y).mp (hmap Y).le
  change t.ht (X ⊓ (Stage.Obj.id t.Reg).comap Y) +
    t.ht ((Stage.Obj.id t.Reg).map X ⊔ Y) ≤ t.ht X + t.ht Y at H
  rwa [hmap X, hcomap] at H

lemma cheap_inf' (hv : t.Valid) (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊓ Y) := by
  have s := small_inf' t hv h.1 k.1
  exact ⟨s, le_antisymm (by
    linarith [ht_submodular' t hv h.1 k.1, h.2, k.2, tape_ht_nonneg t hv (small_sup' t hv h.1 k.1)])
    (tape_ht_nonneg t hv s)⟩

lemma cheap_sup' (hv : t.Valid) (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊔ Y) := by
  have s := small_sup' t hv h.1 k.1
  exact ⟨s, le_antisymm (by
    linarith [ht_submodular' t hv h.1 k.1, h.2, k.2, tape_ht_nonneg t hv (cheap_inf' t hv h k).1])
    (tape_ht_nonneg t hv s)⟩

lemma isClosed_cheap' (hv : t.Valid) : IsClosed {X : t.Cut | t.Cheap X} := by
  have h1 : IsClosed {X : t.Cut | t.Small X ∧ (0 : ℝ) ≤ t.deg [] X} :=
    (hv.delay_good []).closed.preimage (f := fun X => (X, (0 : ℝ))) (by fun_prop)
  have heq : {X : t.Cut | t.Cheap X} = {X : t.Cut | t.Small X ∧ (0 : ℝ) ≤ t.deg [] X} := by
    ext X; simp only [Set.mem_setOf_eq, TapeFull.Cheap, deg_nil' t, Left.nonneg_neg_iff]
    exact ⟨fun ⟨hs, hh⟩ => ⟨hs, hh.le⟩, fun ⟨hs, hh⟩ => ⟨hs, hh.antisymm (tape_ht_nonneg t hv hs)⟩⟩
  exact heq ▸ h1

lemma sp_inf' (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊓ Y) :=
  fun _ hf hp => le_inf
    (le_trans ((t.act _).map_mono inf_le_left) (h hf hp))
    (le_trans ((t.act _).map_mono inf_le_right) (k hf hp))

lemma sp_sup' (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊔ Y) :=
  fun _ hf hp => by
    change (t.act _).map (X ⊔ Y) ≤ X ⊔ Y
    exact ((t.act _).gc (X ⊔ Y) (X ⊔ Y)).mpr (sup_le
      (((t.act _).gc X (X ⊔ Y)).mp ((h hf hp).trans le_sup_left))
      (((t.act _).gc Y (X ⊔ Y)).mp ((k hf hp).trans le_sup_right)))

lemma sp_top' : t.Sp ⊤ := fun _ _ _ => Stage.Obj.Hom.Stable.top
lemma sp_bot' : t.Sp ⊥ := fun _ _ _ => Stage.Obj.Hom.Stable.bot

lemma isClosed_sp' : IsClosed {X : t.Cut | t.Sp X} := by
  simp only [TapeFull.Sp, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    Stage.Obj.Hom.isClosed_stable _

private lemma hom_map_comp_eq {C : ShaAvImpossibleV1.Stage} {A B E : C.Obj}
    (f : Stage.Obj.Hom A B) (g : Stage.Obj.Hom B E) (U : A.Cut) :
    (g.comp f).map U = g.map (f.map U) := by
  apply le_antisymm
  · exact ((g.comp f).gc ..).mpr (by
      rw [Stage.Obj.Hom.comp_comap]
      exact (f.gc ..).mp ((g.gc ..).mp le_rfl))
  · exact (g.gc ..).mpr ((f.gc ..).mpr (by
      rw [← Stage.Obj.Hom.comp_comap]
      exact ((g.comp f).gc ..).mp le_rfl))

private lemma hom_map_eq_comap_of_inv {C : ShaAvImpossibleV1.Stage} {A : C.Obj}
    (f g : Stage.Obj.Hom A A) (hfg : f.comp g = Stage.Obj.id A)
    (hgf : g.comp f = Stage.Obj.id A) (U : A.Cut) :
    f.map U = g.comap U := by
  apply le_antisymm
  · exact (g.gc _ U).mp (by rw [← hom_map_comp_eq, hgf, hom_id_map])
  · calc g.comap U = (Stage.Obj.id A).map (g.comap U) := (hom_id_map _).symm
      _ = f.map (g.map (g.comap U)) := by rw [← hfg, hom_map_comp_eq]
      _ ≤ f.map U := f.map_mono ((g.gc (g.comap U) U).mpr le_rfl)

private lemma hom_len_map_of_inv {C : ShaAvImpossibleV1.Stage} [C.Full] {A : C.Obj}
    (f g : Stage.Obj.Hom A A) (hfg : f.comp g = Stage.Obj.id A)
    (hgf : g.comp f = Stage.Obj.id A) (U : A.Cut) :
    len (f.map U) = len U := by
  rw [Stage.Obj.Hom.len_map]
  have hker : f.ker = ⊥ := by
    apply le_antisymm _ bot_le
    calc f.ker = (Stage.Obj.id A).map f.ker := (hom_id_map _).symm
      _ = g.map (f.map f.ker) := by rw [← hgf, hom_map_comp_eq]
      _ ≤ g.map ⊥ := g.map_mono ((f.gc f.ker ⊥).mpr le_rfl)
      _ = ⊥ := by apply le_antisymm ((g.gc ⊥ ⊥).mpr bot_le) bot_le
  rw [hker, gap, inf_bot_eq, len_bot, sub_zero]

private def homRIsoOfInv {C : ShaAvImpossibleV1.Stage} [C.Full] {A : C.Obj}
    (f g : Stage.Obj.Hom A A) (hfg : f.comp g = Stage.Obj.id A)
    (hgf : g.comp f = Stage.Obj.id A) : RIso A.Cut A.Cut where
  toOrderIso :=
    { toFun := f.map
      invFun := g.map
      left_inv := fun U => by rw [← hom_map_comp_eq, hgf, hom_id_map]
      right_inv := fun U => by rw [← hom_map_comp_eq, hfg, hom_id_map]
      map_rel_iff' := by
        intro U V; constructor
        · intro h
          calc U = (Stage.Obj.id A).map U := (hom_id_map U).symm
            _ = g.map (f.map U) := by rw [← hgf, hom_map_comp_eq]
            _ ≤ g.map (f.map V) := g.map_mono h
            _ = (Stage.Obj.id A).map V := by rw [← hom_map_comp_eq, hgf]
            _ = V := hom_id_map V
        · intro h; exact f.map_mono h }
  len_eq := hom_len_map_of_inv f g hfg hgf

def motion (hv : t.Valid) : GateAction t.Cut where
  toFun g := homRIsoOfInv (t.act (Op.gate g)) (t.act (Op.gate g⁻¹))
    (by
      change t.act (Op.gate g) * t.act (Op.gate g⁻¹) = 1
      rw [← hv.act_mul (op_rat_gate g) (op_rat_gate g⁻¹), ← op_gate_mul,
        mul_inv_cancel, op_gate_one, hv.act_one])
    (by
      change t.act (Op.gate g⁻¹) * t.act (Op.gate g) = 1
      rw [← hv.act_mul (op_rat_gate g⁻¹) (op_rat_gate g), ← op_gate_mul,
        inv_mul_cancel, op_gate_one, hv.act_one])
  map_one' := RIso.ext fun U => by
    change (t.act (Op.gate 1)).map U = U
    rw [op_gate_one, hv.act_one]
    exact hom_id_map U
  map_mul' g h := RIso.ext fun U => by
    change (t.act (Op.gate (g * h))).map U = (t.act (Op.gate g)).map ((t.act (Op.gate h)).map U)
    rw [op_gate_mul, hv.act_mul (op_rat_gate g) (op_rat_gate h)]
    exact hom_map_comp_eq (t.act (Op.gate h)) (t.act (Op.gate g)) U

lemma motion_apply (hv : t.Valid) (g : Gate) (X : t.Cut) :
    motion t hv g X = (t.act (Op.gate g)).map X := rfl

lemma small_motion' (hv : t.Valid) (h : t.Small X) (g : Gate) :
    t.Small (motion t hv g X) :=
  hv.small_map (op_good_gate (Fits.large D.S (n := D.n)) g).1 h

lemma send_gate_one (w : ℝ) : S.send (Op.gate (1 : Gate)) w w = Stage.Obj.id (S.V w).obj := by
  let n : ℕ := ⌈max w 0⌉₊
  let s : S.menu := S.long n
  have hw : w ≤ s.val.width := by
    have h1 : (max w 0) ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : s.val.width = (n : ℝ) + 1 := by
      simp [s, CabinetFull.long, Stamp.long, Stamp.width, Band.ell]; ring
    linarith [le_max_left w 0]
  rw [op_gate_one]
  have h1 := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  have hev := S.ev_send s h1.1 (w := w) (w' := w) (by rw [h1.2, add_zero])
  apply Stage.Obj.Hom.ext; intro x
  apply S.inj s hw
  have hx := congrArg (fun f => f x) hev
  rw [BAction.vert, show scriptLift D 1 = 1 from rfl, (S.slot s).act_one] at hx
  exact hx

lemma send_gate_mul (g₁ g₂ : Gate) (w : ℝ) :
    S.send (Op.gate (g₁ * g₂)) w w =
      (S.send (Op.gate g₁) w w).comp (S.send (Op.gate g₂) w w) := by
  let n : ℕ := ⌈max w 0⌉₊
  let s : S.menu := S.long n
  have hw : w ≤ s.val.width := by
    have h1 : (max w 0) ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : s.val.width = (n : ℝ) + 1 := by
      simp [s, CabinetFull.long, Stamp.long, Stamp.width, Band.ell]; ring
    linarith [le_max_left w 0]
  have hg1 := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g₁
  have hg2 := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g₂
  have hg12 := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) (g₁ * g₂)
  apply Stage.Obj.Hom.ext; intro x
  apply S.inj s hw
  have h12 := congrArg (fun f => f x) (S.ev_send s hg12.1 (by rw [hg12.2, add_zero]))
  have h1 := congrArg (fun f => f (S.send (Op.gate g₂) w w x))
    (S.ev_send s hg1.1 (by rw [hg1.2, add_zero]))
  have h2 := congrArg (fun f => f x) (S.ev_send s hg2.1 (by rw [hg2.2, add_zero]))
  have hl : (S.ev s w) ((S.send (Op.gate (g₁ * g₂)) w w) x) =
      ((S.slot s).vert (Op.gate (g₁ * g₂))) ((S.ev s w) x) := h12
  have hr : (S.ev s w) ((S.send (Op.gate g₁) w w) ((S.send (Op.gate g₂) w w) x)) =
      ((S.slot s).vert (Op.gate g₁)) (((S.slot s).vert (Op.gate g₂)) ((S.ev s w) x)) :=
    h1.trans (congrArg ((S.slot s).vert (Op.gate g₁)) h2)
  change (S.ev s w) ((S.send (Op.gate (g₁ * g₂)) w w) x) =
    (S.ev s w) ((S.send (Op.gate g₁) w w) ((S.send (Op.gate g₂) w w) x))
  rw [hl, hr]
  change ((S.slot s).vert (Op.gate (g₁ * g₂))) (S.ev s w x) =
    ((S.slot s).vert (Op.gate g₁)) (((S.slot s).vert (Op.gate g₂)) (S.ev s w x))
  rw [op_gate_mul, BAction.vert, BAction.vert, BAction.vert,
    show scriptLift D (Op.gate g₁ * Op.gate g₂) = scriptLift D (Op.gate g₁) * scriptLift D (Op.gate g₂) from rfl,
    (S.slot s).act_mul (scriptBopRat_lift (op_rat_gate g₁)) (scriptBopRat_lift (op_rat_gate g₂))]
  rfl

private lemma send_gate_inv (g : Gate) (w : ℝ) :
    (S.send (Op.gate g) w w).comp (S.send (Op.gate g⁻¹) w w) = Stage.Obj.id (S.V w).obj := by
  rw [← send_gate_mul, mul_inv_cancel, send_gate_one]

private lemma send_gate_inv' (g : Gate) (w : ℝ) :
    (S.send (Op.gate g⁻¹) w w).comp (S.send (Op.gate g) w w) = Stage.Obj.id (S.V w).obj := by
  rw [← send_gate_mul, inv_mul_cancel, send_gate_one]

lemma sat_motion' (hv : t.Valid) (g : Gate) (X : t.Cut) (w : ℝ) :
    t.sat (motion t hv g X) w = (S.send (Op.gate g) w w).map (t.sat X w) := by
  have hg := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g⁻¹).1
  have hcost := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g⁻¹).2
  have h := hv.sat_act hg (w := w) (w' := w) (by rw [hcost, add_zero]) X
  have heq : (t.act (Op.gate g⁻¹)).comap X = (t.act (Op.gate g)).map X :=
    (hom_map_eq_comap_of_inv (t.act (Op.gate g)) (t.act (Op.gate g⁻¹))
      (by
        change t.act (Op.gate g) * t.act (Op.gate g⁻¹) = 1
        rw [← hv.act_mul (op_rat_gate g) (op_rat_gate g⁻¹), ← op_gate_mul,
          mul_inv_cancel, op_gate_one, hv.act_one])
      (by
        change t.act (Op.gate g⁻¹) * t.act (Op.gate g) = 1
        rw [← hv.act_mul (op_rat_gate g⁻¹) (op_rat_gate g), ← op_gate_mul,
          inv_mul_cancel, op_gate_one, hv.act_one]) X).symm
  rw [motion_apply, ← heq, h]
  exact (hom_map_eq_comap_of_inv _ _ (send_gate_inv g w) (send_gate_inv' g w) (t.sat X w)).symm

lemma sec_motion' (hv : t.Valid) (g : Gate) (B : t.Hist) (X : t.Cut) (w : ℝ) :
    t.sec (B.instCut (motion t hv g)) (motion t hv g X) w =
      (S.send (Op.gate g) w w).map (t.sec B X w) := by
  have hm : (⇑((motion t hv g).toOrderIso) : t.Cut → t.Cut) = (t.act (Op.gate g)).map := rfl
  change t.sol (B.instCut ((motion t hv g).toOrderIso)) w ⊓ t.sat (motion t hv g X) w = _
  rw [hm, hv.sol_gate g B w, ← hm, sat_motion' t hv g X w]
  let e := homRIsoOfInv (S.send (Op.gate g) w w) (S.send (Op.gate g⁻¹) w w)
    (send_gate_inv g w) (send_gate_inv' g w)
  exact (e.toOrderIso.map_inf (t.sol B w) (t.sat X w)).symm

lemma deg_motion' (hv : t.Valid) (g : Gate) (B : t.Hist) (h : t.Small X) :
    t.deg (B.instCut (motion t hv g)) (motion t hv g X) = t.deg B X := by
  refine tendsto_nhds_unique (hv.sec_growth _ (small_motion' t hv h g)) ?_
  have h1 : ∀ w, len (t.sec (B.instCut (motion t hv g)) (motion t hv g X) w) -
      w * len (motion t hv g X) = len (t.sec B X w) - w * len X := fun w => by
    rw [sec_motion' t hv g B X w, (motion t hv g).len_eq,
      hom_len_map_of_inv _ _ (send_gate_inv g w) (send_gate_inv' g w)]
  simp_rw [h1]
  exact hv.sec_growth B h

lemma opt_motion' (hv : t.Valid) {B : t.Hist} {s : ℝ} (h : t.Opt B s X) (g : Gate) :
    t.Opt (B.instCut (motion t hv g)) s (motion t hv g X) := by
  refine ⟨small_motion' t hv h.1 g, ?_⟩
  rw [deg_motion' t hv g B h.1, (motion t hv g).len_eq]
  have hm : (⇑((motion t hv g).toOrderIso) : t.Cut → t.Cut) = (t.act (Op.gate g)).map := rfl
  change t.deg B X + s * len X = len (t.sol (B.instCut ((motion t hv g).toOrderIso)) s)
  rw [hm, hv.sol_gate g B s,
    hom_len_map_of_inv _ _ (send_gate_inv g s) (send_gate_inv' g s)]
  exact h.2

lemma hn_motion' (hv : t.Valid) (g : Gate) (B : t.Hist) (s : ℝ) :
    t.hn (B.instCut (motion t hv g)) s = motion t hv g (t.hn B s) := by
  have hm : (⇑((motion t hv g).toOrderIso) : t.Cut → t.Cut) = (t.act (Op.gate g)).map := rfl
  refine tendsto_nhds_unique
    (delay_right_limit (hv.delay_good _) (f := motion t hv g ∘ t.hn B)
      (fun r _ => opt_motion' t hv (tape_opt_hn t hv B r) g)).2 ?_
  change Tendsto (((motion t hv g).toOrderIso) ∘ t.hn B) (𝓝[>] s)
    (𝓝 (((motion t hv g).toOrderIso) (t.hn B s)))
  rw [hm]
  exact ((t.act (Op.gate g)).continuous_map.tendsto _).comp (tape_hn_right t hv B s)

/-! ## 3. TapeFull HN Price Flag (`TapeFull/Price.lean`) -/

def price' [FlagTheory.{1}] (B : t.Hist) : F t.Cut :=
  assemble (F t.Cut) fun s => t.hn B (-s)

lemma atPrice' [FlagTheory.{1}] (hv : t.Valid) (B : t.Hist) :
    AtPrice' (t.delay B) (price' t B) := by
  have hopt_bot : t.Opt B 0 ⊥ := by
    obtain ⟨Y, hY, eq⟩ := (hv.delay_good B).attain 0
    refine ⟨tape_small_bot t hv, ((hv.delay_good B).bound (tape_small_bot t hv) 0).antisymm ?_⟩
    rw [← eq]
    change t.deg B Y + 0 * len Y ≤ t.deg B ⊥ + 0 * len ⊥
    rw [deg_bot' t hv, zero_mul, zero_mul, add_zero, add_zero]
    exact deg_nonpos' t hv hY B
  exact delay_good_atPrice (hv.delay_good B) (deg_bot' t hv B) hopt_bot (tape_opt_top t hv B)

lemma cut_price' [FlagTheory.{1}] (hv : t.Valid) (B : t.Hist) (s : ℝ) :
    cut (price' t B) s = t.hn B (-s) :=
  (atPrice' t hv B).cut_eq s

lemma deg_le_pair' [FlagTheory.{1}] (hv : t.Valid) (B : t.Hist) (h : t.Small X) :
    t.deg B X ≤ pair (price' t B) (ind X : F t.Cut) :=
  (atPrice' t hv B).support h

lemma deg_eq_pair' [FlagTheory.{1}] (hv : t.Valid) {B : t.Hist} {s : ℝ} (h : t.Opt B s X) :
    t.deg B X = pair (price' t B) (ind X : F t.Cut) :=
  (atPrice' t hv B).eq_pair h

lemma len_price' [FlagTheory.{1}] (hv : t.Valid) (B : t.Hist) :
    len (price' t B) = t.deg B ⊤ :=
  (atPrice' t hv B).deg_top.symm

lemma price_motion' [FlagTheory.{1}] (hv : t.Valid) (g : Gate) (B : t.Hist) :
    price' t (B.instCut (motion t hv g)) = gateAct (motion t hv) g (price' t B) := by
  refine cut_ext' fun s => ?_
  rw [gateAct_cut', cut_price' t hv, cut_price' t hv, hn_motion' t hv]

end Tp

end Conjectures.Bsd.PriceFixed

end
end P06bTapeMotionAndPrice

section P07aStatesAndPrice

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

State lattice, motion equivariance, stored histories, and vertical price definitions
over `Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFull` (universe `1`, `FlagTheory.{1}`).
Adapted from `OAI/NumberTheory/ShaFiniteness/{Flags/SimpleDensity,Ops/{States,Price}}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShowCurtain
open Set Filter Topology

/-! ## 0. Pure operators commute with `Op.gate` & `SimpleOn'` density -/

section OpPureCommSec
open scoped Classical

private theorem payload_fromPayload_p7 {I : NSA.Obj.{0}} (d : GermKit.G D.{0})
    (hd : tok d = I.token) : payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem ev_reidx_p7 {j : ShelfModel.Stage} {r : Reidx j} {Q : Sample → Prop}
    (h : ∀ᶠ k in base j, Q k) : ∀ᶠ k in base r.stage, Q (r k) := by
  change ∀ᶠ k in full, Q (trim j k) at h
  change ∀ᶠ k in full, Q (r.run (trim r.stage k))
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    have h' : r.run (trim r.stage k) = trim j k := ek
    rw [h']; exact hk

private theorem ev_of_reidx_p7 {j : ShelfModel.Stage} {r : Reidx j} {Q : Sample → Prop}
    (h : ∀ᶠ k in base r.stage, Q (r k)) : ∀ᶠ k in base j, Q k := by
  change ∀ᶠ k in full, Q (r.run (trim r.stage k)) at h
  change ∀ᶠ k in full, Q (trim j k)
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    have h' : r.run (trim r.stage k) = trim j k := ek
    rwa [h'] at hk

theorem op_pure_commute_gate {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {A : Op S K G} (hA : A.Pure) (g₀ : G) :
    Commute A (Op.gate (S := S) (K := K) g₀) := by
  show A * Op.gate g₀ = Op.gate g₀ * A
  let hS := (inferInstance : HIdx S)
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  have hM0 : (opObj S K G).token = g st (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0]; rfl
  let pm := exists_pay ((tok_payload A).trans hM0)
  let rm := pm.choose
  let av := pm.choose_spec.choose
  have hpA0 : payload A = pay rm.stage av := pm.choose_spec.choose_spec.symm
  have hsupp0 : ∀ᶠ k in base rm.stage, ∀ i i' g, (av k i i').coeff g ≠ 0 → g = 1 := by
    have h : ∀ᶠ k in base rm.stage, ∀ i i' g, (av k i i').coeff g ≠ 0 → g ∈ ({1} : Set G) := hA
    exact h.mono fun k hk i i' g hg => by simpa using hk i i' g hg
  let pg := exists_pay ((tok_payload (Op.gate (S := S) (K := K) g₀)).trans hM0)
  have hF0 : (FintObj S).token = g st (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, hS0]; rfl
  have hD0 : (DecEqObj S).token = g st (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS0]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF0)
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD0)
  let s1 := rm.stage.joint pf.choose.stage
  let s2 := s1.joint pd.choose.stage
  let s := s2.joint pg.choose.stage
  let rA := (Reidx.grow (ShelfModel.Stage.le_joint_left rm.stage pf.choose.stage)).comp
    ((Reidx.grow (ShelfModel.Stage.le_joint_left s1 pd.choose.stage)).comp
     (Reidx.grow (ShelfModel.Stage.le_joint_left s2 pg.choose.stage)))
  let rF := (Reidx.grow (ShelfModel.Stage.le_joint_right rm.stage pf.choose.stage)).comp
    ((Reidx.grow (ShelfModel.Stage.le_joint_left s1 pd.choose.stage)).comp
     (Reidx.grow (ShelfModel.Stage.le_joint_left s2 pg.choose.stage)))
  let rD := (Reidx.grow (ShelfModel.Stage.le_joint_right s1 pd.choose.stage)).comp
    (Reidx.grow (ShelfModel.Stage.le_joint_left s2 pg.choose.stage))
  let rG := Reidx.grow (ShelfModel.Stage.le_joint_right s2 pg.choose.stage)
  let rf := pf.choose.comp rF
  let rd := pd.choose.comp rD
  let rm' := rm.comp rA
  let rg' := pg.choose.comp rG
  let α k := α0 (rm' k)
  let f0 k : D.{0} := ⟨Fintype (α0 (rf k)), pf.choose_spec.choose (rF k)⟩
  let d0 k : D.{0} := ⟨DecidableEq (α0 (rd k)), pd.choose_spec.choose (rD k)⟩
  let a0 k : D.{0} := ⟨Matrix (α0 (rm' k)) (α0 (rm' k)) (MonoidAlgebra K G), av (rA k)⟩
  let gt0 k : D.{0} := ⟨Matrix (α0 (rg' k)) (α0 (rg' k)) (MonoidAlgebra K G), pg.choose_spec.choose (rG k)⟩
  have hα : S.token = g s α := hS0.trans (g_reidx rm' α0).symm
  have hαf : ∀ᶠ k in base s, α0 (rf k) = α k :=
    geq.mp ((g_reidx rf α0).trans (hS0.symm.trans hα))
  have hαd : ∀ᶠ k in base s, α0 (rd k) = α k :=
    geq.mp ((g_reidx rd α0).trans (hS0.symm.trans hα))
  have hαg : ∀ᶠ k in base s, α0 (rg' k) = α k :=
    geq.mp ((g_reidx rg' α0).trans (hS0.symm.trans hα))
  have hf_pay : payload hS.idxFin = g s f0 :=
    pf.choose_spec.choose_spec.symm.trans (g_reidx rF _).symm
  have hd_pay : payload hS.idxDec = g s d0 :=
    pd.choose_spec.choose_spec.symm.trans (g_reidx rD _).symm
  have ha_pay : payload A = g s a0 := hpA0.trans (g_reidx rA _).symm
  have hg_pay : payload (Op.gate (S := S) (K := K) g₀) = g s gt0 :=
    pg.choose_spec.choose_spec.symm.trans (g_reidx rG _).symm
  -- Also characterize `Op.gate g₀` payload directly from its definition
  have hgate_eq : ∀ᶠ k in base s,
      (d0 k).type = DecidableEq (α k) ∧
      ∃ h : (d0 k).type = DecidableEq (α k),
        gt0 k =
          letI := cast h (d0 k).val
          (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0}) := by
    let pfp := exists_pay ((tok_payload hS.idxFin).trans hF0)
    let pdp := exists_pay ((tok_payload hS.idxDec).trans (hD0.trans (g_reidx pfp.choose _).symm))
    let r1 := pfp.choose.comp pdp.choose
    have hgate_def : payload (Op.gate (S := S) (K := K) g₀) =
        pay pdp.choose.stage (fun k =>
          letI := pdp.choose_spec.choose k
          Matrix.diagonal (fun _ : α0 (r1 k) => MonoidAlgebra.single g₀ (1 : K))) :=
      congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
    let sj := s.joint pdp.choose.stage
    let rL := Reidx.grow (ShelfModel.Stage.le_joint_left s pdp.choose.stage)
    let rR := Reidx.grow (ShelfModel.Stage.le_joint_right s pdp.choose.stage)
    have hα_lr : ∀ᶠ k in base sj, α0 (r1 (rR k)) = α (rL k) :=
      geq.mp (((g_reidx rR _).trans (g_reidx r1 α0)).trans (hS0.symm.trans (hα.trans (g_reidx rL α).symm)))
    have hd_lr : ∀ᶠ k in base sj,
        (⟨DecidableEq (α0 (r1 (rR k))), pdp.choose_spec.choose (rR k)⟩ : D.{0}) = d0 (rL k) :=
      geq.mp ((g_reidx rR _).trans (pdp.choose_spec.choose_spec.trans (hd_pay.trans (g_reidx rL d0).symm)))
    have hg_lr : ∀ᶠ k in base sj,
        (⟨Matrix (α0 (r1 (rR k))) (α0 (r1 (rR k))) (MonoidAlgebra K G),
          letI := pdp.choose_spec.choose (rR k)
          Matrix.diagonal (fun _ : α0 (r1 (rR k)) => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0}) = gt0 (rL k) :=
      geq.mp ((g_reidx rR _).trans (hgate_def.symm.trans (hg_pay.trans (g_reidx rL gt0).symm)))
    refine ev_of_reidx_p7 (r := rL) ?_
    filter_upwards [hα_lr, hd_lr, hg_lr] with k ea ed eg
    have ht : (d0 (rL k)).type = DecidableEq (α (rL k)) :=
      (congrArg D.type ed.symm).trans (by change DecidableEq (α0 (r1 (rR k))) = _; rw [ea])
    refine ⟨ht, ht, ?_⟩
    have haux : ∀ {β γ : Type} (eb : β = γ) (dec : DecidableEq β) (d : D.{0})
        (ed' : (⟨DecidableEq β, dec⟩ : D.{0}) = d) (hd' : d.type = DecidableEq γ),
        (letI := cast hd' d.val
         (⟨Matrix γ γ (MonoidAlgebra K G),
           Matrix.diagonal (fun _ : γ => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0})) =
        (⟨Matrix β β (MonoidAlgebra K G),
           @Matrix.diagonal β (MonoidAlgebra K G) (Classical.decEq β) _
             (fun _ : β => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0}) := by
      intro β γ eb dec d ed' hd'
      subst eb; subst ed'
      exact congrArg (fun M => ({ type := Matrix β β (MonoidAlgebra K G), val := M } : D.{0}))
        (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [Matrix.diagonal, hij])
    exact (eg.symm.trans (haux ea (pdp.choose_spec.choose (rR k)) (d0 (rL k)) ed ht).symm)
  -- Compute payload of `A * Op.gate g₀` and `Op.gate g₀ * A`
  have hmul_pay : ∀ (X Y : Op S K G) (x0 y0 : Sample → D.{0}),
      payload X = g s x0 → payload Y = g s y0 →
      payload (X * Y) = g s (fun k =>
        if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
          letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
          (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            dToMat (α k) (MonoidAlgebra K G) (x0 k) * dToMat (α k) (MonoidAlgebra K G) (y0 k)⟩ : D.{0})
        else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
    intro X Y x0 y0 hx hy
    let hidx := NSA.G.map₃ (fun β f ed =>
      if h : f.type = Fintype β ∧ ed.type = DecidableEq β then
        (⟨β, cast h.1 f.val, cast h.2 ed.val⟩ : Σ β : Type, Fintype β × DecidableEq β)
      else ⟨PUnit, inferInstance, inferInstance⟩)
      S.token (payload hS.idxFin) (payload hS.idxDec)
    let d := GermKit.G.map₂ (fun (p : Σ β : Type, Fintype β × DecidableEq β) (ab : D.{0} × D.{0}) =>
      letI := p.2.1; letI := p.2.2
      (⟨Matrix p.1 p.1 (MonoidAlgebra K G),
        dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
      hidx (GermKit.G.map₂ Prod.mk (payload X) (payload Y))
    have hfd : ∀ᶠ k in base s, (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) :=
      (hαf.and hαd).mono fun k ⟨hf', hd'⟩ => ⟨by dsimp [f0]; rw [hf'], by dsimp [d0]; rw [hd']⟩
    have hd : tok d = (opObj S K G).token := by
      dsimp only [d, hidx]; change tok _ = (HMatrix S S (MonoidAlgebra K G)).token
      rw [hmat_tok S (MonoidAlgebra K G), hα, hf_pay, hd_pay, hx, hy]
      simp only [tok, GermKit.G.map_g, GermKit.G.map₂_g, NSA.G.map₃_g]
      exact geq.mpr (hfd.mono fun k hk => by dsimp only; rw [dite_eq_left hk])
    change payload (fromPayload (opObj S K G) d hd) = _
    rw [payload_fromPayload_p7]
    dsimp only [d, hidx]
    rw [hα, hf_pay, hd_pay, hx, hy]
    simp only [GermKit.G.map₂_g, NSA.G.map₃_g]
    exact geq.mpr (hfd.mono fun k hk => by dsimp only; rw [dite_eq_left hk, dite_eq_left hk])
  apply (opObj S K G).store.injective; apply Subtype.ext
  change payload (A * Op.gate g₀) = payload (Op.gate g₀ * A)
  rw [hmul_pay A (Op.gate g₀) a0 gt0 ha_pay hg_pay,
      hmul_pay (Op.gate g₀) A gt0 a0 hg_pay ha_pay]
  apply geq.mpr
  filter_upwards [hαf, hαd, hgate_eq, ev_reidx_p7 (r := rA) hsupp0] with k hf' hd' ⟨_, hdt, hgt⟩ hsp
  have hfd : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) :=
    ⟨by dsimp [f0]; rw [hf'], hdt⟩
  rw [dite_eq_left hfd, dite_eq_left hfd, hgt]
  letI := cast hfd.1 (f0 k).val
  letI := cast hfd.2 (d0 k).val
  have ha_eq : dToMat (α k) (MonoidAlgebra K G) (a0 k) = av (rA k) := dToMat_mk _
  have hg_eq : dToMat (α k) (MonoidAlgebra K G)
      (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))⟩ : D.{0}) =
      Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K)) := dToMat_mk _
  rw [ha_eq, hg_eq]
  have hcomm_mat : ∀ {β : Type} (fi : Fintype β) (dec1 dec2 : DecidableEq β)
      (M : Matrix β β (MonoidAlgebra K G)),
      (∀ i j g, (M i j).coeff g ≠ 0 → g = 1) →
      letI := fi
      M * (@Matrix.diagonal β (MonoidAlgebra K G) dec1 _
        (fun _ : β => MonoidAlgebra.single g₀ (1 : K))) =
      (@Matrix.diagonal β (MonoidAlgebra K G) dec2 _
        (fun _ : β => MonoidAlgebra.single g₀ (1 : K))) * M := by
    intro β fi dec1 dec2 M hsp'
    have hdeq : dec1 = dec2 := Subsingleton.elim _ _
    subst hdeq
    letI := fi
    letI := dec1
    apply Matrix.ext; intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hpure_ij : M i j = MonoidAlgebra.single (1 : G) ((M i j).coeff 1) := by
      ext g
      by_cases hg : g = 1
      · subst hg; simp [MonoidAlgebra.coeff_single]
      · have h0 : (M i j).coeff g = 0 := by by_contra hne; exact hg (hsp' i j g hne)
        rw [h0]
        change (0 : K) = Finsupp.single (1 : G) ((M i j).coeff 1) g
        rw [Finsupp.single_apply, ite_eq_right (fun e => hg e.symm)]
    rw [hpure_ij, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, one_mul, mul_one]
  refine congrArg (fun M => ({ type := Matrix (α k) (α k) (MonoidAlgebra K G), val := M } : D.{0})) ?_
  exact hcomm_mat (cast hfd.1 (f0 k).val) _ _ (av (rA k)) hsp

end OpPureCommSec

/-! ## 1. `SimpleOn'` density (`Flags/SimpleDensity.lean`) -/

section SimpleDensitySec
variable {X : Type 1} [Flags X] [FlagTheory.{1}] {D : Set (Obj X)} {x : X}

lemma IsBasisLattice.simpleOn_flag' (b : IsBasisLattice D) (g : Levels)
    {a : Fin g.n → Obj X} (ha : ∀ i, a i ∈ D) :
    SimpleOn' D (g.flag a : X) := by
  refine ⟨(g.supports_flag _).simple, fun t => ?_⟩
  rw [g.cut_flag_eq, Levels.extend]
  have hinner : ∀ i : Fin (g.n + 1),
      (⨆ (_ : t ≤ g.val i), Fin.cons (α := fun _ => Obj X) ⊤ a i) ∈ D := by
    intro i
    by_cases hi : t ≤ g.val i
    · rw [ciSup_pos hi]
      cases i using Fin.cases with
      | zero => exact b.top_mem
      | succ j => exact ha j
    · rw [ciSup_neg hi, sSup_empty]
      exact b.bot_mem
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_mem D b.bot_mem
    (fun _ ha _ hb => b.supClosed ha hb) _ _ fun i _ => hinner i

lemma IsBasisLattice.mem_closure_simpleOn_iff' (b : IsBasisLattice D) :
    x ∈ closure {y | SimpleOn' D y} ↔ Lives b.complete x := by
  constructor
  · intro hx
    have hsub : {y : X | SimpleOn' D y} ⊆ {y : X | Lives b.complete y} :=
      fun _ h t => b.subset_complete (h.mem t)
    exact closure_minimal hsub (lives_closed' b.complete isClosed_closure) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (Levels.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    apply map_mem_closure (Levels.continuous_flag _) (s := univ.pi fun _ => D)
    · rw [closure_pi_set]
      exact fun _ _ => hx _
    · exact fun _ h => b.simpleOn_flag' _ (fun i => h i trivial)

lemma IsBasisLattice.dense_simpleOn' (b : IsBasisLattice D) (h : Dense D) :
    Dense {x : X | SimpleOn' D x} :=
  fun _ => b.mem_closure_simpleOn_iff'.mpr (fun _ => h _)

lemma dense_simple' : Dense {x : X | Simple x} :=
  (isBasisLattice_univ.dense_simpleOn' dense_univ).mono
    (s₁ := {x : X | SimpleOn' univ x}) (fun _ (h : SimpleOn' univ _) => h.simple)

end SimpleDensitySec

end Conjectures.Bsd.PriceFixed

namespace Conjectures.Bsd.PriceFixed.Fsq

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.PriceFixed
open Set Filter Topology

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

private lemma isClosed_sublat' {L : Type*} [RankLat L] (T : CompleteSublattice L) :
    IsClosed (T : Set L) :=
  (completeSpace_coe_iff_isComplete.mp (FoldedSqFull.instRankLatSublat T).complete).isClosed

/-! ## 2. `Nice`, `states`, `motion`, and `cheapLattice` (`Ops/States.lean`) -/

private lemma hom_one_map' {C : ShaAvImpossibleV1.Stage} {A : C.Obj} (U : A.Cut) :
    (1 : Stage.Obj.Hom A A).map U = U :=
  Stage.Obj.Hom.one_map U

private lemma hom_one_comap' {C : ShaAvImpossibleV1.Stage} {A : C.Obj} (U : A.Cut) :
    (1 : Stage.Obj.Hom A A).comap U = U :=
  Stage.Obj.Hom.one_comap U

lemma nice_top' : S.Nice ⊤ :=
  ⟨⟨S.tie.top, tape_small_top S.tape S.tape_valid⟩, Tp.sp_top' S.tape⟩

lemma nice_bot' : S.Nice ⊥ :=
  ⟨⟨S.tie.bot, tape_small_bot S.tape S.tape_valid⟩, Tp.sp_bot' S.tape⟩

lemma nice_inf' {X Y : S.tape.Cut} (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊓ Y) := by
  have h1 := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  have hg := (S.tie.grade h.good k.good h1.1).1
  rw [S.tape_valid.act_one, hom_one_comap'] at hg
  exact ⟨⟨hg, Tp.small_inf' S.tape S.tape_valid h.small k.small⟩,
    Tp.sp_inf' S.tape h.inv k.inv⟩

lemma nice_sup' {X Y : S.tape.Cut} (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊔ Y) := by
  have h1 := op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))
  have hg := (S.tie.grade h.good k.good h1.1).2
  rw [S.tape_valid.act_one, hom_one_map'] at hg
  exact ⟨⟨hg, Tp.small_sup' S.tape S.tape_valid h.small k.small⟩,
    Tp.sp_sup' S.tape h.inv k.inv⟩

lemma good_map' {X : S.tape.Cut} (h : S.Good X) {f : D.R} (hf : Op.Good D.n f) :
    S.Good ((S.tape.act f).map X) := by
  have hg := (S.tie.grade h S.tie.bot hf).2
  simpa using hg

lemma good_motion' {X : S.tape.Cut} (h : S.Good X) (g : Gate) :
    S.Good (Tp.motion S.tape S.tape_valid g X) :=
  good_map' S h (op_good_gate (Fits.large D.S (n := D.n)) g).1

lemma sp_motion' {X : S.tape.Cut} (h : S.tape.Sp X) (g : Gate) :
    S.tape.Sp (Tp.motion S.tape S.tape_valid g X) := by
  intro f hf hp
  have hrg := op_rat_gate (S := D.S) (K := D.K) (n := D.n) g
  have hrf := op_good_rat hf
  have hcomm : (S.tape.act f).comp (S.tape.act (Op.gate g)) =
      (S.tape.act (Op.gate g)).comp (S.tape.act f) := by
    change S.tape.act f * S.tape.act (Op.gate g) = S.tape.act (Op.gate g) * S.tape.act f
    rw [← S.tape_valid.act_mul hrf hrg, (op_pure_commute_gate hp g).eq,
      S.tape_valid.act_mul hrg hrf]
  exact Stage.Obj.Hom.Stable.map (h hf hp) hcomm

lemma nice_motion' {X : S.tape.Cut} (h : S.Nice X) (g : Gate) :
    S.Nice (Tp.motion S.tape S.tape_valid g X) :=
  ⟨⟨good_motion' S h.good g, Tp.small_motion' S.tape S.tape_valid h.small g⟩,
    sp_motion' S h.inv g⟩

lemma basis_nice' : IsBasisLattice {X : S.tape.Cut | S.Nice X} where
  supClosed _ _ h k := nice_sup' S h k
  infClosed _ _ h k := nice_inf' S h k
  top_mem := nice_top' S
  bot_mem := nice_bot' S

private lemma states_le' {L : CompleteSublattice S.tape.Cut}
    (hn : ∀ ⦃X⦄, S.Nice X → X ∈ L)
    (hm : ∀ g ⦃X⦄, X ∈ L → Tp.motion S.tape S.tape_valid g X ∈ L) :
    S.states ≤ L :=
  sInf_le ⟨hn, hm⟩

private lemma mem_sInf_csl' {α : Type*} [CompleteLattice α]
    {T : Set (CompleteSublattice α)} {x : α} (h : ∀ L ∈ T, x ∈ L) : x ∈ sInf T := by
  let K : CompleteSublattice α :=
    CompleteSublattice.mk' {y : α | ∀ L ∈ T, y ∈ L}
      (fun s hs L hL => L.sSupClosed' fun y hy => hs hy L hL)
      (fun s hs L hL => L.sInfClosed' fun y hy => hs hy L hL)
  have hle : K ≤ sInf T := le_sInf fun L hL y hy => hy L hL
  exact SetLike.le_def.mp hle h

lemma nice_mem_states' {X : S.tape.Cut} (h : S.Nice X) : X ∈ S.states :=
  mem_sInf_csl' fun _ hL => hL.1 h

lemma motion_mem_states' (g : Gate) {X : S.tape.Cut} (h : X ∈ S.states) :
    Tp.motion S.tape S.tape_valid g X ∈ S.states :=
  mem_sInf_csl' fun L hL => hL.2 g (SetLike.le_def.mp (sInf_le hL) h)

lemma mem_states_iff' {X : S.tape.Cut} : X ∈ S.states ↔ X ∈ closure {X | S.Nice X} := by
  constructor
  · intro h
    refine states_le' S (L := (basis_nice' S).complete)
      (fun _ h => subset_closure h) (fun g Y k => ?_) h
    exact Set.MapsTo.closure (fun _ h => nice_motion' S h g)
      (S.tape.act (Op.gate g)).continuous_map k
  · exact fun h => closure_minimal (fun _ h => nice_mem_states' S h) (isClosed_sublat' S.states) h

lemma state_good' (X : S.states) : S.Good X.val :=
  closure_minimal (s := {Y : S.tape.Cut | S.Nice Y}) (t := {Y | S.Good Y})
    (fun _ h => h.good) S.tie.closed ((mem_states_iff' S).mp X.property)

lemma state_inv' (X : S.states) : S.tape.Sp X.val :=
  closure_minimal (s := {Y : S.tape.Cut | S.Nice Y}) (t := {Y | S.tape.Sp Y})
    (fun _ h => h.inv) (Tp.isClosed_sp' S.tape) ((mem_states_iff' S).mp X.property)

lemma state_adm' (X : S.states) : S.tape.Adm X.val := S.tie.adm (state_good' S X)

lemma nice_iff_small' (X : S.states) : S.Nice X.val ↔ S.tape.Small X.val :=
  ⟨fun h => h.small, fun h => ⟨⟨state_good' S X, h⟩, state_inv' S X⟩⟩

def finSet' : Set S.states := {X | S.Nice X.val}

lemma basis_fin' : IsBasisLattice (finSet' S) where
  supClosed _ _ h k := nice_sup' S h k
  infClosed _ _ h k := nice_inf' S h k
  top_mem := nice_top' S
  bot_mem := nice_bot' S

lemma dense_fin' : Dense (finSet' S) := by
  rw [Dense]
  intro X
  have hcl : X.val ∈ closure {Y : S.tape.Cut | S.Nice Y} := (mem_states_iff' S).mp X.property
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ hcl
  intro Y hY
  exact ⟨⟨Y, nice_mem_states' S hY⟩, hY, rfl⟩

lemma cheap_bot' : S.tape.Cheap (⊥ : S.states).val := S.tape_valid.cheap_bot
lemma cheap_top' : S.tape.Cheap (⊤ : S.states).val := S.tape_valid.cheap_top

lemma cheap_motion' {X : S.tape.Cut} (h : S.tape.Cheap X) (g : Gate) :
    S.tape.Cheap (Tp.motion S.tape S.tape_valid g X) := by
  have hs := Tp.small_motion' S.tape S.tape_valid h.1 g
  refine ⟨hs, le_antisymm ?_ (tape_ht_nonneg S.tape S.tape_valid hs)⟩
  have hg := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g
  have H := Tp.ht_grade' S.tape S.tape_valid hg.1 h.1 (tape_small_bot S.tape S.tape_valid)
  dsimp only at H
  simp only [S.tape_valid.cheap_bot.2, sup_bot_eq, len_bot, hg.2, zero_mul, add_zero] at H
  have hK := tape_ht_nonneg S.tape S.tape_valid
    (Tp.small_inf' S.tape S.tape_valid h.1
      (S.tape_valid.small_comap hg.1 (tape_small_bot S.tape S.tape_valid)))
  rw [Tp.motion_apply]
  linarith [h.2]

lemma basis_cheap' : IsBasisLattice (S.cheapSet) where
  supClosed _ _ h k := Tp.cheap_sup' S.tape S.tape_valid h k
  infClosed _ _ h k := Tp.cheap_inf' S.tape S.tape_valid h k
  top_mem := cheap_top' S
  bot_mem := cheap_bot' S

lemma isClosed_cheap' : IsClosed (S.cheapSet) :=
  (Tp.isClosed_cheap' S.tape S.tape_valid).preimage continuous_subtype_val

def cheapLattice' : CompleteSublattice S.states :=
  ofClosed' S.cheapSet (cheap_bot' S) (cheap_top' S)
    (basis_cheap' S).supClosed (basis_cheap' S).infClosed (isClosed_cheap' S)

lemma mem_cheapLattice' {X : S.states} : X ∈ cheapLattice' S ↔ S.tape.Cheap X.val := Iff.rfl

lemma cheap_nice' {X : S.states} (h : S.tape.Cheap X.val) : S.Nice X.val :=
  (nice_iff_small' S X).mpr h.1

lemma exists_motion' :
    ∃ ρ : GateAction S.states,
      ∀ g (X : S.states), (ρ g X).val = (S.tape.act (Op.gate g)).map X.val := by
  let m := Tp.motion S.tape S.tape_valid
  let f (g : Gate) (X : S.states) : S.states :=
    ⟨m g X.val, motion_mem_states' S g X.property⟩
  let ρ : GateAction S.states :=
    { toFun := fun g =>
        { toOrderIso :=
            { toFun := f g
              invFun := f g⁻¹
              left_inv := fun X => Subtype.ext (by
                change m g⁻¹ (m g X.val) = X.val
                have := congrArg (fun e => e X.val) (m.map_mul g⁻¹ g)
                rw [inv_mul_cancel, m.map_one] at this
                exact this.symm)
              right_inv := fun X => Subtype.ext (by
                change m g (m g⁻¹ X.val) = X.val
                have := congrArg (fun e => e X.val) (m.map_mul g g⁻¹)
                rw [mul_inv_cancel, m.map_one] at this
                exact this.symm)
              map_rel_iff' := fun {X Y} => (m g).toOrderIso.map_rel_iff }
          len_eq := fun X => (m g).len_eq X.val }
      map_one' := RIso.ext fun X => Subtype.ext (by
        change m 1 X.val = X.val
        have := congrArg (fun e => e X.val) m.map_one
        exact this)
      map_mul' := fun g h => RIso.ext fun X => Subtype.ext (by
        change m (g * h) X.val = m g (m h X.val)
        have := congrArg (fun e => e X.val) (m.map_mul g h)
        exact this) }
  exact ⟨ρ, fun _ _ => rfl⟩

lemma coe_motion' (g : Gate) (X : S.states) :
    (S.motion g X).val = Tp.motion S.tape S.tape_valid g X.val :=
  Classical.epsilon_spec (exists_motion' S) g X

/-! ## 3. `rawFlag` push helpers -/

variable [FlagTheory.{1}]

abbrev rawFlag' (x : FoldedSqFull.State S) : F S.tape.Cut :=
  push (Subtype.val : S.states → S.tape.Cut) x

lemma rate_raw' : rate (F S.tape.Cut) = 1 :=
  (rate_F' S.tape.Cut).trans S.tape_valid.total_cut

lemma embed_states' : Embed 1 (Subtype.val : S.states → S.tape.Cut) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ h := h
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

lemma isometry_rawFlag' : Isometry (rawFlag' S) :=
  Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
    rw [embed_dist_push_sq (embed_states' S), one_mul]

lemma len_rawFlag' (x : FoldedSqFull.State S) : len (rawFlag' S x) = len x :=
  (grade_len_push (embed_states' S).toGrade x).trans (one_mul _)

lemma pair_rawFlag' (x y : FoldedSqFull.State S) :
    pair (rawFlag' S x) (rawFlag' S y) = pair x y :=
  (embed_pair_push (embed_states' S) x y).trans (one_mul _)

lemma rawFlag_le_rawFlag' (x y : FoldedSqFull.State S) :
    rawFlag' S x ≤ rawFlag' S y ↔ x ≤ y := by
  have hp : Push 1 (Subtype.val : S.states → S.tape.Cut) :=
    embed_toPush (embed_states' S)
  constructor
  · intro h; refine le_iff_cut.mpr fun t => ?_
    have k := cut_mono' h t
    rw [rawFlag', push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut) hp,
        push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut) hp] at k
    exact k
  · intro h; refine le_iff_cut.mpr fun t => ?_
    rw [rawFlag', push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut) hp,
        push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut) hp]
    exact cut_mono' h t

lemma rawFlag_ind' (X : S.states) :
    rawFlag' S (ind X : FoldedSqFull.State S) = ind X.val :=
  push_ind' (X := FoldedSqFull.State S) (Y := F S.tape.Cut)
    (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S)) X

lemma rawFlag_zero' : rawFlag' S 0 = 0 :=
  push_zero' (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S))

lemma rawFlag_shift' (x : FoldedSqFull.State S) (a : ℝ) :
    rawFlag' S (shift x a) = shift (rawFlag' S x) a :=
  push_shift' (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S)) x a

lemma rawFlag_act' (k : Gate) (x : FoldedSqFull.State S) :
    rawFlag' S (gateAct S.motion k x) =
      gateAct (Tp.motion S.tape S.tape_valid) k (rawFlag' S x) :=
  push_gateAct' (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S))
    (coe_motion' S k) x

/-! ## 4. Stored histories, `charges`, `gridPrice`, `simplePrice`, `price` (`Ops/Price.lean`) -/

structure Stored' (B : S.tape.Hist) : Prop where
  active : B.Active
  on_states : B.On (· ∈ S.states)

lemma Stored'.good {S : FoldedSqFull D} {B : S.tape.Hist} (h : Stored' S B) :
    B.On S.Good :=
  fun m hm => state_good' S ⟨m.X, h.on_states m hm⟩

lemma Stored'.inv {S : FoldedSqFull D} {B : S.tape.Hist} (h : Stored' S B) :
    B.On S.tape.Sp :=
  fun m hm => state_inv' S ⟨m.X, h.on_states m hm⟩

lemma Stored'.nice_hn {S : FoldedSqFull D} {B : S.tape.Hist} (h : Stored' S B) (w : ℝ) :
    S.Nice (S.tape.hn B w) :=
  ⟨⟨S.tie.good_hn h.active h.good w, (tape_opt_hn S.tape S.tape_valid B w).1⟩,
    S.tape_valid.sp_hn h.inv w⟩

lemma Stored'.lives_price {S : FoldedSqFull D} {B : S.tape.Hist} (h : Stored' S B) :
    Lives S.states (Tp.price' S.tape B) := by
  intro t
  rw [Tp.cut_price' S.tape S.tape_valid]
  exact nice_mem_states' S (h.nice_hn _)

private lemma isFil_restrict' {y : F S.tape.Cut} (hy : Lives S.states y) :
    IsFil (fun t : ℝ => (⟨cut y t, hy t⟩ : S.states)) := by
  have hf := isFil_cut y
  refine ⟨fun _ _ h => hf.anti h,
    fun t => Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr (hf.left t), ?_⟩
  exact hf.tail

open Classical in
def quoteFlag' (B : S.tape.Hist) : FoldedSqFull.State S :=
  if h : Stored' S B then
    assemble (FoldedSqFull.State S) fun t => ⟨cut (Tp.price' S.tape B) t, h.lives_price t⟩
  else 0

lemma Stored'.raw_quoteFlag {S : FoldedSqFull D} {B : S.tape.Hist} (h : Stored' S B) :
    rawFlag' S (quoteFlag' S B) = Tp.price' S.tape B := by
  rw [quoteFlag', dite_eq_left h]
  refine cut_ext' fun t => ?_
  rw [push_cut (embed_toPush (embed_states' S)), cut_assemble' (isFil_restrict' S h.lives_price)]

variable {p : Nat.Primes}

def charges' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) : S.tape.Hist :=
  (g.moves Q).instCut (Subtype.val : S.states → S.tape.Cut)

def gridPrice' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) : FoldedSqFull.State S :=
  shift (quoteFlag' S (charges' S g Q)) g.hi

open Classical in
def simplePrice' (Q : VPlace D.K p → FoldedSqFull.State S) : FoldedSqFull.State S :=
  if h : ∃ g : Levels, ∀ v, g.Supports' (Q v)
  then gridPrice' S h.choose Q else 0

def price' : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S :=
  cashExtend' dense_simple' (simplePrice' S)

lemma on_charges' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S)
    (P : S.tape.Cut → Prop) :
    (charges' S g Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g.val i.succ)).val := by
  have h1 : (charges' S g Q).On P ↔ (g.moves Q).On (fun x => P x.val) := by
    constructor
    · intro h m hm
      exact h ⟨m.v, m.d, m.nonneg, m.X.val⟩ (List.mem_map.mpr ⟨m, hm, rfl⟩)
    · intro h m hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      exact h m' hm'
  exact h1.trans (g.on_moves Q (fun x : S.states => P x.val))

lemma charges_eq' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    charges' S g Q = g.rounds fun v i => (cut (Q v) (g.val i.succ)).val :=
  g.instCut_moves Q (Subtype.val : S.states → S.tape.Cut)

lemma charges_at' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    (charges' S g Q).At (fun v => v.1 = p) := by
  intro m hm
  unfold charges' History.instCut at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  exact g.moves_at Q m' hm'

lemma stored_charges' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S)
    (hp : Unram D.K p) : Stored' S (charges' S g Q) where
  active := fun m hm => by dsimp only; rw [charges_at' S g Q m hm]; exact hp
  on_states := (on_charges' S g Q _).mpr fun _ _ => Subtype.property _

lemma raw_gridPrice' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S)
    (hp : Unram D.K p) :
    rawFlag' S (gridPrice' S g Q) = shift (Tp.price' S.tape (charges' S g Q)) g.hi := by
  rw [gridPrice', rawFlag_shift', (stored_charges' S g Q hp).raw_quoteFlag]

end Conjectures.Bsd.PriceFixed.Fsq

end
end P07aStatesAndPrice
