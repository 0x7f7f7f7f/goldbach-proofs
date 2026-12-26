import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP06EngineBase4

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP07EngineBase5

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.H03cLittleOpsAndSig`
- `Conjectures.Bsd.OraclePlateProof.H03dLittleSig`
- `Conjectures.Bsd.OraclePlateProof.H03eKnobsAndSig`
- `Conjectures.Bsd.OraclePlateProof.H04aLittleSig`
- `Conjectures.Bsd.OraclePlateProof.H04bActZAndPlate`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.H03cLittleOpsAndSig =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Little.Arr` operations (`id`, `fst`, `snd`, `pair`, `inl`, `inr`,
`eval`, `single`, `tuple`, `diag`, `subtotal`, `codiag`), `Little.knobs`,
`Little.sig`, `Coherent`, and `CoherentExt` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{LittleOps,LittleSig}.lean
-/

noncomputable section H03cLittleOpsAndSig

namespace Conjectures.Bsd.OraclePlateProof.HX.Little

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

variable {G : Scale}

/-! ## 1. Internal `UnionObj` inclusion arrows (`leftArr`, `rightArr`) -/

private def leftArr (I J : Obj.{0}) : Arr I (UnionObj I J) := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  have hF : (Arr I (UnionObj I J)).token = GermKit.g j (fun k => α k → α k ⊕ β k) := by
    rw [Arr, obj₂, Obj.token_ofToken, ← hα, htok]; rfl
  exact fromPayload (Arr I (UnionObj I J)) (GermKit.pay j (fun k a => (Sum.inl a : α k ⊕ β k)))
    ((GermKit.tok_pay j _).trans hF.symm)

private def rightArr (I J : Obj.{0}) : Arr J (UnionObj I J) := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  have hF : (Arr J (UnionObj I J)).token = GermKit.g j (fun k => β k → α k ⊕ β k) := by
    rw [Arr, obj₂, Obj.token_ofToken, ← hβ, htok]; rfl
  exact fromPayload (Arr J (UnionObj I J)) (GermKit.pay j (fun k b => (Sum.inr b : α k ⊕ β k)))
    ((GermKit.tok_pay j _).trans hF.symm)

private theorem ieval_leftArr {I J : Obj.{0}} (i : I) :
    ieval (leftArr I J) i = UnionObj.left i := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  let pi := GermKit.exists_pay ((tok_payload i).trans hα.symm)
  let ri := pi.choose; let iv := pi.choose_spec.choose
  have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
  let idj : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have hev := ieval_spec (leftArr I J) i hα.symm htok (rf := idj) (payload_fromPayload _ _)
    (rx := ri) hpi
  apply payload_inj
  exact hev.trans (payload_fromPayload _ _).symm

private theorem ieval_rightArr {I J : Obj.{0}} (j0 : J) :
    ieval (rightArr I J) j0 = UnionObj.right j0 := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  let pj := GermKit.exists_pay ((tok_payload j0).trans hβ.symm)
  let rj := pj.choose; let jv := pj.choose_spec.choose
  have hpj : payload j0 = GermKit.pay rj.stage jv := pj.choose_spec.choose_spec.symm
  let idj : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have hev := ieval_spec (rightArr I J) j0 hβ.symm htok (rf := idj) (payload_fromPayload _ _)
    (rx := rj) hpj
  apply payload_inj
  exact hev.trans (payload_fromPayload _ _).symm

/-! ## 2. `Little.Arr` Core Operations (`id`, `fst`, `snd`, `pair`, `inl`, `inr`) -/

abbrev LArr (A B : Wire G) : Type := G.MatZ B.ix A.ix B.small A.small

private instance matZLaw (A B : Wire G) : Law (LArr A B) dynSpace :=
  ⟨fun f => ibox f.internal.choose⟩

private instance matZAllLegal (A B : Wire G) : AllLegal (LArr A B) := ⟨fun f I => by
  obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
  obtain ⟨jd, dv, hd⟩ := GermKit.g_surj GermKit.D.{0} (ibox f.internal.choose)
  let m := j.joint jd
  let r1 := Reidx.grow (Stage.le_joint_left j jd)
  let r2 := Reidx.grow (Stage.le_joint_right j jd)
  have hIm : I.obj.token = GermKit.g m (fun k => α (r1 k)) := hI.trans (GermKit.g_reidx r1 α).symm
  refine ⟨m, fun k => α (r1 k), fun k _ => dv (r2 k), hIm, fun i => ?_⟩
  let pi := GermKit.exists_pay ((tok_payload i).trans hIm)
  refine ⟨pi.choose, pi.choose_spec.choose, pi.choose_spec.choose_spec.symm, ?_⟩
  change ibox f.internal.choose = GermKit.g pi.choose.stage (fun k => dv (r2 (pi.choose k)))
  rw [← hd]
  exact (GermKit.g_reidx r2 dv).symm.trans (GermKit.g_reidx pi.choose (fun k => dv (r2 k))).symm⟩

def lid (A : Wire G) : LArr A A := Scale.MatZ.id G A.ix A.small

def fst (A B : Wire G) : LArr (prod A B) A :=
  Scale.MatZ.pickInt G A.small (Scale.small_union A.small B.small) (leftArr A.ix B.ix)

def snd (A B : Wire G) : LArr (prod A B) B :=
  Scale.MatZ.pickInt G B.small (Scale.small_union A.small B.small) (rightArr A.ix B.ix)

/-- Internal pairing of two `Little.Arr` matrices into `UnionObj`. -/
def pair {A B D : Wire G} (f : LArr D A) (g : LArr D B) : LArr D (prod A B) :=
  ⟨UnionObj.fork f.entry g.entry, by
    obtain ⟨af, hf⟩ := f.internal
    obtain ⟨ag, hg⟩ := g.internal
    let pt := GermKit.pair_surj A.ix.token B.ix.token
    let j1 := pt.choose; let α := pt.choose_spec.choose
    let β := pt.choose_spec.choose_spec.choose
    have hA1 : GermKit.g j1 α = A.ix.token := pt.choose_spec.choose_spec.choose_spec.1
    have hB1 : GermKit.g j1 β = B.ix.token := pt.choose_spec.choose_spec.choose_spec.2
    obtain ⟨j2, δ, hD2⟩ := obj_single_tok D.ix
    let j := j1.joint j2
    let qa := Reidx.grow (Stage.le_joint_left j1 j2)
    let qb := Reidx.grow (Stage.le_joint_right j1 j2)
    let α0 := fun k => α (qa k); let β0 := fun k => β (qa k); let δ0 := fun k => δ (qb k)
    have hAt : A.ix.token = GermKit.g j α0 := hA1.symm.trans (GermKit.g_reidx qa α).symm
    have hBt : B.ix.token = GermKit.g j β0 := hB1.symm.trans (GermKit.g_reidx qa β).symm
    have hDt : D.ix.token = GermKit.g j δ0 := hD2.trans (GermKit.g_reidx qb δ).symm
    have hUt : (UnionObj A.ix B.ix).token = GermKit.g j (fun k => α0 k ⊕ β0 k) := by
      rw [UnionObj, Obj.token_ofToken, hAt, hBt]; rfl
    have hFf : (Arr A.ix (Arr D.ix (fixed ℤ))).token = GermKit.g j (fun k => α0 k → δ0 k → ℤ) := by
      rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hAt, hDt, fixed_token ℤ j]; rfl
    let pf := GermKit.exists_pay ((tok_payload af).trans hFf)
    let r1 := pf.choose; let fv1 := pf.choose_spec.choose
    have hpf : payload af = GermKit.pay r1.stage fv1 := pf.choose_spec.choose_spec.symm
    have hFg1 : (Arr B.ix (Arr D.ix (fixed ℤ))).token =
        GermKit.g r1.stage (fun k => β0 (r1 k) → δ0 (r1 k) → ℤ) := by
      rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
        hBt, hDt, fixed_token ℤ j]
      exact (GermKit.g_reidx r1 (fun k => β0 k → δ0 k → ℤ)).symm
    let pg := GermKit.exists_pay ((tok_payload ag).trans hFg1)
    let r2 := pg.choose; let gv2 := pg.choose_spec.choose
    have hpg : payload ag = GermKit.pay r2.stage gv2 := pg.choose_spec.choose_spec.symm
    let r := r1.comp r2
    have hUr : (UnionObj A.ix B.ix).token = GermKit.g r.stage (fun k => α0 (r k) ⊕ β0 (r k)) :=
      hUt.trans (GermKit.g_reidx r (fun k => α0 k ⊕ β0 k)).symm
    have hDr : D.ix.token = GermKit.g r.stage (fun k => δ0 (r k)) :=
      hDt.trans (GermKit.g_reidx r δ0).symm
    have hFr : (Arr (UnionObj A.ix B.ix) (Arr D.ix (fixed ℤ))).token =
        GermKit.g r.stage (fun k => (α0 (r k) ⊕ β0 (r k)) → δ0 (r k) → ℤ) := by
      rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hUr, hDr,
        fixed_token ℤ r.stage]; rfl
    let comb : ∀ k, (α0 (r k) ⊕ β0 (r k)) → δ0 (r k) → ℤ :=
      fun k z d => Sum.elim (fun a => fv1 (r2 k) a d) (fun b => gv2 k b d) z
    let arr := fromPayload (Arr (UnionObj A.ix B.ix) (Arr D.ix (fixed ℤ)))
      (GermKit.pay r.stage comb) ((GermKit.tok_pay _ _).trans hFr.symm)
    refine ⟨arr, fun z x => ?_⟩
    have hADr : (Arr D.ix (fixed ℤ)).token = GermKit.g r.stage (fun k => δ0 (r k) → ℤ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hDr, fixed_token ℤ r.stage]; rfl
    let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    let px := GermKit.exists_pay ((tok_payload x).trans hDr)
    let rx := px.choose; let xv := px.choose_spec.choose
    have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
    have hADrx : (Arr D.ix (fixed ℤ)).token = GermKit.g rx.stage (fun k => δ0 (r (rx k)) → ℤ) :=
      hADr.trans (GermKit.g_reidx rx _).symm
    have hADj : (Arr D.ix (fixed ℤ)).token = GermKit.g j (fun k => δ0 k → ℤ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hDt, fixed_token ℤ j]; rfl
    rcases UnionObj.cases z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [UnionObj.fork_left, hf a x]
      have ha_t : A.ix.token = GermKit.g r.stage (fun k => α0 (r k)) :=
        hAt.trans (GermKit.g_reidx r α0).symm
      let pa := GermKit.exists_pay ((tok_payload a).trans (ha_t.trans (GermKit.g_reidx rx _).symm))
      let ra := pa.choose; let av := pa.choose_spec.choose
      have hpa : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
      have hla : payload (UnionObj.left (J := B.ix) a) =
          GermKit.pay ra.stage (fun k => (Sum.inl (av k) : α0 (r (rx (ra k))) ⊕ β0 (r (rx (ra k))))) := by
        rw [← ieval_leftArr a]
        exact ieval_spec (leftArr A.ix B.ix) a hAt hUt
          (rf := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
          ((payload_fromPayload _ _).trans (GermKit.pay_reidx qa (fun k a => (Sum.inl a : α k ⊕ β k))).symm)
          (rx := r.comp (rx.comp ra)) hpa
      have h1 := ieval_spec arr (UnionObj.left a) hUr hADr (rf := idr) (payload_fromPayload _ _)
        (rx := rx.comp ra) hla
      have h2 := ieval_spec (ieval arr (UnionObj.left a)) x
        (hDr.trans (GermKit.g_reidx (rx.comp ra) _).symm) (fixed_token ℤ ra.stage)
        (rf := ⟨ra.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) h1
        (rx := ⟨ra.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        (hpx.trans (GermKit.pay_reidx ra xv).symm)
      have hf1 := ieval_spec af a hAt hADj hpf (rx := r2.comp (rx.comp ra)) hpa
      have hf2 := ieval_spec (ieval af a) x
        (hDr.trans (GermKit.g_reidx (rx.comp ra) _).symm) (fixed_token ℤ ra.stage)
        (rf := ⟨ra.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hf1
        (rx := ⟨ra.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        (hpx.trans (GermKit.pay_reidx ra xv).symm)
      exact (germ_eq_of_pay_fixed hf2).trans (germ_eq_of_pay_fixed h2).symm
    · rw [UnionObj.fork_right, hg b x]
      have hb_t : B.ix.token = GermKit.g r.stage (fun k => β0 (r k)) :=
        hBt.trans (GermKit.g_reidx r β0).symm
      let pb := GermKit.exists_pay ((tok_payload b).trans (hb_t.trans (GermKit.g_reidx rx _).symm))
      let rb := pb.choose; let bv := pb.choose_spec.choose
      have hpb : payload b = GermKit.pay rb.stage bv := pb.choose_spec.choose_spec.symm
      have hrb : payload (UnionObj.right (I := A.ix) b) =
          GermKit.pay rb.stage (fun k => (Sum.inr (bv k) : α0 (r (rx (rb k))) ⊕ β0 (r (rx (rb k))))) := by
        rw [← ieval_rightArr b]
        exact ieval_spec (rightArr A.ix B.ix) b hBt hUt
          (rf := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
          ((payload_fromPayload _ _).trans (GermKit.pay_reidx qa (fun k b => (Sum.inr b : α k ⊕ β k))).symm)
          (rx := r.comp (rx.comp rb)) hpb
      have h1 := ieval_spec arr (UnionObj.right b) hUr hADr (rf := idr) (payload_fromPayload _ _)
        (rx := rx.comp rb) hrb
      have h2 := ieval_spec (ieval arr (UnionObj.right b)) x
        (hDr.trans (GermKit.g_reidx (rx.comp rb) _).symm) (fixed_token ℤ rb.stage)
        (rf := ⟨rb.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) h1
        (rx := ⟨rb.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        (hpx.trans (GermKit.pay_reidx rb xv).symm)
      have hg1 := ieval_spec ag b (hBt.trans (GermKit.g_reidx r1 β0).symm)
        (hADj.trans (GermKit.g_reidx r1 _).symm) hpg (rx := rx.comp rb) hpb
      have hg2 := ieval_spec (ieval ag b) x
        (hDr.trans (GermKit.g_reidx (rx.comp rb) _).symm) (fixed_token ℤ rb.stage)
        (rf := ⟨rb.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hg1
        (rx := ⟨rb.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        (hpx.trans (GermKit.pay_reidx rb xv).symm)
      exact (germ_eq_of_pay_fixed hg2).trans (germ_eq_of_pay_fixed h2).symm⟩

theorem pair_left {A B D : Wire G} (f : LArr D A) (g : LArr D B) (i : A.ix) (x : D.ix) :
    pair f g (UnionObj.left i) x = f i x :=
  congrFun (UnionObj.fork_left f.entry g.entry i) x

theorem pair_right {A B D : Wire G} (f : LArr D A) (g : LArr D B) (j0 : B.ix) (x : D.ix) :
    pair f g (UnionObj.right j0) x = g j0 x :=
  congrFun (UnionObj.fork_right f.entry g.entry j0) x

def inl (A B : Wire G) : LArr A (prod A B) := pair (lid A) 0
def inr (A B : Wire G) : LArr B (prod A B) := pair 0 (lid B)

theorem fst_pair {A B D : Wire G} (f : LArr D A) (g : LArr D B) :
    (fst A B).comp (pair f g) = f :=
  Scale.MatZ.eq_of_entries fun i x =>
    (Scale.MatZ.pickInt_comp_entry (hI := A.small) (hJ := Scale.small_union A.small B.small)
      (hK := D.small) (leftArr A.ix B.ix) (pair f g) i x).trans
      ((congrArg (fun z => pair f g z x) (ieval_leftArr i)).trans (pair_left f g i x))

theorem snd_pair {A B D : Wire G} (f : LArr D A) (g : LArr D B) :
    (snd A B).comp (pair f g) = g :=
  Scale.MatZ.eq_of_entries fun j0 x =>
    (Scale.MatZ.pickInt_comp_entry (hI := B.small) (hJ := Scale.small_union A.small B.small)
      (hK := D.small) (rightArr A.ix B.ix) (pair f g) j0 x).trans
      ((congrArg (fun z => pair f g z x) (ieval_rightArr j0)).trans (pair_right f g j0 x))

theorem sum_id (A B : Wire G) :
    (inl A B).comp (fst A B) + (inr A B).comp (snd A B) = lid (prod A B) := by
  refine Scale.MatZ.eq_of_entries fun z y => ?_
  rw [Scale.MatZ.add_entry, Scale.MatZ.comp_entry, Scale.MatZ.comp_entry]
  rcases UnionObj.cases z with ⟨i, rfl⟩ | ⟨j0, rfl⟩
  · have h1 : Scale.Integer.sum A.small (fun x => inl A B (UnionObj.left i) x * fst A B x y) =
        fst A B i y := by
      have he : (fun x => inl A B (UnionObj.left i) x * fst A B x y) =
          (fun x => Scale.MatZ.pickInt G A.small A.small (iid A.ix) i x * fst A B x y) := by
        funext x; rw [inl, pair_left, lid, Scale.MatZ.id]
      rw [he, ← Scale.MatZ.comp_entry, Scale.MatZ.pickInt_comp_entry, iid_apply]
    have h2 : Scale.Integer.sum B.small (fun x => inr A B (UnionObj.left i) x * snd A B x y) = 0 := by
      have he : (fun x => inr A B (UnionObj.left i) x * snd A B x y) = fun _ => 0 := by
        funext x; rw [inr, pair_left, Scale.MatZ.zero_entry, zero_mul]
      rw [he, Scale.Integer.sum_zero]
    rw [h1, h2, add_zero]
    exact (Scale.MatZ.pickInt_entry (hI := A.small) (hJ := Scale.small_union A.small B.small)
      (leftArr A.ix B.ix) i y).trans
      ((congrArg (fun u => if u = y then (1 : G.Integer) else 0) (ieval_leftArr i)).trans
        (Scale.MatZ.id_entry (hI := (prod A B).small) (UnionObj.left i) y).symm)
  · have h1 : Scale.Integer.sum A.small (fun x => inl A B (UnionObj.right j0) x * fst A B x y) = 0 := by
      have he : (fun x => inl A B (UnionObj.right j0) x * fst A B x y) = fun _ => 0 := by
        funext x; rw [inl, pair_right, Scale.MatZ.zero_entry, zero_mul]
      rw [he, Scale.Integer.sum_zero]
    have h2 : Scale.Integer.sum B.small (fun x => inr A B (UnionObj.right j0) x * snd A B x y) =
        snd A B j0 y := by
      have he : (fun x => inr A B (UnionObj.right j0) x * snd A B x y) =
          (fun x => Scale.MatZ.pickInt G B.small B.small (iid B.ix) j0 x * snd A B x y) := by
        funext x; rw [inr, pair_right, lid, Scale.MatZ.id]
      rw [he, ← Scale.MatZ.comp_entry, Scale.MatZ.pickInt_comp_entry, iid_apply]
    rw [h1, h2, zero_add]
    exact (Scale.MatZ.pickInt_entry (hI := B.small) (hJ := Scale.small_union A.small B.small)
      (rightArr A.ix B.ix) j0 y).trans
      ((congrArg (fun u => if u = y then (1 : G.Integer) else 0) (ieval_rightArr j0)).trans
        (Scale.MatZ.id_entry (hI := (prod A B).small) (UnionObj.right j0) y).symm)

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H03cLittleOpsAndSig
-- ===== end Conjectures.Bsd.OraclePlateProof.H03cLittleOpsAndSig =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H03dLittleSig =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Little.{eval,single,tuple,diag,subtotal,codiag}`, `Little.knobs`,
`Little.sig`, `Coherent`, and `CoherentExt` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{LittleOps,LittleSig}.lean
-/

noncomputable section H03dLittleSig

namespace Conjectures.Bsd.OraclePlateProof.HX.Little

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

variable {G : Scale}

/-! ## 1. `eval`, `single`, `tuple` -/

private theorem pi_tok' {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) :
    (pi W).ix.token = GermKit.g hW.choose (fun k =>
      Σ a : hW.choose_spec.choose k, hW.choose_spec.choose_spec.choose k a) := by
  have hh : G.Small I ∧ FamilyInternal W := ⟨hI, hW⟩
  rw [pi, dite_eq_left hh, Obj.token_ofToken]

def eval {I : Obj.{0}} (W : I → Wire G) (i : I) : LArr (pi W) (W i) :=
  if h : G.Small I ∧ FamilyInternal W then
    Scale.MatZ.pickInt G (W i).small (pi W).small (slotArr h.1 W h.2 i)
  else 0

def single {I : Obj.{0}} (W : I → Wire G) (i : I) : LArr (W i) (pi W) :=
  (eval W i).transpose

theorem eval_eq_pick {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) (i : I) :
    eval W i = Scale.MatZ.pickInt G (W i).small (pi W).small (slotArr hI W hW i) := by
  rw [eval, dite_eq_left ⟨hI, hW⟩]

/-- Internal family predicate for matrix tuples `f : ∀ i, LArr A (W i)`. -/
def TupleInternal {I : Obj.{0}} (hI : G.Small I) {A : Wire G} {W : I → Wire G}
    (hW : FamilyInternal W) (f : ∀ i, LArr A (W i)) : Prop :=
  ∃ arr : Arr (pi W).ix (Arr A.ix (fixed ℤ)),
    ∀ (i : I) (x : (W i).ix) (y : A.ix),
      (f i x y).1 = ieval (ieval arr (slot hI W hW i x)) y

def tuple {I : Obj.{0}} {A : Wire G} {W : I → Wire G}
    (f : ∀ i, LArr A (W i)) : LArr A (pi W) :=
  if h : ∃ (hI : G.Small I) (hW : FamilyInternal W), TupleInternal hI hW f then
    let hI := h.choose
    let hW := h.choose_spec.choose
    let ht := h.choose_spec.choose_spec
    ⟨fun z y =>
      let idx := slot_cases hI W hW z
      f idx.choose idx.choose_spec.choose y,
      ⟨ht.choose, fun z y => by
        let idx := slot_cases hI W hW z
        have hz : z = slot hI W hW idx.choose idx.choose_spec.choose := idx.choose_spec.choose_spec
        change (f idx.choose idx.choose_spec.choose y).1 = ieval (ieval ht.choose z) y
        exact (ht.choose_spec idx.choose idx.choose_spec.choose y).trans
          (congrArg (fun u => ieval (ieval ht.choose u) y) hz.symm)⟩⟩
  else 0

theorem tuple_slot {I : Obj.{0}} (hI : G.Small I) {A : Wire G} {W : I → Wire G}
    (hW : FamilyInternal W) {f : ∀ i, LArr A (W i)}
    (hf : TupleInternal hI hW f) (i : I) (x : (W i).ix) (y : A.ix) :
    tuple f (slot hI W hW i x) y = f i x y := by
  have h : ∃ (hI : G.Small I) (hW : FamilyInternal W), TupleInternal hI hW f := ⟨hI, hW, hf⟩
  rw [tuple, dite_eq_left h]
  let idx := slot_cases h.choose W h.choose_spec.choose (slot hI W hW i x)
  have heq : slot h.choose W h.choose_spec.choose idx.choose idx.choose_spec.choose =
      slot hI W hW i x := idx.choose_spec.choose_spec.symm
  -- hI and hW are Props, so proof-irrelevance makes idx match slot hI W hW
  have hi : idx.choose = i := slot_inj_eq hI W hW heq
  have hx_eq : ∀ {i1 i2 : I} {x1 : (W i1).ix} {x2 : (W i2).ix},
      i1 = i2 → slot hI W hW i1 x1 = slot hI W hW i2 x2 → f i1 x1 y = f i2 x2 y := by
    rintro i1 i2 x1 x2 rfl hs
    rw [slot_inj hI W hW i1 hs]
  exact hx_eq hi heq

theorem eval_tuple {I : Obj.{0}} (hI : G.Small I) {A : Wire G} {W : I → Wire G}
    (hW : FamilyInternal W) {f : ∀ i, LArr A (W i)}
    (hf : TupleInternal hI hW f) (i : I) :
    (eval W i).comp (tuple f) = f i := by
  refine Scale.MatZ.eq_of_entries fun x y => ?_
  rw [eval_eq_pick hI hW, Scale.MatZ.pickInt_comp_entry]
  exact tuple_slot hI hW hf i x y

theorem eval_single_self {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) (i : I) :
    (eval W i).comp (single W i) = lid (W i) := by
  refine Scale.MatZ.eq_of_entries fun x y => ?_
  rw [single, eval_eq_pick hI hW]
  refine (Scale.MatZ.comp_pickInt_transpose_entry (hI := (W i).small) (hJ := (pi W).small)
    (hK := (W i).small) (Scale.MatZ.pickInt G (W i).small (pi W).small (slotArr hI W hW i))
    (slotArr hI W hW i) x y).trans ?_
  rw [Scale.MatZ.pickInt_entry, lid, Scale.MatZ.id_entry]
  change (if slot hI W hW i x = slot hI W hW i y then (1 : G.Integer) else 0) = _
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right (fun hs => hxy (slot_inj hI W hW i hs)), ite_eq_right hxy]

theorem eval_single_ne {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) {i j : I} (hne : j ≠ i) :
    (eval W j).comp (single W i) = 0 := by
  refine Scale.MatZ.eq_of_entries fun x y => ?_
  have hL : (eval W j).comp (single W i) =
      (Scale.MatZ.pickInt G (W j).small (pi W).small (slotArr hI W hW j)).comp
        (Scale.MatZ.pickInt G (W i).small (pi W).small (slotArr hI W hW i)).transpose := by
    rw [single, eval_eq_pick hI hW, eval_eq_pick hI hW]
  refine (congrArg (fun M => M x y) hL).trans
    ((Scale.MatZ.comp_pickInt_transpose_entry (hI := (W j).small) (hJ := (pi W).small)
      (hK := (W i).small) (Scale.MatZ.pickInt G (W j).small (pi W).small (slotArr hI W hW j))
      (slotArr hI W hW i) x y).trans ?_)
  refine (Scale.MatZ.pickInt_entry (hI := (W j).small) (hJ := (pi W).small)
    (slotArr hI W hW j) x (slot hI W hW i y)).trans ?_
  change (if slot hI W hW j x = slot hI W hW i y then (1 : G.Integer) else 0) = (0 : G.Integer)
  rw [ite_eq_right (slot_ne hI W hW hne x y)]

/-! ## 2. Constant family, `diag`, `subtotal`, `codiag` -/

theorem familyInternal_const (I : Obj.{0}) (A : Wire G) :
    FamilyInternal (fun _ : I => A) := by
  obtain ⟨j1, α, hI⟩ := obj_single_tok I
  obtain ⟨j2, δ, hA⟩ := obj_single_tok A.ix
  let j := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hIt : I.token = GermKit.g j (fun k => α (q1 k)) := hI.trans (GermKit.g_reidx q1 α).symm
  have hAt : A.ix.token = GermKit.g j (fun k => δ (q2 k)) := hA.trans (GermKit.g_reidx q2 δ).symm
  refine ⟨j, fun k => α (q1 k), fun k _ => δ (q2 k), hIt, fun i => ?_⟩
  let pi := GermKit.exists_pay ((tok_payload i).trans hIt)
  exact ⟨pi.choose, pi.choose_spec.choose, pi.choose_spec.choose_spec.symm,
    hAt.trans (GermKit.g_reidx pi.choose (fun k => δ (q2 k))).symm⟩

theorem tupleInternal_const_cond (I : Obj.{0}) (hI : G.Small I) (A : Wire G)
    (p : IPred I) :
    TupleInternal hI (familyInternal_const I A)
      (fun i : I => if Truth (ieval p i) then lid A else 0) := by
  let hW := familyInternal_const I A
  let j := hW.choose; let α := hW.choose_spec.choose; let fv := hW.choose_spec.choose_spec.choose
  have hIt : I.token = GermKit.g j α := hW.choose_spec.choose_spec.choose_spec.1
  have hPt := pi_tok' hI hW
  obtain ⟨j2, δ, hAt2⟩ := obj_single_tok A.ix
  let m := j.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j j2)
  let q2 := Reidx.grow (Stage.le_joint_right j j2)
  have hPm : (pi (fun _ : I => A)).ix.token =
      GermKit.g m (fun k => Σ a : α (q1 k), fv (q1 k) a) :=
    hPt.trans (GermKit.g_reidx q1 _).symm
  have hAm : A.ix.token = GermKit.g m (fun k => δ (q2 k)) :=
    hAt2.trans (GermKit.g_reidx q2 δ).symm
  have hIm : I.token = GermKit.g m (fun k => α (q1 k)) :=
    hIt.trans (GermKit.g_reidx q1 α).symm
  have hPm_pred : (IPred I).token = GermKit.g m (fun k => α (q1 k) → Prop) := by
    change (Arr I (fixed Prop)).token = _
    rw [Arr, obj₂, Obj.token_ofToken, hIm, fixed_token Prop m]; rfl
  let pp := GermKit.exists_pay ((tok_payload p).trans hPm_pred)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  have hpp : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
  have hPr : (pi (fun _ : I => A)).ix.token =
      GermKit.g rp.stage (fun k => Σ a : α (q1 (rp k)), fv (q1 (rp k)) a) :=
    hPm.trans (GermKit.g_reidx rp _).symm
  have hAr : A.ix.token = GermKit.g rp.stage (fun k => δ (q2 (rp k))) :=
    hAm.trans (GermKit.g_reidx rp _).symm
  have hFr : (Arr (pi (fun _ : I => A)).ix (Arr A.ix (fixed ℤ))).token =
      GermKit.g rp.stage (fun k =>
        (Σ a : α (q1 (rp k)), fv (q1 (rp k)) a) → δ (q2 (rp k)) → ℤ) := by
    rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hPr, hAr,
      fixed_token ℤ rp.stage]; rfl
  have htok_eq : ∀ (i : I), ∃ (r : Reidx rp.stage)
      (iv : ∀ k, α (q1 (rp (r k)))),
      payload i = GermKit.pay r.stage iv ∧
      (∀ᶠ k in base r.stage, fv (q1 (rp (r k))) (iv k) = δ (q2 (rp (r k)))) := by
    intro i
    let pi := GermKit.exists_pay ((tok_payload i).trans (hIm.trans (GermKit.g_reidx rp _).symm))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have hWi := hW.choose_spec.choose_spec.choose_spec.2 i
    let r0 := hWi.choose; let iv0 := hWi.choose_spec.choose
    have hpi0 := hWi.choose_spec.choose_spec.1
    have hWt0 := hWi.choose_spec.choose_spec.2
    let m2 := ri.stage.joint r0.stage
    let t0 := Reidx.grow (Stage.le_joint_left ri.stage r0.stage)
    let t1 := Reidx.grow (Stage.le_joint_right ri.stage r0.stage)
    have hreq : (fun k => q1 (rp (ri (t0 k)))) =ᶠ[base m2] (fun k => r0 (t1 k)) := by
      change ∀ᶠ w in full, q1 (rp (ri (t0 (trim m2 w)))) = r0 (t1 (trim m2 w))
      filter_upwards [t0.eqv, ri.eqv, rp.eqv, q1.eqv, t1.eqv, r0.eqv] with w e1 e2 e3 e4 e5 e6
      rw [show t0 (trim m2 w) = trim ri.stage w from e1,
          show ri (trim ri.stage w) = trim rp.stage w from e2,
          show rp (trim rp.stage w) = trim m w from e3,
          show q1 (trim m w) = trim j w from e4,
          show t1 (trim m2 w) = trim r0.stage w from e5,
          show r0 (trim r0.stage w) = trim j w from e6]
    have hpe : GermKit.pay m2 (fun k => iv (t0 k)) = GermKit.pay m2 (fun k => iv0 (t1 k)) :=
      (GermKit.pay_reidx t0 iv).trans ((hpi.symm.trans hpi0).trans (GermKit.pay_reidx t1 iv0).symm)
    have hf_d : GermKit.g m2 (fun k => fv (r0 (t1 k)) (iv0 (t1 k))) =
        GermKit.g m2 (fun k => δ (q2 (rp (ri (t0 k))))) :=
      (GermKit.g_reidx t1 (fun k => fv (r0 k) (iv0 k))).trans
        (hWt0.symm.trans (hAr.trans (GermKit.g_reidx (ri.comp t0) (fun k => δ (q2 (rp k)))).symm))
    have hfv_eq : ∀ᶠ k in base m2, fv (q1 (rp (ri (t0 k)))) (iv (t0 k)) = δ (q2 (rp (ri (t0 k)))) := by
      filter_upwards [hreq, GermKit.geq.mp hpe, GermKit.geq.mp hf_d] with k hk hdk hfk
      have hc : ∀ {s1 s2 : Sample} {x1 : α s1} {x2 : α s2},
          s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
        rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
      exact (hc hk hdk).trans hfk
    refine ⟨ri.comp t0, fun k => iv (t0 k), hpi.trans (GermKit.pay_reidx t0 iv).symm, hfv_eq⟩
  let fn : ∀ k, (Σ a : α (q1 (rp k)), fv (q1 (rp k)) a) → δ (q2 (rp k)) → ℤ := fun k z d =>
    if pv k z.1 then
      if h : fv (q1 (rp k)) z.1 = δ (q2 (rp k)) then
        if cast h z.2 = d then 1 else 0
      else 0
    else 0
  let arr : Arr (pi (fun _ : I => A)).ix (Arr A.ix (fixed ℤ)) :=
    fromPayload _ (GermKit.pay rp.stage fn) ((GermKit.tok_pay _ _).trans hFr.symm)
  refine ⟨arr, fun i x y => ?_⟩
  obtain ⟨r, iv, hpi, hfv_eq⟩ := htok_eq i
  have hAr_r : A.ix.token = GermKit.g r.stage (fun k => δ (q2 (rp (r k)))) :=
    hAr.trans (GermKit.g_reidx r _).symm
  let px := GermKit.exists_pay ((tok_payload x).trans hAr_r)
  let rx := px.choose; let xv := px.choose_spec.choose
  have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  let py := GermKit.exists_pay ((tok_payload y).trans (hAr_r.trans (GermKit.g_reidx rx _).symm))
  let ry := py.choose; let yv := py.choose_spec.choose
  have hpy : payload y = GermKit.pay ry.stage yv := py.choose_spec.choose_spec.symm
  let rr := r.comp (rx.comp ry)
  have hfv_rr : ∀ᶠ k in base rr.stage, fv (q1 (rp (rr k))) (iv (rx (ry k))) = δ (q2 (rp (rr k))) := by
    change ∀ᶠ w in full, fv (q1 (rp (r (trim r.stage w)))) (iv (trim r.stage w)) =
      δ (q2 (rp (r (trim r.stage w)))) at hfv_eq
    change ∀ᶠ w in full, fv (q1 (rp (r (rx (ry (trim rr.stage w)))))) (iv (rx (ry (trim rr.stage w)))) =
      δ (q2 (rp (r (rx (ry (trim rr.stage w))))))
    filter_upwards [hfv_eq, ry.eqv, rx.eqv] with w hw e1 e2
    rw [show ry (trim rr.stage w) = trim rx.stage w from e1,
        show rx (trim rx.stage w) = trim r.stage w from e2]; exact hw
  have hp_ev : payload (ieval p i) = GermKit.pay rr.stage (fun k => pv (rr k) (iv (rx (ry k)))) := by
    let idrp : Reidx rp.stage := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    exact ieval_spec p i (hIm.trans (GermKit.g_reidx rp _).symm) (fixed_token Prop rp.stage)
      (rf := idrp) hpp (rx := rr) (hpi.trans (GermKit.pay_reidx (rx.comp ry) iv).symm)
  obtain ⟨r0, iv0, rx0, xv0, hpi0, hpx0, hsl⟩ := slot_payload hI (fun _ : I => A) hW i x
  let pz := GermKit.exists_pay ((tok_payload (slot hI (fun _ : I => A) hW i x)).trans hPr)
  let rz := pz.choose; let zv := pz.choose_spec.choose
  have hzp : payload (slot hI (fun _ : I => A) hW i x) = GermKit.pay rz.stage zv :=
    pz.choose_spec.choose_spec.symm
  let m3 := rr.stage.joint rz.stage
  let t0 := Reidx.grow (Stage.le_joint_left rr.stage rz.stage)
  let t1 := Reidx.grow (Stage.le_joint_right rr.stage rz.stage)
  have hAA : (Arr A.ix (fixed ℤ)).token = GermKit.g rp.stage (fun k => δ (q2 (rp k)) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hAr, fixed_token ℤ rp.stage]; rfl
  let idrp : Reidx rp.stage := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have h1 := ieval_spec arr (slot hI (fun _ : I => A) hW i x) hPr hAA
    (rf := idrp) (payload_fromPayload _ _) (rx := rz.comp t1)
    (hzp.trans (GermKit.pay_reidx t1 zv).symm)
  have hreq_sp3 : (fun k => rz (t1 k)) =ᶠ[base m3] (fun k => rr (t0 k)) := by
    change ∀ᶠ w in full, rz (t1 (trim m3 w)) = rr (t0 (trim m3 w))
    filter_upwards [t1.eqv, rz.eqv, t0.eqv, rr.eqv] with w e1 e2 e3 e4
    rw [show t1 (trim m3 w) = trim rz.stage w from e1,
        show rz (trim rz.stage w) = trim rp.stage w from e2,
        show t0 (trim m3 w) = trim rr.stage w from e3,
        show rr (trim rr.stage w) = trim rp.stage w from e4]
  have h1_rr : payload (ieval arr (slot hI (fun _ : I => A) hW i x)) =
      GermKit.pay m3 (fun k => fn (rz (t1 k)) (zv (t1 k))) := h1
  let fv_m3 : ∀ k, δ (q2 (rp (rr (t0 k)))) → ℤ := fun k d =>
    if hk : rz (t1 k) = rr (t0 k) then
      fn (rz (t1 k)) (zv (t1 k)) (cast (congrArg (fun s => δ (q2 (rp s))) hk.symm) d)
    else 0
  have h1_m3 : payload (ieval arr (slot hI (fun _ : I => A) hW i x)) =
      GermKit.pay m3 fv_m3 := by
    refine h1_rr.trans (GermKit.geq.mpr (hreq_sp3.mono fun k hk => ?_))
    have hfe : fv_m3 k = fun d =>
        fn (rz (t1 k)) (zv (t1 k)) (cast (congrArg (fun s => δ (q2 (rp s))) hk.symm) d) :=
      funext fun d => dite_eq_left hk
    dsimp only; rw [hfe]
    have hcast : ∀ {s1 s2 : Sample} (z1 : Σ a : α (q1 (rp s1)), fv (q1 (rp s1)) a) (h : s1 = s2),
        (⟨δ (q2 (rp s1)) → ℤ, fn s1 z1⟩ : GermKit.D.{0}) =
        ⟨δ (q2 (rp s2)) → ℤ, fun d => fn s1 z1 (cast (congrArg (fun s => δ (q2 (rp s))) h.symm) d)⟩ := by
      rintro s1 s2 z1 rfl; rfl
    exact hcast (zv (t1 k)) hk
  have hpy_m3 : payload y = GermKit.pay m3 (fun k => yv (t0 k)) :=
    hpy.trans (GermKit.pay_reidx t0 yv).symm
  have h2 := ieval_spec (ieval arr (slot hI (fun _ : I => A) hW i x)) y
    (hAr.trans (GermKit.g_reidx (rr.comp t0) _).symm) (fixed_token ℤ m3)
    (rf := ⟨m3, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) h1_m3
    (rx := ⟨m3, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpy_m3
  rw [germ_eq_of_pay_fixed h2]
  -- Match (zv (t1 k)) with (⟨iv (rx (ry (t0 k))), xv (ry (t0 k))⟩)
  let m4 := m3.joint rx0.stage
  let u0 := Reidx.grow (Stage.le_joint_left m3 rx0.stage)
  let u1 := Reidx.grow (Stage.le_joint_right m3 rx0.stage)
  have hz_match : ∀ᶠ k in base m4,
      (⟨Σ a : α (q1 (rp (rz (t1 (u0 k))))), fv (q1 (rp (rz (t1 (u0 k))))) a,
        zv (t1 (u0 k))⟩ : GermKit.D.{0}) =
      ⟨Σ a : α (r0 (rx0 (u1 k))), fv (r0 (rx0 (u1 k))) a,
        ⟨iv0 (rx0 (u1 k)), xv0 (u1 k)⟩⟩ :=
    GermKit.geq.mp ((GermKit.pay_reidx (t1.comp u0) zv).trans
      ((hzp.symm.trans hsl).trans (GermKit.pay_reidx u1 _).symm))
  have hi_match : ∀ᶠ k in base m4,
      (⟨α (q1 (rp (rr (t0 (u0 k))))), iv (rx (ry (t0 (u0 k))))⟩ : GermKit.D.{0}) =
      ⟨α (r0 (rx0 (u1 k))), iv0 (rx0 (u1 k))⟩ :=
    GermKit.geq.mp ((GermKit.pay_reidx ((rx.comp ry).comp (t0.comp u0)) iv).trans
      ((hpi.symm.trans hpi0).trans (GermKit.pay_reidx (rx0.comp u1) iv0).symm))
  have hx_match : ∀ᶠ k in base m4,
      (⟨δ (q2 (rp (rr (t0 (u0 k))))), xv (ry (t0 (u0 k)))⟩ : GermKit.D.{0}) =
      ⟨fv (r0 (rx0 (u1 k))) (iv0 (rx0 (u1 k))), xv0 (u1 k)⟩ :=
    GermKit.geq.mp ((GermKit.pay_reidx (ry.comp (t0.comp u0)) xv).trans
      ((hpx.symm.trans hpx0).trans (GermKit.pay_reidx u1 xv0).symm))
  have hreq_z : (fun k => q1 (rp (rz (t1 (u0 k))))) =ᶠ[base m4] (fun k => r0 (rx0 (u1 k))) := by
    change ∀ᶠ w in full, q1 (rp (rz (t1 (u0 (trim m4 w))))) = r0 (rx0 (u1 (trim m4 w)))
    filter_upwards [u0.eqv, t1.eqv, rz.eqv, rp.eqv, q1.eqv, u1.eqv, rx0.eqv, r0.eqv]
      with w e1 e2 e3 e4 e5 e6 e7 e8
    rw [show u0 (trim m4 w) = trim m3 w from e1,
        show t1 (trim m3 w) = trim rz.stage w from e2,
        show rz (trim rz.stage w) = trim rp.stage w from e3,
        show rp (trim rp.stage w) = trim m w from e4,
        show q1 (trim m w) = trim j w from e5,
        show u1 (trim m4 w) = trim rx0.stage w from e6,
        show rx0 (trim rx0.stage w) = trim r0.stage w from e7,
        show r0 (trim r0.stage w) = trim j w from e8]
  have hreq_r : (fun k => q1 (rp (rr (t0 (u0 k))))) =ᶠ[base m4] (fun k => r0 (rx0 (u1 k))) := by
    change ∀ᶠ w in full, q1 (rp (rr (t0 (u0 (trim m4 w))))) = r0 (rx0 (u1 (trim m4 w)))
    filter_upwards [u0.eqv, t0.eqv, rr.eqv, rp.eqv, q1.eqv, u1.eqv, rx0.eqv, r0.eqv]
      with w e1 e2 e3 e4 e5 e6 e7 e8
    rw [show u0 (trim m4 w) = trim m3 w from e1,
        show t0 (trim m3 w) = trim rr.stage w from e2,
        show rr (trim rr.stage w) = trim rp.stage w from e3,
        show rp (trim rp.stage w) = trim m w from e4,
        show q1 (trim m w) = trim j w from e5,
        show u1 (trim m4 w) = trim rx0.stage w from e6,
        show rx0 (trim rx0.stage w) = trim r0.stage w from e7,
        show r0 (trim r0.stage w) = trim j w from e8]
  have hreq_sp : (fun k => rz (t1 (u0 k))) =ᶠ[base m4] (fun k => rr (t0 (u0 k))) := by
    change ∀ᶠ w in full, rz (t1 (u0 (trim m4 w))) = rr (t0 (u0 (trim m4 w)))
    filter_upwards [u0.eqv, t1.eqv, rz.eqv, t0.eqv, rr.eqv]
      with w e1 e2 e3 e4 e5
    rw [show u0 (trim m4 w) = trim m3 w from e1,
        show t1 (trim m3 w) = trim rz.stage w from e2,
        show rz (trim rz.stage w) = trim rp.stage w from e3,
        show t0 (trim m3 w) = trim rr.stage w from e4,
        show rr (trim rr.stage w) = trim rp.stage w from e5]
  have hrhs_eq : (germ m4 fun k =>
      if pv (rr (t0 (u0 k))) (iv (rx (ry (t0 (u0 k))))) then
        if xv (ry (t0 (u0 k))) = yv (t0 (u0 k)) then (1 : ℤ) else 0
      else 0) = ((if Truth (ieval p i) then lid A else 0) x y).1 := by
    by_cases hpt : Truth (ieval p i)
    · rw [ite_eq_left hpt, lid, Scale.MatZ.id_entry]
      have hpe_ev : ∀ᶠ k in base rr.stage, pv (rr k) (iv (rx (ry k))) :=
        (truth_iff_eventually _).mp (by rwa [germ_eq_of_pay_fixed hp_ev] at hpt)
      have hpe_u : ∀ᶠ k in base m4, pv (rr (t0 (u0 k))) (iv (rx (ry (t0 (u0 k))))) := by
        change ∀ᶠ w in full, pv (rr (trim rr.stage w)) (iv (rx (ry (trim rr.stage w)))) at hpe_ev
        change ∀ᶠ w in full, pv (rr (t0 (u0 (trim m4 w)))) (iv (rx (ry (t0 (u0 (trim m4 w))))))
        filter_upwards [hpe_ev, u0.eqv, t0.eqv] with w hw e1 e2
        rw [show u0 (trim m4 w) = trim m3 w from e1,
            show t0 (trim m3 w) = trim rr.stage w from e2]; exact hw
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]
        have hxy_ev : ∀ᶠ k in base m4, xv (ry (t0 (u0 k))) = yv (t0 (u0 k)) :=
          (GermKit.geq.mp ((((GermKit.pay_reidx u0 (fun k => xv (ry (t0 k)))).trans
            (GermKit.pay_reidx (ry.comp t0) xv)).trans
            (hpx.symm.trans ((congrArg payload hxy).trans hpy))).trans
            ((GermKit.pay_reidx u0 (fun k => yv (t0 k))).trans (GermKit.pay_reidx t0 yv)).symm)).mono
            fun k hk => GermKit.dyn_inj hk
        change _ = std (1 : ℤ)
        rw [← germ_const m4 (1 : ℤ)]
        exact germ_eq.mpr ((hpe_u.and hxy_ev).mono fun k ⟨hp, he⟩ => by
          dsimp only; rw [ite_eq_left hp, ite_eq_left he])
      · rw [ite_eq_right hxy]
        have hxy_ne : ∀ᶠ k in base m4, xv (ry (t0 (u0 k))) ≠ yv (t0 (u0 k)) := by
          by_contra hc
          have heq : ∀ᶠ k in base m4, xv (ry (t0 (u0 k))) = yv (t0 (u0 k)) :=
            ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m4))).mp
              (Eventually.of_forall fun k => Classical.em (xv (ry (t0 (u0 k))) = yv (t0 (u0 k))))).resolve_right hc
          exact hxy (payload_inj ((hpx.trans ((GermKit.pay_reidx u0 (fun k => xv (ry (t0 k)))).trans
            (GermKit.pay_reidx (ry.comp t0) xv)).symm).trans
            ((GermKit.geq.mpr (heq.mono fun k hk => congrArg (GermKit.D.mk _) hk)).trans
              (hpy.trans ((GermKit.pay_reidx u0 (fun k => yv (t0 k))).trans (GermKit.pay_reidx t0 yv)).symm).symm)))
        change _ = std (0 : ℤ)
        rw [← germ_const m4 (0 : ℤ)]
        exact germ_eq.mpr ((hpe_u.and hxy_ne).mono fun k ⟨hp, hne⟩ => by
          dsimp only; rw [ite_eq_left hp, ite_eq_right hne])
    · rw [ite_eq_right hpt, Scale.MatZ.zero_entry]
      have hpe_ev : ∀ᶠ k in base rr.stage, ¬ pv (rr k) (iv (rx (ry k))) :=
        (not_truth_iff_eventually _).mp (by rwa [germ_eq_of_pay_fixed hp_ev] at hpt)
      have hpe_u : ∀ᶠ k in base m4, ¬ pv (rr (t0 (u0 k))) (iv (rx (ry (t0 (u0 k))))) := by
        change ∀ᶠ w in full, ¬ pv (rr (trim rr.stage w)) (iv (rx (ry (trim rr.stage w)))) at hpe_ev
        change ∀ᶠ w in full, ¬ pv (rr (t0 (u0 (trim m4 w)))) (iv (rx (ry (t0 (u0 (trim m4 w))))))
        filter_upwards [hpe_ev, u0.eqv, t0.eqv] with w hw e1 e2
        rw [show u0 (trim m4 w) = trim m3 w from e1,
            show t0 (trim m3 w) = trim rr.stage w from e2]; exact hw
      change _ = std (0 : ℤ)
      rw [← germ_const m4 (0 : ℤ)]
      exact germ_eq.mpr (hpe_u.mono fun k hp => by dsimp only; rw [ite_eq_right hp])
  have hfv_match : germ m4 (fun k => fv_m3 (u0 k) (yv (t0 (u0 k)))) =
      germ m4 (fun k =>
        if pv (rr (t0 (u0 k))) (iv (rx (ry (t0 (u0 k))))) then
          if xv (ry (t0 (u0 k))) = yv (t0 (u0 k)) then (1 : ℤ) else 0
        else 0) := by
    apply germ_eq.mpr
    have hfv_u : ∀ᶠ k in base m4,
        fv (q1 (rp (rr (t0 (u0 k))))) (iv (rx (ry (t0 (u0 k))))) = δ (q2 (rp (rr (t0 (u0 k))))) := by
      change ∀ᶠ w in full, fv (q1 (rp (rr (trim rr.stage w)))) (iv (rx (ry (trim rr.stage w)))) =
        δ (q2 (rp (rr (trim rr.stage w)))) at hfv_rr
      change ∀ᶠ w in full, fv (q1 (rp (rr (t0 (u0 (trim m4 w)))))) (iv (rx (ry (t0 (u0 (trim m4 w)))))) =
        δ (q2 (rp (rr (t0 (u0 (trim m4 w))))))
      filter_upwards [hfv_rr, u0.eqv, t0.eqv] with w hw e1 e2
      rw [show u0 (trim m4 w) = trim m3 w from e1,
          show t0 (trim m3 w) = trim rr.stage w from e2]; exact hw
    filter_upwards [hz_match, hi_match, hx_match, hreq_z, hreq_r, hreq_sp, hfv_u]
      with k hzk hik hxk hrz_k hrr_k hsp_k hfvk
    dsimp only [fv_m3]; rw [dite_eq_left hsp_k]
    have hza : (⟨α (q1 (rp (rz (t1 (u0 k))))), (zv (t1 (u0 k))).1⟩ : GermKit.D.{0}) =
        ⟨α (q1 (rp (rr (t0 (u0 k))))), iv (rx (ry (t0 (u0 k))))⟩ := by
      have hfst : ∀ {s1 s2 : Sample} {a1 : α s1} {b1 : fv s1 a1} {a2 : α s2} {b2 : fv s2 a2},
          s1 = s2 →
          (⟨Σ a : α s1, fv s1 a, ⟨a1, b1⟩⟩ : GermKit.D.{0}) = ⟨Σ a : α s2, fv s2 a, ⟨a2, b2⟩⟩ →
          (⟨α s1, a1⟩ : GermKit.D.{0}) = ⟨α s2, a2⟩ := by
        rintro s1 s2 a1 b1 a2 b2 rfl hd; cases GermKit.dyn_inj hd; rfl
      exact (hfst hrz_k hzk).trans hik.symm
    have hzb : (⟨fv (q1 (rp (rz (t1 (u0 k))))) (zv (t1 (u0 k))).1, (zv (t1 (u0 k))).2⟩ : GermKit.D.{0}) =
        ⟨δ (q2 (rp (rr (t0 (u0 k))))), xv (ry (t0 (u0 k)))⟩ := by
      have hsnd : ∀ {s1 s2 : Sample} {a1 : α s1} {b1 : fv s1 a1} {a2 : α s2} {b2 : fv s2 a2},
          s1 = s2 →
          (⟨Σ a : α s1, fv s1 a, ⟨a1, b1⟩⟩ : GermKit.D.{0}) = ⟨Σ a : α s2, fv s2 a, ⟨a2, b2⟩⟩ →
          (⟨fv s1 a1, b1⟩ : GermKit.D.{0}) = ⟨fv s2 a2, b2⟩ := by
        rintro s1 s2 a1 b1 a2 b2 rfl hd; cases GermKit.dyn_inj hd; rfl
      exact (hsnd hrz_k hzk).trans hxk.symm
    have hcast_fn : ∀ {sp1 sp2 : Sample}
        {z : Σ a : α (q1 (rp sp1)), fv (q1 (rp sp1)) a}
        {i' : α (q1 (rp sp2))} {x' y' : δ (q2 (rp sp2))} (hsp : sp1 = sp2),
        (⟨α (q1 (rp sp1)), z.1⟩ : GermKit.D.{0}) = ⟨α (q1 (rp sp2)), i'⟩ →
        (⟨fv (q1 (rp sp1)) z.1, z.2⟩ : GermKit.D.{0}) = ⟨δ (q2 (rp sp2)), x'⟩ →
        fv (q1 (rp sp2)) i' = δ (q2 (rp sp2)) →
        fn sp1 z (cast (congrArg (fun s => δ (q2 (rp s))) hsp.symm) y') =
          if pv sp2 i' then (if x' = y' then 1 else 0) else 0 := by
      rintro sp1 sp2 ⟨a, b⟩ i' x' y' rfl ha hb hf_eq
      dsimp only [fn]
      have hai : a = i' := GermKit.dyn_inj ha
      subst hai
      rw [dite_eq_left hf_eq]
      have hbx : cast hf_eq b = x' := by
        have h' : (⟨δ (q2 (rp sp1)), cast hf_eq b⟩ : GermKit.D.{0}) = ⟨δ (q2 (rp sp1)), x'⟩ :=
          ((GermKit.D.mk.injEq ..).mpr ⟨hf_eq.symm, (cast_heq ..)⟩).trans hb
        exact GermKit.dyn_inj h'
      rw [hbx, cast_eq]
    exact hcast_fn hsp_k hza hzb hfvk
  refine hrhs_eq.symm.trans (hfv_match.symm.trans ?_)
  apply (germEquiv ℤ).injective
  rw [show germEquiv ℤ (germ m4 _) = GermKit.g m4 _ from (germEquiv ℤ).apply_symm_apply _,
    show germEquiv ℤ (germ m3 _) = GermKit.g m3 _ from (germEquiv ℤ).apply_symm_apply _]
  exact GermKit.g_reidx u0 (fun k => fv_m3 k (yv (t0 k)))

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H03dLittleSig
-- ===== end Conjectures.Bsd.OraclePlateProof.H03dLittleSig =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H03eKnobsAndSig =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Little.{diag,subtotal,codiag}`, `Little.knobs`, `Little.sig`,
`Coherent`, and `CoherentExt` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{LittleOps,LittleSig}.lean
-/

noncomputable section H03eKnobsAndSig

namespace Conjectures.Bsd.OraclePlateProof.HX.Little

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

variable {G : Scale}

/-! ## 1. `diag`, `subtotal`, `codiag` -/

def diag (I : Obj.{0}) (A : Wire G) : LArr A (pi (fun _ : I => A)) :=
  tuple (fun _ : I => lid A)

def subtotal {I : Obj.{0}} (A : Wire G) (p : IPred I) : LArr (pi (fun _ : I => A)) A :=
  (tuple (fun i : I => if Truth (ieval p i) then lid A else 0)).transpose

def codiag (I : Obj.{0}) (A : Wire G) : LArr (pi (fun _ : I => A)) A :=
  subtotal A IPred.fullP

private theorem truth_fullP {I : Obj.{0}} (i : I) : Truth (ieval IPred.fullP i) := by
  have hpf := ieval_spec (constIPred I True) i
    (obj_single_tok I).choose_spec.choose_spec (fixed_token Prop (obj_single_tok I).choose)
    (rf := ⟨(obj_single_tok I).choose, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
    (by unfold constIPred; exact payload_fromPayload _ _)
    (rx := (GermKit.exists_pay ((tok_payload i).trans (obj_single_tok I).choose_spec.choose_spec)).choose)
    (GermKit.exists_pay ((tok_payload i).trans (obj_single_tok I).choose_spec.choose_spec)).choose_spec.choose_spec.symm
  change Truth (ieval (constIPred I True) i)
  rw [germ_eq_of_pay_fixed hpf, truth_iff_eventually]
  exact Eventually.of_forall fun _ => trivial

private theorem not_truth_emptyP {I : Obj.{0}} (i : I) : ¬ Truth (ieval IPred.emptyP i) := by
  have hpf := ieval_spec (constIPred I False) i
    (obj_single_tok I).choose_spec.choose_spec (fixed_token Prop (obj_single_tok I).choose)
    (rf := ⟨(obj_single_tok I).choose, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
    (by unfold constIPred; exact payload_fromPayload _ _)
    (rx := (GermKit.exists_pay ((tok_payload i).trans (obj_single_tok I).choose_spec.choose_spec)).choose)
    (GermKit.exists_pay ((tok_payload i).trans (obj_single_tok I).choose_spec.choose_spec)).choose_spec.choose_spec.symm
  change ¬ Truth (ieval (constIPred I False) i)
  rw [germ_eq_of_pay_fixed hpf, not_truth_iff_eventually]
  exact Eventually.of_forall fun _ => id

theorem eval_diag {I : Obj.{0}} (hI : G.Small I) (A : Wire G) (i : I) :
    (eval (fun _ : I => A) i).comp (diag I A) = lid A := by
  have ht : TupleInternal hI (familyInternal_const I A) (fun _ : I => lid A) := by
    have h := tupleInternal_const_cond I hI A IPred.fullP
    have he : (fun i : I => if Truth (ieval IPred.fullP i) then lid A else 0) =
        fun _ : I => lid A := funext fun i => ite_eq_left (truth_fullP i)
    rwa [he] at h
  exact eval_tuple hI (familyInternal_const I A) ht i

theorem subtotal_copy {I : Obj.{0}} (hI : G.Small I) (A : Wire G) (p : IPred I)
    (y : A.ix) (i : I) (x : A.ix) :
    subtotal A p y (slot hI (fun _ : I => A) (familyInternal_const I A) i x) =
      if Truth (ieval p i) ∧ x = y then 1 else 0 := by
  rw [subtotal, Scale.MatZ.transpose_entry,
    tuple_slot hI (familyInternal_const I A) (tupleInternal_const_cond I hI A p) i x y]
  by_cases hp : Truth (ieval p i)
  · rw [ite_eq_left hp, lid, Scale.MatZ.id_entry]
    by_cases hxy : x = y <;> simp [hp, hxy]
  · rw [ite_eq_right hp, Scale.MatZ.zero_entry]
    simp [hp]

theorem subtotal_empty {I : Obj.{0}} (hI : G.Small I) (A : Wire G) :
    subtotal (I := I) A IPred.emptyP = 0 := by
  refine Scale.MatZ.eq_of_entries fun y z => ?_
  obtain ⟨i, x, rfl⟩ := slot_cases hI (fun _ : I => A) (familyInternal_const I A) z
  rw [subtotal_copy hI, Scale.MatZ.zero_entry]
  simp [not_truth_emptyP]

theorem truth_plus_iff {I : Obj.{0}} (i j : I) (p : IPred I) :
    Truth (ieval (IPred.plus i p) j) ↔ j = i ∨ Truth (ieval p j) := by
  let s0 := obj_single_tok I
  let j0 := s0.choose; let α := s0.choose_spec.choose
  have hIt : I.token = GermKit.g j0 α := s0.choose_spec.choose_spec
  have hP : (IPred I).token = GermKit.g j0 (fun k => α k → Prop) := by
    change (Arr I (fixed Prop)).token = _
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token Prop j0]; rfl
  let ps := GermKit.exists_pay ((tok_payload p).trans hP)
  let rs := ps.choose; let sv := ps.choose_spec.choose
  have hps : payload p = GermKit.pay rs.stage sv := ps.choose_spec.choose_spec.symm
  let pi := GermKit.exists_pay ((tok_payload i).trans (hIt.trans (GermKit.g_reidx rs α).symm))
  let ri := pi.choose; let iv := pi.choose_spec.choose
  have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
  let pj := GermKit.exists_pay ((tok_payload j).trans
    (hIt.trans ((GermKit.g_reidx rs α).symm.trans (GermKit.g_reidx ri _).symm)))
  let rj := pj.choose; let jv := pj.choose_spec.choose
  have hpj : payload j = GermKit.pay rj.stage jv := pj.choose_spec.choose_spec.symm
  have hI_ri : I.token = GermKit.g ri.stage (fun k => α (rs (ri k))) :=
    hIt.trans ((GermKit.g_reidx rs α).symm.trans (GermKit.g_reidx ri _).symm)
  have hplus_ev := ieval_spec (IPred.plus i p) j hI_ri (fixed_token Prop ri.stage)
    (rf := ⟨ri.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
    (by unfold IPred.plus; exact payload_fromPayload _ _) (rx := rj) hpj
  have hp_ev := ieval_spec p j (hIt.trans (GermKit.g_reidx rs α).symm) (fixed_token Prop rs.stage)
    (rf := ⟨rs.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hps (rx := ri.comp rj) hpj
  rw [germ_eq_of_pay_fixed hplus_ev, germ_eq_of_pay_fixed hp_ev,
    truth_iff_eventually, truth_iff_eventually]
  change (∀ᶠ k in base rj.stage, jv k = iv (rj k) ∨ sv (ri (rj k)) (jv k)) ↔ _
  rw [Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rj.stage))]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro heq
    apply payload_inj
    rw [hpj, hpi, ← GermKit.pay_reidx rj iv]
    exact GermKit.geq.mpr (heq.mono fun k hk => congrArg (GermKit.D.mk _) hk)
  · intro heq
    have hpe : GermKit.pay rj.stage jv = GermKit.pay rj.stage (fun k => iv (rj k)) :=
      hpj.symm.trans ((congrArg payload heq).trans (hpi.trans (GermKit.pay_reidx rj iv).symm))
    exact (GermKit.geq.mp hpe).mono fun k hk => GermKit.dyn_inj hk

theorem subtotal_plus {I : Obj.{0}} (hI : G.Small I) (A : Wire G) {p : IPred I} {i : I}
    (hi : ¬ Truth (ieval p i)) :
    subtotal A (IPred.plus i p) = eval (fun _ : I => A) i + subtotal A p := by
  refine Scale.MatZ.eq_of_entries fun y z => ?_
  obtain ⟨i', x, rfl⟩ := slot_cases hI (fun _ : I => A) (familyInternal_const I A) z
  rw [Scale.MatZ.add_entry, subtotal_copy hI, subtotal_copy hI,
    eval_eq_pick hI (familyInternal_const I A), Scale.MatZ.pickInt_entry]
  change _ = (if slot hI (fun _ : I => A) (familyInternal_const I A) i y =
    slot hI (fun _ : I => A) (familyInternal_const I A) i' x then (1 : G.Integer) else 0) + _
  by_cases h : i' = i
  · subst h
    have ht : Truth (ieval (IPred.plus i' p) i') := (truth_plus_iff i' i' p).mpr (Or.inl rfl)
    rw [ite_eq_right (show ¬ (Truth (ieval p i') ∧ x = y) from fun hc => hi hc.1), add_zero]
    by_cases hxy : x = y
    · subst hxy; simp [ht]
    · rw [ite_eq_right (by intro hc; exact hxy hc.2),
        ite_eq_right (fun hs => hxy (slot_inj hI _ (familyInternal_const I A) i' hs.symm))]
  · have hiff : Truth (ieval (IPred.plus i p) i') ↔ Truth (ieval p i') := by
      rw [truth_plus_iff]; simp [h]
    rw [ite_eq_right (slot_ne hI _ (familyInternal_const I A) (Ne.symm h) y x), zero_add]
    simp [hiff]

theorem codiag_copy {I : Obj.{0}} (hI : G.Small I) (A : Wire G) (y : A.ix) (i : I) (x : A.ix) :
    codiag I A y (slot hI (fun _ : I => A) (familyInternal_const I A) i x) =
      if y = x then 1 else 0 := by
  rw [codiag, subtotal_copy hI]
  by_cases hxy : y = x
  · subst hxy; simp [truth_fullP]
  · simp [truth_fullP, hxy, Ne.symm hxy]

theorem codiag_single {I : Obj.{0}} (hI : G.Small I) (A : Wire G) (i : I) :
    (codiag I A).comp (single (fun _ : I => A) i) = lid A := by
  refine Scale.MatZ.eq_of_entries fun y x => ?_
  rw [single, eval_eq_pick hI (familyInternal_const I A)]
  refine (Scale.MatZ.comp_pickInt_transpose_entry (hI := A.small) (hJ := (pi (fun _ : I => A)).small)
    (hK := A.small) (codiag I A) (slotArr hI (fun _ : I => A) (familyInternal_const I A) i) y x).trans ?_
  exact (codiag_copy hI A y i x).trans (by rw [lid, Scale.MatZ.id_entry])

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H03eKnobsAndSig
-- ===== end Conjectures.Bsd.OraclePlateProof.H03eKnobsAndSig =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H04aLittleSig =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Little.knobs`, `Little.comp_codiag`, `Coherent (Little.knobs G)`,
`CoherentExt (Little.knobs G)`, and `Little.sig` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{LittleOps,LittleSig}.lean
-/

noncomputable section H04aLittleSig

namespace Conjectures.Bsd.OraclePlateProof.HX.Little

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

variable {G : Scale}

/-! ## 1. `comp_codiag` helper & proof -/

theorem lhs_codiag_entry {I : Obj.{0}} (hI : G.Small I) {A B : Wire G}
    (f : LArr A B) (y : B.ix) (i : I) (x : A.ix) :
    f.comp (codiag I A) y (slot hI (fun _ : I => A) (familyInternal_const I A) i x) = f y x := by
  rw [Scale.MatZ.comp_entry]
  have he : (fun k => f y k * codiag I A k (slot hI (fun _ : I => A) (familyInternal_const I A) i x)) =
      (fun k => f y k * (Scale.MatZ.pickInt G A.small A.small (iid A.ix)).transpose k x) := by
    funext k
    rw [codiag_copy hI, Scale.MatZ.transpose_entry, Scale.MatZ.pickInt_entry, iid_apply]
    by_cases hkx : k = x
    · subst hkx; simp
    · rw [ite_eq_right hkx, ite_eq_right (Ne.symm hkx)]
  rw [he, ← Scale.MatZ.comp_entry, Scale.MatZ.comp_pickInt_transpose_entry, iid_apply]

/-- Helper: pointwise multiplication of two internal integer-valued arrows `Arr I (fixed ℤ)`. -/
private def mulArrInt {I : Obj.{0}} (a b : Arr I (fixed ℤ)) : Arr I (fixed ℤ) := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let pa := GermKit.exists_pay ((tok_payload a).trans hF)
  let ra := pa.choose; let av := pa.choose_spec.choose
  let pb := GermKit.exists_pay ((tok_payload b).trans (hF.trans (GermKit.g_reidx ra _).symm))
  let rb := pb.choose; let bv := pb.choose_spec.choose
  let r := ra.comp rb
  have hFr : (Arr I (fixed ℤ)).token = GermKit.g r.stage (fun k => α (r k) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt.trans (GermKit.g_reidx r α).symm, fixed_token ℤ r.stage]; rfl
  exact fromPayload (Arr I (fixed ℤ))
    (GermKit.pay r.stage (fun k x => av (rb k) x * bv k x))
    ((GermKit.tok_pay _ _).trans hFr.symm)

private theorem ieval_mulArrInt {I : Obj.{0}} (a b : Arr I (fixed ℤ)) (x : I) :
    ieval (mulArrInt a b) x = ieval a x * ieval b x := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let pa := GermKit.exists_pay ((tok_payload a).trans hF)
  let ra := pa.choose; let av := pa.choose_spec.choose
  have hpa : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
  let pb := GermKit.exists_pay ((tok_payload b).trans (hF.trans (GermKit.g_reidx ra _).symm))
  let rb := pb.choose; let bv := pb.choose_spec.choose
  have hpb : payload b = GermKit.pay rb.stage bv := pb.choose_spec.choose_spec.symm
  let r := ra.comp rb
  have hIr : I.token = GermKit.g r.stage (fun k => α (r k)) :=
    hIt.trans (GermKit.g_reidx r α).symm
  let px := GermKit.exists_pay ((tok_payload x).trans hIr)
  let rx := px.choose; let xv := px.choose_spec.choose
  have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have h1 := germ_eq_of_pay_fixed (ieval_spec (mulArrInt a b) x hIr (fixed_token ℤ r.stage)
    (rf := idr) (by unfold mulArrInt; exact payload_fromPayload _ _) (rx := rx) hpx)
  have h2 := germ_eq_of_pay_fixed (ieval_spec a x hIt (fixed_token ℤ j)
    (rf := ra) hpa (rx := rb.comp rx) hpx)
  have h3 := germ_eq_of_pay_fixed (ieval_spec b x (hIt.trans (GermKit.g_reidx ra α).symm)
    (fixed_token ℤ ra.stage) (rf := rb) hpb (rx := rx) hpx)
  rw [h1, h2, h3]
  exact (hyMap₂_germ (· * ·) rx.stage _ _).symm

/-- Row extraction arrow from a matrix's internal witness. -/
private def rowArr {I J : Obj.{0}} {hI : G.Small I} {hJ : G.Small J}
    (M : G.MatZ I J hI hJ) (i : I) : Arr J (fixed ℤ) :=
  ieval M.internal.choose i

/-- Column extraction arrow from a matrix's internal witness. -/
private def colArr {I J : Obj.{0}} {hI : G.Small I} {hJ : G.Small J}
    (M : G.MatZ I J hI hJ) (x : J) : Arr I (fixed ℤ) :=
  ieval M.transpose.internal.choose x

private theorem ieval_rowArr {I J : Obj.{0}} {hI : G.Small I} {hJ : G.Small J}
    (M : G.MatZ I J hI hJ) (i : I) (x : J) :
    ieval (rowArr M i) x = (M i x).1 := (M.internal.choose_spec i x).symm

private theorem ieval_colArr {I J : Obj.{0}} {hI : G.Small I} {hJ : G.Small J}
    (M : G.MatZ I J hI hJ) (i : I) (x : J) :
    ieval (colArr M x) i = (M i x).1 := (M.transpose.internal.choose_spec x i).symm

theorem matZ_comp_entry_single {I J K : Obj.{0}}
    {hI : G.Small I} {hJ : G.Small J} {hK : G.Small K}
    (M : G.MatZ I J hI hJ) (N : G.MatZ J K hJ hK) (i : I) (k : K) (j0 : J)
    (h0 : ∀ j, j ≠ j0 → M i j * N j k = 0) :
    M.comp N i k = M i j0 * N j0 k := by
  rw [Scale.MatZ.comp_entry]
  exact Scale.Integer.sum_eq_single hJ j0 h0 (mulArrInt (rowArr M i) (colArr N k)) fun j => by
    rw [ieval_mulArrInt, ieval_rowArr, ieval_colArr]; rfl

theorem block_entry_comp {I : Obj.{0}} (hI : G.Small I) {A B : Wire G}
    (f : LArr A B) (i' : I) (x' : B.ix) (i : I) (x : A.ix) :
    f.comp (eval (fun _ : I => A) i') x'
      (slot hI (fun _ : I => A) (familyInternal_const I A) i x) =
      if i' = i then f x' x else 0 := by
  rw [eval_eq_pick hI (familyInternal_const I A), Scale.MatZ.comp_entry]
  have he : (fun k => f x' k *
        Scale.MatZ.pickInt G A.small (pi (fun _ : I => A)).small
          (slotArr hI (fun _ : I => A) (familyInternal_const I A) i') k
          (slot hI (fun _ : I => A) (familyInternal_const I A) i x)) =
      (fun k => if i' = i then f x' k * (Scale.MatZ.pickInt G A.small A.small (iid A.ix)).transpose k x else 0) := by
    funext k
    rw [Scale.MatZ.pickInt_entry]
    change f x' k * (if slot hI (fun _ : I => A) (familyInternal_const I A) i' k =
      slot hI (fun _ : I => A) (familyInternal_const I A) i x then (1 : G.Integer) else 0) = _
    by_cases hi : i' = i
    · subst hi
      rw [ite_eq_left rfl, Scale.MatZ.transpose_entry, Scale.MatZ.pickInt_entry, iid_apply]
      by_cases hkx : k = x
      · subst hkx; simp
      · rw [ite_eq_right (fun hs => hkx (slot_inj hI _ (familyInternal_const I A) i' hs)),
          ite_eq_right (Ne.symm hkx)]
    · rw [ite_eq_right hi, ite_eq_right (slot_ne hI _ (familyInternal_const I A) hi k x), mul_zero]
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left rfl]
    have he' : (fun k => f x' k *
        Scale.MatZ.pickInt G A.small (pi (fun _ : I => A)).small
          (slotArr hI (fun _ : I => A) (familyInternal_const I A) i') k
          (slot hI (fun _ : I => A) (familyInternal_const I A) i' x)) =
        (fun k => f x' k * (Scale.MatZ.pickInt G A.small A.small (iid A.ix)).transpose k x) := by
      funext k; simpa [ite_eq_left rfl] using congrFun he k
    rw [he', ← Scale.MatZ.comp_entry, Scale.MatZ.comp_pickInt_transpose_entry, iid_apply]
  · rw [ite_eq_right hi]
    have he' : (fun k => f x' k *
        Scale.MatZ.pickInt G A.small (pi (fun _ : I => A)).small
          (slotArr hI (fun _ : I => A) (familyInternal_const I A) i') k
          (slot hI (fun _ : I => A) (familyInternal_const I A) i x)) = fun _ => 0 := by
      funext k; simpa [ite_eq_right hi] using congrFun he k
    rw [he', Scale.Integer.sum_zero]

/-- `TupleInternal` for `fun i => f.comp (eval (fun _ => A) i)`. -/
private theorem tupleInternal_block {I : Obj.{0}} (hI : G.Small I) {A B : Wire G}
    (f : LArr A B) :
    TupleInternal hI (familyInternal_const I B)
      (fun i => f.comp (eval (fun _ : I => A) i)) := by
  let hWA := familyInternal_const I A
  let hWB := familyInternal_const I B
  let jA := hWA.choose; let αA := hWA.choose_spec.choose; let fA := hWA.choose_spec.choose_spec.choose
  let jB := hWB.choose; let αB := hWB.choose_spec.choose; let fB := hWB.choose_spec.choose_spec.choose
  have hIA : I.token = GermKit.g jA αA := hWA.choose_spec.choose_spec.choose_spec.1
  have hIB : I.token = GermKit.g jB αB := hWB.choose_spec.choose_spec.choose_spec.1
  have hPA : (pi (fun _ : I => A)).ix.token = GermKit.g jA (fun k => Σ a : αA k, fA k a) := by
    rw [pi, dite_eq_left ⟨hI, hWA⟩, Obj.token_ofToken]
  have hPB : (pi (fun _ : I => B)).ix.token = GermKit.g jB (fun k => Σ a : αB k, fB k a) := by
    rw [pi, dite_eq_left ⟨hI, hWB⟩, Obj.token_ofToken]
  -- Extract f's internal matrix at common stage
  obtain ⟨af, hfa⟩ := f.internal
  obtain ⟨jf, β, δ, hBt, hAt⟩ := GermKit.pair_surj B.ix.token A.ix.token
  have hF_f : (Arr B.ix (Arr A.ix (fixed ℤ))).token = GermKit.g jf (fun k => β k → δ k → ℤ) := by
    rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, ← hBt, ← hAt,
      fixed_token ℤ jf]; rfl
  let pf := GermKit.exists_pay ((tok_payload af).trans hF_f)
  let rf := pf.choose; let fv := pf.choose_spec.choose
  have hpf : payload af = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let m := (jA.joint jB).joint rf.stage
  let qA := (Reidx.grow (Stage.le_joint_left jA jB)).comp
    (Reidx.grow (Stage.le_joint_left (jA.joint jB) rf.stage))
  let qB := (Reidx.grow (Stage.le_joint_right jA jB)).comp
    (Reidx.grow (Stage.le_joint_left (jA.joint jB) rf.stage))
  let qf := Reidx.grow (Stage.le_joint_right (jA.joint jB) rf.stage)
  have hα_eq : (fun k => αA (qA k)) =ᶠ[base m] (fun k => αB (qB k)) :=
    GermKit.geq.mp ((GermKit.g_reidx qA αA).trans
      ((hIA.symm.trans hIB).trans (GermKit.g_reidx qB αB).symm))
  have hPmA : (pi (fun _ : I => A)).ix.token =
      GermKit.g m (fun k => Σ a : αA (qA k), fA (qA k) a) :=
    hPA.trans (GermKit.g_reidx qA _).symm
  have hPmB : (pi (fun _ : I => B)).ix.token =
      GermKit.g m (fun k => Σ a : αB (qB k), fB (qB k) a) :=
    hPB.trans (GermKit.g_reidx qB _).symm
  have hFm : (Arr (pi (fun _ : I => B)).ix (Arr (pi (fun _ : I => A)).ix (fixed ℤ))).token =
      GermKit.g m (fun k =>
        (Σ a : αB (qB k), fB (qB k) a) → (Σ a : αA (qA k), fA (qA k) a) → ℤ) := by
    rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hPmB, hPmA,
      fixed_token ℤ m]; rfl
  let fn : ∀ k, (Σ a : αB (qB k), fB (qB k) a) → (Σ a : αA (qA k), fA (qA k) a) → ℤ :=
    fun k zB zA =>
      if hα : αB (qB k) = αA (qA k) then
        if cast hα zB.1 = zA.1 then
          if h1 : fB (qB k) zB.1 = β (rf (qf k)) then
            if h2 : fA (qA k) zA.1 = δ (rf (qf k)) then
              fv (qf k) (cast h1 zB.2) (cast h2 zA.2)
            else 0
          else 0
        else 0
      else 0
  let arr : Arr (pi (fun _ : I => B)).ix (Arr (pi (fun _ : I => A)).ix (fixed ℤ)) :=
    fromPayload _ (GermKit.pay m fn) ((GermKit.tok_pay _ _).trans hFm.symm)
  refine ⟨arr, fun i' x' zA => ?_⟩
  obtain ⟨i, x, rfl⟩ := slot_cases hI (fun _ : I => A) hWA zA
  rw [block_entry_comp hI f i' x' i x]
  obtain ⟨rB0, ivB0, rxB0, xvB0, hpiB0, hpxB0, hslB⟩ := slot_payload hI (fun _ : I => B) hWB i' x'
  obtain ⟨rA0, ivA0, rxA0, xvA0, hpiA0, hpxA0, hslA⟩ := slot_payload hI (fun _ : I => A) hWA i x
  let pzB := GermKit.exists_pay ((tok_payload (slot hI (fun _ : I => B) hWB i' x')).trans hPmB)
  let rzB := pzB.choose; let zvB := pzB.choose_spec.choose
  have hzpB : payload (slot hI (fun _ : I => B) hWB i' x') = GermKit.pay rzB.stage zvB :=
    pzB.choose_spec.choose_spec.symm
  let pzA := GermKit.exists_pay ((tok_payload (slot hI (fun _ : I => A) hWA i x)).trans
    (hPmA.trans (GermKit.g_reidx rzB _).symm))
  let rzA := pzA.choose; let zvA := pzA.choose_spec.choose
  have hzpA : payload (slot hI (fun _ : I => A) hWA i x) = GermKit.pay rzA.stage zvA :=
    pzA.choose_spec.choose_spec.symm
  let r := rzB.comp rzA
  have hAAm : (Arr (pi (fun _ : I => A)).ix (fixed ℤ)).token =
      GermKit.g m (fun k => (Σ a : αA (qA k), fA (qA k) a) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hPmA, fixed_token ℤ m]; rfl
  let idm : Reidx m := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have h1 := ieval_spec arr (slot hI (fun _ : I => B) hWB i' x') hPmB hAAm
    (rf := idm) (payload_fromPayload _ _) (rx := r) (hzpB.trans (GermKit.pay_reidx rzA zvB).symm)
  have h2 := ieval_spec (ieval arr (slot hI (fun _ : I => B) hWB i' x'))
    (slot hI (fun _ : I => A) hWA i x)
    (hPmA.trans (GermKit.g_reidx r _).symm) (fixed_token ℤ r.stage)
    (rf := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) h1
    (rx := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hzpA
  rw [germ_eq_of_pay_fixed h2]
  -- Align stages with (rxB0, rxA0)
  let m2 := (r.stage.joint rxB0.stage).joint rxA0.stage
  let tR := (Reidx.grow (Stage.le_joint_left r.stage rxB0.stage)).comp
    (Reidx.grow (Stage.le_joint_left (r.stage.joint rxB0.stage) rxA0.stage))
  let tB := (Reidx.grow (Stage.le_joint_right r.stage rxB0.stage)).comp
    (Reidx.grow (Stage.le_joint_left (r.stage.joint rxB0.stage) rxA0.stage))
  let tA := Reidx.grow (Stage.le_joint_right (r.stage.joint rxB0.stage) rxA0.stage)
  have hzB_eq := GermKit.geq.mp ((GermKit.pay_reidx (rzA.comp tR) zvB).trans
    ((hzpB.symm.trans hslB).trans (GermKit.pay_reidx tB _).symm))
  have hzA_eq := GermKit.geq.mp ((GermKit.pay_reidx tR zvA).trans
    ((hzpA.symm.trans hslA).trans (GermKit.pay_reidx tA _).symm))
  have hreqB : (fun k => qB (r (tR k))) =ᶠ[base m2] (fun k => rB0 (rxB0 (tB k))) := by
    change ∀ᶠ w in full, qB (r (tR (trim m2 w))) = rB0 (rxB0 (tB (trim m2 w)))
    filter_upwards [tR.eqv, r.eqv, qB.eqv, tB.eqv, rxB0.eqv, rB0.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show tR (trim m2 w) = trim r.stage w from e1, show r (trim r.stage w) = trim m w from e2,
        show qB (trim m w) = trim jB w from e3, show tB (trim m2 w) = trim rxB0.stage w from e4,
        show rxB0 (trim rxB0.stage w) = trim rB0.stage w from e5, show rB0 (trim rB0.stage w) = trim jB w from e6]
  have hreqA : (fun k => qA (r (tR k))) =ᶠ[base m2] (fun k => rA0 (rxA0 (tA k))) := by
    change ∀ᶠ w in full, qA (r (tR (trim m2 w))) = rA0 (rxA0 (tA (trim m2 w)))
    filter_upwards [tR.eqv, r.eqv, qA.eqv, tA.eqv, rxA0.eqv, rA0.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show tR (trim m2 w) = trim r.stage w from e1, show r (trim r.stage w) = trim m w from e2,
        show qA (trim m w) = trim jA w from e3, show tA (trim m2 w) = trim rxA0.stage w from e4,
        show rxA0 (trim rxA0.stage w) = trim rA0.stage w from e5, show rA0 (trim rA0.stage w) = trim jA w from e6]
  have hα_m2 : ∀ᶠ k in base m2, αB (qB (r (tR k))) = αA (qA (r (tR k))) := by
    change ∀ᶠ w in full, αA (qA (trim m w)) = αB (qB (trim m w)) at hα_eq
    change ∀ᶠ w in full, αB (qB (r (tR (trim m2 w)))) = αA (qA (r (tR (trim m2 w))))
    filter_upwards [hα_eq, tR.eqv, r.eqv] with w hw e1 e2
    rw [show tR (trim m2 w) = trim r.stage w from e1, show r (trim r.stage w) = trim m w from e2]; exact hw.symm
  have hfB_β : GermKit.g m2 (fun k => fB (rB0 (rxB0 (tB k))) (ivB0 (rxB0 (tB k)))) =
      GermKit.g m2 (fun k => β (rf (qf (r (tR k))))) := by
    let hWiB := hWB.choose_spec.choose_spec.choose_spec.2 i'
    let rB' := hWiB.choose; let ivB' := hWiB.choose_spec.choose
    have hpiB' := hWiB.choose_spec.choose_spec.1
    have hWtB' := hWiB.choose_spec.choose_spec.2
    let mB := m2.joint rB'.stage
    let w0 := Reidx.grow (Stage.le_joint_left m2 rB'.stage)
    let w1 := Reidx.grow (Stage.le_joint_right m2 rB'.stage)
    have hreq : (fun k => rB0 (rxB0 (tB (w0 k)))) =ᶠ[base mB] (fun k => rB' (w1 k)) := by
      change ∀ᶠ w in full, rB0 (rxB0 (tB (w0 (trim mB w)))) = rB' (w1 (trim mB w))
      filter_upwards [w0.eqv, tB.eqv, rxB0.eqv, rB0.eqv, w1.eqv, rB'.eqv] with w e1 e2 e3 e4 e5 e6
      rw [show w0 (trim mB w) = trim m2 w from e1, show tB (trim m2 w) = trim rxB0.stage w from e2,
          show rxB0 (trim rxB0.stage w) = trim rB0.stage w from e3, show rB0 (trim rB0.stage w) = trim jB w from e4,
          show w1 (trim mB w) = trim rB'.stage w from e5, show rB' (trim rB'.stage w) = trim jB w from e6]
    have hpe := GermKit.geq.mp (((GermKit.pay_reidx w0 (fun k => ivB0 (rxB0 (tB k)))).trans
      ((GermKit.pay_reidx tB (fun k => ivB0 (rxB0 k))).trans (GermKit.pay_reidx rxB0 ivB0))).trans
      ((hpiB0.symm.trans hpiB').trans (GermKit.pay_reidx w1 ivB').symm))
    refine (GermKit.g_reidx w0 (fun k => fB (rB0 (rxB0 (tB k))) (ivB0 (rxB0 (tB k))))).symm.trans
      (Eq.trans (GermKit.geq.mpr ?_)
        ((GermKit.g_reidx w1 (fun k => fB (rB' k) (ivB' k))).trans
          (hWtB'.symm.trans (hBt.symm.trans ((GermKit.g_reidx rf β).symm.trans
            ((GermKit.g_reidx qf (fun k => β (rf k))).symm.trans
              ((GermKit.g_reidx r (fun k => β (rf (qf k)))).symm.trans
                (GermKit.g_reidx tR (fun k => β (rf (qf (r k))))).symm)))))))
    filter_upwards [hreq, hpe] with k hk hdk
    have hc : ∀ {s1 s2 : Sample} {a1 : αB s1} {a2 : αB s2},
        s1 = s2 → (⟨αB s1, a1⟩ : GermKit.D.{0}) = ⟨αB s2, a2⟩ → fB s1 a1 = fB s2 a2 := by
      rintro s1 s2 a1 a2 rfl hd; rw [GermKit.dyn_inj hd]
    exact hc hk hdk
  have hfA_δ : GermKit.g m2 (fun k => fA (rA0 (rxA0 (tA k))) (ivA0 (rxA0 (tA k)))) =
      GermKit.g m2 (fun k => δ (rf (qf (r (tR k))))) := by
    let hWiA := hWA.choose_spec.choose_spec.choose_spec.2 i
    let rA' := hWiA.choose; let ivA' := hWiA.choose_spec.choose
    have hpiA' := hWiA.choose_spec.choose_spec.1
    have hWtA' := hWiA.choose_spec.choose_spec.2
    let mA := m2.joint rA'.stage
    let w0 := Reidx.grow (Stage.le_joint_left m2 rA'.stage)
    let w1 := Reidx.grow (Stage.le_joint_right m2 rA'.stage)
    have hreq : (fun k => rA0 (rxA0 (tA (w0 k)))) =ᶠ[base mA] (fun k => rA' (w1 k)) := by
      change ∀ᶠ w in full, rA0 (rxA0 (tA (w0 (trim mA w)))) = rA' (w1 (trim mA w))
      filter_upwards [w0.eqv, tA.eqv, rxA0.eqv, rA0.eqv, w1.eqv, rA'.eqv] with w e1 e2 e3 e4 e5 e6
      rw [show w0 (trim mA w) = trim m2 w from e1, show tA (trim m2 w) = trim rxA0.stage w from e2,
          show rxA0 (trim rxA0.stage w) = trim rA0.stage w from e3, show rA0 (trim rA0.stage w) = trim jA w from e4,
          show w1 (trim mA w) = trim rA'.stage w from e5, show rA' (trim rA'.stage w) = trim jA w from e6]
    have hpe := GermKit.geq.mp (((GermKit.pay_reidx w0 (fun k => ivA0 (rxA0 (tA k)))).trans
      ((GermKit.pay_reidx tA (fun k => ivA0 (rxA0 k))).trans (GermKit.pay_reidx rxA0 ivA0))).trans
      ((hpiA0.symm.trans hpiA').trans (GermKit.pay_reidx w1 ivA').symm))
    refine (GermKit.g_reidx w0 (fun k => fA (rA0 (rxA0 (tA k))) (ivA0 (rxA0 (tA k))))).symm.trans
      (Eq.trans (GermKit.geq.mpr ?_)
        ((GermKit.g_reidx w1 (fun k => fA (rA' k) (ivA' k))).trans
          (hWtA'.symm.trans (hAt.symm.trans ((GermKit.g_reidx rf δ).symm.trans
            ((GermKit.g_reidx qf (fun k => δ (rf k))).symm.trans
              ((GermKit.g_reidx r (fun k => δ (rf (qf k)))).symm.trans
                (GermKit.g_reidx tR (fun k => δ (rf (qf (r k))))).symm)))))))
    filter_upwards [hreq, hpe] with k hk hdk
    have hc : ∀ {s1 s2 : Sample} {a1 : αA s1} {a2 : αA s2},
        s1 = s2 → (⟨αA s1, a1⟩ : GermKit.D.{0}) = ⟨αA s2, a2⟩ → fA s1 a1 = fA s2 a2 := by
      rintro s1 s2 a1 a2 rfl hd; rw [GermKit.dyn_inj hd]
    exact hc hk hdk
  have hreq_qfk : (fun k => qf (r (tR k))) =ᶠ[base m2] (fun k => qf (r (tR k))) :=
    Eventually.of_forall fun _ => rfl
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left rfl, hfa x' x]
    have hi_match := GermKit.geq.mp ((GermKit.pay_reidx (rxB0.comp tB) ivB0).trans
      ((hpiB0.symm.trans hpiA0).trans (GermKit.pay_reidx (rxA0.comp tA) ivA0).symm))
    let px' := GermKit.exists_pay ((tok_payload x').trans (hBt.symm.trans (GermKit.g_reidx rf β).symm))
    let rx' := px'.choose; let x'v := px'.choose_spec.choose
    have hpx' : payload x' = GermKit.pay rx'.stage x'v := px'.choose_spec.choose_spec.symm
    let px := GermKit.exists_pay ((tok_payload x).trans
      (hAt.symm.trans ((GermKit.g_reidx rf δ).symm.trans (GermKit.g_reidx rx' _).symm)))
    let rxx := px.choose; let xxv := px.choose_spec.choose
    have hpx : payload x = GermKit.pay rxx.stage xxv := px.choose_spec.choose_spec.symm
    have hAB_rf : (Arr A.ix (fixed ℤ)).token = GermKit.g rf.stage (fun k => δ (rf k) → ℤ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hAt.symm.trans (GermKit.g_reidx rf δ).symm,
        fixed_token ℤ rf.stage]; rfl
    have hf1 := ieval_spec af x' (hBt.symm.trans (GermKit.g_reidx rf β).symm) hAB_rf
      (rf := ⟨rf.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpf
      (rx := rx') hpx'
    have hf2 := ieval_spec (ieval af x') x
      (hAt.symm.trans ((GermKit.g_reidx rf δ).symm.trans (GermKit.g_reidx rx' _).symm))
      (fixed_token ℤ rx'.stage)
      (rf := ⟨rx'.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hf1 (rx := rxx) hpx
    rw [germ_eq_of_pay_fixed hf2]
    let m3 := m2.joint rxx.stage
    let u0 := Reidx.grow (Stage.le_joint_left m2 rxx.stage)
    let u1 := Reidx.grow (Stage.le_joint_right m2 rxx.stage)
    have hre1 : germ rxx.stage (fun k => fv (rx' (rxx k)) (x'v (rxx k)) (xxv k)) =
        germ m3 (fun k => fv (rx' (rxx (u1 k))) (x'v (rxx (u1 k))) (xxv (u1 k))) := by
      apply (germEquiv ℤ).injective
      rw [show germEquiv ℤ (germ rxx.stage _) = GermKit.g rxx.stage _ from (germEquiv ℤ).apply_symm_apply _,
        show germEquiv ℤ (germ m3 _) = GermKit.g m3 _ from (germEquiv ℤ).apply_symm_apply _]
      exact (GermKit.g_reidx u1 (fun k => fv (rx' (rxx k)) (x'v (rxx k)) (xxv k))).symm
    have hre2 : germ r.stage (fun k => fn (r k) (zvB (rzA k)) (zvA k)) =
        germ m3 (fun k => fn (r (tR (u0 k))) (zvB (rzA (tR (u0 k)))) (zvA (tR (u0 k)))) := by
      apply (germEquiv ℤ).injective
      rw [show germEquiv ℤ (germ r.stage _) = GermKit.g r.stage _ from (germEquiv ℤ).apply_symm_apply _,
        show germEquiv ℤ (germ m3 _) = GermKit.g m3 _ from (germEquiv ℤ).apply_symm_apply _]
      exact ((GermKit.g_reidx u0 (fun k => fn (r (tR k)) (zvB (rzA (tR k))) (zvA (tR k)))).trans
        (GermKit.g_reidx tR (fun k => fn (r k) (zvB (rzA k)) (zvA k)))).symm
    dsimp only [id] at hre2 ⊢
    rw [hre1, hre2]
    apply germ_eq.mpr
    have lift_m3 {P : Sample → Prop} (h : ∀ᶠ k in base m2, P k) : ∀ᶠ k in base m3, P (u0 k) := by
      change ∀ᶠ w in full, P (trim m2 w) at h
      change ∀ᶠ w in full, P (u0 (trim m3 w))
      filter_upwards [h, u0.eqv] with w hw ew
      rw [show u0 (trim m3 w) = trim m2 w from ew]; exact hw
    have hx'm := GermKit.geq.mp ((((GermKit.pay_reidx u0 (fun k => xvB0 (tB k))).trans
      (GermKit.pay_reidx tB xvB0)).trans (hpxB0.symm.trans hpx')).trans
      (((GermKit.pay_reidx u1 (fun k => x'v (rxx k))).trans (GermKit.pay_reidx rxx x'v)).symm))
    have hxm := GermKit.geq.mp (((GermKit.pay_reidx u0 (fun k => xvA0 (tA k))).trans
      (GermKit.pay_reidx tA xvA0)).trans ((hpxA0.symm.trans hpx).trans (GermKit.pay_reidx u1 xxv).symm))
    have hreqf : (fun k => qf (r (tR (u0 k)))) =ᶠ[base m3] (fun k => rx' (rxx (u1 k))) := by
      change ∀ᶠ w in full, qf (r (tR (u0 (trim m3 w)))) = rx' (rxx (u1 (trim m3 w)))
      filter_upwards [u0.eqv, tR.eqv, r.eqv, qf.eqv, u1.eqv, rxx.eqv, rx'.eqv]
        with w e1 e2 e3 e4 e5 e6 e7
      rw [show u0 (trim m3 w) = trim m2 w from e1, show tR (trim m2 w) = trim r.stage w from e2,
          show r (trim r.stage w) = trim m w from e3, show qf (trim m w) = trim rf.stage w from e4,
          show u1 (trim m3 w) = trim rxx.stage w from e5, show rxx (trim rxx.stage w) = trim rx'.stage w from e6,
          show rx' (trim rx'.stage w) = trim rf.stage w from e7]
    filter_upwards [hreqf, hx'm, hxm, lift_m3 hzB_eq, lift_m3 hzA_eq, lift_m3 hreqB, lift_m3 hreqA,
      lift_m3 hα_m2, lift_m3 hi_match, lift_m3 (GermKit.geq.mp hfB_β), lift_m3 (GermKit.geq.mp hfA_δ)]
      with k hrf hx'k hxk hzBk hzAk hreqBk hreqAk hαk hik hfBk hfAk
    have hfn_eval : ∀ {sB sA sr sB0 sA0 sr' : Sample}
        {zB : Σ a : αB sB, fB sB a}
        {zA : Σ a : αA sA, fA sA a}
        {iB : αB sB0} {xB : fB sB0 iB}
        {iA : αA sA0} {xA : fA sA0 iA}
        {vB : β (rf sr')} {vA : δ (rf sr')},
        sB = sB0 → sA = sA0 → sr = sr' →
        (hα : αB sB = αA sA) →
        (⟨Σ a : αB sB, fB sB a, zB⟩ : GermKit.D.{0}) = ⟨Σ a : αB sB0, fB sB0 a, ⟨iB, xB⟩⟩ →
        (⟨Σ a : αA sA, fA sA a, zA⟩ : GermKit.D.{0}) = ⟨Σ a : αA sA0, fA sA0 a, ⟨iA, xA⟩⟩ →
        (⟨αB sB0, iB⟩ : GermKit.D.{0}) = ⟨αA sA0, iA⟩ →
        (h1 : fB sB0 iB = β (rf sr)) →
        (h2 : fA sA0 iA = δ (rf sr)) →
        (⟨fB sB0 iB, xB⟩ : GermKit.D.{0}) = ⟨β (rf sr'), vB⟩ →
        (⟨fA sA0 iA, xA⟩ : GermKit.D.{0}) = ⟨δ (rf sr'), vA⟩ →
        fv sr' vB vA =
          (if hα' : αB sB = αA sA then
            if cast hα' zB.1 = zA.1 then
              if h1' : fB sB zB.1 = β (rf sr) then
                if h2' : fA sA zA.1 = δ (rf sr) then
                  fv sr (cast h1' zB.2) (cast h2' zA.2)
                else 0
              else 0
            else 0
          else 0) := by
      rintro sB sA sr sB0 sA0 sr' ⟨aB, bB⟩ ⟨aA, bA⟩ iB xB iA xA vB vA hB hA hsr hα hzB hzA hi_d hf1 hf2 hxB hxA
      subst hB; subst hA; subst hsr
      cases GermKit.dyn_inj hzB
      cases GermKit.dyn_inj hzA
      rw [dite_eq_left hα]
      have hci : cast hα aB = aA := GermKit.dyn_inj (((GermKit.D.mk.injEq ..).mpr ⟨hα.symm, cast_heq ..⟩).trans hi_d)
      rw [ite_eq_left hci, dite_eq_left hf1, dite_eq_left hf2]
      have hcb : cast hf1 bB = vB := GermKit.dyn_inj (((GermKit.D.mk.injEq ..).mpr ⟨hf1.symm, cast_heq ..⟩).trans hxB)
      have hca : cast hf2 bA = vA := GermKit.dyn_inj (((GermKit.D.mk.injEq ..).mpr ⟨hf2.symm, cast_heq ..⟩).trans hxA)
      rw [hcb, hca]
    exact hfn_eval hreqBk hreqAk hrf hαk hzBk hzAk hik hfBk hfAk hx'k hxk
  · rw [ite_eq_right hi]
    have hre2 : germ r.stage (fun k => fn (r k) (zvB (rzA k)) (zvA k)) =
        germ m2 (fun k => fn (r (tR k)) (zvB (rzA (tR k))) (zvA (tR k))) := by
      apply (germEquiv ℤ).injective
      rw [show germEquiv ℤ (germ r.stage _) = GermKit.g r.stage _ from (germEquiv ℤ).apply_symm_apply _,
        show germEquiv ℤ (germ m2 _) = GermKit.g m2 _ from (germEquiv ℤ).apply_symm_apply _]
      exact (GermKit.g_reidx tR (fun k => fn (r k) (zvB (rzA k)) (zvA k))).symm
    change std (0 : ℤ) = germ r.stage (fun k => fn (r k) (zvB (rzA k)) (zvA k))
    rw [hre2, ← germ_const m2 (0 : ℤ)]
    apply germ_eq.mpr
    have hne : ∀ᶠ k in base m2,
        (⟨αB (rB0 (rxB0 (tB k))), ivB0 (rxB0 (tB k))⟩ : GermKit.D.{0}) ≠
        ⟨αA (rA0 (rxA0 (tA k))), ivA0 (rxA0 (tA k))⟩ := by
      by_contra hc
      have heq := ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m2))).mp
        (Eventually.of_forall fun k => Classical.em
          ((⟨αB (rB0 (rxB0 (tB k))), ivB0 (rxB0 (tB k))⟩ : GermKit.D.{0}) =
            ⟨αA (rA0 (rxA0 (tA k))), ivA0 (rxA0 (tA k))⟩))).resolve_right hc
      exact hi (payload_inj ((hpiB0.trans (GermKit.pay_reidx (rxB0.comp tB) ivB0).symm).trans
        ((GermKit.geq.mpr heq).trans (hpiA0.trans (GermKit.pay_reidx (rxA0.comp tA) ivA0).symm).symm)))
    filter_upwards [hne, hzB_eq, hzA_eq, hreqB, hreqA, hα_m2] with k hnek hzBk hzAk hreqBk hreqAk hαk
    dsimp only [fn]
    rw [dite_eq_left hαk]
    have hfn_ne : ∀ {sB sA sB0 sA0 : Sample}
        {zB : Σ a : αB sB, fB sB a}
        {zA : Σ a : αA sA, fA sA a}
        {iB : αB sB0} {xB : fB sB0 iB}
        {iA : αA sA0} {xA : fA sA0 iA},
        sB = sB0 → sA = sA0 →
        (hα : αB sB = αA sA) →
        (⟨Σ a : αB sB, fB sB a, zB⟩ : GermKit.D.{0}) = ⟨Σ a : αB sB0, fB sB0 a, ⟨iB, xB⟩⟩ →
        (⟨Σ a : αA sA, fA sA a, zA⟩ : GermKit.D.{0}) = ⟨Σ a : αA sA0, fA sA0 a, ⟨iA, xA⟩⟩ →
        (⟨αB sB0, iB⟩ : GermKit.D.{0}) ≠ ⟨αA sA0, iA⟩ →
        cast hα zB.1 ≠ zA.1 := by
      rintro sB sA sB0 sA0 ⟨aB, bB⟩ ⟨aA, bA⟩ iB xB iA xA hB hA hα hzB hzA hne he
      subst hB; subst hA
      cases GermKit.dyn_inj hzB
      cases GermKit.dyn_inj hzA
      exact hne (((GermKit.D.mk.injEq ..).mpr ⟨hα.symm, cast_heq ..⟩).symm.trans (congrArg (GermKit.D.mk _) he))
    exact (ite_eq_right (hfn_ne hreqBk hreqAk hαk hzBk hzAk hnek)).symm

theorem comp_codiag {I : Obj.{0}} (hI : G.Small I) {A B : Wire G} (f : LArr A B) :
    f.comp (codiag I A) =
      (codiag I B).comp (tuple (fun i => f.comp (eval (fun _ : I => A) i))) := by
  refine Scale.MatZ.eq_of_entries fun y z => ?_
  obtain ⟨i, x, rfl⟩ := slot_cases hI (fun _ : I => A) (familyInternal_const I A) z
  rw [lhs_codiag_entry hI f y i x]
  have hblk := tupleInternal_block hI f
  have hz0 : codiag I B y (slot hI (fun _ : I => B) (familyInternal_const I B) i y) *
      tuple (fun i' => f.comp (eval (fun _ : I => A) i'))
        (slot hI (fun _ : I => B) (familyInternal_const I B) i y)
        (slot hI (fun _ : I => A) (familyInternal_const I A) i x) = f y x := by
    rw [codiag_copy hI, ite_eq_left rfl, one_mul,
      tuple_slot hI (familyInternal_const I B) hblk, block_entry_comp hI f i y i x, ite_eq_left rfl]
  rw [← hz0]
  exact (matZ_comp_entry_single (codiag I B) (tuple (fun i' => f.comp (eval (fun _ : I => A) i')))
    y (slot hI (fun _ : I => A) (familyInternal_const I A) i x)
    (slot hI (fun _ : I => B) (familyInternal_const I B) i y) fun z' hne => by
      obtain ⟨i', x', rfl⟩ := slot_cases hI (fun _ : I => B) (familyInternal_const I B) z'
      rw [codiag_copy hI, tuple_slot hI (familyInternal_const I B) hblk,
        block_entry_comp hI f i' x' i x]
      by_cases hi : i' = i
      · subst hi
        rw [ite_eq_right (fun hy => hne (by subst hy; rfl)), zero_mul]
      · rw [ite_eq_right hi, mul_zero]).symm

/-! ## 2. `Little.knobs` and `Little.sig` -/

/-- Little wire signature knobs (verbatim `Little.knobs`). -/
def knobs (G : Scale) : Knobs where
  Wire := Wire G
  Arr := LArr
  ar := G.Small
  wireSpace := wireSpace
  arrSpace := dynSpace
  wireLaw := wireLaw G
  arrLaw A B := ⟨fun f => ibox f.internal.choose⟩
  allWire := wireAllLegal G
  allArr A B := ⟨fun f I => by
    obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
    obtain ⟨jd, dv, hd⟩ := GermKit.g_surj GermKit.D.{0} (ibox f.internal.choose)
    let m := j.joint jd
    let r1 := Reidx.grow (Stage.le_joint_left j jd)
    let r2 := Reidx.grow (Stage.le_joint_right j jd)
    have hIm : I.obj.token = GermKit.g m (fun k => α (r1 k)) := hI.trans (GermKit.g_reidx r1 α).symm
    refine ⟨m, fun k => α (r1 k), fun k _ => dv (r2 k), hIm, fun i => ?_⟩
    let pi := GermKit.exists_pay ((tok_payload i).trans hIm)
    refine ⟨pi.choose, pi.choose_spec.choose, pi.choose_spec.choose_spec.symm, ?_⟩
    change ibox f.internal.choose = GermKit.g pi.choose.stage (fun k => dv (r2 (pi.choose k)))
    rw [← hd]
    exact (GermKit.g_reidx r2 dv).symm.trans (GermKit.g_reidx pi.choose (fun k => dv (r2 k))).symm⟩
  group _ _ := inferInstance
  prodCore := prod
  idCore := lid
  compCore g f := g.comp f
  pairCore f g := pair f g
  fstCore := fst
  sndCore := snd
  inlCore := inl
  inrCore := inr
  piCore W := pi W
  tupleCore f := tuple f
  evalCore W i := eval W i
  diagCore I A := diag I A
  singleCore W i := single W i
  subtotalCore A p := subtotal A p

instance instCoherentKnobs : (knobs G).Coherent where
  fst_inl A B := fst_pair (lid A) 0
  fst_inr A B := fst_pair 0 (lid B)
  snd_inl A B := snd_pair (lid A) 0
  snd_inr A B := snd_pair 0 (lid B)
  sum_id A B := sum_id A B
  fst_pair f g := fst_pair f g
  snd_pair f g := snd_pair f g
  eval_diag {I} hI A i := eval_diag hI.size A i
  subtotal_empty {I} hI A := subtotal_empty hI.size A
  codiag_single {I} hI A i := codiag_single hI.size A i
  comp_codiag {I} hI {A B} f := comp_codiag hI.size f

/-- Little HX signature (verbatim `Little.sig`). -/
def sig (G : Scale) : Sig G where
  toKnobs := knobs G
  coherent := instCoherentKnobs
  arity h := ⟨h⟩

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H04aLittleSig
-- ===== end Conjectures.Bsd.OraclePlateProof.H04aLittleSig =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H04bActZAndPlate =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `Plate`, `Plate.Strict`, and `Plate.Theorem`
(zero holes, zero weakened fields, zero p283/tainted imports).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{Little,Plate}.lean
-/

noncomputable section H04bActZAndPlate

namespace Conjectures.Bsd.OraclePlateProof.HX.Little

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open scoped Classical

/-- Realize a `Little.Wire D` as a power of `X : HObj C` along `h : D ≤ G`. -/
abbrev on {D G : Scale} {kx : Sig G} {C : HXSys G kx} (h : D ≤ G) (X : HObj C)
    (A : Wire D) : HObj C :=
  X.pow ⟨A.small.finite, Scale.mod_mono h A.small.card⟩

/-- Realize a `Little.Wire D` family + `Plate` structure (verbatim `HX.Plate`,
preserving all `Tight`, `length`, `browse`, `enum_all`, and `Legal` requirements). -/
structure Plate {D G : Scale} {kx : Sig G} {C : HXSys G kx} (h : D ≤ G) (X : HObj C) where
  run : ∀ {A B : Wire D}, LArr A B → HObj.HHom (on h X A) (on h X B)
  run_zero : ∀ {A B : Wire D}, run (0 : LArr A B) = 0
  run_id : ∀ {A : Wire D}, run (lid A) = HObj.HHom.id _
  run_comp : ∀ {A B F : Wire D} (g : LArr B F) (f : LArr A B),
    run (g.comp f) = (run g).comp (run f)
  run_add : ∀ {A B : Wire D} (f g : LArr A B),
    run (f + g) = run f + run g
  run_neg : ∀ {A B : Wire D} (f : LArr A B),
    run (-f) = -(run f)
  run_sub : ∀ {A B : Wire D} (f g : LArr A B),
    run (f - g) = run f - run g
  onProd : ∀ (A B : Wire D), HObj.HIso (on h X (prod A B)) (HObj.prod (on h X A) (on h X B))
  run_fst : ∀ {A B : Wire D} {s : Obs G} (x : (on h X (prod A B)).El s),
    run (fst A B) x = HObj.elFst ((onProd A B).hom x)
  run_snd : ∀ {A B : Wire D} {s : Obs G} (x : (on h X (prod A B)).El s),
    run (snd A B) x = HObj.elSnd ((onProd A B).hom x)
  onPi : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    (W : I → Wire D) (hW : FamilyInternal W),
    HObj.HIso (on h X (pi W)) (HObj.pi hIG (fun i => on h X (W i)))
  run_eval : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    (W : I → Wire D) (hW : FamilyInternal W) {s : Obs G}
    (x : (on h X (pi W)).El s) (i : I),
    run (eval W i) x = HObj.elEval hIG ((onPi hID hIG W hW).hom x) i

  subSpace : Space.{2}
  subLaw : ∀ A : Wire D, Law ((on h X A).HSub) subSpace
  natSpace : Space.{1}
  natLaw : Law (Hy ℕ) natSpace
  rSpace : Space.{1}
  rLaw : Law D.R rSpace

  Tight {A : Wire D} : (on h X A).HSub → Prop
  length {A : Wire D} : (on h X A).HSub → D.R

  tight_bot : ∀ (A : Wire D), Tight (A := A) ⊥
  tight_top : ∀ (A : Wire D), Tight (A := A) ⊤
  tight_inf : ∀ {A : Wire D} {U V : (on h X A).HSub}, Tight U → Tight V → Tight (U ⊓ V)
  tight_sup : ∀ {A : Wire D} {U V : (on h X A).HSub}, Tight U → Tight V → Tight (U ⊔ V)
  tight_image : ∀ {A B : Wire D} (f : LArr A B) {U}, Tight U → Tight ((run f).image U)
  tight_preimage : ∀ {A B : Wire D} (f : LArr A B) {V}, Tight V → Tight ((run f).preimage V)
  tight_pi : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    {W : I → Wire D} (hW : FamilyInternal W)
    {U : ∀ i, (on h X (W i)).HSub},
    (∀ i, Tight (U i)) →
    (∀ (P : Probe) (r : Arr P.obj I),
      @Plot P (fun p => (on h X (W (ieval r p))).HSub) subSpace (fun p => subLaw (W (ieval r p)))
        (fun p => U (ieval r p))) →
    Tight ((onPi hID hIG W hW).hom.preimage (HObj.piSub hIG U))

  plot_length : ∀ {P : Probe} {A : P → Wire D} {U : ∀ p, (on h X (A p)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun p => (on h X (A p)).HSub) subSpace (fun p => subLaw (A p)) U →
    (∀ p, Tight (U p)) →
    @Plot P (fun _ => D.R) rSpace (fun _ => rLaw) (fun p => length (U p))
  length_bot : ∀ (A : Wire D), @length A ⊥ = 0
  length_mono : ∀ {A : Wire D} {U V : (on h X A).HSub},
    Tight U → Tight V → U ≤ V → length U ≤ length V
  length_modular : ∀ {A : Wire D} {U V : (on h X A).HSub},
    Tight U → Tight V → length (U ⊓ V) + length (U ⊔ V) = length U + length V
  length_split : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : Tight U),
    length (U ⊓ (run f).ker) + length ((run f).image U) = length U

  browse : ℕ → ∀ (A : Wire D), Hy ℕ → (on h X A).HSub
  plot_browse : ∀ (n : ℕ) {P : Probe} {A : P → Wire D} {i : P → Hy ℕ},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun _ => Hy ℕ) natSpace (fun _ => natLaw) i →
    @Plot P (fun p => (on h X (A p)).HSub) subSpace (fun p => subLaw (A p))
      (fun p => browse n (A p) (i p))
  enum_all : ∀ {P : Probe} {A : P → Wire D}
    {U : ∀ p, (on h X (A p)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun p => (on h X (A p)).HSub) subSpace (fun p => subLaw (A p)) U →
    (∀ p, Tight (U p)) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Arr P.obj (fixed ℕ), ∀ p, browse n (A p) (ieval i p) = U p

namespace Plate

/-- Strict HX realization of a `Plate` (verbatim `HX.Plate.Strict`). -/
structure Strict {D G : Scale} {kx : Sig G} {C : HXSys G kx} {h : D ≤ G} {X : HObj C}
    (p : Conjectures.Bsd.OraclePlateProof.HX.Little.Plate h X) where
  K : HXSys D (Little.sig D)
  zoneSpace : Space.{2}
  zoneLaw : ∀ A : Wire D, Law (K.Zone A) zoneSpace
  pass : ∀ {A : Wire D}, (on h X A).HSub → K.Zone A
  plot_pass : ∀ {P : Probe} {A : P → Wire D} {U : ∀ q, (on h X (A q)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun q => (on h X (A q)).HSub) p.subSpace (fun q => p.subLaw (A q)) U →
    (∀ q, p.Tight (U q)) →
    @Plot P (fun q => K.Zone (A q)) zoneSpace (fun q => zoneLaw (A q)) (fun q => pass (U q))
  dim_pass : ∀ {A : Wire D} {U : (on h X A).HSub} (_t : p.Tight U),
    K.length (pass U) = p.length U
  pass_inf : ∀ {A : Wire D} {U V : (on h X A).HSub} (_t : p.Tight U) (_v : p.Tight V),
    pass (U ⊓ V) = K.zoneInf (pass U) (pass V)
  pass_image : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : p.Tight U),
    pass ((p.run f).image U) = K.imageZone (pass U) f
  onto : ∀ {P : Probe} {A : P → Wire D}
    {V : ∀ q, K.Zone (A q)},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun q => K.Zone (A q)) zoneSpace (fun q => zoneLaw (A q)) V →
    ∃ U : ∀ i, (on h X (A i)).HSub,
      @Plot P (fun i => (on h X (A i)).HSub) p.subSpace (fun i => p.subLaw (A i)) U ∧
      (∀ i, p.Tight (U i)) ∧ ∀ i, pass (U i) = V i

/-- Target theorem: every plate admits a strict HX realization (`Plate.Theorem`). -/
def Theorem : Prop :=
  ∀ {D G : Scale} {kx : Sig G} {C : HXSys G kx} {h : D ≤ G} {X : HObj C}
    (p : Conjectures.Bsd.OraclePlateProof.HX.Little.Plate h X), Nonempty p.Strict

end Plate

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H04bActZAndPlate
-- ===== end Conjectures.Bsd.OraclePlateProof.H04bActZAndPlate =====
