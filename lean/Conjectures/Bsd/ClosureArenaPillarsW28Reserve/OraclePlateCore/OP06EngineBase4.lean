import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP05EngineBase3

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP06EngineBase4

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.B04dIntLawsAndUnion`
- `Conjectures.Bsd.OraclePlateProof.H01MatZ`
- `Conjectures.Bsd.OraclePlateProof.H02MatZOps`
- `Conjectures.Bsd.OraclePlateProof.H03aWireAndSigma`
- `Conjectures.Bsd.OraclePlateProof.H03bLittleSig`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.B04dIntLawsAndUnion =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Scale.Integer` algebraic laws (`sum_zero`, `sum_congr`, `sum_eq_single`,
`sum_add`, `partSum`, `pos_sub_neg`), `Scale.Small` closure (`small_hFin`, `small_union`,
`small_of_card_le`), and `Harp.UnionObj.{left,right,cases,fork}` for standalone
`PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/RSum.lean
- OAI/NumberTheory/RankCircuits/Harp/Arity.lean
- OAI/NumberTheory/EllipticRank/HX/{Integer,Biprod}.lean
-/

noncomputable section B04dIntLawsAndUnion

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. `Scale.Integer` Sum & `pos_sub_neg` Laws -/

namespace Scale.Integer

private theorem eq_germ_of_g' {α : Type} {j : Stage} {av : Sample → α} {a : Hy α}
    (h : GermKit.g j av = germEquiv α a) : a = germ j av :=
  (germEquiv α).injective (h.symm.trans ((germEquiv α).apply_symm_apply _).symm)

theorem sum_congr {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {f g : I → G.Integer} (h : ∀ i, f i = g i) :
    sum hI f = sum hI g := by
  have he : f = g := funext h
  rw [he]

theorem sum_zero {G : Scale} {I : Obj.{0}} (hI : G.Small I) :
    sum hI (fun _ : I => (0 : G.Integer)) = 0 := by
  apply Subtype.ext
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let g0 : Arr I (fixed ℤ) := fromPayload (Arr I (fixed ℤ))
    (GermKit.pay j (fun k (_ : α k) => (0 : ℤ)))
    ((GermKit.tok_pay j _).trans hF.symm)
  have hg0 : ∀ i : I, ((0 : G.Integer) : Hy ℤ) = ieval g0 i := fun i => by
    let pi := GermKit.exists_pay ((tok_payload i).trans hIt)
    let idj : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    have hev := germ_eq_of_pay_fixed (ieval_spec g0 i hIt (fixed_token ℤ j)
      (rf := idj) (payload_fromPayload _ _) (rx := pi.choose) pi.choose_spec.choose_spec.symm)
    rw [hev]; exact (germ_const pi.choose.stage (0 : ℤ)).symm
  rw [sum_eq_hsumArrInt hI g0 hg0]
  let idr : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have hp' : payload g0 = GermKit.pay idr.stage (fun k (_ : α (idr k)) => (0 : ℤ)) :=
    payload_fromPayload _ _
  rw [hsumArrInt_spec g0 hIt hp']
  change germ idr.stage _ = std (0 : ℤ)
  rw [← germ_const idr.stage (0 : ℤ)]
  exact germ_eq.mpr (Eventually.of_forall fun k => by dsimp only; split <;> simp)

theorem sum_add_arr {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {f g : I → G.Integer}
    (af ag : Arr I (fixed ℤ))
    (hf : ∀ i : I, (f i).1 = ieval af i)
    (hg : ∀ i : I, (g i).1 = ieval ag i) :
    sum hI (fun i => f i + g i) = sum hI f + sum hI g := by
  apply Subtype.ext
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let pf := GermKit.exists_pay ((tok_payload af).trans hF)
  let rf := pf.choose; let fv := pf.choose_spec.choose
  have hpf : payload af = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let pg := GermKit.exists_pay ((tok_payload ag).trans (hF.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose; let gv := pg.choose_spec.choose
  have hpg : payload ag = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
  have hFg : (Arr I (fixed ℤ)).token = GermKit.g rg.stage (fun k => α (rf (rg k)) → ℤ) := by
    rw [GermKit.g_reidx rg (fun k => α (rf k) → ℤ),
      GermKit.g_reidx rf (fun k => α k → ℤ), hF]
  let aadd : Arr I (fixed ℤ) := fromPayload (Arr I (fixed ℤ))
    (GermKit.pay rg.stage (fun k x => fv (rg k) x + gv k x))
    ((GermKit.tok_pay _ _).trans hFg.symm)
  have hadd : ∀ i : I, ((f i + g i).1 : Hy ℤ) = ieval aadd i := fun i => by
    let pi := GermKit.exists_pay ((tok_payload i).trans
      (hIt.trans ((GermKit.g_reidx rf α).symm.trans (GermKit.g_reidx rg _).symm)))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    let idrg : Reidx rg.stage := ⟨rg.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    have hIg : I.token = GermKit.g rg.stage (fun k => α (rf (rg k))) :=
      hIt.trans ((GermKit.g_reidx rf α).symm.trans (GermKit.g_reidx rg _).symm)
    have h1 := germ_eq_of_pay_fixed (ieval_spec af i hIg (fixed_token ℤ rg.stage)
      (rf := idrg) (hpf.trans (GermKit.pay_reidx rg fv).symm) (rx := ri) hpi)
    have h2 := germ_eq_of_pay_fixed (ieval_spec ag i hIg (fixed_token ℤ rg.stage)
      (rf := idrg) hpg (rx := ri) hpi)
    have h3 := germ_eq_of_pay_fixed (ieval_spec aadd i hIg (fixed_token ℤ rg.stage)
      (rf := idrg) (payload_fromPayload _ _) (rx := ri) hpi)
    change (f i).1 + (g i).1 = ieval aadd i
    rw [hf i, hg i, h1, h2, h3]
    exact hyMap₂_germ (· + ·) ri.stage (fun k => fv (rg (ri k)) (iv k)) (fun k => gv (ri k) (iv k))
  change (sum hI (fun i => f i + g i)).1 = (sum hI f).1 + (sum hI g).1
  rw [sum_eq_hsumArrInt hI aadd hadd, sum_eq_hsumArrInt hI af hf, sum_eq_hsumArrInt hI ag hg]
  have h1 := hsumArrInt_spec aadd hIt (rf := rf.comp rg) (payload_fromPayload _ _)
  have h2 := hsumArrInt_spec af hIt (rf := rf.comp rg) (hpf.trans (GermKit.pay_reidx rg fv).symm)
  have h3 := hsumArrInt_spec ag hIt (rf := rf.comp rg) hpg
  rw [h1, h2, h3]
  change _ = hyMap₂ (· + ·) _ _
  rw [hyMap₂_germ (· + ·) (rf.comp rg).stage]
  apply germ_eq.mpr
  refine Eventually.of_forall fun k => ?_
  dsimp only
  by_cases hfin : Finite (α ((rf.comp rg).run k))
  · rw [dite_eq_left hfin, dite_eq_left hfin, dite_eq_left hfin]
    exact Finset.sum_add_distrib
  · rw [dite_eq_right hfin, dite_eq_right hfin, dite_eq_right hfin, add_zero]

theorem pos_neg_sub_pos {G : Scale} (a : G.Integer) :
    hnatToReal (pos a) - hnatToReal (pos (-a)) = real a := by
  rw [pos_real, pos_real, real_neg]
  rcases le_or_gt 0 (real a) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]

end Scale.Integer

/-! ## 2. `Scale.Small` Closure & `Harp.UnionObj` Constructors -/

namespace Scale

theorem small_hFin {G : Scale} {n : Hy ℕ} (hn : G.Mod (hnatToReal n)) : G.Small (HFin n) := by
  obtain ⟨j, nv, hnv⟩ := GermKit.g_surj ℕ (germEquiv ℕ n)
  have htok : (HFin n).token = GermKit.g j (fun k => Fin (nv k)) := by
    rw [HFin, Obj.token_ofToken, ← hnv]; rfl
  refine ⟨?_, ?_⟩
  · have h1 : GermKit.G.map Finite (HFin n).token = GermKit.g j (fun k => Finite (Fin (nv k))) := by
      rw [htok]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
      (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    have heq : GermKit.g j (fun k => Finite (Fin (nv k))) = GermKit.g j (fun _ => True) :=
      GermKit.geq.mpr (Eventually.of_forall fun k => propext ⟨fun _ => trivial, fun _ => inferInstance⟩)
    exact congrArg Subtype.val (h1.trans (heq.trans hc.symm))
  · have hcard : hcard (HFin n) = n := by
      apply (germEquiv ℕ).injective
      rw [hcard, (germEquiv ℕ).apply_symm_apply, htok, ← hnv]
      change GermKit.g j (fun k => Nat.card (Fin (nv k))) = GermKit.g j nv
      exact GermKit.geq.mpr (Eventually.of_forall fun k => Nat.card_fin (nv k))
    rwa [hcard]

theorem small_union {G : Scale} {I J : Obj.{0}} (hI : G.Small I) (hJ : G.Small J) :
    G.Small (UnionObj I J) := by
  obtain ⟨j, α, β, hα, hβ⟩ := GermKit.pair_surj I.token J.token
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  have hfA : ∀ᶠ k in base j, Finite (α k) := by
    have h1 : GermKit.g j (fun k => Finite (α k)) = GermKit.g j (fun _ => True) := by
      apply Subtype.ext
      have he : GermKit.G.map Finite I.token = GermKit.g j (fun k => Finite (α k)) := by
        rw [← hα]; rfl
      have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
        (GermKit.g_reidx (Reidx.grow (by
          exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
            Eventually.of_forall fun w => by
              change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
                Sample.mk (Plane.trim Plane.Stage.first w.head) 0
              rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
      exact (congrArg Subtype.val he).symm.trans (hI.finite.trans (congrArg Subtype.val hc))
    exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk
  have hfB : ∀ᶠ k in base j, Finite (β k) := by
    have h1 : GermKit.g j (fun k => Finite (β k)) = GermKit.g j (fun _ => True) := by
      apply Subtype.ext
      have he : GermKit.G.map Finite J.token = GermKit.g j (fun k => Finite (β k)) := by
        rw [← hβ]; rfl
      have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
        (GermKit.g_reidx (Reidx.grow (by
          exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
            Eventually.of_forall fun w => by
              change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
                Sample.mk (Plane.trim Plane.Stage.first w.head) 0
              rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
      exact (congrArg Subtype.val he).symm.trans (hJ.finite.trans (congrArg Subtype.val hc))
    exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk
  refine ⟨?_, ?_⟩
  · have h1 : GermKit.G.map Finite (UnionObj I J).token =
        GermKit.g j (fun k => Finite (α k ⊕ β k)) := by rw [htok]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
      (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    have heq : GermKit.g j (fun k => Finite (α k ⊕ β k)) = GermKit.g j (fun _ => True) :=
      GermKit.geq.mpr ((hfA.and hfB).mono fun k ⟨ha, hb⟩ => by
        letI := ha; letI := hb
        exact propext ⟨fun _ => trivial, fun _ => inferInstance⟩)
    exact congrArg Subtype.val (h1.trans (heq.trans hc.symm))
  · have hc_eq : hnatToReal (hcard (UnionObj I J)) =
        hnatToReal (hcard I) + hnatToReal (hcard J) := by
      have cU : hcard (UnionObj I J) = germ j (fun k => Nat.card (α k ⊕ β k)) := by
        apply (germEquiv ℕ).injective
        rw [hcard, (germEquiv ℕ).apply_symm_apply, htok,
          show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _]; rfl
      have cI : hcard I = germ j (fun k => Nat.card (α k)) := by
        apply (germEquiv ℕ).injective
        rw [hcard, (germEquiv ℕ).apply_symm_apply, ← hα,
          show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _]; rfl
      have cJ : hcard J = germ j (fun k => Nat.card (β k)) := by
        apply (germEquiv ℕ).injective
        rw [hcard, (germEquiv ℕ).apply_symm_apply, ← hβ,
          show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _]; rfl
      rw [cU, cI, cJ]
      change hyMap (fun k : ℕ => (k : ℝ)) _ =
        hyMap₂ (· + ·) (hyMap (fun k : ℕ => (k : ℝ)) _) (hyMap (fun k : ℕ => (k : ℝ)) _)
      rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
      exact germ_eq.mpr ((hfA.and hfB).mono fun k ⟨ha, hb⟩ => by
        let := ha; let := hb
        dsimp only; exact_mod_cast Nat.card_sum)
    rw [hc_eq]; exact G.mod_add hI.card hJ.card

end Scale

end Conjectures.Bsd.OraclePlateProof.Bridge

end B04dIntLawsAndUnion
-- ===== end Conjectures.Bsd.OraclePlateProof.B04dIntLawsAndUnion =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H01MatZ =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `Scale.MatZ` (moderate integer matrices with exact `comp`,
`pick`, `transpose`, `id` and `AddCommGroup`) plus `Harp.UnionObj` constructors
(`left`, `right`, `cases`, `fork`) for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{MatrixZ,Biprod,LittleIndex,LittleOps,LittleSig}.lean
- OAI/NumberTheory/RankCircuits/Harp/Arity.lean
-/

noncomputable section H01MatZ

namespace Conjectures.Bsd.OraclePlateProof.Bridge

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. `Harp.UnionObj` Constructors (`left`, `right`, `cases`, `fork`) -/

namespace UnionObj

def left {I J : Obj.{0}} (i : I) : UnionObj I J := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  let pi := GermKit.exists_pay ((tok_payload i).trans hα.symm)
  exact fromPayload (UnionObj I J) (GermKit.pay pi.choose.stage (fun k => Sum.inl (pi.choose_spec.choose k)))
    ((GermKit.tok_pay _ _).trans (by
      rw [GermKit.g_reidx pi.choose (fun k => α k ⊕ β k), htok]))

def right {I J : Obj.{0}} (j0 : J) : UnionObj I J := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  let pj := GermKit.exists_pay ((tok_payload j0).trans hβ.symm)
  exact fromPayload (UnionObj I J) (GermKit.pay pj.choose.stage (fun k => Sum.inr (pj.choose_spec.choose k)))
    ((GermKit.tok_pay _ _).trans (by
      rw [GermKit.g_reidx pj.choose (fun k => α k ⊕ β k), htok]))

theorem cases {I J : Obj.{0}} (z : UnionObj I J) :
    (∃ i : I, z = left i) ∨ (∃ j0 : J, z = right j0) := by
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  have htok : (UnionObj I J).token = GermKit.g j (fun k => α k ⊕ β k) := by
    rw [UnionObj, Obj.token_ofToken, ← hα, ← hβ]; rfl
  let pz := GermKit.exists_pay ((tok_payload z).trans htok)
  let rz := pz.choose; let zv := pz.choose_spec.choose
  have hzp : payload z = GermKit.pay rz.stage zv := pz.choose_spec.choose_spec.symm
  by_cases hl : ∀ᶠ k in base rz.stage, (zv k).isLeft = true
  · have hl' : ∀ᶠ k in base rz.stage, ∃ a : α (rz k), zv k = Sum.inl a :=
      hl.mono fun k hk => by
        cases h : zv k with
        | inl a => exact ⟨a, rfl⟩
        | inr _ => simp [h] at hk
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hl'
    let av : ∀ k, α (rz (rr k)) := fun k => (hrr k).choose
    let i : I := fromPayload I (GermKit.pay rr.stage av)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => α (rz (rr k))) = I.token
        rw [GermKit.g_reidx rr (fun k => α (rz k)), GermKit.g_reidx rz α, hα]))
    refine Or.inl ⟨i, ?_⟩
    apply payload_inj
    let pi := GermKit.exists_pay ((tok_payload i).trans hα.symm)
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hip : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have hli : payload (left (J := J) i) =
        GermKit.pay ri.stage (fun k => (Sum.inl (iv k) : α (ri k) ⊕ β (ri k))) := payload_fromPayload _ _
    let m := rr.stage.joint ri.stage
    let q0 := Reidx.grow (Stage.le_joint_left rr.stage ri.stage)
    let q1 := Reidx.grow (Stage.le_joint_right rr.stage ri.stage)
    have hpe : GermKit.pay m (fun k => av (q0 k)) = GermKit.pay m (fun k => iv (q1 k)) :=
      (GermKit.pay_reidx q0 av).trans ((payload_fromPayload _ _).symm.trans (hip.trans (GermKit.pay_reidx q1 iv).symm))
    have hα_eq : (fun k => α (rz (rr (q0 k)))) =ᶠ[base m] (fun k => α (ri (q1 k))) := by
      apply GermKit.geq.mp
      exact (GermKit.g_reidx q0 (fun k => α (rz (rr k)))).trans
        ((GermKit.g_reidx rr (fun k => α (rz k))).trans
          ((GermKit.g_reidx rz α).trans
            ((GermKit.g_reidx ri α).symm.trans
              (GermKit.g_reidx q1 (fun k => α (ri k))).symm)))
    have hβ_eq : (fun k => β (rz (rr (q0 k)))) =ᶠ[base m] (fun k => β (ri (q1 k))) := by
      apply GermKit.geq.mp
      exact (GermKit.g_reidx q0 (fun k => β (rz (rr k)))).trans
        ((GermKit.g_reidx rr (fun k => β (rz k))).trans
          ((GermKit.g_reidx rz β).trans
            ((GermKit.g_reidx ri β).symm.trans
              (GermKit.g_reidx q1 (fun k => β (ri k))).symm)))
    rw [hzp, hli]
    have hz_r : GermKit.pay rz.stage zv = GermKit.pay m (fun k => zv (rr (q0 k))) :=
      (GermKit.pay_reidx (rr.comp q0) zv).symm
    have hl_r : GermKit.pay ri.stage (fun k => (Sum.inl (iv k) : α (ri k) ⊕ β (ri k))) =
        GermKit.pay m (fun k => (Sum.inl (iv (q1 k)) : α (ri (q1 k)) ⊕ β (ri (q1 k)))) :=
      (GermKit.pay_reidx q1 (fun k => (Sum.inl (iv k) : α (ri k) ⊕ β (ri k)))).symm
    rw [hz_r, hl_r]
    apply GermKit.geq.mpr
    filter_upwards [hα_eq, hβ_eq, GermKit.geq.mp hpe] with k hαk hβk hpk
    have hsum : ∀ {A1 B1 A2 B2 : Type} {a1 : A1} {a2 : A2},
        A1 = A2 → B1 = B2 →
        (⟨A1, a1⟩ : GermKit.D.{0}) = ⟨A2, a2⟩ →
        (⟨A1 ⊕ B1, Sum.inl a1⟩ : GermKit.D.{0}) = ⟨A2 ⊕ B2, Sum.inl a2⟩ := by
      rintro A1 B1 A2 B2 a1 a2 rfl rfl hd; rw [GermKit.dyn_inj hd]
    have hz_eq : zv (rr (q0 k)) = Sum.inl (av (q0 k)) := (hrr (q0 k)).choose_spec
    rw [hz_eq]
    exact hsum hαk hβk hpk
  · have hr : ∀ᶠ k in base rz.stage, (zv k).isLeft ≠ true :=
      ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rz.stage))).mp
        (Eventually.of_forall fun k => Classical.em ((zv k).isLeft = true))).resolve_left hl
    have hr' : ∀ᶠ k in base rz.stage, ∃ b : β (rz k), zv k = Sum.inr b :=
      hr.mono fun k hk => by
        cases h : zv k with
        | inl _ => simp [h] at hk
        | inr b => exact ⟨b, rfl⟩
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hr'
    let bv : ∀ k, β (rz (rr k)) := fun k => (hrr k).choose
    let j0 : J := fromPayload J (GermKit.pay rr.stage bv)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => β (rz (rr k))) = J.token
        rw [GermKit.g_reidx rr (fun k => β (rz k)), GermKit.g_reidx rz β, hβ]))
    refine Or.inr ⟨j0, ?_⟩
    apply payload_inj
    let pj := GermKit.exists_pay ((tok_payload j0).trans hβ.symm)
    let rj := pj.choose; let jv := pj.choose_spec.choose
    have hjp : payload j0 = GermKit.pay rj.stage jv := pj.choose_spec.choose_spec.symm
    have hri : payload (right (I := I) j0) =
        GermKit.pay rj.stage (fun k => (Sum.inr (jv k) : α (rj k) ⊕ β (rj k))) := payload_fromPayload _ _
    let m := rr.stage.joint rj.stage
    let q0 := Reidx.grow (Stage.le_joint_left rr.stage rj.stage)
    let q1 := Reidx.grow (Stage.le_joint_right rr.stage rj.stage)
    have hpe : GermKit.pay m (fun k => bv (q0 k)) = GermKit.pay m (fun k => jv (q1 k)) :=
      (GermKit.pay_reidx q0 bv).trans ((payload_fromPayload _ _).symm.trans (hjp.trans (GermKit.pay_reidx q1 jv).symm))
    have hα_eq : (fun k => α (rz (rr (q0 k)))) =ᶠ[base m] (fun k => α (rj (q1 k))) := by
      apply GermKit.geq.mp
      exact (GermKit.g_reidx q0 (fun k => α (rz (rr k)))).trans
        ((GermKit.g_reidx rr (fun k => α (rz k))).trans
          ((GermKit.g_reidx rz α).trans
            ((GermKit.g_reidx rj α).symm.trans
              (GermKit.g_reidx q1 (fun k => α (rj k))).symm)))
    have hβ_eq : (fun k => β (rz (rr (q0 k)))) =ᶠ[base m] (fun k => β (rj (q1 k))) := by
      apply GermKit.geq.mp
      exact (GermKit.g_reidx q0 (fun k => β (rz (rr k)))).trans
        ((GermKit.g_reidx rr (fun k => β (rz k))).trans
          ((GermKit.g_reidx rz β).trans
            ((GermKit.g_reidx rj β).symm.trans
              (GermKit.g_reidx q1 (fun k => β (rj k))).symm)))
    rw [hzp, hri]
    have hz_r : GermKit.pay rz.stage zv = GermKit.pay m (fun k => zv (rr (q0 k))) :=
      (GermKit.pay_reidx (rr.comp q0) zv).symm
    have hr_r : GermKit.pay rj.stage (fun k => (Sum.inr (jv k) : α (rj k) ⊕ β (rj k))) =
        GermKit.pay m (fun k => (Sum.inr (jv (q1 k)) : α (rj (q1 k)) ⊕ β (rj (q1 k)))) :=
      (GermKit.pay_reidx q1 (fun k => (Sum.inr (jv k) : α (rj k) ⊕ β (rj k)))).symm
    rw [hz_r, hr_r]
    apply GermKit.geq.mpr
    filter_upwards [hα_eq, hβ_eq, GermKit.geq.mp hpe] with k hαk hβk hpk
    have hsum : ∀ {A1 B1 A2 B2 : Type} {b1 : B1} {b2 : B2},
        A1 = A2 → B1 = B2 →
        (⟨B1, b1⟩ : GermKit.D.{0}) = ⟨B2, b2⟩ →
        (⟨A1 ⊕ B1, Sum.inr b1⟩ : GermKit.D.{0}) = ⟨A2 ⊕ B2, Sum.inr b2⟩ := by
      rintro A1 B1 A2 B2 b1 b2 rfl rfl hd; rw [GermKit.dyn_inj hd]
    have hz_eq : zv (rr (q0 k)) = Sum.inr (bv (q0 k)) := (hrr (q0 k)).choose_spec
    rw [hz_eq]
    exact hsum hαk hβk hpk

end UnionObj

/-! ## 2. `Scale.MatZ` (Verbatim Moderate Integer Matrices) -/

namespace Scale

structure MatZ (G : Scale) (I J : Obj.{0}) (hI : G.Small I) (hJ : G.Small J) where
  entry : I → J → G.Integer
  internal : ∃ arr : Arr I (Arr J (fixed ℤ)), ∀ i j, (entry i j).1 = ieval (ieval arr i) j

namespace MatZ

variable {G : Scale} {I J K : Obj.{0}} {hI : G.Small I} {hJ : G.Small J} {hK : G.Small K}

instance : CoeFun (G.MatZ I J hI hJ) (fun _ => I → J → G.Integer) := ⟨entry⟩

theorem eq_of_entries {A B : G.MatZ I J hI hJ} (h : ∀ i j, A i j = B i j) : A = B := by
  cases A with | mk e1 i1 =>
  cases B with | mk e2 i2 =>
  have he : e1 = e2 := funext fun i => funext fun j => h i j
  subst he; rfl

end MatZ
end Scale

end Conjectures.Bsd.OraclePlateProof.Bridge

end H01MatZ
-- ===== end Conjectures.Bsd.OraclePlateProof.H01MatZ =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H02MatZOps =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Scale.Integer.sum_eq_single`, `UnionObj.fork`, and verbatim `Scale.MatZ`
operations (`Zero`, `Add`, `Neg`, `Sub`, `AddCommGroup`, `comp`, `pick`, `transpose`,
`id`, `pick_comp_entry`, `comp_pick_transpose_entry`).

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{MatrixZ,Biprod}.lean
- OAI/NumberTheory/RankCircuits/NSA/RSum.lean
-/

noncomputable section H02MatZOps

namespace Conjectures.Bsd.OraclePlateProof.Bridge

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. Internal 2-argument integer arrow helper -/

private theorem arr₂_token {I J : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hI : I.token = GermKit.g j α) (hJ : J.token = GermKit.g j β) :
    (Arr I (Arr J (fixed ℤ))).token = GermKit.g j (fun k => α k → β k → ℤ) := by
  rw [Arr, Arr, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hI, hJ, fixed_token ℤ j]
  rfl

private def mkArr₂ {I J : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hI : I.token = GermKit.g j α) (hJ : J.token = GermKit.g j β)
    (fv : ∀ k, α k → β k → ℤ) : Arr I (Arr J (fixed ℤ)) :=
  fromPayload (Arr I (Arr J (fixed ℤ))) (GermKit.pay j fv)
    ((GermKit.tok_pay j fv).trans (arr₂_token hI hJ).symm)

private theorem ieval_mkArr₂ {I J : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hI : I.token = GermKit.g j α) (hJ : J.token = GermKit.g j β)
    (fv : ∀ k, α k → β k → ℤ) (i : I) (x : J) :
    ∃ (r : Reidx j) (iv : ∀ k, α (r k)) (xv : ∀ k, β (r k)),
      payload i = GermKit.pay r.stage iv ∧
      payload x = GermKit.pay r.stage xv ∧
      ieval (ieval (mkArr₂ hI hJ fv) i) x = germ r.stage (fun k => fv (r k) (iv k) (xv k)) := by
  let pi := GermKit.exists_pay ((tok_payload i).trans hI)
  let ri := pi.choose; let iv0 := pi.choose_spec.choose
  have hpi : payload i = GermKit.pay ri.stage iv0 := pi.choose_spec.choose_spec.symm
  let px := GermKit.exists_pay ((tok_payload x).trans (hJ.trans (GermKit.g_reidx ri β).symm))
  let rx := px.choose; let xv := px.choose_spec.choose
  have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  let r : Reidx j := ri.comp rx
  let iv : ∀ k, α (r k) := fun k => iv0 (rx k)
  have hpi_r : payload i = GermKit.pay r.stage iv := hpi.trans (GermKit.pay_reidx rx iv0).symm
  let idj : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have hAJ : (Arr J (fixed ℤ)).token = GermKit.g j (fun k => β k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hJ, fixed_token ℤ j]; rfl
  have h1 : payload (ieval (mkArr₂ hI hJ fv) i) =
      GermKit.pay r.stage (fun k => fv (r k) (iv k)) :=
    ieval_spec (mkArr₂ hI hJ fv) i hI hAJ (rf := idj) (payload_fromPayload _ _)
      (rx := r) hpi_r
  have hIr : J.token = GermKit.g r.stage (fun k => β (r k)) :=
    hJ.trans (GermKit.g_reidx r β).symm
  let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have h2 : payload (ieval (ieval (mkArr₂ hI hJ fv) i) x) =
      GermKit.pay r.stage (fun k => fv (r k) (iv k) (xv k)) :=
    ieval_spec (ieval (mkArr₂ hI hJ fv) i) x hIr (fixed_token ℤ r.stage)
      (rf := idr) h1 (rx := idr) hpx
  exact ⟨r, iv, xv, hpi_r, hpx, germ_eq_of_pay_fixed h2⟩

private theorem extract_arr₂ {I J : Obj.{0}} (arr : Arr I (Arr J (fixed ℤ)))
    {j : Stage} {α β : Sample → Type}
    (hI : I.token = GermKit.g j α) (hJ : J.token = GermKit.g j β) :
    ∃ (r : Reidx j) (fv : ∀ k, α (r k) → β (r k) → ℤ),
      payload arr = GermKit.pay r.stage fv := by
  let pf := GermKit.exists_pay ((tok_payload arr).trans (arr₂_token hI hJ))
  exact ⟨pf.choose, pf.choose_spec.choose, pf.choose_spec.choose_spec.symm⟩

private theorem ieval_arr₂_spec {I J : Obj.{0}} (arr : Arr I (Arr J (fixed ℤ)))
    {j : Stage} {α β : Sample → Type}
    (hI : I.token = GermKit.g j α) (hJ : J.token = GermKit.g j β)
    {rf : Reidx j} {fv : ∀ k, α (rf k) → β (rf k) → ℤ}
    (hf : payload arr = GermKit.pay rf.stage fv)
    {r : Reidx rf.stage} {iv : ∀ k, α (rf (r k))} {xv : ∀ k, β (rf (r k))}
    (i : I) (x : J)
    (hi : payload i = GermKit.pay r.stage iv)
    (hx : payload x = GermKit.pay r.stage xv) :
    ieval (ieval arr i) x = germ r.stage (fun k => fv (r k) (iv k) (xv k)) := by
  have hAJ : (Arr J (fixed ℤ)).token = GermKit.g j (fun k => β k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hJ, fixed_token ℤ j]; rfl
  have h1 : payload (ieval arr i) = GermKit.pay r.stage (fun k => fv (r k) (iv k)) :=
    ieval_spec arr i hI hAJ hf hi
  have hJr : J.token = GermKit.g r.stage (fun k => β (rf (r k))) :=
    hJ.trans ((GermKit.g_reidx rf β).symm.trans (GermKit.g_reidx r (fun k => β (rf k))).symm)
  let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have h2 : payload (ieval (ieval arr i) x) =
      GermKit.pay r.stage (fun k => fv (r k) (iv k) (xv k)) :=
    ieval_spec (ieval arr i) x hJr (fixed_token ℤ r.stage) (rf := idr) h1 (rx := idr) hx
  exact germ_eq_of_pay_fixed h2

private theorem finite_ev_of_small {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {j : Stage} {α : Sample → Type} (hIt : I.token = GermKit.g j α) :
    ∀ᶠ k in base j, Finite (α k) := by
  have h1 : GermKit.g j (fun k => Finite (α k)) = GermKit.g j (fun _ => True) := by
    apply Subtype.ext
    have he : GermKit.G.map Finite I.token = GermKit.g j (fun k => Finite (α k)) := by
      rw [hIt]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
      (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    exact (congrArg Subtype.val he).symm.trans (hI.finite.trans (congrArg Subtype.val hc))
  exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk

/-! ## 2. `Scale.Integer.sum_eq_single` -/

namespace Scale.Integer

theorem sum_eq_single {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {f : I → G.Integer} (i0 : I) (h0 : ∀ j, j ≠ i0 → f j = 0)
    (af : Arr I (fixed ℤ)) (hf : ∀ i : I, (f i).1 = ieval af i) :
    sum hI f = f i0 := by
  apply Subtype.ext
  rw [sum_eq_hsumArrInt hI af hf, hf i0]
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let pf := GermKit.exists_pay ((tok_payload af).trans hF)
  let rf := pf.choose; let fv := pf.choose_spec.choose
  have hpf : payload af = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let pi0 := GermKit.exists_pay ((tok_payload i0).trans (hIt.trans (GermKit.g_reidx rf α).symm))
  let r0 := pi0.choose; let v0 := pi0.choose_spec.choose
  have hp0 : payload i0 = GermKit.pay r0.stage v0 := pi0.choose_spec.choose_spec.symm
  let r : Reidx j := rf.comp r0
  have hpf_r : payload af = GermKit.pay r.stage (fun k => fv (r0 k)) :=
    hpf.trans (GermKit.pay_reidx r0 fv).symm
  have hs := hsumArrInt_spec af hIt (rf := r) hpf_r
  have hev0 : ieval af i0 = germ r.stage (fun k => fv (r0 k) (v0 k)) :=
    germ_eq_of_pay_fixed (ieval_spec af i0
      (hIt.trans (GermKit.g_reidx rf α).symm) (fixed_token ℤ rf.stage)
      (rf := ⟨rf.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
      hpf (rx := r0) hp0)
  rw [hs, hev0]
  have hfin_j := finite_ev_of_small hI hIt
  have hfin_r : ∀ᶠ k in base r.stage, Finite (α (r k)) := by
    change ∀ᶠ w in full, Finite (α (trim j w)) at hfin_j
    change ∀ᶠ w in full, Finite (α (r (trim r.stage w)))
    filter_upwards [hfin_j, r.eqv] with w hw ew
    rw [show r (trim r.stage w) = trim j w from ew]; exact hw
  have hoff : ∀ᶠ k in base r.stage, ∀ b : α (r k), b ≠ v0 k → fv (r0 k) b = 0 := by
    by_contra hne
    have hex : ∀ᶠ k in base r.stage, ∃ b : α (r k), b ≠ v0 k ∧ fv (r0 k) b ≠ 0 :=
      (((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim r.stage))).mp
        (Eventually.of_forall fun k => Classical.em (∀ b : α (r k), b ≠ v0 k → fv (r0 k) b = 0))).resolve_left hne).mono
        fun k hk => by push Not at hk; exact hk
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hex
    let bv : ∀ k, α (r (rr k)) := fun k => (hrr k).choose
    let b0 : I := fromPayload I (GermKit.pay rr.stage bv)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => α (r (rr k))) = I.token
        rw [GermKit.g_reidx rr (fun k => α (r k)), GermKit.g_reidx r α, hIt]))
    have hneq : b0 ≠ i0 := by
      intro heq
      have hpe : GermKit.pay rr.stage bv = GermKit.pay rr.stage (fun k => v0 (rr k)) :=
        (payload_fromPayload _ _).symm.trans ((congrArg payload heq).trans (hp0.trans (GermKit.pay_reidx rr v0).symm))
      obtain ⟨k, hk⟩ := (GermKit.geq.mp hpe).exists
      exact (hrr k).choose_spec.1 (GermKit.dyn_inj hk)
    have hfb : ieval af b0 = germ rr.stage (fun k => fv (r0 (rr k)) (bv k)) :=
      germ_eq_of_pay_fixed (ieval_spec af b0
        (hIt.trans (GermKit.g_reidx r α).symm) (fixed_token ℤ r.stage)
        (rf := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        hpf_r (rx := rr) (payload_fromPayload _ _))
    have hfz : ieval af b0 = 0 := by rw [← hf b0, h0 b0 hneq]; rfl
    rw [hfz] at hfb
    have h0eq : germ rr.stage (fun k => fv (r0 (rr k)) (bv k)) = germ rr.stage (fun _ => (0 : ℤ)) :=
      hfb.symm.trans (germ_const rr.stage (0 : ℤ)).symm
    obtain ⟨k, hk⟩ := (germ_eq.mp h0eq).exists
    exact (hrr k).choose_spec.2 hk
  apply germ_eq.mpr
  filter_upwards [hfin_r, hoff] with k hfk hok
  rw [dite_eq_left hfk]
  letI := Fintype.ofFinite (α (r k))
  exact Finset.sum_eq_single (v0 k) (fun b _ hb => hok b hb) (fun hc => (hc (@Finset.mem_univ _ (@Fintype.ofFinite _ hfk) _)).elim)

end Scale.Integer

/-! ## 3. `UnionObj.fork` -/

namespace UnionObj

def fork {I J : Obj.{0}} {α : Type*} (l : I → α) (r : J → α) (z : UnionObj I J) : α :=
  if h : ∃ i : I, z = left i then l h.choose
  else r (show ∃ j : J, z = right j from (cases z).resolve_left h).choose

private theorem left_inj {I J : Obj.{0}} : Function.Injective (@left I J) := by
  intro i1 i2 he
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  let p1 := GermKit.exists_pay ((tok_payload i1).trans hα.symm)
  let p2 := GermKit.exists_pay ((tok_payload i2).trans hα.symm)
  let m := p1.choose.stage.joint p2.choose.stage
  let q1 := Reidx.grow (Stage.le_joint_left p1.choose.stage p2.choose.stage)
  let q2 := Reidx.grow (Stage.le_joint_right p1.choose.stage p2.choose.stage)
  have h1 : payload (@left I J i1) = GermKit.pay m (fun k => (Sum.inl (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q1 (fun k => (Sum.inl (p1.choose_spec.choose k) : α (p1.choose k) ⊕ β (p1.choose k)))).symm
  have h2 : payload (@left I J i2) = GermKit.pay m (fun k => (Sum.inl (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q2 (fun k => (Sum.inl (p2.choose_spec.choose k) : α (p2.choose k) ⊕ β (p2.choose k)))).symm
  have hα_eq : (fun k => α (p1.choose (q1 k))) =ᶠ[base m] (fun k => α (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => α (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose α).trans
        ((GermKit.g_reidx p2.choose α).symm.trans
          (GermKit.g_reidx q2 (fun k => α (p2.choose k))).symm)))
  have hβ_eq : (fun k => β (p1.choose (q1 k))) =ᶠ[base m] (fun k => β (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => β (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose β).trans
        ((GermKit.g_reidx p2.choose β).symm.trans
          (GermKit.g_reidx q2 (fun k => β (p2.choose k))).symm)))
  have hpe : GermKit.pay m (fun k => (Sum.inl (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) =
      GermKit.pay m (fun k => (Sum.inl (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    h1.symm.trans ((congrArg payload he).trans h2)
  apply payload_inj
  rw [p1.choose_spec.choose_spec.symm, p2.choose_spec.choose_spec.symm,
    ← GermKit.pay_reidx q1 p1.choose_spec.choose, ← GermKit.pay_reidx q2 p2.choose_spec.choose]
  apply GermKit.geq.mpr
  filter_upwards [hα_eq, hβ_eq, GermKit.geq.mp hpe] with k hαk hβk hpk
  have hinv : ∀ {A1 B1 A2 B2 : Type} {a1 : A1} {a2 : A2},
      A1 = A2 → B1 = B2 →
      (⟨A1 ⊕ B1, Sum.inl a1⟩ : GermKit.D.{0}) = ⟨A2 ⊕ B2, Sum.inl a2⟩ →
      (⟨A1, a1⟩ : GermKit.D.{0}) = ⟨A2, a2⟩ := by
    rintro A1 B1 A2 B2 a1 a2 rfl rfl hd
    have he' := GermKit.dyn_inj hd
    cases he'; rfl
  exact hinv hαk hβk hpk

private theorem right_inj {I J : Obj.{0}} : Function.Injective (@right I J) := by
  intro j1 j2 he
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  let p1 := GermKit.exists_pay ((tok_payload j1).trans hβ.symm)
  let p2 := GermKit.exists_pay ((tok_payload j2).trans hβ.symm)
  let m := p1.choose.stage.joint p2.choose.stage
  let q1 := Reidx.grow (Stage.le_joint_left p1.choose.stage p2.choose.stage)
  let q2 := Reidx.grow (Stage.le_joint_right p1.choose.stage p2.choose.stage)
  have h1 : payload (@right I J j1) = GermKit.pay m (fun k => (Sum.inr (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q1 (fun k => (Sum.inr (p1.choose_spec.choose k) : α (p1.choose k) ⊕ β (p1.choose k)))).symm
  have h2 : payload (@right I J j2) = GermKit.pay m (fun k => (Sum.inr (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q2 (fun k => (Sum.inr (p2.choose_spec.choose k) : α (p2.choose k) ⊕ β (p2.choose k)))).symm
  have hα_eq : (fun k => α (p1.choose (q1 k))) =ᶠ[base m] (fun k => α (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => α (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose α).trans
        ((GermKit.g_reidx p2.choose α).symm.trans
          (GermKit.g_reidx q2 (fun k => α (p2.choose k))).symm)))
  have hβ_eq : (fun k => β (p1.choose (q1 k))) =ᶠ[base m] (fun k => β (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => β (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose β).trans
        ((GermKit.g_reidx p2.choose β).symm.trans
          (GermKit.g_reidx q2 (fun k => β (p2.choose k))).symm)))
  have hpe : GermKit.pay m (fun k => (Sum.inr (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) =
      GermKit.pay m (fun k => (Sum.inr (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    h1.symm.trans ((congrArg payload he).trans h2)
  apply payload_inj
  rw [p1.choose_spec.choose_spec.symm, p2.choose_spec.choose_spec.symm,
    ← GermKit.pay_reidx q1 p1.choose_spec.choose, ← GermKit.pay_reidx q2 p2.choose_spec.choose]
  apply GermKit.geq.mpr
  filter_upwards [hα_eq, hβ_eq, GermKit.geq.mp hpe] with k hαk hβk hpk
  have hinv : ∀ {A1 B1 A2 B2 : Type} {b1 : B1} {b2 : B2},
      A1 = A2 → B1 = B2 →
      (⟨A1 ⊕ B1, Sum.inr b1⟩ : GermKit.D.{0}) = ⟨A2 ⊕ B2, Sum.inr b2⟩ →
      (⟨B1, b1⟩ : GermKit.D.{0}) = ⟨B2, b2⟩ := by
    rintro A1 B1 A2 B2 b1 b2 rfl rfl hd
    have he' := GermKit.dyn_inj hd
    cases he'; rfl
  exact hinv hαk hβk hpk

private theorem left_ne_right {I J : Obj.{0}} (i : I) (j0 : J) :
    @left I J i ≠ @right I J j0 := by
  intro he
  let pt := GermKit.pair_surj I.token J.token
  let j := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hα : GermKit.g j α = I.token := pt.choose_spec.choose_spec.choose_spec.1
  have hβ : GermKit.g j β = J.token := pt.choose_spec.choose_spec.choose_spec.2
  let p1 := GermKit.exists_pay ((tok_payload i).trans hα.symm)
  let p2 := GermKit.exists_pay ((tok_payload j0).trans hβ.symm)
  let m := p1.choose.stage.joint p2.choose.stage
  let q1 := Reidx.grow (Stage.le_joint_left p1.choose.stage p2.choose.stage)
  let q2 := Reidx.grow (Stage.le_joint_right p1.choose.stage p2.choose.stage)
  have h1 : payload (@left I J i) = GermKit.pay m (fun k => (Sum.inl (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q1 (fun k => (Sum.inl (p1.choose_spec.choose k) : α (p1.choose k) ⊕ β (p1.choose k)))).symm
  have h2 : payload (@right I J j0) = GermKit.pay m (fun k => (Sum.inr (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    (payload_fromPayload _ _).trans (GermKit.pay_reidx q2 (fun k => (Sum.inr (p2.choose_spec.choose k) : α (p2.choose k) ⊕ β (p2.choose k)))).symm
  have hα_eq : (fun k => α (p1.choose (q1 k))) =ᶠ[base m] (fun k => α (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => α (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose α).trans
        ((GermKit.g_reidx p2.choose α).symm.trans
          (GermKit.g_reidx q2 (fun k => α (p2.choose k))).symm)))
  have hβ_eq : (fun k => β (p1.choose (q1 k))) =ᶠ[base m] (fun k => β (p2.choose (q2 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx q1 (fun k => β (p1.choose k))).trans
      ((GermKit.g_reidx p1.choose β).trans
        ((GermKit.g_reidx p2.choose β).symm.trans
          (GermKit.g_reidx q2 (fun k => β (p2.choose k))).symm)))
  have hpe : GermKit.pay m (fun k => (Sum.inl (p1.choose_spec.choose (q1 k)) : α (p1.choose (q1 k)) ⊕ β (p1.choose (q1 k)))) =
      GermKit.pay m (fun k => (Sum.inr (p2.choose_spec.choose (q2 k)) : α (p2.choose (q2 k)) ⊕ β (p2.choose (q2 k)))) :=
    h1.symm.trans ((congrArg payload he).trans h2)
  obtain ⟨k, hαk, hβk, hpk⟩ := (hα_eq.and (hβ_eq.and (GermKit.geq.mp hpe))).exists
  have hno : ∀ {A1 B1 A2 B2 : Type} {a1 : A1} {b2 : B2},
      A1 = A2 → B1 = B2 →
      (⟨A1 ⊕ B1, Sum.inl a1⟩ : GermKit.D.{0}) ≠ ⟨A2 ⊕ B2, Sum.inr b2⟩ := by
    rintro A1 B1 A2 B2 a1 b2 rfl rfl hd
    have he' := GermKit.dyn_inj hd
    cases he'
  exact hno hαk hβk hpk

theorem fork_left {I J : Obj.{0}} {α : Type*} (l : I → α) (r : J → α) (i : I) :
    fork l r (left i) = l i := by
  have h : ∃ i' : I, @left I J i = left i' := ⟨i, rfl⟩
  rw [fork, dite_eq_left h, left_inj h.choose_spec.symm]

theorem fork_right {I J : Obj.{0}} {α : Type*} (l : I → α) (r : J → α) (j0 : J) :
    fork l r (right j0) = r j0 := by
  have hn : ¬ ∃ i : I, @right I J j0 = left i := fun ⟨i, he⟩ => left_ne_right i j0 he.symm
  have hr : ∃ j' : J, @right I J j0 = right j' := ⟨j0, rfl⟩
  rw [fork, dite_eq_right hn, right_inj hr.choose_spec.symm]

end UnionObj

/-! ## 4. Complete `Scale.MatZ` Operations -/

namespace Scale.MatZ

variable {G : Scale} {I J K : Obj.{0}} {hI : G.Small I} {hJ : G.Small J} {hK : G.Small K}

instance : Zero (G.MatZ I J hI hJ) := ⟨⟨fun _ _ => 0, by
  obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
  refine ⟨mkArr₂ hIt.symm hJt.symm (fun _ _ _ => 0), fun i x => ?_⟩
  obtain ⟨r, _, _, _, _, hev⟩ := ieval_mkArr₂ hIt.symm hJt.symm (fun _ _ _ => 0) i x
  rw [hev]; exact (germ_const r.stage (0 : ℤ)).symm⟩⟩

instance : Add (G.MatZ I J hI hJ) := ⟨fun A B => ⟨fun i x => A i x + B i x, by
  obtain ⟨aA, hA⟩ := A.internal
  obtain ⟨aB, hB⟩ := B.internal
  obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
  obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aA hIt.symm hJt.symm
  have hI1 : I.token = GermKit.g r1.stage (fun k => α (r1 k)) := hIt.symm.trans (GermKit.g_reidx r1 α).symm
  have hJ1 : J.token = GermKit.g r1.stage (fun k => β (r1 k)) := hJt.symm.trans (GermKit.g_reidx r1 β).symm
  obtain ⟨r2, f2, hf2⟩ := extract_arr₂ aB hI1 hJ1
  let r := r1.comp r2
  have hIr : I.token = GermKit.g r.stage (fun k => α (r k)) := hI1.trans (GermKit.g_reidx r2 _).symm
  have hJr : J.token = GermKit.g r.stage (fun k => β (r k)) := hJ1.trans (GermKit.g_reidx r2 _).symm
  let arr := mkArr₂ hIr hJr (fun k a b => f1 (r2 k) a b + f2 k a b)
  refine ⟨arr, fun i x => ?_⟩
  obtain ⟨rx, iv, xv, hpi, hpx, hev⟩ := ieval_mkArr₂ hIr hJr _ i x
  have h1 := ieval_arr₂_spec aA hIt.symm hJt.symm hf1 (r := r2.comp rx) i x hpi hpx
  have h2 := ieval_arr₂_spec aB hI1 hJ1 hf2 (r := rx) i x hpi hpx
  change (A i x).1 + (B i x).1 = _
  rw [hA i x, hB i x, h1, h2, hev]
  exact hyMap₂_germ (· + ·) rx.stage _ _⟩⟩

instance : Neg (G.MatZ I J hI hJ) := ⟨fun A => ⟨fun i x => -A i x, by
  obtain ⟨aA, hA⟩ := A.internal
  obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
  obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aA hIt.symm hJt.symm
  have hI1 : I.token = GermKit.g r1.stage (fun k => α (r1 k)) := hIt.symm.trans (GermKit.g_reidx r1 α).symm
  have hJ1 : J.token = GermKit.g r1.stage (fun k => β (r1 k)) := hJt.symm.trans (GermKit.g_reidx r1 β).symm
  refine ⟨mkArr₂ hI1 hJ1 (fun k a b => -f1 k a b), fun i x => ?_⟩
  obtain ⟨rx, iv, xv, hpi, hpx, hev⟩ := ieval_mkArr₂ hI1 hJ1 _ i x
  have h1 := ieval_arr₂_spec aA hIt.symm hJt.symm hf1 (r := rx) i x hpi hpx
  change -(A i x).1 = _
  rw [hA i x, h1, hev]
  exact hyMap_germ Neg.neg rx.stage _⟩⟩

theorem zero_entry (i : I) (x : J) : (0 : G.MatZ I J hI hJ) i x = 0 := rfl
theorem add_entry (A B : G.MatZ I J hI hJ) (i : I) (x : J) : (A + B) i x = A i x + B i x := rfl
theorem neg_entry (A : G.MatZ I J hI hJ) (i : I) (x : J) : (-A) i x = -A i x := rfl

instance : AddCommGroup (G.MatZ I J hI hJ) :=
  { zero := 0, add := (· + ·), neg := Neg.neg, add_assoc := fun _ _ _ => eq_of_entries fun _ _ => add_assoc _ _ _
    , add_comm := fun _ _ => eq_of_entries fun _ _ => add_comm _ _
    , add_zero := fun _ => eq_of_entries fun _ _ => add_zero _
    , zero_add := fun _ => eq_of_entries fun _ _ => zero_add _
    , neg_add_cancel := fun _ => eq_of_entries fun _ _ => neg_add_cancel _
    , nsmul := nsmulRec, zsmul := zsmulRec }

theorem sub_entry (A B : G.MatZ I J hI hJ) (i : I) (x : J) : (A - B) i x = A i x - B i x := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

def transpose (A : G.MatZ I J hI hJ) : G.MatZ J I hJ hI :=
  ⟨fun x i => A i x, by
    obtain ⟨aA, hA⟩ := A.internal
    obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
    obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aA hIt.symm hJt.symm
    have hI1 : I.token = GermKit.g r1.stage (fun k => α (r1 k)) := hIt.symm.trans (GermKit.g_reidx r1 α).symm
    have hJ1 : J.token = GermKit.g r1.stage (fun k => β (r1 k)) := hJt.symm.trans (GermKit.g_reidx r1 β).symm
    refine ⟨mkArr₂ hJ1 hI1 (fun k b a => f1 k a b), fun x i => ?_⟩
    obtain ⟨rx, xv, iv, hpx, hpi, hev⟩ := ieval_mkArr₂ hJ1 hI1 _ x i
    have h1 := ieval_arr₂_spec aA hIt.symm hJt.symm hf1 (r := rx) i x hpi hpx
    rw [hA i x, h1, hev]⟩

theorem transpose_entry (A : G.MatZ I J hI hJ) (x : J) (i : I) :
    A.transpose x i = A i x := rfl

/-- Internal matrix composition (`MatZ.comp`). -/
def comp (A : G.MatZ I J hI hJ) (B : G.MatZ J K hJ hK) : G.MatZ I K hI hK :=
  ⟨fun i k => Integer.sum hJ (fun x => A i x * B x k), by
    obtain ⟨aA, hA⟩ := A.internal
    obtain ⟨aB, hB⟩ := B.internal
    obtain ⟨j1, α, β, hIt1, hJt1⟩ := GermKit.pair_surj I.token J.token
    obtain ⟨j2, γ, hKt2⟩ := obj_single_tok K
    let j := j1.joint j2
    let qa := Reidx.grow (Stage.le_joint_left j1 j2)
    let qb := Reidx.grow (Stage.le_joint_right j1 j2)
    let α0 := fun k => α (qa k)
    let β0 := fun k => β (qa k)
    let γ0 := fun k => γ (qb k)
    have hIt : I.token = GermKit.g j α0 := hIt1.symm.trans (GermKit.g_reidx qa α).symm
    have hJt : J.token = GermKit.g j β0 := hJt1.symm.trans (GermKit.g_reidx qa β).symm
    have hKt : K.token = GermKit.g j γ0 := hKt2.trans (GermKit.g_reidx qb γ).symm
    obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aA hIt hJt
    have hJ1 : J.token = GermKit.g r1.stage (fun k => β0 (r1 k)) := hJt.trans (GermKit.g_reidx r1 β0).symm
    have hK1 : K.token = GermKit.g r1.stage (fun k => γ0 (r1 k)) := hKt.trans (GermKit.g_reidx r1 γ0).symm
    obtain ⟨r2, f2, hf2⟩ := extract_arr₂ aB hJ1 hK1
    let r := r1.comp r2
    have hIr : I.token = GermKit.g r.stage (fun k => α0 (r k)) := hIt.trans (GermKit.g_reidx r α0).symm
    have hJr : J.token = GermKit.g r.stage (fun k => β0 (r k)) := hJt.trans (GermKit.g_reidx r β0).symm
    have hKr : K.token = GermKit.g r.stage (fun k => γ0 (r k)) := hKt.trans (GermKit.g_reidx r γ0).symm
    let prodSum : ∀ t, α0 (r t) → γ0 (r t) → ℤ := fun t a c =>
      if hfin : Finite (β0 (r t)) then
        letI := Fintype.ofFinite (β0 (r t))
        ∑ b : β0 (r t), f1 (r2 t) a b * f2 t b c
      else 0
    refine ⟨mkArr₂ hIr hKr prodSum, fun i k => ?_⟩
    obtain ⟨rx, iv, kv, hpi, hpk, hev⟩ := ieval_mkArr₂ hIr hKr prodSum i k
    let rr := r.comp rx
    have hJrr : J.token = GermKit.g rr.stage (fun t => β0 (rr t)) :=
      hJr.trans (GermKit.g_reidx rx (fun t => β0 (r t))).symm
    have hFJrr : (Arr J (fixed ℤ)).token = GermKit.g rr.stage (fun t => β0 (rr t) → ℤ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hJrr, fixed_token ℤ rr.stage]; rfl
    let gmul : Arr J (fixed ℤ) := fromPayload (Arr J (fixed ℤ))
      (GermKit.pay rx.stage (fun t b => f1 (r2 (rx t)) (iv t) b * f2 (rx t) b (kv t)))
      ((GermKit.tok_pay _ _).trans hFJrr.symm)
    have hgmul : ∀ x : J, (A i x * B x k).1 = ieval gmul x := fun x => by
      let px := GermKit.exists_pay ((tok_payload x).trans hJrr)
      let rxx := px.choose; let xv := px.choose_spec.choose
      have hpx : payload x = GermKit.pay rxx.stage xv := px.choose_spec.choose_spec.symm
      have hpi' : payload i = GermKit.pay rxx.stage (fun t => iv (rxx t)) :=
        hpi.trans (GermKit.pay_reidx rxx iv).symm
      have hpk' : payload k = GermKit.pay rxx.stage (fun t => kv (rxx t)) :=
        hpk.trans (GermKit.pay_reidx rxx kv).symm
      have h1 := ieval_arr₂_spec aA hIt hJt hf1 (r := r2.comp (rx.comp rxx)) i x hpi' hpx
      have h2 := ieval_arr₂_spec aB hJ1 hK1 hf2 (r := rx.comp rxx) x k hpx hpk'
      let idrr : Reidx rr.stage := ⟨rr.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
      have h3 := germ_eq_of_pay_fixed (ieval_spec gmul x hJrr (fixed_token ℤ rr.stage)
        (rf := idrr) (payload_fromPayload _ _) (rx := rxx) hpx)
      change (A i x).1 * (B x k).1 = ieval gmul x
      rw [hA i x, hB x k, h1, h2, h3]
      exact hyMap₂_germ (· * ·) rxx.stage _ _
    rw [Integer.sum_eq_hsumArrInt hJ gmul hgmul]
    let idrr : Reidx rr.stage := ⟨rr.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    rw [Integer.hsumArrInt_spec gmul hJrr (rf := idrr) (payload_fromPayload _ _), hev]
    exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)⟩

theorem comp_entry (A : G.MatZ I J hI hJ) (B : G.MatZ J K hJ hK) (i : I) (k : K) :
    A.comp B i k = Integer.sum hJ (fun x => A i x * B x k) := rfl

/-- Pick matrix for an internal function `p : Arr I J`. -/
def pickInt (G : Scale) {I J : Obj.{0}} (hI : G.Small I) (hJ : G.Small J)
    (p : Arr I J) : G.MatZ I J hI hJ :=
  ⟨fun i x => if ieval p i = x then 1 else 0, by
    obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
    have hF : (Arr I J).token = GermKit.g j (fun k => α k → β k) := by
      rw [Arr, obj₂, Obj.token_ofToken, ← hIt, ← hJt]; rfl
    let pp := GermKit.exists_pay ((tok_payload p).trans hF)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hpp : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
    have hI1 : I.token = GermKit.g rp.stage (fun k => α (rp k)) := hIt.symm.trans (GermKit.g_reidx rp α).symm
    have hJ1 : J.token = GermKit.g rp.stage (fun k => β (rp k)) := hJt.symm.trans (GermKit.g_reidx rp β).symm
    let fv : ∀ k, α (rp k) → β (rp k) → ℤ := fun k a b => if pv k a = b then 1 else 0
    refine ⟨mkArr₂ hI1 hJ1 fv, fun i x => ?_⟩
    obtain ⟨rx, iv, xv, hpi, hpx, hev⟩ := ieval_mkArr₂ hI1 hJ1 fv i x
    have hp_ev : payload (ieval p i) = GermKit.pay rx.stage (fun k => pv (rx k) (iv k)) :=
      ieval_spec p i hIt.symm hJt.symm hpp hpi
    rw [hev]
    by_cases h : ieval p i = x
    · rw [ite_eq_left h]
      have hpe : ∀ᶠ k in base rx.stage, pv (rx k) (iv k) = xv k :=
        (GermKit.geq.mp (hp_ev.symm.trans ((congrArg payload h).trans hpx))).mono
          fun k hk => GermKit.dyn_inj hk
      change std (1 : ℤ) = _
      rw [← germ_const rx.stage (1 : ℤ)]
      exact germ_eq.mpr (hpe.mono fun k hk => by dsimp only [fv]; rw [ite_eq_left hk])
    · rw [ite_eq_right h]
      have hne : ∀ᶠ k in base rx.stage, pv (rx k) (iv k) ≠ xv k := by
        by_contra hc
        have heq : ∀ᶠ k in base rx.stage, pv (rx k) (iv k) = xv k :=
          ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rx.stage))).mp
            (Eventually.of_forall fun k => Classical.em (pv (rx k) (iv k) = xv k))).resolve_right hc
        exact h (payload_inj (hp_ev.trans ((GermKit.geq.mpr (heq.mono fun k hk => by dsimp only; rw [hk])).trans hpx.symm)))
      change std (0 : ℤ) = _
      rw [← germ_const rx.stage (0 : ℤ)]
      exact germ_eq.mpr (hne.mono fun k hk => by dsimp only [fv]; rw [ite_eq_right hk])⟩

theorem pickInt_entry (p : Arr I J) (i : I) (x : J) :
    pickInt G hI hJ p i x = if ieval p i = x then 1 else 0 := rfl

theorem pickInt_comp_entry (p : Arr I J) (B : G.MatZ J K hJ hK) (i : I) (k : K) :
    (pickInt G hI hJ p).comp B i k = B (ieval p i) k := by
  obtain ⟨aB, hB⟩ := B.internal
  obtain ⟨j, β, γ, hJt, hKt⟩ := GermKit.pair_surj J.token K.token
  obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aB hJt.symm hKt.symm
  let pk := GermKit.exists_pay ((tok_payload k).trans (hKt.symm.trans (GermKit.g_reidx r1 γ).symm))
  let rk := pk.choose; let kv := pk.choose_spec.choose
  have hpk : payload k = GermKit.pay rk.stage kv := pk.choose_spec.choose_spec.symm
  let pp := GermKit.exists_pay ((tok_payload (ieval p i)).trans (hJt.symm.trans ((GermKit.g_reidx r1 β).symm.trans (GermKit.g_reidx rk _).symm)))
  let rp := pp.choose; let pv := pp.choose_spec.choose
  have hpp : payload (ieval p i) = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
  let r := r1.comp (rk.comp rp)
  have hJr : J.token = GermKit.g r.stage (fun t => β (r t)) :=
    hJt.symm.trans (GermKit.g_reidx r β).symm
  have hFJ : (Arr J (fixed ℤ)).token = GermKit.g r.stage (fun t => β (r t) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hJr, fixed_token ℤ r.stage]; rfl
  let af : Arr J (fixed ℤ) := fromPayload (Arr J (fixed ℤ))
    (GermKit.pay rp.stage (fun t b => if pv t = b then f1 (rk (rp t)) b (kv (rp t)) else 0))
    ((GermKit.tok_pay _ _).trans hFJ.symm)
  have haf : ∀ x : J, (pickInt G hI hJ p i x * B x k).1 = ieval af x := fun x => by
    let px := GermKit.exists_pay ((tok_payload x).trans hJr)
    let rx := px.choose; let xv := px.choose_spec.choose
    have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
    have hpk' : payload k = GermKit.pay rx.stage (fun t => kv (rp (rx t))) :=
      hpk.trans (GermKit.pay_reidx (rp.comp rx) kv).symm
    have h1 := ieval_arr₂_spec aB hJt.symm hKt.symm hf1 (r := rk.comp (rp.comp rx)) x k hpx hpk'
    let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    have h3 := germ_eq_of_pay_fixed (ieval_spec af x hJr (fixed_token ℤ r.stage)
      (rf := idr) (payload_fromPayload _ _) (rx := rx) hpx)
    rw [pickInt_entry, h3]
    by_cases h : ieval p i = x
    · rw [ite_eq_left h, one_mul, hB x k, h1]
      have hpe : ∀ᶠ t in base rx.stage, pv (rx t) = xv t :=
        (GermKit.geq.mp ((hpp.trans (GermKit.pay_reidx rx pv).symm).symm.trans ((congrArg payload h).trans hpx))).mono
          fun t ht => GermKit.dyn_inj ht
      exact germ_eq.mpr (hpe.mono fun t ht => by dsimp only; rw [ite_eq_left ht]; rfl)
    · rw [ite_eq_right h, zero_mul]
      have hne : ∀ᶠ t in base rx.stage, pv (rx t) ≠ xv t := by
        by_contra hc
        have heq : ∀ᶠ t in base rx.stage, pv (rx t) = xv t :=
          ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rx.stage))).mp
            (Eventually.of_forall fun t => Classical.em (pv (rx t) = xv t))).resolve_right hc
        exact h (payload_inj ((hpp.trans (GermKit.pay_reidx rx pv).symm).trans
          ((GermKit.geq.mpr (heq.mono fun t ht => by dsimp only; rw [ht]; rfl)).trans hpx.symm)))
      change std (0 : ℤ) = _
      rw [← germ_const rx.stage (0 : ℤ)]
      exact germ_eq.mpr (hne.mono fun t ht => by dsimp only; rw [ite_eq_right ht])
  rw [comp_entry, Integer.sum_eq_single hJ (ieval p i) (fun x hx => by
    rw [pickInt_entry, ite_eq_right (Ne.symm hx), zero_mul]) af haf]
  rw [pickInt_entry, ite_eq_left rfl, one_mul]

theorem comp_pickInt_transpose_entry (A : G.MatZ I J hI hJ) (p : Arr K J) (i : I) (k : K) :
    A.comp (pickInt G hK hJ p).transpose i k = A i (ieval p k) := by
  obtain ⟨aA, hA⟩ := A.internal
  obtain ⟨j, α, β, hIt, hJt⟩ := GermKit.pair_surj I.token J.token
  obtain ⟨r1, f1, hf1⟩ := extract_arr₂ aA hIt.symm hJt.symm
  let pi := GermKit.exists_pay ((tok_payload i).trans (hIt.symm.trans (GermKit.g_reidx r1 α).symm))
  let ri := pi.choose; let iv := pi.choose_spec.choose
  have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
  let pp := GermKit.exists_pay ((tok_payload (ieval p k)).trans (hJt.symm.trans ((GermKit.g_reidx r1 β).symm.trans (GermKit.g_reidx ri _).symm)))
  let rp := pp.choose; let pv := pp.choose_spec.choose
  have hpp : payload (ieval p k) = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
  let r := r1.comp (ri.comp rp)
  have hJr : J.token = GermKit.g r.stage (fun t => β (r t)) :=
    hJt.symm.trans (GermKit.g_reidx r β).symm
  have hFJ : (Arr J (fixed ℤ)).token = GermKit.g r.stage (fun t => β (r t) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hJr, fixed_token ℤ r.stage]; rfl
  let af : Arr J (fixed ℤ) := fromPayload (Arr J (fixed ℤ))
    (GermKit.pay rp.stage (fun t b => if pv t = b then f1 (ri (rp t)) (iv (rp t)) b else 0))
    ((GermKit.tok_pay _ _).trans hFJ.symm)
  have haf : ∀ x : J, (A i x * (pickInt G hK hJ p).transpose x k).1 = ieval af x := fun x => by
    let px := GermKit.exists_pay ((tok_payload x).trans hJr)
    let rx := px.choose; let xv := px.choose_spec.choose
    have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
    have hpi' : payload i = GermKit.pay rx.stage (fun t => iv (rp (rx t))) :=
      hpi.trans (GermKit.pay_reidx (rp.comp rx) iv).symm
    have h1 := ieval_arr₂_spec aA hIt.symm hJt.symm hf1 (r := ri.comp (rp.comp rx)) i x hpi' hpx
    let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
    have h3 := germ_eq_of_pay_fixed (ieval_spec af x hJr (fixed_token ℤ r.stage)
      (rf := idr) (payload_fromPayload _ _) (rx := rx) hpx)
    rw [transpose_entry, pickInt_entry, h3]
    by_cases h : ieval p k = x
    · rw [ite_eq_left h, mul_one, hA i x, h1]
      have hpe : ∀ᶠ t in base rx.stage, pv (rx t) = xv t :=
        (GermKit.geq.mp ((hpp.trans (GermKit.pay_reidx rx pv).symm).symm.trans ((congrArg payload h).trans hpx))).mono
          fun t ht => GermKit.dyn_inj ht
      exact germ_eq.mpr (hpe.mono fun t ht => by dsimp only; rw [ite_eq_left ht]; rfl)
    · rw [ite_eq_right h, mul_zero]
      have hne : ∀ᶠ t in base rx.stage, pv (rx t) ≠ xv t := by
        by_contra hc
        have heq : ∀ᶠ t in base rx.stage, pv (rx t) = xv t :=
          ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rx.stage))).mp
            (Eventually.of_forall fun t => Classical.em (pv (rx t) = xv t))).resolve_right hc
        exact h (payload_inj ((hpp.trans (GermKit.pay_reidx rx pv).symm).trans
          ((GermKit.geq.mpr (heq.mono fun t ht => by dsimp only; rw [ht]; rfl)).trans hpx.symm)))
      change std (0 : ℤ) = _
      rw [← germ_const rx.stage (0 : ℤ)]
      exact germ_eq.mpr (hne.mono fun t ht => by dsimp only; rw [ite_eq_right ht])
  rw [comp_entry, Integer.sum_eq_single hJ (ieval p k) (fun x hx => by
    rw [transpose_entry, pickInt_entry, ite_eq_right (Ne.symm hx), mul_zero]) af haf]
  rw [transpose_entry, pickInt_entry, ite_eq_left rfl, mul_one]

def id (G : Scale) (I : Obj.{0}) (hI : G.Small I) : G.MatZ I I hI hI :=
  pickInt G hI hI (iid I)

theorem id_entry (i x : I) : id G I hI i x = if i = x then 1 else 0 := by
  change (if ieval (iid I) i = x then (1 : G.Integer) else 0) = _
  rw [iid_apply]

end Scale.MatZ

end Conjectures.Bsd.OraclePlateProof.Bridge

end H02MatZOps
-- ===== end Conjectures.Bsd.OraclePlateProof.H02MatZOps =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H03aWireAndSigma =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean standalone `wireSpace`, `Little.Wire`, `Little.prod`, `Little.pi`,
`Little.slot`, and `Little.splitSlot` for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/LittleIndex.lean
- OAI/NumberTheory/RankCircuits/NSA/Internal.lean
-/

noncomputable section H03aWireAndSigma

namespace Conjectures.Bsd.OraclePlateProof.HX

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

/-! ## 1. Internal `Type` family helpers -/

private theorem reidx_finite_of_small {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {j : Stage} {α : Sample → Type} (hIt : I.token = GermKit.g j α) :
    ∀ᶠ k in base j, Finite (α k) := by
  have h1 : GermKit.g j (fun k => Finite (α k)) = GermKit.g j (fun _ => True) := by
    apply Subtype.ext
    have he : GermKit.G.map Finite I.token = GermKit.g j (fun k => Finite (α k)) := by
      rw [hIt]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
      (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    exact (congrArg Subtype.val he).symm.trans (hI.finite.trans (congrArg Subtype.val hc))
  exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk

private theorem hcard_eq_germ {I : Obj.{0}} {j : Stage} {α : Sample → Type}
    (hIt : I.token = GermKit.g j α) :
    hcard I = germ j (fun k => Nat.card (α k)) := by
  apply (germEquiv ℕ).injective
  have he : GermKit.G.map Nat.card I.token = GermKit.g j (fun k => Nat.card (α k)) := by
    rw [hIt]; rfl
  rw [hcard, (germEquiv ℕ).apply_symm_apply, he,
    show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _]

/-! ## 2. `wireSpace` (verbatim `internalSpace Dyn.{1}` for `Obj.{0}`) -/

/-- Plot space of internal families of `Obj.{0}` tokens. -/
def wireSpace : Space.{2} where
  Carrier := ULift.{2, 1} (GermKit.G Type)
  plot {I} f :=
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, α k → Type),
      I.obj.token = GermKit.g j α ∧
      ∀ (i : I), ∃ (r : Reidx j) (iv : ∀ k, α (r k)),
        payload i = GermKit.pay r.stage iv ∧
        (f i).down = GermKit.g r.stage (fun k => fv (r k) (iv k))
  empty {I} h _ := by
    obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
    exact ⟨j, α, fun _ _ => PUnit, hI, fun i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J f ⟨j, α, fv, hI, hf⟩ r
    obtain ⟨j1, β, hJ⟩ := obj_single_tok J.obj
    let m := j.joint j1
    let rI := Reidx.grow (Stage.le_joint_left j j1)
    let rJ := Reidx.grow (Stage.le_joint_right j j1)
    have hIm : I.obj.token = GermKit.g m (fun k => α (rI k)) := hI.trans (GermKit.g_reidx rI α).symm
    have hJm : J.obj.token = GermKit.g m (fun k => β (rJ k)) := hJ.trans (GermKit.g_reidx rJ β).symm
    have hJI : (Arr J.obj I.obj).token = GermKit.g m (fun k => β (rJ k) → α (rI k)) := by
      rw [Arr, obj₂, Obj.token_ofToken, hJm, hIm]; rfl
    let pr := GermKit.exists_pay ((tok_payload r).trans hJI)
    let rr := pr.choose; let rv := pr.choose_spec.choose
    have hr_pay : payload r = GermKit.pay rr.stage rv := pr.choose_spec.choose_spec.symm
    refine ⟨rr.stage, fun k => β (rJ (rr k)), fun k b => fv (rI (rr k)) (rv k b),
      hJm.trans (GermKit.g_reidx rr _).symm, fun a => ?_⟩
    let pa := GermKit.exists_pay ((tok_payload a).trans (hJm.trans (GermKit.g_reidx rr _).symm))
    let ra := pa.choose; let av := pa.choose_spec.choose
    have ha_pay : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
    refine ⟨ra, av, ha_pay, ?_⟩
    have hra := ieval_spec r a hJm hIm (rf := rr) hr_pay (rx := ra) ha_pay
    obtain ⟨rb, bv, hb_pay, hfb⟩ := hf (ieval r a)
    dsimp only; rw [hfb]
    let m2 := ra.stage.joint rb.stage
    let q1 := Reidx.grow (Stage.le_joint_left ra.stage rb.stage)
    let q2 := Reidx.grow (Stage.le_joint_right ra.stage rb.stage)
    have hreq : (fun k => rI (rr (ra (q1 k)))) =ᶠ[base m2] (fun k => rb (q2 k)) := by
      change ∀ᶠ w in full, rI (rr (ra (q1 (trim m2 w)))) = rb (q2 (trim m2 w))
      filter_upwards [q1.eqv, ra.eqv, rr.eqv, rI.eqv, q2.eqv, rb.eqv] with w e1 e2 e3 e4 e5 e6
      rw [show q1 (trim m2 w) = trim ra.stage w from e1,
          show ra (trim ra.stage w) = trim rr.stage w from e2,
          show rr (trim rr.stage w) = trim m w from e3,
          show rI (trim m w) = trim j w from e4,
          show q2 (trim m2 w) = trim rb.stage w from e5,
          show rb (trim rb.stage w) = trim j w from e6]
    have hdeq : GermKit.pay m2 (fun k => rv (ra (q1 k)) (av (q1 k))) =
        GermKit.pay m2 (fun k => bv (q2 k)) :=
      (GermKit.pay_reidx q1 _).trans ((hra.symm.trans hb_pay).trans (GermKit.pay_reidx q2 _).symm)
    calc GermKit.g rb.stage (fun k => fv (rb k) (bv k))
        = GermKit.g m2 (fun k => fv (rb (q2 k)) (bv (q2 k))) := (GermKit.g_reidx q2 _).symm
      _ = GermKit.g m2 (fun k => fv (rI (rr (ra (q1 k)))) (rv (ra (q1 k)) (av (q1 k)))) := by
          apply GermKit.geq.mpr
          filter_upwards [hreq, GermKit.geq.mp hdeq] with k hk hdk
          have hcast : ∀ {s1 s2 : Sample} {x1 : α s1} {x2 : α s2},
              s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
            rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
          exact hcast hk.symm hdk.symm
      _ = GermKit.g ra.stage (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k))) :=
          GermKit.g_reidx q1 (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k)))
  patch := by
    rintro I p x y z ⟨j1, α1, f1, hI1, hx⟩ ⟨j2, α2, f2, hI2, hy⟩ hl hr
    let j := j1.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
    let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
    have hI_j : I.obj.token = GermKit.g j (fun k => α1 (r1 k)) := hI1.trans (GermKit.g_reidx r1 α1).symm
    have hP_j : (IPred I.obj).token = GermKit.g j (fun k => α1 (r1 k) → Prop) := by
      change (Arr I.obj (fixed Prop)).token = _; rw [Arr, obj₂, Obj.token_ofToken, hI_j]; rfl
    let pp := GermKit.exists_pay ((tok_payload p).trans hP_j)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hp_pay : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
    have hα_eq : (fun k => α1 (r1 (rp k))) =ᶠ[base rp.stage] (fun k => α2 (r2 (rp k))) :=
      GermKit.geq.mp ((GermKit.g_reidx rp (fun k => α1 (r1 k))).trans
        ((GermKit.g_reidx r1 α1).trans
          ((hI1.symm.trans hI2).trans
            ((GermKit.g_reidx r2 α2).symm.trans
              (GermKit.g_reidx rp (fun k => α2 (r2 k))).symm))))
    let fv : ∀ k, α1 (r1 (rp k)) → Type := fun k a =>
      if pv k a then f1 (r1 (rp k)) a
      else if h : α1 (r1 (rp k)) = α2 (r2 (rp k)) then f2 (r2 (rp k)) (cast h a)
      else PUnit
    refine ⟨rp.stage, fun k => α1 (r1 (rp k)), fv, hI_j.trans (GermKit.g_reidx rp _).symm, fun i => ?_⟩
    let pi := GermKit.exists_pay ((tok_payload i).trans (hI_j.trans (GermKit.g_reidx rp _).symm))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    refine ⟨ri, iv, hpi, ?_⟩
    have he_p := ieval_spec p i (hI_j.trans (GermKit.g_reidx rp _).symm)
      (fixed_token Prop rp.stage)
      (rf := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
      hp_pay (rx := ri) hpi
    by_cases hpi_t : Truth (ieval p i)
    · rw [hl i hpi_t]
      rw [germ_eq_of_pay_fixed he_p, truth_iff_eventually] at hpi_t
      obtain ⟨rx, ix, hix, hfx⟩ := hx i
      rw [hfx]
      let m2 := ri.stage.joint rx.stage
      let q1 := Reidx.grow (Stage.le_joint_left ri.stage rx.stage)
      let q2 := Reidx.grow (Stage.le_joint_right ri.stage rx.stage)
      have hreq : (fun k => r1 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => rx (q2 k)) := by
        change ∀ᶠ w in full, r1 (rp (ri (q1 (trim m2 w)))) = rx (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r1.eqv, q2.eqv, rx.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r1 (trim j w) = trim j1 w from e4,
            show q2 (trim m2 w) = trim rx.stage w from e5,
            show rx (trim rx.stage w) = trim j1 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => ix (q2 k)) :=
        (GermKit.pay_reidx q1 iv).trans ((hpi.symm.trans hix).trans (GermKit.pay_reidx q2 ix).symm)
      have hp_q : ∀ᶠ k in base m2, pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi_t
        change ∀ᶠ w in full, pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi_t, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      calc GermKit.g rx.stage (fun k => f1 (rx k) (ix k))
          = GermKit.g m2 (fun k => f1 (rx (q2 k)) (ix (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hp_q] with k hk hdk hpik
            dsimp only [fv]; rw [ite_eq_left hpik]
            have hcast : ∀ {s1 s2 : Sample} {x1 : α1 s1} {x2 : α1 s2},
                s1 = s2 → (⟨α1 s1, x1⟩ : GermKit.D.{0}) = ⟨α1 s2, x2⟩ → f1 s1 x1 = f1 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            exact hcast hk.symm hdk.symm
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) := GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))
    · rw [hr i hpi_t]
      rw [germ_eq_of_pay_fixed he_p, not_truth_iff_eventually] at hpi_t
      obtain ⟨ry, iy, hiy, hfy⟩ := hy i
      rw [hfy]
      let m2 := ri.stage.joint ry.stage
      let q1 := Reidx.grow (Stage.le_joint_left ri.stage ry.stage)
      let q2 := Reidx.grow (Stage.le_joint_right ri.stage ry.stage)
      have hreq : (fun k => r2 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => ry (q2 k)) := by
        change ∀ᶠ w in full, r2 (rp (ri (q1 (trim m2 w)))) = ry (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r2.eqv, q2.eqv, ry.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r2 (trim j w) = trim j2 w from e4,
            show q2 (trim m2 w) = trim ry.stage w from e5,
            show ry (trim ry.stage w) = trim j2 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => iy (q2 k)) :=
        (GermKit.pay_reidx q1 iv).trans ((hpi.symm.trans hiy).trans (GermKit.pay_reidx q2 iy).symm)
      have hp_q : ∀ᶠ k in base m2, ¬ pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, ¬ pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi_t
        change ∀ᶠ w in full, ¬ pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi_t, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      have hα_q : ∀ᶠ k in base m2, α1 (r1 (rp (ri (q1 k)))) = α2 (r2 (rp (ri (q1 k)))) := by
        change ∀ᶠ w in full, α1 (r1 (rp (trim rp.stage w))) = α2 (r2 (rp (trim rp.stage w))) at hα_eq
        change ∀ᶠ w in full, α1 (r1 (rp (ri (q1 (trim m2 w))))) = α2 (r2 (rp (ri (q1 (trim m2 w)))))
        filter_upwards [hα_eq, q1.eqv, ri.eqv] with w hw e1 e2
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2]; exact hw
      calc GermKit.g ry.stage (fun k => f2 (ry k) (iy k))
          = GermKit.g m2 (fun k => f2 (ry (q2 k)) (iy (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hp_q, hα_q] with k hk hdk hpik hαk
            dsimp only [fv]; rw [ite_eq_right hpik, dite_eq_left hαk]
            have hcast : ∀ {s1 s2 : Sample} {x1 : α2 s1} {x2 : α2 s2},
                s1 = s2 → (⟨α2 s1, x1⟩ : GermKit.D.{0}) = ⟨α2 s2, x2⟩ → f2 s1 x1 = f2 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            apply hcast hk.symm
            exact hdk.symm.trans ((GermKit.D.mk.injEq ..).mpr ⟨hαk, (cast_heq ..).symm⟩)
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) := GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))

namespace Little

/-- Small index object as a Little wire (verbatim `Little.Wire`). -/
structure Wire (G : Scale) where
  ix : Obj.{0}
  small : G.Small ix

instance wireLaw (G : Scale) : Law (Wire G) wireSpace := ⟨fun W => ULift.up W.ix.token⟩

instance wireAllLegal (G : Scale) : @AllLegal (Wire G) wireSpace (wireLaw G) := ⟨fun W I => by
  obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
  obtain ⟨jd, dv, hd⟩ := GermKit.g_surj Type W.ix.token
  let m := j.joint jd
  let r1 := Reidx.grow (Stage.le_joint_left j jd)
  let r2 := Reidx.grow (Stage.le_joint_right j jd)
  have hIm : I.obj.token = GermKit.g m (fun k => α (r1 k)) := hI.trans (GermKit.g_reidx r1 α).symm
  refine ⟨m, fun k => α (r1 k), fun k _ => dv (r2 k), hIm, fun i => ?_⟩
  let pi := GermKit.exists_pay ((tok_payload i).trans hIm)
  refine ⟨pi.choose, pi.choose_spec.choose, pi.choose_spec.choose_spec.symm, ?_⟩
  change W.ix.token = GermKit.g pi.choose.stage (fun k => dv (r2 (pi.choose k)))
  rw [← hd]
  exact (GermKit.g_reidx r2 dv).symm.trans (GermKit.g_reidx pi.choose (fun k => dv (r2 k))).symm⟩

def prod {G : Scale} (A B : Wire G) : Wire G :=
  ⟨UnionObj A.ix B.ix, Scale.small_union A.small B.small⟩

/-- Internal family predicate for `W : I → Wire G` over a `G.Small` index `I`. -/
def FamilyInternal {G : Scale} {I : Obj.{0}} (W : I → Wire G) : Prop :=
  ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, α k → Type),
    I.token = GermKit.g j α ∧
    ∀ (i : I), ∃ (r : Reidx j) (iv : ∀ k, α (r k)),
      payload i = GermKit.pay r.stage iv ∧
      (W i).ix.token = GermKit.g r.stage (fun k => fv (r k) (iv k))

theorem familyInternal_small_sigma {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {W : I → Wire G} {j : Stage} {α : Sample → Type} {fv : ∀ k, α k → Type}
    (hIt : I.token = GermKit.g j α)
    (hW : ∀ (i : I), ∃ (r : Reidx j) (iv : ∀ k, α (r k)),
      payload i = GermKit.pay r.stage iv ∧
      (W i).ix.token = GermKit.g r.stage (fun k => fv (r k) (iv k))) :
    G.Small (Obj.ofToken (GermKit.g j (fun k => Σ a : α k, fv k a))) := by
  let S := Obj.ofToken (GermKit.g j (fun k => Σ a : α k, fv k a))
  have hS : S.token = GermKit.g j (fun k => Σ a : α k, fv k a) := Obj.token_ofToken _
  have hfinI := reidx_finite_of_small hI hIt
  have hfinJ : ∀ᶠ k in base j, ∀ a : α k, Finite (fv k a) := by
    by_contra hne
    have hex : ∀ᶠ k in base j, ∃ a : α k, ¬ Finite (fv k a) :=
      (((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
        (Eventually.of_forall fun k => Classical.em (∀ a : α k, Finite (fv k a)))).resolve_left hne).mono
        fun k hk => by push Not at hk; exact hk.imp fun _ ha => not_finite_iff_infinite.mpr ha
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hex
    let av : ∀ k, α (rr k) := fun k => (hrr k).choose
    let i0 : I := fromPayload I (GermKit.pay rr.stage av)
      ((GermKit.tok_pay _ _).trans ((GermKit.g_reidx rr α).trans hIt.symm))
    obtain ⟨r, iv, hiv, hWi⟩ := hW i0
    let m := rr.stage.joint r.stage
    let q0 := Reidx.grow (Stage.le_joint_left rr.stage r.stage)
    let q1 := Reidx.grow (Stage.le_joint_right rr.stage r.stage)
    have hpe : GermKit.pay m (fun k => av (q0 k)) = GermKit.pay m (fun k => iv (q1 k)) :=
      (GermKit.pay_reidx q0 av).trans ((payload_fromPayload _ _).symm.trans (hiv.trans (GermKit.pay_reidx q1 iv).symm))
    have hreq : (fun k => rr (q0 k)) =ᶠ[base m] (fun k => r (q1 k)) := by
      change ∀ᶠ w in full, rr (q0 (trim m w)) = r (q1 (trim m w))
      filter_upwards [q0.eqv, rr.eqv, q1.eqv, r.eqv] with w e1 e2 e3 e4
      rw [show q0 (trim m w) = trim rr.stage w from e1,
          show rr (trim rr.stage w) = trim j w from e2,
          show q1 (trim m w) = trim r.stage w from e3,
          show r (trim r.stage w) = trim j w from e4]
    have hWi_m : (W i0).ix.token = GermKit.g m (fun k => fv (rr (q0 k)) (av (q0 k))) := by
      rw [hWi, ← GermKit.g_reidx q1 (fun k => fv (r k) (iv k))]
      apply GermKit.geq.mpr
      filter_upwards [hreq, GermKit.geq.mp hpe] with k hk hdk
      have hcast : ∀ {s1 s2 : Sample} {x1 : α s1} {x2 : α s2},
          s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
        rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
      exact hcast hk.symm hdk.symm
    have hft := reidx_finite_of_small (W i0).small hWi_m
    obtain ⟨k, hk⟩ := hft.exists
    exact (hrr (q0 k)).choose_spec hk
  refine ⟨?_, ?_⟩
  · have h1 : GermKit.G.map Finite S.token =
        GermKit.g j (fun k => Finite (Σ a : α k, fv k a)) := by rw [hS]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
      (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    have heq : GermKit.g j (fun k => Finite (Σ a : α k, fv k a)) =
        GermKit.g j (fun _ => True) :=
      GermKit.geq.mpr ((hfinI.and hfinJ).mono fun k ⟨hi, hj⟩ => by
        let := hi; have : ∀ a, Finite (fv k a) := hj
        exact propext ⟨fun _ => trivial, fun _ => inferInstance⟩)
    exact congrArg Subtype.val (h1.trans (heq.trans hc.symm))
  · by_cases hem : ∀ᶠ k in base j, IsEmpty (α k)
    · have hc0 : hcard S = 0 := by
        rw [hcard_eq_germ hS]
        change germ j _ = std (0 : ℕ)
        rw [← germ_const j (0 : ℕ)]
        exact germ_eq.mpr (hem.mono fun k hk => by
          dsimp only
          have : IsEmpty (Σ a : α k, fv k a) := ⟨fun ⟨a, _⟩ => hk.elim a⟩
          simp)
      rw [hc0]
      have h0 : hnatToReal (0 : Hy ℕ) = 0 :=
        (hyMap_std (fun k : ℕ => (k : ℝ)) 0).trans (by rw [Nat.cast_zero]; rfl)
      rw [h0]; exact G.mod_zero
    · have hne : ∀ᶠ k in base j, Nonempty (α k) :=
        ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
          (Eventually.of_forall fun k => by
            by_cases h : Nonempty (α k)
            · exact Or.inr h
            · exact Or.inl (not_nonempty_iff.mp h))).resolve_left hem
      have hmax : ∀ᶠ k in base j, ∃ a : α k, ∀ b : α k, Nat.card (fv k b) ≤ Nat.card (fv k a) := by
        filter_upwards [hfinI, hne] with k hfk hnk
        let := hfk; let := hnk
        exact Finite.exists_max (fun b => Nat.card (fv k b))
      obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hmax
      let mv : ∀ k, α (rr k) := fun k => (hrr k).choose
      let i0 : I := fromPayload I (GermKit.pay rr.stage mv)
        ((GermKit.tok_pay _ _).trans ((GermKit.g_reidx rr α).trans hIt.symm))
      obtain ⟨r, iv, hiv, hWi⟩ := hW i0
      let m := rr.stage.joint r.stage
      let q0 := Reidx.grow (Stage.le_joint_left rr.stage r.stage)
      let q1 := Reidx.grow (Stage.le_joint_right rr.stage r.stage)
      have hpe : GermKit.pay m (fun k => mv (q0 k)) = GermKit.pay m (fun k => iv (q1 k)) :=
        (GermKit.pay_reidx q0 mv).trans ((payload_fromPayload _ _).symm.trans (hiv.trans (GermKit.pay_reidx q1 iv).symm))
      have hreq : (fun k => rr (q0 k)) =ᶠ[base m] (fun k => r (q1 k)) := by
        change ∀ᶠ w in full, rr (q0 (trim m w)) = r (q1 (trim m w))
        filter_upwards [q0.eqv, rr.eqv, q1.eqv, r.eqv] with w e1 e2 e3 e4
        rw [show q0 (trim m w) = trim rr.stage w from e1,
            show rr (trim rr.stage w) = trim j w from e2,
            show q1 (trim m w) = trim r.stage w from e3,
            show r (trim r.stage w) = trim j w from e4]
      have hWi_m : (W i0).ix.token = GermKit.g m (fun k => fv (rr (q0 k)) (mv (q0 k))) := by
        rw [hWi, ← GermKit.g_reidx q1 (fun k => fv (r k) (iv k))]
        apply GermKit.geq.mpr
        filter_upwards [hreq, GermKit.geq.mp hpe] with k hk hdk
        have hcast : ∀ {s1 s2 : Sample} {x1 : α s1} {x2 : α s2},
            s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
          rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
        exact hcast hk.symm hdk.symm
      have hcI : hcard I = germ m (fun k => Nat.card (α (rr (q0 k)))) :=
        (hcard_eq_germ hIt).trans (by
          apply (germEquiv ℕ).injective
          rw [show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _,
            show germEquiv ℕ (germ m _) = GermKit.g m _ from (germEquiv ℕ).apply_symm_apply _]
          exact ((GermKit.g_reidx q0 (fun k => Nat.card (α (rr k)))).trans
            (GermKit.g_reidx rr (fun k => Nat.card (α k)))).symm)
      have hcW : hcard (W i0).ix = germ m (fun k => Nat.card (fv (rr (q0 k)) (mv (q0 k)))) :=
        hcard_eq_germ hWi_m
      have hcS : hcard S = germ m (fun k => Nat.card (Σ a : α (rr (q0 k)), fv (rr (q0 k)) a)) :=
        (hcard_eq_germ hS).trans (by
          apply (germEquiv ℕ).injective
          rw [show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _,
            show germEquiv ℕ (germ m _) = GermKit.g m _ from (germEquiv ℕ).apply_symm_apply _]
          exact ((GermKit.g_reidx q0 (fun k => Nat.card (Σ a : α (rr k), fv (rr k) a))).trans
            (GermKit.g_reidx rr (fun k => Nat.card (Σ a : α k, fv k a)))).symm)
      have hle : hcard S ≤ hcard I * hcard (W i0).ix := by
        rw [hcS, hcI, hcW]
        change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) _ _)
        rw [hyMap₂_germ (· * ·) m]
        have hfinI_m : ∀ᶠ k in base m, Finite (α (rr (q0 k))) := by
          change ∀ᶠ w in full, Finite (α (trim j w)) at hfinI
          change ∀ᶠ w in full, Finite (α (rr (q0 (trim m w))))
          filter_upwards [hfinI, q0.eqv, rr.eqv] with w hw e1 e2
          rw [show q0 (trim m w) = trim rr.stage w from e1,
              show rr (trim rr.stage w) = trim j w from e2]; exact hw
        have hfinJ_m : ∀ᶠ k in base m, ∀ a : α (rr (q0 k)), Finite (fv (rr (q0 k)) a) := by
          change ∀ᶠ w in full, ∀ a : α (trim j w), Finite (fv (trim j w) a) at hfinJ
          change ∀ᶠ w in full, ∀ a : α (rr (q0 (trim m w))), Finite (fv (rr (q0 (trim m w))) a)
          filter_upwards [hfinJ, q0.eqv, rr.eqv] with w hw e1 e2
          rw [show q0 (trim m w) = trim rr.stage w from e1,
              show rr (trim rr.stage w) = trim j w from e2]; exact hw
        exact (hyPred₂_iff (· ≤ ·)).mpr ((hfinI_m.and hfinJ_m).mono fun k ⟨hfi, hfj⟩ => by
          let := Fintype.ofFinite (α (rr (q0 k)))
          letI : ∀ a, Fintype (fv (rr (q0 k)) a) := fun a => Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_sigma,
            Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          calc ∑ a : α (rr (q0 k)), Fintype.card (fv (rr (q0 k)) a)
              ≤ ∑ _a : α (rr (q0 k)), Fintype.card (fv (rr (q0 k)) (mv (q0 k))) :=
                Finset.sum_le_sum fun a _ => by
                  dsimp only [mv]
                  simpa only [Nat.card_eq_fintype_card] using (hrr (q0 k)).choose_spec a
            _ = Fintype.card (α (rr (q0 k))) * Fintype.card (fv (rr (q0 k)) (mv (q0 k))) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
      have hmod_prod : G.Mod (hnatToReal (hcard I * hcard (W i0).ix)) := by
        have hm : hnatToReal (hcard I * hcard (W i0).ix) =
            hnatToReal (hcard I) * hnatToReal (hcard (W i0).ix) := by
          rw [hcI, hcW]
          change hyMap (fun n : ℕ => (n : ℝ)) (hyMap₂ (· * ·) _ _) =
            hyMap₂ (· * ·) (hyMap (fun n : ℕ => (n : ℝ)) _) (hyMap (fun n : ℕ => (n : ℝ)) _)
          rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
          exact germ_eq.mpr (Eventually.of_forall fun k => Nat.cast_mul _ _)
        rw [hm]; exact G.mod_mul hI.card (W i0).small.card
      exact Scale.mod_hnatToReal_cast_le hle hmod_prod

/-- Hyperproduct wire (`Little.pi`). -/
def pi {G : Scale} {I : Obj.{0}} (W : I → Wire G) : Wire G :=
  if h : G.Small I ∧ FamilyInternal W then
    let j := h.2.choose
    let α := h.2.choose_spec.choose
    let fv := h.2.choose_spec.choose_spec.choose
    have hIt : I.token = GermKit.g j α := h.2.choose_spec.choose_spec.choose_spec.1
    have hW := h.2.choose_spec.choose_spec.choose_spec.2
    ⟨Obj.ofToken (GermKit.g j (fun k => Σ a : α k, fv k a)),
      familyInternal_small_sigma h.1 hIt hW⟩
  else ⟨fixed PUnit.{1}, ⟨by
    have h1 : GermKit.G.map Finite (fixed PUnit.{1}).token = GermKit.gc Prop (Finite PUnit.{1}) := rfl
    have heq : GermKit.gc Prop (Finite PUnit.{1}) = GermKit.gc Prop True :=
      GermKit.geq.mpr (Eventually.of_forall fun _ => propext ⟨fun _ => trivial, fun _ => inferInstance⟩)
    exact congrArg Subtype.val (h1.trans heq),
    by
      have hc : hcard (fixed PUnit.{1}) = 1 := by
        apply (germEquiv ℕ).injective
        rw [hcard, (germEquiv ℕ).apply_symm_apply]
        change GermKit.gc ℕ (Nat.card PUnit.{1}) = GermKit.gc ℕ 1
        exact GermKit.geq.mpr (Eventually.of_forall fun _ => Nat.card_unique)
      rw [hc]
      have h1 : hnatToReal (1 : Hy ℕ) = 1 :=
        (hyMap_std (fun k : ℕ => (k : ℝ)) 1).trans (by rw [Nat.cast_one]; rfl)
      rw [h1]; exact G.mod_one⟩⟩

end Little

end Conjectures.Bsd.OraclePlateProof.HX

end H03aWireAndSigma
-- ===== end Conjectures.Bsd.OraclePlateProof.H03aWireAndSigma =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.H03bLittleSig =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Little.slot`, `Little.splitSlot`, `Little.Arr` operations, `Little.knobs`,
`Little.sig`, `Coherent`, and `CoherentExt` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/{LittleIndex,LittleOps,LittleSig}.lean
-/

noncomputable section H03bLittleSig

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

/-! ## 1. `slot`, `splitSlot`, and Internal Arrow Helpers for `Little.pi` -/

private theorem pi_ix_eq {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) :
    (pi W).ix = Obj.ofToken (GermKit.g hW.choose (fun k =>
      Σ a : hW.choose_spec.choose k, hW.choose_spec.choose_spec.choose k a)) := by
  have hh : G.Small I ∧ FamilyInternal W := ⟨hI, hW⟩
  rw [pi, dite_eq_left hh]

private theorem pi_tok {I : Obj.{0}} (hI : G.Small I) {W : I → Wire G}
    (hW : FamilyInternal W) :
    (pi W).ix.token = GermKit.g hW.choose (fun k =>
      Σ a : hW.choose_spec.choose k, hW.choose_spec.choose_spec.choose k a) := by
  rw [pi_ix_eq hI hW, Obj.token_ofToken]

/-- Internal inclusion of component `i`'s index object into `(pi W).ix`. -/
def slotArr {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) (i : I) : Arr (W i).ix (pi W).ix := by
  let j := hW.choose
  let α := hW.choose_spec.choose
  let fv := hW.choose_spec.choose_spec.choose
  have hWi := hW.choose_spec.choose_spec.choose_spec.2 i
  let r := hWi.choose
  let iv := hWi.choose_spec.choose
  have hWt : (W i).ix.token = GermKit.g r.stage (fun k => fv (r k) (iv k)) :=
    hWi.choose_spec.choose_spec.2
  have hPt : (pi W).ix.token = GermKit.g r.stage (fun k => Σ a : α (r k), fv (r k) a) :=
    (pi_tok hI hW).trans (GermKit.g_reidx r (fun k => Σ a : α k, fv k a)).symm
  have hF : (Arr (W i).ix (pi W).ix).token =
      GermKit.g r.stage (fun k => fv (r k) (iv k) → Σ a : α (r k), fv (r k) a) := by
    rw [Arr, obj₂, Obj.token_ofToken, hWt, hPt]; rfl
  exact fromPayload (Arr (W i).ix (pi W).ix)
    (GermKit.pay r.stage (fun k x => (⟨iv k, x⟩ : Σ a : α (r k), fv (r k) a)))
    ((GermKit.tok_pay _ _).trans hF.symm)

def slot {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) (i : I) (x : (W i).ix) : (pi W).ix :=
  ieval (slotArr hI W hW i) x

theorem slot_payload {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) (i : I) (x : (W i).ix) :
    ∃ (r : Reidx hW.choose) (iv : ∀ k, hW.choose_spec.choose (r k))
      (rx : Reidx r.stage)
      (xv : ∀ k, hW.choose_spec.choose_spec.choose (r (rx k)) (iv (rx k))),
      payload i = GermKit.pay r.stage iv ∧
      payload x = GermKit.pay rx.stage xv ∧
      payload (slot hI W hW i x) =
        GermKit.pay rx.stage (fun k => (⟨iv (rx k), xv k⟩ :
          Σ a : hW.choose_spec.choose (r (rx k)),
            hW.choose_spec.choose_spec.choose (r (rx k)) a)) := by
  let j := hW.choose
  let α := hW.choose_spec.choose
  let fv := hW.choose_spec.choose_spec.choose
  have hWi := hW.choose_spec.choose_spec.choose_spec.2 i
  let r := hWi.choose
  let iv := hWi.choose_spec.choose
  have hpi : payload i = GermKit.pay r.stage iv := hWi.choose_spec.choose_spec.1
  have hWt : (W i).ix.token = GermKit.g r.stage (fun k => fv (r k) (iv k)) :=
    hWi.choose_spec.choose_spec.2
  have hPt : (pi W).ix.token = GermKit.g r.stage (fun k => Σ a : α (r k), fv (r k) a) :=
    (pi_tok hI hW).trans (GermKit.g_reidx r (fun k => Σ a : α k, fv k a)).symm
  let px := GermKit.exists_pay ((tok_payload x).trans hWt)
  let rx := px.choose; let xv := px.choose_spec.choose
  have hpx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  let idr : Reidx r.stage := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have hev := ieval_spec (slotArr hI W hW i) x hWt hPt
    (rf := idr) (payload_fromPayload _ _) (rx := rx) hpx
  exact ⟨r, iv, rx, xv, hpi, hpx, hev⟩

theorem slot_cases {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) (z : (pi W).ix) :
    ∃ (i : I) (x : (W i).ix), z = slot hI W hW i x := by
  let j := hW.choose
  let α := hW.choose_spec.choose
  let fv := hW.choose_spec.choose_spec.choose
  have hIt : I.token = GermKit.g j α := hW.choose_spec.choose_spec.choose_spec.1
  have hPt := pi_tok hI hW
  let pz := GermKit.exists_pay ((tok_payload z).trans hPt)
  let rz := pz.choose; let zv := pz.choose_spec.choose
  have hzp : payload z = GermKit.pay rz.stage zv := pz.choose_spec.choose_spec.symm
  let iv0 : ∀ k, α (rz k) := fun k => (zv k).1
  let i : I := fromPayload I (GermKit.pay rz.stage iv0)
    ((GermKit.tok_pay _ _).trans ((GermKit.g_reidx rz α).trans hIt.symm))
  have hWi := hW.choose_spec.choose_spec.choose_spec.2 i
  let r := hWi.choose; let iv := hWi.choose_spec.choose
  have hpi : payload i = GermKit.pay r.stage iv := hWi.choose_spec.choose_spec.1
  have hWt : (W i).ix.token = GermKit.g r.stage (fun k => fv (r k) (iv k)) :=
    hWi.choose_spec.choose_spec.2
  let m := rz.stage.joint r.stage
  let q0 := Reidx.grow (Stage.le_joint_left rz.stage r.stage)
  let q1 := Reidx.grow (Stage.le_joint_right rz.stage r.stage)
  have hreq : (fun k => rz (q0 k)) =ᶠ[base m] (fun k => r (q1 k)) := by
    change ∀ᶠ w in full, rz (q0 (trim m w)) = r (q1 (trim m w))
    filter_upwards [q0.eqv, rz.eqv, q1.eqv, r.eqv] with w e1 e2 e3 e4
    rw [show q0 (trim m w) = trim rz.stage w from e1,
        show rz (trim rz.stage w) = trim j w from e2,
        show q1 (trim m w) = trim r.stage w from e3,
        show r (trim r.stage w) = trim j w from e4]
  have hpe_i : GermKit.pay m (fun k => iv0 (q0 k)) = GermKit.pay m (fun k => iv (q1 k)) :=
    (GermKit.pay_reidx q0 iv0).trans ((payload_fromPayload _ _).symm.trans (hpi.trans (GermKit.pay_reidx q1 iv).symm))
  have hcast_eq : ∀ᶠ k in base m, fv (rz (q0 k)) (zv (q0 k)).1 = fv (r (q1 k)) (iv (q1 k)) := by
    filter_upwards [hreq, GermKit.geq.mp hpe_i] with k hk hdk
    have hc : ∀ {s1 s2 : Sample} {x1 : α s1} {x2 : α s2},
        s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
      rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
    exact hc hk hdk
  obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hcast_eq
  let xv : ∀ k, fv (r (q1 (rr k))) (iv (q1 (rr k))) :=
    fun k => cast (hrr k) (zv (q0 (rr k))).2
  let x : (W i).ix := fromPayload (W i).ix (GermKit.pay rr.stage xv)
    ((GermKit.tok_pay _ _).trans
      ((GermKit.g_reidx rr (fun k => fv (r (q1 k)) (iv (q1 k)))).trans
        ((GermKit.g_reidx q1 (fun k => fv (r k) (iv k))).trans hWt.symm)))
  refine ⟨i, x, ?_⟩
  obtain ⟨r', iv', rx', xv', hpi', hpx', hsl⟩ := slot_payload hI W hW i x
  apply payload_inj
  let m2 := rz.stage.joint rx'.stage
  let p0 := Reidx.grow (Stage.le_joint_left rz.stage rx'.stage)
  let p1 := Reidx.grow (Stage.le_joint_right rz.stage rx'.stage)
  let m3 := m2.joint rr.stage
  let t0 := Reidx.grow (Stage.le_joint_left m2 rr.stage)
  let t1 := Reidx.grow (Stage.le_joint_right m2 rr.stage)
  refine hzp.trans ((GermKit.pay_reidx (p0.comp t0) zv).symm.trans ?_)
  refine Eq.trans ?_ ((GermKit.pay_reidx (p1.comp t0)
    (fun k => (⟨iv' (rx' k), xv' k⟩ : Σ a : α (r' (rx' k)), fv (r' (rx' k)) a))).trans hsl.symm)
  have hreq1 : (fun k => rz (p0 (t0 k))) =ᶠ[base m3] (fun k => r' (rx' (p1 (t0 k)))) := by
    change ∀ᶠ w in full, rz (p0 (t0 (trim m3 w))) = r' (rx' (p1 (t0 (trim m3 w))))
    filter_upwards [t0.eqv, p0.eqv, rz.eqv, p1.eqv, rx'.eqv, r'.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show t0 (trim m3 w) = trim m2 w from e1,
        show p0 (trim m2 w) = trim rz.stage w from e2,
        show rz (trim rz.stage w) = trim j w from e3,
        show p1 (trim m2 w) = trim rx'.stage w from e4,
        show rx' (trim rx'.stage w) = trim r'.stage w from e5,
        show r' (trim r'.stage w) = trim j w from e6]
  have hreq2 : (fun k => rz (q0 (rr (t1 k)))) =ᶠ[base m3] (fun k => rz (p0 (t0 k))) := by
    change ∀ᶠ w in full, rz (q0 (rr (t1 (trim m3 w)))) = rz (p0 (t0 (trim m3 w)))
    filter_upwards [t1.eqv, rr.eqv, q0.eqv, t0.eqv, p0.eqv] with w e1 e2 e3 e4 e5
    rw [show t1 (trim m3 w) = trim rr.stage w from e1,
        show rr (trim rr.stage w) = trim m w from e2,
        show q0 (trim m w) = trim rz.stage w from e3,
        show t0 (trim m3 w) = trim m2 w from e4,
        show p0 (trim m2 w) = trim rz.stage w from e5]
  have hreq3 : (fun k => r (q1 (rr (t1 k)))) =ᶠ[base m3] (fun k => r' (rx' (p1 (t0 k)))) := by
    change ∀ᶠ w in full, r (q1 (rr (t1 (trim m3 w)))) = r' (rx' (p1 (t0 (trim m3 w))))
    filter_upwards [t1.eqv, rr.eqv, q1.eqv, r.eqv, t0.eqv, p1.eqv, rx'.eqv, r'.eqv] with w e1 e2 e3 e4 e5 e6 e7 e8
    rw [show t1 (trim m3 w) = trim rr.stage w from e1,
        show rr (trim rr.stage w) = trim m w from e2,
        show q1 (trim m w) = trim r.stage w from e3,
        show r (trim r.stage w) = trim j w from e4,
        show t0 (trim m3 w) = trim m2 w from e5,
        show p1 (trim m2 w) = trim rx'.stage w from e6,
        show rx' (trim rx'.stage w) = trim r'.stage w from e7,
        show r' (trim r'.stage w) = trim j w from e8]
  have hpe_iv : GermKit.pay m3 (fun k => iv (q1 (rr (t1 k)))) =
      GermKit.pay m3 (fun k => iv' (rx' (p1 (t0 k)))) :=
    (GermKit.pay_reidx (q1.comp (rr.comp t1)) iv).trans
      ((hpi.symm.trans hpi').trans (GermKit.pay_reidx (rx'.comp (p1.comp t0)) iv').symm)
  have hpe_xv : GermKit.pay m3 (fun k => xv (t1 k)) =
      GermKit.pay m3 (fun k => xv' (p1 (t0 k))) :=
    (GermKit.pay_reidx t1 xv).trans
      ((payload_fromPayload _ _).symm.trans (hpx'.trans (GermKit.pay_reidx (p1.comp t0) xv').symm))
  have hpe_z : GermKit.pay m3 (fun k => zv (q0 (rr (t1 k)))) =
      GermKit.pay m3 (fun k => zv (p0 (t0 k))) :=
    (GermKit.pay_reidx (q0.comp (rr.comp t1)) zv).trans
      (GermKit.pay_reidx (p0.comp t0) zv).symm
  have hrz_r : (fun k => rz (q0 (rr (t1 k)))) =ᶠ[base m3] (fun k => r (q1 (rr (t1 k)))) := by
    change ∀ᶠ w in full, rz (q0 (rr (t1 (trim m3 w)))) = r (q1 (rr (t1 (trim m3 w))))
    filter_upwards [t1.eqv, rr.eqv, q0.eqv, rz.eqv, q1.eqv, r.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show t1 (trim m3 w) = trim rr.stage w from e1,
        show rr (trim rr.stage w) = trim m w from e2,
        show q0 (trim m w) = trim rz.stage w from e3,
        show rz (trim rz.stage w) = trim j w from e4,
        show q1 (trim m w) = trim r.stage w from e5,
        show r (trim r.stage w) = trim j w from e6]
  have hpe_i3 : GermKit.pay m3 (fun k => iv0 (q0 (rr (t1 k)))) =
      GermKit.pay m3 (fun k => iv (q1 (rr (t1 k)))) :=
    (GermKit.pay_reidx (q0.comp (rr.comp t1)) iv0).trans
      ((payload_fromPayload _ _).symm.trans (hpi.trans (GermKit.pay_reidx (q1.comp (rr.comp t1)) iv).symm))
  apply GermKit.geq.mpr
  filter_upwards [hrz_r, hreq3, GermKit.geq.mp hpe_i3, GermKit.geq.mp hpe_iv, GermKit.geq.mp hpe_xv,
    GermKit.geq.mp hpe_z] with k hrz_k h3 hi0 hi hx hz
  have hcast_sig : ∀ {s1 s2 : Sample} {z : Σ a : α s1, fv s1 a} {x1 : α s2} {y1 : fv s2 x1},
      s1 = s2 →
      (⟨α s1, z.1⟩ : GermKit.D.{0}) = ⟨α s2, x1⟩ →
      (⟨fv s1 z.1, z.2⟩ : GermKit.D.{0}) = ⟨fv s2 x1, y1⟩ →
      (⟨Σ a : α s1, fv s1 a, z⟩ : GermKit.D.{0}) = ⟨Σ a : α s2, fv s2 a, ⟨x1, y1⟩⟩ := by
    rintro s1 s2 ⟨a, b⟩ x1 y1 rfl ha hb
    have hax : a = x1 := GermKit.dyn_inj ha
    subst hax
    have hby : b = y1 := GermKit.dyn_inj hb
    subst hby; rfl
  have hxk : (⟨fv (rz (q0 (rr (t1 k)))) (zv (q0 (rr (t1 k)))).1, (zv (q0 (rr (t1 k)))).2⟩ : GermKit.D.{0}) =
      ⟨fv (r (q1 (rr (t1 k)))) (iv (q1 (rr (t1 k)))), xv (t1 k)⟩ :=
    (GermKit.D.mk.injEq ..).mpr ⟨hrr (t1 k), (cast_heq ..).symm⟩
  exact hz.symm.trans (hcast_sig (hrz_k.trans h3) (hi0.trans hi) (hxk.trans hx))

theorem slot_inj_eq {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) {i1 i2 : I} {x1 : (W i1).ix} {x2 : (W i2).ix}
    (he : slot hI W hW i1 x1 = slot hI W hW i2 x2) :
    i1 = i2 := by
  let j := hW.choose
  let α := hW.choose_spec.choose
  let fv := hW.choose_spec.choose_spec.choose
  obtain ⟨r1, iv1, rx1, xv1, hpi1, _, hs1⟩ := slot_payload hI W hW i1 x1
  obtain ⟨r2, iv2, rx2, xv2, hpi2, _, hs2⟩ := slot_payload hI W hW i2 x2
  let m := rx1.stage.joint rx2.stage
  let q1 := Reidx.grow (Stage.le_joint_left rx1.stage rx2.stage)
  let q2 := Reidx.grow (Stage.le_joint_right rx1.stage rx2.stage)
  have hpe : GermKit.pay m (fun k => (⟨iv1 (rx1 (q1 k)), xv1 (q1 k)⟩ :
        Σ a : α (r1 (rx1 (q1 k))), fv (r1 (rx1 (q1 k))) a)) =
      GermKit.pay m (fun k => (⟨iv2 (rx2 (q2 k)), xv2 (q2 k)⟩ :
        Σ a : α (r2 (rx2 (q2 k))), fv (r2 (rx2 (q2 k))) a)) :=
    (GermKit.pay_reidx q1 _).trans ((hs1.symm.trans ((congrArg payload he).trans hs2)).trans (GermKit.pay_reidx q2 _).symm)
  have hreq : (fun k => r1 (rx1 (q1 k))) =ᶠ[base m] (fun k => r2 (rx2 (q2 k))) := by
    change ∀ᶠ w in full, r1 (rx1 (q1 (trim m w))) = r2 (rx2 (q2 (trim m w)))
    filter_upwards [q1.eqv, rx1.eqv, r1.eqv, q2.eqv, rx2.eqv, r2.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show q1 (trim m w) = trim rx1.stage w from e1,
        show rx1 (trim rx1.stage w) = trim r1.stage w from e2,
        show r1 (trim r1.stage w) = trim j w from e3,
        show q2 (trim m w) = trim rx2.stage w from e4,
        show rx2 (trim rx2.stage w) = trim r2.stage w from e5,
        show r2 (trim r2.stage w) = trim j w from e6]
  apply payload_inj
  rw [hpi1, hpi2, ← GermKit.pay_reidx (rx1.comp q1) iv1, ← GermKit.pay_reidx (rx2.comp q2) iv2]
  apply GermKit.geq.mpr
  filter_upwards [hreq, GermKit.geq.mp hpe] with k hk hdk
  have hfst : ∀ {s1 s2 : Sample} {a1 : α s1} {b1 : fv s1 a1} {a2 : α s2} {b2 : fv s2 a2},
      s1 = s2 →
      (⟨Σ a : α s1, fv s1 a, ⟨a1, b1⟩⟩ : GermKit.D.{0}) = ⟨Σ a : α s2, fv s2 a, ⟨a2, b2⟩⟩ →
      (⟨α s1, a1⟩ : GermKit.D.{0}) = ⟨α s2, a2⟩ := by
    rintro s1 s2 a1 b1 a2 b2 rfl hd
    have hze := GermKit.dyn_inj hd
    cases hze; rfl
  exact hfst hk hdk

theorem slot_ne {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) {i1 i2 : I} (hne : i1 ≠ i2)
    (x1 : (W i1).ix) (x2 : (W i2).ix) :
    slot hI W hW i1 x1 ≠ slot hI W hW i2 x2 :=
  fun he => hne (slot_inj_eq hI W hW he)

theorem slot_inj {I : Obj.{0}} (hI : G.Small I) (W : I → Wire G)
    (hW : FamilyInternal W) (i : I) {x1 x2 : (W i).ix}
    (he : slot hI W hW i x1 = slot hI W hW i x2) : x1 = x2 := by
  let j := hW.choose
  let α := hW.choose_spec.choose
  let fv := hW.choose_spec.choose_spec.choose
  obtain ⟨r1, iv1, rx1, xv1, hpi1, hpx1, hs1⟩ := slot_payload hI W hW i x1
  obtain ⟨r2, iv2, rx2, xv2, hpi2, hpx2, hs2⟩ := slot_payload hI W hW i x2
  let m := rx1.stage.joint rx2.stage
  let q1 := Reidx.grow (Stage.le_joint_left rx1.stage rx2.stage)
  let q2 := Reidx.grow (Stage.le_joint_right rx1.stage rx2.stage)
  have hpe : GermKit.pay m (fun k => (⟨iv1 (rx1 (q1 k)), xv1 (q1 k)⟩ :
        Σ a : α (r1 (rx1 (q1 k))), fv (r1 (rx1 (q1 k))) a)) =
      GermKit.pay m (fun k => (⟨iv2 (rx2 (q2 k)), xv2 (q2 k)⟩ :
        Σ a : α (r2 (rx2 (q2 k))), fv (r2 (rx2 (q2 k))) a)) :=
    (GermKit.pay_reidx q1 _).trans ((hs1.symm.trans ((congrArg payload he).trans hs2)).trans (GermKit.pay_reidx q2 _).symm)
  have hreq : (fun k => r1 (rx1 (q1 k))) =ᶠ[base m] (fun k => r2 (rx2 (q2 k))) := by
    change ∀ᶠ w in full, r1 (rx1 (q1 (trim m w))) = r2 (rx2 (q2 (trim m w)))
    filter_upwards [q1.eqv, rx1.eqv, r1.eqv, q2.eqv, rx2.eqv, r2.eqv] with w e1 e2 e3 e4 e5 e6
    rw [show q1 (trim m w) = trim rx1.stage w from e1,
        show rx1 (trim rx1.stage w) = trim r1.stage w from e2,
        show r1 (trim r1.stage w) = trim j w from e3,
        show q2 (trim m w) = trim rx2.stage w from e4,
        show rx2 (trim rx2.stage w) = trim r2.stage w from e5,
        show r2 (trim r2.stage w) = trim j w from e6]
  apply payload_inj
  rw [hpx1, hpx2, ← GermKit.pay_reidx q1 xv1, ← GermKit.pay_reidx q2 xv2]
  apply GermKit.geq.mpr
  filter_upwards [hreq, GermKit.geq.mp hpe] with k hk hdk
  have hsnd : ∀ {s1 s2 : Sample} {a1 : α s1} {b1 : fv s1 a1} {a2 : α s2} {b2 : fv s2 a2},
      s1 = s2 →
      (⟨Σ a : α s1, fv s1 a, ⟨a1, b1⟩⟩ : GermKit.D.{0}) = ⟨Σ a : α s2, fv s2 a, ⟨a2, b2⟩⟩ →
      (⟨fv s1 a1, b1⟩ : GermKit.D.{0}) = ⟨fv s2 a2, b2⟩ := by
    rintro s1 s2 a1 b1 a2 b2 rfl hd
    have hze := GermKit.dyn_inj hd
    cases hze; rfl
  exact hsnd hk hdk

end Conjectures.Bsd.OraclePlateProof.HX.Little

end H03bLittleSig
-- ===== end Conjectures.Bsd.OraclePlateProof.H03bLittleSig =====
