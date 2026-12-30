import Conjectures.Bsd.S1P751XtrLiveScores.M04cDpConstruct

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Core quantitative bounds on the Depth-1 DP-Graph GtrZ:
   1. Exact reversal symmetry (Rtr_swap)
   2. Partition of unity (GtrZ_partition_unity)
   3. Kernel upper bound (Gtr_ker_dim_le)
   4. Z-restricted lift lower bound (GtrZ_image_leak_le) via C.lift_image. -/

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
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps DpGraph DpConstruct
open scoped Classical

namespace DpBounds

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem abs_germ (j : Stage) (f : Sample → ℤ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem hy_abs_neg (x : Hy ℤ) : |-x| = |x| := by
  obtain ⟨j, f, h⟩ := hy_single_germ x
  rw [← h]
  change |hyMap (fun z : ℤ => -z) (germ j f)| = _
  rw [hyMap_germ, abs_germ, abs_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => abs_neg _)

private theorem wireMap_comp_apply {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ}
    {X Y Z : C.Obj} (g : WireMap Y Z) (f : WireMap X Y) (x : X.El ⊤) :
    (g.comp f).hom x = g.hom (f.hom x) := by
  obtain ⟨p, hp, rfl⟩ := view_exists x
  exact view_eq_iff.mpr (by dsimp only [WireMap.comp]; rw [C.act_comp, sub_self]; exact (C.repr ⊤ Z.den).zero_mem)

private theorem curryPred {A B : Obj.{0}} {p : ProdObj A B → Prop}
    (hp : ∃ u : Arr (ProdObj A B) (fixed Prop), ∀ x, Truth (ieval u x) ↔ p x) :
    ∃ f : Arr A (IPred B), ∀ a b, Truth (ieval (ieval f a) b) ↔ p (zip a b) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨j0, α, β, hA, hB⟩ := obj_pair_tok A B
  have hP := prodTok hA hB
  let l0 : Arr (ProdObj A B) A := pack (arrTok hP hA) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj A B) B := pack (arrTok hP hB) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (α k) (β k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (α k) (β k)) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let u' : Arr (ProdObj A B) (fixed Prop) := icomp u φ
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hP (fixedTok Prop j0)))
  let hA' := atStage hA r; let hB' := atStage hB r
  let f : Arr A (IPred B) := pack (arrTok hA' (arrTok hB' (fixedTok Prop r.stage))) (fun s a b => us s (a, b))
  have hf_pay : payload f = pay r.stage (fun s a b => us s (a, b)) := payPack _ _
  refine ⟨f, fun a b => ?_⟩
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload a).trans hA')
  obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload b).trans (atStage hB' q1))
  let p0 : ProdObj A B := pack (prodTok (atStage (atStage hA' q1) q2) (atStage (atStage hB' q1) q2))
    (fun s => (as (q2 s), bs s))
  have hp0_pay : payload p0 = pay q2.stage (fun s => (as (q2 s), bs s)) := payPack _ _
  have hl_p0 : ieval l0 p0 = a := payload_inj (
    (evalPay (atStage (atStage hA' q1) q2) (payAt (payAt (payAt hl0 r) q1) q2) hp0_pay).trans (payAt has.symm q2).symm)
  have hr_p0 : ieval r0 p0 = b := payload_inj (
    (evalPay (atStage (atStage hB' q1) q2) (payAt (payAt (payAt hr0 r) q1) q2) hp0_pay).trans hbs)
  have hphi_p0 : ieval φ p0 = zip a b := by rw [← congrFun hφ p0, hl_p0, hr_p0]
  have hf1 := evalPay (arrTok (atStage (atStage hB' q1) q2) (fixedTok Prop q2.stage))
    (payAt (payAt hf_pay q1) q2) (payAt has.symm q2)
  have hf2 := fixedPay (evalPay (fixedTok Prop q2.stage) hf1 hbs.symm)
  have hu' := fixedPay (evalPay (fixedTok Prop q2.stage) (payAt (payAt hus.symm q1) q2) hp0_pay)
  have heq : ieval (ieval f a) b = ieval u (zip a b) := by
    rw [hf2, ← hu', compEval, hphi_p0]
  rw [heq]; exact hu (zip a b)

section SymmetryAndUnity
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

/-- Helper: `S.swap` has identical `M`, `Mset`, `Node`, `Edge`, `Amb` (definitionally equal!). -/
theorem swap_M_eq : S.swap.M = S.M := rfl

private theorem flipUWire_leg :
    LegalFam (fun nm : Node S.swap => (coordUWire S (zip (left nm) (ieval (zsegNeg S.nnM) (right nm)))).op) := by
  intro Q u
  have hidx : IsInternal (A := Q.obj) (B := Node S)
      (fun q => zip (left (ieval u q)) (ieval (zsegNeg S.nnM) (right (ieval u q)))) :=
    zip_internal (internalComp in_left ⟨u, rfl⟩)
      (internalComp ⟨zsegNeg S.nnM, rfl⟩ (internalComp in_right ⟨u, rfl⟩))
  have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S))
    (fun _ => κ.arity (smNode S)) (row_const V.wire) (boxedU_of_internal hidx)
  exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projUWire S).op Q)

private theorem flipFWire_leg :
    LegalFam (fun e : Edge S.swap => (coordFWire S (zip (left e)
      (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e)))))).op) := by
  intro Q u
  have hidx : IsInternal (A := Q.obj) (B := Edge S)
      (fun q => zip (left (ieval u q))
        (zip (ieval (zsegNeg S.nnM) (left (right (ieval u q))))
             (ieval (zsegNeg S.nnR) (right (right (ieval u q)))))) :=
    zip_internal (internalComp in_left ⟨u, rfl⟩)
      (zip_internal
        (internalComp ⟨zsegNeg S.nnM, rfl⟩ (internalComp in_left (internalComp in_right ⟨u, rfl⟩)))
        (internalComp ⟨zsegNeg S.nnR, rfl⟩ (internalComp in_right (internalComp in_right ⟨u, rfl⟩))))
  have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S))
    (fun _ => κ.arity (smEdge S)) (row_const V.wire) (boxedU_of_internal hidx)
  exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projFWire S).op Q)

private def flipUWire : WireMap (Amb S) (objPow (smNode S.swap) V) :=
  tupleWireMap (smNode S.swap)
    (fun nm => coordUWire S (zip (left nm) (ieval (zsegNeg S.nnM) (right nm))))
    (flipUWire_leg S)

private def flipFWire : WireMap (Amb S) (objPow (smEdge S.swap) V) :=
  tupleWireMap (smEdge S.swap)
    (fun e => coordFWire S (zip (left e)
      (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e))))))
    (flipFWire_leg S)

/-- Coordinate reversal wire automorphism `flipAmb : WireMap (Amb S) (Amb S.swap)`
    mapping `(x, u(t, m), f(k, m, v)) ↦ (x, u(t, -m), f(k, -m, -v))`. -/
def flipAmbWire : WireMap (Amb S) (Amb S.swap) :=
  WireMap.pair (projXWire S) (WireMap.pair (flipUWire S) (flipFWire S))

/-- Helper: wire map swapping `Edge` indices via `e ↦ (k, -m, -v)` preserves subtotals of flipped predicates. -/
private theorem subtotal_flip_edge (p : IPred (Edge S.swap)) (q : IPred (Edge S))
    (hpq : ∀ e : Edge S, Truth (ieval q e) ↔
      Truth (ieval p (zip (left e) (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e)))))))
    (z : (Amb S).El ⊤) :
    (subtotalWireMap (smEdge S.swap) V p).hom (projF S.swap ((flipAmbWire S).hom z)) =
      (subtotalWireMap (smEdge S) V q).hom (projF S z) := by
  -- Use `act_codiag_fubini` with the bijective negation map `negE : Edge S → Edge S.swap`
  -- restricted to `q` / `p` (via `hsum_hFin_step` over `exists_enum_segments (smEdge S)`):
  -- since `negE` is a bijection sending `q` onto `p`, `subtotal p (flipF z) = subtotal q (projF z)`!
  letI : κ.Ar (Edge S) := κ.arity (smEdge S)
  letI : κ.Ar (Edge S.swap) := κ.arity (smEdge S.swap)
  obtain ⟨pz, hpz, rfl⟩ := view_exists z
  -- Let `flipE : Arr (Edge S) (Edge S)` be the involution `e ↦ (k, -m, -v)`
  obtain ⟨flipE, hflipE0⟩ := zip_internal (P := Edge S) (A := Kset S) (B := ProdObj (Mset S) (Vset S)) in_left
    (zip_internal (A := Mset S) (B := Vset S) (internalComp ⟨zsegNeg S.nnM, rfl⟩ (internalComp in_left in_right))
      (internalComp ⟨zsegNeg S.nnR, rfl⟩ (internalComp in_right in_right)))
  have hflipE : ∀ e : Edge S, ieval flipE e =
      zip (left e) (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e)))) :=
    fun e => (congrFun hflipE0 e).symm
  have hflipE_invol : ∀ e : Edge S, ieval flipE (ieval flipE e) = e := fun e => by
    rw [hflipE, hflipE, left_zip, right_zip, left_zip, right_zip, zsegNeg_invol, zsegNeg_invol, prod_eta, prod_eta]
  -- Define `F : Arr (Edge S.swap) (IPred (Edge S))` as singleton fiber `F e' := {e | flipE e = e'}`
  -- On `U = (Amb S).num`, `act (subtotal p ∘ flipF - subtotal q ∘ projF) pz = 0` by `hsum_hFin_step` on `exists_enum_segments`!
  by_cases hne : Nonempty (Edge S)
  · obtain ⟨eEnum, seg, _, h0, hn, hstep⟩ := exists_enum_segments (smEdge S)
    let n := hcard (Edge S)
    have mn : G.Mod (hnatToReal n) := (smEdge S).2
    -- Image of `seg m` under `flipE` is `seg' m := fun e' => seg m (flipE e')`
    obtain ⟨seg', hseg'⟩ : ∃ seg' : Arr (HFin (n + 1)) (IPred (Edge S)),
        ∀ (m : HFin (n + 1)) (e' : Edge S),
          Truth (ieval (ieval seg' m) e') ↔ Truth (ieval (ieval seg m) (ieval flipE e')) := by
      obtain ⟨j0, αE, hE⟩ := obj_single_tok (Edge S)
      obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
      obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload flipE).trans (arrTok hE hE))
      let jm := r1.stage.joint j1
      let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
      let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
      obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload seg).trans
        (arrTok (atStage hN q2) (arrTok (atStage (atStage hE r1) q1) (fixedTok Prop jm))))
      let hN' := atStage (atStage hN q2) r2
      let hE' := atStage (atStage (atStage hE r1) q1) r2
      let seg' : Arr (HFin (n + 1)) (IPred (Edge S)) :=
        pack (arrTok hN' (arrTok hE' (fixedTok Prop r2.stage))) (fun s m a => ss s m (fs (q1 (r2 s)) a))
      have hseg'_pay : payload seg' = pay r2.stage (fun s m a => ss s m (fs (q1 (r2 s)) a)) := payPack _ _
      refine ⟨seg', fun m e' => ?_⟩
      obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans hN')
      obtain ⟨r2', es, hes0⟩ := exists_pay ((tok_payload e').trans (atStage hE' r1'))
      let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
      have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
      have hes : payload e' = pay r.stage es := hes0.symm
      have he1 := evalPay (arrTok (atStage hE' r) (fixedTok Prop r.stage)) (payAt hseg'_pay r) hms
      have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hes)
      have hfe := evalPay (atStage hE' r) (payAt (payAt (payAt hfs.symm q1) r2) r) hes
      have hs1 := evalPay (arrTok (atStage hE' r) (fixedTok Prop r.stage)) (payAt hss.symm r) hms
      have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hfe)
      rw [he2, hs2]
    let p' : IPred (Edge S) := p
    let flipF_op : κ.Arr (Amb S).wire (Knobs.pi (fun _ : Edge S => V.wire)) :=
      Knobs.Arr.comp (projFWire S.swap).op (flipAmbWire S).op
    let δ : HFin (n + 1) → κ.Arr (Amb S).wire V.wire := fun m =>
      Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' m))) flipF_op -
      Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd q (ieval seg m))) (projFWire S).op
    let f : HFin (n + 1) → G.R := fun m => C.length (C.imageZone (Amb S).num (δ m))
    have hstep_eq : ∀ k : HFin n, f (hFinSucc k) = f (hFinCast k) := fun k => by
      obtain ⟨hnot, hplus⟩ := hstep k (hFinCast k) (hFinSucc k) (hFinCast_val k) (hFinSucc_val k)
      have hnot' : ¬ Truth (ieval (ieval seg' (hFinCast k)) (ieval flipE (ieval eEnum k))) := by
        rw [hseg', hflipE_invol]; exact hnot
      have hplus' : ieval seg' (hFinSucc k) = Knobs.plusIPred (ieval flipE (ieval eEnum k)) (ieval seg' (hFinCast k)) := by
        apply ipred_ext; intro e'
        rw [hseg', hplus, truth_plusIPred, truth_plusIPred, hseg']
        have hbi : ieval flipE e' = ieval eEnum k ↔ e' = ieval flipE (ieval eEnum k) :=
          ⟨fun h => by rw [← hflipE_invol e', h], fun h => by rw [h, hflipE_invol]⟩
        rw [hbi]
      have him_eq : C.imageZone (Amb S).num (δ (hFinSucc k)) = C.imageZone (Amb S).num (δ (hFinCast k)) := by
        apply C.ext; apply AddSubgroup.ext; intro y
        rw [C.repr_image, C.repr_image]
        have hact : ∀ x ∈ C.repr ⊤ (Amb S).num, C.act (δ (hFinSucc k)) x = C.act (δ (hFinCast k)) x := fun x _ => by
          dsimp only [δ]
          by_cases hqk : Truth (ieval q (ieval eEnum k))
          · have hpk : Truth (ieval p' (ieval flipE (ieval eEnum k))) := by
              rw [hflipE]; exact (hpq _).mp hqk
            have h1 : ipredAnd q (ieval seg (hFinSucc k)) =
                Knobs.plusIPred (ieval eEnum k) (ipredAnd q (ieval seg (hFinCast k))) := by
              apply ipred_ext; intro e; rw [truth_ipredAnd, hplus, truth_plusIPred, truth_plusIPred, truth_ipredAnd]
              exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun hs => Or.inr ⟨h1, hs⟩),
                fun h => h.elim (fun he => ⟨he.symm ▸ hqk, Or.inl he⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
            have h2 : ipredAnd p' (ieval seg' (hFinSucc k)) =
                Knobs.plusIPred (ieval flipE (ieval eEnum k)) (ipredAnd p' (ieval seg' (hFinCast k))) := by
              apply ipred_ext; intro e'; rw [truth_ipredAnd, hplus', truth_plusIPred, truth_plusIPred, truth_ipredAnd]
              exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun hs => Or.inr ⟨h1, hs⟩),
                fun h => h.elim (fun he => ⟨he.symm ▸ hpk, Or.inl he⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
            have hn1 : ¬ Truth (ieval (ipredAnd q (ieval seg (hFinCast k))) (ieval eEnum k)) := by
              rw [truth_ipredAnd]; exact fun h => hnot h.2
            have hn2 : ¬ Truth (ieval (ipredAnd p' (ieval seg' (hFinCast k))) (ieval flipE (ieval eEnum k))) := by
              rw [truth_ipredAnd]; exact fun h => hnot' h.2
            have hev_eq : C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval flipE (ieval eEnum k))) (C.act flipF_op x) =
                C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval eEnum k)) (C.act (projFWire S).op x) := by
              have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
              have h1 : C.act flipF_op x = C.act (flipFWire S).op x := by
                have ha : C.act flipF_op x = C.act (projFWire S.swap).op (C.act (flipAmbWire S).op x) := C.act_comp _ _ x
                have hb : C.act (projFWire S.swap).op (C.act (flipAmbWire S).op x) =
                    C.act (Knobs.snd (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
                      (C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
                        (C.act (flipAmbWire S).op x)) := C.act_comp _ _ _
                have hc : C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
                      (C.act (flipAmbWire S).op x) =
                    C.act (WireMap.pair (flipUWire S) (flipFWire S)).op x :=
                  (C.act_comp _ _ x).symm.trans (congrArg (fun op => C.act op x) (κ.coherent.snd_pair _ _))
                have hd : C.act (Knobs.snd (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
                      (C.act (WireMap.pair (flipUWire S) (flipFWire S)).op x) =
                    C.act (flipFWire S).op x :=
                  (C.act_comp _ _ x).symm.trans (congrArg (fun op => C.act op x) (κ.coherent.snd_pair _ _))
                rw [ha, hb, hc, hd]
              have h2 : C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval flipE (ieval eEnum k))) (C.act (flipFWire S).op x) =
                  C.act (coordFWire S (zip (left (ieval flipE (ieval eEnum k)))
                    (zip (ieval (zsegNeg S.nnM) (left (right (ieval flipE (ieval eEnum k)))))
                         (ieval (zsegNeg S.nnR) (right (right (ieval flipE (ieval eEnum k)))))))).op x := by
                have hc := C.act_comp (Knobs.eval (fun _ : Edge S => V.wire) (ieval flipE (ieval eEnum k))) (flipFWire S).op x
                exact hc.symm.trans (congrArg (fun op => C.act op x) (κ.coherent.eval_tuple hW_E (flipFWire_leg S)))
              have he_inv : zip (left (ieval flipE (ieval eEnum k)))
                  (zip (ieval (zsegNeg S.nnM) (left (right (ieval flipE (ieval eEnum k)))))
                       (ieval (zsegNeg S.nnR) (right (right (ieval flipE (ieval eEnum k)))))) = ieval eEnum k := by
                rw [← hflipE, hflipE_invol]
              have h3 : C.act (coordFWire S (zip (left (ieval flipE (ieval eEnum k)))
                    (zip (ieval (zsegNeg S.nnM) (left (right (ieval flipE (ieval eEnum k)))))
                         (ieval (zsegNeg S.nnR) (right (right (ieval flipE (ieval eEnum k)))))))).op x =
                  C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval eEnum k)) (C.act (projFWire S).op x) := by
                rw [he_inv]; exact C.act_comp (Knobs.eval (fun _ : Edge S => V.wire) (ieval eEnum k)) (projFWire S).op x
              exact (congrArg (C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval flipE (ieval eEnum k)))) h1).trans (h2.trans h3)
            have hact_f1 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinSucc k)))) flipF_op) x =
                C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval flipE (ieval eEnum k))) (C.act flipF_op x) +
                C.act (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinCast k)))) (C.act flipF_op x) := by
              have hc : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinSucc k)))) flipF_op) x =
                  C.act (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinSucc k)))) (C.act flipF_op x) := C.act_comp _ _ x
              rw [hc, h2, κ.coherent.subtotal_plus V.wire hn2, C.act_add_map]
            have hact_f2 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinSucc k)))) (projFWire S).op) x =
                C.act (Knobs.eval (fun _ : Edge S => V.wire) (ieval eEnum k)) (C.act (projFWire S).op x) +
                C.act (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinCast k)))) (C.act (projFWire S).op x) := by
              have hc : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinSucc k)))) (projFWire S).op) x =
                  C.act (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinSucc k)))) (C.act (projFWire S).op x) := C.act_comp _ _ x
              rw [hc, h1, κ.coherent.subtotal_plus V.wire hn1, C.act_add_map]
            have hact_c1 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinCast k)))) flipF_op) x =
                C.act (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinCast k)))) (C.act flipF_op x) := C.act_comp _ _ x
            have hact_c2 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinCast k)))) (projFWire S).op) x =
                C.act (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinCast k)))) (C.act (projFWire S).op x) := C.act_comp _ _ x
            rw [C.act_sub_map, hact_f1, hact_f2, hev_eq, C.act_sub_map, hact_c1, hact_c2]
            abel
          · have hnpk : ¬ Truth (ieval p' (ieval flipE (ieval eEnum k))) := by
              rw [hflipE]; exact mt (hpq _).mpr hqk
            have h1 : ipredAnd q (ieval seg (hFinSucc k)) = ipredAnd q (ieval seg (hFinCast k)) := by
              apply ipred_ext; intro e; rw [truth_ipredAnd, truth_ipredAnd, hplus, truth_plusIPred]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun he => hqk (he ▸ h1))⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
            have h2 : ipredAnd p' (ieval seg' (hFinSucc k)) = ipredAnd p' (ieval seg' (hFinCast k)) := by
              apply ipred_ext; intro e'; rw [truth_ipredAnd, truth_ipredAnd, hplus', truth_plusIPred]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun he => hnpk (he ▸ h1))⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
            rw [h1, h2]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hact x hx).symm.trans h⟩,
          fun ⟨x, hx, h⟩ => ⟨x, hx, (hact x hx).trans h⟩⟩
      dsimp only [f]; rw [him_eq]
    -- Complete by `hsum_hFin_step` + `C.detect ⊤` (identical to `act_subtotal_disjoint`)!
    have h0_eq : f (hFinZero n) = 0 := by
      have hs0 : ipredAnd q (ieval seg (hFinZero n)) = Knobs.emptyIPred (Edge S) := by
        apply ipred_ext; intro e
        simp only [truth_ipredAnd, h0 (hFinZero n) (hFinZero_val n), eq_false (truth_emptyIPred e), and_false]
      have hs0' : ipredAnd p' (ieval seg' (hFinZero n)) = Knobs.emptyIPred (Edge S) := by
        apply ipred_ext; intro e'
        simp only [truth_ipredAnd, hseg', h0 (hFinZero n) (hFinZero_val n), eq_false (truth_emptyIPred _), and_false]
      have him0 : C.imageZone (Amb S).num (δ (hFinZero n)) = C.botZone V.wire := by
        apply C.ext; apply AddSubgroup.ext; intro y; rw [C.repr_image, C.repr_bot, AddSubgroup.mem_bot]
        have hact0 : ∀ x : C.Pin ⊤ (Amb S).wire, C.act (δ (hFinZero n)) x = 0 := fun x => by
          dsimp only [δ]
          have hsub0 : Knobs.subtotal V.wire (Knobs.emptyIPred (Edge S)) = 0 := κ.coherent.subtotal_empty
          have hc1 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd p' (ieval seg' (hFinZero n)))) flipF_op) x = 0 :=
            (C.act_comp _ _ x).trans (by rw [hs0', hsub0]; exact C.act_zero_map _)
          have hc2 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (ipredAnd q (ieval seg (hFinZero n)))) (projFWire S).op) x = 0 :=
            (C.act_comp _ _ x).trans (by rw [hs0, hsub0]; exact C.act_zero_map _)
          rw [C.act_sub_map, hc1, hc2, sub_self]
        exact ⟨fun ⟨x, _, h⟩ => by rw [hact0] at h; exact h.symm,
          fun h => ⟨0, (C.repr ⊤ _).zero_mem, by rw [hact0, h]⟩⟩
      dsimp only [f]; rw [him0, zone_length_bot]
    -- Legality of `f` (from `legal_subtotal`, `legal_comp`, `legal_hsub`, `legal_imageZone`, `legal_length`):
    have hf_app : ∃ u : Arr (HFin (n + 1)) (fixed ℝ), Approx f u := by
      have hp1 : IsInternal (A := HFin (n + 1)) (B := IPred (Edge S)) (fun m => ipredAnd p' (ieval seg' m)) := by
        obtain ⟨j0, αE, hE⟩ := obj_single_tok (Edge S)
        obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p').trans (arrTok hE (fixedTok Prop j0)))
        obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
        let jm := r1.stage.joint j1
        let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
        let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
        obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload seg').trans
          (arrTok (atStage hN q2) (arrTok (atStage (atStage hE r1) q1) (fixedTok Prop jm))))
        let arr1 : Arr (HFin (n + 1)) (IPred (Edge S)) :=
          pack (arrTok (atStage (atStage hN q2) r2) (arrTok (atStage (atStage (atStage hE r1) q1) r2) (fixedTok Prop r2.stage)))
            (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a)
        have harr1_pay : payload arr1 = pay r2.stage (fun s m a => ps (q1 (r2 s)) a ∧ ss s m a) := payPack _ _
        refine ⟨arr1, funext fun m => ?_⟩
        apply ipred_ext; intro e'; rw [truth_ipredAnd]
        obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans (atStage (atStage hN q2) r2))
        obtain ⟨r2', es, hes0⟩ := exists_pay ((tok_payload e').trans (atStage (atStage (atStage (atStage hE r1) q1) r2) r1'))
        let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
        have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
        have hes : payload e' = pay r.stage es := hes0.symm
        have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hE r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt harr1_pay r) hms
        have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hes)
        have hp_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hps.symm q1) r2) r) hes)
        have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hE r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt hss.symm r) hms
        have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hes)
        rw [he2, hp_ev, hs2, truth_germ, truth_germ, truth_germ]
        exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
      have hp2 : IsInternal (A := HFin (n + 1)) (B := IPred (Edge S)) (fun m => ipredAnd q (ieval seg m)) := by
        obtain ⟨j0, αE, hE⟩ := obj_single_tok (Edge S)
        obtain ⟨r1, qs, hqs⟩ := exists_pay ((tok_payload q).trans (arrTok hE (fixedTok Prop j0)))
        obtain ⟨j1, αN, hN⟩ := obj_single_tok (HFin (n + 1))
        let jm := r1.stage.joint j1
        let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
        let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
        obtain ⟨r2, ss, hss⟩ := exists_pay ((tok_payload seg).trans
          (arrTok (atStage hN q2) (arrTok (atStage (atStage hE r1) q1) (fixedTok Prop jm))))
        let arr2 : Arr (HFin (n + 1)) (IPred (Edge S)) :=
          pack (arrTok (atStage (atStage hN q2) r2) (arrTok (atStage (atStage (atStage hE r1) q1) r2) (fixedTok Prop r2.stage)))
            (fun s m a => qs (q1 (r2 s)) a ∧ ss s m a)
        have harr2_pay : payload arr2 = pay r2.stage (fun s m a => qs (q1 (r2 s)) a ∧ ss s m a) := payPack _ _
        refine ⟨arr2, funext fun m => ?_⟩
        apply ipred_ext; intro e; rw [truth_ipredAnd]
        obtain ⟨r1', ms0, hms0⟩ := exists_pay ((tok_payload m).trans (atStage (atStage hN q2) r2))
        obtain ⟨r2', es, hes0⟩ := exists_pay ((tok_payload e).trans (atStage (atStage (atStage (atStage hE r1) q1) r2) r1'))
        let r := r1'.comp r2'; let ms := fun s => ms0 (r2' s)
        have hms : payload m = pay r.stage ms := payAt hms0.symm r2'
        have hes : payload e = pay r.stage es := hes0.symm
        have he1 := evalPay (arrTok (atStage (atStage (atStage (atStage hE r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt harr2_pay r) hms
        have he2 := fixedPay (evalPay (fixedTok Prop r.stage) he1 hes)
        have hq_ev := fixedPay (evalPay (fixedTok Prop r.stage) (payAt (payAt (payAt hqs.symm q1) r2) r) hes)
        have hs1 := evalPay (arrTok (atStage (atStage (atStage (atStage hE r1) q1) r2) r) (fixedTok Prop r.stage))
          (payAt hss.symm r) hms
        have hs2 := fixedPay (evalPay (fixedTok Prop r.stage) hs1 hes)
        rw [he2, hq_ev, hs2, truth_germ, truth_germ, truth_germ]
        exact ⟨fun ⟨a, b⟩ => a.and b, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
      have smN1 : G.Small (HFin (n + 1)) :=
        ⟨(finite_fin (n + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mn (mod_one G)⟩
      let Q : Probe := ⟨HFin (n + 1), small_testable smN1⟩
      have hs1 := EnginePlot.Coherent.legal_subtotal (P := Q) (indexPlot_const Q (Edge S)) (fun _ => inferInstance)
        (κ.allWire.legal_all V.wire Q) (boxedU_of_internal hp1)
      have hs2 := EnginePlot.Coherent.legal_subtotal (P := Q) (indexPlot_const Q (Edge S)) (fun _ => inferInstance)
        (κ.allWire.legal_all V.wire Q) (boxedU_of_internal hp2)
      have hc1 := EnginePlot.Coherent.legal_comp (P := Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hs1 ((κ.allArr _ _).legal_all flipF_op Q)
      have hc2 := EnginePlot.Coherent.legal_comp (P := Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) hs2 ((κ.allArr _ _).legal_all (projFWire S).op Q)
      have hsub := EnginePlot.Coherent.legal_hsub (P := Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc1 hc2
      have him := C.legal_imageZone (P := Q) (fun _ : Q => (Amb S).wire) (fun _ : Q => V.wire)
        (fun _ : Q => (Amb S).num) (fun q : Q => δ q)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hsub
      exact C.legal_length (P := Q) (fun _ : Q => V.wire) (fun q : Q => C.imageZone (Amb S).num (δ q))
        (κ.allWire.legal_all _ Q) him
    have htel := hsum_hFin_step' mn (f := f) hf_app
    have hdiff : hsum (I := HFin n) (fun k => f (hFinSucc k) - f (hFinCast k)) = 0 := by
      have hfun : (fun k : HFin n => f (hFinSucc k) - f (hFinCast k)) = fun _ => 0 :=
        funext fun k => by rw [hstep_eq k, sub_self]
      rw [hfun, hsum_const ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ 0, mul_zero]
    rw [hdiff, h0_eq, sub_zero] at htel
    have hqn : ipredAnd q (ieval seg (hFinLast n)) = q := by
      apply ipred_ext; intro e; rw [truth_ipredAnd, hn (hFinLast n) (hFinLast_val n), eq_true (truth_fullIPred e), and_true]
    have hpn : ipredAnd p' (ieval seg' (hFinLast n)) = p' := by
      apply ipred_ext; intro e'; rw [truth_ipredAnd, hseg', hn (hFinLast n) (hFinLast_val n), eq_true (truth_fullIPred _), and_true]
    have hfn : C.length (C.imageZone (Amb S).num
        (Knobs.Arr.comp (Knobs.subtotal V.wire p') flipF_op - Knobs.Arr.comp (Knobs.subtotal V.wire q) (projFWire S).op)) -
        C.length (C.botZone V.wire) = 0 := by
      rw [zone_length_bot, sub_zero]
      have h1 : f (hFinLast n) = 0 := htel.symm
      dsimp only [f, δ] at h1; rwa [hpn, hqn] at h1
    have hdet := (C.detect ⊤ (C.botZone V.wire) _ (fun y hy => by rw [C.repr_bot] at hy; exact hy ▸ (C.repr ⊤ _).zero_mem)).mpr
      (by rw [hfn]; exact much_zero G.v)
    have hmem := hdet ((C.repr_image (Amb S).num _ _).mpr ⟨pz, hpz, rfl⟩)
    have hfa : C.act (projFWire S.swap).op (C.act (flipAmbWire S).op pz) = C.act flipF_op pz :=
      (C.act_comp (projFWire S.swap).op (flipAmbWire S).op pz).symm
    have heq_pin : C.act (Knobs.subtotal V.wire p') (C.act (projFWire S.swap).op (C.act (flipAmbWire S).op pz)) =
        C.act (Knobs.subtotal V.wire q) (C.act (projFWire S).op pz) := by
      rw [C.repr_bot, AddSubgroup.mem_bot, C.act_sub_map, sub_eq_zero] at hmem
      have hc1 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire p') flipF_op) pz =
          C.act (Knobs.subtotal V.wire p') (C.act flipF_op pz) := C.act_comp _ _ pz
      have hc2 : C.act (Knobs.Arr.comp (Knobs.subtotal V.wire q) (projFWire S).op) pz =
          C.act (Knobs.subtotal V.wire q) (C.act (projFWire S).op pz) := C.act_comp _ _ pz
      exact (congrArg (C.act (Knobs.subtotal V.wire p')) hfa).trans (hc1.symm.trans (hmem.trans hc2))
    exact view_eq_iff.mpr (by
      dsimp only [subtotalWireMap]
      have h0 : C.act (Knobs.subtotal V.wire p') (C.act (projFWire S.swap).op (C.act (flipAmbWire S).op pz)) -
          C.act (Knobs.subtotal V.wire q) (C.act (projFWire S).op pz) ∈ C.repr ⊤ V.den := by
        rw [heq_pin, sub_self]; exact (C.repr ⊤ V.den).zero_mem
      exact h0)
  · have hpe : p = Knobs.emptyIPred (Edge S.swap) := by apply ipred_ext; intro e'; exact (hne ⟨e'⟩).elim
    have hqe : q = Knobs.emptyIPred (Edge S) := by apply ipred_ext; intro e; exact (hne ⟨e⟩).elim
    exact view_eq_iff.mpr (by
      dsimp only [subtotalWireMap]
      have h1 : C.act (Knobs.subtotal V.wire p) (C.act (projFWire S.swap).op (C.act (flipAmbWire S).op pz)) = 0 := by
        rw [hpe, κ.coherent.subtotal_empty]; exact C.act_zero_map _
      have h2 : C.act (Knobs.subtotal V.wire q) (C.act (projFWire S).op pz) = 0 := by
        rw [hqe, κ.coherent.subtotal_empty]; exact C.act_zero_map _
      exact (congrArg₂ (· - ·) h1 h2).symm ▸ (by rw [sub_self]; exact (C.repr ⊤ V.den).zero_mem))

/-- Exact reversal symmetry: `flipAmbWire` maps `GtrZ S Z r` into `GtrZ S.swap Z r`! -/
theorem flipAmb_maps_GtrZ (Z : V.Sub) (r : Tset S) :
    (flipAmbWire S).hom.image (GtrZ S Z r) ≤ GtrZ S.swap Z r := by
  apply (image_le_iff _).mpr
  apply sub_le_iff_top.mpr; intro z hz
  obtain ⟨hx, hU, hF, heq1, hout, hin⟩ := (mem_GtrZ S).mp hz
  apply (Hom.mem_preimage _ _ z).mpr
  apply (mem_GtrZ S.swap).mpr
  have hpx : projX S.swap ((flipAmbWire S).hom z) = projX S z := by
    obtain ⟨p, hp, rfl⟩ := view_exists z
    exact view_eq_iff.mpr (by
      dsimp only
      have hcomp : Knobs.Arr.comp (projXWire S.swap).op (flipAmbWire S).op = (projXWire S).op :=
        κ.coherent.fst_pair (projXWire S).op _
      rw [← C.act_comp (projXWire S.swap).op (flipAmbWire S).op p, hcomp, sub_self]
      exact (C.repr ⊤ V.den).zero_mem)
  have hcu (nm : Node S.swap) :
      coordU S.swap nm ((flipAmbWire S).hom z) = coordU S (zip (left nm) (ieval (zsegNeg S.nnM) (right nm))) z := by
    have h1 : projU S.swap ((flipAmbWire S).hom z) = (flipUWire S).hom z := by
      obtain ⟨p, hp, rfl⟩ := view_exists z
      exact view_eq_iff.mpr (by
        dsimp only
        have hb : C.act (projUWire S.swap).op (C.act (flipAmbWire S).op p) =
            C.act (Knobs.fst (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
              (C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
                (C.act (flipAmbWire S).op p)) := C.act_comp _ _ _
        have hc : C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
              (C.act (flipAmbWire S).op p) =
            C.act (WireMap.pair (flipUWire S) (flipFWire S)).op p :=
          (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
        have hd : C.act (Knobs.fst (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
              (C.act (WireMap.pair (flipUWire S) (flipFWire S)).op p) =
            C.act (flipUWire S).op p :=
          (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.fst_pair _ _))
        rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem)
    have h2 : coordU S.swap nm ((flipAmbWire S).hom z) =
        (evalWireMap (smNode S.swap) V nm).hom (projU S.swap ((flipAmbWire S).hom z)) :=
      wireMap_comp_apply _ _ ((flipAmbWire S).hom z)
    rw [h2, h1]; exact tupleWireMap_eval (smNode S.swap) _ _ nm z
  have hcf (e : Edge S.swap) :
      coordF S.swap e ((flipAmbWire S).hom z) =
        coordF S (zip (left e) (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e))))) z := by
    have h1 : projF S.swap ((flipAmbWire S).hom z) = (flipFWire S).hom z := by
      obtain ⟨p, hp, rfl⟩ := view_exists z
      exact view_eq_iff.mpr (by
        dsimp only
        have hb : C.act (projFWire S.swap).op (C.act (flipAmbWire S).op p) =
            C.act (Knobs.snd (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
              (C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
                (C.act (flipAmbWire S).op p)) := C.act_comp _ _ _
        have hc : C.act (Knobs.snd V.wire ((objPow (smNode S.swap) V).prod (objPow (smEdge S.swap) V)).wire)
              (C.act (flipAmbWire S).op p) =
            C.act (WireMap.pair (flipUWire S) (flipFWire S)).op p :=
          (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
        have hd : C.act (Knobs.snd (objPow (smNode S.swap) V).wire (objPow (smEdge S.swap) V).wire)
              (C.act (WireMap.pair (flipUWire S) (flipFWire S)).op p) =
            C.act (flipFWire S).op p :=
          (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
        rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem)
    have h2 : coordF S.swap e ((flipAmbWire S).hom z) =
        (evalWireMap (smEdge S.swap) V e).hom (projF S.swap ((flipAmbWire S).hom z)) :=
      wireMap_comp_apply _ _ ((flipAmbWire S).hom z)
    rw [h2, h1]; exact tupleWireMap_eval (smEdge S.swap) _ _ e z
  have hcu_zip (t : Tset S.swap) (m : Mset S.swap) :
      coordU S.swap (zip t m) ((flipAmbWire S).hom z) =
        coordU S (zip t (ieval (zsegNeg S.nnM) (m : ZSeg (-S.M) S.M))) z := by
    have h1 := hcu (zip t m)
    have hl : left (zip t m) = t := left_zip t m
    have hr : (right (zip t m) : ZSeg (-S.M) S.M) = (m : ZSeg (-S.M) S.M) := right_zip t m
    exact h1.trans (congrArg (fun nm => coordU S nm z) (congrArg₂ zip hl (congrArg (ieval (zsegNeg S.nnM)) hr)))
  refine ⟨hpx.symm ▸ hx, fun nm => ?_, fun e => ?_, ?_, fun km hlt => ?_, fun km hlt => ?_⟩
  · rw [hcu nm]
    have h1 := hU (zip (left nm) (ieval (zsegNeg S.nnM) (right nm)))
    rw [left_zip, right_zip, zsegNeg_val S.nnM (right nm), hy_abs_neg] at h1
    exact h1
  · rw [hcf e]
    have h1 := hF (zip (left e) (zip (ieval (zsegNeg S.nnM) (left (right e))) (ieval (zsegNeg S.nnR) (right (right e)))))
    have hE_eq : S.swap.E (left e) (right (right e)) =
        S.E (left e) (ieval (zsegNeg S.nnR) (right (right e))) :=
      S.E_swap_eq (left e) (ieval (zsegNeg S.nnR) (right (right e))) (right (right e))
        (by rw [zsegNeg_val, neg_neg])
    rw [hE_eq]
    rw [left_zip, right_zip, left_zip, right_zip, zsegNeg_val S.nnM (left (right e)), hy_abs_neg] at h1
    exact h1
  · rw [hcu_zip, hpx]
    have hm0 : ieval (zsegNeg S.nnM) (mZero S.swap : ZSeg (-S.M) S.M) = mZero S := by
      apply zseg_val_inj
      have hv : ZSeg.val (ieval (zsegNeg S.nnM) (mZero S.swap : ZSeg (-S.M) S.M)) = -ZSeg.val (mZero S.swap) :=
        zsegNeg_val S.nnM (mZero S.swap : ZSeg (-S.M) S.M)
      rw [hv, mZero_val, mZero_val, neg_zero]
    rw [hm0]; exact heq1
  · rw [hcu_zip]
    let km' : KM S := zip (left km) (ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M))
    have hst := subtotal_flip_edge S (ieval (outPred S.swap) km) (ieval (outPred S) km') (fun e => by
      rw [truth_outPred, truth_outPred, left_zip, right_zip, left_zip, right_zip, left_zip]
      have h1 : ZSeg.val (ieval (zsegNeg S.nnM) (left (right e))) = -ZSeg.val (left (right e)) :=
        zsegNeg_val S.nnM (left (right e))
      have h2 : ZSeg.val (ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M)) = -ZSeg.val (right km) :=
        zsegNeg_val S.nnM (right km : ZSeg (-S.M) S.M)
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · apply zseg_val_inj
        have h' : ZSeg.val (left (right e)) = ZSeg.val (ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M)) := congrArg ZSeg.val h
        exact h1.trans ((congrArg Neg.neg (h'.trans h2)).trans (neg_neg _))
      · apply zseg_val_inj
        have h' : ZSeg.val (ieval (zsegNeg S.nnM) (left (right e))) = ZSeg.val (right km) := congrArg ZSeg.val h
        exact (neg_neg _).symm.trans ((congrArg Neg.neg (h1.symm.trans h')).trans h2.symm)) z
    rw [hst]
    have h1 := hout km' (by have hl : left km' = left km := left_zip _ _; rw [hl]; exact hlt)
    have hl : left km' = left km := left_zip _ _
    have hr : right km' = ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M) := right_zip _ _
    rw [hl, hr] at h1
    exact h1
  · rw [hcu_zip]
    let km' : KM S := zip (left km) (ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M))
    have hst := subtotal_flip_edge S (ieval (inPred S.swap) km) (ieval (inPred S) km') (fun e => by
      rw [truth_inPred, truth_inPred, left_zip, right_zip, left_zip, right_zip, left_zip, right_zip]
      have h1 : ZSeg.val (ieval (zsegNeg S.nnM) (left (right e))) = -ZSeg.val (left (right e)) :=
        zsegNeg_val S.nnM (left (right e))
      have h2 : ZSeg.val (ieval (zsegNeg S.nnR) (right (right e))) = -ZSeg.val (right (right e)) :=
        zsegNeg_val S.nnR (right (right e))
      have h3 : ZSeg.val (ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M)) = -ZSeg.val (right km) :=
        zsegNeg_val S.nnM (right km : ZSeg (-S.M) S.M)
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · exact (congrArg₂ (· + ·) h1 h2).trans ((neg_add _ _).symm.trans ((congrArg Neg.neg (h.trans h3)).trans (neg_neg _)))
      · have h' : -(ZSeg.val (left (right e)) + ZSeg.val (right (right e))) = ZSeg.val (right km) :=
          (neg_add _ _).trans ((congrArg₂ (· + ·) h1 h2).symm.trans h)
        exact (neg_neg _).symm.trans ((congrArg Neg.neg h').trans h3.symm)) z
    rw [hst]
    have h1 := hin km' (by have hl : left km' = left km := left_zip _ _; rw [hl]; exact hlt)
    have hl : left km' = left km := left_zip _ _
    have hr : right km' = ieval (zsegNeg S.nnM) (right km : ZSeg (-S.M) S.M) := right_zip _ _
    rw [hl, hr] at h1
    exact h1

/-- **Theorem 1 (`Rtr_swap`)**: `Rtr S.swap r m' = Rtr S r m` literally when `val m' = -val m`! -/
theorem Rtr_swap (r : Tset S) (m : Mset S) (m' : Mset S.swap)
    (hm : ZSeg.val m' = -ZSeg.val m) :
    Rtr S.swap r m' = Rtr S r m := by
  have hm_eq : (m' : ZSeg (-S.M) S.M) = ieval (zsegNeg S.nnM) m :=
    zseg_val_inj (hm.trans (zsegNeg_val S.nnM m).symm)
  have hm_eq' : m = ieval (zsegNeg S.nnM) (m' : ZSeg (-S.M) S.M) :=
    zseg_val_inj (by
      have h1 : ZSeg.val (ieval (zsegNeg S.nnM) (m' : ZSeg (-S.M) S.M)) = -ZSeg.val m' := zsegNeg_val S.nnM m'
      rw [h1, hm, neg_neg])
  have hle (T : CutSeq V N R) (a : Mset T) (b : Mset T.swap) (hb : (b : ZSeg (-T.M) T.M) = ieval (zsegNeg T.nnM) a) :
      Rtr T r a ≤ Rtr T.swap r b := by
    apply sub_le_iff_top.mpr; intro y hy
    obtain ⟨z, hz, rfl⟩ := (Hom.mem_image _ _ y).mp hy
    refine (Hom.mem_image _ _ _).mpr ⟨(flipAmbWire T).hom z,
      flipAmb_maps_GtrZ T ⊤ r ((Hom.mem_image _ _ _).mpr ⟨z, hz, rfl⟩), ?_⟩
    have hcu : coordU T.swap (zip r b) ((flipAmbWire T).hom z) =
        coordU T (zip r (ieval (zsegNeg T.nnM) (b : ZSeg (-T.M) T.M))) z := by
      have h1 : projU T.swap ((flipAmbWire T).hom z) = (flipUWire T).hom z := by
        obtain ⟨p, hp, rfl⟩ := view_exists z
        exact view_eq_iff.mpr (by
          dsimp only
          have hb1 : C.act (projUWire T.swap).op (C.act (flipAmbWire T).op p) =
              C.act (Knobs.fst (objPow (smNode T.swap) V).wire (objPow (smEdge T.swap) V).wire)
                (C.act (Knobs.snd V.wire ((objPow (smNode T.swap) V).prod (objPow (smEdge T.swap) V)).wire)
                  (C.act (flipAmbWire T).op p)) := C.act_comp _ _ _
          have hc1 : C.act (Knobs.snd V.wire ((objPow (smNode T.swap) V).prod (objPow (smEdge T.swap) V)).wire)
                (C.act (flipAmbWire T).op p) =
              C.act (WireMap.pair (flipUWire T) (flipFWire T)).op p :=
            (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
          have hd1 : C.act (Knobs.fst (objPow (smNode T.swap) V).wire (objPow (smEdge T.swap) V).wire)
                (C.act (WireMap.pair (flipUWire T) (flipFWire T)).op p) =
              C.act (flipUWire T).op p :=
            (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.fst_pair _ _))
          rw [hb1, hc1, hd1, sub_self]; exact (C.repr ⊤ _).zero_mem)
      have h2 : coordU T.swap (zip r b) ((flipAmbWire T).hom z) =
          (evalWireMap (smNode T.swap) V (zip r b)).hom (projU T.swap ((flipAmbWire T).hom z)) :=
        wireMap_comp_apply _ _ ((flipAmbWire T).hom z)
      have h3 : (evalWireMap (smNode T.swap) V (zip r b)).hom ((flipUWire T).hom z) =
          coordU T (zip (left (zip r b)) (ieval (zsegNeg T.nnM) (right (zip r b)))) z :=
        tupleWireMap_eval (smNode T.swap) _ _ (zip r b) z
      have hl : left (zip r b) = r := left_zip r b
      have hr : (right (zip r b) : ZSeg (-T.M) T.M) = (b : ZSeg (-T.M) T.M) := right_zip r b
      exact h2.trans ((congrArg _ h1).trans (h3.trans
        (congrArg (fun nm => coordU T nm z) (congrArg₂ zip hl (congrArg (ieval (zsegNeg T.nnM)) hr)))))
    rw [hcu, hb, zsegNeg_invol]
  exact le_antisymm (hle S.swap m' m hm_eq') (hle S m m' hm_eq)

private theorem sliceUWire_leg (t : Tset S) :
    LegalFam (fun m : Mset S => (coordUWire S (zip t m)).op) := by
  intro Q u
  have hidx : IsInternal (A := Q.obj) (B := Node S) (fun q => zip t (ieval u q)) :=
    zip_internal (internalConst Q.obj t) ⟨u, rfl⟩
  have hev := EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S))
    (fun _ => κ.arity (smNode S)) (row_const V.wire) (boxedU_of_internal hidx)
  exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    (κ.allWire.legal_all _ Q) hev ((κ.allArr _ _).legal_all (projUWire S).op Q)

/-- Slice map extracting layer `t` of `u`: `sliceU S t : WireMap (Amb S) (objPow S.smM V)`. -/
def sliceUWire (t : Tset S) : WireMap (Amb S) (objPow S.smM V) :=
  tupleWireMap S.smM (fun m => coordUWire S (zip t m)) (sliceUWire_leg S t)

private theorem sliceU_eval (t : Tset S) (m : Mset S) (pz : C.Pin ⊤ (Amb S).wire) :
    letI : κ.Ar (Mset S) := κ.arity S.smM
    C.act (Knobs.eval (fun _ : Mset S => V.wire) m)
      (C.act (sliceUWire S t).op pz) = C.act (coordUWire S (zip t m)).op pz := by
  letI : κ.Ar (Mset S) := κ.arity S.smM
  have hW_M : LegalFam (fun _ : Mset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have h1 := C.act_comp (Knobs.eval (fun _ : Mset S => V.wire) m) (sliceUWire S t).op pz
  exact h1.symm.trans (congrArg (fun op => C.act op pz) (κ.coherent.eval_tuple hW_M (sliceUWire_leg S t)))

/-- **Theorem 2 (`GtrZ_partition_unity`)**: On `GtrZ S Z r`, `∑_{m ∈ Mset} u(t, m) = x` for every `t ≤ r`!
    In particular, `(projX S).image (GtrZ S Z r) ≤ ⋁_{m ∈ Mset} (coordU S (zip r m)).image (GtrZ S Z r)`. -/
theorem GtrZ_partition_unity (Z : V.Sub) (r : Tset S) :
    ∀ t : Tset S, hval t ≤ hval r →
      GtrZ S Z r ≤ ker (subWireMap ((subtotalWireMap S.smM V (Knobs.fullIPred (Mset S))).comp (sliceUWire S t))
        (projXWire S)).hom := by
  letI : κ.Ar (Mset S) := κ.arity S.smM
  letI : κ.Ar (Edge S) := κ.arity (smEdge S)
  letI : κ.Ar (ProdObj (Mset S) (Vset S)) := κ.arity (prod_small S.smM S.smV)
  have hW_M : LegalFam (fun _ : Mset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hN_M : LegalFam (fun _ : Mset S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
  have hD_M : LegalFam (fun _ : Mset S => V.den) := fun Q _ => (C.zoneAll _).legal_all V.den Q
  have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hN_E : LegalFam (fun _ : Edge S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
  have hW_MV : LegalFam (fun _ : ProdObj (Mset S) (Vset S) => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hN_MV : LegalFam (fun _ : ProdObj (Mset S) (Vset S) => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
  -- Define `s(t) := codiag_m (u(t, m)) - x : Amb → V` and telescope `L(t) := ((s t).image (GtrZ S Z r)).dim`
  -- over `t : HFin (hval r + 1)` via `hsum_hFin_step`!
  let sWire : Tset S → WireMap (Amb S) V := fun t =>
    subWireMap ((subtotalWireMap S.smM V (Knobs.fullIPred (Mset S))).comp (sliceUWire S t)) (projXWire S)
  -- At `t = 0`: on `GtrZ S Z r`, `u(0, m) = 0` for `m ≠ mZero` and `u(0, mZero) = x`, so `sWire 0 = 0` on `GtrZ`!
  have hbase : GtrZ S Z r ≤ ker (sWire (hFinZero N)).hom := by
    apply sub_le_iff_top.mpr; intro z hz
    obtain ⟨_, hU, _, heq1, _, _⟩ := (mem_GtrZ S).mp hz
    rw [HomOps.mem_ker, subWireMap_apply, sub_eq_zero]
    -- Split `fullIPred Mset = {mZero} ∪ (Mset \ {mZero})`!
    obtain ⟨p0, hp0⟩ : ∃ p0 : IPred (Mset S), ∀ m, Truth (ieval p0 m) ↔ m = mZero S :=
      ⟨Knobs.plusIPred (mZero S) (Knobs.emptyIPred (Mset S)),
        fun m => by rw [truth_plusIPred, eq_false (truth_emptyIPred m), or_false]⟩
    obtain ⟨pRest, hpRest⟩ : ∃ pRest : IPred (Mset S), ∀ m, Truth (ieval pRest m) ↔ m ≠ mZero S := by
      obtain ⟨w, hw⟩ := internal_equal (Q := ⟨Mset S, small_testable S.smM⟩) (internalId (Mset S)) (mZero S)
      obtain ⟨j, α, hM⟩ := obj_single_tok (Mset S)
      obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok hM (fixedTok Prop j)))
      let f_rest : IPred (Mset S) := pack (arrTok (atStage hM q) (fixedTok Prop q.stage)) (fun s a => ¬ ws s a)
      have hf_pay : payload f_rest = pay q.stage (fun s a => ¬ ws s a) := payPack _ _
      refine ⟨f_rest, fun m => ?_⟩
      obtain ⟨q', ms, hms⟩ := exists_pay ((tok_payload m).trans (atStage hM q))
      have he1 := fixedPay (evalPay (fixedTok Prop q'.stage) (payAt hf_pay q') hms.symm)
      have he2 := fixedPay (evalPay (fixedTok Prop q'.stage) (payAt hws.symm q') hms.symm)
      rw [he1, truth_germ, ne_eq, ← hw m, he2, truth_germ]
      constructor
      · intro hnt ht
        exact (Eventually.exists ((hnt.and ht).mono fun _ ⟨a, b⟩ => a b)).choose_spec
      · intro hnot
        exact ((Ultrafilter.eventually_or (f := uf.map (trim q'.stage))).mp
          (Eventually.of_forall fun k => Classical.em (ws (q' k) (ms k)))).resolve_left hnot
    have hdisj : ∀ m, ¬ (Truth (ieval p0 m) ∧ Truth (ieval pRest m)) := fun m ⟨a, b⟩ =>
      (hpRest m).mp b ((hp0 m).mp a)
    have hor : ipredOr p0 pRest = Knobs.fullIPred (Mset S) := by
      apply ipred_ext; intro m; rw [truth_ipredOr, hp0, hpRest, eq_true (truth_fullIPred m)]; exact ⟨fun _ => trivial, fun _ => em _⟩
    obtain ⟨pz, hpz, rfl⟩ := view_exists z
    let u0_pin := C.act (sliceUWire S (hFinZero N)).op pz
    have hu0_mem : u0_pin ∈ C.repr ⊤ (C.piZone S.smM (fun _ => V.num)) :=
      (congrArg (fun Z => u0_pin ∈ C.repr ⊤ Z)
        (HXSysGlobal.Obj.piNum_eq S.smM (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp
        ((sliceUWire S (hFinZero N)).n hpz)
    have hadd := act_subtotal_disjoint S.smM (C.piZone S.smM (fun _ => V.num)) p0 pRest hdisj u0_pin hu0_mem
    rw [hor] at hadd
    have hrest_den : C.act (Knobs.subtotal V.wire pRest) u0_pin ∈ C.repr ⊤ V.den := by
      have hleg : LegalFam (fun m : Mset S => if Truth (ieval pRest m) then V.den else V.num) := by
        intro Q u
        obtain ⟨v, hv⟩ := legalMap_of_internal ⟨pRest, rfl⟩ Q u
        exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.den Q) ((C.zoneAll _).legal_all V.num Q)
          (fun q hq => by dsimp only; rw [ite_eq_left (by rwa [← congrFun hv q] at hq)])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rwa [← congrFun hv q]))])
      have hmask : u0_pin ∈ C.repr ⊤ (C.piZone S.smM (fun m => if Truth (ieval pRest m) then V.den else V.num)) := by
        refine (C.repr_pi (s := ⊤) S.smM S.smM hW_M hleg u0_pin).mpr fun m => ?_
        split_ifs with hne
        · have hne' : m ≠ mZero S := (hpRest m).mp hne
          have hnot : ¬ (hval (hFinZero N) ≤ hval r ∧ |ZSeg.val m| ≤ hnatToInt (hval (hFinZero N)) * R) := by
            rintro ⟨_, h2⟩
            have hz : hnatToInt (0 : Hy ℕ) = 0 := by
              change hyMap (fun n : ℕ => (n : ℤ)) (std 0) = std 0; rw [hyMap_std, Int.ofNat_zero]
            rw [hFinZero_val N, hz, zero_mul] at h2
            exact hne' (zseg_val_inj (by
              rw [mZero_val]
              have hle1 : ZSeg.val m ≤ 0 := le_sup_left.trans h2
              have hle2 : -ZSeg.val m ≤ 0 := le_sup_right.trans h2
              obtain ⟨j, fv, hfv⟩ := hy_single_germ (ZSeg.val m)
              rw [← hfv, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hle1 hle2 ⊢
              change hyMap (fun a : ℤ => -a) (germ j fv) ≤ _ at hle2
              rw [hyMap_germ] at hle2
              exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hle1).and ((hyPred₂_iff (· ≤ ·)).mp hle2) |>.mono fun _ ⟨a, b⟩ => by
                dsimp only at a b ⊢; omega)))
          have hm0 := hU (zip (hFinZero N) m)
          simp only [left_zip, right_zip, ite_eq_right hnot] at hm0
          have hcz : coordU S (zip (hFinZero N) m) ((Amb S).view pz hpz) = 0 := sub_mem_bot.mp hm0
          exact (sliceU_eval S (hFinZero N) m pz).symm ▸ (view_eq_zero_iff.mp hcz)
        · exact ((C.repr_pi (s := ⊤) S.smM S.smM hW_M hN_M u0_pin).mp hu0_mem) m
      exact zone_image_subtotal_mask_le S.smM hleg
        pRest V.den (fun m hm => by rw [ite_eq_left hm]) ⊤ ((C.repr_image _ _ _).mpr ⟨u0_pin, hmask, rfl⟩)
    have hsing := subtotal_singleton S.smM V.wire p0 (mZero S) hp0
    have hev0 := sliceU_eval S (hFinZero N) (mZero S) pz
    have hsub_u0 : C.act ((Knobs.subtotal V.wire (Knobs.fullIPred (Mset S))).comp (sliceUWire S (hFinZero N)).op) pz =
        C.act (coordUWire S (zip (hFinZero N) (mZero S))).op pz + C.act (Knobs.subtotal V.wire pRest) u0_pin :=
      (C.act_comp (Knobs.subtotal V.wire (Knobs.fullIPred (Mset S))) (sliceUWire S (hFinZero N)).op pz).trans
        (hadd.trans (by rw [hsing]; exact congrArg (· + _) hev0))
    have hd1 : C.act (coordUWire S (zip (hFinZero N) (mZero S))).op pz - C.act (projXWire S).op pz ∈ C.repr ⊤ V.den :=
      view_eq_iff.mp heq1
    have hsum : (C.act (coordUWire S (zip (hFinZero N) (mZero S))).op pz + C.act (Knobs.subtotal V.wire pRest) u0_pin) -
        C.act (projXWire S).op pz ∈ C.repr ⊤ V.den := by
      simpa only [add_sub_right_comm] using (C.repr ⊤ V.den).add_mem hd1 hrest_den
    change V.view (C.act (Knobs.Arr.comp (Knobs.subtotal V.wire (Knobs.fullIPred (Mset S))) (sliceUWire S (hFinZero N)).op) pz) _ =
      projX S ((Amb S).view pz hpz)
    exact view_eq_iff.mpr (by dsimp only; exact (congrArg (· - _) hsub_u0).symm ▸ hsum)
  -- Step invariance: for `k < r`, `sWire (succ k) = sWire (cast k)` on `GtrZ S Z r` via `act_codiag_fubini`!
  have hstep_inv : ∀ k : Kset S, hval k < hval r →
      ∀ z : (Amb S).El ⊤, (GtrZ S Z r).contains z →
        (sWire (hFinSucc k)).hom z = (sWire (hFinCast k)).hom z := by
    intro k hkr z hz
    obtain ⟨_, _, hF, _, hout, hin⟩ := (mem_GtrZ S).mp hz
    -- On `z ∈ GtrZ S Z r`:
    -- 1. `∑_m u(cast k, m) = ∑_m (subtotal (outPred (k, m)) f) = ∑_{(m, v)} f(k, m, v)` (by Fubini on `(m, v) ↦ m`)
    -- 2. `∑_{m'} u(succ k, m') = ∑_{m'} (subtotal (inPred (k, m')) f) = ∑_{(m, v)} f(k, m, v)` (by Fubini on `(m, v) ↦ m + v`,
    --    since `f(k, m, v) = 0` whenever `|m| > k * R`, so every nonzero term has `|m + v| ≤ (k + 1) * R ≤ N * R = M`!)
    -- Therefore `∑_{m'} u(succ k, m') = ∑_m u(cast k, m)`, hence `sWire (succ k) z = sWire (cast k) z`!
    obtain ⟨pz, hpz, rfl⟩ := view_exists z
    let pf := C.act (projFWire S).op pz
    have hpf_mem : pf ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
      (congrArg (fun Z => pf ∈ C.repr ⊤ Z)
        (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp
        ((projFWire S).n hpz)
    -- Extract the layer-`k` slice `fk ∈ pi (Mset × Vset) V` of `pf`
    let sliceFK_op : κ.Arr (Knobs.pi (fun _ : Edge S => V.wire)) (Knobs.pi (fun _ : ProdObj (Mset S) (Vset S) => V.wire)) :=
      Knobs.tuple (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (zip k mv))
    let fk := C.act sliceFK_op pf
    have hfk_leg : LegalFam (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (zip k mv)) :=
      fun Q u => EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S)) (fun _ => inferInstance)
        (row_const V.wire) (boxedU_of_internal (zip_internal (internalConst Q.obj k) ⟨u, rfl⟩))
    have hfk_mem : fk ∈ C.repr ⊤ (C.piZone (prod_small S.smM S.smV) (fun _ => V.num)) :=
      (C.repr_pi (s := ⊤) (prod_small S.smM S.smV) (prod_small S.smM S.smV)
        hW_MV hN_MV fk).mpr fun mv => by
          dsimp only [fk, sliceFK_op]
          rw [← C.act_comp (Knobs.eval (fun _ : ProdObj (Mset S) (Vset S) => V.wire) mv)
            (Knobs.tuple (fun mv => Knobs.eval (fun _ : Edge S => V.wire) (zip k mv))) pf,
            κ.coherent.eval_tuple hW_MV hfk_leg]
          exact ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf).mp hpf_mem) (zip k mv)
    -- Clamp-add map `mv ↦ clamp_{[-M, M]}(val m + val v) : Arr (Mset × Vset) Mset`!
    obtain ⟨addM, haddM⟩ : ∃ addM : Arr (ProdObj (Mset S) (Vset S)) (Mset S),
        ∀ mv : ProdObj (Mset S) (Vset S),
          |ZSeg.val (left mv) + ZSeg.val (right mv)| ≤ S.M →
          ZSeg.val (ieval addM mv) = ZSeg.val (left mv) + ZSeg.val (right mv) := by
      obtain ⟨u_val, hu_val⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
        (internalComp CutSeq.zsegVal_internal (in_left (I := Mset S) (J := Vset S)))
        (internalComp CutSeq.zsegVal_internal (in_right (I := Mset S) (J := Vset S)))
      obtain ⟨jMV, αMV, hMV⟩ := obj_single_tok (ProdObj (Mset S) (Vset S))
      obtain ⟨jM, fM, hfM⟩ := hy_single_germ S.M
      let j := jMV.joint jM
      let qMV := Reidx.grow (Stage.le_joint_left jMV jM)
      let qM := Reidx.grow (Stage.le_joint_right jMV jM)
      have hnnM : ∀ᶠ s in base j, 0 ≤ fM (qM s) := by
        have h1 := S.nnM
        rw [reindexGerm hfM.symm qM, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h1
        exact (hyPred₂_iff (· ≤ ·)).mp h1
      have hlenM : zsegLen (-S.M) S.M = germ j (fun s => max (fM (qM s) - (-fM (qM s)) + 1).toNat 1) := by
        rw [reindexGerm hfM.symm qM, zsegLen]
        change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j _)) (germ j _) = _
        rw [hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (hnnM.mono fun s hs => (Nat.max_eq_left (by omega : 1 ≤ (fM (qM s) - (-fM (qM s)) + 1).toNat)).symm)
      have hMV_j : (ProdObj (Mset S) (Vset S)).token = g j (fun s => αMV (qMV s)) := atStage hMV qMV
      obtain ⟨r, vs, hvs⟩ := exists_pay ((tok_payload u_val).trans (arrTok hMV_j (fixedTok ℤ j)))
      let hMV' := atStage hMV_j r
      let hM' := atStage (fin_token hlenM) r
      let arr : Arr (ProdObj (Mset S) (Vset S)) (Mset S) :=
        pack (arrTok hMV' hM') (fun s x =>
          (if h : -fM (qM (r s)) ≤ vs s x ∧ vs s x ≤ fM (qM (r s)) then
            ⟨(vs s x + fM (qM (r s))).toNat, by omega⟩
          else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩ :
          Fin (max (fM (qM (r s)) - (-fM (qM (r s))) + 1).toNat 1)))
      have harr_pay : payload arr = pay r.stage (fun s x =>
          (if h : -fM (qM (r s)) ≤ vs s x ∧ vs s x ≤ fM (qM (r s)) then
            ⟨(vs s x + fM (qM (r s))).toNat, by omega⟩
          else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩ :
          Fin (max (fM (qM (r s)) - (-fM (qM (r s))) + 1).toNat 1))) :=
        payPack (arrTok hMV' hM') _
      refine ⟨arr, fun mv hbd => ?_⟩
      obtain ⟨q, mvs, hmvs⟩ := exists_pay ((tok_payload mv).trans hMV')
      have he := evalPay (atStage hM' q) (payAt harr_pay q) hmvs.symm
      have hv_out := valPay (reindexNat (reindexNat hlenM r) q) he
      have hv_sum : ZSeg.val (left mv) + ZSeg.val (right mv) = germ q.stage (fun s => vs (q s) (mvs s)) := by
        have h1 : hyMap₂ (fun a b : ℤ => a + b) (ZSeg.val (left mv)) (ZSeg.val (right mv)) = ieval u_val mv :=
          congrFun hu_val mv
        exact h1.trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hvs.symm q) hmvs.symm))
      have hM_j : S.M = germ j (fun s => fM (qM s)) := reindexGerm hfM.symm qM
      have hM_q : S.M = germ q.stage (fun s => fM (qM (r (q s)))) :=
        reindexGerm (reindexGerm hM_j r) q
      have hbd' : ∀ᶠ s in base q.stage, |vs (q s) (mvs s)| ≤ fM (qM (r (q s))) := by
        rw [hv_sum, hM_q, abs_germ] at hbd
        exact (hyPred₂_iff (· ≤ ·)).mp hbd
      rw [hv_sum]
      unfold ZSeg.val
      rw [hv_out, hM_q, hnatToInt, hyMap_germ]
      change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ q.stage _)) (germ q.stage _) = _
      rw [hyMap_germ, hyMap₂_germ]
      refine germ_eq.mpr ?_
      filter_upwards [hbd'] with s hs
      have h1 : -fM (qM (r (q s))) ≤ vs (q s) (mvs s) ∧ vs (q s) (mvs s) ≤ fM (qM (r (q s))) := abs_le.mp hs
      rw [dite_eq_left h1, Int.toNat_of_nonneg (by omega)]; ring
    -- Build fiber predicates `F_out m := {mv | left mv = m}` and `F_in m' := {mv | ieval addM mv = m'}` via `curryPred`!
    obtain ⟨F_out, hF_out⟩ : ∃ F_out : Arr (Mset S) (IPred (ProdObj (Mset S) (Vset S))),
        ∀ m mv, Truth (ieval (ieval F_out m) mv) ↔ left mv = m := by
      have hp : ∃ u : Arr (ProdObj (Mset S) (ProdObj (Mset S) (Vset S))) (fixed Prop),
          ∀ x, Truth (ieval u x) ↔ left (right x) = left x :=
        internal_equal_pair (I := ProdObj (Mset S) (ProdObj (Mset S) (Vset S)))
          (internalComp in_left in_right) in_left
      obtain ⟨f, hf⟩ := curryPred hp
      exact ⟨f, fun m mv => by simpa only [left_zip, right_zip] using hf m mv⟩
    obtain ⟨F_in, hF_in⟩ : ∃ F_in : Arr (Mset S) (IPred (ProdObj (Mset S) (Vset S))),
        ∀ m' mv, Truth (ieval (ieval F_in m') mv) ↔ ieval addM mv = m' := by
      have hp : ∃ u : Arr (ProdObj (Mset S) (ProdObj (Mset S) (Vset S))) (fixed Prop),
          ∀ x, Truth (ieval u x) ↔ ieval addM (right x) = left x :=
        internal_equal_pair (I := ProdObj (Mset S) (ProdObj (Mset S) (Vset S)))
          (internalComp ⟨addM, rfl⟩ in_right) in_left
      obtain ⟨f, hf⟩ := curryPred hp
      exact ⟨f, fun m' mv => by simpa only [left_zip, right_zip] using hf m' mv⟩
    obtain ⟨ιk, hιk0⟩ := zip_internal (P := ProdObj (Mset S) (Vset S))
      (internalConst (ProdObj (Mset S) (Vset S)) k) (internalId _)
    have hιk : ∀ mv : ProdObj (Mset S) (Vset S), ieval ιk mv = zip k mv := fun mv => (congrFun hιk0 mv).symm
    have hιk_inj : Function.Injective (ieval ιk) := fun a b hab => by
      rw [hιk a, hιk b] at hab
      have h1 := congrArg right hab; simpa only [right_zip] using h1
    -- For every `m`, `C.act (subtotal (outPred (k, m))) pf = C.act (subtotal (F_out m)) fk`!
    have hout_eq (m : Mset S) :
        C.act (Knobs.subtotal V.wire (ieval (outPred S) (zip k m))) pf =
        C.act (Knobs.subtotal V.wire (ieval F_out m)) fk := by
      have h1 := act_subtotal_pullback_inj (prod_small S.smM S.smV) (smEdge S)
        (C.piZone (smEdge S) (fun _ => V.num)) ιk hιk_inj
        (ieval (outPred S) (zip k m)) (ieval F_out m)
        (fun e he => by
          obtain ⟨hk_eq, _⟩ := (truth_outPred S (zip k m) e).mp he
          rw [left_zip] at hk_eq
          exact ⟨right e, by rw [hιk, ← hk_eq, prod_eta]⟩)
        (fun mv => by
          rw [hF_out m mv, hιk mv, truth_outPred, left_zip, right_zip, left_zip, right_zip, eq_self_iff_true, true_and])
        pf hpf_mem
      have hteq : (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk mv)) =
          (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (zip k mv)) :=
        funext fun mv => by rw [hιk mv]
      have hcomp : C.act ((Knobs.subtotal V.wire (ieval F_out m)).comp
          (Knobs.tuple fun i => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk i))) pf =
          C.act (Knobs.subtotal V.wire (ieval F_out m))
            (C.act (Knobs.tuple fun i => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk i)) pf) :=
        C.act_comp _ _ pf
      rw [h1, hcomp, hteq]
    -- For every `m'`, `C.act (subtotal (inPred (k, m'))) pf - C.act (subtotal (F_in m')) fk ∈ C.repr ⊤ V.den`!
    have hin_sub_den (m' : Mset S) :
        C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k m'))) pf -
        C.act (Knobs.subtotal V.wire (ieval F_in m')) fk ∈ C.repr ⊤ V.den := by
      -- First pull back `inPred (k, m')` along `ιk` to `qIn m' := {mv | val (left mv) + val (right mv) = val m'}`!
      obtain ⟨qIn, hqIn0⟩ := internalComp ⟨ieval (inPred S) (zip k m'), rfl⟩ ⟨ιk, rfl⟩
      have hqIn : ∀ mv, Truth (ieval qIn mv) ↔ Truth (ieval (ieval (inPred S) (zip k m')) (ieval ιk mv)) :=
        fun mv => by rw [← congrFun hqIn0 mv]
      have h1 := act_subtotal_pullback_inj (prod_small S.smM S.smV) (smEdge S)
        (C.piZone (smEdge S) (fun _ => V.num)) ιk hιk_inj
        (ieval (inPred S) (zip k m')) qIn
        (fun e he => by
          obtain ⟨hk_eq, _⟩ := (truth_inPred S (zip k m') e).mp he
          rw [left_zip] at hk_eq
          exact ⟨right e, by rw [hιk, ← hk_eq, prod_eta]⟩)
        hqIn pf hpf_mem
      have hteq : (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk mv)) =
          (fun mv : ProdObj (Mset S) (Vset S) => Knobs.eval (fun _ : Edge S => V.wire) (zip k mv)) :=
        funext fun mv => by rw [hιk mv]
      have hcomp : C.act ((Knobs.subtotal V.wire qIn).comp
          (Knobs.tuple fun i => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk i))) pf =
          C.act (Knobs.subtotal V.wire qIn)
            (C.act (Knobs.tuple fun i => Knobs.eval (fun _ : Edge S => V.wire) (ieval ιk i)) pf) :=
        C.act_comp _ _ pf
      rw [h1, hcomp, hteq]
      -- Now compare `qIn` and `F_in m'` on `fk` using `act_subtotal_mask_sub`!
      -- Define `U_mv mv := if |val (left mv)| ≤ k * R then V.num else V.den`:
      have hU_leg : LegalFam (fun mv : ProdObj (Mset S) (Vset S) =>
          if |ZSeg.val (left mv)| ≤ hnatToInt (hval k) * R then V.num else V.den) := by
        obtain ⟨w, hw⟩ := internal_int_abs_le
          (internalComp CutSeq.zsegVal_internal in_left)
          (internalConst (ProdObj (Mset S) (Vset S)) (B := fixed ℤ) (hnatToInt (hval k) * R))
        intro Q u
        obtain ⟨v, hv⟩ := legalMap_of_internal ⟨w, rfl⟩ Q u
        exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.num Q) ((C.zoneAll _).legal_all V.den Q)
          (fun q hq => by dsimp only; rw [ite_eq_left ((hw _).mp (by rwa [← congrFun hv q] at hq))])
          (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hw _).mpr h))])
      have hfk_U : fk ∈ C.repr ⊤ (C.piZone (prod_small S.smM S.smV)
          (fun mv => if |ZSeg.val (left mv)| ≤ hnatToInt (hval k) * R then V.num else V.den)) := by
        refine (C.repr_pi (s := ⊤) (prod_small S.smM S.smV) (prod_small S.smM S.smV)
          hW_MV hU_leg fk).mpr fun mv => ?_
        split_ifs with hle
        · exact ((C.repr_pi (s := ⊤) (prod_small S.smM S.smV) (prod_small S.smM S.smV)
            hW_MV hN_MV fk).mp hfk_mem) mv
        · have hfe := hF (zip k mv)
          simp only [left_zip, right_zip, ite_eq_right (fun h : hval k < hval r ∧ _ => hle h.2)] at hfe
          have hcf0 : coordF S (zip k mv) ((Amb S).view pz hpz) = 0 := sub_mem_bot.mp hfe
          have hev : C.act (Knobs.eval (fun _ : ProdObj (Mset S) (Vset S) => V.wire) mv) fk =
              C.act (coordFWire S (zip k mv)).op pz := by
            have h1 := C.act_comp (Knobs.eval (fun _ : ProdObj (Mset S) (Vset S) => V.wire) mv) sliceFK_op pf
            have h2 := congrArg (fun op => C.act op pf) (κ.coherent.eval_tuple (i := mv) hW_MV hfk_leg)
            have h3 := C.act_comp (Knobs.eval (fun _ : Edge S => V.wire) (zip k mv)) (projFWire S).op pz
            exact h1.symm.trans (h2.trans h3.symm)
          rw [hev]; exact view_eq_zero_iff.mp hcf0
      refine act_subtotal_mask_sub (prod_small S.smM S.smV) hU_leg V.den qIn (ieval F_in m') ?_ hfk_U
      intro mv
      by_cases hle : |ZSeg.val (left mv)| ≤ hnatToInt (hval k) * R
      · left
        rw [hqIn mv, hιk mv, truth_inPred, left_zip, right_zip, left_zip, right_zip, eq_self_iff_true, true_and, hF_in m' mv]
        have hsum_bd : |ZSeg.val (left mv) + ZSeg.val (right mv)| ≤ S.M := by
          have hv_lo : -R ≤ ZSeg.val (right mv) := zseg_lo (right mv)
          have hR_le : -R ≤ R := by
            obtain ⟨j, fR, hfR⟩ := hy_single_germ R
            have hnn := S.nnR
            rw [← hfR] at hnn ⊢
            rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
            change hyMap (fun z : ℤ => -z) (germ j fR) ≤ germ j fR
            rw [hyMap_germ]
            exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hnn).mono fun _ h => by omega)
          have hv_hi : ZSeg.val (right mv) ≤ R := zseg_hi hR_le (right mv)
          have hkN : hval k < N := hFin_val_lt k
          obtain ⟨j1, f1, f2, h1, h2⟩ := hy_pair_germ (ZSeg.val (left mv)) (ZSeg.val (right mv))
          obtain ⟨j2, fk', fN, hk', hN'⟩ := hy_pair_germ (hval k) N
          obtain ⟨j3, fR, hfR⟩ := hy_single_germ R
          let j12 := j1.joint j2; let j := j12.joint j3
          let q1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp (Reidx.grow (Stage.le_joint_left j12 j3))
          let q2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp (Reidx.grow (Stage.le_joint_left j12 j3))
          let q3 := Reidx.grow (Stage.le_joint_right j12 j3)
          have e1 := reindexGerm h1.symm q1; have e2 := reindexGerm h2.symm q1
          have ek := reindexGerm hk'.symm q2; have eN := reindexGerm hN'.symm q2
          have eR := reindexGerm hfR.symm q3
          have hle_g : ∀ᶠ s in base j, |f1 (q1 s)| ≤ (fk' (q2 s) : ℤ) * fR (q3 s) := by
            rw [e1, ek, eR, abs_germ, hnatToInt, hyMap_germ] at hle
            change _ ≤ hyMap₂ (fun a b : ℤ => a * b) (germ j _) (germ j _) at hle
            rw [hyMap₂_germ] at hle; exact (hyPred₂_iff (· ≤ ·)).mp hle
          have hlo_g : ∀ᶠ s in base j, -fR (q3 s) ≤ f2 (q1 s) := by
            rw [e2, eR] at hv_lo; change hyMap (fun z : ℤ => -z) (germ j _) ≤ _ at hv_lo
            rw [hyMap_germ] at hv_lo; exact (hyPred₂_iff (· ≤ ·)).mp hv_lo
          have hhi_g : ∀ᶠ s in base j, f2 (q1 s) ≤ fR (q3 s) := by
            rw [e2, eR] at hv_hi; exact (hyPred₂_iff (· ≤ ·)).mp hv_hi
          have hkN_g : ∀ᶠ s in base j, fk' (q2 s) < fN (q2 s) := by
            rw [ek, eN] at hkN; exact (hyPred₂_iff (· < ·)).mp hkN
          have hnnR_g : ∀ᶠ s in base j, 0 ≤ fR (q3 s) := by
            have hnn := S.nnR
            rw [eR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
            exact (hyPred₂_iff (· ≤ ·)).mp hnn
          change |ZSeg.val (left mv) + ZSeg.val (right mv)| ≤ hnatToInt N * R
          rw [e1, e2, eN, eR, hnatToInt, hyMap_germ]
          change |hyMap₂ (fun a b : ℤ => a + b) (germ j _) (germ j _)| ≤
            hyMap₂ (fun a b : ℤ => a * b) (germ j _) (germ j _)
          rw [hyMap₂_germ, abs_germ, hyMap₂_germ]
          refine (hyPred₂_iff (· ≤ ·)).mpr ?_
          filter_upwards [hle_g, hlo_g, hhi_g, hkN_g, hnnR_g] with s hle_s hlo_s hhi_s hkN_s hnnR_s
          have hkn1 : (fk' (q2 s) : ℤ) + 1 ≤ (fN (q2 s) : ℤ) := by omega
          have hm1 : ((fk' (q2 s) : ℤ) + 1) * fR (q3 s) ≤ (fN (q2 s) : ℤ) * fR (q3 s) :=
            mul_le_mul_of_nonneg_right hkn1 hnnR_s
          have habs2 : |f2 (q1 s)| ≤ fR (q3 s) := abs_le.mpr ⟨hlo_s, hhi_s⟩
          exact (abs_add_le _ _).trans (by linarith)
        constructor
        · intro heq; exact zseg_val_inj (by rw [haddM mv hsum_bd, heq])
        · intro heq; rw [← haddM mv hsum_bd, heq]
      · right; rw [ite_eq_right hle]
    -- Now compare `codiag (sliceU (cast k) z)` and `codiag (sliceU (succ k) z)` via `act_codiag_fubini`!
    have hcod_out : C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinCast k)).op pz) -
        C.act (Knobs.codiag (ProdObj (Mset S) (Vset S)) V.wire) fk ∈ C.repr ⊤ V.den := by
      have hfub := act_codiag_fubini (prod_small S.smM S.smV) S.smM
        (C.piZone (prod_small S.smM S.smV) (fun _ => V.num))
        (in_left.choose) F_out (fun m mv => by rw [hF_out, ← congrFun in_left.choose_spec mv]) fk hfk_mem
      rw [hfub, C.act_comp, ← C.act_sub]
      refine zone_image_subtotal_mask_le S.smM hD_M
        (Knobs.fullIPred (Mset S)) V.den (fun _ _ => le_rfl) ⊤ ((C.repr_image _ _ _).mpr ⟨_, ?_, rfl⟩)
      refine (C.repr_pi (s := ⊤) S.smM S.smM hW_M hD_M _).mpr fun m => ?_
      rw [C.act_sub]
      have h1 := sliceU_eval S (hFinCast k) m pz
      have hF_out_leg : LegalFam (fun m' : Mset S => Knobs.subtotal V.wire (ieval F_out m')) :=
        fun Q u => EnginePlot.Coherent.legal_subtotal (P := Q) (indexPlot_const Q (ProdObj (Mset S) (Vset S)))
          (fun _ => inferInstance) (κ.allWire.legal_all V.wire Q)
          (boxedU_of_internal (internalComp ⟨F_out, rfl⟩ ⟨u, rfl⟩))
      have h2 : C.act (Knobs.eval (fun _ : Mset S => V.wire) m)
          (C.act (Knobs.tuple (fun m' => Knobs.subtotal V.wire (ieval F_out m'))) fk) =
          C.act (Knobs.subtotal V.wire (ieval F_out m)) fk :=
        (C.act_comp (Knobs.eval (fun _ : Mset S => V.wire) m) _ fk).symm.trans
          (congrArg (fun op => C.act op fk) (κ.coherent.eval_tuple hW_M hF_out_leg))
      rw [h1, h2, ← hout_eq m]
      have ho := hout (zip k m) (by simpa only [left_zip] using hkr)
      simp only [left_zip, right_zip] at ho
      exact view_eq_iff.mp ho
    have hcod_in : C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinSucc k)).op pz) -
        C.act (Knobs.codiag (ProdObj (Mset S) (Vset S)) V.wire) fk ∈ C.repr ⊤ V.den := by
      have hfub := act_codiag_fubini (prod_small S.smM S.smV) S.smM
        (C.piZone (prod_small S.smM S.smV) (fun _ => V.num))
        addM F_in hF_in fk hfk_mem
      rw [hfub, C.act_comp, ← C.act_sub]
      refine zone_image_subtotal_mask_le S.smM hD_M
        (Knobs.fullIPred (Mset S)) V.den (fun _ _ => le_rfl) ⊤ ((C.repr_image _ _ _).mpr ⟨_, ?_, rfl⟩)
      refine (C.repr_pi (s := ⊤) S.smM S.smM hW_M hD_M _).mpr fun m' => ?_
      rw [C.act_sub]
      have h1 := sliceU_eval S (hFinSucc k) m' pz
      have hF_in_leg : LegalFam (fun m0 : Mset S => Knobs.subtotal V.wire (ieval F_in m0)) :=
        fun Q u => EnginePlot.Coherent.legal_subtotal (P := Q) (indexPlot_const Q (ProdObj (Mset S) (Vset S)))
          (fun _ => inferInstance) (κ.allWire.legal_all V.wire Q)
          (boxedU_of_internal (internalComp ⟨F_in, rfl⟩ ⟨u, rfl⟩))
      have h2 : C.act (Knobs.eval (fun _ : Mset S => V.wire) m')
          (C.act (Knobs.tuple (fun m0 => Knobs.subtotal V.wire (ieval F_in m0))) fk) =
          C.act (Knobs.subtotal V.wire (ieval F_in m')) fk :=
        (C.act_comp (Knobs.eval (fun _ : Mset S => V.wire) m') _ fk).symm.trans
          (congrArg (fun op => C.act op fk) (κ.coherent.eval_tuple hW_M hF_in_leg))
      rw [h1, h2]
      have hi := hin (zip k m') (by simpa only [left_zip] using hkr)
      simp only [left_zip, right_zip] at hi
      have hd1 : C.act (coordUWire S (zip (hFinSucc k) m')).op pz -
          C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k m'))) pf ∈ C.repr ⊤ V.den := view_eq_iff.mp hi
      have hd2 := hin_sub_den m'
      have hsum : (C.act (coordUWire S (zip (hFinSucc k) m')).op pz -
          C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k m'))) pf) +
          (C.act (Knobs.subtotal V.wire (ieval (inPred S) (zip k m'))) pf -
          C.act (Knobs.subtotal V.wire (ieval F_in m')) fk) ∈ C.repr ⊤ V.den :=
        (C.repr ⊤ V.den).add_mem hd1 hd2
      simpa only [sub_add_sub_cancel] using hsum
    -- Subtract `hcod_in` and `hcod_out`!
    have hdiff_den : C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinSucc k)).op pz) -
        C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinCast k)).op pz) ∈ C.repr ⊤ V.den := by
      have h := (C.repr ⊤ V.den).sub_mem hcod_in hcod_out
      simpa only [sub_sub_sub_cancel_right] using h
    change (subWireMap _ _).hom ((Amb S).view pz hpz) = (subWireMap _ _).hom ((Amb S).view pz hpz)
    rw [subWireMap_apply, subWireMap_apply]
    congr 1
    exact view_eq_iff.mpr (by
      dsimp only [WireMap.comp, subtotalWireMap]
      have hc1 : C.act ((Knobs.subtotal V.wire (Knobs.fullIPred (Mset S))).comp (sliceUWire S (hFinSucc k)).op) pz =
          C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinSucc k)).op pz) := C.act_comp _ _ pz
      have hc2 : C.act ((Knobs.subtotal V.wire (Knobs.fullIPred (Mset S))).comp (sliceUWire S (hFinCast k)).op) pz =
          C.act (Knobs.codiag (Mset S) V.wire) (C.act (sliceUWire S (hFinCast k)).op pz) := C.act_comp _ _ pz
      exact (congrArg₂ (· - ·) hc1 hc2).symm ▸ hdiff_den)
  -- Now telescope `L(t) := ((sWire t).hom.image (GtrZ S Z r)).dim` from `0` to `r` via `hsum_hFin_step`!
  intro t htr
  let rNat := hval r
  have mr : G.Mod (hnatToReal rNat) := by
    have hle : hnatToReal rNat ≤ hnatToReal N := by
      have h1 : hval r ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ (hval r) N
      dsimp only [rNat]
      rw [← hfr, ← hfN] at h1 ⊢
      simp only [hnatToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    obtain ⟨n, hn⟩ := mod_iff.mp S.modN
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]; exact hle.trans (le_abs_self _)
  -- Embed `HFin (rNat + 1) → Tset S = HFin (N + 1)` cleanly via `hFin_embed`
  obtain ⟨emb, hemb⟩ : ∃ emb : Arr (HFin (rNat + 1)) (Tset S), ∀ i, hval (ieval emb i) = hval i :=
    hFin_embed (by
      have h1 : hval r ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ (hval r) N
      dsimp only [rNat]
      rw [← hfr, ← hfN] at h1 ⊢
      rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      change hyMap₂ (fun a b : ℕ => a + b) (germ j fr) (germ j (fun _ => 1)) ≤
        hyMap₂ (fun a b : ℕ => a + b) (germ j fN) (germ j (fun _ => 1))
      rw [hyMap₂_germ, hyMap₂_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => Nat.succ_le_succ h))
  let L : HFin (rNat + 1) → G.R := fun i => ((sWire (ieval emb i)).hom.image (GtrZ S Z r)).dim
  have hL_app : ∃ u : Arr (HFin (rNat + 1)) (fixed ℝ), Approx L u := by
    have smR1 : G.Small (HFin (rNat + 1)) :=
      ⟨(finite_fin (rNat + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mr (mod_one G)⟩
    apply FrameMetric.legalSubVal_dim (small_testable smR1) (u := fun i => (sWire (ieval emb i)).hom.image (GtrZ S Z r))
    intro Q u
    -- `((sWire t).hom.image U).zone = C.zoneSup (C.imageZone U.zone (sWire t).op) V.den`!
    have hs_leg : κ.arrSpace.plot (I := Q) (fun q => Law.code (sWire (ieval emb (ieval u q))).op) := by
      have hT : IsInternal (A := Q.obj) (B := Tset S) (fun q => ieval emb (ieval u q)) :=
        internalComp ⟨emb, rfl⟩ ⟨u, rfl⟩
      have hslice : κ.arrSpace.plot (I := Q) (fun q => Law.code (sliceUWire S (ieval emb (ieval u q))).op) := by
        apply EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all _ Q) (indexPlot_const Q (Mset S))
          (fun _ => κ.arity S.smM) (row_const V.wire)
        intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hidx : IsInternal (A := P.obj) (B := Node S) (fun p => zip (ieval emb (ieval u (ieval v p))) (k p)) := by
            have : (fun p : P => zip (ieval emb (ieval u (ieval v p))) (k p)) =
                fun p => zip (ieval emb (ieval u (ieval v p))) (ieval ka p) := funext fun p => by rw [hkeq p]
            rw [this]
            exact zip_internal (internalComp (B := Q.obj) hT ⟨v, rfl⟩) ⟨ka, rfl⟩
          have hev := EnginePlot.Coherent.legal_eval (indexPlot_const P (Node S))
            (fun _ => κ.arity (smNode S)) (row_const V.wire) (boxedU_of_internal hidx)
          exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
            (κ.allWire.legal_all _ P) hev ((κ.allArr _ _).legal_all (projUWire S).op P)
        · exact κ.arrSpace.empty hne _
      have hc := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q) ((κ.allArr _ _).legal_all (Knobs.codiag (Mset S) V.wire) Q) hslice
      exact EnginePlot.Coherent.legal_hsub (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all (projXWire S).op Q)
    have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => V.wire)
      (fun _ => (GtrZ S Z r).zone) (fun q => (sWire (ieval emb (ieval u q))).op)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all _ Q) hs_leg
    have hprod := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all _ Q)
    have hsup := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod ((κ.allArr _ _).legal_all _ Q)
    convert hsup using 1; funext q; congr 1
    dsimp only
    exact Hom.wireMap_image_zone (sWire (ieval emb (ieval u q))) (GtrZ S Z r)
  -- For every `i : HFin rNat`, `L (hFinSucc i) = L (hFinCast i)` by `hstep_inv`!
  have hL_step : ∀ i : HFin rNat, L (hFinSucc i) = L (hFinCast i) := fun i => by
    obtain ⟨k, hk⟩ : ∃ k : Kset S, hval k = hval i := by
      have hlt : hval i < N := lt_of_lt_of_le (hFin_val_lt i) (hFin_val_le r)
      exact hFin_of_lt hlt
    have hc : ieval emb (hFinCast i) = hFinCast k := hFin_val_inj (by rw [hemb, hFinCast_val, hFinCast_val, hk])
    have hs : ieval emb (hFinSucc i) = hFinSucc k := hFin_val_inj (by rw [hemb, hFinSucc_val, hFinSucc_val, hk])
    have hkr : hval k < hval r := by rw [hk]; exact hFin_val_lt i
    have him_eq : (sWire (ieval emb (hFinSucc i))).hom.image (GtrZ S Z r) =
        (sWire (ieval emb (hFinCast i))).hom.image (GtrZ S Z r) := by
      rw [hc, hs]
      apply le_antisymm <;> apply sub_le_iff_top.mpr <;> intro y hy <;>
        obtain ⟨z, hz, rfl⟩ := (Hom.mem_image _ _ y).mp hy <;>
        refine (Hom.mem_image _ _ _).mpr ⟨z, hz, ?_⟩
      · exact (hstep_inv k hkr z hz).symm
      · exact hstep_inv k hkr z hz
    dsimp only [L]; rw [him_eq]
  have hL0 : L (hFinZero rNat) = 0 := by
    have hz : ieval emb (hFinZero rNat) = hFinZero N := hFin_val_inj (by rw [hemb, hFinZero_val, hFinZero_val])
    dsimp only [L]; rw [hz]
    have hbot : (sWire (hFinZero N)).hom.image (GtrZ S Z r) = ⊥ := by
      apply bot_unique; apply (image_le_iff _).mpr
      exact hbase.trans (by apply sub_le_iff_top.mpr; intro z hz; rw [Hom.mem_preimage]; exact sub_mem_bot.mpr ((HomOps.mem_ker _).mp hz))
    rw [hbot, sub_bot_dim]
  -- Pick `i_t : HFin (rNat + 1)` with `hval i_t = hval t` and telescope from `0` to `i_t`!
  have hLt_zero : ((sWire t).hom.image (GtrZ S Z r)).dim = 0 := by
    have mt : G.Mod (hnatToReal (hval t)) := by
      have hle : hnatToReal (hval t) ≤ hnatToReal rNat := by
        obtain ⟨j, ft, fr, hft, hfr⟩ := hy_pair_germ (hval t) (hval r)
        dsimp only [rNat]
        rw [← hft, ← hfr] at htr ⊢
        simp only [hnatToReal, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp htr).mono fun _ h => by exact_mod_cast h)
      obtain ⟨n, hn⟩ := mod_iff.mp mr
      refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
      rw [abs_of_nonneg (real_nat_nn _)]; exact hle.trans (le_abs_self _)
    obtain ⟨embT, hembT⟩ : ∃ embT : Arr (HFin (hval t + 1)) (HFin (rNat + 1)), ∀ j, hval (ieval embT j) = hval j :=
      hFin_embed (by
        obtain ⟨j, ft, fr, hft, hfr⟩ := hy_pair_germ (hval t) (hval r)
        dsimp only [rNat]
        rw [← hft, ← hfr] at htr ⊢
        rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
        change hyMap₂ (fun a b : ℕ => a + b) (germ j ft) (germ j (fun _ => 1)) ≤
          hyMap₂ (fun a b : ℕ => a + b) (germ j fr) (germ j (fun _ => 1))
        rw [hyMap₂_germ, hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp htr).mono fun _ h => Nat.succ_le_succ h))
    have hLT_app : ∃ u, Approx (fun j : HFin (hval t + 1) => L (ieval embT j)) u := by
      obtain ⟨u, hu⟩ := hL_app
      obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨embT, rfl⟩
      exact ⟨w, fun j => by rw [← congrFun hw j]; exact hu (ieval embT j)⟩
    have htel := hsum_hFin_step' mt (f := fun j => L (ieval embT j)) hLT_app
    have hdiff : hsum (I := HFin (hval t)) (fun k => L (ieval embT (hFinSucc k)) - L (ieval embT (hFinCast k))) = 0 := by
      have hfun : (fun k : HFin (hval t) => L (ieval embT (hFinSucc k)) - L (ieval embT (hFinCast k))) = fun _ => 0 :=
        funext fun k => by
          obtain ⟨i, hi⟩ : ∃ i : HFin rNat, hval i = hval k := hFin_of_lt (lt_of_lt_of_le (hFin_val_lt k) htr)
          have h1 : ieval embT (hFinCast k) = hFinCast i := hFin_val_inj (by rw [hembT, hFinCast_val, hFinCast_val, hi])
          have h2 : ieval embT (hFinSucc k) = hFinSucc i := hFin_val_inj (by rw [hembT, hFinSucc_val, hFinSucc_val, hi])
          rw [h1, h2, hL_step i, sub_self]
      rw [hfun, hsum_const ⟨(finite_fin _).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mt⟩ 0, mul_zero]
    have h0' : L (ieval embT (hFinZero (hval t))) = 0 := by
      have h1 : ieval embT (hFinZero (hval t)) = hFinZero rNat := hFin_val_inj (by rw [hembT, hFinZero_val, hFinZero_val])
      rw [h1, hL0]
    have ht' : ieval emb (ieval embT (hFinLast (hval t))) = t :=
      hFin_val_inj (by rw [hemb, hembT, hFinLast_val])
    rw [hdiff, h0', sub_zero] at htel
    have h1 : L (ieval embT (hFinLast (hval t))) = 0 := htel.symm
    dsimp only [L] at h1; rwa [ht'] at h1
  have hbot : (sWire t).hom.image (GtrZ S Z r) = ⊥ :=
    (sub_eq_of_le_of_dim_ge bot_le (by rw [hLt_zero, sub_bot_dim])).symm
  apply sub_le_iff_top.mpr; intro z hz
  rw [HomOps.mem_ker]
  exact sub_mem_bot.mp (hbot ▸ (Hom.mem_image _ _ _).mpr ⟨z, hz, rfl⟩)

/-- Corollary: `(projX S).image (GtrZ S Z r)` is covered by `⋁_{m ∈ Mset} (coordU S (zip r m)).image (GtrZ S Z r)`. -/
theorem GtrZ_image_le_join (Z : V.Sub) (r : Tset S)
    (hleg : LegalFam (fun m : Mset S => ((coordU S (zip r m)).image (GtrZ S Z r)).zone)) :
    (projX S).image (GtrZ S Z r) ≤
      subJoin S.smM (fun m => (coordU S (zip r m)).image (GtrZ S Z r)) hleg := by
  letI : κ.Ar (Mset S) := κ.arity S.smM
  have hW_M : LegalFam (fun _ : Mset S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hpu := GtrZ_partition_unity S Z r r le_rfl
  apply (image_le_iff (projX S)).mpr
  apply sub_le_iff_top.mpr; intro z hz
  rw [Hom.mem_preimage]
  have heq : (subtotalWireMap S.smM V (Knobs.fullIPred (Mset S))).hom ((sliceUWire S r).hom z) = projX S z := by
    have hk := (HomOps.mem_ker _).mp (hpu hz)
    rw [subWireMap_apply, sub_eq_zero] at hk
    exact (wireMap_comp_apply _ _ z).symm.trans hk
  rw [← heq]
  refine (Hom.mem_image (codiagHom S.smM V) _ _).mpr ⟨(sliceUWire S r).hom z, ?_, rfl⟩
  obtain ⟨pz, hpz, rfl⟩ := view_exists z
  refine (Sub.view_mem _ _).mpr ?_
  change C.act (sliceUWire S r).op pz ∈ C.repr ⊤ (C.piZone S.smM (fun m => ((coordU S (zip r m)).image (GtrZ S Z r)).zone))
  refine (C.repr_pi (s := ⊤) S.smM S.smM hW_M hleg _).mpr fun m => ?_
  exact (sliceU_eval S r m pz).symm ▸ ((Sub.view_mem _ _).mp ((Hom.mem_image _ _ _).mpr ⟨(Amb S).view pz hpz, hz, rfl⟩))

end SymmetryAndUnity

end DpBounds

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
