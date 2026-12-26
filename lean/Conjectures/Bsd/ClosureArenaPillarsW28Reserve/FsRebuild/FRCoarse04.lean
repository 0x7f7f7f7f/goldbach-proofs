import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0bSpec
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 04/06: concatenation of the rebuild chain parts
   FR04bFeeProbe, FR04dPlateAndCabinet, FR04eChargedSlot, FR04fCurrentAndReady. -/

section FR04bFeeProbe

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Fee/{Probe,Ends,Potential}.lean`).

Exact `Op.rank` properties (`sts_eq_of_hasSt`, `sts_nonneg_of_le_one`, `hasSt_of_mem_Icc`,
`op_rawRank_le_hcard`, `op_rank_nonneg`, `sum_rank_opBlockExact`),
`feeKeep_{nonneg,le_one}`, `probeKeepExact_{nonneg,le_one}`,
`clipsFixed_{unram,ram}`, `prongFixed_bot`, `potFixed_bot`,
`phiFixed_bot`, `phiFixed_eq_potFixed`, anchored directly on
`Conjectures.Bsd.ShaOpsSweetspotV2` (`p643`, zero `W7bRebuildTheoryFixed`).
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed

open Classical
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.OpExtras

/-! ## 1. `sts`, `Op.rank` Helpers & `sum_rank_opBlockExact` -/

private theorem stamp_width_pos_probe (s : Stamp) : 0 < s.width :=
  mul_pos s.t_pos s.toBand.ell_pos

private theorem std_two_pow (k : ℕ) : std ((2 : ℝ) ^ k) = (2 : Hy ℝ) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
  | succ k ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl

private theorem std_neg' (a : ℝ) : std (-a) = -std a :=
  eq_neg_of_add_eq_zero_left (by rw [← std_add, neg_add_cancel]; exact hy_zero_eq.symm)

private theorem sts_nonneg_of_le_one {x : Hy ℝ} (h0 : (0 : Hy ℝ) ≤ x) (h1 : x ≤ (1 : Hy ℝ)) :
    0 ≤ sts x := by
  unfold sts
  refine le_csSup ?_ ?_
  · refine ⟨1, fun a ha => ?_⟩
    by_contra hgt; push Not at hgt
    have hlt : (1 : Hy ℝ) < std a := by
      have he : (1 : Hy ℝ) = std 1 := hy_one_eq.symm
      rw [he]; exact std_strictMono hgt
    exact not_lt.mpr (ha.trans h1) hlt
  · change EmbedStd.up (0 : ℝ) ≤ x
    have he : EmbedStd.up (0 : ℝ) = (0 : Hy ℝ) := hy_zero_eq
    rw [he]; exact h0

private theorem sts_eq_of_hasSt {x : Hy ℝ} {a : ℝ} (h : HasSt x a) : sts x = a := by
  unfold sts
  have hle : ∀ b : ℝ, EmbedStd.up b ≤ x → b ≤ a := fun b hb => by
    by_contra hgt; push Not at hgt
    exact not_lt.mpr hb (hasSt_strict_lt h (hasSt_std b) hgt)
  have hlt : ∀ b : ℝ, b < a → EmbedStd.up b ≤ x := fun b hb =>
    (hasSt_strict_lt (hasSt_std b) h hb).le
  refine le_antisymm (csSup_le ⟨a - 1, hlt (a - 1) (by linarith)⟩ hle) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hmem : a - ε ≤ sSup {b : ℝ | EmbedStd.up b ≤ x} :=
    le_csSup ⟨a, hle⟩ (hlt (a - ε) (by linarith))
  linarith

private theorem hasSt_of_mem_Icc {x : Hy ℝ} (h0 : (0 : Hy ℝ) ≤ x) (h1 : x ≤ (1 : Hy ℝ)) :
    HasSt x (sts x) := by
  have hbdd : BddAbove {b : ℝ | EmbedStd.up b ≤ x} := by
    refine ⟨1, fun b hb => ?_⟩
    by_contra hgt; push Not at hgt
    have he : EmbedStd.up (1 : ℝ) = (1 : Hy ℝ) := hy_one_eq
    exact not_lt.mpr (hb.trans h1) (he ▸ std_strictMono hgt)
  have hne : {b : ℝ | EmbedStd.up b ≤ x}.Nonempty := by
    refine ⟨0, ?_⟩
    change EmbedStd.up (0 : ℝ) ≤ x
    have he : EmbedStd.up (0 : ℝ) = (0 : Hy ℝ) := hy_zero_eq
    rw [he]; exact h0
  intro hg
  obtain ⟨k, hk⟩ := grow_two_iff.mp hg
  have hε : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  obtain ⟨b, hb_mem, hb_gt⟩ := exists_lt_of_lt_csSup hne (show sts x - ((2 : ℝ) ^ k)⁻¹ < sts x by linarith)
  have hnot : ¬ (EmbedStd.up (sts x + ((2 : ℝ) ^ k)⁻¹) ≤ x) := fun hmem =>
    not_lt.mpr (le_csSup hbdd hmem) (show sts x < sts x + ((2 : ℝ) ^ k)⁻¹ by linarith)
  have hlow : -std (((2 : ℝ) ^ k)⁻¹) < x - std (sts x) := by
    have hs1 : std (sts x - ((2 : ℝ) ^ k)⁻¹) < std b := std_strictMono hb_gt
    have hs2 : std b ≤ x := hb_mem
    have hsub : std (sts x - ((2 : ℝ) ^ k)⁻¹) = std (sts x) - std (((2 : ℝ) ^ k)⁻¹) := by
      rw [sub_eq_add_neg, std_add, std_neg', sub_eq_add_neg]
    linarith
  have hhi : x - std (sts x) < std (((2 : ℝ) ^ k)⁻¹) := by
    have hlt : x < std (sts x + ((2 : ℝ) ^ k)⁻¹) := lt_of_not_ge hnot
    rw [std_add] at hlt
    linarith
  have habs : |x - std (sts x)| < std (((2 : ℝ) ^ k)⁻¹) := abs_lt.mpr ⟨hlow, hhi⟩
  have hpow_pos : (0 : Hy ℝ) < (2 : Hy ℝ) ^ k := by
    have hzero : (0 : Hy ℝ) = std 0 := hy_zero_eq.symm
    rw [← std_two_pow, hzero]; exact std_strictMono (by positivity)
  have hmul := mul_lt_mul_of_pos_left habs hpow_pos
  have hprod : (2 : Hy ℝ) ^ k * std (((2 : ℝ) ^ k)⁻¹) = 1 := by
    rw [← std_two_pow, ← std_mul, mul_inv_cancel₀ (by positivity)]
    exact hy_one_eq.symm
  rw [hprod] at hmul
  rw [abs_one] at hk
  exact not_le_of_gt hmul hk

private theorem hasSt_sum {ι : Type*} (s : Finset ι) {f : ι → Hy ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, HasSt (f i) (g i)) :
    HasSt (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasSt_zero
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasSt_add hf.1 (ih hf.2)

private theorem hnatToReal_div_le_one {a b : Hy ℕ} (h : a ≤ b) :
    hnatToReal a / hnatToReal b ≤ (1 : Hy ℝ) := by
  rcases eq_or_lt_of_le (hnatToReal_nonneg b) with hb0 | hbpos
  · rw [← hb0, div_zero]; exact zero_le_one
  · rw [div_le_one hbpos]
    obtain ⟨ja, av, ha⟩ := hy_single_germ a
    obtain ⟨jb, bv, hb⟩ := hy_single_germ b
    let jt := ja.joint jb
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left ja jb)
    let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right ja jb)
    have h1 : a = germ jt (fun k => av (q1 k)) := ha.symm.trans (germ_reidx q1 av).symm
    have h2 : b = germ jt (fun k => bv (q2 k)) := hb.symm.trans (germ_reidx q2 bv).symm
    rw [h1, h2] at h ⊢
    unfold hnatToReal
    rw [hyMap_germ, hyMap_germ]
    have hev : ∀ᶠ k in base jt, av (q1 k) ≤ bv (q2 k) := (hyPred₂_iff (· ≤ ·)).mp h
    exact (hyPred₂_iff (· ≤ ·)).mpr (hev.mono fun _ hk => Nat.cast_le.mpr hk)

private theorem hcard_eq_germ {S : Obj.{0}} {r : Reidx (obj_single_tok S).choose}
    {fv : ∀ k, Fintype ((obj_single_tok S).choose_spec.choose (r k))} :
    hcard S = germ r.stage (fun k => @Fintype.card ((obj_single_tok S).choose_spec.choose (r k)) (fv k)) := by
  have hSt : S.token = NSA.GermKit.g (obj_single_tok S).choose (obj_single_tok S).choose_spec.choose :=
    (obj_single_tok S).choose_spec.choose_spec
  have hmap : G.map Nat.card S.token =
      NSA.GermKit.g r.stage (fun k => Nat.card ((obj_single_tok S).choose_spec.choose (r k))) := by
    calc G.map Nat.card S.token
        = G.map Nat.card (NSA.GermKit.g (obj_single_tok S).choose (obj_single_tok S).choose_spec.choose) :=
          congrArg (G.map Nat.card) hSt
      _ = G.map Nat.card (NSA.GermKit.g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k))) :=
          congrArg (G.map Nat.card) (g_reidx r _).symm
      _ = NSA.GermKit.g r.stage (fun k => Nat.card ((obj_single_tok S).choose_spec.choose (r k))) :=
          G.map_g ..
  have heq : germ r.stage (fun k => Nat.card ((obj_single_tok S).choose_spec.choose (r k))) =
      germ r.stage (fun k => @Fintype.card ((obj_single_tok S).choose_spec.choose (r k)) (fv k)) := by
    refine germ_eq.mpr (Filter.Eventually.of_forall fun k => ?_)
    let _ := fv k
    exact Nat.card_eq_fintype_card
  rw [← heq]
  exact congrArg (germEquiv ℕ).symm hmap

private theorem d_eq_rank {β γ K G : Type} [Field K] [Group G]
    (h : β = γ) (f1 : Fintype β) (f2 : Fintype γ)
    (m1 : Matrix β β (MonoidAlgebra K G)) (m2 : Matrix γ γ (MonoidAlgebra K G))
    (hme : (⟨Matrix β β (MonoidAlgebra K G), m1⟩ : D.{0}) = ⟨Matrix γ γ (MonoidAlgebra K G), m2⟩) :
    (letI := f1; (m1.map (fun c => c.coeff 1)).rank) =
    (letI := f2; (m2.map (fun c => c.coeff 1)).rank) := by
  subst h
  have hm : m1 = m2 := by
    cases hme; rfl
  have hf : f1 = f2 := Subsingleton.elim _ _
  subst hm; subst hf; rfl

private theorem rawRank_eq_of_pay {S : Obj.{0}} [hS : HIdx S] {K G : Type} [Field K] [Group G]
    (A : Op S K G) {r : Reidx (obj_single_tok S).choose}
    {fv : ∀ k, Fintype ((obj_single_tok S).choose_spec.choose (r k))}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (hf : pay r.stage fv = payload hS.idxFin)
    (ha : pay r.stage av = payload A) :
    A.rawRank = germ r.stage (fun k =>
      letI := fv k
      ((av k).map (fun c => c.coeff 1)).rank) := by
  unfold Op.rawRank
  let ps := obj_single_tok S
  let st := ps.choose
  let α := ps.choose_spec.choose
  have hSt : S.token = NSA.GermKit.g st α := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = NSA.GermKit.g st (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, hSt]; rfl
  have hM : (opObj S K G).token =
      NSA.GermKit.g st (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, NSA.Obj.token_ofToken, hSt]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF)
  let rf := pf.choose
  let fv0 := pf.choose_spec.choose
  let pm := exists_pay ((tok_payload A).trans (hM.trans (g_reidx rf _).symm))
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  let jt := rm.stage.joint r.stage
  let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left rm.stage r.stage)
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right rm.stage r.stage)
  have hα : ∀ᶠ k in base jt, α (rf (rm (q1 k))) = α (r (q2 k)) := by
    apply geq.mp
    calc NSA.GermKit.g jt (fun k => α (rf (rm (q1 k))))
        = NSA.GermKit.g rm.stage (fun k => α (rf (rm k))) :=
          g_reidx q1 (fun k => α (rf (rm k)))
      _ = NSA.GermKit.g rf.stage (fun k => α (rf k)) :=
          g_reidx rm (fun k => α (rf k))
      _ = S.token := (g_reidx rf α).trans hSt.symm
      _ = NSA.GermKit.g r.stage (fun k => α (r k)) := hSt.trans (g_reidx r α).symm
      _ = NSA.GermKit.g jt (fun k => α (r (q2 k))) := (g_reidx q2 (fun k => α (r k))).symm
  have hpeq : ∀ᶠ k in base jt,
      (⟨Matrix (α (rf (rm (q1 k)))) (α (rf (rm (q1 k)))) (MonoidAlgebra K G), mv (q1 k)⟩ : D.{0}) =
      ⟨Matrix (α (r (q2 k))) (α (r (q2 k))) (MonoidAlgebra K G), av (q2 k)⟩ := by
    apply geq.mp
    exact (pay_reidx q1 mv).trans (pm.choose_spec.choose_spec.trans (ha.symm.trans (pay_reidx q2 av).symm))
  have hmat_eq : ∀ᶠ k in base jt,
      (letI := fv0 (rm (q1 k)); ((mv (q1 k)).map (fun c => c.coeff 1)).rank) =
      (letI := fv (q2 k); ((av (q2 k)).map (fun c => c.coeff 1)).rank) := by
    filter_upwards [hα, hpeq] with k hαk hpk
    exact d_eq_rank hαk (fv0 (rm (q1 k))) (fv (q2 k)) (mv (q1 k)) (av (q2 k)) hpk
  exact (germ_reidx q1 (fun k => letI := fv0 (rm k); ((mv k).map (fun c => c.coeff 1)).rank)).symm.trans
    ((germ_eq.mpr hmat_eq).trans
      (germ_reidx q2 (fun k => letI := fv k; ((av k).map (fun c => c.coeff 1)).rank)))

private theorem rank_le_card_aux {α K : Type} [Field K] (hf : Fintype α) (M : Matrix α α K) :
    (letI : Fintype α := hf; Matrix.rank M) ≤ @Fintype.card α hf := by
  letI : Fintype α := hf
  exact Matrix.rank_le_card_height M

theorem op_rawRank_le_hcard {S : Obj.{0}} [hS : HIdx S] {K G : Type} [Field K] [Group G]
    (A : Op S K G) : A.rawRank ≤ hcard S := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  rw [rawRank_eq_of_pay A (r := r.comp qf) hf (op_reidx_pay ha qf),
      hcard_eq_germ (r := r.comp qf) (fv := fv)]
  refine (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun k =>
    rank_le_card_aux (fv k) _)

theorem op_rank_nonneg {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    (A : Op S K G) : 0 ≤ Op.rank A :=
  sts_nonneg_of_le_one
    (div_nonneg (hnatToReal_nonneg _) (hnatToReal_nonneg _))
    (hnatToReal_div_le_one (op_rawRank_le_hcard A))

private def fiber_card_aux {α : Type} {N : ℕ} (hf : Fintype α) (f : α → Fin N) (i : Fin N) : ℕ :=
  letI : Fintype α := hf
  (Finset.univ.filter (fun x : α => f x = i)).card

private theorem sum_fiber_card_aux {α : Type} {N : ℕ} (hf : Fintype α) (f : α → Fin N) :
    ∑ i : Fin N, fiber_card_aux hf f i = @Fintype.card α hf := by
  letI : Fintype α := hf
  simpa [fiber_card_aux, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

private theorem rank_diag_indicator_aux {α K G : Type} [Field K] [Group G]
    (hf : Fintype α) (hd : DecidableEq α) {N : ℕ} (f : α → Fin N) (i : Fin N) :
    (letI : Fintype α := hf;
      Matrix.rank ((@Matrix.diagonal α (MonoidAlgebra K G) hd _
        (fun x : α => if f x = i then (1 : MonoidAlgebra K G) else 0)).map
        (fun c => c.coeff 1))) =
      fiber_card_aux hf f i := by
  letI : Fintype α := hf
  letI : DecidableEq α := hd
  have hmap : (Matrix.diagonal (fun x : α =>
      if f x = i then (1 : MonoidAlgebra K G) else 0)).map (fun c => c.coeff 1) =
      Matrix.diagonal (fun x : α => if f x = i then (1 : K) else 0) := by
    apply Matrix.ext; intro x y
    rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2
    · change (Finsupp.single (1 : G) (1 : K)) 1 = 1; simp
    · rfl
    · rfl
  rw [hmap, Matrix.rank_diagonal, fiber_card_aux]
  simp only [Fintype.card_subtype]
  congr 1; ext x; simp

theorem sum_rank_opBlockExact {S : Obj.{0}} [hS : HIdx S] {K G : Type} [Field K] [Group G]
    [Nonempty S] {N : ℕ} (b : Arr S (HFin (std N))) :
    ∑ i : Fin N, Op.rank (K := K) (G := G) (opBlockExact b i) = 1 := by
  have hSt : S.token = NSA.GermKit.g (obj_single_tok S).choose (obj_single_tok S).choose_spec.choose :=
    (obj_single_tok S).choose_spec.choose_spec
  let α := (obj_single_tok S).choose_spec.choose
  have hH : (HFin (std N)).token = NSA.GermKit.g (obj_single_tok S).choose (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g (obj_single_tok S).choose (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken]
    exact (congrArg (GermKit.G.map DecidableEq) hSt).trans (GermKit.G.map_g ..)
  have hF : (FintObj S).token = NSA.GermKit.g (obj_single_tok S).choose (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken]
    exact (congrArg (GermKit.G.map Fintype) hSt).trans (GermKit.G.map_g ..)
  have hB : (Arr S (HFin (std N))).token = NSA.GermKit.g (obj_single_tok S).choose (fun k => α k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken]
    exact (congrArg₂ (GermKit.G.map₂ (fun β γ => β → γ)) hSt hH).trans (GermKit.G.map₂_g ..)
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pb := exists_pay ((tok_payload b).trans (hB.trans (g_reidx rd _).symm))
  let rb := pb.choose
  let bv := pb.choose_spec.choose
  let r1 := rd.comp rb
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r1
  let r := r1.comp qf
  have hbi1 : ∀ i : Fin N,
      pay r1.stage (fun k =>
        letI := dv (rb k)
        Matrix.diagonal (fun x => if bv k x = i then (1 : MonoidAlgebra K G) else 0)) =
      payload (opBlockExact (K := K) (G := G) b i) := fun i => by
    unfold opBlockExact
    exact (payload_fromPayload ..).symm
  have hbi : ∀ i : Fin N,
      pay r.stage (fun k =>
        letI := dv (rb (qf k))
        Matrix.diagonal (fun x => if bv (qf k) x = i then (1 : MonoidAlgebra K G) else 0)) =
      payload (opBlockExact (K := K) (G := G) b i) := fun i =>
    op_reidx_pay (r := r1) (hbi1 i) qf
  have hraw : ∀ i : Fin N,
      (opBlockExact (K := K) (G := G) b i).rawRank =
        germ r.stage (fun k => fiber_card_aux (fv k) (bv (qf k)) i) := by
    intro i
    rw [rawRank_eq_of_pay (opBlockExact b i) (r := r) hf (hbi i)]
    exact germ_eq.mpr (Filter.Eventually.of_forall fun k =>
      rank_diag_indicator_aux (K := K) (G := G) (fv k) (dv (rb (qf k))) (bv (qf k)) i)
  have hpos : (0 : Hy ℝ) < hnatToReal (hcard S) := by
    have hne : Nonempty S := inferInstance
    rw [hcard_eq_germ (r := r) (fv := fv)]
    have hne_ev : ∀ᶠ k in base r.stage, Nonempty (α (r k)) := by
      obtain ⟨x⟩ := hne
      obtain ⟨qx, xv, _⟩ := elem_reidx_lift x r
      by_contra hno
      have hemp : ∀ᶠ k in base r.stage, ¬ Nonempty (α (r k)) := by
        have hu : {k | Nonempty (α (r k))} ∪ {k | ¬ Nonempty (α (r k))} ∈
            (ShelfModel.uf.map (ShelfModel.trim r.stage) : Filter _) :=
          Filter.Eventually.of_forall fun _ => Classical.em _
        rcases Ultrafilter.union_mem_iff.mp hu with h | h
        · exact absurd h hno
        · exact h
      have hemp' : ∀ᶠ k in base qx.stage, ¬ Nonempty (α (r (qx k))) :=
        (qx.eqv.and hemp).mono fun k hk => by
          dsimp only [Function.comp_apply] at hk
          change ¬ Nonempty (α (r (qx (ShelfModel.trim qx.stage k))))
          have h1 : qx (ShelfModel.trim qx.stage k) = ShelfModel.trim r.stage k := hk.1
          rw [h1]; exact hk.2
      exact (hemp'.mono fun k hk => hk ⟨xv k⟩).exists.elim fun _ h => h
    unfold hnatToReal
    rw [hyMap_germ, hy_zero_eq, ← germ_const r.stage (0 : ℝ)]
    refine (hyPred₂_iff (· < ·)).mpr (hne_ev.mono fun k hk => ?_)
    have hcard_pos : 0 < @Fintype.card (α (r k)) (fv k) :=
      @Fintype.card_pos_iff (α (r k)) (fv k) |>.mpr hk
    exact_mod_cast hcard_pos
  have hsum_raw : ∑ i : Fin N, (hnatToReal (opBlockExact (K := K) (G := G) b i).rawRank /
      hnatToReal (hcard S)) = (1 : Hy ℝ) := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    rw [hcard_eq_germ (r := r) (fv := fv)]
    have hsum_nat : ∀ s : Finset (Fin N),
        ∑ i ∈ s, hnatToReal (opBlockExact (K := K) (G := G) b i).rawRank =
          germ r.stage (fun k => ((∑ i ∈ s, fiber_card_aux (fv k) (bv (qf k)) i : ℕ) : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hy_zero_eq, germ_const]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, hraw a]
        unfold hnatToReal; rw [hyMap_germ, germ_add']
        refine germ_eq.mpr (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        rw [Finset.sum_insert ha, Nat.cast_add]
    rw [hsum_nat Finset.univ]
    unfold hnatToReal; rw [hyMap_germ]
    refine germ_eq.mpr (Filter.Eventually.of_forall fun k => ?_)
    exact congrArg (fun m : ℕ => (m : ℝ)) (sum_fiber_card_aux (fv k) (bv (qf k)))
  have hst_each : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSt (hnatToReal (opBlockExact (K := K) (G := G) b i).rawRank / hnatToReal (hcard S))
        (Op.rank (K := K) (G := G) (opBlockExact b i)) := fun i _ =>
    hasSt_of_mem_Icc
      (div_nonneg (hnatToReal_nonneg _) (hnatToReal_nonneg _))
      (hnatToReal_div_le_one (op_rawRank_le_hcard _))
  have hst_sum := hasSt_sum Finset.univ hst_each
  rw [hsum_raw] at hst_sum
  have h1 := sts_eq_of_hasSt hst_sum
  have h2 : sts (1 : Hy ℝ) = 1 := sts_eq_of_hasSt (by simpa [hy_one_eq] using hasSt_std 1)
  exact h1.symm.trans h2

/-! ## 2. `feeKeep` & `probeKeepExact` Bounds (`Fee/Probe.lean`) -/

theorem fee_request_spec {M : Menu} {s : Stamp} {t : Option Stamp} {v : M}
    (h : Fee.request M s t = some v) : t = some v.val ∧ v.val.Thin s := by
  cases t with
  | none => cases h
  | some t' =>
    dsimp only [Fee.request] at h
    split at h
    · rename_i hv; cases h; exact ⟨rfl, hv.2⟩
    · cases h

@[simp] theorem fee_request_none (M : Menu) (s : Stamp) :
    Fee.request M s none = none := rfl

theorem fee_request_some {M : Menu} {s : Stamp} {t : M} (h : t.val.Thin s) :
    Fee.request M s (some t.val) = some t := by
  dsimp only [Fee.request]
  exact dite_eq_left ⟨t.prop, h⟩

theorem feeKeep_nonneg (M : Menu) (s : Stamp) (t : Option Stamp) :
    0 ≤ feeKeep M s t := by
  unfold feeKeep
  cases h : Fee.request M s t with
  | none => exact zero_le_one
  | some v =>
    change 0 ≤ 1 - v.val.width / s.width
    have hthin := (fee_request_spec h).2
    have hle : v.val.width ≤ s.width := by
      rw [Stamp.width, Stamp.width, hthin.1]
      exact mul_le_mul_of_nonneg_right hthin.2 s.toBand.ell_pos.le
    exact sub_nonneg.mpr ((div_le_one (stamp_width_pos_probe s)).mpr hle)

theorem feeKeep_le_one (M : Menu) (s : Stamp) (t : Option Stamp) :
    feeKeep M s t ≤ 1 := by
  unfold feeKeep
  cases Fee.request M s t with
  | none => exact le_rfl
  | some v => exact sub_le_self _ (div_pos (stamp_width_pos_probe v.val) (stamp_width_pos_probe s)).le

theorem probeKeepExact_nonneg {D : Script} (p : FeeProbe D) (M : Menu) (s : Stamp) :
    0 ≤ probeKeepExact p M s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (op_rank_nonneg _) (feeKeep_nonneg M s _)

theorem probeKeepExact_le_one {D : Script} (p : FeeProbe D) (M : Menu) (s : Stamp) :
    probeKeepExact p M s ≤ 1 := by
  let _ := D.field
  let _ := D.idx
  let _ := D.ne
  unfold probeKeepExact
  rw [← sum_rank_opBlockExact (S := D.S) (K := D.K) (G := Gate) p.block]
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (op_rank_nonneg _) (feeKeep_le_one M s _)

/-! ## 3. Clipped Base & Potential Helpers (`Fee/{Ends,Potential}.lean`) -/

theorem clipsFixed_unram {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) {u : ShaAvImpossibleV1.FinPlace D.K}
    (h : Unram D.K u.1) : clipsFull S B s p u = basesWithFull S B s u :=
  ite_eq_left h

theorem clipsFixed_ram {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) {u : ShaAvImpossibleV1.FinPlace D.K}
    (h : ¬ Unram D.K u.1) : clipsFull S B s p u = S.shrink s p u :=
  ite_eq_right h

@[simp] theorem prongFixed_bot {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (w : ℝ)
    (hbot : S.view s ⊥ = ⊥) : prongFull S B s p ⊥ w = 0 := by
  unfold prongFull
  rw [hbot]
  have h1 : (chargedWithFull S B s w).price ⊥ = 0 := WC.Bundle.price_bot' _
  have h2 : (clippedFull S B s p w).price ⊥ = 0 := WC.Bundle.price_bot' _
  have hinf : S.probe s p ⊓ (⊥ : (S.slot s).obj.Cut) = ⊥ := inf_bot_eq _
  exact (congrArg₂ (· - ·) h1 ((congrArg (clippedFull S B s p w).price hinf).trans h2)).trans (sub_self _)

@[simp] theorem potFixed_bot {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (s : S.menu) (p : Option (FeeProbe D))
    (hbot : S.view s ⊥ = ⊥) (hdeg_bot : S.tape.deg B ⊥ = 0) : potFull S B s p ⊥ = 0 := by
  cases p with
  | none =>
    rw [potFull, hbot, hdeg_bot, mul_zero, sub_zero]
    exact WC.Bundle.price_bot' _
  | some pr =>
    rw [potFull, prongFixed_bot S B s pr s.val.width hbot, hdeg_bot, mul_zero, sub_self]

@[simp] theorem phiFixed_bot {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) (f : Fee D) (hbot : ∀ s, S.view s ⊥ = ⊥)
    (hdeg_bot : S.tape.deg B ⊥ = 0) : phiFull S B f ⊥ = 0 := by
  unfold phiFull
  split_ifs with h
  · exact potFixed_bot S B ⟨f.slot, h.mem⟩ f.probe (hbot _) hdeg_bot
  · rfl

theorem phiFixed_eq_potFixed {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (B : S.tape.Hist) {f : Fee D} (h : f.Valid S.menu) (X : S.tape.Cut) :
    phiFull S B f X = potFull S B ⟨f.slot, h.mem⟩ f.probe X :=
  dite_eq_left h

end Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed

end

end FR04bFeeProbe

section FR04dPlateAndCabinet

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{FoldSq,Fee}/{Width,Send,Res,ResFee,Full,RedSplit,Web,Proportion}.lean`).

Clean plate width-transport, restriction, and cabinet helpers reusing
`ShaOpsAccessProof.V05a..V05g` and `FsRebuildFixed.FR04cChargeCore`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PlateCab

open Classical Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.ChargeCore
open Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed

variable {D : Script}

/-! ## 1. Monotone Additive Hom Linearity & Flow Index Helper -/

private theorem linear_of_monotone' (f : ℝ →+ ℝ) (hf : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hq : ∀ q : ℚ, f q = f 1 * q := by
    intro q
    have hmul : (q.den : ℝ) * f q = (q.num : ℝ) * f 1 := by
      have h1 : (q.den : ℕ) • f (q : ℝ) = f ((q.den : ℕ) • (q : ℝ)) := (map_nsmul f q.den (q : ℝ)).symm
      have h2 : (q.num : ℤ) • f 1 = f ((q.num : ℤ) • (1 : ℝ)) := (map_zsmul f q.num 1).symm
      rw [nsmul_eq_mul, nsmul_eq_mul] at h1
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at h2
      rw [h1, h2]; congr 1
      have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      rw [show (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) from Rat.cast_def q]
      exact mul_div_cancel₀ _ hd
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rw [show (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) from Rat.cast_def q]
    have hdiv : f ((q.num : ℝ) / (q.den : ℝ)) = ((q.num : ℝ) * f 1) / (q.den : ℝ) := by
      rw [eq_div_iff hd, mul_comm]; simpa [Rat.cast_def] using hmul
    rw [hdiv]; ring
  have hf1 : 0 ≤ f 1 := by
    have := hf (show (0 : ℝ) ≤ 1 by norm_num); rwa [map_zero] at this
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    by_cases h0 : f 1 = 0
    · obtain ⟨q, hq1⟩ := exists_rat_gt x
      have := hf hq1.le
      rw [hq q, h0, zero_mul] at this
      rw [h0, zero_mul]; linarith
    · have hp : 0 < f 1 := lt_of_le_of_ne hf1 (Ne.symm h0)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε / f 1 by linarith [div_pos hε hp])
      have := hf hq1.le
      rw [hq q] at this
      have h2 : f 1 * (q : ℝ) < f 1 * (x + ε / f 1) := mul_lt_mul_of_pos_left hq2 hp
      rw [mul_add, mul_div_cancel₀ _ hp.ne'] at h2
      linarith
  · apply le_of_forall_pos_lt_add
    intro ε hε
    by_cases h0 : f 1 = 0
    · obtain ⟨q, hq1⟩ := exists_rat_lt x
      have := hf hq1.le
      rw [hq q, h0, zero_mul] at this
      rw [h0, zero_mul]; linarith
    · have hp : 0 < f 1 := lt_of_le_of_ne hf1 (Ne.symm h0)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε / f 1 < x by linarith [div_pos hε hp])
      have := hf hq2.le
      rw [hq q] at this
      have h1 : f 1 * (x - ε / f 1) < f 1 * (q : ℝ) := mul_lt_mul_of_pos_left hq1 hp
      rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at h1
      linarith

private theorem flow_idx_shift_eq {H : Stage} {M : H.Motion} {T : Tower M}
    (Fl : T.Flow) (U : T.Sub)
    (hs : ∀ t : ℝ, (Fl.iso t).sub U = U)
    (L : T.Lat) (x : ℝ) :
    U.idx L (Fl.shift x L) = Fl.response U * x := by
  have hlat (t : ℝ) (L₁ L₂ : T.Lat) :
      U.idx L₁ (Fl.shift t L₁) = U.idx L₂ (Fl.shift t L₂) := by
    have hsh := (Fl.iso t).idx_sub U L₂ L₁
    rw [hs t] at hsh
    have h1 := U.idx_add L₁ L₂ (Fl.shift t L₁)
    have h2 := U.idx_add L₂ (Fl.shift t L₂) (Fl.shift t L₁)
    have h4 := U.idx_comm L₂ L₁
    have hsh' : U.idx (Fl.shift t L₂) (Fl.shift t L₁) = U.idx L₂ L₁ := by
      simpa only [Tower.Flow.shift] using hsh
    linarith [h1, h2, h4, hsh']
  let f : ℝ →+ ℝ :=
    { toFun := fun t => U.idx 0 (Fl.shift t 0)
      map_zero' := by rw [flow_shift_zero, Tower.Sub.idx_self]
      map_add' := fun a b => by
        rw [← U.idx_add 0 (Fl.shift a 0), flow_shift_add]
        have hsh := (Fl.iso a).idx_sub U 0 (Fl.shift b 0)
        rw [hs a] at hsh
        exact congrArg _ (by simpa only [Tower.Flow.shift] using hsh) }
  have hmono : Monotone f := fun a b hab => by
    rw [← sub_nonneg, ← map_sub]
    obtain ⟨K, hK⟩ := Fl.pos
    change 0 ≤ U.idx 0 (Fl.shift (b - a) 0)
    rw [hlat (b - a) 0 K]
    exact U.idx_nonneg ((flow_shift_le Fl).mpr (hK _ (sub_nonneg.mpr hab)))
  rw [hlat x L 0]
  exact linear_of_monotone' f hmono x

/-! ## 2. `BAction` / `Board` / `Plate` Width Transport -/

section PlateSec

variable {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

theorem baction_vert_pow_left {C : Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (x : ℝ) :
    Function.LeftInverse (P.vert (scriptPow D q (-x))) (P.vert (scriptPow D q x)) := by
  intro y
  have hm := baction_vert_mul P (script_rat_pow D q (-x)) (script_rat_pow D q x)
  have hmul : scriptPow D q (-x) * scriptPow D q x = 1 := by
    rw [← script_pow_add, neg_add_cancel, script_pow_zero]
  rw [hmul, baction_vert_one P] at hm
  exact DFunLike.congr_fun hm.symm y

theorem baction_vert_pow_right {C : Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (x : ℝ) :
    Function.RightInverse (P.vert (scriptPow D q (-x))) (P.vert (scriptPow D q x)) := by
  simpa [Function.RightInverse] using baction_vert_pow_left P q (-x)

theorem plate_enf_eq (P : Plate D W s) {u : ShaAvImpossibleV1.FinPlace D.K}
    (hu : ShaAvCoarseV1.Unram D.K u.1) : P.enf u = P.base u := by
  refine le_antisymm ?_ (P.le_enf u)
  have hr : s.ram D u.1 = 0 := by
    unfold Stamp.ram
    rw [diffLog_eq_zero_of_unram D.K hu, mul_zero, zero_div]
  have hram := P.ram u
  rw [hr] at hram
  have hd : (P.enf u).down 0 = P.enf u := by
    apply Tower.Lat.ext; intro x
    change (∃ y ∈ P.enf u, (P.loc u).roll 0 y = x) ↔ x ∈ P.enf u
    constructor
    · rintro ⟨y, hy, he⟩
      have : y = x := by rwa [Tower.roll_zero (P.loc u)] at he
      rwa [← this]
    · exact fun hx => ⟨x, hx, Tower.roll_zero (P.loc u) x⟩
  rwa [hd] at hram

private theorem plate_twist_idx (P : Plate D W s) (q : Nat.Primes)
    {X : P.obj.Cut} (hx : P.Cal X) (x : ℝ) (u : ShaAvImpossibleV1.FinPlace D.K)
    (hu : u.1 = q) :
    (P.red u X).idx (ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u)) (P.base u) =
      -x * (s.rate * len X) := by
  obtain ⟨Fl, hFl_act, hFl_resp⟩ := hx.eq u
  have hLu : ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) = Fl.shift x (P.base u) := by
    obtain ⟨e0, h1, h2⟩ := board_power_iso P.toBoard u x
    rw [boardShift_eq_of_iso P.toBoard u x (P.base u) e0 h1 h2]
    apply Tower.Lat.ext; intro y
    change e0.inv y ∈ P.base u ↔ Fl.act (-x) y ∈ P.base u
    rw [h2, hFl_act]
  rw [hLu, Tower.Sub.idx_comm]
  have hs (t : ℝ) : (Fl.iso t).sub (P.red u X) = P.red u X :=
    (Fl.iso t).sub_eq
      (by change (Fl.act t).Carries _ _; rw [hFl_act]
          exact (board_sync_power P.toBoard u 0 0 t).carries (hx.stable u.1 t))
      (by change (Fl.act (-t)).Carries _ _; rw [hFl_act]
          exact (board_sync_power P.toBoard u 0 0 (-t)).carries (hx.stable u.1 (-t)))
  rw [flow_idx_shift_eq Fl (P.red u X) hs (P.base u) x, hFl_resp]
  ring

private theorem plate_twist_fin (P : Plate D W s) (q : Nat.Primes) (x : ℝ) :
    ∀ᶠ u in cofinite,
      (if u.1 = q then ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) else P.base u) =
        P.base u :=
  (eventually_fst_ne D q).mono fun _ hu => if_neg hu

private theorem plate_not_mem_fiber_ne (q : Nat.Primes) (u : ShaAvImpossibleV1.FinPlace D.K)
    (hu : u ∉ scriptFiber D q) : u.1 ≠ q := by
  intro he
  apply hu
  change u ∈ Finset.univ.map _
  rw [Finset.mem_map]
  rcases u with ⟨r, e⟩; dsimp only at he; subst he
  exact ⟨e, Finset.mem_univ _, rfl⟩

private theorem plate_mem_fiber_eq (q : Nat.Primes) (u : ShaAvImpossibleV1.FinPlace D.K)
    (hu : u ∈ scriptFiber D q) : u.1 = q := by
  rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩; rfl

theorem plate_integral_twist (P : Plate D W s) (q : Nat.Primes) (x w : ℝ) :
    let L : P.Bases := fun u =>
      if u.1 = q then ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) else P.base u
    ∃ hfin : ∀ᶠ u in cofinite, L u = P.base u,
      (P.can w).Integral ((P.can (w + x)).modify L hfin) (P.vert (scriptPow D q x)) ∧
      ((P.can (w + x)).modify L hfin).Integral (P.can w) (P.vert (scriptPow D q (-x))) := by
  intro L
  have hfin : ∀ᶠ u in cofinite, L u = P.base u := plate_twist_fin P q x
  refine ⟨hfin, ?_⟩
  have hmass : ((P.can (w + x)).modify L hfin).mass = (P.can w).mass := by
    let F := scriptFiber D q
    rw [WC.Bundle.mass_modify_sum (P.can (w + x)) L hfin F
      (fun u hu => if_neg (plate_not_mem_fiber_ne q u hu))]
    have hsum : ∑ u ∈ F, scriptWt D u * (L u).idx (P.base u) = -x * plateCapacity P := by
      have hr : ∀ u ∈ F, (L u).idx (P.base u) = -x * (s.rate * P.obj.vol) := by
        intro u hu
        have he := plate_mem_fiber_eq q u hu
        change (if u.1 = q then ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) else P.base u).idx (P.base u) = _
        rw [if_pos he, ← Tower.Sub.idx_top]
        have hrt : (⊤ : (P.loc u).Sub) = P.red u ⊤ := (WC.Bundle.red_top (P.can 0) u).symm
        rw [hrt]
        have h := plate_twist_idx P q P.calibrated x u he
        rwa [len_top] at h
      calc ∑ u ∈ F, scriptWt D u * (L u).idx (P.base u)
          = ∑ u ∈ F, scriptWt D u * (-x * (s.rate * P.obj.vol)) :=
            Finset.sum_congr rfl fun u hu => by rw [hr u hu]
        _ = (∑ u ∈ F, scriptWt D u) * (-x * (s.rate * P.obj.vol)) := (Finset.sum_mul ..).symm
        _ = 1 * (-x * (s.rate * P.obj.vol)) := by
            congr 1; exact script_sum_fiber_wt D q
        _ = -x * plateCapacity P := by rw [one_mul, plate_capacity_eq]
    have hsum' : (∑ v ∈ F, scriptWt D v * (L v).idx ((P.can (w + x)).base v)) = -x * plateCapacity P := hsum
    refine (congrArg ((P.can (w + x)).mass + ·) hsum').trans ?_
    rw [plate_mass_width P w (w + x)]; ring
  rcases le_total 0 x with hx | hx
  · have h : (P.can w).Integral (P.can (w + x)) (P.vert (scriptPow D q x)) :=
      P.fee_pow q w (w + x) x hx le_rfl
    have hf : (P.can w).Integral ((P.can (w + x)).modify L hfin) (P.vert (scriptPow D q x)) := by
      refine WC.Bundle.Integral.modify_right (A := P.can w) (B := P.can (w + x)) L hfin h fun u => ?_
      rw [(P.sync (script_bop_rat_pow D q x) w (w + x) u).hot]
      by_cases hu : u.1 = q
      · have hL : L u = ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) := if_pos hu
        rw [hL]
        have hpow : P.hot u (scriptLift D (scriptPow D q x)) = P.power u x := by
          unfold Board.power; rw [hu]
        rw [hpow]; exact boardShift_sends P.toBoard u x (P.base u)
      · have hL : L u = P.base u := if_neg hu
        rw [hL]; exact P.pow_other u (Ne.symm hu) x
    have hi : ((P.can (w + x)).modify L hfin).Integral (P.can w) (P.vert (scriptPow D q (-x))) :=
      (WC.Bundle.Fee.inverse hf (baction_vert_pow_left P.toBAction q x)
        (baction_vert_pow_right P.toBAction q x)).mono' (by rw [hmass]; linarith)
    exact ⟨hf, hi⟩
  · have hback : (P.can (w + x)).Integral (P.can w) (P.vert (scriptPow D q (-x))) :=
      P.fee_pow q (w + x) w (-x) (neg_nonneg.mpr hx) (by linarith)
    have hinv : ((P.can (w + x)).modify L hfin).Integral (P.can w) (P.vert (scriptPow D q (-x))) := by
      refine WC.Bundle.Integral.modify_left (A := P.can (w + x)) (B := P.can w) L hfin hback fun u => ?_
      rw [(P.sync (script_bop_rat_pow D q (-x)) (w + x) w u).hot]
      by_cases hu : u.1 = q
      · have hL : L u = ShaOpsSweetspotV2.boardShift P.toBoard u x (P.base u) := if_pos hu
        rw [hL]
        have hpow : P.hot u (scriptLift D (scriptPow D q (-x))) = P.power u (-x) := by
          unfold Board.power; rw [hu]
        rw [hpow]
        obtain ⟨e, h1, h2⟩ := board_power_iso P.toBoard u x
        rw [boardShift_eq_of_iso P.toBoard u x (P.base u) e h1 h2, ← h2]
        exact fun _ hy => hy
      · have hL : L u = P.base u := if_neg hu
        rw [hL, ← (P.sync (script_bop_rat_pow D q (-x)) (w + x) w u).hot]
        exact (hback.specialize u).sends
    have hf : (P.can w).Integral ((P.can (w + x)).modify L hfin) (P.vert (scriptPow D q x)) :=
      (WC.Bundle.Fee.inverse hinv (baction_vert_pow_right P.toBAction q x)
        (baction_vert_pow_left P.toBAction q x)).mono' (by rw [hmass]; linarith)
    exact ⟨hf, hinv⟩

theorem plate_deg_width (P : Plate D W s) {X : P.obj.Cut} (hx : P.Cal X) (w w' : ℝ) :
    (P.can w').deg X = (P.can w).deg X + ↑((w' - w) * (s.rate * len X)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨hfin, hf, hi⟩ := plate_integral_twist P q (w' - w) w
  have heq : ((P.can (w + (w' - w))).modify _ hfin).deg ((P.vert (scriptPow D q (w' - w))).map X) =
      (P.can w).deg X := by
    apply le_antisymm
    · have h1 := WC.Bundle.Integral.map_inj' hi
        (baction_vert_pow_right P.toBAction q (w' - w)).injective
        ((P.vert (scriptPow D q (w' - w))).map X)
      have hmap : (P.vert (scriptPow D q (-(w' - w)))).map ((P.vert (scriptPow D q (w' - w))).map X) = X := by
        rw [← Stage.Obj.Hom.comp_map]
        have hcomp : (P.vert (scriptPow D q (-(w' - w)))).comp (P.vert (scriptPow D q (w' - w))) = 1 :=
          Stage.Obj.Hom.ext fun y => baction_vert_pow_left P.toBAction q (w' - w) y
        rw [hcomp]; exact Stage.Obj.Hom.id_map X
      have h1' : ((P.can (w + (w' - w))).modify _ hfin).deg ((P.vert (scriptPow D q (w' - w))).map X) ≤
          (P.can w).deg ((P.vert (scriptPow D q (-(w' - w)))).map ((P.vert (scriptPow D q (w' - w))).map X)) := h1
      rwa [hmap] at h1'
    · exact WC.Bundle.Integral.map_inj' hf
        (baction_vert_pow_left P.toBAction q (w' - w)).injective X
  have hst : (P.vert (scriptPow D q (w' - w))).map X = X := by
    refine le_antisymm (hx.stable q (w' - w)) fun z hz => ?_
    exact ⟨_, hx.stable q (-(w' - w)) ⟨z, hz, rfl⟩,
      baction_vert_pow_right P.toBAction q (w' - w) z⟩
  rw [hst, add_sub_cancel] at heq
  let F := scriptFiber D q
  have hdm := WC.Bundle.deg_modify_sum_vc01 (P.can w') _ hfin F
    (fun u hu => if_neg (plate_not_mem_fiber_ne q u hu)) X
  have hsum : ∑ u ∈ F, scriptWt D u *
      (P.red u X).idx (if u.1 = q then ShaOpsSweetspotV2.boardShift P.toBoard u (w' - w) (P.base u) else P.base u) (P.base u) =
      -(w' - w) * (s.rate * len X) := by
    calc ∑ u ∈ F, scriptWt D u * _
        = ∑ u ∈ F, scriptWt D u * (-(w' - w) * (s.rate * len X)) :=
          Finset.sum_congr rfl fun u hu => by
            have he := plate_mem_fiber_eq q u hu
            rw [if_pos he, plate_twist_idx P q hx (w' - w) u he]
      _ = (∑ u ∈ F, scriptWt D u) * (-(w' - w) * (s.rate * len X)) := (Finset.sum_mul ..).symm
      _ = 1 * (-(w' - w) * (s.rate * len X)) := by congr 1; exact script_sum_fiber_wt D q
      _ = -(w' - w) * (s.rate * len X) := one_mul _
  change ((P.can w').modify _ hfin).deg X = (P.can w').deg X + _ at hdm
  have heq' : (P.can w').deg X + ↑(-(w' - w) * (s.rate * len X)) = (P.can w).deg X :=
    (congrArg ((P.can w').deg X + ↑·) hsum).symm.trans (hdm.symm.trans heq)
  have hres := congrArg (· + (↑((w' - w) * (s.rate * len X)) : WithBot ℝ)) heq'
  change (P.can w').deg X + ↑(-(w' - w) * (s.rate * len X)) + ↑((w' - w) * (s.rate * len X)) =
    (P.can w).deg X + ↑((w' - w) * (s.rate * len X)) at hres
  cases hd : (P.can w').deg X with
  | bot => rw [hd] at hres; simpa using hres
  | coe r =>
    rw [hd] at hres
    simp only [← WithBot.coe_add] at hres
    exact (by
      have := congrArg (fun z : WithBot ℝ => z) hres
      cases hw : (P.can w).deg X with
      | bot => rw [hw] at this; cases this
      | coe r0 =>
        rw [hw] at this
        have hr : r + -(w' - w) * (s.rate * len X) + (w' - w) * (s.rate * len X) =
            r0 + (w' - w) * (s.rate * len X) := WithBot.coe_injective this
        exact congrArg WithBot.some (by linarith))

theorem plate_price_width_modify (P : Plate D W s) {X : P.obj.Cut}
    (hx : P.Cal X) (hg : (P.can 0).Good X) (w w' : ℝ)
    (L : P.Bases) (hL : ∀ᶠ u in cofinite, L u = P.base u) :
    ((P.can w').modify L hL).price X =
      ((P.can w).modify L hL).price X + (w' - w) * (s.rate * len X) := by
  have gw : ((P.can w).modify L hL).Good X :=
    (WC.Bundle.good_modify _).mpr ((plate_good_can P w).mpr hg)
  apply WC.Bundle.price_eq
  have h1 := WC.Bundle.deg_modify_vc01 (P.can w') L hL X
  have h2 := WC.Bundle.deg_modify_vc01 (P.can w) L hL X
  have h3 := plate_deg_width P hx w w'
  have hgp : ((P.can w).modify L hL).deg X = ↑(((P.can w).modify L hL).price X) := gw.price
  change ((P.can w').modify L hL).deg X = _ at h1
  change ((P.can w).modify L hL).deg X = _ at h2
  rw [h2] at hgp
  rw [h1, h3]
  cases hc : (P.can w).deg X with
  | bot => rw [hc] at hgp; cases hgp
  | coe r =>
    rw [hc] at hgp
    have hr := WithBot.coe_injective hgp
    have hr' : r + ∑ᶠ (v : ShaAvImpossibleV1.FinPlace D.K), scriptWt D v * (P.red v X).idx (L v) (P.base v) =
        ((P.can w).modify L hL).price X := hr
    simp only [← WithBot.coe_add]
    exact congrArg WithBot.some (by
      change r + (w' - w) * (s.rate * len X) +
        ∑ᶠ (v : ShaAvImpossibleV1.FinPlace D.K), scriptWt D v * (P.red v X).idx (L v) (P.base v) =
        ((P.can w).modify L hL).price X + (w' - w) * (s.rate * len X)
      linarith [hr'])

end PlateSec

/-! ## 3. `CabinetFull` Restriction & `SquareFull` Bijection Helpers -/

section CabSec

theorem cabinet_res_surjective (C : CabinetFull D) {s t : C.menu} (h : t.val.Thin s.val) :
    Function.Surjective (C.res s t) := by
  obtain ⟨w, hw⟩ := C.surj t
  rw [← C.res_ev h w] at hw
  exact Function.Surjective.of_comp hw

theorem cabinet_res_self (C : CabinetFull D) (s : C.menu) : C.res s s = 1 := by
  obtain ⟨w, hw⟩ := C.surj s
  apply Stage.Obj.Hom.ext; intro x
  obtain ⟨z, rfl⟩ := hw x
  exact DFunLike.congr_fun (C.res_ev (⟨rfl, le_rfl⟩ : s.val.Thin s.val) w) z

theorem cabinet_res_comp (C : CabinetFull D) {s t u : C.menu}
    (h : u.val.Thin t.val) (k : t.val.Thin s.val) :
    (C.res t u).comp (C.res s t) = C.res s u := by
  obtain ⟨w, hw⟩ := C.surj s
  apply Stage.Obj.Hom.ext; intro x
  obtain ⟨z, rfl⟩ := hw x
  have hk : u.val.Thin s.val := ⟨h.1.trans k.1, h.2.trans k.2⟩
  rw [Stage.Obj.Hom.comp_apply, ← Stage.Obj.Hom.comp_apply (C.res s t), C.res_ev k,
      ← Stage.Obj.Hom.comp_apply, C.res_ev h, ← Stage.Obj.Hom.comp_apply, C.res_ev hk]

theorem square_V_vol_eq (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem square_ev_bijective (S : SquareFull D) (s : S.menu) :
    Function.Bijective (S.ev s s.val.width) := by
  have hi := S.inj s le_rfl
  refine ⟨hi, ?_⟩
  rw [← Stage.Obj.Hom.range_eq_top]
  apply eq_of_len_eq le_top
  rw [Stage.Obj.Hom.range, Stage.Obj.Hom.len_map_of_injective hi, len_top, len_top]
  show (S.V s.val.width).obj.vol = (S.slot s).obj.vol
  rw [square_V_vol_eq S (stamp_width_pos s.val).le, S.slot_vol s]

theorem square_ev_surjective (S : SquareFull D) (s : S.menu) {w : ℝ} (hw : s.val.width ≤ w) :
    Function.Surjective (S.ev s w) :=
  cabinet_ev_surjective_mono S.toCabinetFull s hw (square_ev_bijective S s).2

theorem cabinet_suffix_cases (C : CabinetFull D) (s : C.menu) (t : Option Stamp) :
    C.suffix s t = ⊤ ∨ ∃ v : C.menu, v.val.Thin s.val ∧ C.suffix s t = (C.res s v).ker := by
  unfold CabinetFull.suffix
  cases h : Fee.request C.menu s.val t with
  | none => exact Or.inl rfl
  | some v => exact Or.inr ⟨v, (fee_request_spec h).2, rfl⟩

end CabSec

end Conjectures.Bsd.FsRebuildFixed.PlateCab

end

end FR04dPlateAndCabinet

section FR04eChargedSlot

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{FoldSq,Fee}/{Guard,Adjust,Charged,Exact,ResCharge,PassEv,Proportion}.lean`).

Charged-slot, calibration, exact-width, and restriction helpers for `FoldedSqFull`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.ChargedSlot

open Classical Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.ChargeCore
open Conjectures.Bsd.FsRebuildFixed.PlateCab
open Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed

variable {D : Script}

theorem scriptBopRat_proj' (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
  intro σ
  change Op.Rat D.n (if σ ∈ A then (1 : D.R) else 0)
  by_cases h : σ ∈ A
  · rw [ite_eq_left h]; exact op_good_rat D (by
      letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
      exact OpExt.good_one)
  · rw [ite_eq_right h]; exact script_bop_rat_zero D σ

/-! ## 1. `FoldedSqFull` Core & View Helpers -/

section CoreSec

variable [TapeTheoryFull] (S : FoldedSqFull D)

private theorem slot_ortho (s : S.menu) : StageOrtho (fun br : D.Br => (S.slot s).pr {br}) where
  sq br := by
    change (S.slot s).act (scriptProj D {br}) * (S.slot s).act (scriptProj D {br}) = _
    have hm := (S.slot s).act_mul (scriptBopRat_proj' {br}) (scriptBopRat_proj' {br})
    have hsq : scriptProj D {br} * scriptProj D {br} = scriptProj D {br} := by
      funext σ
      show scriptProj D {br} σ * scriptProj D {br} σ = scriptProj D {br} σ
      unfold scriptProj
      by_cases h : σ ∈ ({br} : Set D.Br) <;> simp [h]
    rw [hsq] at hm; exact hm.symm
  mul {br₁ br₂} h := by
    change (S.slot s).act (scriptProj D {br₁}) * (S.slot s).act (scriptProj D {br₂}) = 0
    have hm := (S.slot s).act_mul (scriptBopRat_proj' {br₁}) (scriptBopRat_proj' {br₂})
    have hz : scriptProj D {br₁} * scriptProj D {br₂} = 0 := by
      funext σ
      show scriptProj D {br₁} σ * scriptProj D {br₂} σ = 0
      unfold scriptProj
      by_cases h1 : σ ∈ ({br₁} : Set D.Br)
      · have h2 : σ ∉ ({br₂} : Set D.Br) := fun h2 => h (h1.symm.trans h2)
        simp [h1, h2]
      · simp [h1]
    rw [hz, baction_act_zero (S.slot s).toBAction] at hm; exact hm.symm

private theorem slot_sum_pr (s : S.menu) : ∑ br : D.Br, (S.slot s).pr {br} = 1 := by
  have hsum_rat : ∀ (t : Finset D.Br), scriptBopRat D (∑ br ∈ t, scriptProj D {br}) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact scriptBopRat_zero D
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha]
      intro τ; exact OpExt.Rat.add (scriptBopRat_proj' {a} τ) (ih τ)
  have aux : ∀ (t : Finset D.Br),
      (S.slot s).act (∑ br ∈ t, scriptProj D {br}) = ∑ br ∈ t, (S.slot s).pr {br} := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact baction_act_zero (S.slot s).toBAction
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (scriptBopRat_proj' {a}) (hsum_rat t), ih]
  rw [← aux Finset.univ, sum_scriptProj D]
  exact (S.slot s).act_one

theorem core_len_view (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) :
    len (S.view s X) = s.val.width * len X := by
  have hsp : (S.slot s).Split (S.view s X) := S.tie.split s hx
  have hrec : ∀ (u : Finset D.Br),
      len (⨆ br ∈ u, ((S.slot s).pr {br}).map (S.view s X)) =
        ∑ br ∈ u, len (((S.slot s).pr {br}).map (S.view s X)) := fun u => by
    induction u using Finset.induction_on with
    | empty => simp [len_bot]
    | @insert a v ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hdisj : ((S.slot s).pr {a}).map (S.view s X) ⊓
          (⨆ br ∈ v, ((S.slot s).pr {br}).map (S.view s X)) = ⊥ := by
        apply le_bot_iff.mp
        intro y ⟨hy1, hy2⟩
        have hfix : ((S.slot s).pr {a}) y = y :=
          Stage.Obj.Hom.projector_apply ((slot_ortho S s).sq a) (Stage.Obj.Hom.map_le_range _ _ hy1)
        have hzero : ((S.slot s).pr {a}) y = 0 := by
          have hsub : (⨆ br ∈ v, ((S.slot s).pr {br}).map (S.view s X)) ≤ ((S.slot s).pr {a}).ker :=
            iSup₂_le fun br hbr => by
              intro z hz
              obtain ⟨x, _, rfl⟩ := hz
              change (((S.slot s).pr {a}) * ((S.slot s).pr {br})) x = 0
              rw [(slot_ortho S s).mul (fun (he : a = br) => ha (he.symm ▸ hbr))]; rfl
          exact hsub hy2
        rw [hfix] at hzero; exact hzero
      have hlv := len_val (((S.slot s).pr {a}).map (S.view s X))
        (⨆ br ∈ v, ((S.slot s).pr {br}).map (S.view s X))
      rw [hdisj, len_bot, zero_add] at hlv
      linarith [hlv, ih]
  have hsup : (⨆ br : D.Br, ((S.slot s).pr {br}).map (S.view s X)) = S.view s X := by
    apply le_antisymm (iSup_le fun br => hsp br)
    intro x hx
    have hsum : x = ∑ br : D.Br, ((S.slot s).pr {br}) x := by
      have h1 := DFunLike.congr_fun (slot_sum_pr S s) x
      rw [Stage.Obj.Hom.one_apply, Stage.Obj.Hom.sum_apply] at h1
      exact h1.symm
    rw [hsum]
    have hmem : ∀ (u : Finset D.Br),
        (∑ br ∈ u, ((S.slot s).pr {br}) x) ∈ (⨆ br : D.Br, ((S.slot s).pr {br}).map (S.view s X)) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using Stage.Obj.Cut.zero_mem _
      | @insert a v ha ih =>
        rw [Finset.sum_insert ha]
        exact Stage.Obj.Cut.add_mem _
          (le_iSup (fun br => ((S.slot s).pr {br}).map (S.view s X)) a ⟨x, hx, rfl⟩) ih
    exact hmem Finset.univ
  have hlen : len (S.view s X) = ∑ br : D.Br, len ((S.slot s).branch br (S.view s X)) := by
    nth_rw 1 [← hsup]
    rw [show (⨆ br : D.Br, ((S.slot s).pr {br}).map (S.view s X)) =
      ⨆ br ∈ (Finset.univ : Finset D.Br), ((S.slot s).pr {br}).map (S.view s X) by simp,
      hrec Finset.univ]
    rfl
  rw [hlen]
  simp only [S.tie.len_branch s _ hx, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_br_fixed D]
  field_simp [(scriptGFixed_pos D).ne']

theorem core_view_bot (s : S.menu) : S.view s ⊥ = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [core_len_view S s S.tie.bot, len_bot, len_bot, mul_zero]

theorem core_view_top (s : S.menu) : S.view s ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [core_len_view S s S.tie.top, show len (⊤ : S.tape.Cut) = 1 from S.tape_valid.total_cut,
      mul_one]
  exact (S.slot_vol s).symm

theorem core_good_inf {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.Good (X ⊓ Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.grade hx hy OpExt.good_one).1
  rw [S.tape_valid.act_one, show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) Y = Y from
    Stage.Obj.Cut.ext fun _ => Iff.rfl] at h
  exact h

theorem core_good_sup {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.Good (X ⊔ Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.grade hx hy OpExt.good_one).2
  rw [S.tape_valid.act_one, show Stage.Obj.Hom.map (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) X = X from
    Stage.Obj.Hom.id_map X] at h
  exact h

theorem core_view_inf (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.view s (X ⊓ Y) = S.view s X ⊓ S.view s Y := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.show_grade s hx hy OpExt.good_one).1
  have hv1 : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, hv1,
      show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) Y = Y from
        Stage.Obj.Cut.ext fun _ => Iff.rfl,
      show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) (S.view s Y) = S.view s Y from
        Stage.Obj.Cut.ext fun _ => Iff.rfl] at h
  exact h

theorem core_view_sup (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.view s (X ⊔ Y) = S.view s X ⊔ S.view s Y := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.show_grade s hx hy OpExt.good_one).2
  have hv1 : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, hv1,
      show Stage.Obj.Hom.map (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) X = X from
        Stage.Obj.Hom.id_map X,
      show Stage.Obj.Hom.map (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) (S.view s X) = S.view s X from
        Stage.Obj.Hom.id_map (S.view s X)] at h
  exact h

theorem core_gap_view (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    gap (S.view s X) (S.view s Y) = s.val.width * gap X Y := by
  rw [gap, gap, ← core_view_inf S s hx hy, core_len_view S s hx,
      core_len_view S s (core_good_inf S hx hy), mul_sub]

theorem core_view_le_view (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.view s X ≤ S.view s Y ↔ X ≤ Y := by
  rw [← gap_eq_zero, core_gap_view S s hx hy, mul_eq_zero,
      or_iff_right (stamp_width_pos s.val).ne', gap_eq_zero]

theorem core_scalar {X : S.tape.Cut} (hx : S.Good X)
    {a : NSA.Hy D.K} (ha : a ≠ 0) (hr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a)) :
    (S.tape.act (Op.scalar a)).map X = X ∧ (S.tape.act (Op.scalar a)).comap X = X := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have hri : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a⁻¹) := OpExt.Rat.inv hr
  have h : (S.tape.act (Op.scalar a)).map X ≤ X :=
    S.tape_valid.stable_scalar hr ⟨a, rfl⟩ (S.tie.adm hx)
  have hi : (S.tape.act (Op.scalar a⁻¹)).map X ≤ X :=
    S.tape_valid.stable_scalar hri ⟨a⁻¹, rfl⟩ (S.tie.adm hx)
  constructor
  · refine h.antisymm ?_
    have e := (S.tape.act (Op.scalar a)).map_mono hi
    rwa [← Stage.Obj.Hom.mul_map, ← S.tape_valid.act_mul hr hri,
         ← OpExt.scalar_mul, mul_inv_cancel₀ ha, OpExt.scalar_one,
         S.tape_valid.act_one, Stage.Obj.Hom.one_map] at e
  · refine le_antisymm ?_ ((Stage.Obj.Hom.gc _ _ _).mp h)
    have e := (S.tape.act (Op.scalar a)).comap_mono ((Stage.Obj.Hom.gc _ _ _).mp hi)
    rwa [← Stage.Obj.Hom.mul_comap, ← S.tape_valid.act_mul hri hr,
         ← OpExt.scalar_mul, inv_mul_cancel₀ ha, OpExt.scalar_one,
         S.tape_valid.act_one, Stage.Obj.Hom.one_comap] at e

theorem core_view_map_good (s : S.menu) {X : S.tape.Cut} (hx : S.Good X)
    {T : D.R} (h : Op.Good D.n T) :
    S.view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (S.view s X) := by
  simpa [core_view_bot S s] using (S.tie.show_grade s hx S.tie.bot h).2

theorem core_view_comap_good (s : S.menu) {Y : S.tape.Cut} (hy : S.Good Y)
    {T : D.R} (h : Op.Good D.n T) :
    S.view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (S.view s Y) := by
  simpa [core_view_top S s] using (S.tie.show_grade s S.tie.top hy h).1

theorem core_map_good {X : S.tape.Cut} (hx : S.Good X) {T : D.R} (h : Op.Rat D.n T) :
    S.Good ((S.tape.act T).map X) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat D hg
  have e := (S.tie.grade hx S.tie.bot hga).2
  rwa [sup_bot_eq, (OpExt.scalar_commute a T).eq, S.tape_valid.act_mul hr hgr,
       Stage.Obj.Hom.mul_map, (core_scalar S hx ha hgr).1] at e

theorem core_comap_good {Y : S.tape.Cut} (hy : S.Good Y) {T : D.R} (h : Op.Rat D.n T) :
    S.Good ((S.tape.act T).comap Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat D hg
  have e := (S.tie.grade S.tie.top hy hga).1
  rwa [top_inf_eq, S.tape_valid.act_mul hgr hr,
       Stage.Obj.Hom.mul_comap, (core_scalar S hy ha hgr).2] at e

theorem core_view_map (s : S.menu) {X : S.tape.Cut} (hx : S.Good X)
    {T : D.R} (h : Op.Rat D.n T) :
    S.view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (S.view s X) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat D hg
  have e := core_view_map_good S s hx hga
  rw [(OpExt.scalar_commute a T).eq, S.tape_valid.act_mul hr hgr,
      baction_vert_mul (S.slot s).toBAction hr hgr] at e
  have h1 := (core_scalar S hx ha hgr).1
  rw [Stage.Obj.Hom.mul_map, h1] at e
  rw [Stage.Obj.Hom.comp_map] at e
  have h2 := core_view_map_good S s hx hg
  rw [h1] at h2
  exact e.trans (congrArg ((S.slot s).vert T).map h2.symm)

theorem core_view_comap (s : S.menu) {Y : S.tape.Cut} (hy : S.Good Y)
    {T : D.R} (h : Op.Rat D.n T) :
    S.view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (S.view s Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat D hg
  have e := core_view_comap_good S s hy hga
  rw [S.tape_valid.act_mul hgr hr,
      baction_vert_mul (S.slot s).toBAction hgr hr] at e
  have h2 := (core_scalar S hy ha hgr).2
  rw [Stage.Obj.Hom.mul_comap, h2] at e
  rw [Stage.Obj.Hom.comp_comap] at e
  have h3 := core_view_comap_good S s hy hg
  rw [h2] at h3
  exact e.trans (congrArg ((S.slot s).vert T).comap h3.symm)

theorem core_stable_view_iff (s : S.menu) {X : S.tape.Cut} (hx : S.Good X)
    {T : D.R} (h : Op.Rat D.n T) :
    ((S.slot s).vert T).Stable (S.view s X) ↔ S.tape.Stable T X := by
  rw [Stage.Obj.Hom.Stable, ← core_view_map S s hx h,
      core_view_le_view S s (core_map_good S hx h) hx]
  rfl

theorem core_stable_view (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) :
    (S.slot s).Stable (S.view s X) := fun q d =>
  (core_stable_view_iff S s hx (script_rat_pow D q d)).mpr
    (S.tape_valid.stable_scalar (script_rat_pow D q d) (by
      unfold scriptPow Op.qpow
      exact ⟨_, rfl⟩) (S.tie.adm hx))

/-! ## 2. `guardFull`, `price_view_width`, `potFixed_shift` -/

theorem plate_inter_res {C : CabinetFull D} {s t : C.menu} (h : t.val.Thin s.val) :
    ∀ q d, (C.res s t).comp ((C.slot s).vert (scriptPow D q d)) =
      ((C.slot t).vert (scriptPow D q d)).comp (C.res s t) :=
  fun q d => C.res_act h (script_bop_rat_pow D q d)

theorem branch_guardFixed (s : S.menu) (m : Move D.K S.tape.Cut)
    (u : ShaAvImpossibleV1.FinPlace D.K) (br : D.Br) :
    (S.slot s).branch br (guardFull S s m u) =
      if scriptHere D u br = m.v then (S.slot s).branch br (S.view s m.X)
      else (S.slot s).branch br ⊤ := by
  unfold guardFull BAction.branch BAction.pr
  rw [Stage.Obj.Hom.range, Stage.Obj.Hom.map_sup, ← Stage.Obj.Hom.comp_map,
      ← (S.slot s).act_mul (scriptBopRat_proj' _) (scriptBopRat_proj' _)]
  have hmul : scriptProj D {br} * scriptProj D {σ | scriptHere D u σ ≠ m.v} =
      if scriptHere D u br = m.v then 0 else scriptProj D {br} := by
    funext σ
    show scriptProj D {br} σ * scriptProj D {σ | scriptHere D u σ ≠ m.v} σ = _
    unfold scriptProj
    by_cases h1 : σ ∈ ({br} : Set D.Br)
    · have heq : σ = br := h1; subst heq
      by_cases h2 : scriptHere D u σ = m.v <;> simp [h2]
    · by_cases h2 : scriptHere D u br = m.v <;> simp [h1, h2]
  rw [hmul]
  by_cases h2 : scriptHere D u br = m.v
  · rw [ite_eq_left h2, ite_eq_left h2, baction_act_zero (S.slot s).toBAction]
    exact sup_eq_left.mpr (by
      rintro _ ⟨_, _, rfl⟩; exact Stage.Obj.Cut.zero_mem _)
  · rw [ite_eq_right h2, ite_eq_right h2]
    exact sup_eq_right.mpr (Stage.Obj.Hom.map_mono _ le_top)

theorem price_view_width (s : S.menu) {X : S.tape.Cut}
    (hx : S.Good X) (hcal : (S.slot s).Cal (S.view s X))
    (hg : ((S.slot s).can 0).Good (S.view s X)) (B : S.tape.Hist) (w w' : ℝ) :
    (chargedWithFull S B s w').price (S.view s X) =
      (chargedWithFull S B s w).price (S.view s X) + s.val.nu * (w' - w) * len X := by
  unfold chargedWithFull
  rw [plate_price_width_modify (S.slot s) hcal hg w w' (basesWithFull S B s)
        (basesWithFull_fin S B s),
      core_len_view S s hx, ← stamp_rate_mul s.val]
  ring

theorem potFixed_shift (s : S.menu) (B : S.tape.Hist) (p : FeeProbe D)
    {X : S.tape.Cut} (hx : S.Good X) (hcal : (S.slot s).Cal (S.view s X))
    (hg : ((S.slot s).can 0).Good (S.view s X))
    (hp : ((S.slot s).can 0).Good (S.probe s p))
    (hcal_p : (S.slot s).Cal (S.probe s p ⊓ S.view s X))
    (hlen_p : len (S.probe s p ⊓ S.view s X) = len (S.view s X) * probeKeepExact p S.menu s.val)
    (a : ℝ) :
    potFull S B s (some p) X =
      prongFull S B s p X (a + s.val.width) -
        (1 - probeKeepExact p S.menu s.val) * s.val.nu * (S.tape.deg B X + a * len X) := by
  have h1 := price_view_width S s hx hcal hg B s.val.width (a + s.val.width)
  have hgp : ((S.slot s).can 0).Good (S.probe s p ⊓ S.view s X) := hp.inf hg
  have h2 := plate_price_width_modify (S.slot s) hcal_p hgp s.val.width (a + s.val.width)
    (clipsFull S B s p) (clipsFull_fin S B s p)
  rw [hlen_p, core_len_view S s hx] at h2
  have hnu := stamp_rate_mul s.val
  have h2' : (((S.slot s).can (a + s.val.width)).modify (clipsFull S B s p) (clipsFull_fin S B s p)).price (S.probe s p ⊓ S.view s X) =
      (((S.slot s).can s.val.width).modify (clipsFull S B s p) (clipsFull_fin S B s p)).price (S.probe s p ⊓ S.view s X) +
        a * probeKeepExact p S.menu s.val * s.val.nu * len X :=
    h2.trans (congrArg ((((S.slot s).can s.val.width).modify (clipsFull S B s p) (clipsFull_fin S B s p)).price (S.probe s p ⊓ S.view s X) + ·)
      (by rw [← hnu]; ring))
  dsimp only [potFull, prongFull]
  change (chargedWithFull S B s s.val.width).price (S.view s X) -
      (((S.slot s).can s.val.width).modify (clipsFull S B s p) (clipsFull_fin S B s p)).price (S.probe s p ⊓ S.view s X) -
      (1 - probeKeepExact p S.menu s.val) * s.val.nu * S.tape.deg B X =
    (chargedWithFull S B s (a + s.val.width)).price (S.view s X) -
      (((S.slot s).can (a + s.val.width)).modify (clipsFull S B s p) (clipsFull_fin S B s p)).price (S.probe s p ⊓ S.view s X) -
      (1 - probeKeepExact p S.menu s.val) * s.val.nu * (S.tape.deg B X + a * len X)
  linarith [h1, h2']

end CoreSec

end Conjectures.Bsd.FsRebuildFixed.ChargedSlot

end

end FR04eChargedSlot

section FR04fCurrentAndReady

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
ShaFiniteness, folded square modules {Guard,Adjust,Charged,PassEv,ResCharge} and Fee/Proportion.
-/
noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.ChargedSlot
open Classical Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.ChargeCore
open Conjectures.Bsd.FsRebuildFixed.PlateCab
open Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

structure Current (B : S.tape.Hist) : Prop where
  active : B.Active
  good : B.On S.Good

def Honors (B : S.tape.Hist) (u : ShaAvImpossibleV1.FinPlace D.K) (T : D.Bop) : Prop :=
  ∀ m ∈ B, ∀ σ, scriptHere D u σ = m.v → S.tape.Stable (T σ) m.X

theorem view_le_guard (s : S.menu) (m u) : S.view s m.X ≤ guardFull S s m u :=
  le_sup_left

theorem slot_projectors_sum (s : S.menu) : ∑ br : D.Br, (S.slot s).pr {br} = 1 := by
  have hsum_rat : ∀ (t : Finset D.Br), scriptBopRat D (∑ br ∈ t, scriptProj D {br}) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact scriptBopRat_zero D
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha]
      intro τ; exact OpExt.Rat.add (scriptBopRat_proj' {a} τ) (ih τ)
  have aux : ∀ (t : Finset D.Br),
      (S.slot s).act (∑ br ∈ t, scriptProj D {br}) = ∑ br ∈ t, (S.slot s).pr {br} := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact baction_act_zero (S.slot s).toBAction
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (scriptBopRat_proj' {a}) (hsum_rat t), ih]
  rw [← aux Finset.univ, sum_scriptProj D]
  exact (S.slot s).act_one


open Stage.Obj
variable {S} {B : S.tape.Hist} {s t : S.menu}
  {u : ShaAvImpossibleV1.FinPlace D.K} {T : D.Bop}

theorem stable_guard (s : S.menu) {m : Move D.K S.tape.Cut} (hm : S.Good m.X)
    (ht : scriptBopRat D T)
    (h : ∀ σ, scriptHere D u σ = m.v → S.tape.Stable (T σ) m.X) :
    ((S.slot s).act T).Stable (guardFull S s m u) := by
  have hb (σ : D.Br) :
      (S.slot s).branch σ (((S.slot s).act T).map (guardFull S s m u)) ≤ guardFull S s m u := by
    rw [BAct.branch_act _ σ (scriptBopRat_proj' _) ht (fun _ => ht σ),
      branch_guardFixed]
    split
    · rename_i e
      exact ((Hom.map_mono _ (S.tie.split s hm σ)).trans
        ((core_stable_view_iff S s hm (ht σ)).mpr (h σ e))).trans le_sup_left
    · rename_i e
      have hc := BAct.pr_commute (S.slot s).toBAction {σ} (scriptBopRat_proj' _)
        (show scriptBopRat D (scriptLift D (T σ)) from fun _ => ht σ)
      unfold BAction.branch BAction.vert
      rw [← Hom.mul_map, ← hc.eq, Hom.mul_map]
      refine (Hom.map_mono _ le_top).trans ?_
      change (S.slot s).branch σ ⊤ ≤ guardFull S s m u
      rw [← show (S.slot s).branch σ (guardFull S s m u) =
        (S.slot s).branch σ ⊤ by rw [branch_guardFixed, if_neg e]]
      unfold BAction.branch guardFull
      rw [Hom.map_sup]
      apply sup_le
      · exact (S.tie.split s hm σ).trans le_sup_left
      · rw [Hom.range, ← Hom.mul_map,
          (BAct.pr_commute (S.slot s).toBAction {σ} (scriptBopRat_proj' _)
            (scriptBopRat_proj' _)).eq, Hom.mul_map]
        exact (Hom.map_mono _ le_top).trans le_sup_right
  intro y hy
  have he := DFunLike.congr_fun (slot_projectors_sum S s) y
  rw [Hom.one_apply, Hom.sum_apply] at he
  rw [← he]
  suffices ∀ a : Finset D.Br, (∑ i ∈ a, ((S.slot s).pr {i}) y) ∈ guardFull S s m u from
    this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Cut.zero_mem _
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact Cut.add_mem _ (hb i ⟨y, hy, rfl⟩) ih

theorem sends_adjust {w w' : ℝ} {f : Hom (S.slot s).obj (S.slot t).obj}
    {g : Tower.Hom ((S.slot s).loc u) ((S.slot t).loc u)}
    (inter : ∀ q d, f.comp ((S.slot s).vert (scriptPow D q d)) =
      ((S.slot t).vert (scriptPow D q d)).comp f)
    (sync : ((S.slot s).can w).Sync ((S.slot t).can w') f u g)
    (h : ∀ m ∈ B, f.map (guardFull S s m u) ≤ guardFull S t m u)
    {L K} (hk : g.Sends L K) :
    g.Sends (adjustFull S B s u L) (adjustFull S B t u K) := by
  have comm (a : ℝ) : g.comp ((S.slot s).power u a) = ((S.slot t).power u a).comp g := by
    have h1 := sync.comp ((S.slot s).sync (script_bop_rat_pow D u.1 a) w w u)
    change ((S.slot s).can w).Sync ((S.slot t).can w')
      (f.comp ((S.slot s).vert (scriptPow D u.1 a))) u _ at h1
    erw [inter u.1 a] at h1
    exact h1.unique (((S.slot t).sync (script_bop_rat_pow D u.1 a) w' w' u).comp sync)
  induction B with
  | nil => exact hk
  | cons m B ih =>
    obtain ⟨hm, h⟩ := List.forall_mem_cons.mp h
    rw [adjustFull_cons, adjustFull_cons]
    split
    · refine sends_subPart (sync.carries hm) (ih h) ?_
      obtain ⟨a, ha, ha'⟩ := board_power_iso (S.slot s).toBoard u m.d
      obtain ⟨b, hb, hb'⟩ := board_power_iso (S.slot t).toBoard u m.d
      rw [boardShift_eq_of_iso _ _ _ _ a ha ha', boardShift_eq_of_iso _ _ _ _ b hb hb']
      intro x hx
      change a.inv x ∈ adjustFull S B s u L at hx
      change b.inv (g x) ∈ adjustFull S B t u K
      rw [ha'] at hx
      rw [hb']
      exact (show g ((S.slot s).power u (-m.d) x) = (S.slot t).power u (-m.d) (g x)
        from DFunLike.congr_fun (comm (-m.d)) x) ▸ ih h hx
    · exact ih h

def enfs (S : FoldedSqFull D) (B : S.tape.Hist) (s : S.menu) : (S.slot s).Bases :=
  fun u => adjustFull S B s u ((S.slot s).enf u)

theorem enfs_fin (S : FoldedSqFull D) (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, enfs S B s u = (S.slot s).enf u :=
  (adjustFull_fin S B s).mono fun _ h => h _

abbrev apart (S : FoldedSqFull D) (B : S.tape.Hist) (s : S.menu) (w : ℝ) :=
  ((S.slot s).sep w).modify (enfs S B s) (enfs_fin S B s)

theorem valid_current (h : FoldedValidFull S B) : Current S B :=
  ⟨h.active, fun m hm => (h.fine m hm).good⟩

namespace Current

variable (H : Current S B) (s : S.menu)
include H

theorem hot_adjust (ht : scriptBopRat D T) (h : Honors S B u T)
    {L K} (hk : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (adjustFull S B s u L) (adjustFull S B s u K) := by
  refine sends_adjust (s := s) (t := s) ?_ ((S.slot s).sync ht 0 0 u)
    (fun m hm => stable_guard s (H.good m hm) ht (h m hm)) hk
  intro q a
  unfold BAction.vert
  rw [← (S.slot s).act_mul ht (script_bop_rat_pow D q a),
      ← (S.slot s).act_mul (script_bop_rat_pow D q a) ht]
  apply congrArg (S.slot s).act
  funext σ
  exact (OpExt.scalar_commute _ (T σ)).eq.symm

theorem sends_bases (ht : scriptBopRat D T) (h : Honors S B u T)
    (hi : Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D T (VPlaceRep u.2)) (hb : Script.Bop.BlockConst T (VPlaceRep u.2)) :
    ((S.slot s).hot u T).Sends (basesWithFull S B s u) (basesWithFull S B s u) :=
  H.hot_adjust s ht h ((S.full s).base_maps ht u hi hb)

theorem sends_enfs (ht : scriptBopRat D T) (h : Honors S B u T)
    (hi : Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D T (VPlaceRep u.2)) :
    ((S.slot s).hot u T).Sends (enfs S B s u) (enfs S B s u) :=
  H.hot_adjust s ht h ((S.full s).enf_maps ht u hi)

theorem integral_vert {f : D.R} (hf : Op.Good D.n f) (h : B.On (S.tape.Stable f))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') :
    (chargedWithFull S B s w).Integral (chargedWithFull S B s w') ((S.slot s).vert f) := by
  have hr : scriptBopRat D (scriptLift D f) := fun _ => op_good_rat D hf
  have bc (u : ShaAvImpossibleV1.FinPlace D.K) :
      Script.Bop.BlockConst (scriptLift D f) (VPlaceRep u.2) := fun _ _ _ => rfl
  have hi (u : ShaAvImpossibleV1.FinPlace D.K) :
      Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D (scriptLift D f) (VPlaceRep u.2) := fun _ => op_good_integralAt D hf _
  exact WC.Bundle.Fee.modify _ _ _ _ ((S.full s).integral hf w w' hw) fun u =>
    ⟨_, ⟨(S.slot s).sync hr w w' u, (S.full s).base_maps hr u (hi u) (bc u)⟩,
      H.sends_bases s hr (fun m hm _ _ => h m hm) (hi u) (bc u)⟩

theorem integral_pr (σ : D.Br) (w : ℝ) :
    (apart S B s w).Integral (apart S B s w) ((S.slot s).pr {σ}) := by
  have hr := scriptBopRat_proj' (D := D) {σ}
  have hg (τ : D.Br) : Op.Good D.n (scriptProj D {σ} τ) := by
    unfold scriptProj
    split
    · exact OpExt.good_one
    · exact OpExt.good_zero
  refine WC.Bundle.Fee.modify _ _ _ _ ((S.full s).integral_pr σ w) fun u => ?_
  have hi := script_bop_integralAt_of_good D hg (VPlaceRep u.2)
  refine ⟨_, ⟨(S.slot s).sync hr w w u, (S.full s).enf_maps hr u hi⟩,
    H.sends_enfs s hr ?_ hi⟩
  intro m hm τ _
  apply S.tape_valid.stable_scalar (hr τ) _ (S.tie.adm (H.good m hm))
  unfold scriptProj
  split
  · exact ⟨1, OpExt.scalar_one.symm⟩
  · exact ⟨0, OpExt.scalar_zero.symm⟩

end Current

open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.ShowCurtain (tape_opt_hn tape_len_sec_opt tape_sec_le_sat)
variable {X : S.tape.Cut} {a : ℝ}

private theorem move_of_cost (X : S.tape.Cut) (c : ℝ) (hc : 0 ≤ c) :
    ∃ m : Move D.K S.tape.Cut, m.X = X ∧ ShaAvCoarseV1.Unram D.K m.v.1 ∧
      VPlaceWeight m.v.2 * m.d = c := by
  obtain ⟨p,hp,_⟩ := ShaAvImpossibleV1.Script.exists_active_ne D ⟨2, Nat.prime_two⟩
  let v := VPlace.mk (Classical.choice (inferInstance : Nonempty (ShaAvCoarseV1.FinEmb D.K p)))
  have hv := VPlaceWeight_pos v
  exact ⟨⟨⟨p, v⟩, c / VPlaceWeight v, div_nonneg hc hv.le, X⟩, rfl, hp, mul_div_cancel₀ _ hv.ne'⟩

theorem optimizer_cover (H : FoldedValidFull S B) (hx : S.Fine X)
    (ho : S.tape.Opt B a X) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (S.tape.sec B X w) ≤ S.view s X ∧
    len (S.tape.sec B X w ⊓ (S.ev s w).ker) = len (S.tape.sec B X (w - s.val.width)) := by
  obtain ⟨m, he, hu, hc⟩ := move_of_cost (S := S) X (|w-a| + 1) (by positivity)
  have hm : S.Fine m.X := he.symm ▸ hx
  have h := FoldedValidFull.cons (m := m) H hu hm
  have hk := FoldedValidFull.good h
  have opt := tape_opt_cons_ge S.tape S.tape_valid ho (S.tie.adm hm.good) he.le
  have hw : w < a + VPlaceWeight m.v.2 * m.d := by rw [hc]; linarith [le_abs_self (w-a)]
  have hs (y : ℝ) (hy : y ≤ w) : S.tape.sec B X y = S.tape.sol (m :: B) y := by
    rw [← tape_sec_cons_of_le S.tape S.tape_valid hm.small he.ge]
    exact tape_opt_sec_eq S.tape S.tape_valid opt (hy.trans hw.le)
  rw [hs w le_rfl, hs _ (sub_le_self _ (ShaOpsAccessProof.stamp_width_pos s.val).le)]
  exact ⟨(S.tie.ev_le h.active hk s w).trans
    ((core_view_le_view S s (S.tie.good_hn h.active hk w) hx.good).mpr
      (tape_opt_hn_le S.tape S.tape_valid opt hw)), S.tie.ev_kernel h.active hk s w⟩

theorem optimizer_surj (H : FoldedValidFull S B) (hx : S.Fine X)
    (ho : S.tape.Opt B a X) (s : S.menu) {w : ℝ} (hw : a + s.val.width ≤ w) :
    (S.ev s w).map (S.tape.sec B X w) = S.view s X := by
  obtain ⟨le, ker⟩ := optimizer_cover H hx ho s w
  apply eq_of_len_eq le
  have h := (S.ev s w).rank (S.tape.sec B X w)
  rw [ker, tape_len_sec_opt S.tape S.tape_valid B ho (le_sub_iff_add_le.mpr hw),
    tape_len_sec_opt S.tape S.tape_valid B ho (by linarith [ShaOpsAccessProof.stamp_width_pos s.val] : a ≤ w)] at h
  rw [core_len_view S s hx.good]
  linarith

theorem optimizer_res (H : FoldedValidFull S B) (hx : S.Fine X)
    (ho : S.tape.Opt B a X) (h : t.val.Thin s.val) :
    (S.res s t).map (S.view s X) = S.view t X := by
  let w := max (a + s.val.width) (a + t.val.width)
  rw [← optimizer_surj H hx ho s (w := w) (le_max_left ..),
      ← optimizer_surj H hx ho t (w := w) (le_max_right ..), ← Hom.comp_map, S.res_ev h]

private theorem heavy_bound {m : Move D.K S.tape.Cut} {Y : S.tape.Cut}
    (hx : S.Fine m.X) (h : S.tape.Opt (m :: B) a Y) (hc : VPlaceWeight m.v.2 * m.d = 2*a) :
    a * dist Y m.X ≤ -2 * S.tape.deg B m.X := by
  have hd := S.tape_valid.delay_good (m :: B)
  have hi : S.tape.Small (m.X ⊓ Y) := hd.inf hx.small h.1
  have hs : S.tape.Small (m.X ⊔ Y) := hd.sup hx.small h.1
  have supD : S.tape.deg (m :: B) m.X + S.tape.deg (m :: B) Y ≤
      S.tape.deg (m :: B) (m.X ⊓ Y) + S.tape.deg (m :: B) (m.X ⊔ Y) :=
    hd.super hx.small h.1
  have ha := S.tie.adm hx.good
  have opt := tape_opt_bound S.tape S.tape_valid h hx.small
  rw [tape_deg_cons_of_le S.tape S.tape_valid ha ha le_rfl] at opt supD
  rw [tape_deg_cons_of_ge S.tape S.tape_valid (subset_closure hs) ha le_sup_left, hc] at supD
  have ni := tape_deg_nonpos S.tape S.tape_valid hi (m :: B)
  have ns := tape_deg_nonpos S.tape S.tape_valid hs B
  rw [dist_eq_d1, d1, gap, gap, inf_comm Y]
  linear_combination opt + supD + ni + ns - 2 * a * len_val m.X Y

theorem fine_approx (hx : S.Fine X) :
    ∃ (m : ℝ → Move D.K S.tape.Cut) (Y : ℝ → S.tape.Cut),
      Tendsto Y atTop (𝓝 X) ∧ ∀ a, (m a).X = X ∧ FoldedValidFull S [m a] ∧
        S.Fine (Y a) ∧ S.tape.Opt [m a] a (Y a) := by
  choose m he hu hc using fun a : ℝ => move_of_cost (S := S) X (2 * max a 0) (by positivity)
  let Y := fun a : ℝ => S.tape.hn [m a] a
  have hm (a) : S.Fine (m a).X := (he a).symm ▸ hx
  have h (a) := FoldedValidFull.cons (m := m a) (foldedValidFixed_nil (S := S)) (hu a) (hm a)
  have ho (a) : S.tape.Opt [m a] a (Y a) := tape_opt_hn S.tape S.tape_valid _ _
  refine ⟨m, Y, ?_, fun a => ⟨he a, h a,
    ⟨S.tie.good_hn (h a).active (FoldedValidFull.good (h a)) a, (ho a).1⟩, ho a⟩⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim : Tendsto (fun a : ℝ => (-2 * S.tape.deg [] X) / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hh := heavy_bound (hm a) (ho a) ((hc a).trans (by rw [max_eq_left ha.le]))
  rw [he] at hh
  exact (le_div_iff₀' ha).mpr hh

theorem fine_view_limit (s : S.menu) {Y : ℝ → S.tape.Cut}
    (hx : S.Fine X) (hy : ∀ a, S.Fine (Y a)) (h : Tendsto Y atTop (𝓝 X)) :
    Tendsto (fun a => S.view s (Y a)) atTop (𝓝 (S.view s X)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := (tendsto_iff_dist_tendsto_zero.mp h).const_mul s.val.width
  rw [mul_zero] at hh
  exact hh.congr fun a => by
    rw [dist_eq_d1, dist_eq_d1, d1, d1, core_gap_view S s (hy a).good hx.good,
      core_gap_view S s hx.good (hy a).good, mul_add]

theorem fine_res (hx : S.Fine X) (h : t.val.Thin s.val) :
    (S.res s t).map (S.view s X) = S.view t X := by
  obtain ⟨m,Y,hy,k⟩ := fine_approx hx
  have lim (s) := fine_view_limit s hx (fun a => (k a).2.2.1) hy
  exact tendsto_nhds_unique_of_eventuallyEq (((S.res s t).continuous_map.tendsto _).comp (lim s))
    (lim t) (Eventually.of_forall fun a => optimizer_res (k a).2.1 (k a).2.2.1 (k a).2.2.2 h)

theorem fine_ev_sat (hx : S.Fine X) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (S.tape.sat X w) ≤ S.view s X := by
  obtain ⟨m,Y,hy,k⟩ := fine_approx hx
  refine ge_of_tendsto (fine_view_limit s hx (fun a => (k a).2.2.1) hy) ?_
  filter_upwards [eventually_ge_atTop w] with a ha
  obtain ⟨e,H,hY,ho⟩ := k a
  have hl := (optimizer_cover H hY ho s w).1
  rw [tape_opt_sec_eq S.tape S.tape_valid ho ha] at hl
  apply le_trans _ hl
  apply Hom.map_mono
  have hc := S.tape_valid.sol_cons (m := m a) (H.fine (m a) (by simp)).small [] w
  rw [TapeFull.sec, S.tape_valid.sol_nil, Pi.top_apply, top_inf_eq, e] at hc
  exact hc

theorem fine_ev_sec (hx : S.Fine X) (B : S.tape.Hist) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (S.tape.sec B X w) ≤ S.view s X :=
  (Hom.map_mono _ (tape_sec_le_sat ..)).trans (fine_ev_sat hx s w)

namespace Valid
variable (H : FoldedValidFull S B) (h : t.val.Thin s.val)
include H h

theorem res_guard {m : Move D.K S.tape.Cut} (hm : m ∈ B) (u) :
    (S.res s t).map (guardFull S s m u) ≤ guardFull S t m u := by
  unfold guardFull BAction.pr Hom.range
  rw [Hom.map_sup, fine_res (H.fine m hm) h, ← Hom.comp_map, S.res_act h (scriptBopRat_proj' _),
    Hom.comp_map]
  exact sup_le_sup le_rfl (Hom.map_mono _ le_top)

theorem rhot_bases (u) : (S.rhot s t u).Sends (basesWithFull S B s u) (basesWithFull S B t u) :=
  sends_adjust (S := S) (s := s) (t := t) (plate_inter_res (C := S.toCabinetFull) h)
    (S.rsync h 0 0 u) (fun _ hm => res_guard H h hm u) (S.rhot_base h u)

theorem rhot_enfs (u) : (S.rhot s t u).Sends (enfs S B s u) (enfs S B t u) :=
  sends_adjust (S := S) (s := s) (t := t) (plate_inter_res (C := S.toCabinetFull) h)
    (S.rsync h 0 0 u) (fun _ hm => res_guard H h hm u) (S.rhot_enf h u)

theorem spec_res_charged (w w' u) :
    (chargedWithFull S B s w).Spec (chargedWithFull S B t w') (S.res s t) u (S.rhot s t u) :=
  ⟨S.rsync h w w' u, rhot_bases H h u⟩

end Valid

namespace Ready

def PassEv (S : FoldedSqFull D) (B : S.tape.Hist) (s : S.menu) (w : ℝ) : Prop :=
  ∀ u x, x ∈ (S.V w).base u → x ∈ (S.V w).red u (S.tape.sol B w) →
    (S.V w).hot ((S.slot s).can w) (S.ev s w) u x ∈ basesWithFull S B s u

theorem integral_sec_of_pass {w : ℝ} (h : PassEv S B s w)
    (hg : (S.V w).Good (S.tape.sec B X w)) :
    ((S.V w).sub _ hg).Integral (chargedWithFull S B s w)
      ((S.ev s w).comp (S.tape.sec B X w).incl) := by
  have hi : (S.V w).Integral ((S.slot s).can w) (S.ev s w) := S.ev_integral s w
  refine WC.Bundle.Integral.modify_right _ _ (hi.comp ((S.V w).integral_incl _ hg)) fun u => ?_
  have hs := (WC.Bundle.Fee.specialize (S.ev_integral s w) u).sync.comp
    ((S.V w).spec_incl _ hg u).sync
  erw [hs.hot]
  exact fun x hx => h u x.val hx ((S.V w).red_mono u (show S.tape.sec B X w ≤ S.tape.sol B w
    from inf_le_left) x.property)

end Ready


namespace Core
open Stage

theorem cal_idx {W : WC (scriptWt D)} [W.Sound] {t : Stamp} (P : Board D W t)
    {Y : P.obj.Cut} (hc : P.Cal Y) (u : ShaAvImpossibleV1.FinPlace D.K) (L : (P.loc u).Lat) :
    (P.red u Y).idx L ((boardFlow P u).shift 1 L) = t.rate * len Y := by
  rw [flow_idx_shift_one _ (board_stable_red P u hc.stable)]
  obtain ⟨F, hf, hr⟩ := hc.eq u
  have eq : F.shift 1 0 = (boardFlow P u).shift 1 0 := by
    apply Tower.Lat.ext; intro y
    change F.act (-1) y ∈ (0 : (P.loc u).Lat) ↔ P.power u (-1) y ∈ (0 : (P.loc u).Lat)
    rw [hf]
  unfold Tower.Flow.response at hr ⊢
  rwa [eq] at hr

theorem cold_ortho (S : FoldedSqFull D) (s : S.menu) : Ortho (fun br : D.Br => (S.slot s).pr {br}) where
  sq br := by
    change (S.slot s).act (scriptProj D {br}) * (S.slot s).act (scriptProj D {br}) = _
    have hm := (S.slot s).act_mul (scriptBopRat_proj' {br}) (scriptBopRat_proj' {br})
    have hsq : scriptProj D {br} * scriptProj D {br} = scriptProj D {br} := by
      funext σ
      show scriptProj D {br} σ * scriptProj D {br} σ = scriptProj D {br} σ
      unfold scriptProj
      by_cases h : σ ∈ ({br} : Set D.Br) <;> simp [h]
    rw [hsq] at hm; exact hm.symm
  mul {br₁ br₂} h := by
    change (S.slot s).act (scriptProj D {br₁}) * (S.slot s).act (scriptProj D {br₂}) = 0
    have hm := (S.slot s).act_mul (scriptBopRat_proj' {br₁}) (scriptBopRat_proj' {br₂})
    have hz : scriptProj D {br₁} * scriptProj D {br₂} = 0 := by
      funext σ
      show scriptProj D {br₁} σ * scriptProj D {br₂} σ = 0
      unfold scriptProj
      by_cases h1 : σ ∈ ({br₁} : Set D.Br)
      · have h2 : σ ∉ ({br₂} : Set D.Br) := fun h2 => h (h1.symm.trans h2)
        simp [h1, h2]
      · simp [h1]
    rw [hz, baction_act_zero (S.slot s).toBAction] at hm; exact hm.symm

set_option maxHeartbeats 1200000 in
theorem cal_split (s : S.menu) (Y : (S.slot s).obj.Cut)
    (st : (S.slot s).Stable Y) (hsplit_g : (S.slot s).Split Y)
    (hbr : ∀ σ, (S.slot s).Cal ((S.slot s).branch σ Y)) : (S.slot s).Cal Y := by
  classical
  refine ⟨st, fun u => ⟨boardFlow (S.slot s).toBoard u, fun _ => rfl, ?_⟩⟩
  let L := (S.slot s).enf u
  let K := (boardFlow (S.slot s).toBoard u).shift 1 L
  let g := fun σ : D.Br => (S.slot s).hot u (scriptProj D {σ})
  have syn (σ : D.Br) : ((S.slot s).can 0).Sync ((S.slot s).can 0) ((S.slot s).pr {σ}) u (g σ) :=
    (S.slot s).sync (scriptBopRat_proj' _) 0 0 u
  have hL (σ : D.Br) : (g σ).Sends L L := by
    have hg (τ : D.Br) : Op.Good D.n (scriptProj D {σ} τ) := by
      unfold scriptProj
      split
      · exact OpExt.good_one
      · exact OpExt.good_zero
    exact (S.full s).enf_maps (scriptBopRat_proj' _) u
      (script_bop_integralAt_of_good D hg (VPlaceRep u.2))
  have hK (σ : D.Br) : (g σ).Sends K K := by
    have z := board_sync_power (S.slot s).toBoard u 0 0 (-1)
    have e := z.comp (syn σ)
    have c : ((S.slot s).vert (scriptPow D u.1 (-1))).comp ((S.slot s).pr {σ}) =
        ((S.slot s).pr {σ}).comp ((S.slot s).vert (scriptPow D u.1 (-1))) := by
      unfold BAction.vert BAction.pr
      rw [← (S.slot s).act_mul (script_bop_rat_pow D _ _) (scriptBopRat_proj' _),
        ← (S.slot s).act_mul (scriptBopRat_proj' _) (script_bop_rat_pow D _ _)]
      apply congrArg (S.slot s).act
      funext τ
      exact (OpExt.scalar_commute _ (scriptProj D {σ} τ)).eq
    erw [c] at e
    have a := e.unique ((syn σ).comp z)
    intro y hy
    change (S.slot s).power u (-1) (g σ y) ∈ L
    have eq : (S.slot s).power u (-1) (g σ y) = g σ ((S.slot s).power u (-1) y) := DFunLike.congr_fun a y
    rw [eq]
    exact hL σ hy
  have ort : Ortho (fun σ : D.Br => (S.slot s).pr {σ}) := by
    exact cold_ortho S s
  have hs : ∑ σ, g σ = 1 := by
    have e := WC.Bundle.Sync.sum' (A := (S.slot s).can 0) (B := (S.slot s).can 0) (v := u)
      (s := Finset.univ) (f := fun σ => (S.slot s).pr {σ})
      (k := g) (fun i _ => syn i)
    erw [slot_projectors_sum S s] at e
    exact e.unique ((S.slot s).can 0 |>.spec_id u).sync
  have hsum_hot_apply (x : (S.slot s).loc u) : ∑ σ, (g σ) x = x := by
    have k (a : Finset D.Br) : (∑ σ ∈ a, g σ) x = ∑ σ ∈ a, g σ x := by
      induction a using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
      | @insert i a hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← k, hs]; rfl
  have hlen_split : ∀ (A B : ((S.slot s).loc u).Lat)
      (hA : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends A A)
      (hB : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends B B),
      len (((S.slot s).red u Y).cut A B) =
        ∑ σ : D.Br, len (((S.slot s).red u ((S.slot s).branch σ Y)).cut A B) := by
    intro A B hA hB
    let p : D.Br → Obj.Hom (A.window B) (A.window B) := fun σ =>
      ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
    have hpo : Ortho p := by
      constructor
      · intro i
        have z := (syn i).comp (syn i)
        have e : ((S.slot s).pr {i}).comp ((S.slot s).pr {i}) = (S.slot s).pr {i} := ort.sq i
        erw [e] at z
        have c := z.unique (syn i)
        apply Obj.Hom.ext; intro y
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change (g i).win (hA i) (hB i) ((g i).win (hA i) (hB i) (A.cls B x)) = _
        erw [Tower.Hom.win_cls, Tower.Hom.win_cls]
        exact congrArg (A.cls B) (Subtype.ext (DFunLike.congr_fun c x.1))
      · intro i j hij
        have z := (syn i).comp (syn j)
        have e : ((S.slot s).pr {i}).comp ((S.slot s).pr {j}) = 0 := ort.mul hij
        erw [e] at z
        have c := z.unique (WC.Sound.spec_zero ((S.slot s).can 0) ((S.slot s).can 0) u).sync
        apply Obj.Hom.ext; intro y
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change (g i).win (hA i) (hB i) ((g j).win (hA j) (hB j) (A.cls B x)) = 0
        erw [Tower.Hom.win_cls, Tower.Hom.win_cls, ← map_zero (A.cls B)]
        exact congrArg (A.cls B) (Subtype.ext (DFunLike.congr_fun c x.1))
    have hps : ∑ σ : D.Br, p σ = (A.window B).id := DFunLike.ext _ _ fun y => by
      obtain ⟨x, rfl⟩ := A.cls_surj B y
      have hsum_apply : ∀ (F : Finset D.Br) (z : A.window B),
          (∑ σ ∈ F, p σ) z = ∑ σ ∈ F, p σ z := fun F z => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihF]; rfl
      rw [hsum_apply]
      have hwin_eq : ∀ σ, p σ (A.cls B x) = A.cls B ⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ :=
        fun σ => Tower.Hom.win_cls ..
      simp only [hwin_eq, ← map_sum]
      refine congrArg (A.cls B) (Subtype.ext ?_)
      have hcoe_sum : ∀ (F : Finset D.Br),
          (∑ σ ∈ F, (⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ : A.sg)).val =
            ∑ σ ∈ F, ((S.slot s).hot u (scriptProj D {σ})) x.1 := fun F => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ihF]
      exact (hcoe_sum Finset.univ).trans (hsum_hot_apply x.1)
    have hpmap : ∀ σ : D.Br, (p σ).map (((S.slot s).red u Y).cut A B) =
        ((S.slot s).red u ((S.slot s).branch σ Y)).cut A B := fun σ =>
      Cut.ext fun z => by
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := Tower.Sub.mem_cut.mp hw
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) ∈ _
          rw [Tower.Hom.win_cls]
          exact Tower.Sub.mem_cut.mpr ⟨⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩,
            ((S.slot s).sync (scriptBopRat_proj' (D := D) {σ}) 0 0 u).carries le_rfl hx, rfl⟩
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Tower.Sub.mem_cut.mp hz
          refine ⟨A.cls B ⟨x.1, x.2⟩,
            Tower.Sub.mem_cut.mpr ⟨x, ((S.slot s).can 0).red_mono u (hsplit_g σ) hx, rfl⟩, ?_⟩
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) = A.cls B x
          rw [Tower.Hom.win_cls]
          refine congrArg (A.cls B) (Subtype.ext ?_)
          have hself : ((S.slot s).hot u (scriptProj D {σ})) x.1 = x.1 := by
            calc ((S.slot s).hot u (scriptProj D {σ})) x.1
                = ∑ τ : D.Br, ((S.slot s).hot u (scriptProj D {τ})) x.1 :=
                  (Finset.sum_eq_single (f := fun τ => ((S.slot s).hot u (scriptProj D {τ})) x.1)
                    σ (fun τ _ hne => by
                      have hcar : ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈
                          (S.slot s).red u ((S.slot s).branch τ ((S.slot s).branch σ Y)) :=
                        ((S.slot s).sync (scriptBopRat_proj' (D := D) {τ}) 0 0 u).carries le_rfl hx
                      have e : ((S.slot s).pr {τ}).comp ((S.slot s).pr {σ}) = 0 := ort.mul hne
                      rw [BAction.branch, BAction.branch, ← Hom.comp_map, e, Hom.zero_map] at hcar
                      change ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈ ((S.slot s).can 0).red u ⊥ at hcar
                      rw [((S.slot s).can 0).red_bot] at hcar
                      exact hcar) (fun h => (h (Finset.mem_univ σ)).elim)).symm
              _ = x.1 := hsum_hot_apply x.1
          exact hself
    rw [hpo.len_eq_sum hps fun σ => by
      change (p σ).map (((S.slot s).red u Y).cut A B) ≤ _
      rw [hpmap σ]; exact Tower.Sub.cut_mono (((S.slot s).can 0).red_mono u (hsplit_g σ)) ..]
    exact Finset.sum_congr rfl fun σ _ => congrArg len (hpmap σ)
  have hidx_split : ((S.slot s).red u Y).idx L K =
      ∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ Y)).idx L K := by
    simp only [Tower.Sub.idx, ← Finset.sum_div]
    rw [hlen_split L K hL hK, hlen_split K L hK hL, ← Finset.sum_sub_distrib]
  rw [← flow_idx_shift_one _ (board_stable_red (S.slot s).toBoard u st) L, hidx_split,
    ort.len_eq_sum (slot_projectors_sum S s) (fun σ => hsplit_g σ), Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ =>
    cal_idx (S.slot s).toBoard (hbr σ) u L

theorem cal_view (s : S.menu) (hx : S.Good X) : (S.slot s).Cal (S.view s X) :=
  cal_split s _ (core_stable_view S s hx) (S.tie.split s hx) (fun σ => S.tie.cal_branch s σ hx)

end Core

end Conjectures.Bsd.FsRebuildFixed.ChargedSlot

end

end FR04fCurrentAndReady
