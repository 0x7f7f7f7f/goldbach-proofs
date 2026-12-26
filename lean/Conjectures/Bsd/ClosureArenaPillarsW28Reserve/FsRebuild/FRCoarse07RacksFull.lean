import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PlateFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse06
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted from openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness, RankOp, Rank and Bin/Full.
The calibration and descent arguments use Tilt, Fee/Web, Fee/Proportion,
Fee/ProbeBite and Bin/Probe. The calculation of raw rank follows FeeProbeFixed.
The final assembly uses the local FR08gRebuildUncond proof of Rebuild/Rack,
Rebuild/Portal and Rebuild/Theory with the coarse rebuild imports.

# Rebuilding a pack of full folded squares

For each bin, restrict the rank formula to the two endpoint cuts, transfer
evaluation through the history of the bin, and compare the fee of its quotient
probe with the change in potential. These three results construct the racks
needed by the rebuild theorem. The branch maps are transported separately.

The input to every construction is the full structure on the original slots.
In particular the local maps used for calibration are available before the
rack prices have been bounded. No property of the output square is assumed.
-/

noncomputable section

namespace Conjectures.Bsd.ArenaTopClean.RackRank

open Classical Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.OpExt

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
    (_hf : pay r.stage fv = payload hS.idxFin)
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

/-! ## Coordinate masks

A basis among the columns gives a diagonal mask of the same rank as the
matrix, and multiplication on the right by this mask preserves rank.
Transposition gives the corresponding statement on the left. We apply both
to the identity coefficients of the group algebra entries. -/

section Matrix
open Matrix Classical
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]


private theorem mask_cols (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (A * M).rank = A.rank := by
  obtain ⟨κ, c, hci, hcsp, hcli⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c hci
  refine ⟨(· ∈ Set.range c), ?_, ?_⟩
  · rw [A.rank_eq_finrank_span_cols, ← hcsp, finrank_span_eq_card hcli, rank_diagonal]
    simp
    exact Fintype.card_congr (Equiv.ofInjective c hci).symm
  · apply le_antisymm (rank_mul_le_left ..)
    rw [A.rank_eq_finrank_span_cols, ← hcsp, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨c i, ?_⟩
    funext j
    simp [Matrix.col]
    rfl

private theorem mask_rows (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (M * A).rank = A.rank := by
  obtain ⟨f, hm, hr⟩ := mask_cols Aᵀ
  rw [rank_transpose] at hm hr
  refine ⟨f, hm, ?_⟩
  rw [← rank_transpose, transpose_mul, diagonal_transpose, hr]
end Matrix

private theorem disj_perm {I : Type} [Finite I] (f : I → Prop)
    (h : Nonempty ({i // f i} ↪ {i // ¬ f i})) :
    ∃ e : Equiv.Perm I, ∀ i, f i → ¬ f (e i) := by
  obtain ⟨u⟩ := h
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ u)
    Subtype.val_injective (Subtype.val_injective.comp u.injective)
  exact ⟨e, fun i hi ↦ show ¬ f (e (Subtype.val ⟨i,hi⟩)) by
    rw [he]
    exact (u ⟨i,hi⟩).2⟩

private theorem disj_perm' {I : Type} [Fintype I] (f : I → Prop) :
    ∃ (f' : I → Prop) (e : Equiv.Perm I),
      (f' = f ∨ f' = (¬ f ·)) ∧ ∀ i, f' i → ¬ f' (e i) := by
  classical
  rcases le_total (Fintype.card {i // f i}) (Fintype.card {i // ¬ f i}) with h|h
  · obtain ⟨e,he⟩ := disj_perm f (Function.Embedding.nonempty_of_card_le h)
    exact ⟨_, e, .inl rfl, he⟩
  · obtain ⟨e,he⟩ := disj_perm (¬ f ·)
      (Function.Embedding.nonempty_of_card_le (by simpa using h))
    exact ⟨_, e, .inr rfl, he⟩

section FiniteMatrices
open Matrix

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

def mark (R : Type) [Ring R] (f : I → Prop) : Matrix I I R :=
  diagonal (fun i => if f i then 1 else 0)

def perm (R : Type) [Ring R] (e : Equiv.Perm I) : Matrix I I R :=
  .of fun i j => if e i = j then 1 else 0

theorem mark_mul (f g : I → Prop) :
    mark R f * mark R g = mark R (fun i => f i ∧ g i) := by
  unfold mark
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp_all

theorem mark_disjoint {f g : I → Prop} (h : ∀ i, f i → ¬g i) :
    mark R f * mark R g = 0 := by
  rw [mark_mul]
  unfold mark
  rw [← diagonal_zero]
  congr 1
  funext i
  rw [ite_eq_right (fun e => h i e.1 e.2)]

omit [Fintype I] in
theorem mark_add {f g : I → Prop} (h : ∀ i, f i → ¬g i) :
    mark R f + mark R g = mark R (fun i => f i ∨ g i) := by
  unfold mark
  rw [diagonal_add]
  congr 1
  funext i
  by_cases hi : f i <;> simp [hi, h i]

omit [Fintype I] in
theorem mark_compl (f : I → Prop) : mark R f + mark R (fun i => ¬ f i) = 1 := by
  rw [mark_add (fun i h hn => hn h)]
  ext i j
  by_cases e : i = j <;> simp [mark, Matrix.one_apply, e, Classical.em]

theorem perm_mark (f : I → Prop) (e : Equiv.Perm I) :
    perm R e * mark R f * perm R e.symm = mark R (f ∘ e) := by
  rw [mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp only [perm, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp [mark, Matrix.diagonal_apply]

variable {K G : Type} [Field K] [Group G]

theorem mark_rank (f : I → Prop) :
    ((mark (MonoidAlgebra K G) f).map (fun c => c.coeff 1)).rank = (mark K f).rank := by
  congr 1
  ext i j
  simp [mark, diagonal_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]

theorem right_mark (A : Matrix I I (MonoidAlgebra K G)) (f : I → Prop) :
    (A * mark _ f).map (fun c => c.coeff 1) = A.map (fun c => c.coeff 1) * mark _ f := by
  ext i j
  simp [mark]
  split_ifs <;> simp

theorem left_mark (A : Matrix I I (MonoidAlgebra K G)) (f : I → Prop) :
    (mark _ f * A).map (fun c => c.coeff 1) = mark _ f * A.map (fun c => c.coeff 1) := by
  ext i j
  simp [mark]
  split_ifs <;> simp

end FiniteMatrices

/-! ## Representatives on a common stage

All masks and permutations below live on the index family of the given
operator. This lets the multiplication identities pass through the payload
equalities. For a binary matrix the coefficient test is made after adjoining
the two indices and the group element to the stage. The ultrafilter then
chooses a single value for that coefficient. -/

section Aligned
variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S]

abbrev idx {S : Obj.{0}} (r : Reidx (obj_single_tok S).choose) (k : ShelfModel.Sample) :=
  (obj_single_tok S).choose_spec.choose (r k)

variable {r : Reidx (obj_single_tok S).choose}

abbrev Mat (r : Reidx (obj_single_tok S).choose) (K G : Type) [Field K] :=
  ∀ k, Matrix (idx (S := S) r k) (idx (S := S) r k) (MonoidAlgebra K G)

def realize (a : Mat (S := S) r K G) : Op S K G :=
  fromPayload _ (pay r.stage a)
    ((tok_pay ..).trans ((g_reidx r (fun i => Matrix ((obj_single_tok S).choose_spec.choose i)
       ((obj_single_tok S).choose_spec.choose i) (MonoidAlgebra K G))).trans
       (op_tok_eq S K G).symm))

set_option maxHeartbeats 1200000 in
theorem elementary {A : Op S K G} {a : Mat (S := S) r K G}
    (ha : pay r.stage a = payload A) (h : ∀ k x y, a k x y = 0 ∨ a k x y = 1) :
    Op.Pure A ∧ Binary A := by
  constructor
  · apply (supported_iff_pay (r := r) ha).mpr
    refine Filter.Eventually.of_forall fun k x y g hg => ?_
    rcases h k x y with e|e
    · rw [e] at hg
      exact False.elim (hg rfl)
    · rw [e] at hg
      change (Finsupp.single (1 : G) (1 : K)) g ≠ 0 at hg
      rw [Finsupp.single_apply] at hg
      by_contra hn
      exact hg (ite_eq_right (Ne.symm (show g ≠ 1 from hn)))
  intro x y gp
  obtain ⟨qx, xv, hxv⟩ := elem_reidx_lift x r
  let r1 := r.comp qx
  obtain ⟨qy, yv, hyv⟩ := elem_reidx_lift y r1
  let r2 := r1.comp qy
  obtain ⟨jg, gv0, hgv0⟩ := hy_single_germ gp
  let jt := r2.stage.joint jg
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_left r2.stage jg)
  let qg := Reidx.grow (ShelfModel.Stage.le_joint_right r2.stage jg)
  let rt := r2.comp q2
  let qq := (qx.comp qy).comp q2
  have hi : pay rt.stage (fun k => xv (qy (q2 k))) = payload x :=
    (pay_reidx (qy.comp q2) xv).trans hxv
  have hj : pay rt.stage (fun k => yv (q2 k)) = payload y :=
    (pay_reidx q2 yv).trans hyv
  have hg : germ jt (fun k => gv0 (qg k)) = gp :=
    (germ_reidx qg gv0).trans hgv0
  have hc := op_coeff_eval A x y gp (r := rt) (op_reidx_pay (r := r) ha qq) hi hj hg
  let cfn (k : ShelfModel.Sample) := (a (qq k) (xv (qy (q2 k))) (yv (q2 k))).coeff (gv0 (qg k))
  have hval : ∀ᶠ k in base jt, cfn k = 0 ∨ cfn k = 1 := by
    refine Filter.Eventually.of_forall fun k => ?_
    unfold cfn
    rcases h (qq k) (xv (qy (q2 k))) (yv (q2 k)) with e|e
    · rw [e]; exact Or.inl rfl
    rw [e]
    change (Finsupp.single (1 : G) (1 : K)) _ = 0 ∨ (Finsupp.single (1 : G) (1 : K)) _ = 1
    rw [Finsupp.single_apply]
    split <;> simp
  have hsplit : (∀ᶠ k in base jt, cfn k = 0) ∨ (∀ᶠ k in base jt, cfn k = 1) :=
    Ultrafilter.union_mem_iff.mp
      (show {k | cfn k = 0} ∪ {k | cfn k = 1} ∈ ShelfModel.uf.map (ShelfModel.trim jt) from hval)
  rcases hsplit with h0|h1
  · left; rw [hc, hy_zero_eq, ← germ_const jt (0 : K)]; exact germ_eq.mpr h0
  · right; rw [hc, hy_one_eq, ← germ_const jt (1 : K)]; exact germ_eq.mpr h1

abbrev Pred (S : Obj.{0}) (r : Reidx (obj_single_tok S).choose) :=
  ∀ k, idx (S := S) r k → Prop

variable {fv : ∀ k, Fintype (idx (S := S) r k)} {dv : ∀ k, DecidableEq (idx (S := S) r k)}

def diagonalOp (S : Obj.{0}) (K G : Type) [Field K] [Group G] [HIdx S]
    {r : Reidx (obj_single_tok S).choose} (dv : ∀ k, DecidableEq (idx (S := S) r k))
    (f : Pred S r) : Op S K G :=
  realize (S := S) (r := r) (fun k => letI := dv k; mark (MonoidAlgebra K G) (f k))

theorem diag_pay (f : Pred S r) :
    pay r.stage (fun k => letI := dv k; mark (MonoidAlgebra K G) (f k)) =
      payload (diagonalOp S K G dv f) :=
  (OpExt.payload_fromPayload ..).symm

theorem diag_ok (f : Pred S r) :
    Op.Pure (diagonalOp S K G dv f) ∧ Binary (diagonalOp S K G dv f) := by
  refine elementary (r := r) (diag_pay f) fun k x y => ?_
  let := dv k
  simp only [mark, Matrix.diagonal_apply]
  split_ifs <;> simp

set_option maxHeartbeats 1200000 in
theorem coord {A : Op S K G} {av : Mat (S := S) r K G}
    (hf : pay r.stage fv = payload hS.idxFin)
    (hd : pay r.stage dv = payload hS.idxDec)
    (ha : pay r.stage av = payload A) :
    (∃ f : Pred S r, (diagonalOp S K G dv f).rank = A.rank ∧
      (A * diagonalOp S K G dv f).rank = A.rank) ∧
    (∃ f : Pred S r, (diagonalOp S K G dv f).rank = A.rank ∧
      (diagonalOp S K G dv f * A).rank = A.rank) := by
  have hcol (k) := @mask_cols K _ _ (fv k) (dv k) ((av k).map (fun c => c.coeff 1))
  have hrow (k) := @mask_rows K _ _ (fv k) (dv k) ((av k).map (fun c => c.coeff 1))
  constructor
  · choose f h using hcol
    refine ⟨f, ?_, ?_⟩
    · unfold Op.rank
      rw [rawRank_eq_of_pay _ (r := r) hf (diag_pay f), rawRank_eq_of_pay A (r := r) hf ha]
      congr 3
      apply germ_eq.mpr
      refine Filter.Eventually.of_forall fun k => ?_
      let := fv k
      let := dv k
      exact (mark_rank (f k)).trans (h k).1
    · unfold Op.rank
      rw [rawRank_eq_of_pay _ (r := r) hf (op_mul_pay (r := r) hf hd ha (diag_pay f)),
        rawRank_eq_of_pay A (r := r) hf ha]
      congr 3
      apply germ_eq.mpr
      refine Filter.Eventually.of_forall fun k => ?_
      let := fv k
      let := dv k
      exact (congrArg Matrix.rank (right_mark (av k) (f k))).trans (h k).2
  · choose f h using hrow
    refine ⟨f, ?_, ?_⟩
    · unfold Op.rank
      rw [rawRank_eq_of_pay _ (r := r) hf (diag_pay f), rawRank_eq_of_pay A (r := r) hf ha]
      congr 3
      apply germ_eq.mpr
      refine Filter.Eventually.of_forall fun k => ?_
      let := fv k
      let := dv k
      exact (mark_rank (f k)).trans (h k).1
    · unfold Op.rank
      rw [rawRank_eq_of_pay _ (r := r) hf (op_mul_pay (r := r) hf hd (diag_pay f) ha),
        rawRank_eq_of_pay A (r := r) hf ha]
      congr 3
      apply germ_eq.mpr
      refine Filter.Eventually.of_forall fun k => ?_
      let := fv k
      let := dv k
      exact (congrArg Matrix.rank (left_mark (av k) (f k))).trans (h k).2

def permOp (S : Obj.{0}) (K G : Type) [Field K] [Group G] [HIdx S]
    {r : Reidx (obj_single_tok S).choose} (dv : ∀ k, DecidableEq (idx (S := S) r k))
    (e : ∀ k, Equiv.Perm (idx (S := S) r k)) : Op S K G :=
  realize (S := S) (r := r) (fun k => letI := dv k; perm (MonoidAlgebra K G) (e k))

theorem perm_pay (e : ∀ k, Equiv.Perm (idx (S := S) r k)) :
    pay r.stage (fun k => letI := dv k; perm (MonoidAlgebra K G) (e k)) =
      payload (permOp S K G dv e) :=
  (OpExt.payload_fromPayload ..).symm

theorem perm_ok (e : ∀ k, Equiv.Perm (idx (S := S) r k)) :
    Op.Pure (permOp S K G dv e) ∧ Binary (permOp S K G dv e) := by
  refine elementary (r := r) (perm_pay e) fun k x y => ?_
  simp only [perm, Matrix.of_apply]
  split <;> simp

variable (hf : pay r.stage fv = payload hS.idxFin)
  (hd : pay r.stage dv = payload hS.idxDec)
include hf hd

theorem diag_idem (f : Pred S r) :
    diagonalOp S K G dv f * diagonalOp S K G dv f = diagonalOp S K G dv f := by
  refine op_eq_of_pay (r := r) (op_mul_pay (r := r) hf hd (diag_pay f) (diag_pay f))
    (diag_pay f) (Filter.Eventually.of_forall fun k => ?_)
  let := fv k
  let := dv k
  simp [mark_mul]

theorem diag_disj {f g : Pred S r} (h : ∀ k i, f k i → ¬g k i) :
    diagonalOp S K G dv f * diagonalOp S K G dv g = 0 := by
  refine op_eq_of_pay (r := r) (op_mul_pay (r := r) hf hd (diag_pay f) (diag_pay g))
    (op_zero_pay r) (Filter.Eventually.of_forall fun k => ?_)
  let := fv k
  let := dv k
  exact mark_disjoint (h k)

omit hf hd in
theorem diag_add {f g : Pred S r} (h : ∀ k i, f k i → ¬g k i) :
    diagonalOp S K G dv f + diagonalOp S K G dv g =
      diagonalOp S K G dv (fun k i => f k i ∨ g k i) := by
  refine op_eq_of_pay (r := r) (op_add_pay (r := r) (diag_pay f) (diag_pay g))
    (diag_pay _) (Filter.Eventually.of_forall fun k => ?_)
  let := dv k
  exact mark_add (h k)

omit hf in
theorem diag_compl (f : Pred S r) :
    diagonalOp S K G dv f + diagonalOp S K G dv (fun k i => ¬f k i) = 1 := by
  refine op_eq_of_pay (r := r) (op_add_pay (r := r) (diag_pay f) (diag_pay _))
    (op_one_pay (r := r) hd) (Filter.Eventually.of_forall fun k => ?_)
  let := dv k
  exact mark_compl (f k)

theorem diag_perm (f : Pred S r) (e : ∀ k, Equiv.Perm (idx (S := S) r k)) :
    permOp S K G dv e * diagonalOp S K G dv f * permOp S K G dv (fun k => (e k).symm) =
      diagonalOp S K G dv (fun k => f k ∘ e k) := by
  refine op_eq_of_pay (r := r) (op_mul_pay (r := r) hf hd
    (op_mul_pay (r := r) hf hd (perm_pay e) (diag_pay f)) (perm_pay _))
    (diag_pay _) (Filter.Eventually.of_forall fun k => ?_)
  let := fv k
  let := dv k
  exact perm_mark (f k) (e k)

omit hf hd in
theorem smaller (f : Pred S r) (fv : ∀ k, Fintype (idx (S := S) r k)) :
    ∃ (a : Pred S r) (e : ∀ k, Equiv.Perm (idx (S := S) r k)),
      (diagonalOp S K G dv a = diagonalOp S K G dv f ∨
       diagonalOp S K G dv a = diagonalOp S K G dv (fun k i => ¬f k i)) ∧
      ∀ k i, a k i → ¬a k (e k i) := by
  choose a e ha he using fun k => @disj_perm' _ (fv k) (f k)
  refine ⟨a,e,?_,he⟩
  have hor : (∀ᶠ k in base r.stage, a k = f k) ∨
      (∀ᶠ k in base r.stage, a k = fun i => ¬f k i) :=
    Ultrafilter.union_mem_iff.mp
      (show {k | a k = f k} ∪ {k | a k = fun i => ¬f k i} ∈
        ShelfModel.uf.map (ShelfModel.trim r.stage) from Filter.Eventually.of_forall ha)
  rcases hor with h|h
  · left
    exact op_eq_of_pay (r := r) (diag_pay a) (diag_pay f)
      (h.mono fun k hk => by rw [hk])
  · right
    exact op_eq_of_pay (r := r) (diag_pay a) (diag_pay _)
      (h.mono fun k hk => by rw [hk])

end Aligned

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj

/-! ## Rank on invariant cuts

For a mask A and a fixed invariant cut X, consider the discrepancy

  vol(V) · len(A X) − len(X) · len(A V).

Orthogonal masks give additive discrepancies. Replacing a mask by its
complement changes the sign, and conjugation by a permutation preserves
both lengths. At each finite stage the smaller of a mask and its complement
admits a disjoint permuted copy. The ultrafilter chooses which side was used.
The union doubles the absolute discrepancy while it remains bounded by
vol(V) · len(X). Taking the supremum forces every discrepancy to vanish.

The two coordinate masks now give opposite inequalities. The column mask
bounds the image of X from below and the row mask bounds the intersection
of X with the full range from above. Invariance gives the inclusion between
these cuts. The zero volume case is handled before cancellation. -/

section Spectator

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

def Invariant (X : V.Cut) : Prop :=
  ∀ ⦃T : D.R⦄, Op.Rat D.n T → Op.Pure T → (P.vert T).Stable X

def Ranked : Prop :=
  ∀ ⦃T : D.R⦄, Op.Pure T → Op.Rat D.n T → len (P.vert T).range = V.vol * T.rank

variable {P} {X : V.Cut}

theorem simpleRat {T : D.R} (ht : Op.Pure T ∧ Binary T) : Op.Rat D.n T :=
  Good.rat (Binary.good ht.2 (Pure.supp ht.1))

theorem vert_mul {A B : D.R} (ha : Op.Rat D.n A) (hb : Op.Rat D.n B) :
    P.vert (A*B) = P.vert A * P.vert B :=
  baction_vert_mul P ha hb

theorem additive (hx : Invariant P X) {A B : D.R}
    (ha : Op.Pure A ∧ Binary A) (hb : Op.Pure B ∧ Binary B)
    (hs : A*A = A) (hz : A*B = 0) (hz' : B*A = 0) :
    len ((P.vert (A+B)).map X) = len ((P.vert A).map X) + len ((P.vert B).map X) := by
  have ra := simpleRat (D := D) ha
  have rb := simpleRat (D := D) hb
  have add : P.vert (A+B) = P.vert A + P.vert B :=
    P.act_add (script_rat_lift _ ra) (script_rat_lift _ rb)
  have h0 : P.vert 0 = 0 := baction_act_zero P
  rw [add]
  apply Hom.len_add_map
  · rw [← vert_mul ra ra, hs]
  · rw [← vert_mul ra rb, hz, h0]
  · rw [← vert_mul rb ra, hz', h0]
  · exact hx ra ha.1

theorem reduce (hx : Invariant P X) {A B E : D.R}
    (ha : Op.Pure A ∧ Binary A) (hb : Op.Pure B ∧ Binary B)
    (he : Op.Pure E ∧ Binary E) :
    len ((P.vert (B*A*E)).map X) ≤ len ((P.vert A).map X) := by
  have ra := simpleRat (D := D) ha
  have rb := simpleRat (D := D) hb
  have re := simpleRat (D := D) he
  rw [vert_mul (OpExt.Rat.mul rb ra) re, vert_mul rb ra, Hom.mul_map, Hom.mul_map]
  exact (Hom.len_map_le ..).trans (len_mono (Hom.map_mono _ (hx re he.1)))

variable {r : Reidx (obj_single_tok D.S).choose}
  {fv : ∀ k, Fintype (idx (S := D.S) r k)} {dv : ∀ k, DecidableEq (idx (S := D.S) r k)}
  (hf : pay r.stage fv = payload (HIdx.idxFin (I := D.S)))
  (hd : pay r.stage dv = payload (HIdx.idxDec (I := D.S)))
include hf hd

set_option maxHeartbeats 1200000 in
theorem mask_length (hx : Invariant P X) (hr : Ranked P) (f : Pred D.S r) :
    len ((P.vert (diagonalOp D.S D.K Gate dv f)).map X) =
      len X * (diagonalOp D.S D.K Gate dv f).rank := by
  let M := fun a : Pred D.S r => diagonalOp D.S D.K Gate dv a
  let d := fun A : D.R => V.vol * len ((P.vert A).map X) - len X * len ((P.vert A).map ⊤)
  have ok (a : Pred D.S r) : Op.Pure (M a) ∧ Binary (M a) := diag_ok a
  have ht : Invariant P ⊤ := fun _ _ _ => le_top
  have add (a b : Pred D.S r) (h : ∀ k i, a k i → ¬b k i) :
      d (M a + M b) = d (M a) + d (M b) := by
    have hs : M a * M a = M a := diag_idem hf hd a
    have hz : M a * M b = 0 := diag_disj hf hd h
    have hz' : M b * M a = 0 := diag_disj hf hd (fun k i hi hi' => h k i hi' hi)
    unfold d
    rw [additive hx (ok a) (ok b) hs hz hz', additive ht (ok a) (ok b) hs hz hz']
    ring
  have dbl (a : Pred D.S r) : ∃ z, |d (M z)| = |d (M a)| * 2 := by
    obtain ⟨b,e,ha,hb⟩ := smaller (K := D.K) (G := Gate) (dv := dv) a fv
    let c : Pred D.S r := fun k => b k ∘ e k
    have comp : |d (M b)| = |d (M a)| := by
      rcases ha with ha | ha
      · exact congrArg (fun z => |d z|) ha
      have hi : d 1 = 0 := by
        have h1 : P.vert 1 = 1 := P.act_one
        unfold d
        rw [h1, Hom.one_map, Hom.one_map, len_top, mul_comm, sub_self]
      have hj : d (M a) + d (M b) = 0 := by
        change M b = M (fun k i => ¬a k i) at ha
        rw [ha, ← add _ _ (fun k i h hn => hn h)]
        exact (congrArg d (diag_compl hd a)).trans hi
      rw [show d (M b) = - d (M a) by linarith only [hj], abs_neg]
    have same (Y : V.Cut) (hy : Invariant P Y) :
        len ((P.vert (M c)).map Y) = len ((P.vert (M b)).map Y) := by
      let u := permOp D.S D.K Gate dv e
      let v := permOp D.S D.K Gate dv (fun k => (e k).symm)
      have hu : Op.Pure u ∧ Binary u := perm_ok e
      have hv : Op.Pure v ∧ Binary v := perm_ok _
      have he : u * M b * v = M c := diag_perm hf hd b e
      have he' : v * M c * u = M b := by
        have h := diag_perm (K := D.K) (G := Gate) hf hd c (fun k => (e k).symm)
        have h' : (fun k => c k ∘ (e k).symm) = b := by
          funext k i
          simp [c]
        rw [h'] at h
        exact h
      apply le_antisymm
      · rw [← he]; exact reduce hy (ok b) hu hv
      · rw [← he']; exact reduce hy (ok c) hv hu
    have dc : d (M c) = d (M b) := by
      unfold d
      rw [same X hx, same ⊤ ht]
    refine ⟨fun k i => b k i ∨ c k i, ?_⟩
    have hbc : ∀ k i, b k i → ¬c k i := hb
    have hab : M b + M c = M (fun k i => b k i ∨ c k i) := diag_add hbc
    rw [← hab, add _ _ hbc, dc, ← mul_two, abs_mul, comp, abs_of_pos (by norm_num : (0:ℝ)<2)]
  let δ := fun a : Pred D.S r => |d (M a)|
  have bd : BddAbove (Set.range δ) := by
    refine ⟨V.vol * len X, ?_⟩
    rintro _ ⟨a,rfl⟩
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (mul_nonneg X.len_nonneg (Cut.len_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (Hom.len_map_le ..) V.vol_nonneg)
    · rw [mul_comm V.vol (len X)]
      exact (sub_le_self _ (mul_nonneg V.vol_nonneg (Cut.len_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (Cut.len_le_vol _) X.len_nonneg)
  have hhalf : iSup δ ≤ iSup δ / 2 := by
    refine ciSup_le fun a => ?_
    obtain ⟨z, hz : δ z = δ a * 2⟩ := dbl a
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← hz]
    exact le_ciSup bd z
  have hzero : d (M f) = 0 :=
    abs_nonpos_iff.mp ((le_ciSup bd f).trans (by linarith only [hhalf]))
  by_cases hv : V.vol = 0
  · have hz (Y : V.Cut) : len Y = 0 := le_antisymm (Y.len_le_vol.trans_eq hv) Y.len_nonneg
    rw [hz, hz X, zero_mul]
  change len ((P.vert (M f)).map X) = len X * (M f).rank
  apply mul_left_cancel₀ hv
  unfold d at hzero
  rw [Hom.map_top, hr (ok f).1 (simpleRat (D := D) (ok f))] at hzero
  rw [sub_eq_zero.mp hzero, mul_left_comm]

omit hf hd in
set_option maxHeartbeats 1200000 in
theorem invariant_rank (hx : Invariant P X) (hr : Ranked P) {T : D.R}
    (ht : Op.Rat D.n T) (hp : Op.Pure T) :
    len ((P.vert T).map X) = len X * T.rank ∧
    len (X ⊓ (P.vert T).range) = len X * T.rank := by
  obtain ⟨r₀,av,ha⟩ := op_exists_pay T
  obtain ⟨q,fv,hf⟩ := fint_reidx_lift r₀
  obtain ⟨q',dv,hd⟩ := deceq_reidx_lift (r₀.comp q)
  let r := (r₀.comp q).comp q'
  have hf' : pay r.stage (fun k => fv (q' k)) = payload (HIdx.idxFin (I := D.S)) :=
    (pay_reidx q' fv).trans hf
  have hv := coord (r := r) hf' hd (op_reidx_pay ha (q.comp q'))
  let M := fun f : Pred D.S r => diagonalOp D.S D.K Gate dv f
  have ok (f : Pred D.S r) : Op.Pure (M f) ∧ Binary (M f) := diag_ok f
  have lenM (f : Pred D.S r) : len ((P.vert (M f)).map X) = len X * (M f).rank :=
    mask_length (r := r) hf' hd hx hr f
  have lo : len X * T.rank ≤ len ((P.vert T).map X) := by
    obtain ⟨f,hf,hf'⟩ := hv.1
    have hm := simpleRat (D := D) (ok f)
    have inj : len ((P.vert T).map (P.vert (M f)).range) = len (P.vert (M f)).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← vert_mul ht hm, Hom.map_top, Hom.map_top,
        hr (Pure.mul hp (ok f).1) (OpExt.Rat.mul ht hm), hr (ok f).1 hm]
      exact congrArg (V.vol * ·) (hf'.trans hf.symm)
    change (M f).rank = T.rank at hf
    rw [← hf, ← lenM f, ← Hom.len_map_eq_of_le inj ((P.vert (M f)).map_le_range X)]
    exact len_mono (Hom.map_mono _ (hx hm (ok f).1))
  have hi : len (X ⊓ (P.vert T).range) ≤ len X * T.rank := by
    obtain ⟨f,hf,hf'⟩ := hv.2
    have hm := simpleRat (D := D) (ok f)
    have inj : len ((P.vert (M f)).map (P.vert T).range) = len (P.vert T).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← vert_mul hm ht, Hom.map_top, Hom.map_top,
        hr (Pure.mul (ok f).1 hp) (OpExt.Rat.mul hm ht), hr hp ht]
      exact congrArg (V.vol * ·) hf'
    change (M f).rank = T.rank at hf
    rw [← Hom.len_map_eq_of_le inj inf_le_right, ← hf, ← lenM f]
    exact len_mono (Hom.map_mono _ inf_le_left)
  have mid := len_mono (le_inf (hx ht hp) ((P.vert T).map_le_range X))
  exact ⟨le_antisymm (mid.trans hi) lo, le_antisymm hi (lo.trans mid)⟩

end Spectator

open Conjectures.Bsd.FsRebuildFixed.ChargedSlot
open Conjectures.Bsd.FsRebuildFixed.BinRename
open Conjectures.Bsd.FsRebuildFixed.BinPatch
open Conjectures.Bsd.FsRebuildFixed.OpRename

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} {b : BinFull S}
  {e : Gate →* Gate} (h : b.Respects e)

theorem stable_lo (s : S.menu) {T : D.Bop} (ht : scriptBopRat D T) (hp : ∀ i, Op.Pure (T i))
    (h : b.Respects e) : ((S.slot s).act T).Stable (b.vLo s) := by
  have g := BinFull.Respects.stable_vLo s ht h
  rwa [scriptRename_pure D e hp] at g

theorem stable_hi (s : S.menu) {T : D.Bop} (ht : scriptBopRat D T) (hp : ∀ i, Op.Pure (T i))
    (h : b.Respects e) : ((S.slot s).act T).Stable (b.vHi s) := by
  have g := BinFull.Respects.stable_vHi s ht h
  rwa [scriptRename_pure D e hp] at g

/-! ## The interval action

A pure operator is fixed by renaming. Its action on the quotient is therefore
the interval map between the two invariant cuts. The upper image is the
intersection with the range, by the two equal lengths in invariant_rank.
Subtracting the corresponding lower length gives the quotient rank. -/

include h in
theorem slotLaws (full : AllSlotsFull S) : BinFull.SlotLaws h where
  rank_vert s {T} hp hr := by
    let P := (S.slot s).toBAction
    have hl : Invariant P (b.vLo s) :=
      fun {_} ht hk => stable_lo s (script_rat_lift D ht) (fun _ => hk) h
    have hh : Invariant P (b.vHi s) :=
      fun {_} ht hk => stable_hi s (script_rat_lift D ht) (fun _ => hk) h
    have rank : Ranked P := fun {_} => (full s).rank_vert
    have hhi := invariant_rank hh rank hr hp
    have hlo := invariant_rank hl rank hr hp
    have he : (P.vert T).map (b.vHi s) = b.vHi s ⊓ (P.vert T).range :=
      eq_of_len_eq (le_inf (hh hr hp) (Hom.map_le_range _ _)) (hhi.1.trans hhi.2.symm)
    have hint : (h.action s).vert T =
        (P.vert T).intervalMap (b.vLo s) (b.vHi s) (b.vLo s) (b.vHi s) (hl hr hp) (hh hr hp) := by
      change homPatch _ _ _ _ ((S.slot s).act (scriptRename D e (scriptLift D T))) = _
      rw [scriptRename_pure D e (T := scriptLift D T) (fun _ => hp)]
      exact homPatch_eq _ _
    rw [hint]
    erw [Hom.len_interval_range, gap, hhi.1, he, inf_comm _ (b.vLo s), ← inf_assoc,
      inf_eq_left.mpr (b.vLe s), hlo.2, BinFull.spanObj, Cut.vol_interval, gap,
      inf_eq_right.mpr (b.vLe s), sub_mul]

end Conjectures.Bsd.ArenaTopClean.RackRank

namespace Conjectures.Bsd.ArenaTopClean
open Conjectures.Bsd
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.ChargedSlot

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D}

theorem AllSlotsFull.branchMaps (h : AllSlotsFull S) (s : S.menu) :
    BinFull.BranchMaps (S.slot s) :=
  ⟨(h s).enf_maps, (h s).base_maps⟩

theorem AllSlotsFull.curtain (h : AllSlotsFull S) (s : S.menu) :
    ShowCurtain.PlateFullFixed D (S.slot s) :=
  ⟨(h s).rank_vert, (h s).integral, (h s).integral_pr, (h s).enf_maps, (h s).base_maps⟩

/-
The two adjustments use different witnesses of the flow isomorphism.
At each history entry their actions on the current lattice agree by
uniqueness. The empty history leaves the initial lattice unchanged.
-/
set_option maxHeartbeats 1200000 in
theorem curtain_adjust (B : S.tape.Hist) (s : S.menu) (u : FinPlace D.K)
    (L : ((S.slot s).loc u).Lat) :
    adjustFull S B s u L = ShowCurtain.scAdjust S.toSquareFull S.view B s u L := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    have he (M : ((S.slot s).loc u).Lat) :
        boardShift (S.slot s).toBoard u m.d M =
          ShowCurtain.boardShift (S.slot s).toBoard u m.d M :=
      ChargeCore.boardShift_eq_of_iso _ _ _ _ ((ShowCurtain.boardFlow _ u).iso m.d) rfl rfl
    rw [ShowCurtain.scAdjust_cons, ← ih, ← he]
    rfl

set_option maxHeartbeats 1200000 in
theorem pass_ev (b : BinFull S) (h : AllSlotsFull S) (s : S.menu) (w : ℝ) :
    Ready.PassEv S b.H s w := by
  have core : ShowCurtain.CoreFixed S.toSquareFull S.Good S.view :=
    ⟨S.tie.adm, S.tie.bot, S.tie.top, S.tie.grade, S.tie.show_grade, S.tie.split,
      S.tie.len_branch, S.tie.cal_branch⟩
  have rd : ShowCurtain.ScReady S.toSquareFull S.Good S.view b.H :=
    ⟨⟨core, b.valid.active, fun m hm => (b.valid.fine m hm).good⟩,
      fun m hm => (b.valid.fine m hm).small,
      fun m hm => fine_ev_sat (b.valid.fine m hm)⟩
  intro u x hx hx'
  rw [basesWithFull, curtain_adjust]
  exact ShowCurtain.scReady_pass_ev h.curtain rd s u w hx hx'

end Conjectures.Bsd.ArenaTopClean

namespace Conjectures.Bsd.ArenaTopClean.RackProbe

open Classical Filter
open Conjectures.Bsd
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.FsRebuildFixed.ChargedSlot
open Conjectures.Bsd.FsRebuildFixed.BinRename
open Conjectures.Bsd.FsRebuildFixed.BinPatch
open Conjectures.Bsd.ArenaTopClean.RackRank

variable {D : Script}

/-! ## Local rates and calibration

Fix a finite place and vary only its lattice by a shift of size −d. The
degree on a stable cut is affine in d with slope equal to the local weight
times the response. For a compatible map, the same fee bound holds after
every shift because its local representative intertwines the two flows.
The grading inequality holds for all real d, so the two slopes coincide.

Using the identity map gives additivity on disjoint joins. Using a zero
target cut gives the kernel formula, and an injective map then preserves
the rate. The goodness field keeps every degree in these comparisons finite.
-/

section Rates

variable {W : WC (scriptWt D)} [W.Sound] {s t : Stamp}
  {P : Plate D W s} {Q : Plate D W t}

def rateAt (P : Plate D W s) (u : FinPlace D.K) (X : P.obj.Cut) : ℝ :=
  (boardFlow P.toBoard u).response (P.red u X)

structure Regular (P : Plate D W s) (X : P.obj.Cut) : Prop where
  good : (P.can 0).Good X
  stable : P.Stable X
  rate (u) : rateAt P u X = s.rate * len X

theorem Regular.cal {X : P.obj.Cut} (h : Regular P X) : P.Cal X :=
  ⟨h.stable, fun u => ⟨boardFlow P.toBoard u, fun _ => rfl, h.rate u⟩⟩

theorem regular_of_cal [TapeTheoryFull] {X : P.obj.Cut} (hg : (P.can 0).Good X) (hc : P.Cal X) :
    Regular P X := by
  refine ⟨hg, hc.stable, fun u => ?_⟩
  exact (flow_idx_shift_one _ (board_stable_red P.toBoard u hc.stable) (P.enf u)).symm.trans
    (Core.cal_idx P.toBoard hc u (P.enf u))

theorem regular_bot (P : Plate D W s) : Regular P ⊥ := by
  refine ⟨(P.can 0).good_bot, fun _ _ => Hom.Stable.bot, fun u => ?_⟩
  have he : P.red u ⊥ = ⊥ := (P.can 0).red_bot u
  rw [rateAt, Tower.Flow.response, he, Tower.Sub.idx_bot, Cut.len_bot, mul_zero]

def moved (P : Plate D W s) (u : FinPlace D.K) (d : ℝ) : P.Bases :=
  fun v => if v = u then (boardFlow P.toBoard v).shift (-d) (P.enf v) else P.enf v

theorem moved_fin (P : Plate D W s) (u : FinPlace D.K) (d : ℝ) :
    ∀ᶠ v in cofinite, moved P u d v = (P.sep 0).base v :=
  (eventually_cofinite_ne u).mono fun _ h => ite_eq_right h

abbrev tilt (P : Plate D W s) (u : FinPlace D.K) (d : ℝ) : W.Bundle :=
  (P.sep 0).modify (moved P u d) (moved_fin P u d)

theorem deg_tilt (P : Plate D W s) (u : FinPlace D.K) (d : ℝ) {X : P.obj.Cut} (h : P.Stable X) :
    (tilt P u d).deg X = (P.sep 0).deg X + ↑(scriptWt D u * (rateAt P u X * d)) := by
  have e := WC.Bundle.deg_modify_sum_vc01 (P.sep 0) (moved P u d) (moved_fin P u d)
    {u} (fun v hv => ite_eq_right (mt Finset.mem_singleton.mpr hv)) X
  refine e.trans ?_
  rw [Finset.sum_singleton]
  have eq : moved P u d u = (boardFlow P.toBoard u).shift (-d) (P.enf u) := ite_eq_left rfl
  rw [eq]
  have hidx : (P.red u X).idx ((boardFlow P.toBoard u).shift (-d) (P.enf u)) (P.enf u) =
      rateAt P u X * d := by
    rw [Tower.Sub.idx_comm, FsFlow.flow_idx_shift _ (board_stable_red P.toBoard u h),
      mul_neg, neg_neg]
    rfl
  exact congrArg ((P.sep 0).deg X + ·) (congrArg (fun a : ℝ => (↑(scriptWt D u * a) : WithBot ℝ)) hidx)

structure Compatible (P : Plate D W s) (Q : Plate D W t) (f : Hom P.obj Q.obj) : Prop where
  inter (q d) : f.comp (P.vert (scriptPow D q d)) = (Q.vert (scriptPow D q d)).comp f
  rat : (P.can 0).Rational (Q.can 0) f
  spec (u) : ∃ g, (P.sep 0).Spec (Q.sep 0) f u g

namespace Compatible

variable {f : Hom P.obj Q.obj} (h : Compatible P Q f)
include h

theorem map {X : P.obj.Cut} (hx : P.Stable X) : Q.Stable (f.map X) :=
  fun q d => (hx q d).map (h.inter q d).symm

theorem comap {Y : Q.obj.Cut} (hy : Q.Stable Y) : P.Stable (f.comap Y) :=
  fun q d => (hy q d).comap (h.inter q d).symm

theorem fee (u : FinPlace D.K) (d : ℝ) {k : ℝ} (hf : (P.sep 0).Fee (Q.sep 0) f k) :
    (tilt P u d).Fee (tilt Q u d) f k := by
  refine (WC.Bundle.fee_modify_iff _ _ _ _ ?_).mpr hf
  intro v
  by_cases hv : v = u
  · subst v
    obtain ⟨g,hg⟩ := h.spec u
    refine Or.inr ⟨g,hg,?_⟩
    have syn : (P.can 0).Sync (Q.can 0) f u g := hg.sync
    have comm : g.comp (P.power u d) = (Q.power u d).comp g := by
      apply (syn.comp (board_sync_power P.toBoard u 0 0 d)).unique
      erw [h.inter]
      exact (board_sync_power Q.toBoard u 0 0 d).comp syn
    simp only [moved, ite_true]
    intro x hx
    change P.power u (- -d) x ∈ P.enf u at hx
    change Q.power u (- -d) (g x) ∈ Q.enf u
    rw [neg_neg] at hx ⊢
    exact (DFunLike.congr_fun comm x) ▸ hg.sends hx
  · exact Or.inl ⟨ite_eq_right hv, ite_eq_right hv⟩

set_option maxHeartbeats 1600000 in
theorem grade (u : FinPlace D.K) {X : P.obj.Cut} {Y : Q.obj.Cut}
    (hX : P.Stable X) (hY : Q.Stable Y)
    (hx : (P.can 0).Good X) (hy : (Q.can 0).Good Y) :
    rateAt P u X + rateAt Q u Y =
      rateAt P u (X ⊓ f.comap Y) + rateAt Q u (f.map X ⊔ Y) := by
  have hr : (P.sep 0).Rational (Q.sep 0) f :=
    (WC.Bundle.rational_modify_iff (P.can 0) (Q.can 0)).mpr h.rat
  have x := (plate_good_sep P 0).mpr hx
  have y := (plate_good_sep Q 0).mpr hy
  obtain ⟨a,b⟩ := hr.grade x y
  obtain ⟨k,hf⟩ := hr
  have st : P.Stable (X ⊓ f.comap Y) := fun q d => (hX q d).inf (h.comap hY q d)
  have st' : Q.Stable (f.map X ⊔ Y) := fun q d => (h.map hX q d).sup (hY q d)
  apply mul_left_cancel₀ (script_wt_pos D u).ne'
  have coeff {a b c : ℝ} (hc : ∀ d, d * (a-b) ≤ c) : a = b := by
    by_contra hab
    obtain ⟨z,hz⟩ := exists_gt c
    exact hz.not_ge (by simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hab)] using hc (z/(a-b)))
  apply coeff (c := ((P.sep 0).price (X ⊓ f.comap Y) + (Q.sep 0).price (f.map X ⊔ Y) + k) -
    ((P.sep 0).price X + (Q.sep 0).price Y))
  intro d
  have z := (h.fee u d hf).grade X Y
  erw [deg_tilt _ _ _ hX, deg_tilt _ _ _ hY, deg_tilt _ _ _ st, deg_tilt _ _ _ st',
    x.price, y.price, a.price, b.price] at z
  simp only [← WithBot.coe_add, WithBot.coe_le_coe] at z
  linarith! only [z]

end Compatible

theorem self_compatible (P : Plate D W s) : Compatible P P P.obj.id :=
  ⟨fun _ _ => rfl, plate_rational_id P 0 0, fun u => ⟨_, (P.sep 0).spec_id u⟩⟩

theorem regular_sup {X Y : P.obj.Cut} (hx : Regular P X) (hy : Regular P Y)
    (h : X ⊓ Y = ⊥) : Regular P (X ⊔ Y) := by
  refine ⟨hx.good.sup hy.good, fun q d => (hx.stable q d).sup (hy.stable q d), fun u => ?_⟩
  have e := (self_compatible P).grade u hx.stable hy.stable hx.good hy.good
  have l := P.obj.id.len_grade X Y
  rw [Hom.id_map, Hom.id_comap, h, hx.rate, hy.rate, (regular_bot P).rate, Cut.len_bot,
    mul_zero, zero_add] at e
  rw [Hom.id_map, Hom.id_comap, h, Cut.len_bot, zero_add] at l
  rw [← e, l, mul_add]

theorem regular_inj {f : Hom P.obj P.obj} {X : P.obj.Cut} (hf : Compatible P P f)
    (hi : Function.Injective f) (hx : Regular P X) : Regular P (f.map X) := by
  refine ⟨hf.rat.map hx.good, hf.map hx.stable, fun u => ?_⟩
  have h := hf.grade u hx.stable (regular_bot P).stable hx.good (regular_bot P).good
  rw [Hom.comap_bot, Hom.ker_eq_bot.mpr hi, inf_bot_eq, sup_bot_eq, hx.rate,
    (regular_bot P).rate, add_comm _ (s.rate * len (⊥ : P.obj.Cut))] at h
  rw [Hom.len_map_of_injective hi]
  exact (add_left_cancel h).symm

theorem regular_kernel {f : Hom P.obj Q.obj} {X : P.obj.Cut}
    (hf : Compatible P Q f) (hr : t.rate = s.rate)
    (hx : Regular P X) (hy : Regular Q (f.map X)) : Regular P (X ⊓ f.ker) := by
  have y := regular_bot Q
  have hg := (hf.rat.grade hx.good y.good).1
  have hs : P.Stable (X ⊓ f.comap ⊥) := fun q d => (hx.stable q d).inf (hf.comap y.stable q d)
  erw [Hom.comap_bot] at hg hs
  refine ⟨hg, hs, fun u => ?_⟩
  have h := hf.grade u hx.stable y.stable hx.good y.good
  have l := f.len_grade X ⊥
  rw [Hom.comap_bot, sup_bot_eq, hx.rate, hy.rate, y.rate, hr, ← mul_add] at h
  rw [Hom.comap_bot, sup_bot_eq] at l
  rw [← l, mul_add] at h
  exact (add_right_cancel h).symm

end Rates

/-! ## Length of a probe

The probe is the image under A of a sum of orthogonal blocks. Applying B
recovers the preimage. On an invariant cut, each block sees just its own
suffix. A requested suffix is a kernel, so its retained fraction follows
from the length of the restriction image. The invariant rank formula for
the block projection then supplies the weight in the sum. -/

section Web

variable (C : CabinetFull D) (s : C.menu) (p : FeeProbe D)

abbrev partOp (p : FeeProbe D) (i : Fin p.N) : D.R := opBlockExact p.block i

abbrev row (i : Fin p.N) : Hom (C.slot s).obj (C.slot s).obj :=
  (C.slot s).vert (partOp p i)

abbrev screen := C.web s p.block p.thinner

theorem row_rat (p : FeeProbe D) (i : Fin p.N) : Op.Rat D.n (partOp p i) :=
  rat_opBlockExact _ _

theorem row_pure (p : FeeProbe D) (i : Fin p.N) : Op.Pure (partOp p i) :=
  pure_opBlockExact _ _

theorem row_ortho : Ortho (row C s p) where
  sq i := by
    unfold row
    rw [← vert_mul (row_rat p i) (row_rat p i)]
    exact congrArg (C.slot s).vert (opBlockExact_idem _ _)
  mul {i j} hij := by
    unfold row
    rw [← vert_mul (row_rat p i) (row_rat p j), partOp, partOp, opBlockExact_mul, ite_eq_right hij]
    exact baction_act_zero (C.slot s).toBAction

theorem row_sum : ∑ i, row C s p i = 1 := by
  have aux (l : Finset (Fin p.N)) :
      (C.slot s).vert (∑ i ∈ l, partOp p i) = ∑ i ∈ l, row C s p i := by
    induction l using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact baction_act_zero (C.slot s).toBAction
    | @insert a l ha ih =>
      have r : Op.Rat D.n (∑ i ∈ l, partOp p i) := rat_sum _ fun i _ => row_rat p i
      have e : (C.slot s).vert (partOp p a + ∑ i ∈ l, partOp p i) =
          row C s p a + (C.slot s).vert (∑ i ∈ l, partOp p i) :=
        (C.slot s).act_add (script_rat_lift _ (row_rat p a)) (script_rat_lift _ r)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, e, ih]
  rw [← aux Finset.univ]
  unfold partOp
  rw [sum_opBlockExact]
  exact (C.slot s).act_one

theorem inv_suffix (v : Option Stamp) : Invariant (C.slot s).toBAction (C.suffix s v) := by
  intro T ht _
  unfold CabinetFull.suffix
  cases e : Fee.request C.menu s.val v with
  | none => exact le_top
  | some t =>
    change ((C.slot s).vert T).Stable (C.res s t).ker
    rw [← Hom.comap_bot]
    exact Hom.Stable.bot.comap (C.res_act (FeeProbeFixed.fee_request_spec e).2
      (script_rat_lift D ht)).symm

theorem row_screen (i : Fin p.N) :
    (row C s p i).map (screen C s p) = (row C s p i).map (C.suffix s (p.thinner i)) :=
  (row_ortho C s p).map_iSup_map (fun j => C.suffix s (p.thinner j)) i

theorem row_stable (i : Fin p.N) : (row C s p i).Stable (screen C s p) := by
  rw [Hom.Stable, row_screen]
  exact le_iSup (fun j => (row C s p j).map (C.suffix s (p.thinner j))) i

theorem mem_screen (x : (C.slot s).obj) :
    x ∈ screen C s p ↔ ∀ i, row C s p i x ∈ C.suffix s (p.thinner i) := by
  constructor
  · intro hx i
    have hl : (row C s p i).map (C.suffix s (p.thinner i)) ≤ C.suffix s (p.thinner i) :=
      inv_suffix C s _ (row_rat p i) (row_pure p i)
    rw [← row_screen] at hl
    exact Hom.map_le.mp hl hx
  · intro h
    rw [← Hom.one_apply x, ← row_sum C s p, Hom.sum_apply]
    apply (screen C s p).sg.sum_mem
    intro i _
    have hv : (row C s p i).map (C.suffix s (p.thinner i)) ≤ screen C s p := by
      rw [← row_screen]
      exact row_stable C s p i
    apply hv
    refine Hom.mem_map.mpr ⟨_, h i, ?_⟩
    rw [← Hom.mul_apply, (row_ortho C s p).sq]

theorem rat_A (p : FeeProbe D) : scriptBopRat D p.A := fun i => Good.rat (p.okA i).1
theorem rat_B (p : FeeProbe D) : scriptBopRat D p.B := fun i => Good.rat (p.okB i).1

theorem BA : Function.LeftInverse ((C.slot s).act p.B) ((C.slot s).act p.A) := by
  intro x
  have e : p.B * p.A = 1 := funext p.inv₁
  rw [← Hom.comp_apply, ← (C.slot s).act_mul (rat_B p) (rat_A p), e, (C.slot s).act_one]
  rfl

theorem AB : Function.LeftInverse ((C.slot s).act p.A) ((C.slot s).act p.B) := by
  intro x
  have e : p.A * p.B = 1 := funext p.inv₂
  rw [← Hom.comp_apply, ← (C.slot s).act_mul (rat_A p) (rat_B p), e, (C.slot s).act_one]
  rfl

theorem mem_probe (x : (C.slot s).obj) :
    x ∈ C.probe s p ↔ ∀ i, row C s p i ((C.slot s).act p.B x) ∈ C.suffix s (p.thinner i) := by
  rw [← mem_screen]
  exact ⟨by
    rintro ⟨y,hy,rfl⟩
    erw [BA C s p y]
    exact hy, fun h => ⟨_, h, AB C s p x⟩⟩

def PureStable (X : (C.slot s).obj.Cut) : Prop :=
  ∀ ⦃T : D.Bop⦄, scriptBopRat D T → (∀ i, Op.Pure (T i)) → ((C.slot s).act T).Stable X

def Resizes (X : (C.slot s).obj.Cut) : Prop :=
  ∀ t : C.menu, t.val.Thin s.val →
    len ((C.res s t).map X) = len X * (t.val.width / s.val.width)

variable {C s} {X : (C.slot s).obj.Cut}

theorem PureStable.inv (h : PureStable C s X) : Invariant (C.slot s).toBAction X :=
  fun {_} hr hp => h (script_rat_lift D hr) (fun _ => hp)

theorem probe_inf (h : PureStable C s X) :
    C.probe s p ⊓ X = ((C.slot s).act p.A).map (screen C s p ⊓ X) := by
  apply le_antisymm
  · rintro _ ⟨⟨y,hy,rfl⟩,hx⟩
    have he := Hom.map_le.mp (h (rat_B p) (fun i => (p.okB i).2)) hx
    erw [BA C s p y] at he
    exact ⟨y, ⟨hy,he⟩, rfl⟩
  · exact le_inf (Hom.map_mono _ inf_le_left)
      ((Hom.map_mono _ inf_le_right).trans (h (rat_A p) (fun i => (p.okA i).2)))

theorem screen_stable (h : PureStable C s X) (i : Fin p.N) :
    (row C s p i).Stable (screen C s p ⊓ X) :=
  (row_stable C s p i).inf (h.inv (row_rat p i) (row_pure p i))

theorem screen_inf (h : PureStable C s X) (i : Fin p.N) :
    (row C s p i).map (screen C s p ⊓ X) =
      (row C s p i).map (C.suffix s (p.thinner i) ⊓ X) := by
  have sq := (row_ortho C s p).sq i
  have hi : (row C s p i).Stable X := h.inv (row_rat p i) (row_pure p i)
  have hu : (row C s p i).Stable (C.suffix s (p.thinner i)) :=
    inv_suffix C s _ (row_rat p i) (row_pure p i)
  rw [Hom.map_inf sq (row_stable C s p i) hi, Hom.map_inf sq hu hi, row_screen]

theorem len_suffix (v : Option Stamp) (h : Resizes C s X) :
    len (C.suffix s v ⊓ X) = len X * feeKeep C.menu s.val v := by
  rw [CabinetFull.suffix, feeKeep]
  cases he : Fee.request C.menu s.val v with
  | none => simp
  | some t =>
    dsimp only [Option.elim]
    rw [inf_comm, mul_sub, mul_one, ← h t (FeeProbeFixed.fee_request_spec he).2]
    rw [eq_sub_iff_add_eq, add_comm, Hom.rank]

theorem len_probe_inf (h : PureStable C s X) (hr : Resizes C s X) :
    len (C.probe s p ⊓ X) = len X * probeKeepExact p C.menu s.val := by
  rw [probe_inf p h, Hom.len_map_of_injective (BA C s p).injective,
    (row_ortho C s p).len_eq_sum (row_sum C s p) (screen_stable p h),
    probeKeepExact, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : Invariant (C.slot s).toBAction (C.suffix s (p.thinner i) ⊓ X) :=
    fun {_} ht hp => (inv_suffix C s _ ht hp).inf (h.inv ht hp)
  have hfull : Ranked (C.slot s).toBAction := fun {_} => (C.full s).rank_vert
  rw [screen_inf p h i, row, (invariant_rank hx hfull (row_rat p i) (row_pure p i)).1,
    len_suffix _ hr]
  unfold partOp
  ring

theorem len_probe_eq (hr : Resizes C s ⊤) :
    len (C.probe s p) = (C.slot s).obj.vol * probeKeepExact p C.menu s.val := by
  have h : PureStable C s ⊤ := fun _ _ _ => le_top
  simpa only [inf_top_eq, len_top] using len_probe_inf p h hr

end Web

/-! ## Calibration of the intersection with a view

A projected view is itself the view of a good cut. For a requested thinner
stamp the restriction intertwines the projections, so the image of the
projected view is calibrated there as well. Thin stamps have the same rate.
The kernel formula thus applies to each requested block. An unrequested
block retains its entire projected view. Orthogonality and injectivity
transport these calibrations through the sum and the final action of A.
-/

section Calibration

theorem split_regular {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)
    {ι : Type} [Fintype ι] (f : ι → Hom P.obj P.obj) (ho : Ortho f) (hs : ∑ i, f i = 1)
    (X : P.obj.Cut) (hx : ∀ i, (f i).Stable X)
    (hc : ∀ i, Regular P ((f i).map X)) : Regular P X := by
  rw [← Ortho.iSup_map hs hx, ← Finset.sup_univ_eq_iSup]
  suffices ∀ l : Finset ι, Regular P (l.sup fun i => (f i).map X) from this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact regular_bot P
  | @insert i l hi ih =>
    rw [Finset.sup_insert]
    apply regular_sup (hc i) ih
    have hk : (l.sup fun j => (f j).map X) ≤ (f i).ker := by
      apply Finset.sup_le
      intro j hj
      have hn : i ≠ j := by rintro rfl; contradiction
      apply ((f i).gc _ ⊥).mp
      rw [← Hom.mul_map, ho.mul hn, Hom.zero_map]
    apply bot_unique
    intro x h
    obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp h.1
    have hy := Hom.mem_ker.mp (hk h.2)
    rwa [← Hom.mul_apply, ho.sq] at hy

theorem rate_eq {s t : Stamp} (h : t.Thin s) : t.rate = s.rate := by
  unfold Stamp.rate Stamp.nu Stamp.width
  rw [mul_div_mul_left _ _ t.t_pos.ne', mul_div_mul_left _ _ s.t_pos.ne', h.1]

theorem res_compatible [TapeTheoryFull] (C : CabinetFull D) {s t : C.menu} (ht : t.val.Thin s.val) :
    Compatible (C.slot s) (C.slot t) (C.res s t) :=
  ⟨plate_inter_res ht, cabinet_res_rational C ht 0 0,
    fun u => ⟨C.rhot s t u, C.rsync ht 0 0 u, C.rhot_enf ht u⟩⟩

theorem act_compatible (C : CabinetFull D) (s : C.menu)
    (h : ShowCurtain.PlateFullFixed D (C.slot s)) {T : D.Bop} (ht : ∀ i, Op.Good D.n (T i)) :
    Compatible (C.slot s) (C.slot s) ((C.slot s).act T) := by
  have hr : scriptBopRat D T := fun i => Good.rat (ht i)
  refine ⟨?_, plate_full_rational_act (C.slot s) (C.full s) ht 0 0, fun u =>
    ⟨(C.slot s).hot u T, (C.slot s).sync hr 0 0 u,
      h.enf_maps hr u (ShowCurtain.sc_bop_integralAtFixed_of_good D ht _)⟩⟩
  intro q d
  unfold BAction.vert
  rw [← (C.slot s).act_mul hr (script_bop_rat_pow D q d),
    ← (C.slot s).act_mul (script_bop_rat_pow D q d) hr]
  refine congrArg (C.slot s).act (funext fun i => ?_)
  exact (scalar_commute _ (T i)).eq.symm

variable [TapeTheoryFull] (S : FoldedSqFull D) (s : S.menu) (p : FeeProbe D)
  {X : S.tape.Cut}

theorem projected_view (i : Fin p.N) (hx : S.Good X)
    (hg : ((S.slot s).can 0).Good (S.view s X)) :
    Regular (S.slot s) ((row S.toCabinetFull s p i).map (S.view s X)) := by
  apply regular_of_cal
  · have rat := plate_full_rational_act (S.slot s) (S.full s)
      (T := scriptLift D (partOp p i)) (fun _ => good_opBlockExact _ _) 0 0
    exact rat.map hg
  · have h := Core.cal_view (S := S) s (core_map_good S hx (row_rat p i))
    rwa [core_view_map S s hx (row_rat p i)] at h

theorem projected_screen (i : Fin p.N) (hx : S.Fine X)
    (hg : ∀ s, ((S.slot s).can 0).Good (S.view s X))
    (hc : PureStable S.toCabinetFull s (S.view s X)) :
    Regular (S.slot s) ((row S.toCabinetFull s p i).map
      (screen S.toCabinetFull s p ⊓ S.view s X)) := by
  have hi : (row S.toCabinetFull s p i).Stable (S.view s X) := hc.inv (row_rat p i) (row_pure p i)
  have ht : (row S.toCabinetFull s p i).Stable (S.suffix s (p.thinner i)) :=
    inv_suffix S.toCabinetFull s _ (row_rat p i) (row_pure p i)
  rw [screen_inf p hc i, Hom.map_inf ((row_ortho S.toCabinetFull s p).sq i) ht hi]
  have hu := projected_view S s p i hx.good (hg s)
  have e : (row S.toCabinetFull s p i).map (S.suffix s (p.thinner i)) ⊓
      (row S.toCabinetFull s p i).map (S.view s X) =
      (row S.toCabinetFull s p i).map (S.view s X) ⊓ S.suffix s (p.thinner i) := by
    rw [Hom.map_eq_inf ((row_ortho S.toCabinetFull s p).sq i) ht,
        Hom.map_eq_inf ((row_ortho S.toCabinetFull s p).sq i) hi]
    rw [inf_comm, ← inf_assoc, inf_right_comm _ (S.suffix s (p.thinner i)),
      inf_assoc (S.view s X), inf_idem]
  rw [e]
  unfold CabinetFull.suffix
  cases hr : Fee.request S.menu s.val (p.thinner i) with
  | none => simpa only [Option.elim, inf_top_eq] using hu
  | some t =>
    have hv := (FeeProbeFixed.fee_request_spec hr).2
    apply regular_kernel (res_compatible S.toCabinetFull hv) (rate_eq hv) hu
    have comp : (S.res s t).comp (row S.toCabinetFull s p i) =
        (row S.toCabinetFull t p i).comp (S.res s t) :=
      S.res_act hv (script_rat_lift D (row_rat p i))
    erw [← Hom.comp_map, comp, Hom.comp_map, fine_res hx hv]
    exact projected_view S t p i hx.good (hg t)

theorem cal_probe (full : AllSlotsFull S) (hx : S.Fine X)
    (hg : ∀ s, ((S.slot s).can 0).Good (S.view s X))
    (hc : PureStable S.toCabinetFull s (S.view s X)) :
    (S.slot s).Cal (S.probe s p ⊓ S.view s X) := by
  rw [probe_inf p hc]
  apply Regular.cal
  apply regular_inj (act_compatible S.toCabinetFull s (full s) (fun i => (p.okA i).1))
    (BA S.toCabinetFull s p).injective
  exact split_regular (S.slot s) _ (row_ortho S.toCabinetFull s p) (row_sum S.toCabinetFull s p)
    _ (screen_stable p hc) (fun i => projected_screen S s p i hx hg hc)

theorem len_probe_inf_view (hx : S.Fine X) (hc : PureStable S.toCabinetFull s (S.view s X)) :
    len (S.probe s p ⊓ S.view s X) = len (S.view s X) * probeKeepExact p S.menu s.val := by
  refine len_probe_inf p hc (fun t ht => ?_)
  rw [fine_res hx ht, core_len_view S s hx.good, core_len_view S t hx.good]
  field_simp [(stamp_width_pos s.val).ne']

end Calibration


/-! ## Passing to the interval

Membership in the probe can be tested one block at a time after applying B.
Restriction and each pure action commute with passage to classes, giving
inclusion of the interval part in the rack probe. The two endpoint length
formulas and the length calculation on the whole rack give equality. Only
then do we invoke the clipped price inequality for the calibrated endpoints.
-/

section Prices

open Conjectures.Bsd.FsRebuildFixed.OpRename

variable [TapeTheoryFull] {S : FoldedSqFull D} {b : BinFull S} {e : Gate →* Gate}
  {h : b.Respects e} (r : BinFull.Rack h) (s : S.menu) (p : FeeProbe D)

theorem cls_suffix (v : Option Stamp) (x : (b.vHi s).sub)
    (k : (b.vHi s).incl x ∈ S.suffix s v) :
    (b.vLo s).cls _ x ∈ r.cabinet.suffix s v := by
  change _ ∈ (Fee.request S.menu s.val v).elim ⊤ (fun t => (b.res s t).ker)
  rw [CabinetFull.suffix] at k
  cases req : Fee.request S.menu s.val v with
  | none => exact Cut.mem_top
  | some t =>
    rw [req] at k
    have kt := (FeeProbeFixed.fee_request_spec req).2
    have lo : (S.res s t).map (b.vLo s) ≤ b.vLo t := (fine_res b.fine_lo kt).le
    have hi : (S.res s t).map (b.vHi s) ≤ b.vHi t := (fine_res b.fine_hi kt).le
    change _ ∈ (b.res s t).ker
    change (b.vHi s).incl x ∈ (S.res s t).ker at k
    erw [Hom.mem_ker, BinFull.res, homPatch_eq lo hi, Hom.intervalMap_cls, Cut.cls_eq_zero,
      Hom.incl_subMap, Hom.mem_ker.mp k]
    exact Cut.zero_mem _

theorem cls_act {T : D.Bop} (kt : scriptBopRat D T) (kp : ∀ i, Op.Pure (T i))
    (x : (b.vHi s).sub) :
    ∃ y : (b.vHi s).sub, (b.vHi s).incl y = (S.slot s).act T ((b.vHi s).incl x) ∧
      (r.cabinet.slot s).act T ((b.vLo s).cls _ x) = (b.vLo s).cls _ y := by
  have lo := stable_lo s kt kp h
  have hi := stable_hi s kt kp h
  refine ⟨((S.slot s).act T).subMap _ _ hi x, rfl, ?_⟩
  change homPatch (b.vLo s) (b.vHi s) (b.vLo s) (b.vHi s)
      ((S.slot s).act (scriptRename D e T)) ((b.vLo s).cls _ x) = _
  rw [scriptRename_pure D e kp, homPatch_eq lo hi]
  rfl

theorem cls_probe (x : (b.vHi s).sub) (k : (b.vHi s).incl x ∈ S.probe s p) :
    (b.vLo s).cls _ x ∈ r.cabinet.probe s p := by
  rw [mem_probe] at k
  refine (mem_probe r.cabinet s p _).mpr ?_
  intro i
  obtain ⟨y,ey,ey'⟩ := cls_act r s (rat_B p) (fun j => (p.okB j).2) x
  erw [ey']
  obtain ⟨z,ez,ez'⟩ := cls_act r s (T := scriptLift D (partOp p i))
    (script_rat_lift D (row_rat p i)) (fun _ => row_pure p i) y
  change (r.cabinet.slot s).act (scriptLift D (partOp p i)) _ ∈ _
  erw [ez']
  apply cls_suffix r s
  rw [ez, ey]
  exact k i

set_option maxHeartbeats 1200000 in
theorem affordable (full : AllSlotsFull S) : r.Affordable := by
  intro s p
  have low : PureStable S.toCabinetFull s (S.view s b.lo) := fun {_} k kp => stable_lo s k kp h
  have high : PureStable S.toCabinetFull s (S.view s b.hi) := fun {_} k kp => stable_hi s k kp h
  have hl : ∀ X, X = b.lo ∨ X = b.hi → len (S.probe s p ⊓ S.view s X) =
      len (S.view s X) * probeKeepExact p S.menu s.val := by
    rintro _ (rfl | rfl)
    · exact len_probe_inf_view S s p b.fine_lo low
    · exact len_probe_inf_view S s p b.fine_hi high
  have hle : (b.vLo s).part (b.vHi s) (S.probe s p) ≤ r.cabinet.probe s p :=
    Hom.map_le.mpr fun x => cls_probe r s p x
  have hk : Resizes r.cabinet s ⊤ := BinFull.Rack.resizes s r
  have hp := BinFull.Rack.part_probe s r p hle hl (len_probe_eq p hk)
  refine BinFull.Rack.extra_le s r p hp ?_ hl
  rintro _ (rfl | rfl)
  · exact cal_probe S s p full b.fine_lo b.good_vLo low
  · exact cal_probe S s p full b.fine_hi b.good_vHi high

end Prices

end Conjectures.Bsd.ArenaTopClean.RackProbe

namespace Conjectures.Bsd.FsRebuildFixed.RebuildUncond

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsSweetspotV2.PackFull
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.ChargedSlot
open PackGrade

variable {D : Script} [TapeTheoryFull]

/-- Racks from the three per-bin obligations. -/
theorem racks_of_laws (P : PackFull D)
    (L : ∀ i : P.I, BinFull.SlotLaws (resp P i))
    (hp : ∀ i : P.I, ∀ s : (P.S i.1).menu, ∀ w,
      Ready.PassEv (P.S i.1) (P.b i).H s w)
    (ha : ∀ i : P.I, (BinFull.Respects.rack (resp P i) (L i) (hp i)).Affordable) :
    Nonempty (Racks P) :=
  ⟨⟨fun i => BinFull.Respects.rack (resp P i) (L i) (hp i), ha⟩⟩

open Conjectures.Bsd.ShaOpsSweetspotV2.BinFull (BranchMaps) in
/-- Rebuild with branch-map preservation: every rebuilt slot is branchwise
full by construction and carries the transported branch maps. -/
theorem rebuild_fullFixed_of_racks {P : PackFull D} {M : Menu} (R : Racks P) (h : P.Fits M)
    (hin : ∀ n (s : (P.S n).menu), BranchMaps ((P.S n).slot s)) :
    ∃ F : FoldedSqFull D, F.menu = M ∧ Nonempty (P.Transfer F) ∧
      ∀ s : F.menu, ShowCurtain.PlateFullFixed D (F.slot s) ∧ BranchMaps (F.slot s) := by
  obtain ⟨F, hm, tr, hb⟩ := rebuild_branches_of_racks R h (fun i s => hin i.1 _)
  exact ⟨F, hm, tr, fun s => ⟨F.full s, hb s⟩⟩

end Conjectures.Bsd.FsRebuildFixed.RebuildUncond

namespace Conjectures.Bsd.ArenaTopClean

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsSweetspotV2.PackFull
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.RebuildUncond
open PackGrade

/-- Each bin uses the fullness witness at its own source index. -/
theorem racksOfFull [TapeTheoryFull] {D : Script} (P : PackFull D)
    (hfull : ∀ n, AllSlotsFull (P.S n)) : Nonempty (Racks P) :=
  racks_of_laws P (fun i => RackRank.slotLaws (resp P i) (hfull i.1))
    (fun i => pass_ev (P.b i) (hfull i.1))
    (fun i => RackProbe.affordable _ (hfull i.1))

/-- Rebuild the pack over full folded squares; every output slot is
branchwise full because `FoldedSqFull` stores `PlateFullFixed` slots. -/
theorem blockRebuildTheoryFullFixed : BlockRebuildTheoryFullFixed := by
  intro t
  constructor
  intro D P hfull M h
  obtain ⟨R⟩ := racksOfFull P hfull
  obtain ⟨F, hm, tr⟩ := rebuild_of_racks R h
  exact ⟨F, hm, tr, allSlotsFull F⟩

end Conjectures.Bsd.ArenaTopClean
