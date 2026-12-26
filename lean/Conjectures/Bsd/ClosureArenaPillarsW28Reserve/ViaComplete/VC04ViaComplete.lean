import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC01WcPortal
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC02ViaPrereqs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC03CabinetLemmas
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS02W7bViaComplete
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B19Final

section V05fOpExtras

/-!
Milestone 1 final Op extras for `V05ViaComplete`:
- `op_good_integralAt`
- `op_divAt_mono`
- `script_bop_rat_pow_mul_left`
- `op_good_block_of_pay`
- `op_good_pow_mul_good`

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Conjectures.Bsd.ShaOpsAccessProof

/-! ## 1. `IntegralAt` from `Integral` and Monotonicity of `DivAt` -/

private theorem norm_le_one_of_int_pc {p : ℕ} [Fact p.Prime]
    {x : PadicComplex p} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hmon, hroot⟩ := h
  by_contra hlt
  push Not at hlt
  have h1lt : 1 < ‖x‖ := hlt
  have hdeg_pos : 0 < P.natDegree := by
    by_contra hd0
    have hd : P.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
    have hP1 : P = 1 := Polynomial.eq_C_of_natDegree_eq_zero hd |>.trans (by
      rw [show P.coeff 0 = P.leadingCoeff from by rw [Polynomial.leadingCoeff, hd], hmon.leadingCoeff]
      simp)
    rw [hP1, Polynomial.eval₂_one] at hroot
    exact one_ne_zero hroot
  have hsum : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : PadicComplex p) * x ^ i := by
    have hev : Polynomial.eval₂ (algebraMap ℤ (PadicComplex p)) x P = 0 := hroot
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, map_one, one_mul] at hev
    simp_rw [eq_intCast (algebraMap ℤ (PadicComplex p))] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hnorm_rhs : ‖-∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : PadicComplex p) * x ^ i‖ ≤ ‖x‖ ^ (P.natDegree - 1) := by
    rw [norm_neg]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_)
    have hlt_i : i < P.natDegree := Finset.mem_range.mp hi
    have hint : ‖(P.coeff i : PadicComplex p)‖ ≤ 1 := by
      have : ‖algebraMap ℚ_[p] (PadicComplex p) (P.coeff i : ℚ_[p])‖ = ‖(P.coeff i : ℚ_[p])‖ := by
        rw [norm_algebraMap, norm_one, mul_one]
      rw [map_intCast] at this
      rw [this]
      exact Padic.norm_int_le_one (P.coeff i)
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff i : PadicComplex p)‖ * ‖x‖ ^ i
        ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right hint (by positivity)
      _ = ‖x‖ ^ i := one_mul _
      _ ≤ ‖x‖ ^ (P.natDegree - 1) := pow_le_pow_right₀ h1lt.le (Nat.le_pred_of_lt hlt_i)
  have hpow_le : ‖x‖ ^ P.natDegree ≤ ‖x‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, hsum]; exact hnorm_rhs
  have hpow_lt : ‖x‖ ^ (P.natDegree - 1) < ‖x‖ ^ P.natDegree :=
    pow_lt_pow_right₀ h1lt (Nat.sub_lt hdeg_pos one_pos)
  linarith

theorem op_good_integralAt (D : Script) {A : Op D.S D.K Gate} (hA : Op.Good D.n A)
    {p : Nat.Primes} (v : FinEmb D.K p) :
    Op.IntegralAt v A := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨r, mv, hmv⟩ := op_exists_pay A
  refine (integralAt_iff_pay v hmv).mpr ?_
  filter_upwards [(integral_iff_pay hmv).mp hA.integral] with k hk i j g
  refine norm_le_one_of_int_pc ?_
  obtain ⟨P, hmon, hroot⟩ := hk i j g
  refine ⟨P, hmon, ?_⟩
  have h := congrArg v hroot; rw [map_zero] at h
  have hcomp : v.comp (algebraMap ℤ D.K) = algebraMap ℤ (PadicComplex p.val) := RingHom.ext_int _ _
  have hev := (Polynomial.hom_eval₂ P (algebraMap ℤ D.K) v ((mv k i j).coeff g)).symm
  rw [hcomp] at hev
  exact hev.trans h

theorem script_bop_integralAt_of_good (D : Script) {T : D.Bop}
    (hT : ∀ br, Op.Good D.n (T br)) {p : Nat.Primes} (v : FinEmb D.K p) :
    Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D T v :=
  fun br => op_good_integralAt D (hT br) (D.emb v br)

private theorem op_scalar_int_mul_good (D : Script) {x : Hy D.K} {A : Op D.S D.K Gate}
    {j : ShelfModel.Stage} {zv : Sample → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (hx : x = germ j (fun k => (zv k : D.K)))
    {nv : Sample → ℕ} (hnv : germ j nv = D.n)
    (hb : ∀ᶠ k in base j, |(zv k : ℝ)| ≤ Real.exp (c * (nv k : ℝ)))
    (hA : Op.Good D.n A) :
    Op.Good D.n (Op.scalar (S := D.S) (G := Gate) x * A) := by
  classical
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  let s0 : ShelfModel.Stage := (obj_single_tok D.S).choose
  let α : Sample → Type := (obj_single_tok D.S).choose_spec.choose
  have hStok : D.S.token = GermKit.g s0 α := (obj_single_tok D.S).choose_spec.choose_spec
  have hF : (FintObj D.S).token = GermKit.g s0 (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, hStok]; rfl
  have hD : (DecEqObj D.S).token = GermKit.g s0 (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hStok]; rfl
  obtain ⟨rf, fv0, hfv0⟩ := exists_pay ((tok_payload D.idx.idxFin).trans hF)
  obtain ⟨rd, dv0, hdv0⟩ := exists_pay ((tok_payload D.idx.idxDec).trans hD)
  obtain ⟨rS, dvS, xv0, _, hxv0, hsx0⟩ := op_scalar_pay (S := D.S) (G := Gate) x
  obtain ⟨rA, Av0, hAv0⟩ := op_exists_pay A
  let stA := (rf.stage.joint rd.stage).joint (rS.stage.joint rA.stage)
  let qf := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_left _ _) (le_trans (ShelfModel.Stage.le_joint_left _ _) (ShelfModel.Stage.le_joint_left stA j)))
  let qd := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_right _ _) (le_trans (ShelfModel.Stage.le_joint_left _ _) (ShelfModel.Stage.le_joint_left stA j)))
  let qS := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_left _ _) (le_trans (ShelfModel.Stage.le_joint_right _ _) (ShelfModel.Stage.le_joint_left stA j)))
  let qA := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_right _ _) (le_trans (ShelfModel.Stage.le_joint_right _ _) (ShelfModel.Stage.le_joint_left stA j)))
  let qj := Reidx.grow (ShelfModel.Stage.le_joint_right stA j)
  let r : Reidx s0 := rf.comp qf
  have hre_f : pay r.stage (fun k => fv0 (qf k)) = payload D.idx.idxFin := (pay_reidx qf _).trans hfv0
  have h_eq_d : ∀ᶠ k in base r.stage, rd (qd k) = r k :=
    ((rd.comp qd).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have h_eq_S : ∀ᶠ k in base r.stage, rS (qS k) = r k :=
    ((rS.comp qS).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have h_eq_A : ∀ᶠ k in base r.stage, rA (qA k) = r k :=
    ((rA.comp qA).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  let dv : ∀ k, DecidableEq (α (r k)) := fun k => Classical.decEq (α (r k))
  have hdv_pay : pay r.stage dv = payload D.idx.idxDec := by
    rw [← hdv0, ← pay_reidx qd dv0]
    refine geq.mpr (h_eq_d.mono fun k hk => ?_)
    have heq_t : ∀ (i j0 : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j0)),
        i = j0 → (GermKit.D.mk (DecidableEq (α i)) hi : GermKit.D) = GermKit.D.mk (DecidableEq (α j0)) hj := by
      rintro i _ hi hj rfl; rw [Subsingleton.elim hi hj]
    exact heq_t _ _ _ _ hk.symm
  let mkDiag (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    letI := dv k
    Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single (1 : Gate) (xv0 (qS k)))
  have hS_pay : pay r.stage mkDiag = payload (Op.scalar (S := D.S) (G := Gate) x) := by
    rw [← hsx0, ← pay_reidx qS]
    refine geq.mpr (h_eq_S.mono fun k hk => ?_)
    have htr : ∀ (i j0 : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j0)) (c0 : D.K),
        i = j0 →
        (GermKit.D.mk _ (letI := hj; Matrix.diagonal (fun _ : α j0 => MonoidAlgebra.single (1 : Gate) c0)) : GermKit.D) =
        GermKit.D.mk _ (letI := hi; Matrix.diagonal (fun _ : α i => MonoidAlgebra.single (1 : Gate) c0)) := by
      rintro i _ hi hj c0 rfl; rw [Subsingleton.elim hj hi]
    exact htr _ _ _ _ _ hk
  let Av (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    if hk : rA (qA k) = r k then
      Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) (Av0 (qA k)) hk
    else 0
  have hA_pay : pay r.stage Av = payload A := by
    rw [← hAv0, ← pay_reidx qA Av0]
    refine geq.mpr (h_eq_A.mono fun k hk => ?_)
    have haux : ∀ (i j0 : Sample) (a : Matrix (α i) (α i) (MonoidAlgebra D.K Gate)) (h : i = j0),
        (GermKit.D.mk _ (Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) a h) : GermKit.D) =
          GermKit.D.mk _ a := by
      rintro i _ a rfl; rfl
    have ht : Av k = Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) (Av0 (qA k)) hk := by
      simp only [Av, dite_eq_left hk]
    change GermKit.D.mk _ (Av k) = _; rw [ht]; exact haux _ _ _ hk
  let Pv (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    letI : Fintype (α (r k)) := fv0 (qf k)
    letI : DecidableEq (α (r k)) := dv k
    mkDiag k * Av k
  have hP_pay : pay r.stage Pv = payload (Op.scalar (S := D.S) (G := Gate) x * A) := by
    letI : HIdx D.S := D.idx
    exact op_mul_pay (S := D.S) (K := D.K) (G := Gate) hre_f hdv_pay hS_pay hA_pay
  have hcoeff (k : Sample) (i j0 : α (r k)) (g : Gate) :
      (Pv k i j0).coeff g = xv0 (qS k) * (Av k i j0).coeff g := by
    letI : Fintype (α (r k)) := fv0 (qf k)
    letI : DecidableEq (α (r k)) := dv k
    change ((Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single (1 : Gate) (xv0 (qS k))) * Av k) i j0).coeff g = _
    rw [Matrix.diagonal_mul]
    have h1 : MonoidAlgebra.single (1 : Gate) (xv0 (qS k)) = xv0 (qS k) • (1 : MonoidAlgebra D.K Gate) := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_smul]
    exact smul_eq_mul _ _
  have hxeq : ∀ᶠ k in base r.stage, xv0 (qS k) = (zv (qj k) : D.K) :=
    germ_eq.mp (((germ_reidx qS xv0).trans hxv0).trans
      (((germ_reidx qj (fun k => (zv k : D.K))).trans hx.symm).symm))
  have hb1 : ∀ᶠ k in base r.stage, |(zv (qj k) : ℝ)| ≤ Real.exp (c * (nv (qj k) : ℝ)) := by
    change ∀ᶠ i in full, |(zv (qj.run (trim r.stage i)) : ℝ)| ≤ Real.exp (c * (nv (qj.run (trim r.stage i)) : ℝ))
    change ∀ᶠ i in full, |(zv (trim j i) : ℝ)| ≤ Real.exp (c * (nv (trim j i) : ℝ)) at hb
    exact (qj.eqv.and hb).mono fun i ⟨e, hp⟩ => by
      have e' : qj.run (trim r.stage i) = trim j i := e
      rwa [e']
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, htfin, htsupp⟩ := hA.supp
    exact ⟨t, htfin, Supported.scalar_mul htsupp x⟩
  · refine (integral_iff_pay hP_pay).mpr ?_
    filter_upwards [hxeq, (integral_iff_pay hA_pay).mp hA.integral] with k hxk hAk i j0 g
    rw [hcoeff, hxk]
    exact (isIntegral_algebraMap (R := ℤ) (A := D.K) (x := zv (qj k))).mul (hAk i j0 g)
  · obtain ⟨mA, hmA⟩ := hA.bound
    obtain ⟨m, hm⟩ : ∃ m : ℕ, c + (2 : ℝ) ^ mA ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
        (inv_pos.mpr (by positivity : (0 : ℝ) < c + (2 : ℝ) ^ mA + 1))
        (by norm_num : (2⁻¹ : ℝ) < 1)
      rw [inv_pow] at hm
      have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹) hm
      rw [inv_inv, inv_inv] at hinv
      exact ⟨m, by linarith⟩
    refine ⟨m, ?_⟩
    have hlogP := logHouse_eq_pay hP_pay
    have hlogA := logHouse_eq_pay hA_pay
    have hn_eq : hnatToReal D.n = germ r.stage (fun k => (nv (qj k) : ℝ)) := by
      rw [← hnv, hnatToReal, hyMap_germ]
      exact (germ_reidx qj (fun k => (nv k : ℝ))).symm
    have hmax2 : max (2 : Hy ℝ) |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
      have h2 : (0 : Hy ℝ) ≤ (2 : Hy ℝ) := by
        rw [show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm,
          show (2 : Hy ℝ) = germ .first (fun _ => (2 : ℝ)) from (germ_const .first 2).symm]
        exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => by norm_num)
      rw [abs_of_nonneg h2, max_self]
    have h2p (e : ℕ) : (2 : Hy ℝ) ^ e = germ r.stage (fun _ => (2 : ℝ) ^ e) := by
      induction e with
      | zero => rw [pow_zero, pow_zero]; exact (germ_const r.stage (1 : ℝ)).symm
      | succ e ih =>
        rw [pow_succ, ih, show (2 : Hy ℝ) = germ r.stage (fun _ => (2 : ℝ)) from (germ_const r.stage 2).symm]
        change hyMap₂ (fun a b : ℝ => a * b) (germ r.stage (fun _ => (2 : ℝ) ^ e)) (germ r.stage (fun _ => (2 : ℝ))) = _
        rw [hyMap₂_germ]
        exact congrArg (germ r.stage) (funext fun _ => (pow_succ (2 : ℝ) e).symm)
    have h0P : (0 : Hy ℝ) ≤ Op.logHouse (Op.scalar (S := D.S) (G := Gate) x * A) := by
      rw [hlogP, show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr
        (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ h => h.1)
    have h0A : (0 : Hy ℝ) ≤ Op.logHouse A := by
      rw [hlogA, show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr
        (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ h => h.1)
    have h0n : (0 : Hy ℝ) ≤ hnatToReal D.n := by
      rw [hn_eq, show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr
        (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    rw [abs_of_nonneg h0A, abs_of_nonneg h0n, hmax2, hlogA, hn_eq, h2p mA,
      show germ r.stage (fun _ => (2 : ℝ) ^ mA) * germ r.stage (fun k => (nv (qj k) : ℝ)) =
        germ r.stage (fun k => (2 : ℝ) ^ mA * (nv (qj k) : ℝ)) from
        hyMap₂_germ (fun a b : ℝ => a * b) r.stage _ _] at hmA
    have hmA_ev := (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mp hmA
    rw [abs_of_nonneg h0P, abs_of_nonneg h0n, hmax2, hlogP, hn_eq, h2p m,
      show germ r.stage (fun _ => (2 : ℝ) ^ m) * germ r.stage (fun k => (nv (qj k) : ℝ)) =
        germ r.stage (fun k => (2 : ℝ) ^ m * (nv (qj k) : ℝ)) from
        hyMap₂_germ (fun a b : ℝ => a * b) r.stage _ _]
    refine (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr ?_
    obtain ⟨tS, htSfin, htSsupp⟩ := hA.supp
    have hsupp_ev : ∀ᶠ k in base r.stage, ∀ i j0 g, (Av k i j0).coeff g ≠ 0 → g ∈ tS :=
      (supported_iff_pay hA_pay).mp htSsupp
    filter_upwards [hxeq, hb1, hmA_ev, hsupp_ev] with k hxk hbk hAk hsk
    have hle_pt (t : ℝ) (ht : t ∈ {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
        ‖w ((Av k i j0).coeff g)‖ ≤ Real.exp u}) :
        sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((Pv k i j0).coeff g)‖ ≤ Real.exp u} ≤ c * (nv (qj k) : ℝ) + t := by
      refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) ht.1, fun i j0 g w => ?_⟩
      rw [hcoeff, hxk, map_mul, norm_mul, map_intCast, Real.exp_add]
      have hnormz : ‖(zv (qj k) : ℂ)‖ = |(zv (qj k) : ℝ)| := by simp [Complex.norm_intCast]
      exact mul_le_mul (hnormz.le.trans hbk) (ht.2 i j0 g w) (norm_nonneg _) (Real.exp_nonneg _)
    have hne : ({u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
        ‖w ((Av k i j0).coeff g)‖ ≤ Real.exp u}).Nonempty := by
      letI : Fintype (α (r k)) := fv0 (qf k)
      let tfin : Finset Gate := htSfin.toFinset
      let f_bound (p : (α (r k) × α (r k)) × Arch D.K) : NNReal :=
        tfin.sup fun g => ‖p.2 ((Av k p.1.1 p.1.2).coeff g)‖₊
      haveI : Finite ((α (r k) × α (r k)) × Arch D.K) := inferInstance
      obtain ⟨B, hB⟩ := Finite.exists_le (fun p : (α (r k) × α (r k)) × Arch D.K => (f_bound p : ℝ))
      refine ⟨max B 0, le_max_right _ _, fun i j0 g w => ?_⟩
      by_cases hg : g ∈ tfin
      · have h1 : ‖w ((Av k i j0).coeff g)‖₊ ≤ f_bound ((i, j0), w) :=
          Finset.le_sup (f := fun g => ‖w ((Av k i j0).coeff g)‖₊) hg
        have h1' : ‖w ((Av k i j0).coeff g)‖ ≤ (f_bound ((i, j0), w) : ℝ) := by exact_mod_cast h1
        have h2 : (f_bound ((i, j0), w) : ℝ) ≤ max B 0 :=
          (hB ((i, j0), w)).trans (le_max_left _ _)
        linarith [Real.add_one_le_exp (max B 0)]
      · have hz : (Av k i j0).coeff g = 0 := by
          by_contra hne0; exact hg (htSfin.mem_toFinset.mpr (hsk i j0 g hne0))
        rw [hz, map_zero, norm_zero]; exact Real.exp_nonneg _
    have hle_inf : sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
        ‖w ((Pv k i j0).coeff g)‖ ≤ Real.exp u} ≤
        c * (nv (qj k) : ℝ) + sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((Av k i j0).coeff g)‖ ≤ Real.exp u} := by
      have hsub : sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((Pv k i j0).coeff g)‖ ≤ Real.exp u} - c * (nv (qj k) : ℝ) ≤
          sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
            ‖w ((Av k i j0).coeff g)‖ ≤ Real.exp u} :=
        le_csInf hne fun t ht => by linarith [hle_pt t ht]
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (nv (qj k))]

theorem op_good_pow_mul_good (D : Script) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d)
    {A : Op D.S D.K Gate} (hA : Op.Good D.n A) :
    Op.Good D.n (scriptPow D p d * A) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  by_cases hd0 : d = 0
  · subst hd0; rw [script_pow_zero, one_mul]; exact hA
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hlogp : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
    obtain ⟨jn, nv, hnv⟩ := hy_single_germ D.n
    obtain ⟨jq, qv, hqv⟩ := hy_single_germ (Op.qExponent D.n p d)
    let j := jn.joint jq
    let qn := Reidx.grow (ShelfModel.Stage.le_joint_left jn jq)
    let qq := Reidx.grow (ShelfModel.Stage.le_joint_right jn jq)
    have hnv' : germ j (fun k => nv (qn.run k)) = D.n := (germ_reidx qn nv).trans hnv
    have hqv' : germ j (fun k => qv (qq.run k)) = Op.qExponent D.n p d := (germ_reidx qq qv).trans hqv
    have hδ : 0 < min (d / 2) 1 / Real.log (p.val : ℝ) := div_pos (lt_min (by linarith) one_pos) hlogp
    have hev : ∀ᶠ k in base j, |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)| <
        min (d / 2) 1 / Real.log (p.val : ℝ) := by
      by_contra hc
      have hge_ev : ∀ᶠ k in base j,
          min (d / 2) 1 / Real.log (p.val : ℝ) ≤
            |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)| := by
        rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
          le_or_gt (min (d / 2) 1 / Real.log (p.val : ℝ))
            |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)|) with h | h
        · exact h
        · exact absurd h hc
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (min (d / 2) 1 / Real.log (p.val : ℝ))⁻¹ < (2 : ℝ) ^ m := by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
          (inv_pos.mpr (by linarith [inv_pos.mpr hδ] : 0 < (min (d / 2) 1 / Real.log (p.val : ℝ))⁻¹ + 1))
          (by norm_num : (2⁻¹ : ℝ) < 1)
        rw [inv_pow] at hm
        have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹) hm
        rw [inv_inv, inv_inv] at hinv
        exact ⟨m, by linarith⟩
      apply qExponent_hasSt D.fits.large p d
      refine ⟨m, ?_⟩
      have hgap : ∀ᶠ k in base j,
          1 ≤ (2 : ℝ) ^ m * |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)| :=
        hge_ev.mono fun k hk => by
          calc (1 : ℝ) = (min (d / 2) 1 / Real.log (p.val : ℝ))⁻¹ * (min (d / 2) 1 / Real.log (p.val : ℝ)) :=
              (inv_mul_cancel₀ hδ.ne').symm
            _ ≤ _ := mul_le_mul hm.le hk hδ.le (by positivity)
      have hq_eq : hintToReal (Op.qExponent D.n p d) = germ j (fun k => (qv (qq.run k) : ℝ)) := by
        rw [← hqv', hintToReal, hyMap_germ]
      have hn_eq : hnatToReal D.n = germ j (fun k => (nv (qn.run k) : ℝ)) := by
        rw [← hnv', hnatToReal, hyMap_germ]
      have h2m : max (2 : Hy ℝ) |(2 : Hy ℝ)| ^ m = germ j (fun _ => (2 : ℝ) ^ m) := by
        have h2 : (0 : Hy ℝ) ≤ (2 : Hy ℝ) := by
          rw [show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm,
            show (2 : Hy ℝ) = germ .first (fun _ => (2 : ℝ)) from (germ_const .first 2).symm]
          exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => by norm_num)
        rw [abs_of_nonneg h2, max_self]
        clear hm hgap hc hge_ev
        induction m with
        | zero => rw [pow_zero, pow_zero]; exact (germ_const j (1 : ℝ)).symm
        | succ m ih =>
          rw [pow_succ, ih, show (2 : Hy ℝ) = germ j (fun _ => (2 : ℝ)) from (germ_const j 2).symm]
          change hyMap₂ (fun a b : ℝ => a * b) (germ j (fun _ => (2 : ℝ) ^ m)) (germ j (fun _ => (2 : ℝ))) = _
          rw [hyMap₂_germ]
          exact congrArg (germ j) (funext fun _ => (pow_succ (2 : ℝ) m).symm)
      have habs_eq (f : Sample → ℝ) : |germ j f| = germ j (fun k => |f k|) := by
        have h : |germ j f| = hyMap (abs : ℝ → ℝ) (germ j f) := by
          rw [abs_eq_max_neg]
          have hm := hyMap₂_germ (max : ℝ → ℝ → ℝ) j f (fun k => -f k)
          have hn : -(germ j f) = germ j (fun k => -f k) := hyMap_germ Neg.neg j f
          rw [hn]
          change hyMap₂ max (germ j f) (germ j (fun k => -f k)) = _
          rw [hm, hyMap_germ]
          exact congrArg (germ j) (funext fun k => (abs_eq_max_neg (a := f k)).symm)
        exact h.trans (hyMap_germ _ j f)
      rw [abs_one, h2m, hq_eq, hn_eq,
        show (EmbedStd.up (d / Real.log (p.val : ℝ)) : Hy ℝ) = germ j (fun _ => d / Real.log (p.val : ℝ)) from
          (germ_const j _).symm,
        show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j _).symm]
      have hdiv : germ j (fun k => (qv (qq.run k) : ℝ)) / germ j (fun k => (nv (qn.run k) : ℝ)) =
          germ j (fun k => (qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ)) := hyMap₂_germ (· / ·) j _ _
      have hsub : germ j (fun k => (qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ)) -
          germ j (fun _ => d / Real.log (p.val : ℝ)) =
          germ j (fun k => (qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)) :=
        hyMap₂_germ (· - ·) j _ _
      rw [hdiv, hsub, habs_eq]
      have hmul := hyMap₂_germ (fun a b : ℝ => a * b) j (fun _ => (2 : ℝ) ^ m)
        (fun k => |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)|)
      rw [show germ j (fun _ => (2 : ℝ) ^ m) *
          germ j (fun k => |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)|) =
          germ j (fun k => (2 : ℝ) ^ m * |(qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) - d / Real.log (p.val : ℝ)|) from hmul]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hgap
    have hpos : ∀ᶠ k in base j, (0 : ℝ) < (nv (qn.run k) : ℝ) := by
      by_contra hc
      apply D.fits.large
      refine ⟨0, ?_⟩
      have hev0 : ∀ᶠ k in base j, (nv (qn.run k) : ℝ) ≤ 0 := by
        rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
          le_or_gt (nv (qn.run k) : ℝ) 0) with h | h
        · exact h
        · exact absurd h hc
      have hn_eq : hnatToReal D.n = germ j (fun k => (nv (qn.run k) : ℝ)) := by
        rw [← hnv', hnatToReal, hyMap_germ]
      have h0 : (0 : Hy ℝ) ≤ hnatToReal D.n := by
        rw [hn_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
        exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      rw [abs_of_nonneg h0, abs_one, pow_zero, one_mul,
        show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j 1).symm, hn_eq]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (hev0.mono fun k hk => hk.trans zero_le_one)
    have hnat : ∀ᶠ k in base j, 0 ≤ qv (qq.run k) := by
      filter_upwards [hev, hpos] with k hk hnk
      have h1 : d / (2 * Real.log (p.val : ℝ)) < (qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) := by
        have h2 := (abs_lt.mp hk).1
        have h3 : min (d / 2) 1 / Real.log (p.val : ℝ) ≤ (d / 2) / Real.log (p.val : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hlogp.le
        have h4 : d / Real.log (p.val : ℝ) - (d / 2) / Real.log (p.val : ℝ) =
            d / (2 * Real.log (p.val : ℝ)) := by ring
        linarith
      have hqpos : (0 : ℝ) < (qv (qq.run k) : ℝ) := by
        have h3 : 0 < d / (2 * Real.log (p.val : ℝ)) := by positivity
        have h4 := (lt_div_iff₀ hnk).mp h1
        have h5 := mul_pos h3 hnk
        linarith
      exact_mod_cast hqpos.le
    refine op_scalar_int_mul_good D (c := d + 1) (by linarith)
      (zv := fun k => (p.val : ℤ) ^ (qv (qq.run k)).toNat) ?_ hnv' ?_ hA
    · unfold Op.qScalar
      rw [← hqv', show (std p.val : Hy ℕ) = germ j (fun _ => p.val) from (germ_const j _).symm,
        hyMap₂_germ]
      refine germ_eq.mpr (hnat.mono fun k hk => ?_)
      simp only [Int.cast_pow, Int.cast_natCast]
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    · filter_upwards [hev, hpos, hnat] with k hk hnk hnn
      have h2 := (abs_lt.mp hk).2
      have h3 : min (d / 2) 1 / Real.log (p.val : ℝ) ≤ 1 / Real.log (p.val : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) hlogp.le
      have hdiv_le : (qv (qq.run k) : ℝ) / (nv (qn.run k) : ℝ) ≤ (d + 1) / Real.log (p.val : ℝ) := by
        have : d / Real.log (p.val : ℝ) + 1 / Real.log (p.val : ℝ) = (d + 1) / Real.log (p.val : ℝ) := by ring
        linarith
      have hq_le : (qv (qq.run k) : ℝ) * Real.log (p.val : ℝ) ≤ (d + 1) * (nv (qn.run k) : ℝ) := by
        have h4 := (div_le_iff₀ hnk).mp hdiv_le
        have h5 := mul_le_mul_of_nonneg_right h4 hlogp.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hlogp.ne'] at h5
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
      have hcast : (((p.val : ℤ) ^ (qv (qq.run k)).toNat : ℤ) : ℝ) =
          Real.exp ((qv (qq.run k) : ℝ) * Real.log (p.val : ℝ)) := by
        push_cast
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos,
          show ((qv (qq.run k)).toNat : ℝ) = (qv (qq.run k) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnn]
        congr 1; ring
      rw [hcast, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hq_le

theorem script_bop_rat_pow_mul_left (D : Script) (p : Nat.Primes) (d : ℝ)
    {T : D.Bop} (hT : scriptBopRat D T) :
    scriptBopRat D (scriptLift D (scriptPow D p d) * T) :=
  fun br => by
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    obtain ⟨x, hx, hxGood, hxTGood⟩ := hT br
    let e : ℝ := max (-d) 0
    have he : 0 ≤ e := le_max_right _ _
    have hed : 0 ≤ e + d := by linarith [le_max_left (-d) 0]
    let y : Hy D.K := Op.qScalar D.n p e
    have hy : y ≠ 0 := by
      intro hz
      have h1 := script_pow_add D p e (-e)
      rw [add_neg_cancel, script_pow_zero] at h1
      change (1 : Op D.S D.K Gate) = Op.scalar y * Op.scalar (Op.qScalar D.n p (-e)) at h1
      rw [hz, show Op.scalar (S := D.S) (G := Gate) (0 : Hy D.K) = 0 from
        (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_zero, zero_mul] at h1
      have h1c : Op.coeff (1 : Op D.S D.K Gate) (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1 = 1 := by
        rw [show (1 : Op D.S D.K Gate) = Op.scalar (1 : Hy D.K) from
          (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one.symm, coeff_scalar]; simp
      have h0c : Op.coeff (0 : Op D.S D.K Gate) (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1 = 0 := by
        rw [show (0 : Op D.S D.K Gate) = Op.scalar (0 : Hy D.K) from
          (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_zero.symm, coeff_scalar]; simp
      have hc := congrArg (fun M : Op D.S D.K Gate =>
        Op.coeff M (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1) h1
      rw [h1c, h0c] at hc; exact one_ne_zero hc
    refine ⟨y * x, mul_ne_zero hy hx, ?_, ?_⟩
    · rw [scalar_mul]; exact op_good_pow_mul_good D p he hxGood
    · have hEq : Op.scalar (S := D.S) (G := Gate) (y * x) * (scriptPow D p d * T br) =
          scriptPow D p (e + d) * (Op.scalar x * T br) := by
        rw [scalar_mul, show Op.scalar (S := D.S) (G := Gate) y = scriptPow D p e from rfl,
          script_pow_add, mul_assoc (scriptPow D p e), mul_assoc (scriptPow D p e),
          ← mul_assoc (Op.scalar x), scalar_commute x (scriptPow D p d),
          mul_assoc (scriptPow D p d), ← mul_assoc (scriptPow D p e)]
      change Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (y * x) * (scriptPow D p d * T br))
      rw [hEq]
      exact op_good_pow_mul_good D p hed hxTGood

theorem op_divAt_mono (D : Script) {p : Nat.Primes} (v : FinEmb D.K p)
    {g d : ℝ} (hgd : g ≤ d) {A : Op D.S D.K Gate}
    (h : Op.DivAt D.n v (-g) A) : Op.DivAt D.n v (-d) A := by
  classical
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  letI : Fact p.val.Prime := ⟨p.property⟩
  change Op.IntegralAt v (Op.qpow D.n p (-(-d)) * A)
  change Op.IntegralAt v (Op.qpow D.n p (-(-g)) * A) at h
  rw [neg_neg] at h ⊢
  have hsplit : Op.qpow D.n p d * A = scriptPow D p (d - g) * (Op.qpow D.n p g * A) := by
    rw [← mul_assoc]
    change scriptPow D p d * A = (scriptPow D p (d - g) * scriptPow D p g) * A
    rw [← script_pow_add, sub_add_cancel]
  rw [hsplit]
  have hpowI : Op.IntegralAt v (scriptPow D p (d - g)) :=
    op_good_integralAt D (script_good_pow D p (sub_nonneg.mpr hgd)) v
  -- Product of diagonal IntegralAt with IntegralAt is IntegralAt
  let s0 : ShelfModel.Stage := (obj_single_tok D.S).choose
  let α : Sample → Type := (obj_single_tok D.S).choose_spec.choose
  have hStok : D.S.token = GermKit.g s0 α := (obj_single_tok D.S).choose_spec.choose_spec
  have hF : (FintObj D.S).token = GermKit.g s0 (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, hStok]; rfl
  have hD : (DecEqObj D.S).token = GermKit.g s0 (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hStok]; rfl
  obtain ⟨rf, fv0, hfv0⟩ := exists_pay ((tok_payload D.idx.idxFin).trans hF)
  obtain ⟨rd, dv0, hdv0⟩ := exists_pay ((tok_payload D.idx.idxDec).trans hD)
  obtain ⟨rS, dvS, xv0, _, _, hsx0⟩ := op_scalar_pay (S := D.S) (K := D.K) (G := Gate) (Op.qScalar (K := D.K) D.n p (d - g))
  obtain ⟨rA, Av0, hAv0⟩ := op_exists_pay (Op.qpow (S := D.S) (K := D.K) (G := Gate) D.n p g * A)
  let stA := (rf.stage.joint rd.stage).joint (rS.stage.joint rA.stage)
  let qf := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_left rf.stage rd.stage) (ShelfModel.Stage.le_joint_left (rf.stage.joint rd.stage) (rS.stage.joint rA.stage)))
  let qd := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_right rf.stage rd.stage) (ShelfModel.Stage.le_joint_left (rf.stage.joint rd.stage) (rS.stage.joint rA.stage)))
  let qS := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_left rS.stage rA.stage) (ShelfModel.Stage.le_joint_right (rf.stage.joint rd.stage) (rS.stage.joint rA.stage)))
  let qA := Reidx.grow (le_trans (ShelfModel.Stage.le_joint_right rS.stage rA.stage) (ShelfModel.Stage.le_joint_right (rf.stage.joint rd.stage) (rS.stage.joint rA.stage)))
  let r : Reidx s0 := rf.comp qf
  have hre_f : pay r.stage (fun k => fv0 (qf k)) = payload D.idx.idxFin := (pay_reidx qf _).trans hfv0
  have h_eq_d : ∀ᶠ k in base r.stage, rd (qd k) = r k :=
    ((rd.comp qd).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have h_eq_S : ∀ᶠ k in base r.stage, rS (qS k) = r k :=
    ((rS.comp qS).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have h_eq_A : ∀ᶠ k in base r.stage, rA (qA k) = r k :=
    ((rA.comp qA).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  let dv : ∀ k, DecidableEq (α (r k)) := fun k => Classical.decEq (α (r k))
  have hdv_pay : pay r.stage dv = payload D.idx.idxDec := by
    rw [← hdv0, ← pay_reidx qd dv0]
    refine geq.mpr (h_eq_d.mono fun k hk => ?_)
    have heq_t : ∀ (i j0 : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j0)),
        i = j0 → (GermKit.D.mk (DecidableEq (α i)) hi : GermKit.D) = GermKit.D.mk (DecidableEq (α j0)) hj := by
      rintro i _ hi hj rfl; rw [Subsingleton.elim hi hj]
    exact heq_t _ _ _ _ hk.symm
  let mkDiag (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    letI := dv k
    Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single (1 : Gate) (xv0 (qS k)))
  have hS_pay : pay r.stage mkDiag = payload (scriptPow D p (d - g)) := by
    change pay r.stage mkDiag = payload (Op.scalar (S := D.S) (K := D.K) (G := Gate) (Op.qScalar D.n p (d - g)))
    rw [← hsx0, ← pay_reidx qS]
    refine geq.mpr (h_eq_S.mono fun k hk => ?_)
    have htr : ∀ (i j0 : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j0)) (c0 : D.K),
        i = j0 →
        (GermKit.D.mk _ (letI := hj; Matrix.diagonal (fun _ : α j0 => MonoidAlgebra.single (1 : Gate) c0)) : GermKit.D) =
        GermKit.D.mk _ (letI := hi; Matrix.diagonal (fun _ : α i => MonoidAlgebra.single (1 : Gate) c0)) := by
      rintro i _ hi hj c0 rfl; rw [Subsingleton.elim hj hi]
    exact htr _ _ _ _ _ hk
  let Av (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    if hk : rA (qA k) = r k then
      Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) (Av0 (qA k)) hk
    else 0
  have hA_pay : pay r.stage Av = payload (Op.qpow D.n p g * A) := by
    rw [← hAv0, ← pay_reidx qA Av0]
    refine geq.mpr (h_eq_A.mono fun k hk => ?_)
    have haux : ∀ (i j0 : Sample) (a : Matrix (α i) (α i) (MonoidAlgebra D.K Gate)) (h : i = j0),
        (GermKit.D.mk _ (Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) a h) : GermKit.D) =
          GermKit.D.mk _ a := by
      rintro i _ a rfl; rfl
    have ht : Av k = Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra D.K Gate)) (Av0 (qA k)) hk := by
      simp only [Av, dite_eq_left hk]
    change GermKit.D.mk _ (Av k) = _; rw [ht]; exact haux _ _ _ hk
  let Pv (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra D.K Gate) :=
    letI : Fintype (α (r k)) := fv0 (qf k)
    letI : DecidableEq (α (r k)) := dv k
    mkDiag k * Av k
  have hP_pay : pay r.stage Pv = payload (scriptPow D p (d - g) * (Op.qpow D.n p g * A)) := by
    letI : HIdx D.S := D.idx
    exact op_mul_pay (S := D.S) (K := D.K) (G := Gate) hre_f hdv_pay hS_pay hA_pay
  have hcoeff (k : Sample) (i j0 : α (r k)) (g0 : Gate) :
      (Pv k i j0).coeff g0 = xv0 (qS k) * (Av k i j0).coeff g0 := by
    letI : Fintype (α (r k)) := fv0 (qf k)
    letI : DecidableEq (α (r k)) := dv k
    change ((Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single (1 : Gate) (xv0 (qS k))) * Av k) i j0).coeff g0 = _
    rw [Matrix.diagonal_mul]
    have h1 : MonoidAlgebra.single (1 : Gate) (xv0 (qS k)) = xv0 (qS k) • (1 : MonoidAlgebra D.K Gate) := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_smul]
    exact smul_eq_mul _ _
  refine (integralAt_iff_pay v hP_pay).mpr ?_
  filter_upwards [(integralAt_iff_pay v hS_pay).mp hpowI, (integralAt_iff_pay v hA_pay).mp h] with k hSk hAk i j0 g0
  rw [hcoeff, map_mul, norm_mul]
  have hx1 : ‖v (xv0 (qS k))‖ ≤ 1 := by
    have := hSk i i 1
    rw [show (mkDiag k i i) = MonoidAlgebra.single (1 : Gate) (xv0 (qS k)) from
      @Matrix.diagonal_apply_eq _ _ (dv k) _ _ i, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_left rfl] at this
    exact this
  exact mul_le_one₀ hx1 (norm_nonneg _) (hAk i j0 g0)

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05fOpExtras

section V05gProbeGood

/-!
Milestone 1 probe-goodness helpers extracted from `V05ViaComplete` so every file stays well under 800 lines.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Conjectures.Bsd.ShaOpsAccessProof

private abbrev V05gProbeGoodFP (K : Type) [Field K] := Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K

theorem op_good_rat (D : Script) {T : D.R} (h : Op.Good D.n T) : Op.Rat D.n T := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h1 : Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K)) := by
    have hsc : Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = scriptPow D ⟨2, Nat.prime_two⟩ 0 :=
      ((scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one).trans
        (script_pow_zero D ⟨2, Nat.prime_two⟩).symm
    rw [hsc]; exact script_good_pow D ⟨2, Nat.prime_two⟩ le_rfl
  refine ⟨1, one_ne_zero, h1, ?_⟩
  rwa [show Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = (1 : D.R) from
    (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one, one_mul]

theorem bop_good_rat (D : Script) {T : D.Bop} (h : ∀ br, Op.Good D.n (T br)) :
    scriptBopRat D T :=
  fun br => op_good_rat D (h br)

theorem cabinet_shrink_eq_imposeSet {D : Script} (C : CabinetFull D) (s : C.menu)
    (p : FeeProbe D) (u : V05gProbeGoodFP D.K) :
    C.shrink s p u = ((C.slot s).base u).imposeSet p.extra ((C.slot s).hot u) ((C.slot s).base u) := by
  unfold CabinetFull.shrink
  split
  · rename_i h
    refine le_antisymm ?_ (fun _ hx => ((Tower.Lat.mem_imposeSet).mp hx).1)
    intro x hx
    refine (Tower.Lat.mem_imposeSet).mpr ⟨hx, fun T hT => ?_⟩
    rw [← h] at hx ⊢
    have hgood : ∀ br, Op.Good D.n (T br) := fun br => (p.okExtra T hT br).1
    exact (C.full s).enf_maps (bop_good_rat D hgood) u
      (script_bop_integralAt_of_good D hgood (VPlaceRep u.2)) hx
  · rfl

theorem op_good_cost_le {D : Script} {T : D.R} (h : Op.Good D.n T) :
    ∃ c : ℝ, 0 ≤ c ∧ Op.cost D.n T ≤ c := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨m, hm⟩ := h.bound
  refine ⟨(2 : ℝ) ^ m, by positivity, ?_⟩
  obtain ⟨jl, lv, hlv⟩ := hy_single_germ (Op.logHouse T)
  obtain ⟨jn, nv, hnv⟩ := hy_single_germ D.n
  let j := jl.joint jn
  let ql := Reidx.grow (ShelfModel.Stage.le_joint_left jl jn)
  let qn := Reidx.grow (ShelfModel.Stage.le_joint_right jl jn)
  have hlv' : Op.logHouse T = germ j (fun k => lv (ql.run k)) :=
    ((germ_reidx ql lv).trans hlv).symm
  have hnv' : hnatToReal D.n = germ j (fun k => (nv (qn.run k) : ℝ)) := by
    rw [← hnv, hnatToReal, hyMap_germ]
    exact (germ_reidx qn (fun k => (nv k : ℝ))).symm
  have h2m : max (2 : Hy ℝ) |(2 : Hy ℝ)| ^ m = germ j (fun _ => (2 : ℝ) ^ m) := by
    have h2 : (0 : Hy ℝ) ≤ (2 : Hy ℝ) := by
      rw [show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm,
        show (2 : Hy ℝ) = germ .first (fun _ => (2 : ℝ)) from (germ_const .first 2).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => by norm_num)
    rw [abs_of_nonneg h2, max_self]
    clear hm hlv' hnv'
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact (germ_const j (1 : ℝ)).symm
    | succ m ih =>
      rw [pow_succ, ih, show (2 : Hy ℝ) = germ j (fun _ => (2 : ℝ)) from (germ_const j 2).symm]
      change hyMap₂ (fun a b : ℝ => a * b) (germ j (fun _ => (2 : ℝ) ^ m)) (germ j (fun _ => (2 : ℝ))) = _
      rw [hyMap₂_germ]
      exact congrArg (germ j) (funext fun _ => (pow_succ (2 : ℝ) m).symm)
  have h0n : (0 : Hy ℝ) ≤ hnatToReal D.n := by
    rw [hnv', show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hpos_n : ∀ᶠ k in base j, (0 : ℝ) < (nv (qn.run k) : ℝ) := by
    by_contra hc
    apply D.fits.large
    refine ⟨0, ?_⟩
    have hev0 : ∀ᶠ k in base j, (nv (qn.run k) : ℝ) ≤ 0 := by
      rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
        le_or_gt (nv (qn.run k) : ℝ) 0) with h0 | h0
      · exact h0
      · exact absurd h0 hc
    rw [abs_of_nonneg h0n, abs_one, pow_zero, one_mul,
      show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j 1).symm, hnv']
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (hev0.mono fun _ hk => hk.trans zero_le_one)
  have hle_hy : Op.logHouse T / hnatToReal D.n ≤ EmbedStd.up ((2 : ℝ) ^ m) := by
    have hlog_le : Op.logHouse T ≤ germ j (fun _ => (2 : ℝ) ^ m) * hnatToReal D.n :=
      (le_abs_self _).trans (by rwa [h2m, abs_of_nonneg h0n] at hm)
    have hup : (EmbedStd.up ((2 : ℝ) ^ m) : Hy ℝ) = germ j (fun _ => (2 : ℝ) ^ m) :=
      (germ_const j ((2 : ℝ) ^ m)).symm
    rw [hlv', hnv'] at hlog_le ⊢
    rw [hup]
    rw [show germ j (fun _ => (2 : ℝ) ^ m) * germ j (fun k => (nv (qn.run k) : ℝ)) =
      germ j (fun k => (2 : ℝ) ^ m * (nv (qn.run k) : ℝ)) from hyMap₂_germ (· * ·) j _ _] at hlog_le
    rw [show germ j (fun k => lv (ql.run k)) / germ j (fun k => (nv (qn.run k) : ℝ)) =
      germ j (fun k => lv (ql.run k) / (nv (qn.run k) : ℝ)) from hyMap₂_germ (· / ·) j _ _]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr
      ((((hyPred₂_iff (fun a b : ℝ => a ≤ b)).mp hlog_le).and hpos_n).mono fun k ⟨h1, h2⟩ =>
        (div_le_iff₀ h2).mpr h1)
  change sSup {a : ℝ | EmbedStd.up a ≤ Op.logHouse T / hnatToReal D.n} ≤ (2 : ℝ) ^ m
  refine csSup_le ?_ fun a ha => ?_
  · obtain ⟨r0, mv0, hr0⟩ := op_exists_pay T
    refine ⟨0, ?_⟩
    change EmbedStd.up (0 : ℝ) ≤ Op.logHouse T / hnatToReal D.n
    have h0log : (0 : Hy ℝ) ≤ Op.logHouse T := by
      rw [logHouse_eq_pay hr0, show (0 : Hy ℝ) = germ r0.stage (fun _ => (0 : ℝ)) from (germ_const r0.stage 0).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr
        (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ h => h.1)
    have hup0 : (EmbedStd.up (0 : ℝ) : Hy ℝ) = (0 : Hy ℝ) := rfl
    rw [hup0]
    exact div_nonneg h0log h0n
  · have htr : (EmbedStd.up a : Hy ℝ) ≤ EmbedStd.up ((2 : ℝ) ^ m) := ha.trans hle_hy
    rw [show (EmbedStd.up a : Hy ℝ) = germ .first (fun _ => a) from (germ_const .first a).symm,
      show (EmbedStd.up ((2 : ℝ) ^ m) : Hy ℝ) = germ .first (fun _ => (2 : ℝ) ^ m) from (germ_const .first _).symm] at htr
    exact ((hyPred₂_iff (fun u v : ℝ => u ≤ v)).mp htr).exists.choose_spec

private theorem bop_single_rat {D : Script} [DecidableEq D.Br] (br : D.Br) {T : D.R} (hT : Op.Rat D.n T) :
    scriptBopRat D (fun g => if g = br then T else 0) :=
  fun g => by
    by_cases hg : g = br
    · subst hg; simpa only [ite_true] using hT
    · simp only [ite_eq_right hg]; exact script_bop_rat_zero D g

theorem plate_full_integral_sep {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Plate D W s) (H : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) {T : D.R} (ht : Op.Good D.n T)
    {w w' : ℝ} (hw : w + Op.cost D.n T ≤ w') :
    (P.sep w).Integral (P.sep w') (P.vert T) := by
  have h : (P.can w).Integral (P.can w') (P.vert T) := H.integral ht w w' hw
  refine WC.Bundle.Integral.modify (A := P.can w) (B := P.can w') P.enf P.enf P.enf_fin P.enf_fin h fun u => ?_
  have hs := P.sync (script_rat_lift D (op_good_rat D ht)) w w' u
  rw [hs.hot]
  exact H.enf_maps (script_rat_lift D (op_good_rat D ht)) u
    (script_bop_integralAt_of_good D (fun _ => ht) (VPlaceRep u.2))

theorem plate_full_rational_act {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Plate D W s) (H : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) {T : D.Bop} (ht : ∀ br, Op.Good D.n (T br)) (w w' : ℝ) :
    (P.can w).Rational (P.can w') (P.act T) := by
  classical
  letI := D.field; letI := D.numberField
  haveI : Fintype D.Br := inferInstance
  choose c hc0 hc using fun br => op_good_cost_le (ht br)
  let cmax : ℝ := Finset.univ.sup' ⟨Classical.arbitrary D.Br, Finset.mem_univ _⟩ c
  have hT_eq : T = ∑ br : D.Br, scriptProj D {br} * scriptLift D (T br) := by
    funext g
    simp only [Finset.sum_apply, Pi.mul_apply, scriptProj, Set.mem_singleton_iff, scriptLift]
    rw [Finset.sum_eq_single g]
    · simp
    · intro br _ hne; simp [Ne.symm hne]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hact_sum (S : Finset D.Br) :
      P.act (∑ br ∈ S, scriptProj D {br} * scriptLift D (T br)) =
        ∑ br ∈ S, (P.pr {br}).comp (P.vert (T br)) := by
    induction S using Finset.induction_on with
    | empty => simpa using baction_act_zero P.toBAction
    | @insert br S hbr ih =>
      rw [Finset.sum_insert hbr, Finset.sum_insert hbr]
      have hterm_rat (g : D.Br) : scriptBopRat D (scriptProj D {g} * scriptLift D (T g)) := by
        have heq : scriptProj D {g} * scriptLift D (T g) = fun g' => if g' = g then T g else 0 := by
          funext g'; simp [scriptProj, scriptLift, Set.mem_singleton_iff]
        rw [heq]; exact bop_single_rat g (op_good_rat D (ht g))
      have hsum_rat : scriptBopRat D (∑ g ∈ S, scriptProj D {g} * scriptLift D (T g)) := by
        clear hbr ih
        induction S using Finset.induction_on with
        | empty => simpa using script_bop_rat_zero D
        | @insert a S' ha ih' =>
          rw [Finset.sum_insert ha]
          intro g
          have h1 := hterm_rat a g
          have h2 := ih' g
          by_cases hg : g = a
          · subst hg
            have h0 : (∑ b ∈ S', scriptProj D {b} * scriptLift D (T b)) g = 0 := by
              rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun b hb => ?_
              have hne : g ≠ b := fun e => ha (e ▸ hb)
              simp [scriptProj, Set.mem_singleton_iff, hne]
            rw [Pi.add_apply, h0, add_zero]; exact h1
          · have h0 : (scriptProj D {a} * scriptLift D (T a)) g = 0 := by
              simp [scriptProj, Set.mem_singleton_iff, hg]
            rw [Pi.add_apply, h0, zero_add]; exact h2
      have hproj_rat (g : D.Br) : scriptBopRat D (scriptProj D {g}) := fun g' => by
        by_cases hg' : g' = g
        · subst hg'; simpa [scriptProj, Set.mem_singleton_iff] using script_bop_rat_one D g'
        · simpa [scriptProj, Set.mem_singleton_iff, hg'] using script_bop_rat_zero D g'
      rw [P.act_add (hterm_rat br) hsum_rat, P.act_mul (hproj_rat br) (script_rat_lift D (op_good_rat D (ht br))), ih]
  let wmid := max (w + cmax) w'
  have hint_sep : (P.sep w).Integral (P.sep wmid) (P.act T) := by
    rw [hT_eq, hact_sum Finset.univ]
    have hsum_int : ∀ S : Finset D.Br,
        (P.sep w).Integral (P.sep wmid) ((∑ br ∈ S, (P.pr {br}).comp (P.vert (T br))) : P.obj.Hom P.obj) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        change (P.sep w).deg ⊤ ≤ ((P.sep w).prod (P.sep wmid)).deg (0 : Stage.Obj.Hom (P.sep w).obj (P.sep wmid).obj).graph + 0
        have hg0 : (0 : Stage.Obj.Hom (P.sep w).obj (P.sep wmid).obj).graph =
            Cut.prod (⊤ : (P.sep w).obj.Cut) (⊥ : (P.sep wmid).obj.Cut) := by
          apply Obj.Cut.ext; rintro ⟨x, y⟩
          rw [Obj.Hom.mem_graph, Cut.mem_prod, Obj.Cut.mem_bot]
          exact ⟨fun h => ⟨Obj.Cut.mem_top, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        have hdp : ((P.sep w).prod (P.sep wmid)).deg (Cut.prod (⊤ : (P.sep w).obj.Cut) (⊥ : (P.sep wmid).obj.Cut)) =
            (P.sep w).deg ⊤ + (P.sep wmid).deg ⊥ :=
          (P.sep w).deg_prod (P.sep wmid) ⊤ ⊥
        rw [add_zero, hg0]
        exact le_of_eq (by erw [hdp, (P.sep wmid).deg_bot, add_zero])
      | @insert br S hbr ih =>
        rw [Finset.sum_insert hbr]
        have hcle : Op.cost D.n (T br) ≤ cmax :=
          (hc br).trans (Finset.le_sup' c (Finset.mem_univ br))
        have hwle : w + Op.cost D.n (T br) ≤ wmid := by
          linarith [le_max_left (w + cmax) w']
        have hterm : (P.sep w).Integral (P.sep wmid) ((P.pr {br}).comp (P.vert (T br))) :=
          WC.Bundle.Integral.comp (H.integral_pr br wmid) (plate_full_integral_sep P H (ht br) hwle)
        exact WC.Bundle.Integral.add hterm ih
    exact hsum_int Finset.univ
  have hrat_sep : (P.sep w).Rational (P.sep w') (P.act T) := by
    have hiff := WC.Bundle.rational_modify_iff (A := P.can wmid) (B := P.can w')
      (L := P.enf) (K := P.enf) (h := P.enf_fin) (i := P.enf_fin) (f := P.obj.id)
    have hid : (P.sep wmid).Rational (P.sep w') P.obj.id := hiff.mpr (plate_rational_id P wmid w')
    exact hid.comp ⟨_, hint_sep⟩
  exact (WC.Bundle.rational_modify_iff (A := P.can w) (B := P.can w')
    (L := P.enf) (K := P.enf) (h := P.enf_fin) (i := P.enf_fin) (f := P.act T)).mp hrat_sep

theorem op_good_of_pay_diag01 {D : Script} {M : Op D.S D.K Gate}
    {r : Reidx (obj_single_tok D.S).choose}
    {dv : ∀ k, DecidableEq ((obj_single_tok D.S).choose_spec.choose (r k))}
    {p : ∀ k, (obj_single_tok D.S).choose_spec.choose (r k) → Prop}
    (hM : pay r.stage (fun k =>
      letI := dv k
      Matrix.diagonal (fun x : (obj_single_tok D.S).choose_spec.choose (r k) =>
        @ite (MonoidAlgebra D.K Gate) (p k x) (Classical.propDecidable _) 1 0)) = payload M) :
    Op.Good D.n M := by
  classical
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  let mv (k : Sample) : Matrix ((obj_single_tok D.S).choose_spec.choose (r k))
      ((obj_single_tok D.S).choose_spec.choose (r k)) (MonoidAlgebra D.K Gate) :=
    letI := dv k
    Matrix.diagonal (fun x : (obj_single_tok D.S).choose_spec.choose (r k) =>
      @ite (MonoidAlgebra D.K Gate) (p k x) (Classical.propDecidable _) 1 0)
  have hM' : pay r.stage mv = payload M := hM
  refine ⟨⟨{1}, Set.finite_singleton 1, ?_⟩, ?_, ?_⟩
  · refine (supported_iff_pay hM').mpr (Eventually.of_forall fun k i j0 g hg => ?_)
    by_cases hij : i = j0
    · subst hij
      rw [show mv k i i = @ite (MonoidAlgebra D.K Gate) (p k i) (Classical.propDecidable _) 1 0 from
        @Matrix.diagonal_apply_eq _ _ (dv k) _ _ i] at hg
      by_cases hpi : p k i
      · rw [ite_eq_left hpi] at hg
        change (MonoidAlgebra.single (1 : Gate) (1 : D.K)).coeff g ≠ 0 at hg
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
        by_contra hne
        exact hg (ite_eq_right (Ne.symm hne))
      · rw [ite_eq_right hpi] at hg
        exact absurd (by change (0 : D.K) = 0; rfl) hg
    · rw [show mv k i j0 = 0 from @Matrix.diagonal_apply_ne _ _ (dv k) _ _ i j0 hij] at hg
      exact absurd (by change (0 : D.K) = 0; rfl) hg
  · refine (integral_iff_pay hM').mpr (Eventually.of_forall fun k i j0 g => ?_)
    by_cases hij : i = j0
    · subst hij
      rw [show mv k i i = @ite (MonoidAlgebra D.K Gate) (p k i) (Classical.propDecidable _) 1 0 from
        @Matrix.diagonal_apply_eq _ _ (dv k) _ _ i]
      by_cases hpi : p k i
      · rw [ite_eq_left hpi]
        change IsIntegral ℤ ((MonoidAlgebra.single (1 : Gate) (1 : D.K)).coeff g)
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hg : g = 1
        · subst hg; rw [ite_eq_left rfl]; exact isIntegral_one
        · rw [ite_eq_right (Ne.symm hg)]; exact isIntegral_zero
      · rw [ite_eq_right hpi]
        change IsIntegral ℤ (0 : D.K); exact isIntegral_zero
    · rw [show mv k i j0 = 0 from @Matrix.diagonal_apply_ne _ _ (dv k) _ _ i j0 hij]
      change IsIntegral ℤ (0 : D.K); exact isIntegral_zero
  · refine ⟨0, ?_⟩
    have hlog := logHouse_eq_pay hM'
    have hlog0 : Op.logHouse M = 0 := by
      rw [hlog, show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
      refine germ_eq.mpr (Eventually.of_forall fun k => ?_)
      apply le_antisymm
      · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, fun i j0 g w => ?_⟩
        rw [Real.exp_zero]
        by_cases hij : i = j0
        · subst hij
          rw [show mv k i i = @ite (MonoidAlgebra D.K Gate) (p k i) (Classical.propDecidable _) 1 0 from
            @Matrix.diagonal_apply_eq _ _ (dv k) _ _ i]
          by_cases hpi : p k i
          · rw [ite_eq_left hpi]
            change ‖w ((MonoidAlgebra.single (1 : Gate) (1 : D.K)).coeff g)‖ ≤ 1
            rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
            by_cases hg : g = 1
            · subst hg; rw [ite_eq_left rfl, map_one, norm_one]
            · rw [ite_eq_right (Ne.symm hg), map_zero, norm_zero]; norm_num
          · rw [ite_eq_right hpi]
            change ‖w (0 : D.K)‖ ≤ 1; rw [map_zero, norm_zero]; norm_num
        · rw [show mv k i j0 = 0 from @Matrix.diagonal_apply_ne _ _ (dv k) _ _ i j0 hij]
          change ‖w (0 : D.K)‖ ≤ 1; rw [map_zero, norm_zero]; norm_num
      · exact Real.sInf_nonneg fun _ h => h.1
    rw [hlog0, abs_zero]
    exact mul_nonneg (by positivity) (abs_nonneg _)

theorem cabinet_good_shrunk_probe {D : Script} (C : CabinetFull D) (s : C.menu)
    (p : FeeProbe D) (w : ℝ) :
    (C.shrunk s p w).Good (C.probe s p) := by
  classical
  have hg1 : (C.shrunk s p w).Good (C.probe s p) ↔ ((C.slot s).can w).Good (C.probe s p) :=
    ((C.shrunk s p w).good_iff _).trans (((C.slot s).can w).good_iff _).symm
  refine hg1.mpr ((plate_good_can (C.slot s) w).mpr ?_)
  refine (plate_full_rational_act (C.slot s) (C.full s) (fun br => (p.okA br).1) 0 0).map ?_
  unfold CabinetFull.web
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction ((C.slot s).can 0).good_bot
    (fun _ hx _ hy => hx.sup hy) (fun i _ => ?_)
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  let pt := obj_single_tok D.S
  let st := pt.choose
  let α := pt.choose_spec.choose
  have hS : D.S.token = GermKit.g st α := pt.choose_spec.choose_spec
  have hH : (HFin (std p.N)).token = GermKit.g st (fun _ => Fin p.N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hD : (DecEqObj D.S).token = GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS]; rfl
  have hF : (Arr D.S (HFin (std p.N))).token = GermKit.g st (fun k => α k → Fin p.N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS, hH]; rfl
  let pd := exists_pay ((tok_payload (HIdx.idxDec (I := D.S))).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload p.block).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  have hblk_good : ∀ (M : D.R),
      pay r1.stage (fun k =>
        @Matrix.diagonal (α (r1 k)) (MonoidAlgebra D.K Gate) (dv (rf k)) _ (fun x =>
          @ite (MonoidAlgebra D.K Gate) (fv k x = i) (Classical.propDecidable _) 1 0)) = payload M →
      Op.Good D.n M := fun _ hM =>
    op_good_of_pay_diag01 (r := r1) (dv := fun k => dv (rf k)) (p := fun k x => fv k x = i) hM
  refine (plate_full_rational_act (C.slot s) (C.full s) (fun _ => hblk_good _ ?_) 0 0).map
    (cabinet_good_suffix C s (p.thinner i))
  change pay r1.stage _ = payload (fromPayload _ _ _)
  rw [payload_fromPayload]
  refine pay_eq.mpr (Eventually.of_forall fun k => ?_)
  have hdiag : ∀ (d1 d2 : DecidableEq (α (r1 k))) (f1 f2 : α (r1 k) → MonoidAlgebra D.K Gate),
      (∀ x, f1 x = f2 x) →
      @Matrix.diagonal (α (r1 k)) (MonoidAlgebra D.K Gate) d1 _ f1 =
      @Matrix.diagonal (α (r1 k)) (MonoidAlgebra D.K Gate) d2 _ f2 := by
    intro d1 d2 f1 f2 hf
    have : d1 = d2 := Subsingleton.elim _ _
    subst this
    exact congrArg (@Matrix.diagonal _ _ d1 _) (funext hf)
  refine hdiag _ _ _ _ fun x => ?_
  by_cases h1 : fv k x = i
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05gProbeGood

section V05ViaComplete

/-!
Milestone 1 (`BlockViaComplete`): Via/* proving `Conjectures.Bsd.ShaInitialV2.W7b.BlockViaComplete`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.ShaInitialV2.W7b
open Conjectures.Bsd.ShaOpsAccessProof

namespace Conjectures.Bsd.ShaOpsAccessProof

private abbrev FP (K : Type) [Field K] := Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K
private abbrev St := Conjectures.Bsd.ShaAvImpossibleV1.Stage

/-! ## 1. `Plate` and `FitsCabinet` Helpers (`Via/Fit.lean`) -/

theorem plate_deg_mono_width
    {D : Script} {W : WC (scriptWt D)} [W.Sound] {t : Stamp} (B : Plate D W t)
    {w w' : ℝ} (h : w ≤ w') (X : B.obj.Cut) : (B.can w).deg X ≤ (B.can w').deg X :=
  ((plate_integral_id B h).map_inj (fun _ _ h => h) X).trans_eq
    (congrArg _ (Obj.Hom.id_map X))

section FitSec
variable {D : Script} {I : Type} {s : ScoreScale I}
variable {A : I → CabinetFull D} {M : Menu}

abbrev fitAtI (f : FitsCabinet s A M) (t : M) (i : I) :=
  Conjectures.Bsd.ShaInitialV2.W7b.requestAt f.sub t i

abbrev fitSlot (f : FitsCabinet s A M) (t : M) (i : I) : Plate D (A i).W t.val :=
  (A i).slot (fitAtI f t i)

theorem fit_surj_ge (f : FitsCabinet s A M) (t : M) (w : ℝ) :
    ∃ w' ≥ w, ∀ᶠ i in s.filter, Function.Surjective ((A i).ev (fitAtI f t i) w') := by
  obtain ⟨u, hu⟩ := f.surj t
  exact ⟨max w u, le_max_left ..,
    hu.mono fun i hi => cabinet_ev_surjective_mono (A i) (fitAtI f t i) (le_max_right w u) hi⟩

theorem fit_reads_mass (f : FitsCabinet s A M) (t : M) {r : ℝ}
    (h : s.Reads (fun i => (A i).ordinary (fitAtI f t i)) r) (w : ℝ) :
    s.Reads (fun i => ((fitSlot f t i).can w).mass)
      (r + (w - t.val.width) * (t.val.rate * t.val.width)) :=
  (h.add (((f.reads_slot t).const_mul _).const_mul _)).congr fun i =>
    (plate_mass_width (fitSlot f t i) t.val.width w).symm

theorem fit_fits_slot (f : FitsCabinet s A M) (t : M) (w : ℝ) :
    s.FitsBundle (fun i => (fitSlot f t i).can w) where
  vol := (f.reads_slot t).bound
  mass := (fit_reads_mass f t (f.fee_bound t).reads w).bound
  upper := by
    obtain ⟨w', hw', surj⟩ := fit_surj_ge f t w
    exact ⟨_, (fit_reads_mass f t (f.fee_bound t).reads w').bound, surj.mono fun i hi X =>
      (plate_deg_mono_width (fitSlot f t i) hw' X).trans
        (cabinet_deg_le_mass (A i) (fitAtI f t i) w' hi X)⟩

theorem fit_fits_V (f : FitsCabinet s A M) (w : ℝ) :
    s.FitsBundle (fun i => (A i).V w) where
  vol := (f.reads_V w).bound
  mass := s.bound_zero.congr fun i => ((A i).neutral w).mass.symm
  upper := ⟨_, s.bound_zero, .of_forall fun i X => ((A i).neutral w).le X⟩

end FitSec

/-! ## 2. Local Power Response Through Tower Links (`Via/Flow.lean`) -/

section FlowLinkSec
variable {I : Type} {s : ScoreScale I} {C : I → St} {D : St}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
variable {X : TowerFam M} {x : Tower N}
variable {l : S.TLink X x}
variable {F : ∀ i, (X i).Flow} {F' : x.Flow}

theorem tlink_join_shift {L : X.Lats} {L' : x.Lat} (h : l.Join L L')
    (maps : ∀ a, l.Maps l (fun i => (F i).act a) (F'.act a)) (t : ℝ) :
    l.Join (fun i => (F i).shift t (L i)) (F'.shift t L') := by
  obtain ⟨a, ha⟩ := ((maps t).bounded.sends h.bound h.bound).exists
  obtain ⟨b, hb⟩ := ((maps (-t)).bounded.sends h.bound h.bound).exists
  have bd : l.Bound (fun i => (F i).shift t (L i)) := by
    refine (h.bound.down (-b)).between (h.bound.down a) ?_
      (ha.mono fun i => (flow_shift_le (F i)).mpr)
    filter_upwards [hb] with i hi
    have hh := hi.down (-b)
    simp only [Lat.down_down, add_neg_cancel, Lat.down_zero] at hh
    exact fun _ hx => hh hx
  refine StagePortal.Swing.TLink.join_iff.mpr ⟨bd, le_antisymm ?_ ?_⟩
  · intro y hy
    exact (maps (-t)).sends bd.join h (.of_forall fun _ _ hy => hy) hy
  · exact (flow_shift_le F').mpr ((maps t).sends h bd.join (.of_forall fun i => flow_sends_shift (F i) ..))

theorem tlink_reads_response
    (maps : ∀ a, l.Maps l (fun i => (F i).act a) (F'.act a))
    {U : X.Subs} (h : ∀ᶠ i in s.filter, flowStable (F i) (U i))
    (h' : flowStable F' (l.sub U)) :
    s.Reads (fun i => (M i).unit * (F i).response (U i)) (N.unit * F'.response (l.sub U)) := by
  have e := l.join_root.reads_sub_idx (tlink_join_shift l.join_root maps 1) U
  rw [flow_idx_shift_one F' h'] at e
  exact e.congr' (h.mono fun i hi => congrArg _ (flow_idx_shift_one (F i) hi _))

end FlowLinkSec

/-! ## 3. `ViaSlot` (`Via/Board.lean`, `Via/Plate.lean`) -/

section BoardSec
variable {D : Script} {I : Type} {s : ScoreScale I}
variable {W : I → WC (scriptWt D)} [∀ i, (W i).Sound] {R : WC (scriptWt D)}
variable {t : Stamp}

theorem via_enf_fin (B : ∀ i, Plate D (W i) t) :
    ∀ᶠ u : FP D.K in cofinite, ∀ i, (B i).enf u = (B i).base u := by
  letI := D.field; letI := D.numberField
  rw [cofinite_finPlace]
  exact (cofinite_unram D.K).mono fun _ h _ i => plate_enf_eq (B i) h

theorem via_exists_div {T : D.Bop} (h : scriptBopRat D T) (u : FP D.K) :
    ∃ d : ℝ, 0 ≤ d ∧ Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D (scriptLift D (scriptPow D u.1 d) * T) (VPlaceRep u.2) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  choose g hg0 hg using fun br => op_rat_exists_divAt D.fits (h br) u.1
  obtain ⟨d, hb⟩ := (Set.finite_range g).bddAbove
  refine ⟨max d 0, le_max_right _ _, fun br => ?_⟩
  have hgle : g br ≤ max d 0 := (hb (Set.mem_range_self br)).trans (le_max_left _ _)
  have hdiv := op_divAt_mono D (D.emb (VPlaceRep u.2) br) hgle (hg br (D.emb (VPlaceRep u.2) br))
  change Op.IntegralAt (D.emb (VPlaceRep u.2) br) (Op.qpow D.n u.1 (-(-max d 0)) * T br) at hdiv
  rwa [neg_neg] at hdiv

structure ViaSlot (P : WCPortal s W R) (B : ∀ i, Plate D (W i) t) where
  full (i) : Conjectures.Bsd.ShowCurtain.PlateFullFixed D (B i)
  F : R.Face
  c : P.cold.Link (fun i => (B i).obj) F.obj
  h (u) : (P.swing u).TLink (fun i => (B i).loc u) (F.loc u)
  ready (w) : P.frame.Ready (fun i => (B i).can w) F c h

theorem via_has_slot (P : WCPortal s W R) (B : ∀ i, Plate D (W i) t)
    (full : ∀ i, Conjectures.Bsd.ShowCurtain.PlateFullFixed D (B i)) (fit : ∀ w, s.FitsBundle (fun i => (B i).can w)) :
    Nonempty (ViaSlot P B) := by
  obtain ⟨F, c, h, e⟩ := P.frame.has (fit 0)
  exact ⟨full, F, c, h, fun w => ⟨fit w, e.join, e.track⟩⟩

namespace ViaSlot
variable {P : WCPortal s W R} {B : ∀ i, Plate D (W i) t} (L : ViaSlot P B)

theorem join (u : FP D.K) : (L.h u).Join (fun i => (B i).base u) (L.F.base u) :=
  (L.ready 0).join u

def enf (u : FP D.K) := (L.h u).lat (fun i => (B i).enf u)

theorem join_enf (u : FP D.K) : (L.h u).Join (fun i => (B i).enf u) (L.enf u) := by
  have b := (L.join u).bound
  refine StagePortal.Swing.TLink.Bound.join (b.between (b.down (-t.ram D u.1))
    (.of_forall fun i => (B i).le_enf u) (.of_forall fun i => ?_))
  simpa only [Lat.down_down, add_neg_cancel, Lat.down_zero] using
    Lat.down_mono (-t.ram D u.1) ((B i).ram u)

def action : BAction D L.F.obj where
  act T := L.c.map L.c (fun i => (B i).act T)
  act_one := (congrArg _ (funext fun i => (B i).act_one)).trans L.c.map_id
  act_add h k := (congrArg _ (funext fun i => (B i).act_add h k)).trans (L.c.map_add L.c _ _)
  act_mul h k := (congrArg _ (funext fun i => (B i).act_mul h k)).trans
    (L.c.map_comp L.c L.c _ _)

def hot (u : FP D.K) (T : D.Bop) := (L.h u).map (L.h u) (fun i => (B i).hot u T)

theorem maps (u : FP D.K) {T : D.Bop} (ht : scriptBopRat D T) :
    (L.h u).Maps (L.h u) (fun i => (B i).hot u T) (L.hot u T) := by
  obtain ⟨d, _, hd⟩ := via_exists_div ht u
  have b := (L.join u).bound
  have hmul_rat : ∀ d' : ℝ, scriptBopRat D (scriptLift D (scriptPow D u.1 (-d')) * T) :=
    fun d' => script_bop_rat_pow_mul_left D u.1 (-d') ht
  exact (StagePortal.Swing.TLink.bounded_of_sends b (b.down (t.lo u.1 (-d) - t.ram D u.1))
    (.of_forall fun i =>
      plate_full_sends_lo (B i) (L.full i) ht hmul_rat (by simpa only [neg_neg] using hd))).maps

variable [R.Sound]

def board : Board D R t where
  toFace := L.F
  toBAction := L.action
  coat w := P.coat (L.ready w)
  enf := L.enf
  enf_fin := (via_enf_fin B).mono fun u hu => (L.join_enf u).eq (L.join u) (.of_forall hu)
  hot := L.hot
  sync h w w' u := (P.pair (L.ready w) (L.ready w')).sync (L.maps u h)
    (.of_forall fun i => (B i).sync h w w' u)
  pow_pos u _ hd := (L.maps u (script_bop_rat_pow D u.1 _)).sends
    (L.join u) (L.join u) (.of_forall fun i => (B i).pow_pos u hd)
  pow_lo u d := (L.maps u (script_bop_rat_pow D u.1 d)).sends
    (L.join u) ((L.join u).down _) (.of_forall fun i => (B i).pow_lo u d)

theorem stable (X : ∀ i, (B i).obj.Cut) (hx : ∀ᶠ i in s.filter, (B i).Stable (X i)) :
    L.board.Stable (L.c.cut X) :=
  fun q d =>
    (L.c.cut_map L.c (fun i => (B i).vert (scriptPow D q d)) X).symm.trans_le
      (L.c.cut_mono' (hx.mono fun _ hi => hi q d))

theorem reads_rate (u : FP D.K) (X : ∀ i, (B i).obj.Cut)
    (hx : ∀ᶠ i in s.filter, (B i).Stable (X i)) :
    s.Reads (fun i => boardRate (B i).toBoard u (X i)) (boardRate L.board u (L.c.cut X)) := by
  let U := fun i => (B i).red u (X i)
  have red : (L.h u).sub U = L.board.red u (L.c.cut X) := (L.ready 0).track u X
  have h' : flowStable (boardFlow L.board u) ((L.h u).sub U) :=
    red.symm ▸ board_stable_red L.board u (L.stable X hx)
  have hr := tlink_reads_response (F := fun i => boardFlow (B i).toBoard u)
    (F' := boardFlow L.board u)
    (fun a => L.maps u (script_bop_rat_pow D u.1 a))
    (hx.mono fun i => board_stable_red (B i).toBoard u) h'
  rw [red, R.unit, one_mul] at hr
  exact hr.congr fun i => by rw [(W i).unit, one_mul]; rfl

theorem cal (X : ∀ i, (B i).obj.Cut) (hx : ∀ᶠ i in s.filter, (B i).Cal (X i)) :
    L.board.Cal (L.c.cut X) := by
  have h := hx.mono fun _ hi => hi.stable
  refine ⟨L.stable X h, fun u => ⟨boardFlow L.board u, fun _ => rfl, ?_⟩⟩
  have hcongr : ∀ᶠ i in s.filter,
      boardRate (B i).toBoard u (X i) = t.rate * AR.len (X i) :=
    hx.mono fun i hi => by
      obtain ⟨Fl, hFl_act, hFl_resp⟩ := hi.eq u
      have hshift_eq : Fl.shift 1 0 = (boardFlow (B i).toBoard u).shift 1 0 := by
        apply Tower.Lat.ext; intro y
        exact show Fl.act (-1) y ∈ (0 : ((B i).loc u).Lat) ↔ (B i).power u (-1) y ∈ (0 : ((B i).loc u).Lat) from
          hFl_act (-1) ▸ Iff.rfl
      have heq_f : boardRate (B i).toBoard u (X i) = Fl.response ((B i).red u (X i)) := by
        unfold boardRate Tower.Flow.response
        exact congrArg (fun K => ((B i).red u (X i)).idx 0 K) hshift_eq.symm
      exact heq_f.trans hFl_resp
  exact ((L.reads_rate u X h).congr' hcongr).unique ((L.c.reads_len X).const_mul _)

def plate : Plate D R t where
  toBoard := L.board
  calibrated := L.c.cut_top ▸ L.cal _ (.of_forall fun i => (B i).calibrated)
  fee_id w w' := L.c.map_id ▸ (P.pair (L.ready w) (L.ready w')).fee
    ((L.c.reads_vol.const_mul _).const_mul _)
    (.of_forall fun i => (B i).fee_id w w')
  fee_pow q w w' d hd hw := (P.pair (L.ready w) (L.ready w')).integral
    (.of_forall fun i => (B i).fee_pow q w w' d hd hw)
  pow_other u _ hq d := (L.maps u (script_bop_rat_pow D _ d)).sends
    (L.join u) (L.join u) (.of_forall fun i => (B i).pow_other u hq d)
  le_enf u := (L.h u).mono (L.join u) (L.join_enf u) (.of_forall fun i => (B i).le_enf u)
  ram u := (L.h u).mono ((L.join_enf u).down _) (L.join u) (.of_forall fun i => (B i).ram u)

abbrev pass (w : ℝ) : P.frame.Pass (fun i => (B i).can w) (L.plate.can w) L.c L.h :=
  P.pass (L.ready w)

def sepAlter (w : ℝ) : (L.pass w).Alter where
  upper i := (B i).enf
  lower := L.enf
  join := L.join_enf
  fin := via_enf_fin B

theorem plate_full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D L.plate where
  rank_vert {T} hp ht := by
    let f := fun i => (B i).vert T
    have hr := L.c.reads_len (fun i => (f i).range)
    rw [L.c.cut_range L.c f] at hr
    exact (hr.congr fun i => (L.full i).rank_vert hp ht).unique (L.c.reads_vol.mul_const _)
  integral h w w' hc :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i => (L.full i).integral h w w' hc)
  integral_pr σ w :=
    ((P.pair (L.ready w) (L.ready w)).modify (L.sepAlter w) (L.sepAlter w)).integral
      (.of_forall fun i => (L.full i).integral_pr σ w)
  enf_maps h u hi := (L.maps u h).sends (L.join_enf u) (L.join_enf u)
    (.of_forall fun i => (L.full i).enf_maps h u hi)
  base_maps h u hi hb := (L.maps u h).sends (L.join u) (L.join u)
    (.of_forall fun i => (L.full i).base_maps h u hi hb)

end ViaSlot
end BoardSec

/-! ## 4. `ViaReceive` (`Via/{SquareFull,Ordinary,Extra,Complete}.lean`) -/

section ReceiveSec
variable {I : Type} {D : Script} {s : ScoreScale I} {A : I → CabinetFull D} {M : Menu}
variable {R : WC (scriptWt D)}

structure ViaReceive (P : WCPortal s (fun i => (A i).W) R) (f : FitsCabinet s A M) where
  slot (t : M) : ViaSlot P (fitSlot f t)
  F (w : ℝ) : R.Face
  v (w : ℝ) : P.cold.Link (fun i => ((A i).V w).obj) (F w).obj
  h (w : ℝ) (u : FP D.K) : (P.swing u).TLink (fun i => ((A i).V w).loc u) ((F w).loc u)
  ready (w : ℝ) : P.frame.Ready (fun i => (A i).V w) (F w) (v w) (h w)

theorem via_has_receive (P : WCPortal s (fun i => (A i).W) R) (f : FitsCabinet s A M) :
    Nonempty (ViaReceive P f) := by
  choose F v h e using fun w => P.frame.has (fit_fits_V f w)
  exact ⟨fun t => (via_has_slot P _ (fun i => (A i).full _) (fit_fits_slot f t)).some, F, v, h, e⟩

namespace ViaReceive
variable {P : WCPortal s (fun i => (A i).W) R} {f : FitsCabinet s A M}
variable (L : ViaReceive P f)

abbrev c (t : M) := (L.slot t).c

def rhot (t r : M) (u : FP D.K) := ((L.slot t).h u).map ((L.slot r).h u)
  (fun i => (A i).rhot (fitAtI f t i) (fitAtI f r i) u)

theorem maps {t r : M} (h : r.val.Thin t.val) (u : FP D.K) :
    ((L.slot t).h u).Maps ((L.slot r).h u)
      (fun i => (A i).rhot (fitAtI f t i) (fitAtI f r i) u) (L.rhot t r u) :=
  (StagePortal.Swing.TLink.bounded_of_sends ((L.slot t).join u).bound ((L.slot r).join u).bound
    (.of_forall fun i => (A i).rhot_base h u)).maps

variable [R.Sound]

def square : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D where
  W := R
  menu := M
  slot t := (L.slot t).plate
  full t := (L.slot t).plate_full
  V w := (P.coat (L.ready w)).bundle
  neutral w := (P.pass (L.ready w)).semistable (fun i => (A i).neutral w)
  ev t w := (L.v w).map (L.c t) (fun i => (A i).ev (fitAtI f t i) w)
  send T w w' := (L.v w).map (L.v w') (fun i => (A i).send T w w')
  res t r := (L.c t).map (L.c r) (fun i => (A i).res (fitAtI f t i) (fitAtI f r i))
  rhot := L.rhot
  V_vol w := (L.v w).reads_vol.unique (f.reads_V w)
  slot_vol t := (L.c t).reads_vol.unique (f.reads_slot t)
  surj t :=
    let ⟨w, h⟩ := f.surj t
    ⟨w, (L.v w).surjective' (L.c t) h⟩
  inj t w h := (L.v w).injective (L.c t) (fun i => (A i).inj _ h)
  ev_integral t w :=
    (P.pair (L.ready w) ((L.slot t).ready w)).integral
      (.of_forall fun i => (A i).ev_integral _ w)
  send_integral h w w' hw :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i => (A i).send_integral h hw)
  ev_send t _ h w w' hw := (L.v w).map_square (L.v w') (L.c t) (L.c t)
    (fun i => (A i).ev_send _ h hw)
  radix q d w w' hd hw e := (L.v d).range_inf_range (L.v w) (L.v w')
    (fun i => (A i).radix q hd hw e)
  res_ev {t r} h w := (L.v w).map_triangle (L.c t) (L.c r) (fun i => (A i).res_ev h w)
  res_act {t r} h _ ht := (L.c t).map_square (L.c t) (L.c r) (L.c r)
    (fun i => (A i).res_act h ht)
  rsync {t r} h w w' u := (P.pair ((L.slot t).ready w) ((L.slot r).ready w')).sync
    (L.maps h u) (.of_forall fun i => (A i).rsync h w w' u)
  rhot_base {t r} h u := (L.maps h u).sends ((L.slot t).join u) ((L.slot r).join u)
    (.of_forall fun i => (A i).rhot_base h u)
  rhot_enf {t r} h u := (L.maps h u).sends ((L.slot t).join_enf u) ((L.slot r).join_enf u)
    (.of_forall fun i => (A i).rhot_enf h u)

theorem bias_mono (t : M) {w w' : ℝ} (h : w ≤ w') :
    ((L.slot t).pass w).bias ≤ ((L.slot t).pass w').bias := by
  let q := (L.slot t).pass w'
  obtain ⟨X, cut, hx⟩ := ((L.slot t).pass w).relax.attain (t := 0) (WC.Bundle.deg_bot ((L.slot t).plate.can w))
  rw [zero_add] at hx
  have cmp (i) := plate_deg_mono_width (fitSlot f t i) h (X i)
  obtain ⟨r, hr⟩ := BundleFam.exists_scores
    (A := fun i => (fitSlot f t i).can w') (X := X) q.fits hx.2.bound
    (hx.1.mono fun i hi => hi.price.symm.trans_le (cmp i))
  refine le_trans (hx.le hr.2 (hr.1.mono fun i hi => (cmp i).trans_eq hi.price)) ?_
  have e := q.relax.lower ⟨X, cut, hr⟩
  have hbot : ((L.slot t).plate.can w').deg ⊥ = ((0 : ℝ) : WithBot ℝ) :=
    WC.Bundle.deg_bot ((L.slot t).plate.can w')
  erw [hbot] at e
  exact sub_nonpos.mp (WithBot.coe_le_coe.mp e)

abbrev toll (t : M) : ℝ := ((L.slot t).pass t.val.width).bias

theorem ordinary_le (t : M) {r : ℝ} (h : s.Reads (fun i => (A i).ordinary (fitAtI f t i)) r) :
    L.square.ordinary t + L.toll t ≤ r := by
  obtain ⟨w, hw, surj⟩ := fit_surj_ge f t t.val.width
  apply le_trans (add_le_add le_rfl (L.bias_mono t hw))
  apply le_of_add_le_add_right (a := (w - t.val.width) * plateCapacity (L.square.slot t))
  unfold CabinetFull.ordinary
  have hm := plate_mass_width (L.square.slot t) t.val.width w
  have hv : plateCapacity (L.square.slot t) = t.val.rate * t.val.width := by
    unfold plateCapacity; exact congrArg (t.val.rate * ·) (L.square.slot_vol t)
  have h1 : ((L.square.slot t).can t.val.width).mass + ((L.slot t).pass w).bias +
      (w - t.val.width) * plateCapacity (L.square.slot t) =
      ((L.square.slot t).can w).mass + ((L.slot t).pass w).bias := by linarith
  rw [h1, hv]
  exact ((L.slot t).pass w).mass_le (fit_reads_mass f t h w)
    (surj.mono fun i hi X => cabinet_deg_le_mass (A i) (fitAtI f t i) w hi X)

theorem cut_suffix (t : M) {r : Option Stamp} (h : FeeAvailable M t.val r) :
    (L.c t).cut (fun i => (A i).suffix (fitAtI f t i) r) = L.square.suffix t r := by
  cases r with
  | none => exact (L.c t).cut_top
  | some r =>
    obtain ⟨hr, ht⟩ := h r rfl
    let z : M := ⟨r, hr⟩
    refine (congrArg _ (funext fun i => cabinet_suffix_some (A i) (fitAtI f t i)
      (v := fitAtI f z i) ht)).trans ?_
    exact ((L.c t).cut_ker (L.c z) _).trans (cabinet_suffix_some L.square.toCabinetFull t (v := z) ht).symm

theorem cut_web (t : M) (p : FeeProbe D) (h : Fee.Valid M ⟨t.val, some p⟩) :
    (L.c t).cut (fun i => (A i).web (fitAtI f t i) p.block p.thinner) =
      L.square.web t p.block p.thinner := by
  unfold CabinetFull.web
  refine ((L.c t).cut_iSup _).trans (iSup_congr fun j => ?_)
  exact ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_suffix t (fee_valid_thinner h j)))

theorem cut_probe (t : M) (p : FeeProbe D) (h : Fee.Valid M ⟨t.val, some p⟩) :
    (L.c t).cut (fun i => (A i).probe (fitAtI f t i) p) = L.square.probe t p :=
  ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_web t p h))

theorem join_shrink (t : M) (p : FeeProbe D) (u : FP D.K) :
    ((L.slot t).h u).Join (fun i => (A i).shrink (fitAtI f t i) p u)
      (L.square.shrink t p u) := by
  have heq_i (i : I) := cabinet_shrink_eq_imposeSet (A i) (fitAtI f t i) p u
  have heq_sq := cabinet_shrink_eq_imposeSet L.square.toCabinetFull t p u
  simp_rw [heq_i, heq_sq]
  exact ((L.slot t).join u).imposeSet ((L.slot t).join u)
    (fun T h => (L.slot t).maps u (bop_good_rat D fun br => (p.okExtra T h br).1))

theorem relax_shrink (t : M) (p : FeeProbe D) :
    Relax
      (BundleFam.Cap (fun i => (A i).shrunk (fitAtI f t i) p t.val.width) (L.c t))
      (L.square.shrunk t p t.val.width).deg
      (L.toll t) :=
  let z : ((L.slot t).pass t.val.width).Alter :=
    ⟨_, _, L.join_shrink t p, (via_enf_fin (fitSlot f t)).mono fun _ hu i =>
      (A i).shrink_eq _ _ (hu i)⟩
  z.recover

theorem extra_le (t : M) (p : FeeProbe D) (hp : Fee.Valid M ⟨t.val, some p⟩) {b : ℝ}
    (hb : s.Reads (fun i => (A i).extra (fitAtI f t i) p) b) :
    L.square.extra t p ≤ b := by
  obtain ⟨r, hr⟩ : ∃ r, s.Reads (fun i => (A i).ordinary (fitAtI f t i)) r :=
    ⟨_, (f.fee_bound t).reads⟩
  have h := (L.relax_shrink t p).lower (t := r - b)
    ⟨_, L.cut_probe t p hp,
     .of_forall (fun i => cabinet_good_shrunk_probe (A i) (fitAtI f t i) p t.val.width),
     (hr.sub hb).congr fun _ => sub_sub_cancel ..⟩
  have hle_coe : ((r - b - L.toll t : ℝ) : WithBot ℝ) ≤
      (L.square.shrunk t p t.val.width).deg (L.square.probe t p) := by
    have heq : ((r - b - L.toll t : ℝ) : WithBot ℝ) = ↑r + ↑(-b) + ↑(-L.toll t) := by
      rw [← WithBot.coe_add, ← WithBot.coe_add]; congr 1
    rw [heq]; exact h
  have hgood : (L.square.shrunk t p t.val.width).Good (L.square.probe t p) :=
    WC.Bundle.good_of_le (L.square.shrunk t p t.val.width) hle_coe
  rw [hgood.price, WithBot.coe_le_coe] at hle_coe
  have h' := L.ordinary_le t hr
  unfold CabinetFull.extra
  linarith only [hle_coe, h']

theorem fee_le {g : Fee D} {b : ℝ} (hg : g.Valid M)
    (hb : s.Reads (fun i => (A i).fee g) b) :
    L.square.fee g ≤ b := by
  rcases g with ⟨t, _ | p⟩
  · let z : M := ⟨t, hg.mem⟩
    rw [show (Fee.mk t none : Fee D) = Fee.ordinary z.val from rfl,
      cabinet_fee_ordinary L.square.toCabinetFull z]
    have hr := hb.congr fun i => cabinet_fee_ordinary (A i) (fitAtI f z i)
    exact (le_add_of_nonneg_right (((L.slot z).pass _).bias_nonneg)).trans (L.ordinary_le z hr)
  · let z : M := ⟨t, hg.mem⟩
    rw [cabinet_fee_extra L.square.toCabinetFull (s := z) hg]
    exact L.extra_le z p hg (hb.congr fun i =>
      cabinet_fee_extra (A i) (s := fitAtI f z i) (fee_valid_mono hg (f.sub i)))

end ViaReceive
end ReceiveSec

theorem cabinetPortalTheory : CabinetPortalTheory where
  create {I D s A M} hs f := by
    obtain ⟨R, hR, ⟨P⟩⟩ := WCPortal.create s hs (fun i => (A i).W) (script_wt_pos D) ⟨_, fit_fits_V f 0⟩
    obtain ⟨L⟩ := via_has_receive P f
    exact ⟨L.square, rfl, ⟨{
      sub := f.sub
      cold := P.cold
      vLink := L.v
      sLink := L.c
      map_ev _ _ := rfl
      map_send _ _ _ := rfl
      map_act _ _ := rfl
      map_res _ _ := rfl
      neutral w _ := (P.pass (L.ready w)).neutral (fun i => (A i).neutral w)
      cal t := (L.slot t).cal
      fee_le := L.fee_le
    }⟩⟩

theorem blockViaComplete : BlockViaComplete := cabinetPortalTheory

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05ViaComplete
