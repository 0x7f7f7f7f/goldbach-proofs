import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC01WcPortal
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC02ViaPrereqs

section V05cViaLemmas

/-!
Milestone 1 helper lemmas for `V05ViaComplete`:
`cofinite_unram`, `Op.qpow` algebraic/rationality lemmas, `Fee.Available`,
`Board`/`Plate`/`CabinetFull` width/tilt/fee/shift lemmas.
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
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Conjectures.Bsd.ShaOpsAccessProof

/-! ## 1. `cofinite_unram` and `Op.qpow` Basic Properties -/

theorem cofinite_unram (K : Type) [Field K] [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, Unram K p := by
  have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hfin : {p : Nat.Primes | (p.val : ℤ) ∣ NumberField.discr K}.Finite := by
    have hnat : {n : ℕ | n ∣ (NumberField.discr K).natAbs}.Finite :=
      Set.finite_iff_bddAbove.mpr ⟨(NumberField.discr K).natAbs, fun n hn =>
        Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hn⟩
    refine (hnat.preimage (Subtype.val_injective.injOn)).subset fun p hp => ?_
    exact Int.natCast_dvd.mp hp
  exact hfin.subset fun p hp => by simpa [Unram] using hp

private theorem hy_std_nat_pow (j : ShelfModel.Stage) (q m : ℕ) :
    ((std q : Hy ℕ) : Hy ℕ) ^ m = germ j (fun _ => q ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    change (1 : Hy ℕ) = _
    exact (germ_const j 1).symm
  | succ m ih =>
    rw [pow_succ, ih, show (std q : Hy ℕ) = germ j (fun _ => q) from (germ_const j q).symm]
    exact hyMap₂_germ (· * ·) j _ _

private theorem hy_zpow_pos_nat_eq {K : Type} [Field K] {j : ShelfModel.Stage}
    {qv : Sample → ℤ} {q : ℕ} :
    hyMap₂ (fun (a : ℕ) (b : ℤ) => (a : K) ^ b) (germ j (fun _ => q)) (germ j qv) =
      germ j (fun k => (q : K) ^ (qv k)) :=
  hyMap₂_germ (fun (a : ℕ) (b : ℤ) => (a : K) ^ b) j _ _

private theorem hy_abs_germ' (j : ShelfModel.Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  have h : |germ j f| = hyMap (abs : ℝ → ℝ) (germ j f) := by
    rw [abs_eq_max_neg]
    have hm := hyMap₂_germ (max : ℝ → ℝ → ℝ) j f (fun k => -f k)
    have hn : -(germ j f) = germ j (fun k => -f k) := hyMap_germ Neg.neg j f
    rw [hn]
    change hyMap₂ max (germ j f) (germ j (fun k => -f k)) = _
    rw [hm, hyMap_germ]
    exact congrArg (germ j) (funext fun k => (abs_eq_max_neg (a := f k)).symm)
  exact h.trans (hyMap_germ _ j f)

private theorem hy_two_pow_germ (j : ShelfModel.Stage) (m : ℕ) :
    (2 : Hy ℝ) ^ m = germ j (fun _ => (2 : ℝ) ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (germ_const j (1 : ℝ)).symm
  | succ m ih =>
    rw [pow_succ, ih, show (2 : Hy ℝ) = germ j (fun _ => (2 : ℝ)) from (germ_const j 2).symm]
    change hyMap₂ (fun a b : ℝ => a * b) (germ j (fun _ => (2 : ℝ) ^ m)) (germ j (fun _ => (2 : ℝ))) = _
    rw [hyMap₂_germ]
    exact congrArg (germ j) (funext fun _ => (pow_succ (2 : ℝ) m).symm)

private theorem hy_max_two_abs : max (2 : Hy ℝ) |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
  have h2 : (0 : Hy ℝ) ≤ (2 : Hy ℝ) := by
    rw [show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm,
      show (2 : Hy ℝ) = germ .first (fun _ => (2 : ℝ)) from (germ_const .first 2).symm]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => by norm_num)
  rw [abs_of_nonneg h2, max_self]

private theorem much_two_one_ev_gt' {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    {j : ShelfModel.Stage} {nv : Sample → ℕ} (hnv : germ j nv = n) (m : ℕ) :
    ∀ᶠ k in base j, (2 : ℝ) ^ m < (nv k : ℝ) := by
  by_contra hc
  apply hn
  refine ⟨m, ?_⟩
  have hnat_eq : hnatToReal n = germ j (fun k => (nv k : ℝ)) := by
    rw [← hnv, hnatToReal, hyMap_germ]
  have hev : ∀ᶠ k in base j, (nv k : ℝ) ≤ (2 : ℝ) ^ m := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
      le_or_gt (nv k : ℝ) ((2 : ℝ) ^ m)) with h | h
    · exact h
    · exact absurd h hc
  have h0 : (0 : Hy ℝ) ≤ hnatToReal n := by
    rw [hnat_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [abs_of_nonneg h0, abs_one, mul_one, hy_max_two_abs, hy_two_pow_germ j m, hnat_eq]
  exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hev

private theorem qExponent_ev_lt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {j : ShelfModel.Stage} {nv : Sample → ℕ} {qv : Sample → ℤ}
    (hnv : germ j nv = n) (hqv : germ j qv = Op.qExponent n p d) :
    ∀ᶠ k in base j, |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| < δ := by
  by_contra hc
  have hge_ev : ∀ᶠ k in base j,
      δ ≤ |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
      le_or_gt δ |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|) with h | h
    · exact h
    · exact absurd h hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, δ⁻¹ < (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith [inv_pos.mpr hδ] : 0 < δ⁻¹ + 1))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    rw [inv_pow] at hm
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹) hm
    rw [inv_inv, inv_inv] at hinv
    exact ⟨m, by linarith⟩
  apply qExponent_hasSt hn p d
  refine ⟨m, ?_⟩
  have hgap : ∀ᶠ k in base j,
      1 ≤ (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| :=
    hge_ev.mono fun k hk => by
      calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| :=
            mul_le_mul hm.le hk hδ.le (by positivity)
  have hq_eq : hintToReal (Op.qExponent n p d) = germ j (fun k => (qv k : ℝ)) := by
    rw [← hqv, hintToReal, hyMap_germ]
  have hn_eq : hnatToReal n = germ j (fun k => (nv k : ℝ)) := by
    rw [← hnv, hnatToReal, hyMap_germ]
  rw [abs_one, hy_max_two_abs, hy_two_pow_germ j m, hq_eq, hn_eq,
    show (EmbedStd.up (d / Real.log (p.val : ℝ)) : Hy ℝ) = germ j (fun _ => d / Real.log (p.val : ℝ)) from
      (germ_const j _).symm,
    show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j _).symm]
  have hdiv : germ j (fun k => (qv k : ℝ)) / germ j (fun k => (nv k : ℝ)) =
      germ j (fun k => (qv k : ℝ) / (nv k : ℝ)) := hyMap₂_germ (· / ·) j _ _
  have hsub : germ j (fun k => (qv k : ℝ) / (nv k : ℝ)) - germ j (fun _ => d / Real.log (p.val : ℝ)) =
      germ j (fun k => (qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)) := hyMap₂_germ (· - ·) j _ _
  rw [hdiv, hsub, hy_abs_germ' j]
  rw [show germ j (fun _ => (2 : ℝ) ^ m) * germ j (fun k => |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|) =
      germ j (fun k => (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|) from
      hyMap₂_germ (· * ·) j _ _]
  exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hgap

theorem script_pow_zero (D : Script) (p : Nat.Primes) :
    scriptPow D p 0 = 1 := by
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_zero]
  have h1 : hyMap₂ (fun (a : ℕ) (b : ℤ) => (a : D.K) ^ b) (std p.val) (0 : Hy ℤ) = (1 : Hy D.K) := by
    rw [show (std p.val : Hy ℕ) = germ .first (fun _ => p.val) from (germ_const .first _).symm,
      show (0 : Hy ℤ) = germ .first (fun _ => (0 : ℤ)) from (germ_const .first _).symm,
      hyMap₂_germ]
    change germ .first (fun _ => (p.val : D.K) ^ (0 : ℤ)) = (1 : Hy D.K)
    simp only [zpow_zero]
    exact germ_const .first 1
  rw [h1]
  exact scalarHom.map_one

theorem script_pow_add (D : Script) (p : Nat.Primes) (x y : ℝ) :
    scriptPow D p (x + y) = scriptPow D p x * scriptPow D p y := by
  letI := D.field
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_add, ← scalar_mul]
  congr 1
  obtain ⟨jx, fx, hfx⟩ := hy_single_germ (Op.qExponent D.n p x)
  obtain ⟨jy, fy, hfy⟩ := hy_single_germ (Op.qExponent D.n p y)
  let j := jx.joint jy
  let qx := Reidx.grow (ShelfModel.Stage.le_joint_left jx jy)
  let qy := Reidx.grow (ShelfModel.Stage.le_joint_right jx jy)
  have hx : germ j (fun k => fx (qx.run k)) = Op.qExponent D.n p x := (germ_reidx qx fx).trans hfx
  have hy : germ j (fun k => fy (qy.run k)) = Op.qExponent D.n p y := (germ_reidx qy fy).trans hfy
  have hadd : Op.qExponent D.n p x + Op.qExponent D.n p y =
      germ j (fun k => fx (qx.run k) + fy (qy.run k)) := by
    rw [← hx, ← hy]; exact hyMap₂_germ (· + ·) j _ _
  have hpne : (p.val : D.K) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [hadd, ← hx, ← hy,
    show (std p.val : Hy ℕ) = germ j (fun _ => p.val) from (germ_const j _).symm,
    hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
  change germ j (fun i => (p.val : D.K) ^ (fx (qx.run i) + fy (qy.run i))) =
    hyMap₂ (fun a b : D.K => a * b)
      (germ j (fun i => (p.val : D.K) ^ fx (qx.run i)))
      (germ j (fun i => (p.val : D.K) ^ fy (qy.run i)))
  rw [hyMap₂_germ]
  congr 1; funext k
  exact zpow_add₀ hpne _ _

theorem script_good_scalar_int (D : Script) {x : Hy D.K}
    {j : ShelfModel.Stage} {zv : Sample → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (hx : x = germ j (fun k => (zv k : D.K)))
    {nv : Sample → ℕ} (hnv : germ j nv = D.n)
    (hb : ∀ᶠ k in base j, |(zv k : ℝ)| ≤ Real.exp (c * (nv k : ℝ))) :
    Op.Good D.n (Op.scalar (S := D.S) (G := Gate) x) := by
  classical
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨r, dv, xv, hdv, hxv, hsx⟩ := op_scalar_pay (S := D.S) (G := Gate) x
  refine ⟨⟨{1}, Set.finite_singleton 1, ?_⟩, ?_, ?_⟩
  · -- Supported {1}
    refine (supported_iff_pay hsx).mpr (Eventually.of_forall fun k i j0 g hg => ?_)
    letI := dv k
    by_cases hij : i = j0
    · subst hij
      simp only [Matrix.diagonal_apply_eq] at hg
      by_contra hne
      rw [MonoidAlgebra.coeff_single_apply, ite_eq_right (Ne.symm hne)] at hg
      exact hg rfl
    · simp only [Matrix.diagonal_apply_ne _ hij] at hg
      exact absurd rfl hg
  · -- Integral
    -- Push pay to jU via q2 so we stay forward on base jU!
    let jU := j.joint r.stage
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left j r.stage)
    let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right j r.stage)
    have hsxU : pay (r.comp q2).stage (fun k =>
        letI := dv (q2.run k)
        Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : Gate) (xv (q2.run k)))) =
        payload (Op.scalar (S := D.S) (G := Gate) x) :=
      (pay_reidx q2 _).trans hsx
    refine (integral_iff_pay hsxU).mpr ?_
    have hxeq : germ q2.stage (fun k => xv (q2.run k)) = germ q1.stage (fun k => (zv (q1.run k) : D.K)) :=
      ((germ_reidx q2 xv).trans hxv).trans (((germ_reidx q1 (fun k => (zv k : D.K))).trans hx.symm).symm)
    have hev : ∀ᶠ k in base jU, xv (q2.run k) = (zv (q1.run k) : D.K) := germ_eq.mp hxeq
    exact hev.mono fun k hk i j0 g => by
      by_cases hij : i = j0
      · subst hij
        rw [@Matrix.diagonal_apply_eq _ _ (dv (q2.run k)) _ _ i, MonoidAlgebra.coeff_single]
        by_cases hg : g = 1
        · subst hg; rw [Finsupp.single_apply, ite_eq_left rfl, hk]
          exact isIntegral_algebraMap (R := ℤ) (A := D.K) (x := zv (q1.run k))
        · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hg)]; exact isIntegral_zero
      · rw [@Matrix.diagonal_apply_ne _ _ (dv (q2.run k)) _ _ i j0 hij]
        change IsIntegral ℤ (0 : D.K); exact isIntegral_zero
  · -- Grow 2 logHouse n
    obtain ⟨m, hm⟩ : ∃ m : ℕ, c ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith : 0 < c + 1))
        (by norm_num : (2⁻¹ : ℝ) < 1)
      rw [inv_pow] at hm
      have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹) hm
      rw [inv_inv, inv_inv] at hinv
      exact ⟨m, by linarith⟩
    refine ⟨m, ?_⟩
    have hlog := logHouse_eq_pay hsx
    let jU := j.joint r.stage
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left j r.stage)
    let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right j r.stage)
    have hxeq : germ q2.stage (fun k => xv (q2.run k)) = germ q1.stage (fun k => (zv (q1.run k) : D.K)) :=
      ((germ_reidx q2 xv).trans hxv).trans (((germ_reidx q1 (fun k => (zv k : D.K))).trans hx.symm).symm)
    have hev : ∀ᶠ k in base jU, xv (q2.run k) = (zv (q1.run k) : D.K) := germ_eq.mp hxeq
    let α_s : Sample → Type := (obj_single_tok D.S).choose_spec.choose
    let mkD (k : Sample) : Matrix (α_s (r.run (q2.run k))) (α_s (r.run (q2.run k))) (MonoidAlgebra D.K Gate) :=
      letI := dv (q2.run k)
      Matrix.diagonal (fun _ : α_s (r.run (q2.run k)) => MonoidAlgebra.single (1 : Gate) (xv (q2.run k)))
    have hbound_U : ∀ᶠ k in base jU,
        sInf {t : ℝ | 0 ≤ t ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((mkD k i j0).coeff g)‖ ≤ Real.exp t}
          ≤ (2 : ℝ) ^ m * (nv (q1.run k) : ℝ) := by
      have hb1 : ∀ᶠ k in base jU, |(zv (q1.run k) : ℝ)| ≤ Real.exp (c * (nv (q1.run k) : ℝ)) := by
        change ∀ᶠ i in full, |(zv (q1.run (trim jU i)) : ℝ)| ≤ Real.exp (c * (nv (q1.run (trim jU i)) : ℝ))
        change ∀ᶠ i in full, |(zv (trim j i) : ℝ)| ≤ Real.exp (c * (nv (trim j i) : ℝ)) at hb
        exact (q1.eqv.and hb).mono fun i ⟨e, hp⟩ => by
          have e' : q1.run (trim jU i) = trim j i := e
          rwa [e']
      filter_upwards [hev, hb1] with k hk hbk
      have hmem : c * (nv (q1.run k) : ℝ) ∈
          {t : ℝ | 0 ≤ t ∧ ∀ i j0 g (w : Arch D.K),
            ‖w ((mkD k i j0).coeff g)‖ ≤ Real.exp t} := by
        refine ⟨mul_nonneg hc (Nat.cast_nonneg _), fun i j0 g w => ?_⟩
        by_cases hij : i = j0
        · subst hij
          rw [show mkD k i i = MonoidAlgebra.single (1 : Gate) (xv (q2.run k)) from
            @Matrix.diagonal_apply_eq _ _ (dv (q2.run k)) _ _ i, MonoidAlgebra.coeff_single]
          by_cases hg : g = 1
          · subst hg; rw [Finsupp.single_apply, ite_eq_left rfl, hk, map_intCast]
            have : ‖(zv (q1.run k) : ℂ)‖ = |(zv (q1.run k) : ℝ)| := by simp [Complex.norm_intCast]
            exact this.le.trans hbk
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hg), map_zero, norm_zero]
            exact Real.exp_nonneg _
        · rw [show mkD k i j0 = 0 from
            @Matrix.diagonal_apply_ne _ _ (dv (q2.run k)) _ _ i j0 hij]
          change ‖w (0 : D.K)‖ ≤ Real.exp _; rw [map_zero, norm_zero]; exact Real.exp_nonneg _
      have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((mkD k i j0).coeff g)‖ ≤ Real.exp t} :=
        ⟨0, fun _ h => h.1⟩
      exact (csInf_le hbdd hmem).trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
    have hlog_eq : Op.logHouse (Op.scalar (S := D.S) (G := Gate) x) =
        germ jU (fun k => sInf {t : ℝ | 0 ≤ t ∧ ∀ i j0 g (w : Arch D.K),
          ‖w ((mkD k i j0).coeff g)‖ ≤ Real.exp t}) := by
      have hgr := germ_reidx q2 (fun k => sInf {t : ℝ | 0 ≤ t ∧ ∀ i j0 g (w : Arch D.K),
        ‖w ((letI := dv k; Matrix.diagonal (fun _ : α_s (r.run k) => MonoidAlgebra.single (1 : Gate) (xv k)) i j0).coeff g)‖ ≤ Real.exp t})
      exact hlog.trans hgr.symm
    have h0 : (0 : Hy ℝ) ≤ Op.logHouse (Op.scalar (S := D.S) (G := Gate) x) := by
      rw [hlog_eq, show (0 : Hy ℝ) = germ jU (fun _ => (0 : ℝ)) from (germ_const jU 0).symm]
      refine (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun k => ?_)
      exact Real.sInf_nonneg fun _ h => h.1
    rw [abs_of_nonneg h0, hy_max_two_abs, hlog_eq, hy_two_pow_germ jU m,
      show hnatToReal D.n = germ jU (fun k => (nv (q1.run k) : ℝ)) from by
        rw [← hnv, hnatToReal, hyMap_germ]
        exact (germ_reidx q1 (fun k => (nv k : ℝ))).symm]
    have hn0 : (0 : Hy ℝ) ≤ germ jU (fun k => (nv (q1.run k) : ℝ)) := by
      rw [show (0 : Hy ℝ) = germ jU (fun _ => (0 : ℝ)) from (germ_const jU 0).symm]
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    rw [abs_of_nonneg hn0]
    have hmul := hyMap₂_germ (fun a b : ℝ => a * b) jU (fun _ => (2 : ℝ) ^ m) (fun k => (nv (q1.run k) : ℝ))
    rw [show germ jU (fun _ => (2 : ℝ) ^ m) * germ jU (fun k => (nv (q1.run k) : ℝ)) =
      germ jU (fun k => (2 : ℝ) ^ m * (nv (q1.run k) : ℝ)) from hmul]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hbound_U

theorem script_good_pow (D : Script) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.Good D.n (scriptPow D p d) := by
  by_cases hd0 : d = 0
  · subst hd0; rw [script_pow_zero]
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    obtain ⟨jn, nv, hnv⟩ := hy_single_germ D.n
    rw [show (1 : Op D.S D.K Gate) = Op.scalar (1 : Hy D.K) from
      (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one.symm]
    refine script_good_scalar_int D (x := (1 : Hy D.K)) (c := 0) le_rfl (zv := fun _ => 1)
      (by
        change (std (1 : D.K) : Hy D.K) = _
        simpa only [Int.cast_one] using (germ_const jn (1 : D.K)).symm) hnv ?_
    exact Eventually.of_forall fun k => by simp [Real.exp_zero]
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    have hlogp : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
    obtain ⟨jn, nv, hnv⟩ := hy_single_germ D.n
    obtain ⟨jq, qv, hqv⟩ := hy_single_germ (Op.qExponent D.n p d)
    let j := jn.joint jq
    let qn := Reidx.grow (ShelfModel.Stage.le_joint_left jn jq)
    let qq := Reidx.grow (ShelfModel.Stage.le_joint_right jn jq)
    have hnv' : germ j (fun k => nv (qn.run k)) = D.n := (germ_reidx qn nv).trans hnv
    have hqv' : germ j (fun k => qv (qq.run k)) = Op.qExponent D.n p d := (germ_reidx qq qv).trans hqv
    have hδ : 0 < min (d / 2) 1 / Real.log (p.val : ℝ) := div_pos (lt_min (by linarith) one_pos) hlogp
    have hev := qExponent_ev_lt D.fits.large p d hδ hnv' hqv'
    have hpos : ∀ᶠ k in base j, (0 : ℝ) < (nv (qn.run k) : ℝ) :=
      (much_two_one_ev_gt' D.fits.large hnv' 0).mono fun k hk => by
        simp only [pow_zero] at hk; linarith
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
    refine script_good_scalar_int D (c := d + 1) (by linarith)
      (zv := fun k => (p.val : ℤ) ^ (qv (qq.run k)).toNat) ?_ hnv' ?_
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

theorem script_rat_pow (D : Script) (p : Nat.Primes) (d : ℝ) :
    Op.Rat D.n (scriptPow D p d) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  let e : ℝ := max (-d) 0
  have he : 0 ≤ e := le_max_right _ _
  have hed : 0 ≤ e + d := by linarith [le_max_left (-d) 0]
  refine ⟨Op.qScalar D.n p e, ?_, script_good_pow D p he, ?_⟩
  · -- qScalar ≠ 0
    intro hz
    have h1 := script_pow_add D p e (-e)
    rw [add_neg_cancel, script_pow_zero] at h1
    change (1 : Op D.S D.K Gate) = Op.scalar (Op.qScalar D.n p e) * Op.scalar (Op.qScalar D.n p (-e)) at h1
    rw [hz, show Op.scalar (S := D.S) (G := Gate) (0 : Hy D.K) = 0 from scalarHom.map_zero, zero_mul] at h1
    have hc := congrArg (fun M : Op D.S D.K Gate =>
      Op.coeff M (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1) h1
    have h1c : Op.coeff (1 : Op D.S D.K Gate) (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1 = 1 := by
      rw [show (1 : Op D.S D.K Gate) = Op.scalar (1 : Hy D.K) from (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one.symm, coeff_scalar]
      simp
    have h0c : Op.coeff (0 : Op D.S D.K Gate) (Classical.arbitrary D.S) (Classical.arbitrary D.S) 1 = 0 := by
      rw [show (0 : Op D.S D.K Gate) = Op.scalar (0 : Hy D.K) from (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_zero.symm, coeff_scalar]
      simp
    rw [h1c, h0c] at hc
    exact one_ne_zero hc
  · rw [show Op.scalar (Op.qScalar D.n p e) * scriptPow D p d = scriptPow D p (e + d) from
      (script_pow_add D p e d).symm]
    exact script_good_pow D p hed

theorem script_rat_lift (D : Script) {T : D.R} (h : Op.Rat D.n T) :
    scriptBopRat D (scriptLift D T) := fun _ => h

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05cViaLemmas

section V05dViaBundleLemmas

/-!
Milestone 1 bundle/plate/cabinet/fee helper lemmas for `V05ViaComplete`.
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
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Conjectures.Bsd.ShaOpsAccessProof

private abbrev FP (K : Type) [Field K] := Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K

/-! ## 1. `Stamp` and `Fee` Lemmas -/

theorem stamp_rate_mul (s : Stamp) : s.rate * s.width = s.nu := by
  unfold Stamp.rate Stamp.width Stamp.nu
  exact div_mul_cancel₀ _ (mul_pos s.t_pos s.toBand.ell_pos).ne'

theorem stamp_rate_pos (s : Stamp) : 0 < s.rate := by
  unfold Stamp.rate Stamp.nu Stamp.width
  exact div_pos (mul_pos s.t_pos s.toBand.mu_pos) (mul_pos s.t_pos s.toBand.ell_pos)

theorem stamp_nu_pos (s : Stamp) : 0 < s.nu :=
  mul_pos s.t_pos s.toBand.mu_pos

theorem stamp_width_pos (s : Stamp) : 0 < s.width :=
  mul_pos s.t_pos s.toBand.ell_pos

theorem fee_valid_ordinary (D : Script) {M : Menu} {s : Stamp} (hs : s ∈ M) :
    (Fee.ordinary (D := D) s).Valid M :=
  ⟨hs, fun h => by simp [Fee.ordinary] at h⟩

theorem fee_valid_mono {D : Script} {M N : Menu} {f : Fee D} (h : f.Valid M) (hMN : M ≤ N) :
    f.Valid N :=
  ⟨hMN h.mem, fun hp i t ht => let ⟨htM, hthin⟩ := h.thinner hp i t ht; ⟨hMN htM, hthin⟩⟩

theorem fee_request_some {M : Menu} {s : Stamp} {v : M} (h : v.val.Thin s) :
    Fee.request M s (some v.val) = some v := by
  unfold Fee.request
  exact dite_eq_left ⟨v.prop, h⟩

def FeeAvailable (M : Menu) (s : Stamp) (r : Option Stamp) : Prop :=
  ∀ t, r = some t → t ∈ M ∧ t.Thin s

theorem fee_valid_thinner {D : Script} {M : Menu} {t : Stamp} {p : FeeProbe D}
    (h : Fee.Valid M ⟨t, some p⟩) (j : Fin p.N) :
    FeeAvailable M t (p.thinner j) :=
  fun r hr => h.thinner rfl j r hr

/-! ## 2. `Script` Fiber & `BAction` Helpers -/

theorem script_wt_pos (D : Script) (u : FP D.K) : 0 < scriptWt D u :=
  VPlaceWeight_pos u.2

theorem script_sum_fiber_wt (D : Script) (q : Nat.Primes) :
    letI := D.field; letI := D.numberField
    ∑ u ∈ Finset.univ.map ⟨fun e : VPlace D.K q => (⟨q, e⟩ : FP D.K),
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩, scriptWt D u = 1 := by
  letI := D.field; letI := D.numberField
  rw [Finset.sum_map]
  exact sum_VPlaceWeight

theorem script_bop_rat_one (D : Script) : scriptBopRat D 1 :=
  fun _ => by
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    have h1 : Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K)) := by
      have hsc : Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = scriptPow D ⟨2, Nat.prime_two⟩ 0 :=
        ((scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one).trans
          (script_pow_zero D ⟨2, Nat.prime_two⟩).symm
      rw [hsc]; exact script_good_pow D ⟨2, Nat.prime_two⟩ le_rfl
    have hne : (1 : Hy D.K) ≠ 0 := one_ne_zero
    refine ⟨1, hne, h1, ?_⟩
    change Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) * 1)
    rwa [mul_one]

theorem script_bop_rat_pow (D : Script) (q : Nat.Primes) (d : ℝ) :
    scriptBopRat D (scriptLift D (scriptPow D q d)) :=
  script_rat_lift D (script_rat_pow D q d)

theorem script_bop_rat_pow_mul (D : Script) (q : Nat.Primes) (x y : ℝ) :
    scriptBopRat D (scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q y)) := by
  have heq : scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q y) =
      scriptLift D (scriptPow D q (x + y)) := by
    funext br; change scriptPow D q x * scriptPow D q y = scriptPow D q (x + y)
    exact (script_pow_add D q x y).symm
  rw [heq]; exact script_bop_rat_pow D q (x + y)

private theorem op_good_scalar_mul_int (D : Script) {x : Hy D.K} {A : Op D.S D.K Gate}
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
  let st := stA.joint j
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
    by_cases hne : ({u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
        ‖w ((Av k i j0).coeff g)‖ ≤ Real.exp u}).Nonempty
    · have hle_inf : sInf {u : ℝ | 0 ≤ u ∧ ∀ i j0 g (w : Arch D.K),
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
    · exfalso
      apply hne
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

/-! ## 3. `Board` Helpers (Flow, Shift, Tilt) -/

section BoardHelpers
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Board D W s)

def boardFlow (u : FP D.K) : (P.loc u).Flow where
  act := P.power u
  zero := by
    change P.hot u (scriptLift D (scriptPow D u.1 0)) = _
    rw [script_pow_zero]
    exact board_hot_one P (script_bop_rat_one D) u
  add x y := by
    change P.hot u (scriptLift D (scriptPow D u.1 (x + y))) = _
    rw [script_pow_add]
    exact board_hot_mul P (script_bop_rat_pow D u.1 x) (script_bop_rat_pow D u.1 y)
      (script_bop_rat_pow_mul D u.1 x y) u
  pos := ⟨P.base u, fun _ hd => P.pow_pos u hd⟩

def boardRate (u : FP D.K) (X : P.obj.Cut) : ℝ :=
  (boardFlow P u).response (P.red u X)

abbrev boardShift (u : FP D.K) (d : ℝ) (L : (P.loc u).Lat) : (P.loc u).Lat :=
  (boardFlow P u).shift d L

theorem board_sync_id (u : FP D.K) (w w' : ℝ) :
    (P.can w).Sync (P.can w') P.obj.id u (P.loc u).id := by
  have h := P.sync (script_bop_rat_one D) w w' u
  rw [P.act_one, board_hot_one P (script_bop_rat_one D) u] at h
  exact h

theorem board_sync_power (u : FP D.K) (w w' d : ℝ) :
    (P.can w).Sync (P.can w') (P.vert (scriptPow D u.1 d)) u (P.power u d) :=
  P.sync (script_bop_rat_pow D u.1 d) w w' u

theorem board_stable_red (u : FP D.K) {X : P.obj.Cut} (h : P.Stable X) :
    flowStable (boardFlow P u) (P.red u X) :=
  fun x => (board_sync_power P u 0 0 x).carries (h u.1 x)

theorem board_stable_top : P.Stable ⊤ :=
  fun _ _ => le_top

end BoardHelpers

/-! ## 4. `Plate` and `CabinetFull` Helpers -/

section PlateHelpers
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)

theorem plate_capacity_eq : plateCapacity P = s.rate * P.obj.vol := rfl

theorem plate_mass_width (w w' : ℝ) :
    (P.can w').mass = (P.can w).mass + (w' - w) * plateCapacity P := by
  classical
  letI := D.field; letI := D.numberField
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  letI : Fact q.val.Prime := ⟨q.property⟩
  let F : Finset (FP D.K) :=
    Finset.univ.map ⟨fun e : VPlace D.K q => (⟨q, e⟩ : FP D.K),
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hfin (x : ℝ) : ∀ᶠ u in cofinite,
      (if u ∈ F then boardShift P.toBoard u x (P.base u) else P.base u) = P.base u := by
    have h : ∀ᶠ u in cofinite, u ∉ F := by simp
    exact h.mono fun u hu => ite_eq_right hu
  let twist (x v : ℝ) : W.Bundle :=
    (P.can v).modify (fun u => if u ∈ F then boardShift P.toBoard u x (P.base u) else P.base u) (hfin x)
  have hmass_twist (x v : ℝ) : (twist x v).mass = (P.can v).mass + (-x) * plateCapacity P := by
    refine (WC.Bundle.mass_modify_sum (P.can v) _ (hfin x) F (fun u hu => ite_eq_right hu)).trans ?_
    congr 1
    have hsum : ∑ u ∈ F, scriptWt D u *
        (if u ∈ F then boardShift P.toBoard u x (P.base u) else P.base u).idx (P.base u) =
        (-x) * plateCapacity P := by
      have hr : ∀ u ∈ F, (boardShift P.toBoard u x (P.base u)).idx (P.base u) =
          -x * (s.rate * P.obj.vol) := by
        intro u _
        have hrt : (⊤ : (P.loc u).Sub) = P.red u ⊤ := (WC.Bundle.red_top (P.can v) u).symm
        rw [← Tower.Sub.idx_top, hrt]
        have hcal : ∃ Fl : (P.loc u).Flow, (∀ d, Fl.act d = P.power u d) ∧
            Fl.response (P.red u ⊤) = s.rate * AR.len (⊤ : P.obj.Cut) := P.calibrated.eq u
        obtain ⟨Fl, hFl_act, hFl_resp⟩ := hcal
        have heq_shift : boardShift P.toBoard u x (P.base u) = Fl.shift x (P.base u) := by
          apply Tower.Lat.ext; intro y
          change P.power u (-x) y ∈ P.base u ↔ Fl.act (-x) y ∈ P.base u
          rw [hFl_act]
        rw [heq_shift, Tower.Sub.idx_comm]
        have hidx : (P.red u ⊤).idx (P.base u) (Fl.shift x (P.base u)) =
            Fl.response (P.red u ⊤) * x := by
          let f : ℝ →+ ℝ :=
            { toFun := fun t => (P.red u ⊤).idx 0 (Fl.shift t 0)
              map_zero' := by rw [flow_shift_zero, Tower.Sub.idx_self]
              map_add' := fun a b => by
                rw [← (P.red u ⊤).idx_add 0 (Fl.shift a 0), flow_shift_add]
                have hs : (Fl.iso a).sub (P.red u ⊤) = P.red u ⊤ :=
                  (Fl.iso a).sub_eq
                    (by change (Fl.act a).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 a).carries le_top)
                    (by change (Fl.act (-a)).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 (-a)).carries le_top)
                have hsh := (Fl.iso a).idx_sub (P.red u ⊤) 0 (Fl.shift b 0)
                rw [hs] at hsh
                exact congrArg _ (by simpa only [Tower.Flow.shift] using hsh) }
          have hmono : Monotone f := fun a b hab => by
            rw [← sub_nonneg, ← map_sub]
            obtain ⟨K, hK⟩ := Fl.pos
            have hlat (t : ℝ) (L₁ L₂ : (P.loc u).Lat) :
                (P.red u ⊤).idx L₁ (Fl.shift t L₁) = (P.red u ⊤).idx L₂ (Fl.shift t L₂) := by
              have hs : (Fl.iso t).sub (P.red u ⊤) = P.red u ⊤ :=
                (Fl.iso t).sub_eq
                  (by change (Fl.act t).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 t).carries le_top)
                  (by change (Fl.act (-t)).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 (-t)).carries le_top)
              have hsh : (P.red u ⊤).idx (Fl.shift t L₂) (Fl.shift t L₁) = (P.red u ⊤).idx L₂ L₁ := by
                simpa only [hs, Tower.Flow.shift] using (Fl.iso t).idx_sub (P.red u ⊤) L₂ L₁
              have h1 := (P.red u ⊤).idx_add L₁ L₂ (Fl.shift t L₁)
              have h2 := (P.red u ⊤).idx_add L₂ (Fl.shift t L₂) (Fl.shift t L₁)
              have h4 := (P.red u ⊤).idx_comm L₂ L₁
              linarith
            change 0 ≤ (P.red u ⊤).idx 0 (Fl.shift (b - a) 0)
            rw [hlat (b - a) 0 K]
            exact (P.red u ⊤).idx_nonneg ((flow_shift_le Fl).mpr (hK _ (sub_nonneg.mpr hab)))
          have hlin : f x = f 1 * x := linear_of_monotone f hmono x
          have hlat1 : (P.red u ⊤).idx (P.base u) (Fl.shift x (P.base u)) = f x := by
            have hs : (Fl.iso x).sub (P.red u ⊤) = P.red u ⊤ :=
              (Fl.iso x).sub_eq
                (by change (Fl.act x).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 x).carries le_top)
                (by change (Fl.act (-x)).Carries _ _; rw [hFl_act]; exact (board_sync_power P.toBoard u 0 0 (-x)).carries le_top)
            have hsh : (P.red u ⊤).idx (Fl.shift x 0) (Fl.shift x (P.base u)) = (P.red u ⊤).idx 0 (P.base u) := by
              simpa only [hs, Tower.Flow.shift] using (Fl.iso x).idx_sub (P.red u ⊤) 0 (P.base u)
            have h1 := (P.red u ⊤).idx_add (P.base u) 0 (Fl.shift x (P.base u))
            have h2 := (P.red u ⊤).idx_add 0 (Fl.shift x 0) (Fl.shift x (P.base u))
            have h4 := (P.red u ⊤).idx_comm 0 (P.base u)
            change (P.red u ⊤).idx (P.base u) (Fl.shift x (P.base u)) = (P.red u ⊤).idx 0 (Fl.shift x 0)
            linarith
          rw [hlat1, hlin]; rfl
        rw [hidx, hFl_resp, len_top]
        change -(s.rate * P.obj.vol * x) = -x * (s.rate * P.obj.vol)
        ring
      calc ∑ u ∈ F, scriptWt D u *
            (if u ∈ F then boardShift P.toBoard u x (P.base u) else P.base u).idx (P.base u)
          = ∑ u ∈ F, scriptWt D u * (-x * (s.rate * P.obj.vol)) :=
            Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu, hr u hu]
        _ = (∑ u ∈ F, scriptWt D u) * (-x * (s.rate * P.obj.vol)) := (Finset.sum_mul ..).symm
        _ = 1 * (-x * (s.rate * P.obj.vol)) := by rw [script_sum_fiber_wt]
        _ = (-x) * plateCapacity P := by rw [one_mul]; rfl
    exact hsum
  have hforward {x : ℝ} (hx : 0 ≤ x) (v : ℝ) : (P.can (v + x)).mass = (P.can v).mass + x * plateCapacity P := by
    apply le_antisymm
    · have e := ((P.fee_id (v + x) v).inverse (g := P.obj.id) (fun _ => rfl) (fun _ => rfl)).nonneg
      rw [add_sub_cancel_left, max_eq_left hx] at e
      have : (P.can (v + x)).mass ≤ (P.can v).mass + x * plateCapacity P := by
        unfold plateCapacity; linarith [e]
      exact this
    · have hf : (P.can v).Integral (twist x (v + x)) (P.vert (scriptPow D q x)) := by
        have h : (P.can v).Integral (P.can (v + x)) (P.vert (scriptPow D q x)) :=
          P.fee_pow q v (v + x) x hx le_rfl
        refine WC.Bundle.Integral.modify_right (A := P.can v) (B := P.can (v + x)) _ (hfin x) h fun u => ?_
        rw [show (P.can v).hot (P.can (v + x)) (P.vert (scriptPow D q x)) u = P.hot u (scriptLift D (scriptPow D q x)) from
          (P.sync (script_bop_rat_pow D q x) v (v + x) u).hot]
        by_cases hu : u ∈ F
        · rw [ite_eq_left hu]
          have hq : u.1 = q := by
            obtain ⟨e, _, he⟩ := Finset.mem_map.mp hu
            exact (congrArg Sigma.fst he).symm
          rw [← hq]
          exact flow_sends_shift (boardFlow P.toBoard u) x (P.base u)
        · rw [ite_eq_right hu]
          have hq : u.1 ≠ q := fun heq => hu (Finset.mem_map.mpr ⟨heq ▸ u.2, Finset.mem_univ _, by
            rcases u with ⟨up, ue⟩; dsimp only at heq; subst heq; rfl⟩)
          exact P.pow_other u hq.symm x
      have hmul_id (a b : ℝ) (hab : a + b = 0) (y : P.obj) :
          P.vert (scriptPow D q a) (P.vert (scriptPow D q b) y) = y := by
        have hcomp : (P.act (scriptLift D (scriptPow D q a))).comp (P.act (scriptLift D (scriptPow D q b))) =
            P.obj.id := by
          rw [← P.act_mul (script_bop_rat_pow D q a) (script_bop_rat_pow D q b)]
          have : scriptLift D (scriptPow D q a) * scriptLift D (scriptPow D q b) = 1 := by
            funext br; change scriptPow D q a * scriptPow D q b = 1
            rw [← script_pow_add, hab, script_pow_zero]
          rw [this, P.act_one]
        exact congrArg (fun f => f y) hcomp
      have hl : Function.LeftInverse (P.vert (scriptPow D q (-x))) (P.vert (scriptPow D q x)) :=
        hmul_id (-x) x (neg_add_cancel x)
      have hr : Function.RightInverse (P.vert (scriptPow D q (-x))) (P.vert (scriptPow D q x)) :=
        hmul_id x (-x) (add_neg_cancel x)
      have e := (WC.Bundle.Fee.inverse hf hl hr).nonneg
      have ht := hmass_twist x (v + x)
      linarith only [e, ht]
  rcases le_total w w' with h | h
  · simpa using hforward (sub_nonneg.mpr h) w
  · have e := hforward (sub_nonneg.mpr h) w'
    rw [add_sub_cancel] at e
    rw [e]; ring

theorem plate_full_sends_lo (H : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) {T : D.Bop} (ht : scriptBopRat D T)
    {u : FP D.K} (hmul_rat : ∀ d : ℝ, scriptBopRat D (scriptLift D (scriptPow D u.1 (-d)) * T))
    {d : ℝ} (hi : Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D (scriptLift D (scriptPow D u.1 (-d)) * T) (VPlaceRep u.2)) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d - s.ram D u.1)) := by
  obtain ⟨Fl, hFl_act, _⟩ := P.calibrated.eq u
  have hcomp : P.hot u (scriptLift D (scriptPow D u.1 (-d)) * T) =
      (P.hot u (scriptLift D (scriptPow D u.1 (-d)))).comp (P.hot u T) :=
    board_hot_mul P.toBoard (script_bop_rat_pow D u.1 (-d)) ht (hmul_rat d) u
  have hshift_enf : (P.hot u T).Sends (P.enf u) (Fl.shift d (P.enf u)) := by
    intro x hx
    change Fl.act (-d) (P.hot u T x) ∈ P.enf u
    rw [hFl_act (-d)]
    have hpt : P.power u (-d) (P.hot u T x) = P.hot u (scriptLift D (scriptPow D u.1 (-d)) * T) x := by
      rw [hcomp]; rfl
    rw [hpt]
    exact H.enf_maps (hmul_rat d) u hi hx
  have hle : Fl.shift d (P.enf u) ≤ (P.base u).down (s.lo u.1 d - s.ram D u.1) := by
    have h1 : (Fl.shift d (P.enf u)).down (s.ram D u.1) ≤ Fl.shift d (P.base u) := by
      rw [← flow_shift_down Fl d (P.enf u) (s.ram D u.1)]
      intro y hy
      exact P.ram u hy
    have h2 : Fl.shift d (P.base u) ≤ (P.base u).down (s.lo u.1 d) :=
      (flow_shift_le Fl).mpr (by rw [hFl_act d]; exact P.pow_lo u d)
    have h3 : ((Fl.shift d (P.enf u)).down (s.ram D u.1)).down (-s.ram D u.1) ≤
        ((P.base u).down (s.lo u.1 d)).down (-s.ram D u.1) :=
      Tower.Lat.down_mono (-s.ram D u.1) (h1.trans h2)
    rw [Tower.Lat.down_down, add_neg_cancel, Tower.Lat.down_zero,
      Tower.Lat.down_down, ← sub_eq_add_neg] at h3
    exact h3
  exact fun _ hx => hle (hshift_enf (P.le_enf u hx))

end PlateHelpers

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05dViaBundleLemmas

section V05eCabinetLemmas

/-!
Milestone 1 final CabinetFull / Fee / BAction helpers for `V05ViaComplete`:
- `baction_act_zero`, `baction_act_sum`, `baction_vert_mul`, `baction_vert_one`, `baction_vert_add`
- `plate_good_can`, `plate_good_sep`, `plate_full_integral_sep`, `plate_full_rational`
- `cabinet_ev_surjective_mono`, `cabinet_deg_le_mass`, `cabinet_suffix_some`,
  `cabinet_suffix_cases`, `cabinet_good_suffix`, `cabinet_fee_ordinary`, `cabinet_fee_extra`
- `script_bop_rat_pow_mul_left`
- `square_fee_ordinary`, `square_fee_extra`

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
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Conjectures.Bsd.ShaOpsAccessProof

private abbrev V05eCabinetLemmasFP (K : Type) [Field K] := Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K
private abbrev St := Conjectures.Bsd.ShaAvImpossibleV1.Stage

/-! ## 1. `Script` Rationality Helpers -/

theorem script_bop_rat_zero (D : Script) : scriptBopRat D 0 :=
  fun _ => by
    classical
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    have h1 : Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K)) := by
      have hsc : Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = scriptPow D ⟨2, Nat.prime_two⟩ 0 :=
        ((scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one).trans
          (script_pow_zero D ⟨2, Nat.prime_two⟩).symm
      rw [hsc]; exact script_good_pow D ⟨2, Nat.prime_two⟩ le_rfl
    have h0 : Op.Good D.n (0 : Op D.S D.K Gate) := by
      have h0eq : (0 : Op D.S D.K Gate) = Op.scalar (S := D.S) (G := Gate) (0 : Hy D.K) :=
        (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_zero.symm
      rw [h0eq]
      obtain ⟨jn, nv, hnv⟩ := hy_single_germ D.n
      refine script_good_scalar_int D (x := (0 : Hy D.K)) (c := 0) le_rfl (zv := fun _ => 0)
        (by
          change (std (0 : D.K) : Hy D.K) = _
          simpa only [Int.cast_zero] using (germ_const jn (0 : D.K)).symm) hnv ?_
      exact Eventually.of_forall fun _ => by simp [Real.exp_zero]
    refine ⟨1, one_ne_zero, h1, ?_⟩
    change Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) * 0)
    rwa [mul_zero]

/-! ## 2. `BAction`, `Plate`, and `CabinetFull` Helpers -/

theorem baction_act_zero {D : Script} {C : St} {V : C.Obj} (P : BAction D V) :
    P.act 0 = 0 := by
  have h := P.act_add (script_bop_rat_zero D) (script_bop_rat_zero D)
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem baction_vert_one {D : Script} {C : St} {V : C.Obj} (P : BAction D V) :
    P.vert 1 = Obj.id V := P.act_one

theorem baction_vert_mul {D : Script} {C : St} {V : C.Obj} (P : BAction D V)
    {T U : D.R} (hT : Op.Rat D.n T) (hU : Op.Rat D.n U) :
    P.vert (T * U) = (P.vert T).comp (P.vert U) :=
  P.act_mul (script_rat_lift D hT) (script_rat_lift D hU)

theorem plate_rational_id {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Plate D W s) (w w' : ℝ) :
    (P.can w).Rational (P.can w') P.obj.id :=
  ⟨_, P.fee_id w w'⟩

theorem plate_good_can {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Plate D W s) (w : ℝ) {X : P.obj.Cut} :
    (P.can w).Good X ↔ (P.can 0).Good X := by
  constructor <;> intro h
  · rw [← Obj.Hom.id_map X]; exact (plate_rational_id P w 0).map h
  · rw [← Obj.Hom.id_map X]; exact (plate_rational_id P 0 w).map h

theorem plate_good_sep {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Plate D W s) (w : ℝ) {X : P.obj.Cut} :
    (P.sep w).Good X ↔ (P.can 0).Good X :=
  ((P.sep w).good_iff X).trans (((P.can w).good_iff X).symm.trans (plate_good_can P w))

theorem cabinet_ev_send_one {D : Script} (C : CabinetFull D) (s : C.menu) {v w : ℝ} (h : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  classical
  have h1 : Op.Good D.n (1 : D.R) := by
    rw [← script_pow_zero D ⟨2, Nat.prime_two⟩]
    exact script_good_pow D ⟨2, Nat.prime_two⟩ le_rfl
  have hc : (1 : D.R).cost D.n ≤ 0 := by
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
    obtain ⟨r, dv, xv, hdv, hxv, hsx⟩ := op_scalar_pay (S := D.S) (G := Gate) (1 : Hy D.K)
    have hlog := logHouse_eq_pay (by
      rwa [show Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = (1 : D.R) from
        (scalarHom (S := D.S) (K := D.K) (G := Gate)).map_one] at hsx)
    have h1ev : ∀ᶠ k in base r.stage, xv k = 1 := by
      have hx1 : germ r.stage xv = germ r.stage (fun _ => (1 : D.K)) := by
        rw [hxv]; change std (1 : D.K) = _; exact (germ_const r.stage (1 : D.K)).symm
      exact germ_eq.mp hx1
    have hlog0 : Op.logHouse (1 : D.R) = 0 := by
      rw [hlog, show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
      refine germ_eq.mpr (h1ev.mono fun k hk => ?_)
      apply le_antisymm
      · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, fun i j0 g w => ?_⟩
        by_cases hij : i = j0
        · subst hij
          rw [@Matrix.diagonal_apply_eq _ _ (dv k) _ _ i, MonoidAlgebra.coeff_single]
          by_cases hg : g = 1
          · subst hg; rw [Finsupp.single_apply, ite_eq_left rfl, hk, map_one, norm_one, Real.exp_zero]
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hg), map_zero, norm_zero, Real.exp_zero]
            norm_num
        · rw [@Matrix.diagonal_apply_ne _ _ (dv k) _ _ i j0 hij]
          change ‖w (0 : D.K)‖ ≤ Real.exp 0; rw [map_zero, norm_zero]; exact Real.exp_nonneg _
      · exact Real.sInf_nonneg fun _ h => h.1
    change sts (Op.logHouse (1 : D.R) / hnatToReal D.n) ≤ 0
    rw [hlog0, zero_div]
    refine csSup_le ⟨0, ?_⟩ fun a ha => ?_
    · change EmbedStd.up (0 : ℝ) ≤ (0 : Hy ℝ)
      rw [show (EmbedStd.up (0 : ℝ) : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm,
        show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm]
    · change EmbedStd.up a ≤ (0 : Hy ℝ) at ha
      have hev : ∀ᶠ _ : Sample in base .first, a ≤ (0 : ℝ) := by
        rw [show (EmbedStd.up a : Hy ℝ) = germ .first (fun _ => a) from (germ_const .first a).symm,
          show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const .first 0).symm] at ha
        exact (hyPred₂_iff (fun u v : ℝ => u ≤ v)).mp ha
      exact hev.exists.choose_spec
  have he := C.ev_send s h1 (w := v) (w' := w) (by linarith)
  rwa [baction_vert_one, Obj.Hom.id_comp] at he

theorem cabinet_ev_surjective_mono {D : Script} (C : CabinetFull D) (s : C.menu) {v w : ℝ}
    (h : v ≤ w) (hs : Function.Surjective (C.ev s v)) :
    Function.Surjective (C.ev s w) := fun y => by
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨C.send 1 v w x, congrArg (fun f => f x) (cabinet_ev_send_one C s h)⟩

theorem cabinet_deg_le_mass {D : Script} (C : CabinetFull D) (s : C.menu) (w : ℝ)
    (h : Function.Surjective (C.ev s w)) (X : (C.slot s).obj.Cut) :
    ((C.slot s).can w).deg X ≤ ↑((C.slot s).can w).mass := by
  have h₁ := (C.ev_integral s w).rebate ⊤ X ∅ 0 (by simp)
  rw [Finset.sum_empty, WithBot.coe_zero, add_zero, add_zero,
    (C.neutral w).top, zero_add] at h₁
  have hrange : (C.ev s w).map ⊤ = ⊤ := by
    erw [Obj.Hom.map_top]; exact Obj.Hom.range_eq_top.mpr h
  erw [hrange, top_sup_eq, WC.Bundle.deg_top] at h₁
  exact h₁.trans (add_le_of_nonpos_left ((C.neutral w).le _))

theorem cabinet_suffix_some {D : Script} (C : CabinetFull D) (s : C.menu) {v : C.menu}
    (h : v.val.Thin s.val) :
    C.suffix s (some v.val) = (C.res s v).ker := by
  unfold CabinetFull.suffix
  rw [fee_request_some h]
  rfl

theorem cabinet_fee_ordinary {D : Script} (C : CabinetFull D) (s : C.menu) :
    C.fee (Fee.ordinary s.val) = C.ordinary s := by
  unfold CabinetFull.fee
  rw [dite_eq_left (fee_valid_ordinary D s.prop)]
  rfl

theorem cabinet_fee_extra {D : Script} (C : CabinetFull D) {s : C.menu} {p : FeeProbe D}
    (h : Fee.Valid C.menu ⟨s.val, some p⟩) :
    C.fee ⟨s.val, some p⟩ = C.extra s p := by
  unfold CabinetFull.fee
  rw [dite_eq_left h]
  rfl

theorem cabinet_res_fee {D : Script} (C : CabinetFull D) {s t : C.menu}
    (h : t.val.Thin s.val) (w : ℝ) (hw : Function.Surjective (C.ev s w)) :
    ((C.slot s).can w).Fee ((C.slot t).can w) (C.res s t) ((C.slot s).can w).mass := by
  have a := WC.Bundle.Integral.prod (C.ev_integral s w) (C.ev_integral t w)
  have d := a.map ⊤
  have e : ((C.ev s w).prod (C.ev t w)).range = (C.res s t).graph := by
    apply Obj.Cut.ext; rintro ⟨x, y⟩
    rw [Obj.Hom.mem_range]
    change _ ↔ C.res s t x = y
    rw [← C.res_ev h]
    constructor
    · rintro ⟨z, e⟩; cases e; rfl
    · rintro rfl
      obtain ⟨z, rfl⟩ := hw x
      exact ⟨z, rfl⟩
  rw [(C.neutral w).top] at d
  have hmap : ((C.ev s w).prod (C.ev t w)).map ⊤ = (C.res s t).graph := by
    erw [Obj.Hom.map_top]; exact e
  erw [hmap] at d
  unfold WC.Bundle.Fee
  rw [WC.Bundle.deg_top]
  exact le_add_of_nonneg_left (d.trans (add_le_of_nonpos_left ((C.neutral w).le _)))

theorem cabinet_res_rational {D : Script} (C : CabinetFull D) {s t : C.menu}
    (h : t.val.Thin s.val) (w w' : ℝ) :
    ((C.slot s).can w).Rational ((C.slot t).can w') (C.res s t) := by
  obtain ⟨x, hx⟩ := C.surj s
  exact (((plate_rational_id (C.slot t) x w').comp ⟨_, cabinet_res_fee C h x hx⟩).comp
    (plate_rational_id (C.slot s) w x))

theorem cabinet_good_suffix {D : Script} (C : CabinetFull D) (s : C.menu) (v : Option Stamp) :
    ((C.slot s).can 0).Good (C.suffix s v) := by
  classical
  unfold CabinetFull.suffix
  cases h : Fee.request C.menu s.val v with
  | none => exact ((C.slot s).can 0).good_top
  | some t =>
    have hthin : t.val.Thin s.val := by
      cases v with
      | none => simp [Fee.request] at h
      | some u =>
        change (if h : u ∈ C.menu ∧ u.Thin s.val then some ⟨u, h.1⟩ else none) = some t at h
        by_cases hu : u ∈ C.menu ∧ u.Thin s.val
        · rw [dite_eq_left hu] at h; cases h; exact hu.2
        · rw [dite_eq_right hu] at h; cases h
    exact (cabinet_res_rational C hthin 0 0).ker

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05eCabinetLemmas
