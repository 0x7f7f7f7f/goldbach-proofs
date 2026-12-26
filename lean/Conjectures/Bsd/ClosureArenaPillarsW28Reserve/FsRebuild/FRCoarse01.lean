import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PackFull
import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0aContinuity
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0bSpec
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR02WcExtra

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 01/06: concatenation of the rebuild chain parts
   FR01bOpAnalysis, FR01cOpMore, FR03FsBase, FR05aBinCore. The FR02WcExtra part
   is imported from the merged module ClosureShaOpsSweetspotV2.FR02WcExtra. -/

section FR01bOpAnalysis

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/{Integral,House,Cost,Rat,Inverse}.lean`).

Pure-germ operator integrality, logHouse, cost, rationality, and subgroup-support
inverse lemmas directly anchored on `Conjectures.Bsd.ShaAvArenaV2.Op` + `FR01OpCore`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpExt

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

section Analysis

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-! ## 1. Integrality (`Op/Integral.lean`) -/

theorem integral_iff_pay {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.Integral ↔ ∀ᶠ k in base r.stage, ∀ i j g, IsIntegral ℤ ((av k i j).coeff g) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  exact ⟨fun h => op_base_all_of_reidx (p := fun M => ∀ i j g, IsIntegral ℤ ((M i j).coeff g)) pm.choose_spec.choose_spec ha h,
         fun h => op_base_all_of_reidx (p := fun M => ∀ i j g, IsIntegral ℤ ((M i j).coeff g)) ha pm.choose_spec.choose_spec h⟩

theorem integralAt_iff_pay {p : Nat.Primes} {v : FinEmb K p} {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.IntegralAt v ↔
      letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ᶠ k in base r.stage, ∀ i j g, ‖v ((av k i j).coeff g)‖ ≤ 1 := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  exact ⟨fun h => op_base_all_of_reidx (p := fun M => ∀ i j g, ‖v ((M i j).coeff g)‖ ≤ 1) pm.choose_spec.choose_spec ha h,
         fun h => op_base_all_of_reidx (p := fun M => ∀ i j g, ‖v ((M i j).coeff g)‖ ≤ 1) ha pm.choose_spec.choose_spec h⟩

def Binary (A : Op S K G) : Prop :=
  ∀ (i j : S) (gp : Hy G), A.coeff i j gp = 0 ∨ A.coeff i j gp = 1

theorem binary_zero : Binary (0 : Op S K G) := fun _ _ _ => Or.inl (coeff_zero ..)

theorem binary_one : Binary (1 : Op S K G) := fun i j gp => by
  classical rw [coeff_one]; split <;> simp

theorem binary_gate (g₀ : G) : Binary (Op.gate (S := S) (K := K) g₀) := fun i j gp => by
  classical rw [coeff_gate]; split <;> simp

private theorem binary_pay_aux {A : Op S K G} (h : Binary A) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
        ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)),
      pay r.stage av = payload A ∧
      ∀ᶠ k in base r.stage, ∀ i j g, (av k i j).coeff g = 0 ∨ (av k i j).coeff g = 1 := by
  classical
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine ⟨r, av, ha, ?_⟩
  by_contra hno
  have hfreq : ∃ᶠ k in base r.stage, ∃ i j g, (av k i j).coeff g ≠ 0 ∧ (av k i j).coeff g ≠ 1 := by
    simpa [not_or] using Filter.not_eventually.mp hno
  have hne_ev : ∀ᶠ k in base r.stage, Nonempty ((obj_single_tok S).choose_spec.choose (r k)) := by
    rcases (Ultrafilter.union_mem_iff.mp (show {k | Nonempty ((obj_single_tok S).choose_spec.choose (r k))} ∪
        {k | ¬ Nonempty ((obj_single_tok S).choose_spec.choose (r k))} ∈ uf.map (trim r.stage) from
        Filter.Eventually.of_forall fun k => em _)) with hp | hn
    · exact hp
    · exfalso; exact hfreq (Filter.Eventually.mono hn fun k hk hbad => let ⟨x, _, _, _⟩ := hbad; hk ⟨x⟩)
  obtain ⟨q, _, hqne⟩ := reindex_of_eventually hne_ev
  let rq := r.comp q
  let iv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
    if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ (av (q k) i j).coeff g ≠ 1 then hk.choose else (hqne k).some
  let jv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
    if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ (av (q k) i j).coeff g ≠ 1 then hk.choose_spec.choose else (hqne k).some
  let gv : Sample → G := fun k =>
    if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ (av (q k) i j).coeff g ≠ 1 then hk.choose_spec.choose_spec.choose else 1
  let i : S := fromPayload S (pay rq.stage iv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
  let j : S := fromPayload S (pay rq.stage jv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
  let gp : Hy G := germ rq.stage gv
  have hfreq_q : ∃ᶠ k in base rq.stage, ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ (av (q k) i j).coeff g ≠ 1 := by
    intro hno'
    apply hfreq
    exact (q.eqv.and hno').mono fun w hw => by
      change ¬ ∃ i j g, (av (trim r.stage w) i j).coeff g ≠ 0 ∧ (av (trim r.stage w) i j).coeff g ≠ 1
      rw [← hw.1]; exact hw.2
  have heq := h i j gp
  rw [op_coeff_eval A i j gp (r := rq) (op_reidx_pay ha q) (payload_fromPayload _ _).symm (payload_fromPayload _ _).symm rfl] at heq
  rcases heq with h0 | h1
  · rw [hy_zero_eq, ← germ_const rq.stage (0 : K)] at h0
    obtain ⟨k, hk_bad, hk0⟩ := (hfreq_q.and_eventually (germ_eq.mp h0)).exists
    have h1' : iv k = hk_bad.choose := dite_eq_left hk_bad
    have h2' : jv k = hk_bad.choose_spec.choose := dite_eq_left hk_bad
    have h3' : gv k = hk_bad.choose_spec.choose_spec.choose := dite_eq_left hk_bad
    change (av (q k) (iv k) (jv k)).coeff (gv k) = 0 at hk0
    rw [h1', h2', h3'] at hk0
    exact hk_bad.choose_spec.choose_spec.choose_spec.1 hk0
  · rw [hy_one_eq, ← germ_const rq.stage (1 : K)] at h1
    obtain ⟨k, hk_bad, hk1⟩ := (hfreq_q.and_eventually (germ_eq.mp h1)).exists
    have h1' : iv k = hk_bad.choose := dite_eq_left hk_bad
    have h2' : jv k = hk_bad.choose_spec.choose := dite_eq_left hk_bad
    have h3' : gv k = hk_bad.choose_spec.choose_spec.choose := dite_eq_left hk_bad
    change (av (q k) (iv k) (jv k)).coeff (gv k) = 1 at hk1
    rw [h1', h2', h3'] at hk1
    exact hk_bad.choose_spec.choose_spec.choose_spec.2 hk1

theorem Binary.integral {A : Op S K G} (h : Binary A) : A.Integral := by
  obtain ⟨r, av, ha, hv⟩ := binary_pay_aux h
  refine (integral_iff_pay ha).mpr (hv.mono fun k hk i j g => ?_)
  rcases hk i j g with e | e <;> rw [e]
  · exact isIntegral_zero
  · exact isIntegral_one

@[simp] theorem integral_zero : (0 : Op S K G).Integral := binary_zero.integral
@[simp] theorem integral_one : (1 : Op S K G).Integral := binary_one.integral
@[simp] theorem integral_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Integral := (binary_gate g₀).integral

theorem Integral.add {A B : Op S K G} (h : A.Integral) (k : B.Integral) : (A + B).Integral := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  refine (integral_iff_pay (op_add_pay ha hb)).mpr ?_
  filter_upwards [(integral_iff_pay ha).mp h, (integral_iff_pay hb).mp k] with w ha' hb' i j g
  exact (ha' i j g).add (hb' i j g)

theorem Integral.neg {A : Op S K G} (h : A.Integral) : (-A).Integral := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (integral_iff_pay (op_neg_pay ha)).mpr ?_
  filter_upwards [(integral_iff_pay ha).mp h] with w hw i j g
  exact (hw i j g).neg

theorem Integral.sub {A B : Op S K G} (h : A.Integral) (k : B.Integral) : (A - B).Integral := by
  rw [sub_eq_add_neg]; exact Integral.add h (Integral.neg k)

private theorem mul_mem_aux {I : Type} (hf : Fintype I) (R : Subring K)
    (A B : Matrix I I (MonoidAlgebra K G))
    (h : ∀ i j g, (A i j).coeff g ∈ R) (k : ∀ i j g, (B i j).coeff g ∈ R) :
    ∀ i j g, ((@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _) A B) i j).coeff g ∈ R := by
  letI := hf
  intro i j g
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_mem fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact sum_mem fun _ _ => mul_mem (h ..) (k ..)

theorem Integral.mul {A B : Op S K G} (h : A.Integral) (k : B.Integral) : (A * B).Integral := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hmul := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd ha' hb'
  refine (integral_iff_pay hmul).mpr ?_
  filter_upwards [(integral_iff_pay ha').mp h, (integral_iff_pay hb').mp k] with w ha'w hb'w
  exact mul_mem_aux (fv (qd w)) (integralClosure ℤ K).toSubring (av (q w)) (bv (q w)) ha'w hb'w

/-! ## 2. Log-House & Cost (`Op/House.lean`, `Op/Cost.lean`) -/

theorem logHouse_eval [NumberField K] {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.logHouse = germ r.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((av k i j).coeff g)‖ ≤ Real.exp c}) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  have hdef : A.logHouse = germ pm.choose.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((pm.choose_spec.choose k i j).coeff g)‖ ≤ Real.exp c}) := rfl
  rw [hdef]
  let jt := pm.choose.stage.joint r.stage
  let q1 := Reidx.grow (Stage.le_joint_left pm.choose.stage r.stage)
  let q2 := Reidx.grow (Stage.le_joint_right pm.choose.stage r.stage)
  rw [← germ_reidx q1, ← germ_reidx q2]
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (pm.choose (q1 k)) =
      (obj_single_tok S).choose_spec.choose (r (q2 k)) :=
    geq.mp (by
      calc g jt (fun k => (obj_single_tok S).choose_spec.choose (pm.choose (q1 k)))
          = g pm.choose.stage (fun k => (obj_single_tok S).choose_spec.choose (pm.choose k)) :=
            g_reidx q1 (fun k => (obj_single_tok S).choose_spec.choose (pm.choose k))
        _ = S.token := (g_reidx pm.choose _).trans (elem_tok_rep S).symm
        _ = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) := (elem_tok_rep S).trans (g_reidx r _).symm
        _ = g jt (fun k => (obj_single_tok S).choose_spec.choose (r (q2 k))) :=
            (g_reidx q2 (fun k => (obj_single_tok S).choose_spec.choose (r k))).symm)
  have hpay := geq.mp (show pay jt (fun k => pm.choose_spec.choose (q1 k)) = pay jt (fun k => av (q2 k)) from
    (pay_reidx q1 _).trans (pm.choose_spec.choose_spec.trans (ha.symm.trans (pay_reidx q2 _).symm)))
  apply germ_eq.mpr
  filter_upwards [hα, hpay] with k hαk hpk
  have hfn : ∀ {β₁ β₂ : Type} (hβ : β₁ = β₂)
      (m₁ : Matrix β₁ β₁ (MonoidAlgebra K G)) (m₂ : Matrix β₂ β₂ (MonoidAlgebra K G)),
      (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁⟩ : D.{0}) = ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂⟩ →
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((m₁ i j).coeff g)‖ ≤ Real.exp c} =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((m₂ i j).coeff g)‖ ≤ Real.exp c} := by
    intro β₁ β₂ hβ m₁ m₂ hm
    subst hβ; rw [dyn_inj hm]
  exact hfn hαk _ _ hpk

theorem Binary.logHouse_zero [NumberField K] {A : Op S K G} (h : Binary A) :
    A.logHouse = 0 := by
  obtain ⟨r, av, ha, hv⟩ := binary_pay_aux h
  rw [logHouse_eval ha]
  apply germ_eq_std.mpr
  refine hv.mono fun k hk => ?_
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨le_rfl, fun i j g v => ?_⟩
    rcases hk i j g with e | e <;> rw [e] <;> simp
  · refine le_csInf ⟨0, le_rfl, fun i j g v => by rcases hk i j g with e | e <;> rw [e] <;> simp⟩
      fun _ hc => hc.1

theorem Binary.cost_zero [NumberField K] {A : Op S K G} (h : Binary A) (n : Hy ℕ) :
    Op.cost n A = 0 := by
  rw [Op.cost, h.logHouse_zero, zero_div]
  change sSup {a : ℝ | std a ≤ (0 : Hy ℝ)} = 0
  have hset : {a : ℝ | std a ≤ (0 : Hy ℝ)} = Set.Iic 0 := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_Iic]
    show std a ≤ std 0 ↔ a ≤ 0
    exact std_strictMono.le_iff_le
  rw [hset, csSup_Iic]

theorem logHouse_nonneg' [NumberField K] (A : Op S K G) : (0 : Hy ℝ) ≤ A.logHouse := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  rw [logHouse_eval ha]
  show hyPred₂ (· ≤ ·) (0 : Hy ℝ) (germ r.stage _)
  rw [hy_zero_eq, ← germ_const r.stage (0 : ℝ)]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun _ =>
    Real.sInf_nonneg fun _ hc => hc.1)

theorem Binary.good [NumberField K] {n : Hy ℕ} {A : Op S K G}
    (h : Binary A) (hs : A.FiniteSupport) : Op.Good n A := by
  refine ⟨hs, h.integral, ?_⟩
  rw [h.logHouse_zero]
  exact ⟨1, by simp⟩

@[simp] theorem good_zero [NumberField K] {n : Hy ℕ} : Op.Good n (0 : Op S K G) :=
  binary_zero.good (supported_zero {1} |> fun h => ⟨{1}, Set.finite_singleton _, h⟩)

@[simp] theorem good_one [NumberField K] {n : Hy ℕ} : Op.Good n (1 : Op S K G) :=
  binary_one.good (Pure.supp pure_one)

@[simp] theorem good_gate [NumberField K] {n : Hy ℕ} (g₀ : G) :
    Op.Good n (Op.gate (S := S) (K := K) g₀) :=
  (binary_gate g₀).good (finiteSupport_gate g₀)

@[simp] theorem rat_zero [NumberField K] {n : Hy ℕ} : Op.Rat n (0 : Op S K G) :=
  ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by rw [scalar_one, one_mul]; exact good_zero⟩

@[simp] theorem rat_one [NumberField K] {n : Hy ℕ} : Op.Rat n (1 : Op S K G) :=
  ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by rw [scalar_one, one_mul]; exact good_one⟩

@[simp] theorem rat_gate [NumberField K] {n : Hy ℕ} (g₀ : G) :
    Op.Rat n (Op.gate (S := S) (K := K) g₀) :=
  ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by rw [scalar_one, one_mul]; exact good_gate g₀⟩

end Analysis

end Conjectures.Bsd.FsRebuildFixed.OpExt

end

end FR01bOpAnalysis

section FR01cOpMore

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/{House,Cost,Rat,Exponent,Power}.lean`).

Direct pure-germ proofs of `Bdd`, `Good.{neg,add,sub,mul,piece,sum}`,
`Rat.{neg,add,sub,mul,inv,piece,sum,common}`, and `qExponent`/`qLog`/`qScalar`/`qpow`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpExt

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

section CostAndRat

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-! ## 1. Growth / `Hy ℝ` Order Helpers -/

theorem grow_two_iff {x y : Hy ℝ} :
    Grow (2 : Hy ℝ) x y ↔ ∃ k : ℕ, |x| ≤ (2 : Hy ℝ) ^ k * |y| := by
  unfold Grow
  have h2 : max (2 : Hy ℝ) |(2 : Hy ℝ)| = 2 := by
    have : |(2 : Hy ℝ)| = 2 := abs_of_nonneg (by norm_num)
    rw [this, max_self]
  simp only [h2]

theorem much_two_lt {x y : Hy ℝ} (h : Much (2 : Hy ℝ) x y) (k : ℕ) :
    (2 : Hy ℝ) ^ k * |x| < |y| := by
  by_contra hge
  push Not at hge
  exact h (grow_two_iff.mpr ⟨k, hge⟩)

theorem hnatToReal_nonneg (n : Hy ℕ) : (0 : Hy ℝ) ≤ hnatToReal n := by
  obtain ⟨j, nv, hn'⟩ := hy_single_germ n
  unfold hnatToReal
  rw [← hn']
  have hm : hyMap (fun m : ℕ => (m : ℝ)) (germ j nv) = germ j (fun w => (nv w : ℝ)) := hyMap_germ ..
  rw [hm]
  change hyPred₂ (· ≤ ·) (0 : Hy ℝ) (germ j (fun w => (nv w : ℝ)))
  rw [hy_zero_eq, ← germ_const j (0 : ℝ)]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem std_le_of_much_one {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n)) (c : ℝ) :
    std c ≤ hnatToReal n := by
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hpos : (0 : Hy ℝ) ≤ hnatToReal n := hnatToReal_nonneg n
  have h1 : (2 : Hy ℝ) ^ k * |(1 : Hy ℝ)| < |hnatToReal n| := much_two_lt hn k
  rw [abs_one, mul_one, abs_of_nonneg hpos] at h1
  have hck : c ≤ (2 : ℝ) ^ k := by
    have : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self.le : k ≤ 2 ^ k)
    linarith
  have hstd : std c ≤ std ((2 : ℝ) ^ k) := std_strictMono.monotone hck
  have hpow : ∀ m : ℕ, std ((2 : ℝ) ^ m) = (2 : Hy ℝ) ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
    | succ m ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
  exact hstd.trans ((hpow k) ▸ h1.le)

theorem hnatToReal_pos_of_much {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n)) :
    (0 : Hy ℝ) < hnatToReal n := by
  have h1 : (1 : Hy ℝ) ≤ hnatToReal n := by
    simpa [hy_one_eq] using std_le_of_much_one hn 1
  exact lt_of_lt_of_le (by norm_num) h1

/-! ## 2. Log-House Algebra (`Op/House.lean`) -/

private theorem logHouse_set_nonempty {α : Type} [Finite α] [NumberField K]
    (M : Matrix α α (MonoidAlgebra K G)) :
    {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((M i j).coeff g)‖ ≤ Real.exp c}.Nonempty := by
  classical
  let s : Set ℝ := Set.range fun t : (Σ i : α, Σ j : α, (M i j).coeff.support) × Arch K =>
    ‖t.2 ((M t.1.1 t.1.2.1).coeff t.1.2.2)‖
  have hfin : s.Finite := Set.finite_range _
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun i j g v => ?_⟩
  by_cases hg : (M i j).coeff g = 0
  · rw [hg, map_zero, norm_zero]; exact Real.exp_nonneg _
  · have hm : ‖v ((M i j).coeff g)‖ ≤ B :=
      hB ⟨(⟨i, j, ⟨g, Finsupp.mem_support_iff.mpr hg⟩⟩, v), rfl⟩
    have hle : B ≤ max 0 B := le_max_right _ _
    linarith [Real.add_one_le_exp (max 0 B)]

private theorem logHouse_mem_pay {α : Type} [Finite α] [NumberField K]
    (M : Matrix α α (MonoidAlgebra K G)) :
    let c := sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((M i j).coeff g)‖ ≤ Real.exp c}
    0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((M i j).coeff g)‖ ≤ Real.exp c := by
  let s := {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((M i j).coeff g)‖ ≤ Real.exp c}
  have hclosed : IsClosed s := by
    have : s = Set.Ici (0 : ℝ) ∩ ⋂ i, ⋂ j, ⋂ g, ⋂ v : Arch K,
        {c : ℝ | ‖v ((M i j).coeff g)‖ ≤ Real.exp c} := by
      ext c; simp [s]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const Real.continuous_exp)
  exact hclosed.csInf_mem (logHouse_set_nonempty M) ⟨0, fun _ hc => hc.1⟩

private theorem norm_sum_exp_le {ι : Type} (s : Finset ι) {f : ι → ℂ} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp b) (h : ∀ i ∈ s, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (a + b) := by
  calc ‖∑ i ∈ s, f i‖
      ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ s, Real.exp a := Finset.sum_le_sum h
    _ = (s.card : ℝ) * Real.exp a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp b * Real.exp a := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _ = Real.exp (a + b) := by rw [← Real.exp_add, add_comm]

theorem logHouse_neg [NumberField K] (A : Op S K G) : (-A).logHouse = A.logHouse := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  rw [logHouse_eval (op_neg_pay ha), logHouse_eval ha]
  apply germ_eq.mpr
  filter_upwards with k
  congr 1; ext c; simp

private def matLogHouse {α : Type} [NumberField K]
    (M : Matrix α α (MonoidAlgebra K G)) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((M i j).coeff g)‖ ≤ Real.exp c}

private theorem matLogHouse_nonneg {α : Type} [NumberField K]
    (M : Matrix α α (MonoidAlgebra K G)) : 0 ≤ matLogHouse M :=
  Real.sInf_nonneg fun _ hc => hc.1

private theorem matLogHouse_add_le {α : Type} [Finite α] [NumberField K]
    (A B : Matrix α α (MonoidAlgebra K G)) :
    matLogHouse (A + B) ≤ matLogHouse A + matLogHouse B + 1 := by
  have hc1 := matLogHouse_nonneg A
  have hc2 := matLogHouse_nonneg B
  obtain ⟨_, hM1⟩ := logHouse_mem_pay A
  obtain ⟨_, hM2⟩ := logHouse_mem_pay B
  refine csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨by linarith, fun i j g v => ?_⟩
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  have e1 := Real.exp_le_exp.mpr (le_add_of_nonneg_right hc2 (a := matLogHouse A))
  have e2 := Real.exp_le_exp.mpr (le_add_of_nonneg_left hc1 (a := matLogHouse B))
  calc ‖v ((A i j).coeff g) + v ((B i j).coeff g)‖
      ≤ ‖v ((A i j).coeff g)‖ + ‖v ((B i j).coeff g)‖ := norm_add_le _ _
    _ ≤ Real.exp (matLogHouse A) + Real.exp (matLogHouse B) := by unfold matLogHouse; linarith [hM1 i j g v, hM2 i j g v]
    _ ≤ 2 * Real.exp (matLogHouse A + matLogHouse B) := by linarith
    _ ≤ Real.exp 1 * Real.exp (matLogHouse A + matLogHouse B) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (matLogHouse A + matLogHouse B + 1) := by rw [← Real.exp_add, add_comm]

private theorem matLogHouse_mul_le {α : Type} (hf : Fintype α) (hd : DecidableEq α) [NumberField K]
    (A B : Matrix α α (MonoidAlgebra K G)) {s : Finset G}
    (hs : ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ s) :
    matLogHouse (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _) A B) ≤
      matLogHouse A + matLogHouse B + (s.card : ℝ) + Real.log (Nat.card α : ℝ) := by
  letI := hf; letI := hd
  have hc1 := matLogHouse_nonneg A
  have hc2 := matLogHouse_nonneg B
  obtain ⟨_, hM1⟩ := logHouse_mem_pay A
  obtain ⟨_, hM2⟩ := logHouse_mem_pay B
  have hlog_nn : 0 ≤ Real.log (Nat.card α : ℝ) := Real.log_natCast_nonneg _
  refine csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨by linarith [Nat.cast_nonneg (α := ℝ) s.card], fun i j g v => ?_⟩
  have hne_card : 0 < Nat.card α := Nat.card_pos_iff.mpr ⟨⟨i⟩, inferInstance⟩
  have hcard_exp : ((Finset.univ : Finset α).card : ℝ) ≤ Real.exp (Real.log (Nat.card α : ℝ)) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Real.exp_log (by exact_mod_cast hne_card)]
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine norm_sum_exp_le Finset.univ hcard_exp fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
  have hsub : ((A i l).coeff.support : Finset G) ⊆ s :=
    fun g' hg' => hs i l g' (Finsupp.mem_support_iff.mp hg')
  have hscard : ((A i l).coeff.support.card : ℝ) ≤ Real.exp (s.card : ℝ) := by
    have h1 : ((A i l).coeff.support.card : ℝ) ≤ (s.card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    linarith [Real.add_one_le_exp (s.card : ℝ)]
  refine norm_sum_exp_le _ hscard fun g' _ => ?_
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hM1 i l g' v) (hM2 l j _ v) (norm_nonneg _) (Real.exp_nonneg _)

private theorem matLogHouse_piece_le {α : Type} [Finite α] [NumberField K]
    (A : Matrix α α (MonoidAlgebra K G)) (g₀ : G) :
    matLogHouse (A.map fun m => MonoidAlgebra.single (1 : G) (m.coeff g₀)) ≤ matLogHouse A := by
  obtain ⟨hc, hM⟩ := logHouse_mem_pay A
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, fun i j g v => ?_⟩
  classical
  change ‖v ((Finsupp.single (1 : G) ((A i j).coeff g₀)) g)‖ ≤ Real.exp (matLogHouse A)
  rw [Finsupp.single_apply]
  by_cases hg : (1 : G) = g
  · rw [ite_eq_left hg]; exact hM i j g₀ v
  · rw [ite_eq_right hg, map_zero, norm_zero]; exact Real.exp_nonneg _

private theorem matLogHouse_scalar_mul_le {α : Type} (hf : Fintype α) (hd : DecidableEq α) [NumberField K]
    (c : K) (A : Matrix α α (MonoidAlgebra K G)) :
    matLogHouse (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _)
      (@Matrix.diagonal α _ hd _ (fun _ => MonoidAlgebra.single (1 : G) c)) A) ≤
    matLogHouse (@Matrix.diagonal α _ hd _ (fun _ => MonoidAlgebra.single (1 : G) c)) + matLogHouse A := by
  letI := hf; letI := hd
  have hc1 := matLogHouse_nonneg (Matrix.diagonal fun _ : α => MonoidAlgebra.single (1 : G) c)
  have hc2 := matLogHouse_nonneg A
  obtain ⟨_, hM1⟩ := logHouse_mem_pay (Matrix.diagonal fun _ : α => MonoidAlgebra.single (1 : G) c)
  obtain ⟨_, hM2⟩ := logHouse_mem_pay A
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by linarith, fun i j g v => ?_⟩
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul, map_mul, norm_mul, Real.exp_add]
  have h1 := hM1 i i 1 v
  rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact mul_le_mul h1 (hM2 i j g v) (norm_nonneg _) (Real.exp_nonneg _)

theorem logHouse_add_le [NumberField K] (A B : Op S K G) :
    (A + B).logHouse ≤ A.logHouse + B.logHouse + 1 := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  let q := qf
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  rw [logHouse_eval (r := r.comp q) (op_add_pay (r := r.comp q) ha' hb'),
      logHouse_eval (r := r.comp q) ha', logHouse_eval (r := r.comp q) hb']
  have h1 : (1 : Hy ℝ) = germ (r.comp q).stage (fun _ => (1 : ℝ)) := by
    rw [hy_one_eq, ← germ_const]
  rw [h1, germ_add', germ_add']
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards with k
  exact @matLogHouse_add_le _ _ _ _ _ (@Finite.of_fintype _ (fv k)) _ (av (q.run k)) (bv (q.run k))

theorem logHouse_mul_le [NumberField K] (A B : Op S K G) {s : Finset G}
    (hs : A.Supported (s : Set G)) :
    (A * B).logHouse ≤ A.logHouse + B.logHouse + std (s.card : ℝ) + hlog (hnatToReal (hcard S)) := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hmul := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd ha' hb'
  have hs_ev := (supported_iff_pay (r := (r.comp qf).comp qd) ha').mp hs
  rw [logHouse_eval (r := (r.comp qf).comp qd) hmul,
      logHouse_eval (r := (r.comp qf).comp qd) ha',
      logHouse_eval (r := (r.comp qf).comp qd) hb']
  have hsc : std (s.card : ℝ) = germ ((r.comp qf).comp qd).stage (fun _ => (s.card : ℝ)) := by
    rw [← germ_const]
  have hhlog : hlog (hnatToReal (hcard S)) = germ ((r.comp qf).comp qd).stage
      (fun k => Real.log (Nat.card ((obj_single_tok S).choose_spec.choose (r.run (q.run k))) : ℝ)) := by
    unfold hlog hnatToReal hcard
    have htok : (germEquiv ℕ).symm (GermKit.G.map Nat.card S.token) =
        germ ((r.comp qf).comp qd).stage (fun k => Nat.card ((obj_single_tok S).choose_spec.choose (r.run (q.run k)))) := by
      have h1 : S.token = g ((r.comp qf).comp qd).stage
          (fun k => (obj_single_tok S).choose_spec.choose (r.run (q.run k))) :=
        (elem_tok_rep S).trans ((g_reidx r _).symm.trans (g_reidx q _).symm)
      apply (germEquiv ℕ).injective
      rw [Equiv.apply_symm_apply]
      exact (congrArg (GermKit.G.map Nat.card) h1).trans ((GermKit.G.map_g ..).trans (germEquiv_germ ..).symm)
    rw [htok, hyMap_germ, hyMap_germ]
  rw [hsc, hhlog, germ_add', germ_add', germ_add']
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards [hs_ev] with k hsk
  exact matLogHouse_mul_le (fv (qd.run k)) (dv k) (av (q.run k)) (bv (q.run k)) hsk

theorem logHouse_piece_le [NumberField K] (A : Op S K G) (g₀ : G) :
    (piece A g₀).logHouse ≤ A.logHouse := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  have ha' := op_reidx_pay ha qf
  rw [logHouse_eval (r := r.comp qf) (piece_pay g₀ (r := r.comp qf) ha'),
      logHouse_eval (r := r.comp qf) ha']
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards with k
  exact @matLogHouse_piece_le _ _ _ _ _ (@Finite.of_fintype _ (fv k)) _ (av (qf.run k)) g₀

private theorem matLogHouse_scalar_le {α : Type} (hd : DecidableEq α) [NumberField K]
    (a : K) (c : ℝ) (h0 : 0 ≤ c) (hb : ∀ v : Arch K, ‖v a‖ ≤ Real.exp c) :
    matLogHouse (@Matrix.diagonal α _ hd _ (fun _ => MonoidAlgebra.single (1 : G) a)) ≤ c := by
  letI := hd
  refine csInf_le ⟨0, fun _ h' => h'.1⟩ ⟨h0, fun i j g v => ?_⟩
  rw [Matrix.diagonal_apply]
  split_ifs with hij
  · classical
    change ‖v ((Finsupp.single (1 : G) a) g)‖ ≤ Real.exp c
    rw [Finsupp.single_apply]
    by_cases hg : (1 : G) = g
    · rw [ite_eq_left hg]; exact hb v
    · rw [ite_eq_right hg, map_zero, norm_zero]; exact Real.exp_nonneg _
  · simp [Real.exp_nonneg]

theorem logHouse_scalar_le [NumberField K] (x : Hy K) {c : Hy ℝ}
    (hc : (0 : Hy ℝ) ≤ c)
    (h : hyPred₂ (fun (a : K) (r : ℝ) => ∀ v : Arch K, ‖v a‖ ≤ Real.exp r) x c) :
    (Op.scalar (S := S) (G := G) x).logHouse ≤ c := by
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨jc, cv, hc_eq⟩ := hy_single_germ c
  let jt := r.stage.joint jc
  let q1 := Reidx.grow (Stage.le_joint_left r.stage jc)
  let q2 := Reidx.grow (Stage.le_joint_right r.stage jc)
  have hs' := op_reidx_pay hs q1
  have hxv' : germ jt (fun k => xv (q1 k)) = x := (germ_reidx q1 xv).trans hxv
  have hcv' : germ jt (fun k => cv (q2 k)) = c := (germ_reidx q2 cv).trans hc_eq
  rw [logHouse_eval (r := r.comp q1) hs', ← hcv']
  have h0 : ∀ᶠ k in base jt, (0 : ℝ) ≤ cv (q2 k) := by
    rw [← hcv', hy_zero_eq, ← germ_const jt (0 : ℝ)] at hc
    exact (hyPred₂_iff (· ≤ ·)).mp hc
  have hb : ∀ᶠ k in base jt, ∀ v : Arch K, ‖v (xv (q1 k))‖ ≤ Real.exp (cv (q2 k)) := by
    rw [← hxv', ← hcv'] at h
    exact (hyPred₂_iff _).mp h
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards [h0, hb] with k h0k hbk
  exact matLogHouse_scalar_le (dv (q1 k)) (xv (q1 k)) (cv (q2 k)) h0k hbk

theorem logHouse_scalar_mul_le [NumberField K] (x : Hy K) (A : Op S K G) :
    (Op.scalar (S := S) (G := G) x * A).logHouse ≤
      (Op.scalar (S := S) (G := G) x).logHouse + A.logHouse := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  obtain ⟨rs, dvs, xv, hdvs, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) x
  let jt := (r.comp q).stage.joint rs.stage
  let q1 := Reidx.grow (Stage.le_joint_left (r.comp q).stage rs.stage)
  let q2 := Reidx.grow (Stage.le_joint_right (r.comp q).stage rs.stage)
  have hf1 := (pay_reidx q1 (fun k => fv (qd k))).trans ((pay_reidx qd fv).trans hf)
  have hd1 := (pay_reidx q1 dv).trans hd
  have ha1 := op_reidx_pay ha' q1
  have hdv_eq : ∀ᶠ k in base jt,
      (⟨DecidableEq ((obj_single_tok S).choose_spec.choose (r.run (q.run (q1 k)))), dv (q1 k)⟩ : D.{0}) =
      ⟨DecidableEq ((obj_single_tok S).choose_spec.choose (rs.run (q2 k))), dvs (q2 k)⟩ :=
    geq.mp (hd1.trans (hdvs.symm.trans (pay_reidx q2 dvs).symm))
  have hs1 : pay jt (fun k =>
      @Matrix.diagonal ((obj_single_tok S).choose_spec.choose (r.run (q.run (q1 k)))) _ (dv (q1 k)) _
        (fun _ => MonoidAlgebra.single (1 : G) (xv (q2 k)))) = payload (Op.scalar (S := S) (G := G) x) := by
    refine Eq.trans ?_ ((pay_reidx q2 _).trans hs)
    apply geq.mpr
    have hα : ∀ᶠ k in base jt,
        (obj_single_tok S).choose_spec.choose (r.run (q.run (q1 k))) =
        (obj_single_tok S).choose_spec.choose (rs.run (q2 k)) :=
      geq.mp (by
        calc g jt (fun k => (obj_single_tok S).choose_spec.choose (r.run (q.run (q1 k))))
            = g (r.comp q).stage (fun k => (obj_single_tok S).choose_spec.choose (r.run (q.run k))) :=
              g_reidx q1 (fun k => (obj_single_tok S).choose_spec.choose (r.run (q.run k)))
          _ = S.token := (g_reidx (r.comp q) _).trans (elem_tok_rep S).symm
          _ = g rs.stage (fun k => (obj_single_tok S).choose_spec.choose (rs.run k)) :=
              (elem_tok_rep S).trans (g_reidx rs _).symm
          _ = g jt (fun k => (obj_single_tok S).choose_spec.choose (rs.run (q2 k))) :=
              (g_reidx q2 (fun k => (obj_single_tok S).choose_spec.choose (rs.run k))).symm)
    filter_upwards [hα, hdv_eq] with k hαk hdk
    have hfn : ∀ {β₁ β₂ : Type} (hβ : β₁ = β₂) (d₁ : DecidableEq β₁) (d₂ : DecidableEq β₂) (c : K),
        (⟨Matrix β₁ β₁ (MonoidAlgebra K G), @Matrix.diagonal β₁ _ d₁ _ (fun _ => MonoidAlgebra.single (1 : G) c)⟩ : D.{0}) =
        ⟨Matrix β₂ β₂ (MonoidAlgebra K G), @Matrix.diagonal β₂ _ d₂ _ (fun _ => MonoidAlgebra.single (1 : G) c)⟩ := by
      intro β₁ β₂ hβ d₁ d₂ c; subst hβ; cases Subsingleton.elim d₁ d₂; rfl
    exact hfn hαk _ _ _
  have hmul := op_mul_pay (r := (r.comp q).comp q1) hf1 hd1 hs1 ha1
  rw [logHouse_eval (r := (r.comp q).comp q1) hmul,
      logHouse_eval (r := (r.comp q).comp q1) hs1,
      logHouse_eval (r := (r.comp q).comp q1) ha1, germ_add']
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards with k
  exact matLogHouse_scalar_mul_le (fv (qd (q1 k))) (dv (q1 k)) (xv (q2 k)) (av (q.run (q1 k)))

/-! ## 3. `Good` and `Rat` Closure (`Op/Cost.lean`, `Op/Rat.lean`) -/

theorem grow_of_nonneg_le {x y : Hy ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Grow (2 : Hy ℝ) x y :=
  grow_two_iff.mpr ⟨0, by rw [pow_zero, one_mul, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy⟩

theorem grow_add {x y z : Hy ℝ} (hx : Grow (2 : Hy ℝ) x z) (hy : Grow (2 : Hy ℝ) y z) :
    Grow (2 : Hy ℝ) (x + y) z := by
  obtain ⟨a, ha⟩ := grow_two_iff.mp hx
  obtain ⟨b, hb⟩ := grow_two_iff.mp hy
  refine grow_two_iff.mpr ⟨max a b + 1, ?_⟩
  have h1 : (2 : Hy ℝ) ^ a ≤ (2 : Hy ℝ) ^ (max a b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_left a b)
  have h2 : (2 : Hy ℝ) ^ b ≤ (2 : Hy ℝ) ^ (max a b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right a b)
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ (2 : Hy ℝ) ^ a * |z| + (2 : Hy ℝ) ^ b * |z| := add_le_add ha hb
    _ ≤ (2 : Hy ℝ) ^ (max a b) * |z| + (2 : Hy ℝ) ^ (max a b) * |z| := by
        gcongr
    _ = (2 : Hy ℝ) ^ (max a b + 1) * |z| := by rw [pow_succ]; ring

theorem Good.neg [NumberField K] {n : Hy ℕ} {A : Op S K G} (h : Op.Good n A) :
    Op.Good n (-A) :=
  ⟨let ⟨t, hf, hs⟩ := h.supp; ⟨t, hf, Supported.neg hs⟩, Integral.neg h.integral, by rw [logHouse_neg]; exact h.bound⟩

theorem Good.piece [NumberField K] {n : Hy ℕ} {A : Op S K G} (h : Op.Good n A) (g₀ : G) :
    Op.Good n (piece A g₀) :=
  ⟨Pure.supp (pure_piece A g₀), by
      obtain ⟨r, av, ha⟩ := op_exists_pay A
      refine (integral_iff_pay (piece_pay g₀ ha)).mpr ?_
      filter_upwards [(integral_iff_pay ha).mp h.integral] with k hk i j g
      classical
      change IsIntegral ℤ ((Finsupp.single (1 : G) ((av k i j).coeff g₀)) g)
      rw [Finsupp.single_apply]
      by_cases hg : (1 : G) = g
      · rw [ite_eq_left hg]; exact hk i j g₀
      · rw [ite_eq_right hg]; exact isIntegral_zero,
    by
      have hle := logHouse_piece_le A g₀
      have hnn := logHouse_nonneg' (OpExt.piece A g₀)
      obtain ⟨a, ha⟩ := grow_two_iff.mp h.bound
      refine grow_two_iff.mpr ⟨a, ?_⟩
      rw [abs_of_nonneg hnn]
      exact hle.trans ((le_abs_self _).trans ha)⟩

theorem Good.add [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Good n A) (k : Op.Good n B) : Op.Good n (A + B) := by
  refine ⟨FiniteSupport.add h.supp k.supp, Integral.add h.integral k.integral, ?_⟩
  have h1 : Grow (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n) :=
    grow_of_nonneg_le (by norm_num) (by simpa [hy_one_eq] using std_le_of_much_one (Fits.large (S := S) (n := n)) 1)
  have hsum := grow_add (grow_add h.bound k.bound) h1
  obtain ⟨a, ha⟩ := grow_two_iff.mp hsum
  refine grow_two_iff.mpr ⟨a, ?_⟩
  rw [abs_of_nonneg (logHouse_nonneg' (A + B))]
  exact (logHouse_add_le A B).trans ((le_abs_self _).trans ha)

theorem Good.sub [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Good n A) (k : Op.Good n B) : Op.Good n (A - B) := by
  rw [sub_eq_add_neg]; exact Good.add h (Good.neg k)

theorem Good.mul [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Good n A) (k : Op.Good n B) : Op.Good n (A * B) := by
  obtain ⟨s, hs⟩ := FiniteSupport.finset h.supp
  refine ⟨FiniteSupport.mul h.supp k.supp, Integral.mul h.integral k.integral, ?_⟩
  have hsc : Grow (2 : Hy ℝ) (std (s.card : ℝ)) (hnatToReal n) :=
    grow_of_nonneg_le (by rw [hy_zero_eq]; exact std_strictMono.monotone (Nat.cast_nonneg _))
      (std_le_of_much_one (Fits.large (S := S) (n := n)) (s.card : ℝ))
  have hlg : Grow (2 : Hy ℝ) (hlog (hnatToReal (hcard S))) (hnatToReal n) :=
    grow_two_iff.mpr ⟨0, by simpa using (much_two_lt (Fits.small (S := S) (n := n)) 0).le⟩
  have hsum := grow_add (grow_add (grow_add h.bound k.bound) hsc) hlg
  obtain ⟨a, ha⟩ := grow_two_iff.mp hsum
  refine grow_two_iff.mpr ⟨a, ?_⟩
  rw [abs_of_nonneg (logHouse_nonneg' (A * B))]
  exact (logHouse_mul_le A B hs).trans ((le_abs_self _).trans ha)

theorem good_sum [NumberField K] {n : Hy ℕ} [Fits S n] {ι : Type*} (s : Finset ι)
    {f : ι → Op S K G} (h : ∀ i ∈ s, Op.Good n (f i)) : Op.Good n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Good.add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Good.rat [NumberField K] {n : Hy ℕ} {A : Op S K G} (h : Op.Good n A) : Op.Rat n A :=
  ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by rw [scalar_one, one_mul]; exact h⟩

theorem Rat.neg [NumberField K] {n : Hy ℕ} {A : Op S K G} (h : Op.Rat n A) : Op.Rat n (-A) := by
  obtain ⟨x, hx, gx, k⟩ := h
  exact ⟨x, hx, gx, by rw [mul_neg]; exact Good.neg k⟩

theorem Rat.add [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Rat n A) (k : Op.Rat n B) : Op.Rat n (A + B) := by
  obtain ⟨x, hx, gx, a⟩ := h
  obtain ⟨y, hy, gy, b⟩ := k
  refine ⟨x * y, mul_ne_zero hx hy, by rw [scalar_mul]; exact Good.mul gx gy, ?_⟩
  rw [mul_add, scalar_mul, mul_assoc, mul_assoc, (scalar_commute x _).left_comm A]
  exact Good.add (Good.mul gy a) (Good.mul gx b)

theorem Rat.sub [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Rat n A) (k : Op.Rat n B) : Op.Rat n (A - B) := by
  rw [sub_eq_add_neg]; exact Rat.add h (Rat.neg k)

theorem Rat.mul [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (h : Op.Rat n A) (k : Op.Rat n B) : Op.Rat n (A * B) := by
  obtain ⟨x, hx, gx, a⟩ := h
  obtain ⟨y, hy, gy, b⟩ := k
  refine ⟨x * y, mul_ne_zero hx hy, by rw [scalar_mul]; exact Good.mul gx gy, ?_⟩
  rw [scalar_mul, mul_assoc, (scalar_commute y A).left_comm B, ← mul_assoc]
  exact Good.mul a b

theorem Rat.inv [NumberField K] {n : Hy ℕ} {x : Hy K}
    (h : Op.Rat n (Op.scalar (S := S) (G := G) x)) :
    Op.Rat n (Op.scalar (S := S) (G := G) x⁻¹) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y, hy, gy, a⟩ := h
  exact ⟨y * x, mul_ne_zero hy hx, by rw [scalar_mul]; exact a,
    by rw [← scalar_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]; exact gy⟩

theorem rat_sum [NumberField K] {n : Hy ℕ} [Fits S n] {ι : Type*} (s : Finset ι)
    {f : ι → Op S K G} (h : ∀ i ∈ s, Op.Rat n (f i)) : Op.Rat n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Rat.add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rat_common [NumberField K] {n : Hy ℕ} [Fits S n] {ι : Type*} (s : Finset ι)
    {f : ι → Op S K G} (h : ∀ i ∈ s, Op.Rat n (f i)) :
    ∃ x : Hy K, x ≠ 0 ∧ Op.Good n (Op.scalar (S := S) (G := G) x) ∧
      ∀ i ∈ s, Op.Good n (Op.scalar (S := S) (G := G) x * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, gx, a⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, gy, b⟩ := h i (Finset.mem_insert_self ..)
    refine ⟨x * y, mul_ne_zero hx hy, by rw [scalar_mul]; exact Good.mul gx gy, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [scalar_mul, mul_assoc]; exact Good.mul gx b
    · rw [mul_comm x, scalar_mul, mul_assoc]; exact Good.mul gy (a j hj')

end CostAndRat

end Conjectures.Bsd.FsRebuildFixed.OpExt

end

end FR01cOpMore


section FR03FsBase

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/FoldedSq/{BranchAPI,BAction,Flow,Board,Tilt,Core}.lean`).

Directly anchored on `ClosureShaAvImpossibleV1`, `W2eScriptFixed.FoldedSqFull`
(`scriptGFixed D := (Module.finrank ℚ D.K : ℝ)`), `FR01OpCore`, and `FR02WcExtra`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.FSBase

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.FsRebuildFixed.OpExt

/-! ## 1. Branch Algebra & Place Counting (`BranchAPI.lean`, fixed `scriptGFixed`) -/

theorem card_br_fixed (D : Script) : (Fintype.card D.Br : ℝ) = scriptGFixed D := by
  letI : Field D.K := D.field
  letI : NumberField D.K := D.numberField
  letI : IsGalois ℚ D.K := D.galois
  change (Fintype.card Gal(D.K/ℚ) : ℝ) = (Module.finrank ℚ D.K : ℝ)
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem scriptWt_pos (D : Script) (u : ShaAvImpossibleV1.FinPlace D.K) : 0 < scriptWt D u :=
  VPlaceWeight_pos u.2

def scriptFiber (D : Script) (q : Nat.Primes) : Finset (ShaAvImpossibleV1.FinPlace D.K) :=
  Finset.univ.map ⟨fun v : VPlace D.K q => ⟨q, v⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

@[simp] theorem mem_scriptFiber (D : Script) (q : Nat.Primes) (u : ShaAvImpossibleV1.FinPlace D.K) :
    u ∈ scriptFiber D q ↔ u.1 = q := by
  rw [scriptFiber, Finset.mem_map]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rcases u with ⟨r, v⟩
    change r = q → _
    rintro rfl
    exact ⟨v, Finset.mem_univ _, rfl⟩

theorem sum_scriptFiber (D : Script) (q : Nat.Primes) (f : ShaAvImpossibleV1.FinPlace D.K → ℝ) :
    ∑ u ∈ scriptFiber D q, f u = ∑ v : VPlace D.K q, f ⟨q, v⟩ :=
  Finset.sum_map ..

@[simp] theorem sum_scriptFiber_wt (D : Script) (q : Nat.Primes) :
    ∑ u ∈ scriptFiber D q, scriptWt D u = 1 :=
  (sum_scriptFiber D q _).trans sum_VPlaceWeight

theorem eventually_fst_ne (D : Script) (q : Nat.Primes) :
    ∀ᶠ u : ShaAvImpossibleV1.FinPlace D.K in cofinite, u.1 ≠ q := by
  have hfin : {u : ShaAvImpossibleV1.FinPlace D.K | u.1 = q}.Finite :=
    (scriptFiber D q).finite_toSet.subset fun u hu => (mem_scriptFiber D q u).mpr hu
  exact hfin.compl_mem_cofinite

theorem scriptProj_apply (D : Script) (s : Set D.Br) (σ : D.Br) :
    scriptProj D s σ = @ite D.R (σ ∈ s) (Classical.propDecidable _) 1 0 := rfl

theorem scriptProj_commute (D : Script) (s : Set D.Br) (T : D.Bop) :
    Commute (scriptProj D s) T := by
  classical
  change scriptProj D s * T = T * scriptProj D s
  funext σ
  change (if σ ∈ s then (1 : D.R) else 0) * T σ = T σ * (if σ ∈ s then 1 else 0)
  by_cases h : σ ∈ s <;> simp [h]

@[simp] theorem scriptProj_empty (D : Script) : scriptProj D ∅ = 0 := by
  classical funext σ; simp [scriptProj]

@[simp] theorem scriptProj_univ (D : Script) : scriptProj D Set.univ = 1 := by
  classical funext σ; simp [scriptProj]

theorem scriptProj_mul (D : Script) (s t : Set D.Br) :
    scriptProj D s * scriptProj D t = scriptProj D (s ∩ t) := by
  classical
  funext σ
  simp only [Pi.mul_apply, scriptProj]
  by_cases hs : σ ∈ s <;> by_cases ht : σ ∈ t <;> simp [hs, ht]

@[simp] theorem scriptProj_sq (D : Script) (s : Set D.Br) :
    scriptProj D s * scriptProj D s = scriptProj D s := by
  simp [scriptProj_mul]

theorem scriptProj_mul_singleton (D : Script) (s : Set D.Br) (σ : D.Br) :
    scriptProj D s * scriptProj D {σ} = @ite D.Bop (σ ∈ s) (Classical.propDecidable _) (scriptProj D {σ}) 0 := by
  classical
  funext τ
  simp only [Pi.mul_apply, scriptProj, Set.mem_singleton_iff]
  by_cases hs : σ ∈ s <;> by_cases hτ : τ = σ
  · subst hτ; simp [hs, scriptProj]
  · simp [hs, hτ, scriptProj]
  · subst hτ; simp [hs]
  · simp [hs, hτ]

theorem scriptProj_mul_bop (D : Script) (σ : D.Br) (T : D.Bop) :
    scriptProj D {σ} * T = scriptProj D {σ} * scriptLift D (T σ) := by
  classical
  funext τ
  simp only [Pi.mul_apply, scriptProj, Set.mem_singleton_iff, scriptLift]
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

theorem sum_scriptProj (D : Script) : ∑ σ : D.Br, scriptProj D {σ} = 1 := by
  classical
  funext τ
  simp only [Finset.sum_apply, scriptProj, Set.mem_singleton_iff, Pi.one_apply]
  simp

theorem scriptLift_add (D : Script) (T U : D.R) :
    scriptLift D (T + U) = scriptLift D T + scriptLift D U := rfl

theorem scriptLift_mul (D : Script) (T U : D.R) :
    scriptLift D (T * U) = scriptLift D T * scriptLift D U := rfl

theorem scriptLift_zero (D : Script) : scriptLift D 0 = 0 := rfl
theorem scriptLift_one (D : Script) : scriptLift D 1 = 1 := rfl

theorem scriptBopRat_zero (D : Script) : scriptBopRat D 0 := fun _ => by
  letI : Field D.K := D.field
  letI : NumberField D.K := D.numberField
  exact rat_zero

theorem scriptBopRat_one (D : Script) : scriptBopRat D 1 := fun _ => by
  letI : Field D.K := D.field
  letI : NumberField D.K := D.numberField
  exact rat_one

/-! ## 2. `BAction` Extensions (`BAction.lean`) -/

namespace BAct

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

@[simp] theorem act_zero : P.act 0 = 0 := by
  have h0 : scriptBopRat D 0 := scriptBopRat_zero D
  have h := P.act_add h0 h0
  rw [add_zero] at h
  have : P.act 0 = P.act 0 + P.act 0 := h
  exact (left_eq_add.mp this)

theorem act_neg {T : D.Bop} (h : scriptBopRat D T) (hn : scriptBopRat D (-T)) :
    P.act (-T) = -P.act T := by
  rw [eq_neg_iff_add_eq_zero, ← P.act_add hn h, neg_add_cancel, act_zero]

@[simp] theorem pr_sq (A : Set D.Br) (hp : scriptBopRat D (scriptProj D A)) :
    P.pr A * P.pr A = P.pr A := by
  change (P.act (scriptProj D A)).comp (P.act (scriptProj D A)) = P.act (scriptProj D A)
  rw [← P.act_mul hp hp, scriptProj_sq]

theorem pr_commute (A : Set D.Br) {T : D.Bop} (hp : scriptBopRat D (scriptProj D A))
    (h : scriptBopRat D T) : Commute (P.pr A) (P.act T) := by
  change (P.act (scriptProj D A)).comp (P.act T) = (P.act T).comp (P.act (scriptProj D A))
  rw [← P.act_mul hp h, ← P.act_mul h hp]
  exact congrArg P.act (scriptProj_commute D A T)

theorem split_bot : P.Split ⊥ := fun σ => by
  change (P.pr {σ}).map ⊥ ≤ ⊥
  rw [Stage.Obj.Hom.map_bot]
theorem split_top : P.Split ⊤ := fun _ => le_top

@[simp] theorem branch_bot (σ : D.Br) : P.branch σ ⊥ = ⊥ :=
  Stage.Obj.Hom.map_bot _

theorem branch_sup (σ : D.Br) (X Y : V.Cut) :
    P.branch σ (X ⊔ Y) = P.branch σ X ⊔ P.branch σ Y :=
  Stage.Obj.Hom.map_sup ..

theorem branch_mono (σ : D.Br) : Monotone (P.branch σ) :=
  Stage.Obj.Hom.map_mono _

theorem branch_act (σ : D.Br) {T : D.Bop}
    (hp : scriptBopRat D (scriptProj D {σ})) (h : scriptBopRat D T)
    (hl : scriptBopRat D (scriptLift D (T σ))) (X : V.Cut) :
    P.branch σ ((P.act T).map X) = (P.vert (T σ)).map (P.branch σ X) := by
  change (P.act (scriptProj D {σ})).map ((P.act T).map X) =
    (P.act (scriptLift D (T σ))).map ((P.act (scriptProj D {σ})).map X)
  rw [← Stage.Obj.Hom.mul_map, ← Stage.Obj.Hom.mul_map]
  change ((P.act (scriptProj D {σ})).comp (P.act T)).map X =
    ((P.act (scriptLift D (T σ))).comp (P.act (scriptProj D {σ}))).map X
  rw [← P.act_mul hp h, scriptProj_mul_bop,
      (scriptProj_commute D {σ} (scriptLift D (T σ))).eq,
      ← P.act_mul hl hp]

end BAct

/-! ## 3. `FoldedSqFull` Core Lemmas (`Core.lean`, fixed `scriptGFixed`) -/

section FixedCore

variable {D : Script} [TapeTheoryFull]

theorem coreFixed_inf {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (h1 : Op.Good D.n (1 : D.R)) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    Good (X ⊓ Y) := by
  simpa [S.tape_valid.act_one, Stage.Obj.Hom.one_comap] using (H.grade hx hy h1).1

theorem coreFixed_sup {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (h1 : Op.Good D.n (1 : D.R)) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    Good (X ⊔ Y) := by
  simpa [S.tape_valid.act_one, Stage.Obj.Hom.one_map] using (H.grade hx hy h1).2

theorem coreFixed_view_inf {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (h1 : Op.Good D.n (1 : D.R)) (s : S.menu) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    view s (X ⊓ Y) = view s X ⊓ view s Y := by
  have hv1 : (S.slot s).vert 1 = 1 := (S.slot s).act_one
  simpa [S.tape_valid.act_one, hv1, Stage.Obj.Hom.one_comap] using (H.show_grade s hx hy h1).1

theorem coreFixed_view_sup {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (h1 : Op.Good D.n (1 : D.R)) (s : S.menu) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    view s (X ⊔ Y) = view s X ⊔ view s Y := by
  have hv1 : (S.slot s).vert 1 = 1 := (S.slot s).act_one
  simpa [S.tape_valid.act_one, hv1, Stage.Obj.Hom.one_map] using (H.show_grade s hx hy h1).2

theorem coreFixed_len_view {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (hortho : ∀ s, StageOrtho (fun σ => (S.slot s).pr {σ}))
    (hsum : ∀ s, ∑ σ : D.Br, (S.slot s).pr {σ} = 1)
    (s : S.menu) {X : S.tape.Cut} (hx : Good X) :
    len (view s X) = s.val.width * len X := by
  have hlen : len (view s X) = ∑ σ : D.Br, len ((S.slot s).branch σ (view s X)) := by
    classical
    have := StageOrtho.iSup_map (hsum s) (H.split s hx)
    conv_lhs => rw [← this]
    clear this
    suffices ∀ t : Finset D.Br, len (t.sup fun σ => (S.slot s).branch σ (view s X)) =
        ∑ σ ∈ t, len ((S.slot s).branch σ (view s X)) by
      simpa [Finset.sup_eq_iSup, BAction.branch] using this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp [len_bot]
    | insert σ t hσ ih =>
      rw [Finset.sup_insert, Finset.sum_insert hσ]
      have hdisj : ((S.slot s).branch σ (view s X)) ⊓ (t.sup fun τ => (S.slot s).branch τ (view s X)) = ⊥ := by
        apply le_bot_iff.mp
        have hle1 : (S.slot s).branch σ (view s X) ≤ ((S.slot s).pr {σ}).range :=
          Stage.Obj.Hom.map_le_range ..
        have hle2 : (t.sup fun τ => (S.slot s).branch τ (view s X)) ≤ ((S.slot s).pr {σ}).ker := by
          refine Finset.sup_le fun τ hτ => (Stage.Obj.Hom.map_le_range ..).trans ?_
          intro x hx'
          obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx'
          rw [Stage.Obj.Hom.mem_ker, ← Stage.Obj.Hom.mul_apply,
              (hortho s).mul (ne_of_mem_of_not_mem hτ hσ).symm, Stage.Obj.Hom.zero_apply]
        exact (inf_le_inf hle1 hle2).trans (Stage.Obj.Hom.projector_disjoint ((hortho s).sq σ)).le
      have hval := len_val ((S.slot s).branch σ (view s X)) (t.sup fun τ => (S.slot s).branch τ (view s X))
      rw [hdisj, len_bot, zero_add] at hval
      rw [hval, ih]
  rw [hlen]
  simp only [H.len_branch s _ hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_fixed D]
  have hg := (scriptGFixed_pos D).ne'
  field_simp [hg]

theorem coreFixed_view_bot {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (hlen : ∀ s {X}, Good X → len (view s X) = s.val.width * len X)
    (s : S.menu) : view s ⊥ = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [hlen s H.bot, len_bot, len_bot, mul_zero]

theorem coreFixed_view_top {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (hlen : ∀ s {X}, Good X → len (view s X) = s.val.width * len X)
    (s : S.menu) : view s ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [hlen s H.top, show len (⊤ : S.tape.Cut) = 1 from S.tape_valid.total_cut, mul_one]
  exact (S.slot_vol s).symm

theorem coreFixed_gap_view {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (hinf : ∀ {X Y}, Good X → Good Y → Good (X ⊓ Y))
    (hvinf : ∀ s {X Y}, Good X → Good Y → view s (X ⊓ Y) = view s X ⊓ view s Y)
    (hlen : ∀ s {X}, Good X → len (view s X) = s.val.width * len X)
    (s : S.menu) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    gap (view s X) (view s Y) = s.val.width * gap X Y := by
  rw [gap, gap, ← hvinf s hx hy, hlen s hx, hlen s (hinf hx hy), mul_sub]

theorem coreFixed_view_le_view {S : ShaAvImpossibleV1.SquareFull D} {Good : S.tape.Cut → Prop}
    {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (H : ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view)
    (hgap : ∀ s {X Y}, Good X → Good Y → gap (view s X) (view s Y) = s.val.width * gap X Y)
    (s : S.menu) {X Y : S.tape.Cut} (hx : Good X) (hy : Good Y) :
    view s X ≤ view s Y ↔ X ≤ Y := by
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  rw [← gap_eq_zero, hgap s hx hy, mul_eq_zero, or_iff_right hw.ne', gap_eq_zero]

theorem foldedSqFixed_good_bot (S : FoldedSqFull D) : S.Good ⊥ := S.tie.bot
theorem foldedSqFixed_good_top (S : FoldedSqFull D) : S.Good ⊤ := S.tie.top
theorem foldedSqFixed_closed_good (S : FoldedSqFull D) : IsClosed {X | S.Good X} := S.tie.closed
theorem foldedSqFixed_adm (S : FoldedSqFull D) {X : S.tape.Cut} (h : S.Good X) : S.tape.Adm X :=
  S.tie.adm h

end FixedCore

end Conjectures.Bsd.FsRebuildFixed.FSBase

end

end FR03FsBase

section FR05aBinCore

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/{Interval,Credit,Counts,Pack}.lean`).

`FoldedValidFull`, `BinFull`, and `PackFull` interval, monotonicity, weight,
mass, and credit helpers anchored verbatim on `Conjectures.Bsd.ShaOpsSweetspotV2`
(`p643`, already merged on `origin/main` with exact `probeKeepExact`).
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.BinCore

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2

section Interval

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D}

/-! ## 1. `FoldedValidFull` Basics -/

@[simp] theorem foldedValidFixed_nil : FoldedValidFull S [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩

theorem FoldedValidFull.cons {B : S.tape.Hist} {m : Move D.K S.tape.Cut}
    (h : FoldedValidFull S B) (ha : Unram D.K m.v.1) (hf : S.Fine m.X) :
    FoldedValidFull S (m :: B) :=
  ⟨fun m' hm' => by rcases List.mem_cons.mp hm' with rfl | hm''; exact ha; exact h.active m' hm'',
   fun m' hm' => by rcases List.mem_cons.mp hm' with rfl | hm''; exact hf; exact h.fine m' hm''⟩

theorem FoldedValidFull.tail {B : S.tape.Hist} {m : Move D.K S.tape.Cut}
    (h : FoldedValidFull S (m :: B)) : FoldedValidFull S B :=
  ⟨fun m' hm' => h.active m' (List.mem_cons_of_mem _ hm'),
   fun m' hm' => h.fine m' (List.mem_cons_of_mem _ hm')⟩

theorem FoldedValidFull.good {B : S.tape.Hist} (h : FoldedValidFull S B) :
    B.On S.Good :=
  fun m hm => (h.fine m hm).good

theorem FoldedValidFull.small {B : S.tape.Hist} (h : FoldedValidFull S B) :
    B.On S.tape.Small :=
  fun m hm => (h.fine m hm).small

theorem FoldedValidFull.adm {B : S.tape.Hist} (h : FoldedValidFull S B) :
    B.On S.tape.Adm :=
  fun m hm => S.tie.adm (h.fine m hm).good

/-! ## 2. `BinFull` Interval Lemmas (`Rebuild/Interval.lean`) -/

variable (b : BinFull S)

theorem mass_nonneg : 0 ≤ b.mass := sub_nonneg.mpr (len_mono b.le)

@[simp] theorem wt_lo : b.wt b.lo = 0 := sub_self _

theorem wt_hi : b.wt b.hi = b.mass := rfl

theorem fine_low : b.Fine b.lo := ⟨le_rfl, b.le, b.fine_lo⟩

theorem fine_high : b.Fine b.hi := ⟨b.le, le_rfl, b.fine_hi⟩

@[simp] theorem valid_nil : b.Valid [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem binFine_good (h : b.Fine X) : b.Good X := ⟨h.lo, h.hi, h.cut.good⟩

variable (b) in
theorem good_lo : b.Good b.lo := binFine_good (fine_low b)

variable (b) in
theorem good_hi : b.Good b.hi := binFine_good (fine_high b)

theorem binGood_wt_nonneg (h : b.Good X) : 0 ≤ b.wt X :=
  sub_nonneg.mpr (len_mono h.lo)

theorem binGood_wt_le (h : b.Good X) : b.wt X ≤ b.mass :=
  sub_le_sub (len_mono h.hi) le_rfl

theorem binGood_inf (h : b.Good X) (k : b.Good Y)
    (hinf : S.Good (X ⊓ Y)) : b.Good (X ⊓ Y) :=
  ⟨le_inf h.lo k.lo, inf_le_left.trans h.hi, hinf⟩

theorem binGood_sup (h : b.Good X) (k : b.Good Y)
    (hsup : S.Good (X ⊔ Y)) : b.Good (X ⊔ Y) :=
  ⟨h.lo.trans le_sup_left, sup_le h.hi k.hi, hsup⟩

theorem binFine_inf (h : b.Fine X) (k : b.Fine Y)
    (hinf : S.Fine (X ⊓ Y)) : b.Fine (X ⊓ Y) :=
  ⟨le_inf h.lo k.lo, inf_le_left.trans h.hi, hinf⟩

theorem binFine_sup (h : b.Fine X) (k : b.Fine Y)
    (hsup : S.Fine (X ⊔ Y)) : b.Fine (X ⊔ Y) :=
  ⟨h.lo.trans le_sup_left, sup_le h.hi k.hi, hsup⟩

theorem binValid_cons (k : b.Valid B) (hm : b.Fine m.X) (ha : Unram D.K m.v.1) :
    b.Valid (m :: B) :=
  ⟨fun m' hm' => by rcases List.mem_cons.mp hm' with rfl | hm''; exact ha; exact k.active m' hm'',
   fun m' hm' => by rcases List.mem_cons.mp hm' with rfl | hm''; exact hm; exact k.fine m' hm''⟩

theorem binValid_head (k : b.Valid (m :: B)) : b.Fine m.X :=
  k.fine m List.mem_cons_self

theorem binValid_tail (k : b.Valid (m :: B)) : b.Valid B :=
  ⟨fun m' hm' => k.active m' (List.mem_cons_of_mem _ hm'),
   fun m' hm' => k.fine m' (List.mem_cons_of_mem _ hm')⟩

theorem binValid_append (k : b.Valid B) : FoldedValidFull S (B ++ b.H) :=
  ⟨fun m' hm' => by
      rcases List.mem_append.mp hm' with h1 | h2
      · exact k.active m' h1
      · exact b.valid.active m' h2,
   fun m' hm' => by
      rcases List.mem_append.mp hm' with h1 | h2
      · exact (k.fine m' h1).cut
      · exact b.valid.fine m' h2⟩

/-! ## 3. `BinFull` Score & Count Basics (`Rebuild/Counts.lean`) -/

@[simp] theorem score_lo (b : BinFull S) (B : S.tape.Hist) : b.score B b.lo = 0 := by
  simp [BinFull.score]

theorem count_nonneg (b : BinFull S) (hx : b.lo ≤ X) (B : S.tape.Hist) (w : ℝ)
    (hmono : ∀ {A C : S.tape.Cut}, A ≤ C → S.tape.sec (B ++ b.H) A (b.a + w) ≤ S.tape.sec (B ++ b.H) C (b.a + w)) :
    0 ≤ b.count B X w :=
  sub_nonneg.mpr (len_mono (hmono hx))

theorem count_le_value (b : BinFull S) (hx : X ≤ b.hi) (B : S.tape.Hist) (w : ℝ)
    (hmono : ∀ {A C : S.tape.Cut}, A ≤ C → S.tape.sec (B ++ b.H) A (b.a + w) ≤ S.tape.sec (B ++ b.H) C (b.a + w)) :
    b.count B X w ≤ b.value B w :=
  sub_le_sub (len_mono (hmono hx)) le_rfl

theorem value_nonneg (b : BinFull S) (B : S.tape.Hist) (w : ℝ)
    (hmono : ∀ {A C : S.tape.Cut}, A ≤ C → S.tape.sec (B ++ b.H) A (b.a + w) ≤ S.tape.sec (B ++ b.H) C (b.a + w)) :
    0 ≤ b.value B w :=
  count_nonneg b b.le B w hmono

theorem credit_nonneg_of_mono (b : BinFull S) (f : Fee D)
    (hmono : phiFull S b.H f b.lo ≤ phiFull S b.H f b.hi) :
    0 ≤ b.credit f :=
  sub_nonneg.mpr hmono

/-! ## 4. `PackFull` Basic Properties (`Rebuild/Pack.lean`) -/

variable (P : PackFull D)

theorem pack_good_lo : P.Good P.lo := fun i => good_lo (P.b i)
theorem pack_good_hi : P.Good P.hi := fun i => good_hi (P.b i)

@[simp] theorem pack_valid_nil : P.Valid [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩

theorem pack_valid_run {B : P.Hist} (h : P.Valid B) (i : P.I) :
    (P.b i).Valid (P.run B i) :=
  ⟨fun m hm => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      exact h.active m' hm',
   fun m hm => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      exact (h.bounded m' hm').fine i⟩

theorem pack_wt_lo (n : ℕ) : P.wt P.lo n = 0 := by
  unfold PackFull.wt PackFull.lo
  simp

theorem pack_wt_nonneg {X : P.Cuts} (h : P.Good X) (n : ℕ) : 0 ≤ P.wt X n := by
  unfold PackFull.wt
  letI := P.finite n
  exact Finset.sum_nonneg fun j _ => binGood_wt_nonneg (h ⟨n, j⟩)

theorem pack_wt_le_mass {X : P.Cuts} (h : P.Good X) (n : ℕ) :
    P.wt X n ≤ (letI := P.finite n; ∑ j : P.J n, (P.bin n j).mass) := by
  unfold PackFull.wt
  letI := P.finite n
  exact Finset.sum_le_sum fun j _ => binGood_wt_le (h ⟨n, j⟩)

end Interval

end Conjectures.Bsd.FsRebuildFixed.BinCore

end

end FR05aBinCore
