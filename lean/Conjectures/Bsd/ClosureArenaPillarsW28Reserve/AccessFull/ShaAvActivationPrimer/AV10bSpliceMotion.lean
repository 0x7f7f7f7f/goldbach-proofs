import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV08
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A06cMaskRegularFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03

/-!
Adapted from OpenAI/math, ShaAV/SF/Activation and ShaFiniteness/Activation,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
The approximation argument uses the fixed branch version of BlockCRT
from upstreamport. The flag identities follow upstreamport.
-/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShowCurtain
open Filter MeasureTheory Set

namespace Conjectures.Bsd.ShaActivationLower
open ShaAvArenaV2.NSA

/- Branchwise CRT. All divisibility and integrality tests below use the
embedding at the individual branch. The finite matrix argument is applied
to a common representative of the operator, the scalar and its exponent. -/
namespace Branch
namespace Approx
open NSA.GermKit ShelfModel FsRebuildFixed.OpExt Growth
open Classical
variable {K G : Type} [Field K] [Group G] {p : Nat.Primes}
local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private lemma norm_p (p : Nat.Primes) :
    ‖(p.val : PadicComplex p.val)‖ = (p.val : ℝ)⁻¹ := by
  have h : (p.val : PadicComplex p.val) =
      algebraMap (Padic p.val) (PadicComplex p.val) (p.val : Padic p.val) := by simp
  rw [h, norm_algebraMap, Padic.norm_p, norm_one, mul_one]

private lemma norm_prime_power (v : FinEmb K p) (k : ℤ) :
    ‖v ((p.val : K) ^ k)‖ = Real.exp (-((k : ℝ) * Real.log p.val)) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [Real.exp_neg, ← Real.log_zpow, Real.exp_log (zpow_pos hp _),
    map_zpow₀, map_natCast, norm_zpow, norm_p, inv_zpow]

variable [NumberField K]

private lemma lift_coeff (v : FinEmb K p) (k : ℤ) (x : K) :
    ∃ y : K, (x = 0 → y = 0) ∧ (0 ≤ k → ‖v x‖ ≤ 1 →
      IsIntegral ℤ y ∧
      (∀ w : Arch K, ‖w y‖ ≤ Real.exp (|SeedPlace.adelicCost K| + k * Real.log p.val)) ∧
      ‖v (((p.val : K) ^ k)⁻¹ * (x - y))‖ ≤ 1) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, fun _ => rfl, fun _ _ => ⟨isIntegral_zero, by simp [Real.exp_nonneg]⟩⟩
  by_cases hk : 0 ≤ k
  swap
  · exact ⟨0, fun _ => rfl, fun h => (hk h).elim⟩
  by_cases hv : ‖v x‖ ≤ 1
  swap
  · exact ⟨0, fun _ => rfl, fun _ h => (hv h).elim⟩
  let r := (k : ℝ) * Real.log p.val
  have hr : 0 ≤ r := mul_nonneg (by exact_mod_cast hk : (0:ℝ) ≤ k)
    (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le))
  let t (w : VPlace K p) := if w = VPlace.mk v then x else 0
  obtain ⟨y,_,hy,ha,hd⟩ := ShowCurtain.approx_prime_aux (fun _ => r) t
    (|SeedPlace.adelicCost K| + r) (fun _ => hr)
    (fun w => ⟨_, norm_prime_power w k⟩) (by
      intro w
      unfold t
      split
      · rename_i h
        rwa [ShowCurtain.vplace_mk_eq_mk.mp h x]
      · simp) (by
        rw [← Finset.sum_mul, ShowCurtain.vplace_sum_weight, one_mul]
        exact add_le_add_left (le_abs_self _) _)
  refine ⟨y, fun h => (hx h).elim, fun _ _ => ⟨hy,ha,?_⟩⟩
  have h : ‖v (x-y)‖ ≤ Real.exp (-r) := by
    rw [← neg_sub y x, map_neg, norm_neg]
    simpa [t] using hd v
  rw [map_mul, map_inv₀, norm_mul, norm_inv, norm_prime_power]
  exact (inv_mul_le_iff₀ (Real.exp_pos (-r))).mpr (by rwa [mul_one])

private def approxEntry (v : FinEmb K p) (k : ℤ) (a : MonoidAlgebra K G) :
    MonoidAlgebra K G :=
  MonoidAlgebra.ofCoeff (a.coeff.mapRange (fun x => (lift_coeff v k x).choose)
    ((lift_coeff v k 0).choose_spec.1 rfl))

private theorem approxEntry_coeff (v : FinEmb K p) (k : ℤ) (a : MonoidAlgebra K G) (g : G) :
    (approxEntry v k a).coeff g = (lift_coeff v k (a.coeff g)).choose := rfl

private lemma bound {n : Hy ℕ} (hn : Much (2 : Hy ℝ) 1 (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (c : ℝ) :
    Grow (2 : Hy ℝ) (std |c| + qLog n p d) (hnatToReal n) := by
  have hn_pos := hnatToReal_pos_of_much hn
  have hq : qLog n p d ≤ std (d + 1) * hnatToReal n :=
    (div_le_iff₀ hn_pos).mp
      (hasSt_strict_lt (qLog_hasSt hn p d) (hasSt_std (d+1)) (by linarith)).le
  refine grow_add (grow_of_nonneg_le ?_ (std_le_of_much_one hn _)) ?_
  · rw [hy_zero_eq]
    exact std_strictMono.monotone (abs_nonneg _)
  obtain ⟨m, hm⟩ := exists_nat_gt (d+1)
  have hpow : ∀ t : ℕ, std ((2 : ℝ) ^ t) = (2 : Hy ℝ) ^ t := fun t => by
    induction t with
    | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
    | succ t ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
  have h1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self.le : m ≤ 2 ^ m)
  refine grow_two_iff.mpr ⟨m, ?_⟩
  rw [abs_of_nonneg (qLog_nonneg hn p hd), abs_of_pos hn_pos, ← hpow]
  exact hq.trans (mul_le_mul_of_nonneg_right (std_strictMono.monotone (hm.le.trans h1)) hn_pos.le)

private lemma reduced_entry {α : Type} [Fintype α] [DecidableEq α] (v : FinEmb K p)
    (a : Matrix α α (MonoidAlgebra K G)) (k : ℤ) (hk : 0 ≤ k) (z : K)
    (hz : z = ((p.val : K) ^ k)⁻¹) (i l : α) (g : G) (hv : ‖v ((a i l).coeff g)‖ ≤ 1) :
    ‖v (((Matrix.diagonal (fun _ : α => MonoidAlgebra.single (1:G) z) *
      (a - a.map (approxEntry v k))) i l).coeff g)‖ ≤ 1 := by
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul, Matrix.sub_apply,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hz]
  exact ((lift_coeff v k _).choose_spec.2 hk hv).2.2

variable {S : NSA.Obj.{0}} [HIdx S]

set_option maxHeartbeats 1600000 in
theorem local_crt {n : Hy ℕ} [Fits S n] {v : FinEmb K p} {A : Op S K G} {d : ℝ}
    (h : Op.Local v A) (hd : 0 ≤ d) :
    ∃ B : Op S K G, Op.Good n B ∧ Op.DivAt n v d (A-B) ∧
      ∀ U, Op.Supported A U → Op.Supported B U := by
  have hn := Fits.large (S := S) (n := n)
  obtain ⟨r,dv,xv,hdv,hxv,hs⟩ := op_scalar_pay (S := S) (G := G) (Op.qScalar (K := K) n p (-d))
  obtain ⟨qa,av,ha⟩ := op_reidx_lift A r
  obtain ⟨qf,fv,hf⟩ := fint_reidx_lift (r.comp qa)
  obtain ⟨qk,kv,hkv⟩ := germ_reidx_hy (Op.qExponent n p d) qf.stage
  let q := qa.comp (qf.comp qk)
  let rt := r.comp q
  let j := qk.stage
  have hA := op_reidx_pay (r := r.comp qa) ha (qf.comp qk)
  have hF := (pay_reidx qk fv).trans hf
  have hD := (pay_reidx q dv).trans hdv
  have hS := op_reidx_pay (r := r) hs q
  have hz : ∀ᶠ w in base j, 0 ≤ kv w := by
    have hh := qExponent_nonneg hn p hd
    rw [← hkv, hy_zero_eq, ← germ_const j (0:ℤ)] at hh
    exact (hyPred₂_iff (· ≤ ·)).mp hh
  have hscalar : ∀ᶠ w in base j, xv (q w) = ((p.val : K) ^ kv w)⁻¹ := by
    have he := (germ_reidx q xv).trans hxv
    rw [qScalar_neg, Op.qScalar, ← hkv, ← germ_const j p.val, hyMap₂_germ, germ_inv'] at he
    exact germ_eq.mp he
  have hlog : qLog n p d = germ j (fun w => (kv w : ℝ) * Real.log p.val) := by
    unfold qLog hintToReal
    rw [← hkv, hyMap_germ, ← germ_const j (Real.log p.val), germ_mul']
  let bv := fun w => (av (qf (qk w))).map (approxEntry v (kv w))
  have ht : tok (pay j bv) = (opObj S K G).token :=
    (tok_pay j bv).trans ((g_reidx rt _).trans (op_tok_eq S K G).symm)
  let B : Op S K G := fromPayload _ _ ht
  have hb : pay j bv = payload B := (ShaAvJetsComplete.payload_fromPayload _ ht).symm
  have hsup (U : Set G) (hu : Op.Supported A U) : Op.Supported B U := by
    refine (supported_iff_pay (r := rt) hb).mpr ?_
    filter_upwards [(supported_iff_pay (r := rt) hA).mp hu] with w hw i l g hg
    apply hw i l g
    intro e
    exact hg ((lift_coeff v (kv w) _).choose_spec.1 e)
  have hv := (integralAt_iff_pay (r := rt) hA).mp h.integral
  refine ⟨B, ⟨?_,?_,?_⟩,?_,hsup⟩
  · obtain ⟨U,hu,hs'⟩ := h.supp
    exact ⟨U,hu,hsup U hs'⟩
  · refine (integral_iff_pay (r := rt) hb).mpr ?_
    filter_upwards [hz,hv] with w hw he i l g
    exact ((lift_coeff v (kv w) _).choose_spec.2 hw (he i l g)).1
  · have hu : B.logHouse ≤ std |SeedPlace.adelicCost K| + qLog n p d := by
      rw [logHouse_eval (r := rt) hb, hlog, ← germ_const j |SeedPlace.adelicCost K|, germ_add']
      apply (hyPred₂_iff (· ≤ ·)).mpr
      filter_upwards [hz,hv] with w hw he
      refine csInf_le ⟨0, fun _ h' => h'.1⟩ ⟨?_, fun i l g => ?_⟩
      · exact add_nonneg (abs_nonneg _) (mul_nonneg (by exact_mod_cast hw : (0:ℝ) ≤ kv w)
          (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)))
      · exact ((lift_coeff v (kv w) _).choose_spec.2 hw (he i l g)).2.1
    obtain ⟨m,hm⟩ := grow_two_iff.mp (bound hn p hd (SeedPlace.adelicCost K))
    refine grow_two_iff.mpr ⟨m, ?_⟩
    rw [abs_of_nonneg (logHouse_nonneg' _)]
    exact hu.trans ((le_abs_self _).trans hm)
  · have hm := op_mul_pay (r := rt) hF hD hS (op_sub_pay (r := rt) hA hb)
    refine (integralAt_iff_pay (r := rt) hm).mpr ?_
    filter_upwards [hz,hv,hscalar] with w hw he hx i l g
    exact @reduced_entry K G _ _ p _ _ (fv (qk w)) (dv (q w)) v (av (qf (qk w)))
      (kv w) hw (xv (q w)) hx i l g (he i l g)

private lemma norm_le_of_unit_ball {a b : FinEmb K p}
    (h : ∀ x, ‖b x‖ ≤ 1 → ‖a x‖ ≤ 1) (x : K) : ‖a x‖ ≤ ‖b x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hb : 0 < ‖b x‖ := norm_pos_iff.mpr (by simpa using hx)
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp0 := zero_lt_one.trans hp
  by_contra! hlt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p.val : ℝ) ((one_lt_div hb).mpr hlt)
  rw [div_pow, lt_div_iff₀ (pow_pos hb n)] at hn
  obtain ⟨m,hl,hu⟩ := exists_mem_Ico_zpow (pow_pos hb n) hp
  have he (v : FinEmb K p) :
      ‖v (x ^ n * (p.val : K) ^ (m+1))‖ = ‖v x‖^n / (p.val : ℝ)^(m+1) := by
    rw [map_mul, map_pow, map_zpow₀, map_natCast, norm_mul, norm_pow, norm_zpow,
      norm_p, inv_zpow, div_eq_mul_inv]
  have h' := h (x ^ n * (p.val : K) ^ (m+1)) (by
    rw [he]; exact (div_le_one (zpow_pos hp0 _)).mpr hu.le)
  rw [he, div_le_one (zpow_pos hp0 _), zpow_add₀ hp0.ne', zpow_one, mul_comm] at h'
  exact hn.not_ge (h'.trans (mul_le_mul_of_nonneg_left hl hp0.le))

lemma proximity {D : Script} {u : FinEmb D.K p} {σ τ : D.Br}
    (h : D.Block u σ τ) : VPlace.mk (D.emb u σ) = VPlace.mk (D.emb u τ) := by
  have hu (x : D.K) (hx : ‖D.emb u τ x‖ ≤ 1) : ‖D.emb u σ x‖ ≤ 1 := by
    have hi : ‖u (σ (τ.symm (τ x))) - u (τ x)‖ < 1 := h (τ x) hx
    rw [AlgEquiv.symm_apply_apply] at hi
    have hc := IsUltrametricDist.norm_add_le_max (u (σ x) - u (τ x)) (u (τ x))
    rw [sub_add_cancel] at hc
    exact hc.trans (max_le hi.le hx)
  refine ShowCurtain.vplace_mk_eq_mk.mpr fun x => le_antisymm (norm_le_of_unit_ball hu x) ?_
  by_cases hx : x = 0
  · simp [hx]
  have hi := norm_le_of_unit_ball hu x⁻¹
  rw [map_inv₀, map_inv₀, norm_inv, norm_inv] at hi
  have hσ : 0 < ‖D.emb u σ x‖ := norm_pos_iff.mpr (by simpa using hx)
  have hτ : 0 < ‖D.emb u τ x‖ := norm_pos_iff.mpr (by simpa using hx)
  exact (inv_le_inv₀ hσ hτ).mp hi

end Approx

namespace Local
variable {D : Script} {q : Nat.Primes} {u : FinEmb D.K q} {A : D.Bop} {d : ℝ}

theorem crt (h : Script.Bop.Local A u) (hd : 0 ≤ d) :
    ∃ B : D.Bop, (∀ σ, Op.Good D.n (B σ)) ∧ DivAt (A - B) u d ∧
      (∀ H, Safe A H → Safe B H) ∧
      (Script.Bop.BlockConst A u → Script.Bop.BlockConst B u) := by
  classical
  let goal (X : D.R) (v : VPlace D.K q) (Y : D.R) :=
    Op.Good D.n Y ∧ Op.DivAt D.n (VPlaceRep v) d (X - Y) ∧
      ∀ U, Op.Supported X U → Op.Supported Y U
  let y X v := Classical.epsilon (goal X v)
  let p σ := VPlace.mk (D.emb u σ)
  let B : D.Bop := fun σ => y (A σ) (p σ)
  have hp (σ) : VPlace.mk (VPlaceRep (p σ)) = VPlace.mk (D.emb u σ) :=
    ShowCurtain.vplace_mk_rep _
  have hb (σ) : goal (A σ) (p σ) (B σ) := by
    apply Classical.epsilon_spec
    obtain ⟨Y,hG,hD,hY⟩ := Approx.local_crt (n := D.n) (h σ) hd
    exact ⟨Y,hG,ShowCurtain.op_divAt_congr hD (hp σ).symm,hY⟩
  refine ⟨B, fun σ => (hb σ).1, fun σ => ShowCurtain.op_divAt_congr (hb σ).2.1 (hp σ),
    fun H hh σ => (hb σ).2.2 H (hh σ), ?_⟩
  intro ha σ τ k
  exact congrArg₂ y (ha σ τ k) (Approx.proximity k)

theorem approx (h : Script.Bop.Local A u) {H} (k : Safe A H) (hd : 0 ≤ d) :
    ∃ B : D.Bop, Valid B u H ∧ DivAt (A - B) u d ∧
      (Script.Bop.BlockConst A u → Script.Bop.BlockConst B u) := by
  obtain ⟨B,hG,hD,hS,hB⟩ := crt h hd
  exact ⟨B, ⟨fun σ => ShowCurtain.op_good_rat (hG σ),
    fun σ => ShowCurtain.op_integralAt_of_integral _ (hG σ).integral,hS _ k⟩,hD,hB⟩

end Local
end Branch

end Conjectures.Bsd.ShaActivationLower

namespace Conjectures.Bsd.ShaAvActivationPrimer
open ShaActivationLower
open ShaAvArenaV2.NSA
open Stage Stage.Obj Function
open ShaAvJetsComplete

namespace Operators
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Plate D W s}

lemma pureBijective (full : PlateFullFixed D P) {C : D.R}
    (hr : Op.Rat D.n C) (hp : Op.Pure C) (hu : IsUnit C) :
    Bijective (P.vert C) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  letI := D.fits
  have h := OpAlg.pure_rank_mul_le_right (OpAlg.pure_inverse hp) hp
  rw [Ring.inverse_mul_cancel _ hu] at h
  have htop : len (⊤ : P.obj.Cut) ≤ len (P.vert C).range := by
    rw [full.rank_vert hp hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (len_nonneg (⊤ : P.obj.Cut)))
    rw [← full.rank_vert OpAlg.pure_one OpAlg.rat_one, P.toBAction.vert_one,
      ← Hom.map_top, Hom.one_map]
  have eq := eq_of_len_eq (le_top (a := (P.vert C).range))
    ((len_mono le_top).antisymm htop)
  refine ⟨Hom.ker_eq_bot.mp ?_,Hom.range_eq_top.mp eq⟩
  have e := (P.vert C).rank ⊤
  rw [Hom.map_top, eq, top_inf_eq] at e
  exact (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith only [e])).symm

lemma eligibleBijective (full : PlateFullFixed D P) {H : Subgroup Gate} {T : D.Bop}
    (h : ∀ σ, Eligible D.n H (T σ)) : Bijective (P.act T) := by
  refine P.toBAction.act_bijective (fun σ => (h σ).rat) fun σ => ?_
  obtain ⟨L,C,R,l,r,a,b,k,e⟩ := (h σ).factor
  rw [e, P.toBAction.vert_mul (FsRebuildFixed.OpExt.Rat.mul l.2.1 a) r.2.1,
    P.toBAction.vert_mul l.2.1 a]
  exact ((P.toBAction.twoWay_bijective l).comp (pureBijective full a b k)).comp
    (P.toBAction.twoWay_bijective r)

variable {Q : Board D W s} (e : Q.Eye) {A : D.Bop}

theorem see_bijective (a : e.Valid A) {B : D.Bop}
    (b : Script.Bop.Local B (VPlaceRep e.v.2)) (hs : Branch.Safe B e.safe)
    (h : B * A = 1) : Function.Bijective (e.see A) := by
  obtain ⟨C,c,hc,_⟩ := Branch.Local.approx b hs e.precision_nn
  apply e.see_bijective_of_left_inverse (f := e.see C)
  rw [← e.see_mul c a, ← e.see_one]
  symm
  apply e.see_congr Branch.Valid.one (Branch.Valid.mul c a)
  rw [← h, ← sub_mul]
  exact hc.mul_right a.integral

lemma turn (r : scriptBopRat D A) (k : Branch.Safe A e.safe)
    (inv : ∀ σ, Op.Supported (Ring.inverse (A σ)) e.safe)
    (units : ∀ σ, IsUnit (A σ))
    (g : ∀ σ, At (D.emb (VPlaceRep e.v.2) σ) (A σ)) :
    e.Turn A := by
  have v : e.Valid A := ⟨r,fun σ => (g σ).1.integral,k⟩
  exact ⟨v, see_bijective e v (B := fun σ => Ring.inverse (A σ))
    (fun σ => (g σ).2) inv (funext fun σ => Ring.inverse_mul_cancel _ (units σ))⟩

end Operators

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaActivationUpper.Blocks
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι] [FlagTheory.{1}]
variable {b : Blocks L ι} {x y : F L}

lemma Fits.add_eq_cadd (hx : b.Fits x) (s : ι → ℝ) :
    b.add x s = AR.cadd x (b.flag s) := by
  refine PriceFixed.cut_ext' fun t => ?_
  rw [b.cut_add, cadd_comm]
  apply le_antisymm
  · refine b.glue_le fun i => ?_
    have hi : b.block i ≤ cut (b.flag s) (s i) := by
      rw [cut_flag]
      exact b.block_le_mask (show s i ≤ s i from le_rfl)
    refine (inf_le_inf_right _ hi).trans ?_
    simpa using PriceFixed.inf_le_cut_cadd' (b.flag s) x (s i) (t - s i)
  · refine PriceFixed.simple_rec_cut_cadd (b.simple_flag s) x t (fun A => A ≤ _) ?_
      (fun _ _ h k => sup_le h k)
    intro a
    rw [b.cut_flag, b.mask_inf_split (hx _)]
    refine iSup₂_le fun i hi => le_iSup_of_le i ?_
    exact inf_le_inf_left _ (PriceFixed.antitone_cut' x (sub_le_sub_left hi t))

lemma Fits.cadd_simple (hx : b.Fits x) (hy : b.Fits y) (sx : Simple x) :
    b.Fits (AR.cadd x y) := by
  intro t
  exact PriceFixed.simple_rec_cut_cadd sx y t b.Split (fun _ => (hx _).inf (hy _))
    (fun _ _ h k => h.sup k)

lemma Fits.cadd_add_right (hx : b.Fits x) (hy : b.Fits y) (sx : Simple x) (s : ι → ℝ) :
    AR.cadd x (b.add y s) = b.add (AR.cadd x y) s := by
  obtain ⟨g, hg⟩ := PriceFixed.simple_levels sx
  refine (hx.cadd_simple (b.fits_add y s) sx).ext (b.fits_add (AR.cadd x y) s) fun i t => ?_
  rw [PriceFixed.lv_cut_cadd hg, cut_add, block_inf_glue, PriceFixed.lv_cut_cadd hg]
  rw [Split.block_inf_iSup (fun j => (hx _).inf (b.fits_add y s _)),
    Split.block_inf_iSup (fun j => (hx _).inf (hy _))]
  refine iSup_congr fun j => ?_
  rw [b.cut_add, inf_left_comm, block_inf_glue, inf_left_comm, sub_right_comm]

lemma Fits.cadd_add_left (hx : b.Fits x) (hy : b.Fits y) (sy : Simple y) (s : ι → ℝ) :
    AR.cadd (b.add x s) y = b.add (AR.cadd x y) s := by
  rw [cadd_comm, hy.cadd_add_right hx sy, cadd_comm y]

end Conjectures.Bsd.ShaActivationUpper.Blocks

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open ShaAvActivationPrimer
open ShaActivationUpper (Blocks)
open ShaOpsSweetspotV2 (opBlockExact)
open FsRebuildFixed.OpExtras
open PriceFixed Stage Stage.Obj

variable {u : ParamV} {d : ActDataV u}
local instance aNF10 (a : ActDataV u) : NumberField a.K := a.nf
local instance aGal10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance aIdx10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

def racks : Blocks c.Cut (Fin N) := c.P.toBAction.blocks (c.label w N)

lemma rail_eq (t : ℝ) :
    c.rail w N t = cut ((c.racks w N).flag (Mesh.tilt N)) t := by
  classical
  rw [Blocks.cut_flag, Blocks.mask_eq_glue, Blocks.glue]
  unfold rail CabinetFull.web
  refine iSup_congr fun i => ?_
  change (c.P.toBAction.block (c.label w N) i).map
    (c.S.suffix c.slot (if t ≤ Mesh.tilt N i then none else some c.slot.val)) =
    (c.P.toBAction.block (c.label w N) i).range ⊓ (if t ≤ Mesh.tilt N i then ⊤ else ⊥)
  by_cases ht : t ≤ Mesh.tilt N i
  · rw [if_pos ht, if_pos ht, inf_top_eq]
    exact Hom.map_top _
  · rw [if_neg ht, if_neg ht, suffix_self c.S.toSquareFull c.slot, Hom.map_bot, inf_bot_eq]

lemma offset_eq : c.offset w N = (c.racks w N).flag (Mesh.tilt N) := by
  unfold offset
  rw [funext (c.rail_eq w N)]
  exact cut_ext' fun t => congrFun (cut_assemble' (isFil_cut _)) t

lemma cut_offset (t : ℝ) :
    cut (c.offset w N) t = (c.racks w N).mask {i | t ≤ Mesh.tilt N i} := by
  rw [offset_eq, Blocks.cut_flag]

lemma simple_offset : Simple (c.offset w N) := by
  rw [offset_eq]
  exact (c.racks w N).simple_flag _

lemma cap_offset : InCap (-Mesh.r0) 0 (c.offset w N) := by
  rw [offset_eq]
  exact (c.racks w N).mix_cap fun i =>
    ⟨anchor_mono (Mesh.tilt_large i).le, anchor_mono (Mesh.tilt_nonpos i)⟩

lemma fits_depth : (c.racks w N).Fits (c.depth N) :=
  fun t => c.P.toBAction.block_split _ fun i =>
    c.stable_depth N (T := scriptLift d.script (opBlockExact (c.label w N) i))
      (fun _ => rat_opBlockExact ..) t

lemma ramp_web (t : ℝ) : cut (c.ramp w N) t =
    c.S.web c.slot (c.label w N) (fun i => Budget.thinner c.q N (Budget.request u N t i)) := by
  rw [ramp, offset_eq, ← (c.fits_depth w N).add_eq_cadd]
  unfold racks
  rw [BAction.block_cut_add _ _ (fun i v =>
    c.stable_depth N (T := scriptLift d.script (opBlockExact (c.label w N) i))
      (fun _ => rat_opBlockExact ..) v)]
  unfold CabinetFull.web
  refine iSup_congr fun i => ?_
  rw [cut_depth]
  rfl

lemma masked_offset : c.Masked (c.offset w N) := by
  refine ⟨c.simple_offset w N, fun t => ?_⟩
  rw [cut_offset]
  have base : ShaActivationUpper.IsBasisLattice
      {X | Mask c.S.toFoldedSqFull c.slot X} :=
    ⟨⟨fun _ h _ k => Mask.sup h k, fun _ h _ k => Mask.inf h k⟩, Mask.bot, Mask.top⟩
  refine (c.racks w N).mask_mem base (fun i => ?_) _
  exact Mask.map (T := scriptLift d.script (opBlockExact (c.label w N) i))
    Mask.top (fun _ => rat_opBlockExact ..)

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma masked_ramp : c.Masked (c.ramp w N) :=
  Masked.sum ⟨c.simple_depth N, c.masked_depth N⟩ (c.masked_offset w N)

lemma cap_ramp : InCap (-Mesh.r0) (1/u.L) (c.ramp w N) := by
  simpa only [ramp, zero_add, add_zero] using cap_cadd (c.cap_depth N) (c.cap_offset w N)

variable {c w N} {J : ArchKitV d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

lemma Primer.masked_load : c.Masked (c.load w N Z) :=
  h.masked_work.sum (c.masked_offset w N)

lemma Primer.cap_load : InCap (-(2*C0) - Mesh.r0) (2*C0) (c.load w N Z) := by
  simpa only [load, add_zero, sub_eq_add_neg] using cap_cadd h.cap_work (c.cap_offset w N)

omit h in
lemma gap_cadd_right (x y z : c.Flag) : gap (cadd x z) (cadd y z) ≤ gap x y := by
  have l : cadd (x ⊓ y) z ≤ cadd x z ⊓ cadd y z :=
    le_inf (cadd_mono inf_le_left le_rfl) (cadd_mono inf_le_right le_rfl)
  have g := len_mono l
  rw [len_cadd] at g
  rw [gap_eq, gap_eq x, len_cadd]
  linarith only [g]

omit h in
lemma Operator.commute {T R : d.script.Bop} (op : c.Operator w T)
    (p : ∀ σ, Op.Pure (R σ)) (q : ∀ σ, OnPort w.probe (R σ)) : Commute T R := by
  letI := d.ne
  letI : NSA.HIdx (ProbeV u d.n (scale c.q)) := hidxProbe ..
  letI : NSA.HIdx (PoolV u d.n (scale c.q)) := ShaAvJetsComplete.JetsW3.hidxPool ..
  exact funext fun σ => (ShaAvJetsComplete.JetsExt.onPort_commute (q σ) (p σ)
    (op.onPool σ) (ShaAvJetsComplete.JetsW3.hpOrth_symm
      (ShaAvJetsComplete.JetsW3.WorkshopV_orth w))).symm.eq

omit h in
lemma Operator.bijective {T : d.script.Bop} (op : c.Operator w T)
    (full : FullScene c) : Function.Bijective (c.P.act T) :=
  by
    letI : c.S.W.Sound := c.S.sound
    exact Operators.eligibleBijective (full c.slot) op.eligible

omit h in
lemma Operator.fresh {T : d.script.Bop} (op : c.Operator w T)
    (full : FullScene c) {x : c.Flag} (k : ∀ t, c.Fresh w (cut x t)) (t : ℝ) :
    c.Fresh w (cut (unwarp (c.P.act T) x) t) := by
  rw [cut_unwarp_of_bijective _ _ (op.bijective full)]
  intro R r p q
  exact (k t r p q).comap (c.P.toBAction.act_commute r op.rat (op.commute p q).symm).eq

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.ProbeBlocks
open ShaAvArenaV2.NSA ShaAvArenaV2.NSA.GermKit ShaAvArenaV2.Pas
open ShaAvArenaV2.ShelfModel ShaAvJetsComplete ShaWearFixed.Buckets
open ShaOpsSweetspotV2 (opBlockExact)
open Classical

variable {S A : NSA.Obj.{0}} {K : Type} [Field K]

/- The representation of a port projection is the coordinatewise get.
This argument specializes the port calculation of M11aMountPort. -/
private lemma d_eq_heq_m {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma d_mk_eq_m {α β : Type} {a : α} {b : β} (e : α = β) (h : HEq a b) :
    (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma same_stage_heq_m {j : ShelfModel.Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq_m hk

private lemma payload_inj_m {I : Obj.{0}} {x y : I} (h : payload x = payload y) : x = y :=
  I.store.injective (Subtype.ext h)

private lemma get_pay {x : HP S A}
    {s : ShelfModel.Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    {xv : ∀ k, Port (α k) (β k)} (hx : payload x = pay s xv) :
    payload (hpGet x) = pay s (fun k => (xv k).get) := by
  let pt := obj_pair_tok S A
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0 : A.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hP0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  let px := exists_pay ((tok_payload x).trans hP0)
  let rx := px.choose; let x0 := px.choose_spec.choose
  have hget : payload (hpGet x) = pay rx.stage (fun k => (x0 k).get) := by
    unfold hpGet; dsimp only; exact payload_fromPayload _ _
  have hS1 : S.token = GermKit.g rx.stage (fun k => α0 (rx k)) :=
    hS0.trans (g_reidx rx α0).symm
  have hA1 : A.token = GermKit.g rx.stage (fun k => β0 (rx k)) :=
    hA0.trans (g_reidx rx β0).symm
  have hget_s : payload (hpGet x) = pay s (fun k => (xv k).get) := by
    let w := rx.stage.joint s
    let q0 := Reidx.grow (ShelfModel.Stage.le_joint_left rx.stage s)
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_right rx.stage s)
    rw [hget, ← pay_reidx q0, ← pay_reidx q1]
    have eS : ∀ᶠ k in base w, α0 (rx (q0 k)) = α (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hS1.symm.trans (hS.trans (g_reidx q1 α).symm)))
    have eA : ∀ᶠ k in base w, β0 (rx (q0 k)) = β (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hA1.symm.trans (hA.trans (g_reidx q1 β).symm)))
    have ex : ∀ᶠ k in base w, HEq (x0 (q0 k)) (xv (q1 k)) :=
      (same_stage_heq_m ((pay_reidx q0 _).trans
        (px.choose_spec.choose_spec.trans (hx.trans (pay_reidx q1 xv).symm)))).mono fun _ h => h.2
    refine geq.mpr ((eS.and (eA.and ex)).mono fun k ⟨es, ea, hx'⟩ => ?_)
    have : ∀ {X₁ X₂ Y₁ Y₂ : Type} (e1 : X₁ = X₂) (e2 : Y₁ = Y₂)
        {p₁ : Port X₁ Y₁} {p₂ : Port X₂ Y₂}, HEq p₁ p₂ →
        (⟨X₁ → Y₁, p₁.get⟩ : NSA.GermKit.D.{0}) = ⟨X₂ → Y₂, p₂.get⟩ := by
      intro X₁ X₂ Y₁ Y₂ e1 e2 p₁ p₂ hp'; subst e1; subst e2; cases eq_of_heq hp'; rfl
    exact this es ea hx'
  exact hget_s

private lemma comp_point {a b c a' b' c' : Type} (f g : D.{0})
    (v : a' → b') (w : b' → c')
    (e1 : a = a') (e2 : b = b') (e3 : c = c')
    (hf : f = ⟨b' → c', w⟩) (hg : g = ⟨a' → b', v⟩) :
    (if h : f.type = (b → c) ∧ g.type = (a → b) then
      (⟨a → c, fun x => (cast h.1 f.val) ((cast h.2 g.val) x)⟩ : D.{0})
    else ⟨Unit, ()⟩) = ⟨a' → c', w ∘ v⟩ := by
  subst a b c f g
  rw [dif_pos ⟨rfl,rfl⟩]
  rfl

set_option maxRecDepth 4096 in
private lemma comp_pay {A B C : NSA.Obj.{0}} {t : ShelfModel.Stage}
    {a b c : Sample → Type}
    (ha : A.token = GermKit.g t a) (hb : B.token = GermKit.g t b)
    (hc : C.token = GermKit.g t c)
    {f : Arr B C} {g : Arr A B} {w : ∀ k, b k → c k} {v : ∀ k, a k → b k}
    (hw : payload f = pay t w) (hv : payload g = pay t v) :
    payload (arrComp f g) = pay t (fun k => w k ∘ v k) := by
  let s := (support A.token).joint ((support B.token).joint ((support C.token).joint
    ((support (payload f)).joint (support (payload g)))))
  let α := (support_le (d := A.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose
  have hA : GermKit.g s α = A.token :=
    (support_le (d := A.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose_spec
  let β := (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  have hB : GermKit.g s β = B.token :=
    (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  let γ := (support_le (d := C.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))).choose
  have hC : GermKit.g s γ = C.token :=
    (support_le (d := C.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))).choose_spec
  let fv := (support_le (d := payload f) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose
  have hf : GermKit.g s fv = payload f :=
    (support_le (d := payload f) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose_spec
  let gv := (support_le (d := payload g) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose
  have hg : GermKit.g s gv = payload g :=
    (support_le (d := payload g) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose_spec
  unfold arrComp
  rw [payload_fromPayload]
  let j := s.joint t
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left s t)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_right s t)
  rw [← g_reidx r, ← pay_reidx q]
  refine geq.mpr ?_
  filter_upwards [g_type_eq (hA.trans ha), g_type_eq (hB.trans hb),
    g_type_eq (hC.trans hc), geq.mp ((g_reidx r fv).trans ((hf.trans hw).trans (pay_reidx q w).symm)),
    geq.mp ((g_reidx r gv).trans ((hg.trans hv).trans (pay_reidx q v).symm))]
    with k ea eb ec ef eg
  exact comp_point (fv (r k)) (gv (r k)) (v (q k)) (w (q k)) ea eb ec ef eg

private lemma block_point {α β : Type} {N : ℕ} {x : α → Fin N} {y : β → Fin N}
    (e : α = β) (h : HEq x y) (d : DecidableEq α) (i : Fin N) :
    (⟨Matrix α α (MonoidAlgebra K Gate), @Matrix.diagonal α (MonoidAlgebra K Gate) d _
      (fun a => if x a = i then 1 else 0)⟩ : D.{0}) =
      ⟨Matrix β β (MonoidAlgebra K Gate), Matrix.diagonal (fun b => if y b = i then 1 else 0)⟩ := by
  subst β
  cases eq_of_heq h
  have hd : d = Classical.typeDecidableEq α := Subsingleton.elim _ _
  subst d
  rfl

/- Transport the defining diagonal of opBlockExact across changes of sample. -/
set_option maxRecDepth 4096 in
lemma block_pay [HIdx S] {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N)
    {j : ShelfModel.Stage} {γ : Sample → Type} {v : ∀ k, γ k → Fin N}
    (ht : S.token = GermKit.g j γ) (hb : payload b = pay j v) :
    payload (opBlockExact (K := K) (G := Gate) b i) =
      pay j (fun k => Matrix.diagonal (fun a => if v k a = i then (1 : MonoidAlgebra K Gate) else 0)) := by
  let pt := obj_single_tok S
  let st := pt.choose
  let α := pt.choose_spec.choose
  have hS : S.token = NSA.GermKit.g st α := pt.choose_spec.choose_spec
  have hH : (HFin (std N)).token = NSA.GermKit.g st (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS]; rfl
  have hF : (Arr S (HFin (std N))).token = NSA.GermKit.g st (fun k => α k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS, hH]; rfl
  let pd := exists_pay ((tok_payload (HIdx.idxDec (I := S))).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload b).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  let r1 := rd.comp rf
  have hfv : payload b = pay r1.stage fv := pf.choose_spec.choose_spec.symm
  have ha : S.token = GermKit.g r1.stage (fun k => α (r1 k)) :=
    hS.trans (g_reidx r1 _).symm
  have eq : payload (opBlockExact (K := K) (G := Gate) b i) =
      pay r1.stage (fun k =>
        letI := dv (rf k)
        Matrix.diagonal (fun x => if fv k x = i then (1 : MonoidAlgebra K Gate) else 0)) := by
    unfold opBlockExact
    exact payload_fromPayload ..
  let p := Reidx.grow (ShelfModel.Stage.le_joint_left r1.stage j)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_right r1.stage j)
  rw [eq, ← pay_reidx p, ← pay_reidx q]
  refine geq.mpr ?_
  filter_upwards [g_type_eq (ha.symm.trans ht),pay_heq_of_eq (hfv.symm.trans hb)] with k e h
  exact block_point e h.2 (dv (rf (p k))) i

private lemma diagonal_port {α β : Type} {N : ℕ} (p : Port α β) (b : β → Fin N) (i : Fin N) :
    p.infM (Matrix.diagonal (fun y => if b y = i then (1 : MonoidAlgebra K Gate) else 0)) =
      Matrix.diagonal (fun x => if (b ∘ p.get) x = i then 1 else 0) := by
  ext x y : 1
  rw [Port.infM, Port.vary, Matrix.of_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [Port.Fiber, p.put_get]
  rw [if_neg h]
  split
  · next he =>
      refine if_neg fun hx => h ?_
      exact (p.put_get x).symm.trans ((congrArg (p.put x) hx).trans he)
  · rfl

theorem inflate_block [HIdx S] [HIdx A] {N : ℕ} (p : HP S A)
    (b : Arr A (HFin (std N))) (i : Fin N) :
    Op.inflate p (opBlockExact (K := K) (G := Gate) b i) = opBlockExact (arrComp b (hpGet p)) i := by
  obtain ⟨s,α,β,hS,hA⟩ := obj_pair_tok S A
  have hF : (HFin (std N)).token = GermKit.g s (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hP : (HP S A).token = GermKit.g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, NSA.Obj.token_ofToken, hS, hA]; rfl
  have hB : (Arr A (HFin (std N))).token = GermKit.g s (fun k => β k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hA, hF]; rfl
  obtain ⟨r,x,hx⟩ := exists_pay ((tok_payload p).trans hP)
  obtain ⟨q,y,hy⟩ := exists_pay ((tok_payload b).trans (hB.trans (g_reidx r _).symm))
  let rq := r.comp q
  have hs := hS.trans (g_reidx rq _).symm
  have ha := hA.trans (g_reidx rq _).symm
  have hf := hF.trans (g_reidx rq _).symm
  have hp := hx.symm.trans (pay_reidx q _).symm
  have hcomp := comp_pay hs ha hf hy.symm (get_pay hs ha hp)
  apply payload_inj_m
  rw [OpExt.inflate_pay hs ha hp (block_pay b i ha hy.symm), block_pay _ _ hs hcomp]
  exact congrArg (pay rq.stage) (funext fun k => diagonal_port (x (q k)) (y k) i)

theorem onPort_block [HIdx S] [HIdx A] {N : ℕ} (p : HP S A)
    (b : Arr A (HFin (std N))) (i : Fin N) :
    OnPort p (opBlockExact (K := K) (arrComp b (hpGet p)) i) := by
  exact ⟨opBlockExact b i, inflate_block p b i⟩

/- Align the input and output indices with the coefficients, as in M10cOpCoeff. -/
private lemma align_op2 {G : Type} [HIdx S] [Group G] (M N : Op S K G) (i i' : S) (g₀ : Hy G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type)
      (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
      (mv nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G))
      (iv jv : ∀ k, α k) (gv : Sample → G),
      S.token = GermKit.g j α ∧
      payload (inferInstance : HIdx S).idxFin = pay j fS ∧
      payload (inferInstance : HIdx S).idxDec = pay j dS ∧
      payload M = pay j mv ∧
      payload N = pay j nv ∧
      payload i = pay j iv ∧
      payload i' = pay j jv ∧
      germEquiv G g₀ = GermKit.g j gv := by
  obtain ⟨j0, α0, f0, d0, mv0, nv0, hS0, hf0, hd0, hM0, hN0⟩ := op_repr2 M N
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans hS0)
  obtain ⟨rj, jv0, hjv0⟩ := exists_pay ((tok_payload i').trans (hS0.trans (g_reidx ri α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rj.stage sg)
  let rt := (ri.comp rj).comp r1
  refine ⟨j, fun k => α0 (rt k), fun k => f0 (rt k), fun k => d0 (rt k),
    fun k => mv0 (rt k), fun k => nv0 (rt k),
    fun k => iv0 (rj (r1 k)), fun k => jv0 (r1 k), fun k => gv0 (r2 k),
    hS0.trans (g_reidx rt α0).symm,
    hf0.trans (pay_reidx rt f0).symm,
    hd0.trans (pay_reidx rt d0).symm,
    hM0.trans (pay_reidx rt mv0).symm,
    hN0.trans (pay_reidx rt nv0).symm,
    hiv0.symm.trans ((pay_reidx rj iv0).symm.trans (pay_reidx r1 _).symm),
    hjv0.symm.trans (pay_reidx r1 jv0).symm,
    hgv0.symm.trans (g_reidx r2 gv0).symm⟩

lemma bucket_pay {N : ℕ} [NeZero N] {j : ShelfModel.Stage}
    {k : Hy ℕ} {a : Sample → ℕ} (hk' : k = germ j a) :
    payload (bucket N k) = pay j (fun i => bucketStd N (a i)) := by
  let s := support (germEquiv ℕ k)
  let kv := (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose
  have hk : GermKit.g s kv = germEquiv ℕ k :=
    (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose_spec
  have hh : payload (bucket N k) = pay s (fun i => bucketStd N (kv i)) := by
    unfold bucket
    exact payload_fromPayload ..
  have e : GermKit.g s kv = GermKit.g j a :=
    hk.trans ((congrArg (germEquiv ℕ) hk').trans (FsRebuildFixed.OpExt.germEquiv_germ ..))
  let q := Reidx.grow (ShelfModel.Stage.le_joint_left s j)
  let r := Reidx.grow (ShelfModel.Stage.le_joint_right s j)
  rw [hh, ← pay_reidx q, ← pay_reidx r]
  apply geq.mpr
  exact (g_val_eq e).mono fun i hi =>
    congrArg (fun n => (⟨Fin n → Fin N, bucketStd N n⟩ : D.{0})) hi

private lemma entries {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}
    (f : α → Fin N) (i j : Fin N) (M : Matrix α α (MonoidAlgebra K Gate))
    (x y : α) (g : Gate)
    (hk : (M x y).coeff g ≠ 0 → f x = i → f y = j → False) :
    ((@Matrix.diagonal α (MonoidAlgebra K Gate) (Classical.typeDecidableEq α) _
      (fun a => if f a = i then 1 else 0) *
      (M * @Matrix.diagonal α (MonoidAlgebra K Gate) (Classical.typeDecidableEq α) _
        (fun a => if f a = j then 1 else 0))) x y).coeff g = 0 := by
  have hd : Classical.typeDecidableEq α = (inferInstance : DecidableEq α) := Subsingleton.elim _ _
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : f x = i
  · by_cases l : f y = j
    · rw [if_pos h, if_pos l, one_mul, mul_one]
      exact by_contra fun ne => hk ne h l
    · rw [if_neg l, mul_zero, mul_zero]; rfl
  · rw [if_neg h, zero_mul]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
lemma off_band [HIdx S] [Nonempty S] {N : ℕ} [NeZero N] {k h : Hy ℕ}
    (p : HP S (HFin k)) (Q : Op S K Gate) (i j : Fin N)
    {r : ℝ} (hk : hnatToReal h ≤ std r * hnatToReal k)
    (hz : ∀ x y g, Q.coeff x y g ≠ 0 → hval (p x) ≤ hval (p y) + h)
    (sep : ∀ {n : ℕ} (x y : Fin n), (x.val : ℝ) ≤ y.val + r*n →
      bucketStd N n x = i → bucketStd N n y = j → False) :
    let b := arrComp (bucket N k) (hpGet p)
    opBlockExact b i * (Q * opBlockExact b j) = 0 := by
  intro b
  apply OpAlg.op_ext
  intro x y g₀
  obtain ⟨j0,α0,f0,d0,mv0,_,iv0,jv0,gv0,hS0,hf0,hd0,hM0,_,hi0,hj0,hg0⟩ :=
    align_op2 Q 0 x y g₀
  obtain ⟨j1,a0,b0,hk0,hh0⟩ := hy_pair_germ k h
  let q := Reidx.grow (ShelfModel.Stage.le_joint_left j0 j1)
  let z := Reidx.grow (ShelfModel.Stage.le_joint_right j0 j1)
  have ht : (HFin k).token = GermKit.g j1 (fun u => Fin (a0 u)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hk0, FsRebuildFixed.OpExt.germEquiv_germ]
    rfl
  have hp0 : (HP S (HFin k)).token =
      GermKit.g q.stage (fun l => Port (α0 (q l)) (Fin (a0 (z l)))) := by
    rw [HP,obj₂,NSA.Obj.token_ofToken,hS0.trans (g_reidx q _).symm,ht.trans (g_reidx z _).symm]
    rfl
  obtain ⟨t,pv,hp⟩ := exists_pay ((tok_payload p).trans hp0)
  let R := q.comp t
  let Z := z.comp t
  let a := fun l => a0 (Z l)
  let v := fun l => b0 (Z l)
  have ha : k = germ t.stage a := hk0.symm.trans (germ_reidx Z a0).symm
  have hv : h = germ t.stage v := hh0.symm.trans (germ_reidx Z b0).symm
  have hs := hS0.trans (g_reidx R _).symm
  have he := ht.trans (g_reidx Z _).symm
  have hN : (HFin (std N)).token = GermKit.g t.stage (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hb : payload b = pay t.stage (fun l => bucketStd N (a l) ∘ (pv l).get) :=
    comp_pay hs he hN (bucket_pay ha) (get_pay hs he hp.symm)
  have hf := hf0.trans (pay_reidx R _).symm
  have hd := hd0.trans (pay_reidx R _).symm
  have hM := hM0.trans (pay_reidx R _).symm
  have hi := hi0.trans (pay_reidx R _).symm
  have hj := hj0.trans (pay_reidx R _).symm
  have hg := hg0.trans (g_reidx R _).symm
  have hX := JetsW3.hval_pay ha (OpAlg.hp_apply_pay hs he hp.symm hi)
  have hY := JetsW3.hval_pay ha (OpAlg.hp_apply_pay hs he hp.symm hj)
  have hQ := OpAlg.coeff_eq_pay hs hM hi hj hg
  have hprod := OpExt.mul_pay hs hf hd (block_pay (K := K) b i hs hb)
    (OpExt.mul_pay hs hf hd hM (block_pay b j hs hb))
  rw [OpAlg.coeff_eq_pay hs hprod hi hj hg, OpAlg.coeff_zero]
  change _ = std (0 : K)
  rw [← germ_const t.stage]
  rw [hv, ha, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, ← germ_const t.stage r,
    germ_mul] at hk
  have hi' : ∀ᶠ l in base t.stage,
      (mv0 (R l) (iv0 (R l)) (jv0 (R l))).coeff (gv0 (R l)) ≠ 0 →
      ((pv l).get (iv0 (R l))).val ≤ ((pv l).get (jv0 (R l))).val + v l := by
    by_cases ne : Q.coeff x y g₀ = 0
    · have heq := hQ.symm.trans ne
      change _ = std (0 : K) at heq
      rw [← germ_const t.stage] at heq
      exact (germ_eq_iff.mp heq).mono fun l hl h => (h hl).elim
    · have hxy := hz x y g₀ ne
      rw [hX,hY,hv,germ_add] at hxy
      exact (hyPred₂_iff (· ≤ ·) |>.mp hxy).mono fun l hl _ => hl
  apply germ_eq_iff.mpr
  filter_upwards [hi',germ_le_iff.mp hk] with l hl hkl
  letI := f0 (R l)
  letI := d0 (R l)
  apply entries
  intro ne ei ej
  refine sep _ _ ?_ ei ej
  exact le_trans (by exact_mod_cast hl ne) (add_le_add le_rfl hkl)

end Conjectures.Bsd.ShaAvActivationPrimer.ProbeBlocks

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open ShaAvActivationPrimer ShaOpsSweetspotV2 FsRebuildFixed.OpExtras Stage Stage.Obj
open ShaWearFixed.Buckets

variable {u : ParamV} {d : ActDataV u}
local instance pNF10 (a : ActDataV u) : NumberField a.K := a.nf
local instance pGal10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance pIdx10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

lemma block_probe (i : Fin N) :
    OnPort w.probe (opBlockExact (K := d.K) (c.label w N) i) := by
  letI : NSA.HIdx (ProbeV u d.n (scale c.q)) := hidxProbe ..
  exact ProbeBlocks.onPort_block w.probe (bucket N _) i

lemma fits_racks {x : c.Flag} (f : ∀ t, c.Fresh w (cut x t)) :
    (c.racks w N).Fits x := by
  refine fun t => c.P.toBAction.block_split _ fun i => ?_
  exact f t (T := scriptLift d.script (opBlockExact (c.label w N) i))
    (fun _ => rat_opBlockExact ..) (fun _ => pure_opBlockExact ..) (fun _ => c.block_probe w N i)

variable {c w} {T : d.script.Bop} [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma Operator.stable_offset (op : c.Operator w T) (t : ℝ) :
    (c.P.act T).Stable (cut (c.offset w N) t) := by
  rw [cut_offset, ShaActivationUpper.Blocks.mask]
  refine Hom.Stable.iSup fun i => Hom.Stable.iSup fun _ => ?_
  change (c.P.act T).Stable (c.P.toBAction.block (c.label w N) i).range
  rw [← Hom.map_top]
  have r : scriptBopRat d.script (scriptLift d.script (opBlockExact (c.label w N) i)) :=
    fun _ => rat_opBlockExact ..
  exact Hom.Stable.top.map (c.P.toBAction.act_commute op.rat r
    (op.commute (fun _ => pure_opBlockExact ..) (fun _ => c.block_probe w N i))).eq

lemma Operator.unwarp_offset (op : c.Operator w T) :
    unwarp (c.P.act T) (c.offset w N) = c.offset w N :=
  unwarp_eq _ _ (op.stable_offset N)

lemma Operator.unwarp_load (op : c.Operator w T) (Z : c.Flag) :
    unwarp (c.P.act T) (c.load w N Z) = cadd (c.printFlag N T Z) (c.offset w N) := by
  rw [load, unwarp_cadd, op.unwarp_offset N]
  rfl

variable {N} {J : ArchKitV d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

lemma Primer.load_ramp : c.load w N Z = cadd Z (c.ramp w N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  rw [load, ramp, work, c.offset_eq,
    ← (k.cadd_simple l h.simple).add_eq_cadd, ← l.add_eq_cadd, k.cadd_add_right l h.simple]

lemma Primer.load_depth : c.load w N Z = cadd (cadd Z (c.offset w N)) (c.depth N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  rw [load, work, c.offset_eq, ← k.add_eq_cadd,
    k.cadd_add_left l (c.simple_depth N), cadd_comm Z,
    (l.cadd_simple k (c.simple_depth N)).add_eq_cadd]

lemma Primer.path_load {s : SwitchV d.arena c.M} {X X' : d.script.Bop}
    (r : scriptBopRat d.script X) (p : ∀ σ, CloseV w J c.l s (X σ) (X' σ)) :
    gap (unwarp (c.P.act X) (c.load w N Z)) (unwarp (c.P.act X') (c.load w N Z)) ≤
      scale c.q / u.P ^ (2*Param.A) := by
  rw [h.load_depth, unwarp_cadd, unwarp_cadd (c.P.act X'),
    unwarp_eq _ _ (c.stable_depth N r),
    unwarp_eq _ _ (c.stable_depth N (T := X') (fun σ => (p σ).finalEligible.rat))]
  exact (gap_cadd_right ..).trans (h.paths s X X' p)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.Day
open ShaAvJetsComplete ShaAvJetsComplete.JetsW3
open ShaAvArenaV2.NSA ShaAvArenaV2.Pas
open FsRebuildFixed.FSBase FsRebuildFixed.FsFlow FsRebuildFixed.TapeExtra
open FsRebuildFixed.OpExt Stage Stage.Obj Function
open ShaOpsExactSupportsFull.Assembly PriceFixed.Fsq
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}]

private lemma narrow {M : D.R} (good : Op.Good D.n M)
    {H : Subgroup Gate} (hs : M.Supported H) :
    ∃ F : Finset Gate, M.Supported (F : Set Gate) ∧ ∀ g ∈ F, g ∈ H := by
  classical
  letI := D.field
  letI := D.idx
  obtain ⟨s,fs,h⟩ := good.supp
  refine ⟨(fs.inter_of_left (H : Set Gate)).toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    obtain ⟨j, α, _, _, mv, hSt, _, _, hM⟩ := op_repr1 M
    rw [ShaAvJetsComplete.OpExt.supported_iff_pay s hSt hM] at h
    rw [ShaAvJetsComplete.OpExt.supported_iff_pay _ hSt hM] at hs ⊢
    exact (h.and hs).mono fun k hk i j' g hg => ⟨hk.1 i j' g hg,hk.2 i j' g hg⟩
  · intro g hg
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff] at hg
    exact hg.2

lemma stable_on {S : FoldedSqFull D} (s : S.menu) {H : Subgroup Gate}
    {X : S.tape.Cut} (hgood : S.Good X) (sp : S.tape.Sp X)
    (fixed : ∀ g ∈ H, S.tape.Stable (Op.gate g) X) {M : D.R} (hr : Op.Rat D.n M)
    (hs : M.Supported H) : ((S.slot s).vert M).Stable (S.view s X) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have lift {A : D.R} (g : Op.Good D.n A) (k : S.tape.Stable A X) :
      ((S.slot s).vert A).map (S.view s X) ≤ S.view s X := by
    have he := (S.tie.show_grade s hgood hgood g).2
    rw [sup_eq_right.mpr k] at he
    exact sup_eq_right.mp he.symm
  obtain ⟨x,hx,hg,hk⟩ := hr
  have fixedX : ((S.slot s).vert (Op.scalar x)).map (S.view s X) = S.view s X := by
    refine eq_of_len_eq (lift hg (sp hg (pure_scalar x))) (Hom.len_map_of_injective
      (plate_vert_scalar_bijective (S.slot s).toBAction (op_good_rat hg) ⟨x,rfl⟩ ?_).1 _)
    exact fun h => hx (scalar_injective (h.trans scalar_zero.symm))
  obtain ⟨F,hF,kF⟩ := narrow (D := D) hk (Supported.scalar_mul hs x)
  have e := lift hk (FsRebuildFixed.BinRename.tape_stable_of_supported S.tape_valid
    (sp) (op_good_rat hk) hF (fun g h => fixed g (kF g h)))
  rw [scalar_commute x M, (S.slot s).toBAction.vert_mul ⟨x,hx,hg,hk⟩ (op_good_rat hg),
    Hom.mul_map, fixedX] at e
  exact e

end Conjectures.Bsd.ShaAvActivationPrimer.Day

/-! ## Switch motion -/

namespace Conjectures.Bsd.ShaAvActivationPrimer

open ShaAvImpossibleV1.AR ShaInitialV2.Fixed PriceFixed PriceFixed.Fsq
open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Cross ShaAccessExact
open ShaOpsExactSupportsFull.Assembly ShaAvImpossibleV1.Terminal ShowCurtain

variable {u : ParamV} {d : ActDataV u}
local instance nf10 (a : ActDataV u) : NumberField a.K := a.nf
local instance gal10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance idx10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

open ShaAvJetsComplete ShaAvJetsComplete.JetsW3
open ShaAvArenaV2.NSA ShaAvArenaV2.Pas
open Filter MeasureTheory

local instance (a : ActDataV u) : Nonempty a.S := a.ne
local instance (a : ActDataV u) : Fits a.S a.n := a.fits
local instance (a : ActDataV u) (r : ℝ) : HIdx (ProbeV u a.n r) := hidxProbe u a.n r
local instance (a : ActDataV u) (r : ℝ) : HIdx (PoolV u a.n r) := hidxPool u a.n r

namespace Day
open FsRebuildFixed.FSBase FsRebuildFixed.FsFlow FsRebuildFixed.TapeExtra
open FsRebuildFixed.OpExt Stage Stage.Obj Function
open ShaOpsSweetspotV2 (basesWithFull)
variable {D : Script}

/- As in AV08, apply the operator through every adjustment of a base.
The view hypothesis here will come from support on the safe subgroup. -/
private theorem adjustSafe {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) {T : D.Bop}
    (ht : scriptBopRat D T)
    (hcomm_pow : ∀ d : ℝ, ((S.slot s).hot u T).comp ((S.slot s).power u d) =
      ((S.slot s).power u d).comp ((S.slot s).hot u T))
    (hstab_view : ∀ m ∈ B, ((S.slot s).act T).map (view s m.X) ≤ view s m.X)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (scAdjust S view B s u L) (scAdjust S view B s u K) := by
  induction B with
  | nil => exact hL
  | cons m B ih =>
    have ih' := ih ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
      (fun a ha => hstab_view a (List.mem_cons_of_mem _ ha))
    rw [scAdjust_cons, scAdjust_cons]
    split_ifs
    · intro x hx
      have hstab : ((S.slot s).act T).map (scGuard S view s m u) ≤ scGuard S view s m u := by
        rw [scGuard, Hom.map_sup]
        refine sup_le ((hstab_view m (List.mem_cons_self ..)).trans le_sup_left) ?_
        change ((S.slot s).act T).map (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range) ≤ _
        rw [Hom.range, ← Hom.comp_map]
        have hm1 := (S.slot s).act_mul ht (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
        have hm2 := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v}) ht
        have hce : T * scriptProj D {τ | scHere D u τ ≠ m.v} =
            scriptProj D {τ | scHere D u τ ≠ m.v} * T := by
          funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
        rw [← hm1, hce, hm2, Hom.comp_map]
        exact (((S.slot s).pr _).map_mono le_top).trans le_sup_right
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine AddSubgroup.mem_sup.mpr ⟨_, ⟨ih' ha.1,
        ((S.slot s).sync ht 0 0 u).carries hstab ha.2⟩, _, ?_, by rw [map_add]⟩
      change (S.slot s).power u (-m.d) ((S.slot s).hot u T b) ∈ scAdjust S view B s u K
      have hc := DFunLike.congr_fun (hcomm_pow (-m.d)) b
      dsimp only [Tower.Hom.comp_apply] at hc
      rw [← hc]
      exact ih' hb
    · exact ih'

private lemma stable_view {S : FoldedSqFull D} {p : Nat.Primes}
    (R : Dose S p) (s : S.menu) {H : Subgroup Gate}
    (fixed : ∀ g ∈ H, R.Fixed g) {M : D.R} (hr : Op.Rat D.n M)
    (hs : M.Supported H) :
    R.hist.On (fun X => ((S.slot s).vert M).Stable (S.view s X)) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have sp : R.hist.On S.tape.Sp := by
    rw [R.hist_eq, on_charges']
    exact fun v i => (cheap_nice' S ((mem_cheapLattice' S).mp (R.cheap v _))).inv
  intro m hm
  exact stable_on (S := S) s (R.stored.good m hm) (sp m hm)
    (fun g h => R.gate_on_hist (fixed g h) m hm) hr hs

lemma sends {S : FoldedSqFull D} {p : Nat.Primes}
    (R : Dose S p) (s : S.menu) (v : ShaAvImpossibleV1.FinPlace D.K)
    (hv : Unram D.K v.1) (full : PlateFullFixed D (S.slot s))
    {H : Subgroup Gate} (fixed : ∀ g ∈ H, R.Fixed g)
    {T : D.Bop} (h : ValidOp D T v H) :
    ((S.slot s).hot v T).Sends (basesWithFull S R.hist s v) (basesWithFull S R.hist s v) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.fits
  have ht := h.rat
  rw [show basesWithFull S R.hist s v =
        scAdjust S.toSquareFull S.view R.hist s v ((S.slot s).base v) from adjust_eq S R.hist s v _]
  refine adjustSafe R.current s v ht ?_ ?_ (plate_sends_base_unram_fixed full ht hv h.integral)
  · intro z
    have hm := scriptBopRat_lift (script_rat_pow D v.1 z)
    rw [Board.power, ← board_hot_mul (S.slot s).toBoard v ht hm,
      ← board_hot_mul (S.slot s).toBoard v hm ht]
    congr 1
    funext σ
    exact (script_scalar_commute (script_scalar_pow D v.1 z) _).eq.symm
  · intro m hm
    have hgood := R.stored.good m hm
    refine ShaActivationLower.Channels.act_map_le (S.slot s).toBAction (S.tie.split s hgood) ht ?_
    exact fun σ => stable_view R s fixed (ht σ) (h.safe σ) m hm

variable (c : SceneVExact d) (full : FullScene c) (m : FinEmb d.K d.arena.p)
local instance sceneSound (c : SceneVExact d) : c.S.W.Sound := c.S.sound

set_option maxRecDepth 4096 in
def eye (full : FullScene c) (m : FinEmb d.K d.arena.p) : c.P.toBoard.Eye where
  family := basesWithFull c.S.toFoldedSqFull c.dose.hist c.slot
  v := ⟨_, VPlace.mk m⟩
  depth := bigP u
  precision := 10 * scale c.q * u.P
  safe := c.l.safe
  depth_nn := (bigP_pos u).le
  precision_nn := by rw [pP_eq_bigP]; have := scale_pos c.q; have := bigP_pos u; positivity
  power := by
    let A := scCurrent_plate c.dose.current c.slot
    let v : ShaAvImpossibleV1.FinPlace d.script.K := ⟨d.arena.p, VPlace.mk m⟩
    have e : basesWithFull c.S.toFoldedSqFull c.dose.hist c.slot v = A.base v :=
      adjust_eq c.S.toFoldedSqFull c.dose.hist c.slot v _
    have p := SceneVExact.lo_large d c.q (a := 10 * scale c.q * u.P)
      (by rw [pP_eq_bigP]; linarith only [mul_pos (scale_pos c.q) (bigP_pos u)])
    have lo : bigP u ≤ (actSlot c.q).lo d.arena.p (10 * scale c.q * u.P) :=
      (pP_eq_bigP u).symm.le.trans p
    change (c.P.power v _).Sends (basesWithFull _ _ _ v) ((basesWithFull _ _ _ v).down _)
    rw [e]
    exact fun _ hx => Tower.Lat.down_anti _ lo (A.pow_lo v (10 * scale c.q * u.P) hx)
  sends h := sends c.dose c.slot ⟨d.arena.p,VPlace.mk m⟩ d.arena.unram
    (full c.slot) (H := c.l.safe) (fun _ hg => c.dose_fixed _ hg) h

lemma iris (x : c.Flag) : (eye c full m).iris x = c.screen m x := rfl

end Day

namespace MotionV

private lemma perm_mem {M : Type} (l : LayoutV u M) (e : Equiv.Perm (pΓ u)) :
    l.perm e ∈ l.safe :=
  fun x => l.mark.dep fun _ hi => l.y.put_out x _ (Finset.disjoint_right.mp l.disj hi)

private lemma dummy_mem {M : Type} (l : LayoutV u M) : l.dummyGate ∈ l.safe := by
  intro w
  refine l.mark.dep fun i hi => (l.dummy.prod l.y l.dummy_disjoint_y).put_out w _ ?_
  intro hz
  change i ∈ l.dummy.bits ∪ l.y.bits at hz
  rcases Finset.mem_union.mp hz with h|h
  · exact Finset.disjoint_right.mp l.dummy_disjoint (Finset.mem_union_right l.y.bits hi) h
  · exact Finset.disjoint_right.mp l.disj hi h

private lemma dummy_inv {M : Type} (l : LayoutV u M) : l.dummyGate⁻¹ = l.dummyGate := by
  apply Gate.ext
  intro x
  rfl

private lemma perm_shift {M : Type} (l : LayoutV u M) (e : pΓ u ≃+ pΓ u)
    (f : M → pΓ u) :
    l.perm e.toEquiv * l.shift f = l.shift (e ∘ f) * l.perm e.toEquiv := by
  apply Gate.ext
  intro x
  let r := l.y.prod l.mark l.disj
  have yp (z) : l.y (l.perm e.toEquiv z) = e (l.y z) := l.y.put_apply z _
  have ys (a : M → pΓ u) (z) : l.y (l.shift a z) = l.y z - a (l.mark z) :=
    congrArg Prod.fst (PulseBounds.read_shift l a z)
  have mp (z) : l.mark (l.perm e.toEquiv z) = l.mark z := perm_mem l e.toEquiv z
  apply r.eq_of_eq_and_out
  · change (l.y (l.perm e.toEquiv (l.shift f x)), l.mark (l.perm e.toEquiv (l.shift f x))) =
      (l.y (l.shift (e ∘ f) (l.perm e.toEquiv x)), l.mark (l.shift (e ∘ f) (l.perm e.toEquiv x)))
    rw [yp, ys, map_sub, ys, yp, mp, PulseBounds.mark_shift, PulseBounds.mark_shift, mp]
    rfl
  · intro i hi
    have hy : i ∉ l.y.bits := fun h => hi (Finset.mem_union_left _ h)
    have outp (z) : l.perm e.toEquiv z i = z i := l.y.put_out z _ hy
    have outs (a : M → pΓ u) (z) : l.shift a z i = z i := r.put_out z _ hi
    exact ((outp _).trans (outs f x)).trans ((outs _ _).trans (outp x)).symm

private lemma trivialTranslation {r : ℝ} (w : WorkshopV d r) (v : FinEmb d.K d.arena.p) :
    TranslateV w v 1 := by
  have h : Op.Local v (1 : d.script.R) :=
    ⟨FsRebuildFixed.OpExt.Pure.supp FsRebuildFixed.OpExt.pure_one,
      FsRebuildFixed.OpExtras.integralAt_one⟩
  refine ⟨⟨JetsExt.onPort_one,OpAlg.pure_one,OpAlg.rat_one,isUnit_one⟩,
    by rw [Ring.inverse_one]; exact OpAlg.pure_one,
    ⟨h,by rw [Ring.inverse_one]; exact h⟩, 1,h,OpAlg.pure_one, ?_, ?_⟩
  · rw [sub_self]
    exact FsRebuildFixed.OpExtras.divAt_zero
  intro x y g e
  rw [Filler.diagV (D := d) e]
  suffices ∀ a b : Hy ℕ, a ≤ a + b from this _ _
  intro a b
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  rw [ShaAvJetsComplete.germ_add]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.le_add_right ..)

private lemma triPool {r : ℝ} {w : WorkshopV d r} {X : d.script.R}
    (hx : OnPort w.pool X) : TriV w X := by
  obtain ⟨Y,rfl⟩ := hx
  intro x y g e
  exact (congrArg hval (OpAlg.diag_inflate (WorkshopV_orth w) e)).le

variable {c : SceneVExact d} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
  {N : ℕ} [NeZero N] {Y Z : c.Flag} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}

private def raw (s : SwitchV d.arena c.M) (t : pIndex u → pΓ u) (x : c.M) :=
  -(∑ i, s.β i x • t i)

set_option maxRecDepth 4096 in
private lemma branch (spec : SpecsV w J c.l s T) (σ : d.script.Br) (good : Prop)
    (f : c.M → pΓ u) (hit : good → s.CanShift m σ (c.key m σ) f) :
    ∃ X U G V g, ∃ a : c.α → pΓ u,
      Eligible d.n c.l.safe X ∧ OnPort w.pool X ∧
      CloseV w J c.l s (T σ) U ∧ At (d.script.emb m σ) U ∧
      CloseV w J c.l s X G ∧ At (d.script.emb m σ) G ∧
      TranslateV w (d.script.emb m σ) V ∧
      Op.DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P)
        (Op.mask (lowRows w.probe (Jets.band d.n (scale c.q))) * (V * U - G * V)) ∧
      g ∈ c.l.safe ∧
      c.l.shift f * permV d c.l σ = g * c.l.shift (a ∘ c.key m σ) ∧
      (good → c.EndMove w J s σ X g) := by
  have ps : permV d c.l σ ∈ c.l.safe := by
    unfold permV
    split
    · exact perm_mem _ _
    · exact dummy_mem _
  have sh (a : c.M → pΓ u) : c.l.shift a ∈ c.l.safe := PulseBounds.mark_shift c.l a
  by_cases h : good ∧ σ ∈ d.arena.active
  · obtain ⟨t,tHit,χ,e⟩ := hit h.1 h.2
    obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩ := spec.bridge m σ t tHit
    refine ⟨X,U,G,V, permV d c.l σ * c.l.shift (raw (c := c) s t), (d.arena.action σ).symm ∘ χ,
      x.eligible, x.onPool, p,u₁,q,u₂,a,b,c.l.safe.mul_mem ps (sh _),
      ?_, fun _ => .inl ⟨t,x,rfl⟩⟩
    rw [permV, if_pos h.2, mul_assoc, ← LayoutV_shift_add (K := d.K), perm_shift]
    congr 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, AddEquiv.apply_symm_apply]
    exact e i
  · have el := spec.eligible σ
    have pool := spec.onPool σ
    have p := Filler.close_refl (J := J) (S := s) el (triPool pool)
    have k := spec.atP σ (d.script.emb m σ)
    refine ⟨T σ,T σ,T σ,1,c.l.shift f * permV d c.l σ,fun _ => 0,el,pool,p,k,p,k,
      trivialTranslation _ _, ?_, c.l.safe.mul_mem (sh f) ps, ?_, fun g => ?_⟩
    · rw [one_mul, mul_one, sub_self, mul_zero]
      exact FsRebuildFixed.OpExtras.divAt_zero
    · change _ = _ * c.l.shift 0
      rw [LayoutV_shift_zero (K := d.K), mul_one]
    · have hn : σ ∉ d.arena.active := fun ha => h ⟨g,ha⟩
      rw [spec.inactive σ hn, permV, if_neg hn, dummy_inv]
      exact .inr ⟨rfl, f, rfl⟩

open SceneVExact

structure Leg (c : SceneVExact d) (w : WorkshopV d (scale c.q))
    (J : ArchKitV d.arena) (s : SwitchV d.arena c.M) (m : FinEmb d.K d.arena.p)
    (T U : d.script.Bop) : Prop where
  start : c.Operator w T
  path (σ) : CloseV w J c.l s (T σ) (U σ)
  here (σ) : At (d.script.emb m σ) (U σ)

def Transit (c : SceneVExact d) (w : WorkshopV d (scale c.q)) (m : FinEmb d.K d.arena.p)
    (V U G : d.script.Bop) : Prop :=
  ∀ σ, Op.DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P)
    (Op.mask (lowRows w.probe (Jets.band d.n (scale c.q))) *
      (V σ * U σ - G σ * V σ))

def Splice (c : SceneVExact d) (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)
    (s : SwitchV d.arena c.M) (m : FinEmb d.K d.arena.p) (T X : d.script.Bop) : Prop :=
  ∃ V U G : d.script.Bop, (∀ σ, TranslateV w (d.script.emb m σ) (V σ)) ∧
    Leg c w J s m T U ∧ Leg c w J s m X G ∧ Transit c w m V U G

set_option maxRecDepth 4096 in
lemma shift (h : c.Primer w J N Y Z) (spec : SpecsV w J c.l s T)
    (sp : ∀ (m : FinEmb d.K d.arena.p) (X : d.script.Bop), Splice c w J s m T X →
      dist (c.screen m (c.printFlag N T Z)) (c.screen m (c.printFlag N X Z)) ≤ 5 * c.mist) :
    c.ShiftApprox N Y Z s T := by
  intro ev sh hit m hm
  obtain ⟨F,many,can⟩ := hit.branches m hm
  choose X U G V g a el pool pu au pg ag translate transit safe gate finish
    using fun σ => branch spec σ _ _ (can σ)
  have step := sp m X ⟨V,U,G,translate,⟨operator spec,pu,au⟩,⟨⟨el,pool⟩,pg,ag⟩,transit⟩
  have approx := h.ends s X g F many el finish
  refine ⟨g,a,safe,funext gate,?_⟩
  have endBound := close_work_bound (pExp_le_L u.base) (scale_pos _) approx
    (v := 0) (div_nonneg (Real.sqrt_nonneg _) (param_L_pos_V u).le)
  rw [add_zero] at endBound
  have center : dist (c.printFlag N X Z) (unwarp (c.P.act X) (clip Y (-C0) C0)) ≤
      √(scale c.q) / u.L ^ (0.04:ℝ) := by
    rw [printFlag, dist_unwarp, dist_comm]
    exact h.close_work
  refine (dist_triangle _ (c.screen m (unwarp (c.P.act X) (clip Y (-C0) C0))) _).trans ?_
  refine (add_le_add ((dist_triangle _ (c.screen m (c.printFlag N X Z)) _).trans
    (add_le_add step (iris_small center))) (iris_small endBound)).trans_eq ?_
  ring

local instance mSound (c : SceneVExact d) : c.S.W.Sound := c.S.sound
variable {U V G X : d.script.Bop}

lemma emb_eq (m : FinEmb d.K d.arena.p) (σ : d.script.Br) :
    VPlace.mk (d.script.emb m σ) =
      VPlace.mk (d.script.emb (VPlaceRep (VPlace.mk m)) σ) := by
  apply vplace_mk_eq_mk.mpr
  intro x
  exact vplace_mk_eq_mk.mp (vplace_mk_rep (VPlace.mk m)).symm (σ x)

lemma at_rep {A : d.script.R} {σ : d.script.Br} (ha : At (d.script.emb m σ) A) :
    At (d.script.emb (VPlaceRep (VPlace.mk m)) σ) A :=
  ⟨⟨ha.1.supp, FsRebuildFixed.OpExtras.integralAt_congr ha.1.integral (emb_eq m σ)⟩,
    ⟨ha.2.supp, FsRebuildFixed.OpExtras.integralAt_congr ha.2.integral (emb_eq m σ)⟩⟩

lemma Leg.turn (p : Leg c w J s m T U) (full : FullScene c) :
    (Day.eye c full m).Turn U :=
  Operators.turn _ (fun σ => (p.path σ).finalEligible.rat)
    (fun σ => (p.path σ).finalEligible.supp) (fun σ => (p.path σ).finalEligible.inv_supp)
    (fun σ => (p.path σ).finalEligible.unit) (fun σ => at_rep (p.here σ))

lemma translation_turn (full : FullScene c)
    (p : ∀ σ, TranslateV w (d.script.emb m σ) (V σ)) : (Day.eye c full m).Turn V := by
  refine Operators.turn _ (fun σ => (p σ).plain.rat) ?_ ?_
    (fun σ => (p σ).plain.unit) (fun σ => at_rep (p σ).here)
  · intro σ
    exact OpAlg.supported_mono (p σ).plain.pure (Set.singleton_subset_iff.mpr c.l.safe.one_mem)
  · intro σ
    exact OpAlg.supported_mono (p σ).inv_pure (Set.singleton_subset_iff.mpr c.l.safe.one_mem)

lemma len_unwarp {C : Stage} [C.Full] {B : C.Obj} (f : Stage.Obj.Hom B B) (x : F B.Cut) :
    len (unwarp f x) = len x :=
  (grade_len_push (X := F B.Cut) (Y := F B.Cut)
    (riso_embed (warpIso f).symm).toGrade x).trans (one_mul _)

private lemma gap_to_dist {r x : ℝ} (hr : 0 < r) (hx : x ≤ r / u.P ^ (2*Param.A)) :
    (2*C0 - (-(2*C0) - Mesh.r0)) * (2*x) ≤ r / u.L ^ (0.1:ℝ) := by
  let k := (2*C0 - (-(2*C0) - Mesh.r0)) * 2
  have hk : 0 ≤ k := by norm_num [k, C0, Mesh.r0, Mesh.C0]
  have g : u.L ≤ u.P ^ (2*Param.A) :=
    (ShaActivationUpper.L_le_P u).trans (le_self_pow₀ (one_le_P u) (by decide))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hx.trans
    (div_le_div_of_nonneg_left hr.le (param_L_pos_V u) g)) hk).trans ?_
  have z := ShaActivationUpper.frac_shift_bound u.base (a := 0.1) (b := 1)
    (k := k) hr.le (by norm_num [k,C0,Mesh.r0,Mesh.C0]) (by norm_num)
  rw [Real.rpow_one] at z
  exact z

lemma path_close (h : c.Primer w J N Y Z) (p : Leg c w J s m T U) :
    dist (c.screen m (unwarp (c.P.act T) (c.load w N Z)))
      (c.screen m (unwarp (c.P.act U) (c.load w N Z))) ≤ c.mist := by
  have e := dist_sq_cap (unwarp_cap (c.P.act T) h.cap_load) (unwarp_cap (c.P.act U) h.cap_load)
  have lenEq := (len_unwarp (c.P.act T) (c.load w N Z)).trans
    (len_unwarp (c.P.act U) (c.load w N Z)).symm
  have aux {a b : c.Flag} (h : len a = len b) : d1 a b = 2 * gap a b := by
    rw [d1_eq]
    linarith only [gap_sub_rev a b, h]
  have d1eq := aux lenEq
  rw [d1eq] at e
  have g := e.trans (gap_to_dist (scale_pos _) (h.path_load p.start.rat p.path))
  have b := close_work_bound (pExp_le_L u.base) (scale_pos _) g (v := 0)
    (div_nonneg (Real.sqrt_nonneg _) (param_L_pos_V u).le)
  rw [add_zero] at b
  exact iris_small b

set_option maxRecDepth 4096 in
lemma leg (full : FullScene c) (h : c.Primer w J N Y Z) (p : Leg c w J s m T U) :
    dist (warp ((Day.eye c full m).see U)
      (c.screen m (cadd (c.printFlag N T Z) (c.offset w N))))
      (c.screen m (c.load w N Z)) ≤ c.mist := by
  letI := c.S.sound
  have bu := Operators.eligibleBijective (full c.slot) (T := U)
    (fun σ => (p.path σ).finalEligible)
  have turn := p.turn full
  have eu : c.screen m (unwarp (c.P.act U) (c.load w N Z)) =
      unwarp ((Day.eye c full m).see U) (c.screen m (c.load w N Z)) :=
    (Day.eye c full m).iris_unwarp turn.valid bu turn.bijective _
  let eye := Day.eye c full m
  rw [← p.start.unwarp_load N]
  have en := dist_unwarp (eye.see U)
    (warp (eye.see U) (eye.iris (unwarp (c.P.act T) (c.load w N Z)))) (eye.iris (c.load w N Z))
  rw [unwarp_warp] at en
  refine en.ge.trans ?_
  change dist (c.screen m (unwarp (c.P.act T) (c.load w N Z)))
    (unwarp ((Day.eye c full m).see U) (c.screen m (c.load w N Z))) ≤ c.mist
  rw [← eu]
  exact path_close h p

namespace Projection

open ShaActivationUpper (Blocks)
open ShaOpsSweetspotV2 (opBlockExact)
open FsRebuildFixed.OpExtras
open Stage Stage.Obj ShaActivationLower.Branch
open Classical

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s₀ : Stamp}
variable {P : Board D W s₀} (e : P.Eye)
variable (b : NSA.Arr D.S (HFin (std N)))

def unitBlock (j : Fin N) : D.Bop := scriptLift D (opBlockExact b j)

def projection (I : Set (Fin N)) : D.Bop := ∑ i ∈ Finset.univ.filter (· ∈ I), unitBlock b i

lemma valid_unit (j : Fin N) : e.Valid (unitBlock b j) :=
  valid_vert (good_opBlockExact ..) (pure_opBlockExact ..)

lemma valid (I : Set (Fin N)) : e.Valid (projection b I) :=
  Valid.sum _ (fun j _ => valid_unit e b j)

lemma mul_unit {I : Set (Fin N)} {j : Fin N} (hj : j ∈ I) :
    projection b I * unitBlock b j = unitBlock b j := by
  rw [projection, Finset.sum_mul, Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hj⟩)]
  · exact funext fun σ => opBlockExact_idem _ _
  · intro i _ h
    funext σ
    change opBlockExact b i * opBlockExact b j = (0 : D.R)
    rw [opBlockExact_mul, if_neg h]

lemma idem (I : Set (Fin N)) : projection b I * projection b I = projection b I := by
  unfold projection
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ h => mul_unit _ (Finset.mem_filter.mp h).2

lemma act_projection (P : Board D W s₀) (I : Set (Fin N)) :
    P.act (projection b I) =
      ∑ i ∈ Finset.univ.filter (· ∈ I), P.toBAction.block b i :=
  P.toBAction.act_sum _ (A := unitBlock b) (fun i _ _ => rat_opBlockExact ..)

lemma range_eq (P : Board D W s₀) (I : Set (Fin N)) :
    (P.toBAction.blocks b).mask I = (P.act (projection b I)).range := by
  rw [act_projection, ← Hom.map_top]
  symm
  refine eq_of_len_eq (Hom.sum_map_le (fun i h =>
    (P.toBAction.blocks b).block_le_mask (Finset.mem_filter.mp h).2)) ?_
  rw [(P.toBAction.block_ortho b).len_sum_map (fun _ _ => Hom.Stable.top),
    Blocks.len_mask, Finset.sum_filter]
  rfl

def stable (P : Board D W s₀) (x : F P.obj.Cut) : Prop :=
  ∀ i t, (P.toBAction.block b i).Stable (cut x t)

variable {x y : F P.obj.Cut}

lemma fits (h : stable b P x) : (P.toBAction.blocks b).Fits x :=
  fun t => P.toBAction.block_split b fun i => h i t

lemma stable_add (h : stable b P x) (z : Fin N → ℝ) :
    stable b P ((P.toBAction.blocks b).add x z) := by
  intro i t
  rw [P.toBAction.block_cut_add b h]
  exact Hom.Stable.iSup fun j => (P.toBAction.block_ortho b).stable_map _ i j

lemma iris_block (hx : stable b P x) (z : Fin N → ℝ) :
    e.iris (cadd x ((P.toBAction.blocks b).flag z)) =
      cadd (e.iris x) (e.iris ((P.toBAction.blocks b).flag z)) := by
  refine ShaActivationUpper.grade_cadd_of_inf (X := F P.obj.Cut) (Y := F e.bar.Cut)
    e.grade ?_
  intro t r
  rw [Blocks.cut_flag, range_eq]
  refine e.trace_inf_range (valid e b _) (idem b _) ?_
  rw [act_projection]
  exact Hom.Stable.sum fun i _ => hx i t

lemma dist_add (hx : stable b P x) (hy : stable b P y) (z : Fin N → ℝ) :
    dist (e.iris ((P.toBAction.blocks b).add x z)) (e.iris ((P.toBAction.blocks b).add y z)) ≤
      dist (e.iris x) (e.iris y) := by
  rw [(fits b hx).add_eq_cadd, (fits b hy).add_eq_cadd, iris_block e b hx, iris_block e b hy]
  exact (dist_cadd_le ..).trans_eq (by rw [dist_self, add_zero])

lemma cancel (hx : stable b P x) (hy : stable b P y) (z : Fin N → ℝ) :
    dist (e.iris (cadd x ((P.toBAction.blocks b).flag z)))
        (e.iris (cadd y ((P.toBAction.blocks b).flag z))) =
      dist (e.iris x) (e.iris y) := by
  rw [← (fits b hx).add_eq_cadd, ← (fits b hy).add_eq_cadd]
  refine (dist_add e b hx hy z).antisymm ?_
  have h := dist_add e b (stable_add b hx z) (stable_add b hy z) (-z)
  rwa [Blocks.add_add, Blocks.add_add, add_neg_cancel, (fits b hx).add_zero,
    (fits b hy).add_zero] at h

end Projection

lemma stable_of_fresh {x : c.Flag} (f : ∀ t, c.Fresh w (cut x t)) :
    Projection.stable (c.label w N) c.P.toBoard x :=
  fun i t => f t (T := scriptLift d.script (ShaOpsSweetspotV2.opBlockExact (c.label w N) i))
    (fun _ => FsRebuildFixed.OpExtras.rat_opBlockExact ..)
    (fun _ => FsRebuildFixed.OpExtras.pure_opBlockExact ..) (fun _ => c.block_probe w N i)

lemma cancel (full : FullScene c) {x y : c.Flag} (hx : ∀ t, c.Fresh w (cut x t))
    (hy : ∀ t, c.Fresh w (cut y t)) :
    dist (c.screen m (cadd x (c.offset w N))) (c.screen m (cadd y (c.offset w N))) =
      dist (c.screen m x) (c.screen m y) := by
  rw [offset_eq]
  exact Projection.cancel (Day.eye c full m) _ (stable_of_fresh hx)
    (stable_of_fresh hy) _

namespace Band

open ShaAvArenaV2.ShelfModel ShaAvArenaV2.Growth
open ShaAvArenaV2.NSA.GermKit hiding G
open Classical

private lemma almostLE_of_le {a b : Hy ℝ} (h : a ≤ b) : AlmostLE 2 a b := by
  intro ⟨m, hm⟩
  rw [max_eq_right (sub_nonpos.mpr h), abs_zero, mul_zero, abs_one] at hm
  norm_num at hm

private lemma card_head {K : Type} [Field K] {k : ℕ} (h : ℕ) :
    (Matrix.diagonal (fun i : Fin k => if h ≤ i.val then (0 : K) else 1)).rank ≤ h := by
  rw [Matrix.rank_diagonal]
  let a := fun i : Fin k => (if h ≤ i.val then (0 : K) else 1) ≠ 0
  let f : Subtype a → Fin h := fun i => ⟨i.val.val, lt_of_not_ge fun he =>
    i.property (if_pos he)⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f (fun _ _ e => Subtype.ext (Fin.ext
    (congrArg (fun y : Fin h => y.val) e)))

private lemma finite_rank {α K : Type} [Field K] [Fintype α] [DecidableEq α]
    {k : ℕ} (p : Port α (Fin k)) (h : ℕ) {r : ℝ} (hr : 0 ≤ r) (hh : (h:ℝ) ≤ r * k) :
    (((1 : Matrix α α (MonoidAlgebra K Gate)) -
      Matrix.diagonal (fun x => @ite (MonoidAlgebra K Gate) (h ≤ (p.get x).val)
        (Classical.propDecidable _) 1 0)).map
      (fun a => a.coeff 1)).rank / (Nat.card α : ℝ) ≤ r := by
  let M := Matrix.diagonal (fun i : Fin k => if h ≤ i.val then (0 : K) else 1)
  have he : ((1 : Matrix α α (MonoidAlgebra K Gate)) -
      Matrix.diagonal (fun x => if h ≤ (p.get x).val then 1 else 0)).map
      (fun a => a.coeff 1) = p.infM M := by
    ext x y : 1
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Port.infM, Port.vary, Matrix.of_apply, M]
    by_cases xy : x = y
    · subst y
      by_cases e : h ≤ (p.get x).val <;> simp [Port.Fiber, p.put_get, e]
    rw [if_neg xy, if_neg xy, sub_self]
    split
    · next hxy =>
        have ne : p.get x ≠ p.get y := fun e =>
          xy ((p.put_get x).symm.trans ((congrArg (p.put x) e).trans hxy))
        rw [if_neg ne]
        rfl
    · rfl
  have he' : (fun x => @ite (MonoidAlgebra K Gate) (h ≤ (p.get x).val)
      (Classical.propDecidable _) 1 0) =
      (fun x => if h ≤ (p.get x).val then (1 : MonoidAlgebra K Gate) else 0) := by
    funext x
    split_ifs <;> rfl
  rw [he',he]
  by_cases hs : Nat.card α = 0
  · rw [hs, Nat.cast_zero, div_zero]; exact hr
  have ha : 0 < (Nat.card α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hk : 0 < (k:ℝ) := by
    haveI : Nonempty α := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hs)).1
    exact_mod_cast Fin.pos (p.get (Classical.arbitrary α))
  rw [div_le_iff₀ ha]
  apply le_of_mul_le_mul_right _ hk
  have eq := OpAlg.port_rank_infM p M
  rw [Nat.card_fin] at eq
  rw [← Nat.cast_mul, eq, Nat.cast_mul, mul_right_comm r]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_head (K := K) h)).trans hh) ha.le

set_option maxRecDepth 4096 in
private lemma low_repr {S : NSA.Obj.{0}} {k : Hy ℕ} (p : HP S (HFin k)) (h : Hy ℕ) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (a b : Sample → ℕ)
      (pv : ∀ i, Port (α i) (Fin (a i))),
      S.token = GermKit.g j α ∧ k = germ j a ∧ h = germ j b ∧
      payload (lowRows p h) = pay j (fun i x => b i ≤ ((pv i).get x).val) := by
  classical
  let s := (support S.token).joint ((support (germEquiv ℕ k)).joint (support (germEquiv ℕ h)))
  let pα := support_le (d := S.token) (j := s) (ShelfModel.Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ k) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))
  let ph := support_le (d := germEquiv ℕ h) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))
  let α := pα.choose; have hα := pα.choose_spec
  let kv := pk.choose; have hk := pk.choose_spec
  let hv := ph.choose
  have hP : (HP S (HFin k)).token = NSA.GermKit.g s (fun r => Port (α r) (Fin (kv r))) := by
    rw [HP, obj₂, NSA.Obj.token_ofToken, HFin, NSA.Obj.token_ofToken, ← hα, ← hk]; rfl
  have hPred : (IPred S).token = NSA.GermKit.g s (fun r => α r → Prop) := by
    rw [IPred, Arr, obj₂, NSA.Obj.token_ofToken, ← hα]; rfl
  let pp := exists_pay ((tok_payload p).trans hP)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  refine ⟨rp.stage,fun i => α (rp i),fun i => kv (rp i),fun i => hv (rp i),pv,
    (hα.symm.trans (g_reidx rp _).symm),?_,?_,?_⟩
  · rw [germ_reidx]
    exact (germEquiv ℕ).injective (hk.symm.trans (FsRebuildFixed.OpExt.germEquiv_germ ..).symm)
  · rw [germ_reidx]
    exact (germEquiv ℕ).injective
      (ph.choose_spec.symm.trans (FsRebuildFixed.OpExt.germEquiv_germ ..).symm)
  · unfold lowRows
    exact payload_fromPayload ..

private lemma rank_bound_of_rep {S : NSA.Obj.{0}} [hS : HIdx S] {K : Type} [Field K]
    {j : ShelfModel.Stage} {α : Sample → Type} {fv : ∀ i, Fintype (α i)}
    {M : Op S K Gate} {mv : ∀ i, Matrix (α i) (α i) (MonoidAlgebra K Gate)}
    {r : ℝ} (ht : S.token = GermKit.g j α) (hf : payload hS.idxFin = pay j fv)
    (hm : payload M = pay j mv)
    (hh : ∀ᶠ i in base j, letI := fv i
      (((mv i).map (fun a => a.coeff 1)).rank : ℝ) / Nat.card (α i) ≤ r) : M.rank ≤ r := by
  refine (HasSt.le (OpAlg.rank_hasSt M) (HasSt.of_std r)).mpr (almostLE_of_le ?_)
  have card : hcard S = germ j (fun i => Nat.card (α i)) := by
    unfold hcard
    rw [ht]
    rfl
  rw [OpExt.rawRank_eq_pay ht hf hm, card, hnatToReal, hnatToReal,
    hyMap_germ, hyMap_germ, germ_div, ← germ_const j r]
  exact germ_le_iff.mpr hh

private lemma band_real_le {j : ShelfModel.Stage} {a b : Sample → ℕ} {r : ℝ}
    (h : hnatToReal (germ j b) ≤ std r * hnatToReal (germ j a)) :
    ∀ᶠ i in base j, (b i : ℝ) ≤ r * (a i : ℝ) := by
  unfold hnatToReal at h
  rw [hyMap_germ,hyMap_germ,← germ_const j r,germ_mul] at h
  exact germ_le_iff.mp h

set_option maxRecDepth 4096 in
private lemma mask_bound {S : NSA.Obj.{0}} [hS : HIdx S] {K : Type} [Field K]
    {j : ShelfModel.Stage} {α : Sample → Type} {a b : Sample → ℕ}
    (pv : ∀ i, Port (α i) (Fin (a i))) {q : IPred S} {r : ℝ} (hr : 0 ≤ r)
    (ht : S.token = GermKit.g j α)
    (hp : payload q = pay j (fun i x => b i ≤ ((pv i).get x).val))
    (hle : ∀ᶠ i in base j, (b i : ℝ) ≤ r * (a i : ℝ))
    {fv : ∀ i, Fintype (α i)} {dv : ∀ i, DecidableEq (α i)}
    (hf : payload hS.idxFin = pay j fv) (hd : payload hS.idxDec = pay j dv) :
    ((1 : Op S K Gate) - Op.mask q).rank ≤ r := by
  have hm := OpExt.mask_pay (K := K) (G := Gate) ht hd hp
  refine rank_bound_of_rep ht hf (OpExt.sub_pay ht (OpExt.one_pay ht hd) hm) ?_
  refine hle.mono fun i hi => ?_
  exact @finite_rank _ _ _ (α i) K _ (fv i) (dv i) (a i) (pv i) (b i) r hr hi

set_option maxRecDepth 4096 in
private lemma rank_from_samples {S : NSA.Obj.{0}} [hS : HIdx S] {K : Type} [Field K]
    {j : ShelfModel.Stage} {α : Sample → Type} {a b : Sample → ℕ}
    (pv : ∀ i, Port (α i) (Fin (a i))) {p : IPred S} {r : ℝ} (hr : 0 ≤ r)
    (ht : S.token = GermKit.g j α)
    (hm : payload p = pay j (fun i x => b i ≤ ((pv i).get x).val))
    (hk : ∀ᶠ i in base j, (b i : ℝ) ≤ r * (a i : ℝ)) :
    ((1 : Op S K Gate) - Op.mask p).rank ≤ r := by
  have hF : (FintObj S).token = GermKit.g j (fun i => Fintype (α i)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, ht]; rfl
  have hD : (DecEqObj S).token = GermKit.g j (fun i => DecidableEq (α i)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, ht]; rfl
  obtain ⟨f,fv,hf⟩ := exists_pay ((tok_payload hS.idxFin).trans hF)
  obtain ⟨z,dv,hd⟩ := exists_pay ((tok_payload hS.idxDec).trans (hD.trans (g_reidx f _).symm))
  let q := f.comp z
  have ht' := ht.trans (g_reidx q _).symm
  exact mask_bound (a := fun i => a (q i)) (b := fun i => b (q i)) (fun i => pv (q i))
    hr ht' (hm.trans (pay_reidx q _).symm) ((eventually_reidx_iff q _).mpr hk)
    (hf.symm.trans (pay_reidx z _).symm) hd.symm

lemma high_rank {S : NSA.Obj.{0}} [hS : HIdx S] {K : Type} [Field K]
    {k : Hy ℕ} (p : HP S (HFin k)) (h : Hy ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hk : hnatToReal h ≤ std r * hnatToReal k) :
    ((1 : Op S K Gate) - Op.mask (lowRows p h)).rank ≤ r := by
  obtain ⟨j,α,a,b,pv,ht,ha,hb,hm⟩ := low_repr p h
  rw [ha,hb] at hk
  exact rank_from_samples pv hr ht hm (band_real_le hk)

end Band

open ShaActivationLower.Branch Stage Stage.Obj

set_option maxRecDepth 4096 in
private lemma rank_fee (u : ParamV) (q : ℚ) :
    bigP u * ((actSlot q).width * (21 / u.L ^ 2)) ≤ scale q * u.P / u.L := by
  rw [← pP_eq_bigP, actSlot_width_eq]
  have l := largeL u (a := 3) (by norm_num)
  have hl := param_L_pos_V u
  have hp := pP_pos_V u
  have hs := scale_pos q
  field_simp
  linarith

private lemma transit_range {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {t : Stamp} {P : Board D W t} (e : P.Eye) {V U G : D.Bop}
    (v : e.Turn V) (a : e.Turn U) (b : e.Turn G) (p : IPred D.S)
    (h : ShaActivationLower.Branch.DivAt
      (scriptLift D (Op.mask p) * (V * U - G * V)) (VPlaceRep e.v.2) e.precision) :
    len (e.see V * e.see U - e.see G * e.see V).range ≤
      e.depth * len (P.vert (1 - Op.mask p)).range := by
  let L := scriptLift D (Op.mask p)
  have l : e.Valid L := valid_mask p
  have high : e.Valid (1-L) := Valid.sub Valid.one l
  let Δ := e.see V * e.see U - e.see G * e.see V
  have van : e.see L * Δ = 0 := by
    have r := Valid.mul v.valid a.valid
    have s := Valid.mul b.valid v.valid
    unfold Δ
    rw [← e.see_mul v.valid a.valid, ← e.see_mul b.valid v.valid,
      ← e.see_sub r s, ← e.see_mul l (Valid.sub r s)]
    exact e.see_eq_zero (Valid.mul l (Valid.sub r s)) h
  have sub : Δ.range ≤ (e.see (1-L)).range := by
    have eq : Δ = e.see (1-L) * Δ := by
      rw [e.see_sub Valid.one l, e.see_one, sub_mul, one_mul, van, sub_zero]
    rw [eq, ← Hom.map_top, Hom.mul_map]
    exact Hom.map_le_range ..
  exact (len_mono sub).trans (e.len_range_le high)

set_option maxRecDepth 4096 in
lemma error_rank (full : FullScene c) (v : (Day.eye c full m).Turn V)
    (a : (Day.eye c full m).Turn U) (b : (Day.eye c full m).Turn G)
    (h : Transit c w m V U G) :
    let e := Day.eye c full m
    len (e.see V * e.see U - e.see G * e.see V).range ≤ scale c.q * u.P / u.L := by
  let p := lowRows w.probe (Jets.band d.n (scale c.q))
  refine (transit_range (Day.eye c full m) v a b p (fun σ =>
    op_divAt_congr (h σ) (emb_eq m σ))).trans ?_
  have r : Op.Rat d.n ((1 : d.script.R) - Op.mask p) :=
    FsRebuildFixed.OpExt.Rat.sub OpAlg.rat_one (op_good_rat (OpAlg.good_mask _))
  change bigP u * len (c.P.vert (1 - Op.mask p)).range ≤ _
  rw [(full c.slot).rank_vert (OpAlg.pure_sub OpAlg.pure_one (OpAlg.pure_mask _)) r, c.vol]
  refine le_trans ?_ (rank_fee u c.q)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ (actSlot c.q).width by rw [actSlot_width_eq]; have := scale_pos c.q; positivity)) (bigP_pos u).le
  exact Band.high_rank _ _ (by positivity) (ShaActivationLower.Bandwidth.band_le u
    (Fits.large d.S (n := d.n)) (scale_pos _))

set_option maxRecDepth 4096 in
private lemma screen_rank_budget (u : ParamV) {r e : ℝ} (hr : 0 ≤ r) (h : e ≤ r * u.P / u.L) :
    2 * (2*C0 - (-(2*C0)-Mesh.r0))^2 * e ≤
      (Real.sqrt (r * u.P) / u.L ^ (0.03:ℝ)) ^ 2 := by
  have hp := pP_pos_V u
  have hl := param_L_pos_V u
  rw [div_pow, Real.sq_sqrt (mul_nonneg hr hp.le), ← Real.rpow_mul_natCast hl.le]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have z := ShaActivationUpper.frac_shift_bound u.base (b := 1) (a := (0.03:ℝ)*↑(2:ℕ))
    (k := 2 * (2*C0 - (-(2*C0)-Mesh.r0))^2) (mul_nonneg hr hp.le)
    (by norm_num [C0,Mesh.r0,Mesh.C0]) (by norm_num)
  rwa [Real.rpow_one] at z

set_option maxRecDepth 4096 in
lemma transit_bound (full : FullScene c) (v : (Day.eye c full m).Turn V)
    (a : (Day.eye c full m).Turn U) (b : (Day.eye c full m).Turn G)
    (h : Transit c w m V U G) {x : F (Day.eye c full m).bar.Cut}
    (hx : InCap (-(2*C0)-Mesh.r0) (2*C0) x) :
    let e := Day.eye c full m
    dist (warp (e.see G) (warp (e.see V) x)) (warp (e.see V) (warp (e.see U) x)) ≤
      c.mist := by
  let e := Day.eye c full m
  have one : Function.Bijective (e.see V * e.see U : Hom e.bar e.bar) :=
    v.bijective.comp a.bijective
  have two : Function.Bijective (e.see G * e.see V : Hom e.bar e.bar) :=
    b.bijective.comp v.bijective
  have key := ShaActivationUpper.dist_sq_warp_le_rank
    (by norm_num [C0,Mesh.r0,Mesh.C0]) hx one two
  rw [ShaActivationUpper.warp_mul v.bijective a.bijective,
    ShaActivationUpper.warp_mul b.bijective v.bijective, dist_comm] at key
  exact le_of_sq_le_sq (key.trans (screen_rank_budget u (scale_pos _).le
    (error_rank full v a b h))) (div_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (param_L_pos_V u).le _))

namespace Projection

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {st : Stamp}
variable {P : Board D W st} (e : P.Eye)
variable (b : NSA.Arr D.S (HFin (std N)))
open Classical

lemma complement (I : Set (Fin N)) : 1 - projection b I =
    ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), unitBlock b i := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm, projection]
  have e : (∑ i : Fin N, unitBlock (D := D) b i) = 1 := by
    funext σ
    rw [Finset.sum_apply]
    exact FsRebuildFixed.OpExtras.sum_opBlockExact b
  rw [← e]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) (unitBlock b)).symm

lemma trace_selected (I : Set (Fin N)) :
    e.trace ((P.toBAction.blocks b).mask I) = (e.see (projection b I)).range := by
  rw [range_eq]
  exact (e.range_projector (valid e b _) (idem b _)).symm

lemma move_selected {T : D.Bop} (v : e.Valid T) (I J : Set (Fin N))
    (h : ∀ i ∉ J, ∀ j ∈ I, ShaActivationLower.Branch.DivAt
      (unitBlock b i * (T * unitBlock b j)) (VPlaceRep e.v.2) e.precision) :
    (e.see T).map (e.trace ((P.toBAction.blocks b).mask I)) ≤
      e.trace ((P.toBAction.blocks b).mask J) := by
  have l := valid e b I
  have r := valid e b J
  have eq : e.see (T * projection b I) = e.see (projection b J * (T * projection b I)) := by
    apply e.see_congr (Valid.mul v l) (Valid.mul r (Valid.mul v l))
    rw [← one_sub_mul, complement, projection, Finset.sum_mul]
    refine DivAt.sum _ fun i hi => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact DivAt.sum _ fun j hj => h i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2
  rw [trace_selected, trace_selected, ← Hom.map_top, ← Hom.mul_map, ← e.see_mul v l, eq,
    e.see_mul r (Valid.mul v l), Hom.mul_map]
  exact Hom.map_le_range ..
end Projection

open ShaOpsSweetspotV2 (opBlockExact)
open ShaWearFixed.Buckets

set_option maxRecDepth 4096 in
lemma narrow_block (full : FullScene c) (fine : u.P ^ (100*Param.A) ≤ (N:ℝ))
    (p : ∀ σ, TranslateV w (d.script.emb m σ) (V σ)) {i j : Fin N}
    (lt : Mesh.tilt N i + 1 / u.L < Mesh.tilt N j) :
    let e := Day.eye c full m
    ShaActivationLower.Branch.DivAt
      (Projection.unitBlock (c.label w N) i * (V * Projection.unitBlock (c.label w N) j))
        (VPlaceRep e.v.2) e.precision := by
  intro e σ
  obtain ⟨Q,_,_,dQ,k⟩ := (p σ).narrow
  have off : opBlockExact (c.label w N) i * (Q * opBlockExact (c.label w N) j) = 0 := by
    refine ProbeBlocks.off_band w.probe Q i j
      (ShaActivationLower.Bandwidth.band_le u (Fits.large d.S (n := d.n)) (scale_pos c.q))
      k ?_
    intro n x y h a b
    have he := Mesh.band_tilt u fine x y h
    rw [a,b] at he
    exact lt.not_ge he
  have t := FsRebuildFixed.OpExtras.DivAt.mul_left
    (FsRebuildFixed.OpExtras.DivAt.mul_right (op_divAt_congr dQ (emb_eq m σ))
      ((Projection.valid_unit e (c.label w N) j).integral σ))
    ((Projection.valid_unit e (c.label w N) i).integral σ)
  change Op.DivAt d.n _ _ (opBlockExact (c.label w N) i *
    ((V σ - Q) * opBlockExact (c.label w N) j)) at t
  rw [sub_mul, mul_sub, off, sub_zero] at t
  exact t

set_option maxRecDepth 4096 in
lemma motion_le (full : FullScene c) (fine : u.P ^ (100*Param.A) ≤ (N:ℝ))
    (p : ∀ σ, TranslateV w (d.script.emb m σ) (V σ)) :
    let e := Day.eye c full m
    warp (e.see V) (e.iris (c.offset w N)) ≤ AR.shift (e.iris (c.offset w N)) (1/u.L) := by
  intro e
  have tr := translation_turn full p
  refine le_iff_cut.mpr fun t => ?_
  rw [cut_shift, cut_warp_of_bijective _ _ tr.bijective, e.cut_iris, e.cut_iris,
    cut_offset, cut_offset]
  refine Projection.move_selected e (c.label w N) tr.valid _ _ ?_
  intro i hi j hj
  apply narrow_block full fine p
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mp (not_le.mp hi)) hj

lemma len_warp {C : Stage} [C.Full] {B : C.Obj} (f : Stage.Obj.Hom B B) (x : F B.Cut) :
    len (warp f x) = len x :=
  (grade_len_push (X := F B.Cut) (Y := F B.Cut) (riso_embed (warpIso f)).toGrade x).trans
    (one_mul _)

private lemma small_motion {C : Stage} [C.Full] {B : C.Obj} (f : Stage.Obj.Hom B B)
    (x : F B.Cut) (cap : InCap (-Mesh.r0) 0 x) {δ : ℝ} (pos : 0 ≤ δ)
    (le : warp f x ≤ AR.shift x δ) :
    dist (warp f x) x ^ 2 ≤ Mesh.r0 * (2 * (rate (F B.Cut) * δ)) := by
  have cap' : InCap (-Mesh.r0) 0 (warp f x) := ShaActivationUpper.cap_warp f cap
  have g := gap_mono_left le x
  rw [gap_eq (AR.shift x δ), inf_eq_right.mpr (le_shift x pos), len_shift] at g
  have rev := gap_sub_rev (warp f x) x
  rw [len_warp] at rev
  refine (dist_sq_cap cap' cap).trans ?_
  rw [zero_sub, neg_neg, d1_eq]
  exact mul_le_mul_of_nonneg_left (by linarith only [g,rev])
    (show 0 ≤ Mesh.r0 by norm_num [Mesh.r0,Mesh.C0])

set_option maxRecDepth 4096 in
private lemma offset_budget (u : ParamV) (q : ℚ) :
    Mesh.r0 * (2 * (u.P * (actSlot q).width * (1 / u.L))) ≤
      (Real.sqrt (scale q * u.P) / u.L ^ (0.03:ℝ)) ^ 2 := by
  have hp := pP_pos_V u
  have hl := param_L_pos_V u
  have hs := scale_pos q
  rw [actSlot_width_eq, div_pow, Real.sq_sqrt (mul_nonneg hs.le hp.le),
    ← Real.rpow_mul_natCast hl.le]
  have z := ShaActivationUpper.frac_shift_bound u.base (b := 1) (a := (0.03:ℝ)*↑(2:ℕ))
    (k := Mesh.r0 * 2 * 0.1) (mul_nonneg hs.le hp.le)
    (by norm_num [Mesh.r0,Mesh.C0]) (by norm_num)
  rw [Real.rpow_one] at z
  exact le_trans (le_of_eq (by ring)) z

set_option maxRecDepth 4096 in
lemma motion_offset (full : FullScene c) (fine : u.P ^ (100*Param.A) ≤ (N:ℝ))
    (p : ∀ σ, TranslateV w (d.script.emb m σ) (V σ)) :
    let e := Day.eye c full m
    dist (warp (e.see V) (e.iris (c.offset w N))) (e.iris (c.offset w N)) ≤ c.mist := by
  intro e
  have cap : InCap (-Mesh.r0) 0 (e.iris (c.offset w N)) :=
    Cross.Run.push_cap (grade_toPush e.grade) (c.cap_offset w N)
  have hrate : rate (F e.bar.Cut) = u.P * (actSlot c.q).width := by
    rw [rate_F']
    exact c.day_rate m
  have k := small_motion (e.see V) _ cap (one_div_nonneg.mpr (param_L_pos_V u).le)
    (motion_le full fine p)
  rw [hrate] at k
  exact le_of_sq_le_sq (k.trans (offset_budget u _))
    (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (param_L_pos_V u).le _))

set_option maxRecDepth 4096 in
lemma translation_motion (full : FullScene c) (fine : u.P ^ (100*Param.A) ≤ (N:ℝ))
    (p : ∀ σ, TranslateV w (d.script.emb m σ) (V σ))
    {x : c.Flag} (hx : ∀ t, c.Fresh w (cut x t)) :
    let e := Day.eye c full m
    dist (warp (e.see V) (e.iris (cadd x (c.offset w N))))
      (e.iris (cadd x (c.offset w N))) ≤ c.mist := by
  intro e
  have turn := translation_turn full p
  have fix : warp (e.see V) (e.iris x) = e.iris x := by
    refine warp_eq _ _ fun t => ?_
    rw [e.cut_iris]
    exact e.map_trace_le turn.valid (hx t turn.valid.rat
      (fun σ => (p σ).plain.pure) (fun σ => (p σ).plain.onPort))
  have add : e.iris (cadd x (c.offset w N)) = cadd (e.iris x) (e.iris (c.offset w N)) := by
    rw [offset_eq]
    exact Projection.iris_block e _ (stable_of_fresh hx) _
  rw [add, warp_cadd, fix]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  exact motion_offset full fine p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma splice (full : FullScene c) (fine : u.P ^ (100*Param.A) ≤ (N:ℝ))
    (h : c.Primer w J N Y Z) (sp : Splice c w J s m T X) :
    dist (c.screen m (c.printFlag N T Z)) (c.screen m (c.printFlag N X Z)) ≤ 5 * c.mist := by
  obtain ⟨V,U,G,v,p,q,transit⟩ := sp
  have fa := p.start.fresh full h.fresh_work
  have fb := q.start.fresh full h.fresh_work
  let e := Day.eye c full m
  let a := e.iris (cadd (c.printFlag N T Z) (c.offset w N))
  let b := e.iris (cadd (c.printFlag N X Z) (c.offset w N))
  let ω := e.iris (c.load w N Z)
  have ca : InCap (-(2*C0)-Mesh.r0) (2*C0) a := by
    apply Cross.Run.push_cap (X := c.Flag) (Y := F e.bar.Cut) (grade_toPush e.grade)
    rw [← p.start.unwarp_load N]
    exact unwarp_cap _ h.cap_load
  have h1 : dist (warp (e.see U) a) ω ≤ c.mist := leg full h p
  have h2 : dist (warp (e.see G) b) ω ≤ c.mist := leg full h q
  have h3 : dist (warp (e.see V) ω) ω ≤ c.mist := translation_motion full fine v h.fresh_work
  have h4 : dist (warp (e.see V) a) a ≤ c.mist := translation_motion full fine v fa
  have reach : dist (warp (e.see G) (warp (e.see V) a)) ω ≤ 3 * c.mist := by
    refine (dist_triangle _ (warp (e.see V) ω) _).trans ?_
    have z : c.mist + c.mist + c.mist = 3 * c.mist := by ring
    refine le_trans ?_ z.le
    refine add_le_add ((dist_triangle _ (warp (e.see V) (warp (e.see U) a)) _).trans ?_) h3
    rw [dist_warp (e.see V)]
    exact add_le_add (transit_bound full (translation_turn full v) (p.turn full) (q.turn full)
      transit ca) h1
  have near : dist (warp (e.see V) a) b ≤ 3 * c.mist + c.mist := by
    rw [← dist_warp (e.see G)]
    exact (dist_triangle_right _ _ _).trans (add_le_add reach h2)
  have final : dist a b ≤ 5 * c.mist :=
    (dist_triangle_left a b (warp (e.see V) a)).trans
      ((add_le_add h4 near).trans_eq (by ring))
  exact (cancel (m := m) (N := N) full fa fb).ge.trans final

end MotionV

/-- The branch construction and charged comparison discharge every switch. -/
theorem motionEstimate_uncond (kit : Jets.MatrixKitV d) : MotionEstimate kit := by
  intro c full _ Y Z h s T spec
  exact MotionV.shift h spec fun _ _ sp =>
    MotionV.splice full (vouchers d c.q).mesh_large h sp

end Conjectures.Bsd.ShaAvActivationPrimer

/-! ## Weighting the fibers of a finite set of primes -/

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open ShaAvActivationPrimer ShaAvActivationPrimer.Interest
open Classical
open scoped BigOperators
local instance patchNF10 {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance patchGal10 {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal

def placePatch (D : Script) (I : Finset Nat.Primes) :
    Finset (ShaAvImpossibleV1.FinPlace D.K) := I.sigma (fun _ => Finset.univ)

lemma placePatch_adequate (D : Script) {p : ShaAvImpossibleV1.FinPlace D.K → Prop}
    (h : ∀ᶠ v in cofinite, p v) :
    ∃ I : Finset Nat.Primes, ∀ v ∉ placePatch D I, p v := by
  refine ⟨(mem_cofinite.mp h).toFinset.image Sigma.fst, ?_⟩
  intro v
  contrapose!
  intro hv
  exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ((mem_cofinite.mp h).mem_toFinset.mpr hv),
    Finset.mem_univ _⟩

lemma sum_weighted_fibers {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (f : VPlace K p → ℝ) :
    ∑ v, VPlaceWeight v * f v =
      (∑ w : FinEmb K p, f (VPlace.mk w)) / (Fintype.card (FinEmb K p) : ℝ) := by
  rw [← Fintype.sum_fiberwise VPlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : ∀ w : {w : FinEmb K p // VPlace.mk w = v}, f (VPlace.mk w.val) = f v :=
    fun w => congrArg f w.prop
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, VPlaceWeight,
    Nat.card_eq_fintype_card]
  ring

lemma placePatch_sum (D : Script) (I : Finset Nat.Primes)
    (e : ShaAvImpossibleV1.FinPlace D.K → ℝ) :
    ∑ v ∈ placePatch D I, scriptWt D v * e v =
    ∑ q ∈ I, (∑ w : FinEmb D.K q, e ⟨q, VPlace.mk w⟩) /
        (Fintype.card (FinEmb D.K q) : ℝ) := by
  rw [placePatch,Finset.sum_sigma]
  exact Finset.sum_congr rfl fun q _ => sum_weighted_fibers (K := D.K) (p := q)
    (fun v => e ⟨q,v⟩)

set_option maxRecDepth 4000 in
lemma placePatch_le {u : ParamV} {D : ActDataV u} {M : Type} (q : ℚ)
    (S : SwitchV D.arena M) (I : Finset Nat.Primes)
    (e : ShaAvImpossibleV1.FinPlace D.K → ℝ)
    (h : ∀ p, ∀ w : FinEmb D.K p, e ⟨p, VPlace.mk w⟩ ≤ interestV q S ⟨p,w⟩) :
    ∑ v ∈ placePatch D.script I, scriptWt D.script v * e v ≤ scale q * u.L ^ 3 := by
  rw [placePatch_sum]
  have k := interest_sumV (D := D) q S I
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ] at k
  exact le_trans (Finset.sum_le_sum (fun p _ => div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun w _ => h p w)) (by positivity))) k

end Conjectures.Bsd.ShaAccessExact.SceneVExact
