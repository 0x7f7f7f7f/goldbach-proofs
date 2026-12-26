import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Conjectures.Bsd.ClosureShaActivationLeakage
import Conjectures.Bsd.ClosureShaAvSfFixV1
import Conjectures.Bsd.ClosureShaAvSfRestV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Opening
import Conjectures.Bsd.ClosureShaMarkerReplicaTally
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C05CrossProofAndAccessExact
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) OpenAI. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Activation.
Account Bandwidth Budget Duty Filler Fresh Interest Ledge Perturb Replica Route Safe Scene Screen
The fixed scene and grid use the local ShaAccessExact A04 derivation.
The gauge and bucket proofs use the ShaWearFixed and ShaInitialWear ports.
-/

noncomputable section
namespace Conjectures.Bsd.ShaActivationLower
open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
  (cut_ext' push_cut gateAct_cut' exists_maxFlat_pair' Simple
   grade_toPush embed_toPush riso_embed embed_dist_push_sq embed_pair_push
   antitone_cut' tail_displ')
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

local instance actDataNF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

open ShaWearFixed ShaWearFixed.Buckets
open ShaAvArenaV2.NSA

structure Account {u : ParamV} (d : ActDataV u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee q : IsFee (bill q)
  congr {q f f'} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C f} :
    1e30 * C ≤ u.L → GaugeOpening C d.script f → ∀ q, bill q f ≤ 1
def C0 : ℝ := 1e20
lemma pX_eq_two_pow (u : Param) : u.X = (2 : ℝ) ^ u.t := by
  simp [Param.X, Param.r, Param.pow2Aux]

lemma pOne_lt_X (u : Param) : 1 < u.X := by
  rw [pX_eq_two_pow]
  have ht : 0 < u.t := by
    by_contra h
    have ht0 : u.t = 0 := Nat.eq_zero_of_not_pos h
    have := u.t_big; simp [ht0] at this
    linarith [Real.exp_pos (1e100 : ℝ)]
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) ht.ne'

lemma pX_pos (u : Param) : 0 < u.X := zero_lt_one.trans (pOne_lt_X u)

lemma ph_eq (u : Param) : u.h = (u.t : ℝ) * Real.log 2 := by
  rw [Param.h, pX_eq_two_pow, Real.log_pow]

lemma ph_pos (u : Param) : 0 < u.h := Real.log_pos (pOne_lt_X u)

lemma pExp_le_L (u : Param) : Real.exp 1e100 ≤ u.L := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  rw [Param.L, ph_eq]
  nlinarith [u.t_big, Real.exp_pos (1e100 : ℝ)]

lemma pL_pos (u : Param) : 0 < u.L := (Real.exp_pos _).trans_le (pExp_le_L u)

lemma pL_pos_V (u : ParamV) : 0 < u.L := pL_pos u.base

lemma pX_pos_V (u : ParamV) : 0 < u.X := pX_pos u.base

/-- Non-recursive alias equal to `u.P` (avoids `maxRecDepth` on `ParamV.P`). -/
def bigP (u : ParamV) : ℝ := u.X ^ (100 * (1 + (u.dim : ℝ)))

lemma pP_eq_bigP (u : ParamV) : u.P = bigP u := by
  have heq : u.P = u.X ^ (100 * (1 + u.dim)) := by
    unfold ParamV.P Param.P ParamV.big ParamV.X ParamV.t
    rw [pX_eq_two_pow, pX_eq_two_pow, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [heq, bigP, ← Real.rpow_natCast]
  push_cast; rfl

lemma bigP_pos (u : ParamV) : 0 < bigP u :=
  Real.rpow_pos_of_pos (pX_pos_V u) _

lemma pP_pos_V (u : ParamV) : 0 < u.P := by
  rw [pP_eq_bigP]; exact bigP_pos u

lemma pConst_le_L (u : Param) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.L := by
  have h1 : 1 + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  linarith [pExp_le_L u]

lemma pConst_le_X (u : Param) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.X := by
  have h1 : (u.t : ℝ) * Real.log 2 ≤ u.X := by
    rw [← ph_eq, Param.h]
    linarith [Real.log_le_sub_one_of_pos (pX_pos u)]
  have h2 : (1 : ℝ) + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  nlinarith [u.t_big]

lemma pConst_le_X_V (u : ParamV) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.X := pConst_le_X u.base hc

lemma pL_le_X (u : Param) : u.L ≤ 100 * u.X := by
  rw [Param.L, Param.h]
  linarith [Real.log_le_sub_one_of_pos (pX_pos u)]

lemma actSlot_width_eq (q : ℚ) : (actSlot q).width = scale q * 0.1 := by
  change scale q * Real.log (scale q * Real.exp 0.1 / scale q) = scale q * 0.1
  rw [mul_div_cancel_left₀ _ (scale_pos q).ne', Real.log_exp]

lemma actSlot_nu_le (q : ℚ) : (actSlot q).nu ≤ 0.1 := by
  have hs : 0 < scale q := scale_pos q
  have hnu : (actSlot q).nu = 1 - Real.exp (-0.1) := by
    change scale q * ((scale q)⁻¹ - (scale q * Real.exp 0.1)⁻¹) = 1 - Real.exp (-0.1)
    rw [Real.exp_neg]
    field_simp [hs.ne']
  have hsub : -0.1 + 1 ≤ Real.exp (-0.1 : ℝ) := Real.add_one_le_exp (-0.1 : ℝ)
  linarith

lemma actSlot_mem_target (q : ℚ) : actSlot q ∈ targetMenu := by
  have h1 : actSlot q = thinSlot q 1 one_pos := by
    cases h : actSlot q with
    | mk toBand t t_pos b_le =>
      have ht : scale q = t := by
        have := congrArg Stamp.t h
        simpa [actSlot] using this
      simp [thinSlot, h, ht]
  rw [h1]
  have hmem : thinSlot q 1 one_pos ∈ Set.range (fun p : ℚ × {f : ℚ // 0 < f} =>
      thinSlot p.1 p.2 p.2.prop) := ⟨(q, ⟨1, one_pos⟩), rfl⟩
  exact Menu.subset_generated _ hmem

def r0 : ℝ := 64 * C0

theorem C0_pos : 0 < C0 := by unfold C0; norm_num
theorem r0_pos : 0 < r0 := by unfold r0 C0; norm_num
def tilt (N : ℕ) (i : Fin N) : ℝ :=
  -(r0 * (i.val : ℝ) / (N : ℝ))
theorem tilt_nonpos {N : ℕ} (i : Fin N) : tilt N i ≤ 0 := by
  rw [tilt, neg_nonpos]
  unfold r0 C0
  positivity

theorem tilt_large {N : ℕ} (i : Fin N) : -r0 < tilt N i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  rw [tilt, neg_lt_neg_iff, div_lt_iff₀ hN]
  have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
  nlinarith [r0_pos]

theorem tilt_strictAnti {N : ℕ} : StrictAnti (tilt N) := by
  intro i j h
  unfold tilt
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  have hr : 0 < r0 := r0_pos
  have : r0 * (i.val : ℝ) / (N : ℝ) < r0 * (j.val : ℝ) / (N : ℝ) := by
    apply div_lt_div_of_pos_right _ hN
    exact mul_lt_mul_of_pos_left hij hr
  linarith

section BucketsStd

variable {N : ℕ} [NeZero N] {k : ℕ}

theorem bucketStd_mono : Monotone (bucketStd N k) := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_right N h)

theorem bucketStd_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    (bucketStd N k j).val * k ≤ j.val * N ∧
      j.val * N < ((bucketStd N k j).val + 1) * k := by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  rw [← Nat.div_lt_iff_lt_mul (Fin.pos j)]
  exact Nat.lt_succ_self _

theorem bucketStd_tilt_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    -(r0 * (j.val : ℝ) / (k : ℝ)) ≤ tilt N (bucketStd N k j) ∧
      tilt N (bucketStd N k j) ≤ -(r0 * (j.val : ℝ) / (k : ℝ)) + r0 / (N : ℝ) := by
  generalize hi : bucketStd N k j = i
  have h := bucketStd_bounds N j
  rw [hi] at h
  have h₁ : (i.val : ℝ) * k ≤ (j.val : ℝ) * N := by exact_mod_cast h.1
  have h₂ : (j.val : ℝ) * N < ((i.val : ℝ) + 1) * k := by exact_mod_cast h.2
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hk : (0 : ℝ) < k := by exact_mod_cast Fin.pos j
  have hr : 0 < r0 := r0_pos
  unfold tilt
  constructor
  · rw [neg_le_neg_iff, div_le_div_iff₀ hN hk]
    nlinarith
  · have h3 : ((i.val : ℝ) + 1) / (N : ℝ) > (j.val : ℝ) / (k : ℝ) := by
      rw [gt_iff_lt, div_lt_div_iff₀ hk hN]
      nlinarith
    have h4 : r0 * (j.val : ℝ) / (k : ℝ) < r0 * (i.val : ℝ) / (N : ℝ) + r0 / (N : ℝ) := by
      have := mul_lt_mul_of_pos_left h3 hr
      have eq1 : r0 * (((i.val : ℝ) + 1) / (N : ℝ)) =
          r0 * (i.val : ℝ) / (N : ℝ) + r0 / (N : ℝ) := by ring
      have eq2 : r0 * ((j.val : ℝ) / (k : ℝ)) = r0 * (j.val : ℝ) / (k : ℝ) := by ring
      linarith
    linarith

end BucketsStd

namespace Bandwidth
open ShaAvArenaV2.Jets

theorem band_le (u : ParamV) {n : Hy ℕ} {s : ℝ}
    (hn : Growth.Much (2 : Hy ℝ) 1 (hnatToReal n)) (hs : 0 < s) :
    hnatToReal (band n s) ≤ std (21 / u.L ^ 2) * hnatToReal (pK u n s) := by
  have h := FsRebuildFixed.OpExt.std_le_of_much_one hn (1 / s)
  obtain ⟨j, m, rfl⟩ := hy_single_germ n
  unfold hnatToReal at h
  rw [← germ_const j (1 / s), hyMap_germ] at h
  have he := (hyPred₂_iff (· ≤ ·)).mp h
  unfold band hnceil pK dyLen hnatToReal
  rw [hyMap_germ, hyMap_germ, hyMap_germ, ← germ_const j (20 * s),
    ← germ_const j (21 / u.L ^ 2)]
  change hyPred₂ (· ≤ ·) (hyMap _ (hyMap _ (hyMap₂ (· * ·) _ _))) (hyMap₂ (· * ·) _ _)
  rw [hyMap₂_germ, hyMap₂_germ, hyMap_germ, hyMap_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr (he.mono fun i hi => ?_)
  have hm := (div_le_iff₀ hs).mp hi
  have hl := pL_pos_V u
  calc
    _ ≤ 20 * s * (m i : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 21 * s * m i := by linarith
    _ = (21 / u.L ^ 2) * ((m i : ℝ) * (s * u.L ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (upDySpec _).property.2.1 (by positivity)

theorem count_high {k h : ℕ} : Nat.card {x : Fin k // x.val < h} ≤ h := by
  simpa using Nat.card_le_card_of_injective
    (fun x : {x : Fin k // x.val < h} => (⟨x.val.val, x.property⟩ : Fin h))
    (fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val h) e)))

theorem bucket_bound (N : ℕ) [NeZero N] {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr := r0_pos
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

end Bandwidth

section
variable {B : Type*}

namespace FeeLaws
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using const_mul hf hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using mul_const hf (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hh i (Finset.mem_insert_self ..))
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end FeeLaws

end

theorem thinSlot_thin (q : ℚ) {f : ℚ} (hf : 0 < f) (h : f ≤ 1) :
    (thinSlot q f hf).Thin (actSlot q) :=
  ⟨rfl, mul_le_of_le_one_right (scale_pos q).le (by exact_mod_cast h)⟩

theorem thinSlot_mem (q f : ℚ) (hf : 0 < f) : thinSlot q f hf ∈ targetMenu := by
  apply Menu.subset_generated
  exact ⟨(q, ⟨f, hf⟩), rfl⟩

theorem actSlot_mem (q : ℚ) : actSlot q ∈ targetMenu := actSlot_mem_target q

theorem ordinary_valid {D : Script} (q : ℚ) :
    (Fee.ordinary (D := D) (actSlot q)).Valid targetMenu where
  mem := actSlot_mem q
  thinner h := by cases h
namespace Budget

variable (u : ParamV)

structure Plan (D : Script) (q : ℚ) where
  g : ShaAvArenaV2.Gauge D
  inverse : D.Bop
  ok : ShaInitialV2.W5.GaugeExt.OK g inverse
  lo : hnatToReal D.n * std (scale q * u.L ^ 2) ≤ hnatToReal g.J
  hi : hnatToReal g.J ≤ hnatToReal D.n * std (2 * (scale q * u.L ^ 2))
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ g.J
  fine : u.P ^ (100 * Param.A) ≤ (N : ℝ) * slack D

instance planNeZero {u : ParamV} {D : Script} {q : ℚ} (p : Plan u D q) : NeZero p.N := p.pos

def mark (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min N ⌈N * u.L * x⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩

def request (N : ℕ) (x : ℝ) (i : Fin N) : Fin (N+1) :=
  mark u N (x - tilt N i)

variable {u} {D : Script}

def thinner (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1)) : Option Stamp :=
  if h : 0 < i.val then
    some (thinSlot q (i.val / (N : ℚ)) (by have := NeZero.pos N; positivity))
  else none

lemma thinner_spec (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1))
    (s : Stamp) (hs : thinner q N i = some s) :
    s ∈ targetMenu ∧ s.Thin (actSlot q) := by
  unfold thinner at hs
  split at hs
  · cases hs
    refine ⟨thinSlot_mem .., thinSlot_thin _ _ ?_⟩
    have := NeZero.pos N
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  · cases hs

abbrev band : Set ℝ := Set.Ioc (-(4*C0)) (2*C0)

namespace Plan
variable {q : ℚ} (p : Plan u D q)

def ofRequests (r : Fin p.N → Fin (p.N+1)) : GaugeRamp D p.g where
  slot := actSlot q
  N := p.N
  pos := p.pos
  thinner i := thinner q p.N (r i)
  thin _ _ he := (thinner_spec _ _ _ _ he).2

def ramp (x : ℝ) : GaugeRamp D p.g :=
  p.ofRequests (request u p.N x)

def fee (x : ℝ) : Fee D := Ramp.fee (p.ramp x) p.ok

lemma valid (x : ℝ) : (p.fee x).Valid targetMenu where
  mem := actSlot_mem _
  thinner hp := by
    cases hp
    exact fun _ _ he ↦ thinner_spec _ _ _ _ he

def ticket (f : Fee D → ℝ) : ℝ :=
  ∫ x in band, f (p.fee x)

def bill (f : Fee D → ℝ) : ℝ :=
  (f (.ordinary (actSlot q)) + p.ticket f) / (scale q * u.L ^ 3)

lemma bill_congr {f f' : Fee D → ℝ} (h : ∀ b, b.Valid targetMenu → f b = f' b) :
    p.bill f = p.bill f' := by
  unfold bill ticket
  rw [h _ (ordinary_valid _)]
  simp_rw [h _ (p.valid _)]

end Plan

lemma monotone_mark (u : ParamV) (N : ℕ) : Monotone (mark u N) := by
  intro x y h
  exact min_le_min le_rfl (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left h (by have := pL_pos_V u; positivity)))

lemma measurable_request (u : ParamV) (N : ℕ) :
    Measurable (request u N) := by
  apply Measurable.of_eval
  intro i
  exact (monotone_mark u N).measurable.comp (measurable_id'.sub_const _)

lemma integrable_request (u : ParamV) (N : ℕ) (f : (Fin N → Fin (N+1)) → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (fun x ↦ f (request u N x)) μ := by
  have h : Integrable f (μ.map (request u N)) := .of_finite
  exact (integrable_map_measure h.1 (measurable_request ..).aemeasurable).mp h

namespace Plan
variable {q : ℚ} (p : Plan u D q)

lemma integrable (f : Fee D → ℝ) : IntegrableOn (fun x ↦ f (p.fee x)) band volume :=
  integrable_request _ _ (fun r ↦ f (Ramp.fee (p.ofRequests r) p.ok))

lemma ticket_isFee : IsFee p.ticket := by
  let μ := (volume.restrict band).map (request u p.N)
  have e : p.ticket = fun f ↦ ∑ r, μ.real {r} * f (Ramp.fee (p.ofRequests r) p.ok) := by
    ext f
    have h : Integrable (fun r ↦ f (Ramp.fee (p.ofRequests r) p.ok)) μ := .of_finite
    exact (integral_map (measurable_request ..).aemeasurable h.1).symm.trans (integral_fintype h)
  rw [e]
  exact FeeLaws.sum (fun _ _ ↦ FeeLaws.const_mul (FeeLaws.proj _) measureReal_nonneg)

lemma bill_isFee : IsFee p.bill :=
  FeeLaws.div_const (FeeLaws.add (FeeLaws.proj _) p.ticket_isFee)
    (mul_nonneg (scale_pos _).le (pow_nonneg (pL_pos_V u).le _))
lemma pieces_le {f : Fee D → ℝ} (hf : 0 ≤ f) (h : p.bill f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 ∧ p.ticket f ≤ scale q * u.L ^ 4 := by
  have h₁ : 0 ≤ f (.ordinary (actSlot q)) := hf _
  have h₂ : 0 ≤ p.ticket f := FeeLaws.nonneg p.ticket_isFee hf
  rw [bill, div_le_iff₀ (mul_pos (scale_pos q) (pow_pos (pL_pos_V u) 3))] at h
  have h' : 21 * (scale q * u.L ^ 3) ≤ scale q * u.L ^ 4 := by
    rw [pow_succ _ 3, ← mul_assoc (scale q) (u.L ^ 3), mul_comm 21]
    exact mul_le_mul_of_nonneg_left (pConst_le_L u.base (by norm_num : (21 : ℝ) ≤ 1e90))
      (mul_nonneg (scale_pos _).le (pow_nonneg (pL_pos_V u).le _))
  constructor <;> linarith

end Plan
end Budget

namespace Duty
open PriceFixed

lemma pair_gap [FlagTheory.{1}] {Y : Type 1} [Flags Y] {g : Levels} {x : Y}
    (h : SupportsExact g x) (k : g.hi = 0) (a : AR.Obj Y) :
    -pair x (ind a) = ∑ i, g.jump i * gap a (cut x (g.val i.succ)) := by
  have hs : g.Supports' x := h
  rw [hs.pair_ind_eq]
  simp only [gap_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g.sum_jump, k, inf_comm a]
  ring

lemma dose_gap [TapeTheoryFull] [FlagTheory.{1}] {D : Script} {S : FoldedSqFull D}
    {p : Nat.Primes} (R : Dose S p) (s : S.menu) (v : VPlace D.K p) (X : (S.slot s).obj.Cut) :
    -pair (pushF (realize S s) (R.Q v)) (indic X) =
      ∑ i, R.g.jump i * gap X (realize S s (cut (R.Q v) (R.g.val i.succ))) := by
  have hs : R.g.Supports' (R.Q v) := R.supports v
  have hp := embed_toPush (embed_realize S s)
  unfold pushF indic
  rw [pair_gap (Y := F (S.slot s).obj.Cut) (Levels.Supports'.push hs hp) R.hi]
  exact Finset.sum_congr rfl fun i _ => by rw [push_cut hp]
end Duty

namespace Filler
open ShaAvArenaV2.Jets FsRebuildFixed.OpExt
local instance actIdx {u : ParamV} (D : ActDataV u) : HIdx D.S := D.idx
local instance actRing {u : ParamV} (D : ActDataV u) : Ring D.script.R :=
  inferInstanceAs (Ring (Op D.S D.K Gate))
variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

private theorem diag {x y : D.S} {g : Hy Gate}
    (h : Op.coeff (1 : D.script.R) x y g ≠ 0) : x = y := by
  classical
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

theorem tri_one : TriV W 1 := by
  intro x y g h
  rw [diag (D := D) h]

theorem total_one : TotalV W 1 := by
  intro x y g h
  rw [diag (D := D) h]

theorem overflow_zero : OverflowV W 0 := by
  intro x y g h
  exact (h (coeff_zero ..)).elim

end Filler

namespace FreshPorts
open ShaAvArenaV2.Jets Pas
variable {D : Script} {A : NSA.Obj.{0}} {p : HP D.S A}
  {C : Stage} {V : C.Obj} {P : BAction D V} {X Y : V.Cut}

abbrev On (p : HP D.S A) (T : D.Bop) : Prop :=
  ∀ σ, OnPort p (T σ)

def Fresh (P : BAction D V) (p : HP D.S A) (X : V.Cut) : Prop :=
  ∀ ⦃T : D.Bop⦄, scriptBopRat D T → (∀ σ, Op.Pure (T σ)) → On p T → (P.act T).Stable X

namespace Fresh

lemma top : Fresh P p ⊤ := fun _ _ _ _ => Stage.Obj.Hom.Stable.top
lemma bot : Fresh P p ⊥ := fun _ _ _ _ => Stage.Obj.Hom.Stable.bot

lemma inf (h : Fresh P p X) (k : Fresh P p Y) : Fresh P p (X ⊓ Y) :=
  fun _ a b c => (h a b c).inf (k a b c)

lemma sup (h : Fresh P p X) (k : Fresh P p Y) : Fresh P p (X ⊔ Y) :=
  fun _ a b c => (h a b c).sup (k a b c)

lemma vert (h : Fresh P p X) {T : D.R} (ht : Op.Rat D.n T) (hp : Op.Pure T)
    (ho : OnPort p T) : (P.vert T).Stable X :=
  h (T := scriptLift D T) (fun _ => ht) (fun _ => hp) (fun _ => ho)

end Fresh

lemma basis_fresh [C.Full] (P : BAction D V) (p : HP D.S A) :
    PriceFixed.IsBasisLattice {X | Fresh P p X} where
  top_mem := Fresh.top
  bot_mem := Fresh.bot
  infClosed := fun _ _ h k => Fresh.inf h k
  supClosed := fun _ _ h k => Fresh.sup h k

end FreshPorts

namespace Interest
open Classical
abbrev patch (D : Script) (I : Finset Nat.Primes) : Finset (ShaAvCoarseV1.FinPlace D.K) :=
  I.sigma (fun _ => Finset.univ)

def wt (D : Script) (v : ShaAvCoarseV1.FinPlace D.K) : ℝ :=
  (Fintype.card (FinEmb D.K v.1) : ℝ)⁻¹

lemma patch_sum (D : Script) (I : Finset Nat.Primes) (f : ShaAvCoarseV1.FinPlace D.K → ℝ) :
    ∑ v ∈ patch D I, wt D v * f v = ∑ q ∈ I, 𝔼 v : FinEmb D.K q, f ⟨q,v⟩ := by
  unfold patch wt
  rw [Finset.sum_sigma]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum]

lemma patch_adequate (D : Script) {p : ShaAvCoarseV1.FinPlace D.K → Prop}
    (h : ∀ᶠ v in cofinite, p v) : ∃ I : Finset Nat.Primes, ∀ v ∉ patch D I, p v := by
  refine ⟨(mem_cofinite.mp h).toFinset.image Sigma.fst, ?_⟩
  intro v
  contrapose!
  intro hv
  exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (by simpa), Finset.mem_univ _⟩

lemma diffLog_nonneg (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  unfold diffLog
  rw [cp_norm_int_w]
  exact sub_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)) (by positivity))

private lemma fringe_bound (p x : ℝ) (a : ℕ) (hp : 1 ≤ p) (hx : 0 < x) :
    p ^ a * (x / p ^ (2*a)) ≤ x := by
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hp) _), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by omega : a ≤ 2*a)) hx.le

variable {u : ParamV} {D : ActDataV u} {M : Type} (q : ℚ) (S : SwitchV D.arena M)
def fringe (u : ParamV) (q : ℚ) := scale q / u.P ^ (2*Param.A)

def interest (v : ShaAvCoarseV1.FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringe u q else 0)

lemma interest_exc {v} (h : v.1 ∈ D.arena.exc) :
    interest q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interest, ite_eq_left h]

lemma interest_unram {v} (h : Unram D.K v.1) :
    interest q S v = 0 := by
  rw [interest, diffLog_eq_zero h, mul_zero, zero_mul]

lemma interest_hot {v} (h : D.arena.Hot v.1) :
    interest q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringe u q else 0) := by
  simp [interest, h.1, h]

def interestA (D : ActDataV u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestB (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interest (r) :
    (𝔼 v : FinEmb D.K r, interest q S ⟨r,v⟩) =
      6 * interestA D r * (5*C0 * scale q) + 6 * interestB S r * fringe u q := by
  by_cases h : D.arena.Hot r
  · simp only [interest, interestA, interestB, ite_eq_right h.1, h, true_and, ite_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interest, interestA, interestB, h]

set_option maxRecDepth 4000 in
lemma interest_sum (I : Finset Nat.Primes) :
    ∑ v ∈ patch D.script I, wt D.script v * interest q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestA D r ≤ u.L ^ 2 := by
    unfold interestA
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestB S r ≤ u.P ^ Param.A := by
    unfold interestB
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_ (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Nat.card_eq_fintype_card,
      SwitchV.Involved, mul_div_assoc]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    split <;> rename_i h <;> simp [h]
  rw [patch_sum D.script]
  simp_rw [expect_interest, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ Param.A * fringe u q) ?_ ?_

  · have hq := scale_pos q
    have hp := pP_pos_V u
    have hf : 0 ≤ fringe u q := div_nonneg hq.le (pow_nonneg hp.le (2*Param.A))
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_nonneg (mul_nonneg (by norm_num) C0_pos.le) hq.le))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hf)
  · have hq := scale_pos q
    have hl : (1e30:ℝ) ≤ u.L := pConst_le_L u.base (by norm_num)
    have hp : 1 ≤ u.P := by
      rw [pP_eq_bigP, bigP]
      exact Real.one_le_rpow (pOne_lt_X u.base).le (by positivity)
    have hb' : u.P ^ Param.A * fringe u q ≤ scale q :=
      fringe_bound u.P (scale q) Param.A hp hq
    have he : 30*C0*u.L^2 + 6 ≤ u.L^3 := by
      have he : 0 ≤ (u.L - 30*C0 - 6) * u.L^2 :=
        mul_nonneg (by unfold C0; linarith) (sq_nonneg _)
      nlinarith [show 1 ≤ u.L^2 by nlinarith]
    linarith only [mul_le_mul_of_nonneg_left he hq.le, hb']
end Interest

namespace Jets
section
variable (N : ℕ)

def ledge : Option (Fin N) → ℝ
  | none => -C0
  | some i => max (-C0) (C0 + tilt N i)

lemma ledge_bounds (a) : -C0 ≤ ledge N a ∧ ledge N a ≤ C0 := by
  cases a with
  | none => exact ⟨le_rfl, by norm_num [ledge, C0]⟩
  | some i => exact ⟨le_max_left .., max_le (by norm_num [r0, C0]) (by linarith [tilt_nonpos i])⟩

def skid := 2 * (r0 / N)

variable [NeZero N] {j k : ℕ}

omit [NeZero N] in
lemma skid_nonneg : 0 ≤ skid N := by
  unfold skid r0 C0; positivity

def ledgeBin (k : ℕ) (i : Fin j) : Option (Fin N) :=
  if h : j - i.val < k then some (bucketStd N k ⟨_, h⟩) else none

private lemma grade_approx (i : Fin j) (p : Fin k) :
    let a := C0 - r0 * (↑(j - i.val + p.val : ℕ) / k)
    let b := tilt N (bucketStd N k p)
    a ≤ ledge N (ledgeBin N k i) + b ∧
      ledge N (ledgeBin N k i) + b ≤ max (-C0 + b) (a + skid N) := by
  have hb := bucketStd_tilt_bounds N p
  rw [mul_div_assoc] at hb
  dsimp only
  rw [Nat.cast_add, ledgeBin, add_div]
  split
  · rename_i h
    rw [ledge, ← max_add_add_right]
    have hi := bucketStd_tilt_bounds N (⟨_, h⟩ : Fin k)
    dsimp at hi
    rw [mul_div_assoc] at hi
    refine ⟨le_max_of_le_right ?_, max_le_max_left _ ?_⟩
    · linarith
    · unfold skid; linarith
  · rename_i h
    have hi : r0 ≤ r0 * (↑(j - i.val : ℕ) / k) :=
      le_mul_of_one_le_right (by norm_num [r0, C0])
        ((one_le_div (by exact_mod_cast Fin.pos p : 0 < (k : ℝ))).mpr (by
          exact_mod_cast le_of_not_gt h))
    rw [ledge]
    exact ⟨by linarith only [hb.1, hi, show 2*C0 ≤ r0 from by norm_num [r0, C0]], le_max_left ..⟩

private lemma total_bound (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (ledgeBin N k i) + tilt N (bucketStd N k p) ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  refine (grade_approx N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (ledge_bounds N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (skid_nonneg N))
  · refine le_trans ?_ (grade_approx N i' p').1
    have : 0 ≤ r0 := by norm_num [r0, C0]
    gcongr C0 - r0 * (?_ / _)
    exact_mod_cast show j - i'.val + p'.val ≤ j - i.val + p.val by omega

private lemma overflow_bound (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + C0 ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approx N i' p').1 _)
  have : 0 ≤ r0 := by norm_num [r0, C0]
  have : r0 * (↑(j - i'.val + p'.val : ℕ) / k) ≤ r0 * (p.val / k) := by gcongr; omega
  unfold skid; linarith [show 0 ≤ r0 / (N : ℝ) by positivity]

end
end Jets

section Perturb
variable {C : Stage} {X Y : C.Obj}

lemma gap_map_sub (f g : Stage.Obj.Hom X Y) (U : X.Cut) :
    gap (f.map U) (g.map U) ≤ len (f-g).range := by
  have h : f.map U ≤ (f - g).range ⊔ g.map U := by
    have k := Stage.Obj.Hom.add_map_le
      ((Stage.Obj.Hom.map_le_range (f - g) U).trans (le_sup_left (b := g.map U)))
      (le_sup_right (a := (f - g).range) (b := g.map U))
    rwa [sub_add_cancel] at k
  refine (gap_mono_left h (g.map U)).trans ?_
  rw [gap_eq_sup, sup_assoc, sup_idem, ← gap_eq_sup, gap_eq]
  exact sub_le_self _ (Stage.Obj.Cut.len_nonneg _)

end Perturb
def gatesFixed (D : Script) (g : D.Br → Gate) : D.Bop :=
  fun σ => Op.gate (g σ)

lemma gatesFixed_mul (D : Script) (g h : D.Br → Gate) :
    gatesFixed D (g * h) = gatesFixed D g * gatesFixed D h := by
  funext σ
  change Op.gate (S := D.S) (K := D.K) (g σ * h σ) = Op.gate (g σ) * Op.gate (h σ)
  exact Conjectures.Bsd.PriceFixed.op_gate_mul (S := D.S) (K := D.K) (g σ) (h σ)

lemma gatesFixed_one (D : Script) : gatesFixed D 1 = 1 := by
  funext σ
  change Op.gate (S := D.S) (K := D.K) 1 = 1
  exact Conjectures.Bsd.PriceFixed.op_gate_one (S := D.S) (K := D.K)

lemma gatesFixed_rat (D : Script) (g : D.Br → Gate) : scriptBopRat D (gatesFixed D g) :=
  fun σ => Conjectures.Bsd.PriceFixed.op_rat_gate (S := D.S) (K := D.K) (n := D.n) (g σ)

lemma act_gatesFixed_bijective {D : Script} {C : Stage} {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) : Function.Bijective (P.act (gatesFixed D g)) := by
  have hleft : (P.act (gatesFixed D g⁻¹)).comp (P.act (gatesFixed D g)) = Stage.Obj.id V := by
    rw [← P.act_mul (gatesFixed_rat D g⁻¹) (gatesFixed_rat D g),
      ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, P.act_one]
  have hright : (P.act (gatesFixed D g)).comp (P.act (gatesFixed D g⁻¹)) = Stage.Obj.id V := by
    rw [← P.act_mul (gatesFixed_rat D g) (gatesFixed_rat D g⁻¹),
      ← gatesFixed_mul, mul_inv_cancel, gatesFixed_one, P.act_one]
  exact ⟨(show Function.LeftInverse (P.act (gatesFixed D g⁻¹)) (P.act (gatesFixed D g))
      from fun x => DFunLike.congr_fun hleft x).injective,
    (show Function.RightInverse (P.act (gatesFixed D g⁻¹)) (P.act (gatesFixed D g))
      from fun x => DFunLike.congr_fun hright x).surjective⟩

def homRIso {C : Stage} [C.Full] {V : C.Obj} {f : Stage.Obj.Hom V V}
    (hf : Function.Bijective f) : RIso V.Cut V.Cut where
  toOrderIso :=
    { toFun := f.map
      invFun := f.comap
      left_inv := fun U => le_antisymm
        (fun x hx => by
          obtain ⟨y, hy, hyeq⟩ := (Stage.Obj.Hom.mem_map).mp hx
          exact (hf.1 hyeq) ▸ hy)
        (fun x hx => (Stage.Obj.Hom.mem_map).mpr ⟨x, hx, rfl⟩)
      right_inv := fun U => le_antisymm
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := (Stage.Obj.Hom.mem_map).mp hy
          exact hx)
        (fun y hy => by
          obtain ⟨x, rfl⟩ := hf.2 y
          exact (Stage.Obj.Hom.mem_map).mpr ⟨x, hy, rfl⟩)
      map_rel_iff' := fun {U W} => by
        constructor
        · intro h x hx
          have hmem : f x ∈ f.map U := (Stage.Obj.Hom.mem_map).mpr ⟨x, hx, rfl⟩
          have hmemW : f x ∈ f.map W := h hmem
          obtain ⟨y, hy, hyeq⟩ := (Stage.Obj.Hom.mem_map).mp hmemW
          exact (hf.1 hyeq) ▸ hy
        · exact fun h => f.map_mono h }
  len_eq := Stage.Obj.Hom.len_map_of_injective hf.1

def routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) : F V.Cut → F V.Cut :=
  pushF (homRIso (act_gatesFixed_bijective P g))

lemma cut_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x : F V.Cut) (t : ℝ) :
    cut (routeFixed P g x) t = (P.act (gatesFixed D g)).map (cut x t) :=
  push_cut (embed_toPush (riso_embed (homRIso (act_gatesFixed_bijective P g)))) x t

lemma routeFixed_one {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (x : F V.Cut) : routeFixed P 1 x = x := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, gatesFixed_one, P.act_one, Stage.Obj.Hom.id_map]

lemma routeFixed_mul {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g h : D.Br → Gate) (x : F V.Cut) :
    routeFixed P (g * h) x = routeFixed P g (routeFixed P h x) := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, cut_routeFixed, cut_routeFixed, gatesFixed_mul,
    P.act_mul (gatesFixed_rat D g) (gatesFixed_rat D h), Stage.Obj.Hom.comp_map]

lemma dist_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x y : F V.Cut) :
    dist (routeFixed P g x) (routeFixed P g y) = dist x y := by
  have h := embed_dist_push_sq (X := F V.Cut) (Y := F V.Cut)
    (riso_embed (homRIso (act_gatesFixed_bijective P g))) x y
  rw [one_mul] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

lemma pair_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x y : F V.Cut) :
    pair (routeFixed P g x) (routeFixed P g y) = pair x y := by
  have h := embed_pair_push (X := F V.Cut) (Y := F V.Cut)
    (riso_embed (homRIso (act_gatesFixed_bijective P g))) x y
  rwa [one_mul] at h

section Routes
variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

def gates (D : Script) : (D.Br → Gate) →* D.Bop where
  toFun := gatesFixed D
  map_one' := gatesFixed_one D
  map_mul' := gatesFixed_mul D

lemma gates_apply (g : D.Br → Gate) (σ : D.Br) : gates D g σ = Op.gate (g σ) := rfl

lemma good_gates (g : D.Br → Gate) : ∀ σ, Op.Good D.n (gates D g σ) :=
  fun σ => FsRebuildFixed.OpExt.good_gate (g σ)

lemma costs_gates (g : D.Br → Gate) : ∀ σ, Op.cost D.n (gates D g σ) ≤ 0 :=
  fun σ => (FsRebuildFixed.OpExt.Binary.cost_zero (FsRebuildFixed.OpExt.binary_gate (g σ)) D.n).le

lemma act_gates_mul (g h : D.Br → Gate) :
    P.act (gates D (g * h)) = (P.act (gates D g)).comp (P.act (gates D h)) := by
  rw [map_mul]
  exact P.act_mul (gatesFixed_rat D g) (gatesFixed_rat D h)

lemma vert_gate_bijective (g : Gate) : Function.Bijective (P.vert (Op.gate g)) :=
  act_gatesFixed_bijective P (fun _ => g)

variable [C.Full] [FlagTheory.{1}]

lemma isometry_route (g : D.Br → Gate) : Isometry (routeFixed P g) :=
  Isometry.of_dist_eq (dist_routeFixed P g)

lemma route_clip (g : D.Br → Gate) (x : F V.Cut) (a b : ℝ) :
    routeFixed P g (clip x a b) = clip (routeFixed P g x) a b := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, CutTheory.cut_clip, CutTheory.cut_clip, cut_routeFixed]
  split_ifs
  · exact (homRIso (act_gatesFixed_bijective P g)).toOrderIso.map_top
  · rfl
  · exact (homRIso (act_gatesFixed_bijective P g)).toOrderIso.map_bot

end Routes

namespace Branch
open FsRebuildFixed.OpExt FsRebuildFixed.OpExtras
variable {D : Script} {q : Nat.Primes} {u : FinEmb D.K q}
  {H : Subgroup Gate} {A B : D.Bop}

def Safe (A : D.Bop) (H : Subgroup Gate) : Prop := ∀ σ, Op.Supported (A σ) H

structure Valid (A : D.Bop) (u : FinEmb D.K q) (H : Subgroup Gate) : Prop where
  rat : scriptBopRat D A
  integral : ShowCurtain.scriptBopIntegralAtFixed D A u
  safe : Safe A H

lemma safe_top (A : D.Bop) : Safe A ⊤ := by
  intro σ
  obtain ⟨r, av, h⟩ := op_exists_pay (A σ)
  exact (supported_iff_pay h).mpr (Eventually.of_forall fun _ _ _ _ _ => trivial)

lemma pure_safe (h : ∀ σ, Op.Pure (A σ)) (H : Subgroup Gate) : Safe A H :=
  fun σ => Supported.mono (h σ) (Set.singleton_subset_iff.mpr H.one_mem)

lemma Safe.mul (a : Safe A H) (b : Safe B H) : Safe (A * B) H := by
  intro σ
  apply Supported.mono (Supported.mul (a σ) (b σ))
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact H.mul_mem hx hy

lemma Safe.add (a : Safe A H) (b : Safe B H) : Safe (A + B) H :=
  fun σ => Supported.add (a σ) (b σ)

lemma Safe.sub (a : Safe A H) (b : Safe B H) : Safe (A - B) H :=
  fun σ => Supported.sub (a σ) (b σ)

lemma Valid.add (a : Valid A u H) (b : Valid B u H) : Valid (A+B) u H :=
  ⟨fun σ => FsRebuildFixed.OpExt.Rat.add (a.rat σ) (b.rat σ),
   fun σ => IntegralAt.add (a.integral σ) (b.integral σ), a.safe.add b.safe⟩

lemma Valid.mul (a : Valid A u H) (b : Valid B u H) : Valid (A*B) u H :=
  ⟨fun σ => FsRebuildFixed.OpExt.Rat.mul (a.rat σ) (b.rat σ),
   fun σ => IntegralAt.mul (a.integral σ) (b.integral σ), a.safe.mul b.safe⟩

lemma Valid.sub (a : Valid A u H) (b : Valid B u H) : Valid (A-B) u H :=
  ⟨fun σ => FsRebuildFixed.OpExt.Rat.sub (a.rat σ) (b.rat σ),
   fun σ => IntegralAt.sub (a.integral σ) (b.integral σ), a.safe.sub b.safe⟩

lemma Valid.zero : Valid (0 : D.Bop) u H :=
  ⟨fun _ => rat_zero, fun _ => integralAt_zero, pure_safe (fun _ => pure_zero) H⟩

lemma Valid.one : Valid (1 : D.Bop) u H :=
  ⟨fun _ => rat_one, fun _ => integralAt_one, pure_safe (fun _ => pure_one) H⟩

lemma Valid.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, Valid (f i) u H) : Valid (∑ i ∈ s, f i) u H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Valid.zero (D := D) (u := u) (H := H))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

def DivAt (A : D.Bop) (u : FinEmb D.K q) (d : ℝ) : Prop :=
  ∀ σ, Op.DivAt D.n (D.emb u σ) d (A σ)

variable {d : ℝ}
lemma DivAt.mul_left (a : DivAt A u d)
    (b : ShowCurtain.scriptBopIntegralAtFixed D B u) : DivAt (B*A) u d :=
  fun σ => FsRebuildFixed.OpExtras.DivAt.mul_left (a σ) (b σ)

lemma DivAt.mul_right (a : DivAt A u d)
    (b : ShowCurtain.scriptBopIntegralAtFixed D B u) : DivAt (A*B) u d :=
  fun σ => FsRebuildFixed.OpExtras.DivAt.mul_right (a σ) (b σ)

lemma DivAt.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, DivAt (f i) u d) : DivAt (∑ i ∈ s, f i) u d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ => divAt_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact fun σ => FsRebuildFixed.OpExtras.DivAt.add (h.1 σ) (ih h.2 σ)

lemma Valid.scale (a : Valid A u H) (b : DivAt A u d) :
    Valid (scriptLift D (scriptPow D q (-d)) * A) u H :=
  ⟨fun σ => FsRebuildFixed.OpExt.Rat.mul (rat_qpow ..) (a.rat σ), b,
    Safe.mul (pure_safe (fun _ => pure_scalar _) H) a.safe⟩

end Branch

namespace Branch
open Classical NSA.GermKit FsRebuildFixed.OpExt
/- Mask specialization of the diagonal payload proofs in FsRebuildFixed.FR01eOpExtras. -/
private theorem diag_coeff_zero_or_one {α K G : Type} [Field K] [Group G]
    (d : DecidableEq α) (p : α → Prop) [DecidablePred p] (x y : α) (gp : G) :
    ((@Matrix.diagonal α (MonoidAlgebra K G) d _ (fun a => if p a then 1 else 0)) x y).coeff gp = 0 ∨
    ((@Matrix.diagonal α (MonoidAlgebra K G) d _ (fun a => if p a then 1 else 0)) x y).coeff gp = 1 := by
  letI : DecidableEq α := d
  rw [Matrix.diagonal_apply]
  split_ifs with h1 h2
  · change (Finsupp.single (1 : G) (1 : K)) gp = 0 ∨ (Finsupp.single (1 : G) (1 : K)) gp = 1
    rw [Finsupp.single_apply]; split_ifs <;> simp
  · left; rfl
  · left; rfl

theorem binary_mask {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    (p : IPred S) :
    Binary (Op.mask (K := K) (G := G) p) := by
  obtain ⟨r, dv, fv, _, _, hb⟩ := op_mask_pay (K := K) (G := G) p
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
  have ha : pay rt.stage (fun k =>
      letI := dv (qq k)
      Matrix.diagonal (fun a => if fv (qq k) a then (1 : MonoidAlgebra K G) else 0)) =
      payload (Op.mask (K := K) (G := G) p) :=
    op_reidx_pay hb qq
  have hi : pay rt.stage (fun k => xv (qy (q2 k))) = payload x :=
    (pay_reidx (qy.comp q2) xv).trans hxv
  have hj : pay rt.stage (fun k => yv (q2 k)) = payload y :=
    (pay_reidx q2 yv).trans hyv
  have hg : germ jt (fun k => gv0 (qg k)) = gp :=
    (germ_reidx qg gv0).trans hgv0
  have hc := op_coeff_eval (Op.mask (K := K) (G := G) p) x y gp ha hi hj hg
  let cfn (w : ShelfModel.Sample) : K :=
    (letI := dv (qq w);
      (Matrix.diagonal (fun a => if fv (qq w) a then (1 : MonoidAlgebra K G) else 0)
        (xv (qy (q2 w))) (yv (q2 w))).coeff (gv0 (qg w)))
  have hval : ∀ᶠ w in base jt, cfn w = 0 ∨ cfn w = 1 :=
    Filter.Eventually.of_forall fun w =>
      diag_coeff_zero_or_one (dv (qq w)) (fun a => fv (qq w) a) _ _ _
  have hsplit : (∀ᶠ w in base jt, cfn w = 0) ∨ (∀ᶠ w in base jt, cfn w = 1) := by
    have hu : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (base jt : Filter _) := hval
    have hmem : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (ShelfModel.uf.map (ShelfModel.trim jt) : Filter _) := hu
    exact Ultrafilter.union_mem_iff.mp hmem
  rcases hsplit with h0 | h1
  · left; rw [hc, hy_zero_eq, ← germ_const jt (0 : K)]; exact germ_eq.mpr h0
  · right; rw [hc, hy_one_eq, ← germ_const jt (1 : K)]; exact germ_eq.mpr h1

theorem pure_mask {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    (p : IPred S) :
    Op.Pure (Op.mask (K := K) (G := G) p) := by
  obtain ⟨r, dv, fv, _, _, hb⟩ := op_mask_pay (K := K) (G := G) p
  refine (supported_iff_pay hb).mpr (Filter.Eventually.of_forall fun w x y gp hne => ?_)
  let _ := dv w
  rw [Matrix.diagonal_apply] at hne
  split_ifs at hne with h1 h2
  · change (Finsupp.single (1 : G) (1 : K)) gp ≠ 0 at hne
    rw [Finsupp.single_apply] at hne
    by_cases hg : (1 : G) = gp
    · exact Set.mem_singleton_iff.mpr hg.symm
    · rw [ite_eq_right hg] at hne; exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

variable {D : Script} {q : Nat.Primes} {u : FinEmb D.K q} {H : Subgroup Gate}
lemma good_valid {A : D.Bop} (a : ∀ σ, Op.Good D.n (A σ)) (h : Safe A H)
    (u : FinEmb D.K q) : Valid A u H :=
  ⟨fun σ => Good.rat (a σ), ShowCurtain.sc_bop_integralAtFixed_of_good D a u, h⟩

lemma valid_vert {A : D.R} (a : Op.Good D.n A) (p : Op.Pure A) :
    Valid (scriptLift D A) u H :=
  good_valid (fun _ => a) (pure_safe (fun _ => p) H) u

lemma valid_mask (f : IPred D.S) : Valid (scriptLift D (Op.mask f)) u H :=
  valid_vert (Binary.good (binary_mask f) (Pure.supp (pure_mask f))) (pure_mask f)
end Branch

namespace ChiExact

/-- Uniform finite grid on `[a, b]` with step `≤ δ`. -/
def uniformGrid (a b δ : ℝ) (hab : a < b) (_hδ : 0 < δ) : Levels :=
  let N : ℕ := max 1 ⌈(b - a) / δ⌉₊
  { n := N
    val := fun i => a + (i.val : ℝ) * ((b - a) / (N : ℝ))
    strictMono := fun i j hij => by
      have hN : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 0 < N from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
      have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN
      have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      linarith [mul_lt_mul_of_pos_right hij' hstep] }

lemma uniformGrid_lo (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).val 0 = a := by
  simp [uniformGrid]

lemma uniformGrid_hi (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).hi = b := by
  unfold Levels.hi uniformGrid
  dsimp only
  have hN : (0 : ℝ) < (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    exact_mod_cast (show 0 < max 1 ⌈(b - a) / δ⌉₊ from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  rw [Fin.val_last, mul_div_cancel₀ _ hN.ne']
  ring

lemma uniformGrid_mesh_le (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).mesh ≤ δ := by
  have hN : (b - a) / δ ≤ (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    calc (b - a) / δ ≤ (⌈(b - a) / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by exact_mod_cast le_max_right 1 _
  have hNpos : (0 : ℝ) < (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    exact_mod_cast (show 0 < max 1 ⌈(b - a) / δ⌉₊ from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  have hstep : (b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ) ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have := (div_le_iff₀ hδ).mp hN
    linarith
  unfold Levels.mesh
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · exact hδ.le
  · unfold Levels.jump uniformGrid
    dsimp only
    change a + ((i.val + 1 : ℕ) : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ)) -
      (a + (i.val : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ))) ≤ δ
    have heq : a + ((i.val + 1 : ℕ) : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ)) -
        (a + (i.val : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ))) =
        (b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by push_cast; ring
    rw [heq]
    exact hstep

def multV (u : ParamV) (q : ℚ) : ℝ := scale q * bigP u * u.L
def cashV (u : ParamV) (q : ℚ) : ℝ := multV u q * bigP u

lemma multV_eq (u : ParamV) (q : ℚ) : multV u q = scale q * u.P * u.L := by
  unfold multV; rw [pP_eq_bigP]

lemma cashV_eq (u : ParamV) (q : ℚ) : cashV u q = scale q * u.P ^ 2 * u.L := by
  unfold cashV multV; rw [pP_eq_bigP]; ring

lemma mult_posV (u : ParamV) (q : ℚ) : 0 < multV u q :=
  mul_pos (mul_pos (scale_pos q) (bigP_pos u)) (pL_pos_V u)

lemma cash_posV (u : ParamV) (q : ℚ) : 0 < cashV u q :=
  mul_pos (mult_posV u q) (bigP_pos u)

def gridV (u : ParamV) (q : ℚ) : Levels :=
  uniformGrid (-(2 * cashV u q)) 0 (scale q / (bigP u) ^ 2)
    (by linarith [cash_posV u q])
    (div_pos (scale_pos q) (pow_pos (bigP_pos u) 2))

lemma loV (u : ParamV) (q : ℚ) : (gridV u q).val 0 = -(2 * cashV u q) :=
  uniformGrid_lo ..

lemma hiV (u : ParamV) (q : ℚ) : (gridV u q).hi = 0 :=
  uniformGrid_hi ..

lemma meshV (u : ParamV) (q : ℚ) : (gridV u q).mesh ≤ scale q / u.P ^ 2 := by
  rw [pP_eq_bigP]; exact uniformGrid_mesh_le ..

def pullV (u : ParamV) (q : ℚ) (t : ℝ) : ℝ := (t + cashV u q) / multV u q

def chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L) : F L :=
  (gridV u q).round (shift (dil (multV u q) x) (-cashV u q))

lemma supports_chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L) :
    SupportsExact (gridV u q) (chargeV u q x) :=
  Levels.supports_round (gridV u q) _

lemma cut_chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L)
    (i : Fin (gridV u q).n) :
    cut (chargeV u q x) ((gridV u q).val i.succ) =
      cut x (pullV u q ((gridV u q).val i.succ)) := by
  rw [chargeV, Levels.cut_round, cut_shift, cut_dil (mult_posV u q), sub_neg_eq_add]
  rfl

end ChiExact
structure Scene [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} (d : ActDataV u) where
  S : ModelFull d.script
  fullFixed : ∀ s : S.menu, @ShowCurtain.PlateFullFixed d.script S.W S.sound s.val (S.slot s)
  menu : targetMenu ≤ S.menu
  q : ℚ
  M : Type
  α : Type
  l : LayoutV u M
  tag : VPlace d.K d.arena.p → M → α
  balanced (v : VPlace d.K d.arena.p) : Balanced (tag v ∘ l.mark)
  entropy_lo : u.h ≤ Real.log (Nat.card α)
  entropy_hi : Real.log (Nat.card α) ≤ u.L ^ (0.001 : ℝ) * u.h

namespace Scene

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

abbrev slot : c.S.menu := ⟨actSlot c.q, c.menu (actSlot_mem_target c.q)⟩
abbrev P := c.S.slot c.slot
abbrev Cut := c.P.obj.Cut
abbrev Flag := F c.Cut

theorem full :
    letI : c.S.W.Sound := c.S.sound
    @ShowCurtain.PlateFullFixed d.script c.S.W c.S.sound c.slot.val c.P := c.fullFixed c.slot
theorem vol : c.P.obj.vol = (actSlot c.q).width := c.S.slot_vol c.slot

def marker (v : VPlace d.K d.arena.p) : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (Real.sqrt u.base.h)⁻¹ (c.S.meter.read (c.tag v ∘ c.l.mark))

def target (v : VPlace d.K d.arena.p) : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (scale c.q * bigP u * u.L) (c.marker v)

def cash : ℝ := scale c.q * (bigP u) ^ 2 * u.L

def signal : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (Real.sqrt (pG u))⁻¹ (c.S.meter.read c.l.y)

def showFlag (x : FoldedSqFull.State c.S.toFoldedSqFull) : c.Flag :=
  pushF (realize c.S.toFoldedSqFull c.slot) x

def key (w : FinEmb d.K d.arena.p) (σ : d.script.Br) : c.M → c.α :=
  c.tag (VPlace.mk (w.comp σ))

lemma cheap_marker (v : VPlace d.K d.arena.p) :
    Lives (cheapLattice' c.S.toFoldedSqFull) (c.marker v) := by
  intro r
  have hpos : 0 < (Real.sqrt u.base.h)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (ph_pos u.base))
  change cut (dil (Real.sqrt u.base.h)⁻¹ (c.S.meter.read (c.tag v ∘ c.l.mark))) r ∈ _
  rw [cut_dil hpos]
  exact c.S.cheap_eval (reading (c.tag v ∘ c.l.mark)) _

/-- Concrete marker dose on `p653` `Cross.Dose` (verbatim `Chi/Dose.lean:29-35`). -/
def dose : Dose c.S.toFoldedSqFull d.arena.p where
  active := d.arena.unram
  g := ChiExact.gridV u c.q
  Q v := ChiExact.chargeV u c.q (c.marker v)
  supports _ := ChiExact.supports_chargeV u c.q _
  hi := ChiExact.hiV u c.q
  cheap v t := by
    let hs := ChiExact.supports_chargeV u c.q (c.marker v)
    change c.S.tape.Cheap (cut (ChiExact.chargeV u c.q (c.marker v)) t).val
    cases t using (ChiExact.gridV u c.q).cases with
    | lo hk =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.lo hs hk]
      exact c.S.tape_valid.cheap_top
    | hi hk =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.hi hs hk]
      exact c.S.tape_valid.cheap_bot
    | gap i hl hr =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.gap hs i hl hr, ChiExact.cut_chargeV]
      exact c.cheap_marker v _

lemma cut_dose (v : VPlace d.K d.arena.p) (i : Fin c.dose.g.n) :
    cut (c.dose.Q v) (c.dose.g.val i.succ) =
      cut (c.marker v) (ChiExact.pullV u c.q (c.dose.g.val i.succ)) :=
  ChiExact.cut_chargeV u c.q _ i

lemma cash_eq : c.cash = ChiExact.cashV u c.q := by
  unfold cash ChiExact.cashV ChiExact.multV; ring

/-- Target flag type of the charged screen bar (verbatim `Activation/Screen.lean:24`). -/
abbrev ScreenFlag (w : FinEmb d.K d.arena.p) :=
  F ((c.dose.can c.slot c.slot.val.width).bar ⟨d.arena.p, VPlace.mk w⟩ (bigP u)).Cut

def screen (w : FinEmb d.K d.arena.p) (x : c.Flag) : c.ScreenFlag w :=
  pushF (c.dose.bar c.slot w (bigP u)) x

set_option maxRecDepth 4000 in
lemma grade_screen (w : FinEmb d.K d.arena.p) : Grade (bigP u) (c.dose.bar c.slot w (bigP u)) := by
  letI : c.S.W.Sound := c.S.sound
  exact Cross.grade_trace (c.dose.can c.slot c.slot.val.width) ⟨d.arena.p, VPlace.mk w⟩ (bigP_pos u).le

set_option maxRecDepth 4000 in
lemma cut_screen (w : FinEmb d.K d.arena.p) (x : c.Flag) (t : ℝ) :
    cut (c.screen w x) t = c.dose.bar c.slot w (bigP u) (cut x t) :=
  push_cut (grade_toPush (c.grade_screen w)) x t

end Scene

end Conjectures.Bsd.ShaActivationLower

end

/- Marker replica and the chamber renaming lemmas from the merged
ClosureShaMarkerReplicaTally proof (openai/math, Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaActivationLower.Replica
open Set Function Filter MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.ShaPackE.Activation

/-! ## Gate and chamber renaming -/

private lemma gate_ext {g h : Gate} (e : ∀ w, g w = h w) : g = h := by
  cases g
  cases h
  congr
  exact Equiv.ext e

private lemma gate_mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

private lemma gate_on_mono {g : Gate} {I J : Set ℕ} (h : g.On I) (hij : I ⊆ J) : g.On J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]
      exact e i hi

private def renameFn (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) : TapeBits :=
  extend e (g (w ∘ e)) w

private lemma renameFn_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

private lemma renameFn_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ} (h : i ∉ range e) :
    renameFn e g w i = w i :=
  extend_apply' _ _ _ h

private lemma renameFn_one (e : ℕ ↪ ℕ) (w : TapeBits) : renameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ range e
  · obtain ⟨j, rfl⟩ := h
    rw [renameFn_eval]
    rfl
  · exact renameFn_out e 1 w h

private lemma renameFn_mul (e : ℕ ↪ ℕ) (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval, gate_mul_apply,
      show renameFn e h w ∘ e = h (w ∘ e) from funext (renameFn_eval e h w)]
  · rw [renameFn_out e _ _ hi, renameFn_out e _ _ hi, renameFn_out e _ _ hi]

private lemma based_renameFn (e : ℕ ↪ ℕ) {g : Gate} {I : Set ℕ} (h : g.On I) :
    Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j, rfl⟩ := him
      rw [renameFn_eval]
      exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact renameFn_out e g w him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩
    rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

private def gateRename (e : ℕ ↪ ℕ) : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I, h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one' := gate_ext (renameFn_one e)
  map_mul' g h := gate_ext (renameFn_mul e g h)

private lemma gateRename_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    gateRename e g w (e i) = g (w ∘ e) i :=
  renameFn_eval e g w i

private lemma gateRename_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ} (h : i ∉ range e) :
    gateRename e g w i = w i :=
  renameFn_out e g w h

private lemma gateOn_rename (e : ℕ ↪ ℕ) {g : Gate} {I : Set ℕ} (h : g.On I) :
    (gateRename e g).On (e '' I) :=
  based_renameFn e h

private lemma gateRename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    gateRename (e.trans f) g = gateRename f (gateRename e g) := by
  refine gate_ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j, rfl⟩ := hf
    rw [gateRename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i, rfl⟩ := he
      rw [gateRename_eval e]
      exact gateRename_eval (e.trans f) g x i
    · rw [gateRename_out e _ _ he]
      exact gateRename_out (e.trans f) g x fun ⟨i, hi⟩ => he ⟨i, f.injective hi⟩
  · rw [gateRename_out f _ _ hf]
    exact gateRename_out (e.trans f) g x fun ⟨i, hi⟩ => hf ⟨e i, hi⟩

private lemma gateRename_refl (g : Gate) : gateRename (.refl ℕ) g = g :=
  gate_ext fun x => funext fun i => gateRename_eval (.refl ℕ) g x i

private lemma gateOn_rename_congr {g : Gate} {I : Set ℕ} {e f : ℕ ↪ ℕ}
    (h : g.On I) (ef : EqOn e f I) :
    gateRename e g = gateRename f g := by
  refine gate_ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i, hi, rfl⟩ := hj
    rw [gateRename_eval, ef hi, gateRename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(gateOn_rename e h).out _ hj, (gateOn_rename f h).out]
    rwa [← ef.image_eq]

private def GateAddr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

private lemma gateAddr_agree {g : Gate} {p : Equiv.Perm ℕ} (h : GateAddr g p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i, rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

private lemma gateAddr_mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : GateAddr g p) (h : Gate) :
    g * h = gateRename p.toEmbedding h * g := by
  refine gate_ext fun x => funext fun j => ?_
  obtain ⟨i, rfl⟩ := p.surjective j
  have h1 : gateRename p.toEmbedding h (g x) (p i) = h (g x ∘ p.toEmbedding) i :=
    gateRename_eval p.toEmbedding h (g x) i
  change g (h x) (p i) = gateRename p.toEmbedding h (g x) (p i)
  rw [h1, show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a (h x) i

private lemma exists_addr {I : Set ℕ} (p : Equiv.Perm ℕ)
    (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, g.On I ∧ GateAddr g p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi)) }
  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

private lemma exists_addr_between (e f : ℕ ↪ ℕ) {I : Set ℕ} (fin : I.Finite) :
    ∃ g : Gate, g.On (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, GateAddr g p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i, .inl ⟨i, i.property, rfl⟩⟩
  let F : I → S := fun i => ⟨f i, .inr ⟨i, i.property, rfl⟩⟩
  have := fin.fintype
  obtain ⟨p, h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g, hon, addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g, hon, _, addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i, hi⟩) = _
  simp [h, F]

private lemma chamber_ext {x y : Chamber} (hg : x.gate = y.gate) (hv : x.vec = y.vec) :
    x = y := by
  cases x
  cases y
  congr

private def chamberRename (e : ℕ ↪ ℕ) (z : Chamber) : Chamber :=
  ⟨gateRename e z.gate, z.vec.embDomain e⟩

private lemma chamberOn_rename (e : ℕ ↪ ℕ) {z : Chamber} {I : Set ℕ} (h : z.On I) :
    (chamberRename e z).On (e '' I) where
  gate := gateOn_rename e h.gate
  support := by simpa [chamberRename] using image_mono (f := e) h.support

private lemma chamberRename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    chamberRename (e.trans f) z = chamberRename f (chamberRename e z) :=
  chamber_ext (gateRename_trans e f z.gate) (Finsupp.embDomain_trans_apply ..)

private lemma chamberRename_refl (z : Chamber) : chamberRename (.refl ℕ) z = z :=
  chamber_ext (gateRename_refl z.gate) (by simp [chamberRename, Finsupp.embDomain_refl])

private lemma chamberOn_rename_congr {z : Chamber} {I : Set ℕ} {e f : ℕ ↪ ℕ}
    (h : z.On I) (ef : EqOn e f I) :
    chamberRename e z = chamberRename f z := by
  refine chamber_ext (gateOn_rename_congr h.gate ef) ?_
  change z.vec.embDomain e = z.vec.embDomain f
  simp only [Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

private lemma chamberOn_rename_eq {z : Chamber} {I : Set ℕ} {e : ℕ ↪ ℕ}
    (h : z.On I) (he : EqOn e id I) :
    chamberRename e z = z :=
  (chamberOn_rename_congr h (f := .refl _) he).trans (chamberRename_refl z)

/-! ## Gate actions and meter apartment -/

private lemma cut_gateAct' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)
    (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

private lemma gateAct_mul' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext
  intro t
  simp only [cut_gateAct', map_mul, RIso.mul_apply]

private lemma gateAct_zero' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) :
    gateAct ρ g 0 = 0 :=
  (ρ g).toPush.push_zero

private lemma dist_gateAct' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
  (ρ g).isometry_push.dist_eq x y

private lemma size_gateAct' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero' ρ g, dist_gateAct', size]

private lemma gateAct_dil' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)
    (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil s x

private lemma gateAct_cadd' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)
    (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd x y

private lemma len_gateAct' {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    len (gateAct ρ g x) = len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)

private lemma varianceBits_eq' {S : Finset ℕ} {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

private lemma varianceBits_smul' (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

private lemma len_dial' {X : Type*} [Flags X] (m : Meter X) (a : Vec) :
    len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

private lemma len_eval' {X : Type*} [Flags X] (m : Meter X) (z : Chamber) :
    len (m.eval z) = 0 := by
  change len (gateAct m.action z.gate (m.dial z.vec)) = 0
  rw [len_gateAct', len_dial']

private lemma size_dial_sq' {X : Type*} [Flags X] (m : Meter X) (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  have h := m.dial_dist_sq a 0
  simpa only [sub_zero, m.dial_zero, size] using h

private lemma pair_dial' {X : Type*} [Flags X] (m : Meter X) {S : Finset ℕ} {a b : Vec}
    (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) = rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, size_dial_sq', size_dial_sq', m.dial_dist_sq,
    varianceBits_eq' ha, varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma pair_dial_add' {X : Type*} [Flags X] (m : Meter X) (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [pair_dial' m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

private lemma pair_dial_smul' {X : Type*} [Flags X] (m : Meter X) (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [pair_dial' m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

private lemma dial_add' {X : Type*} [Flags X] (m : Meter X) (a b : Vec) :
    m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm, pair_dial_add', pair_self,
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm, pair_dial_add', pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a + b)), pair_dial_add', left, right]
  exact le_of_eq (by ring)

private lemma dial_smul' {X : Type*} [Flags X] (m : Meter X) {s : ℝ} (hs : 0 ≤ s) (a : Vec) :
    m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, pair_dial_smul', pair_self, size_dil hs,
    mul_pow, size_dial_sq', size_dial_sq', varianceBits_smul']
  ring

private lemma act_dial_single' {X : Type*} [Flags X] (m : Meter X) {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht | ht
  · have e (k : ℕ) : Finsupp.single k t = t • ones {k} := by
      simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m ht, dial_smul' m ht, Meter.act, gateAct_dil',
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k : ℕ) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m (neg_nonneg.mpr ht), dial_smul' m (neg_nonneg.mpr ht),
      Meter.act, gateAct_dil', m.neg {i} {j} g (by simpa using neg)]

private lemma act_dial_emb' {X : Type*} [Flags X] (m : Meter X) {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finsupp.embDomain_zero, m.dial_zero]
      exact gateAct_zero' m.action g
    | @insert i S hi ih =>
      obtain ⟨hi', hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        dial_add', dial_add', ← h i hi', ← ih hs]
      exact gateAct_cadd' ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

private lemma act_addr' {X : Type*} [Flags X] (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply act_dial_emb'
  intro i _ t
  apply act_dial_single' <;> exact gateAddr_agree hg (fun _ => by simp)

private lemma act_eval_addr' {X : Type*} [Flags X] (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (chamberRename p.toEmbedding z) := by
  simp only [Meter.eval, chamberRename, ← act_addr' m hg]
  rw [Meter.act, ← gateAct_mul', gateAddr_mul_eq hg z.gate, gateAct_mul']

private lemma realize_rename' {X : Type*} [Flags X] (m : Meter X) (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S →
        m.act g (m.eval (chamberRename e z)) = m.eval (chamberRename f z) := by
  obtain ⟨g, ho, p, ha, hp⟩ := exists_addr_between e f S.finite_toSet
  exact ⟨g, ho, fun z hz => by
    rw [act_eval_addr' m ha, ← chamberRename_trans,
      chamberOn_rename_congr hz (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => hp _ hi)]⟩

private lemma realize_rename_id' {X : Type*} [Flags X] (m : Meter X) (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (chamberRename e z) := by
  obtain ⟨g, ho, h⟩ := realize_rename' m (.refl ℕ) e S
  refine ⟨g, by simpa using ho, fun z hz => ?_⟩
  have hz' := h z hz
  rwa [chamberRename_refl] at hz'

/-! ## Layered equality and marker replica proof -/

private def Layered' {X : Type*} [Flags X] (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

private lemma layered_le' {X : Type*} [Flags X] {f g : X → ℝ}
    (hf : Layered' f) (hg : Layered' g) (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) : f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

private lemma layered_eq' {X : Type*} [Flags X] {f g : X → ℝ}
    (hf : Layered' f) (hg : Layered' g) (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (layered_le' hf hg ht x fun t => (h t).le)
    (layered_le' hg hf ht.symm x fun t => (h t).ge)

private lemma layered_pair_left' {X : Type*} [Flags X] (y : X) :
    Layered' (fun x => pair x y) :=
  fun x => ⟨integrable_layer_pair x y, integral_layer_pair x y⟩

private lemma layered_len_mul' {X : Type*} [Flags X] (c : ℝ) :
    Layered' (fun x : X => len x * c) := by
  intro x
  have hlen : Layered' (fun x : X => len x) := by
    simpa only [pair_anchor, one_mul] using layered_pair_left' (anchor 1 : X)
  have e : layer (fun U => len (ind U) * c) x =
      (fun t => c * layer (fun U => len (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hlen x).1.const_mul c, by rw [integral_const_mul, (hlen x).2, mul_comm]⟩

private lemma pair_eq_prod' {X : Type*} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  layered_eq' (layered_pair_left' y) (layered_len_mul' (len y))
    (by simp [ind_top, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm _ y,
      pair_anchor, len_anchor, hr])
    x (by simpa only [len_ind])

private lemma pair_eq_prod₂' {X : Type*} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod' hr x y fun s => ?_
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod' hr y (ind (cut x s)) fun t => by
    rw [pair_ind, len_ind, inf_comm, h, mul_comm]

private lemma block_pair_eq [FlagTheory.{1}] {L : Type 1} [RankLat L] (S : BlockSystem L)
    {A B : Set ℕ} {x y : F L} (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂' ((rate_F L).trans S.total_eq) x y fun _ _ => S.indep h (hx _) (hy _)

lemma marker_len_zero [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : s.X}
    (h : Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x) : len x = 0 := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [s.law.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨z, _, hz⟩ := hy v
  rw [← hz, len_eval', mul_zero]

lemma marker_on [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : s.X}
    (h : Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x) (T : TensorModel s) :
    T.block.On A x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact T.price_on hy

lemma marker_copy' [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : s.X}
    (h : Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x) (e : ℕ ↪ ℕ) :
    ∃ g : Gate, g.On ((A : Set ℕ) ∪ e '' (A : Set ℕ)) ∧
      Conjectures.Bsd.ShaPackE.Ops.Site.Marker s (A.map e) (s.meter.act g x) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨g, hg, hact⟩ := realize_rename_id' s.meter e A
  refine ⟨g, hg, fun v => s.meter.act g (y v), fun v => ?_, s.law.act y g⟩
  obtain ⟨z, hz, he⟩ := hy v
  dsimp only
  rw [← he, hact z hz]
  refine ⟨chamberRename e z, ?_, rfl⟩
  rw [Finset.coe_map]
  exact chamberOn_rename e hz

lemma marker_fresh [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A I : Finset ℕ} {x : s.X}
    (h : Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x) (d : Disjoint I A) (J : Finset ℕ) :
    ∃ g : Gate, g.On (I : Set ℕ)ᶜ ∧
      ∃ K : Finset ℕ, Disjoint J K ∧
        Conjectures.Bsd.ShaPackE.Ops.Site.Marker s K (s.meter.act g x) := by
  let k := (I ∪ J).sup id
  let e : ℕ ↪ ℕ := ⟨fun i => i + k + 1, fun _ _ hab => by dsimp at hab; omega⟩
  obtain ⟨g, hg, hg'⟩ := marker_copy' h e
  have hmini : ∀ i, e i ∉ I ∪ J := by
    intro i hi
    have hle : i + k + 1 ≤ k := Finset.le_sup (f := id) hi
    omega
  refine ⟨g, gate_on_mono hg ?_, A.map e, ?_, hg'⟩
  · rintro _ (hi | ⟨i, _, rfl⟩)
    · exact Finset.disjoint_left.mp d.symm hi
    · exact fun hmem => hmini i (Finset.mem_union_left _ hmem)
  · apply Finset.disjoint_left.mpr
    intro _ hi hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact hmini i (Finset.mem_union_right _ hi)

theorem replica [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A I : Finset ℕ} {x : s.X}
    (h : Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x) (T : TensorModel s) (d : Disjoint I A)
    (f : s.X → ℝ) (h0 : f 0 = 0)
    (hs : ∀ y z : s.X, f y + f z ≤ f (cadd y z))
    (hi : ∀ g : Gate, g.On (I : Set ℕ)ᶜ → f (s.meter.act g x) = f x)
    (C : ℝ) (hb : ∀ y : s.X, f y ≤ C * size y) :
    f x ≤ 0 := by
  have aux (n : ℕ) : ∃ y : s.X,
      n * f x ≤ f y ∧ size y ^ 2 = n * size x ^ 2 ∧
        ∃ J : Finset ℕ, T.block.On J y := by
    induction n with
    | zero => exact ⟨0, by simp [h0], by simp, ∅, lives_zero _⟩
    | succ n ih =>
      obtain ⟨y, hyf, hys, J, hy⟩ := ih
      obtain ⟨g, hg, K, hk, hx⟩ := marker_fresh h d J
      have hu := marker_on hx T
      refine ⟨cadd y (s.meter.act g x), ?_, ?_, J ∪ K, ?_⟩
      · push_cast
        rw [add_mul, one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · rw [size_sq_cadd, block_pair_eq T.block (Finset.disjoint_coe.mpr hk) hy hu,
          marker_len_zero hx, hys, Meter.act, size_gateAct']
        push_cast
        ring
      · rw [Finset.coe_union]
        exact Lives.cadd
          (fun t => T.block.mono Set.subset_union_left (hy t))
          (fun t => T.block.mono Set.subset_union_right (hu t))
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C * size x / f x))
  obtain ⟨hn, hc⟩ := max_lt_iff.mp hn
  obtain ⟨y, hy, hys, _⟩ := aux (n ^ 2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he := (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_left_comm _ C, ← he]
  exact hy.trans (hb y)

lemma marker_ch [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : s.X} (h : s.meter.Ch A x) :
    Conjectures.Bsd.ShaPackE.Ops.Site.Marker s A x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_, fun _ => ⟨z,hz,rfl⟩, s.law.diag z⟩

end Conjectures.Bsd.ShaActivationLower.Replica
end
