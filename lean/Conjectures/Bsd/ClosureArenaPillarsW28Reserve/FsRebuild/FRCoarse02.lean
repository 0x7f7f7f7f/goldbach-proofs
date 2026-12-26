import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC01OpBase
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 02/06: concatenation of the rebuild chain parts
   FR05bRebuildScale, FR06aTapeExtra, FR05eBinCounts, FR05fPackLimits, FR01fOpRename, FR01gOpRenameGood, FR07aBinRenameStable, FR08aGrade, FR08bImage. -/

section FR05bRebuildScale

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/Scale.lean` + `Bundle/ScoreScale.lean`).

`PackFull.scale : ScoreScale P.I` and its `Reads`, `Bound`, `free`, `total`,
`reads_mass`, `fine_mesh`, `reads_mesh`, `bound_of_upper`, `bound_iff_of_nonpos`
lemmas directly anchored on `Conjectures.Bsd.ShaOpsSweetspotV2.PackFull`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackScale

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.BinCore

/-! ## 1. `ScoreScale` Helpers (`Bundle/ScoreScale.lean`) -/

section ScoreScaleHelpers

variable {I : Type} (sc : ScoreScale I)

theorem total_mono {x y : I → ℝ} {n : ℕ} (h : ∀ i ∈ sc.row n, x i ≤ y i) :
    sc.total x n ≤ sc.total y n :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (sc.pos i).le

theorem bound_zero : sc.Bound (fun _ => 0) :=
  ⟨0, Eventually.of_forall fun n => by simp [ScoreScale.total]⟩

theorem reads_zero : sc.Reads (fun _ => 0) 0 := by
  change Tendsto (fun n => sc.total (fun _ => 0) n) sc.ultra (𝓝 0)
  have h : (fun n => sc.total (fun _ => 0) n) = fun _ => 0 := funext fun n => by simp [ScoreScale.total]
  rw [h]; exact tendsto_const_nhds

theorem Bound.neg {x : I → ℝ} (h : sc.Bound x) : sc.Bound (fun i => -x i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun n hn => ?_⟩
  have heq : sc.total (fun i => -x i) n = -sc.total x n := by
    simp [ScoreScale.total, Finset.sum_neg_distrib]
  rwa [heq, abs_neg]

theorem Bound.congr {x y : I → ℝ} (h : sc.Bound x) (he : ∀ i, x i = y i) : sc.Bound y := by
  have hxy : x = y := funext he
  exact hxy ▸ h

theorem Reads.const_mul {x : I → ℝ} {a : ℝ} (h : sc.Reads x a) (c : ℝ) :
    sc.Reads (fun i => c * x i) (c * a) := by
  change Tendsto (fun n => sc.total (fun i => c * x i) n) sc.ultra (𝓝 (c * a))
  have heq : (fun n => sc.total (fun i => c * x i) n) = fun n => c * sc.total x n :=
    funext fun n => by
      simp only [ScoreScale.total, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]; exact Tendsto.const_mul c h

theorem Reads.add {x y : I → ℝ} {a b : ℝ} (hx : sc.Reads x a) (hy : sc.Reads y b) :
    sc.Reads (fun i => x i + y i) (a + b) := by
  change Tendsto (fun n => sc.total (fun i => x i + y i) n) sc.ultra (𝓝 (a + b))
  have heq : (fun n => sc.total (fun i => x i + y i) n) = fun n => sc.total x n + sc.total y n :=
    funext fun n => by
      simp only [ScoreScale.total, mul_add, Finset.sum_add_distrib]
  rw [heq]; exact Tendsto.add hx hy

theorem Reads.sub {x y : I → ℝ} {a b : ℝ} (hx : sc.Reads x a) (hy : sc.Reads y b) :
    sc.Reads (fun i => x i - y i) (a - b) := by
  change Tendsto (fun n => sc.total (fun i => x i - y i) n) sc.ultra (𝓝 (a - b))
  have heq : (fun n => sc.total (fun i => x i - y i) n) = fun n => sc.total x n - sc.total y n :=
    funext fun n => by
      simp only [ScoreScale.total, mul_sub, Finset.sum_sub_distrib]
  rw [heq]; exact Tendsto.sub hx hy

theorem Reads.bound {x : I → ℝ} {a : ℝ} (h : sc.Reads x a) : sc.Bound x := by
  have hev : ∀ᶠ n in sc.ultra, |sc.total x n - a| < 1 :=
    (Metric.tendsto_nhds.mp h 1 one_pos).mono fun _ hn => by simpa [Real.dist_eq] using hn
  refine ⟨|a| + 1, hev.mono fun n hn => ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (sc.total x n) a
  linarith

theorem Reads.nonneg {x : I → ℝ} {a : ℝ} (h : sc.Reads x a) (hx : ∀ i, 0 ≤ x i) : 0 ≤ a :=
  ge_of_tendsto h (Eventually.of_forall fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sc.pos i).le (hx i))

theorem Reads.le' {x y : I → ℝ} {a b : ℝ} (hx : sc.Reads x a) (hy : sc.Reads y b)
    (he : ∀ᶠ i in sc.filter, x i ≤ y i) : a ≤ b := by
  change ∀ᶠ n in sc.ultra, ∀ i ∈ sc.row n, x i ≤ y i at he
  exact le_of_tendsto_of_tendsto hx hy (he.mono fun n hn => total_mono sc hn)

theorem Reads.le {x y : I → ℝ} {a b : ℝ} (hx : sc.Reads x a) (hy : sc.Reads y b)
    (he : ∀ i, x i ≤ y i) : a ≤ b :=
  Reads.le' sc hx hy (Eventually.of_forall he)

theorem Bound.reads {x : I → ℝ} (h : sc.Bound x) :
    ∃ a : ℝ, sc.Reads x a := by
  obtain ⟨C, hC⟩ := h
  have hmem : Set.Icc (-C) C ∈ (sc.ultra.map (sc.total x) : Filter ℝ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact hC.mono fun _ hn => abs_le.mp hn
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (sc.ultra.map (sc.total x)) (Filter.le_principal_iff.mpr hmem)
  exact ⟨a, ha⟩

theorem Bound.between' {x y z : I → ℝ} (hy : sc.Bound y) (hz : sc.Bound z)
    (h1 : ∀ᶠ i in sc.filter, y i ≤ x i) (h2 : ∀ᶠ i in sc.filter, x i ≤ z i) :
    sc.Bound x := by
  obtain ⟨Cy, hCy⟩ := hy
  obtain ⟨Cz, hCz⟩ := hz
  change ∀ᶠ n in sc.ultra, ∀ i ∈ sc.row n, y i ≤ x i at h1
  change ∀ᶠ n in sc.ultra, ∀ i ∈ sc.row n, x i ≤ z i at h2
  refine ⟨max Cy Cz, ?_⟩
  filter_upwards [hCy, hCz, h1, h2] with n hy' hz' h1' h2'
  have hl := total_mono sc h1'
  have hr := total_mono sc h2'
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [(abs_le.mp hy').1, le_max_left Cy Cz]
  · linarith [(abs_le.mp hz').2, le_max_right Cy Cz]

theorem Bound.mono {x y : I → ℝ} (hy : sc.Bound y) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ y i) :
    sc.Bound x :=
  Bound.between' sc (bound_zero sc) hy (Eventually.of_forall h0) (Eventually.of_forall h1)

theorem Bound.between {x y z : I → ℝ} (hy : sc.Bound y) (hz : sc.Bound z)
    (h1 : ∀ i, y i ≤ x i) (h2 : ∀ i, x i ≤ z i) : sc.Bound x :=
  Bound.between' sc hy hz (Eventually.of_forall h1) (Eventually.of_forall h2)

theorem Reads.score {x : I → ℝ} {a : ℝ} (h : sc.Reads x a) : sc.score x = a := by
  unfold ScoreScale.score
  exact h.limUnder_eq

end ScoreScaleHelpers

/-! ## 2. `PackFull.scale` (`Rebuild/Scale.lean`) -/

section PackFixedScale

variable {D : Script} [TapeTheoryFull] (P : PackFull D)

def scale : ScoreScale P.I where
  ultra := hyperfilter ℕ
  round := Sigma.fst
  row n :=
    letI := P.finite n
    Finset.univ.map ⟨Sigma.mk n, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  mem_row := by
    rintro ⟨n, x⟩ m
    letI := P.finite m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, e⟩; exact congrArg Sigma.fst e.symm,
           by rintro rfl; exact ⟨x, rfl⟩⟩
  wt _ := P.m⁻¹
  pos _ := inv_pos.mpr P.pos

theorem free : (scale P).Free := Nat.hyperfilter_le_atTop

theorem total_eq (f : P.I → ℝ) (n : ℕ) :
    (scale P).total f n = P.m⁻¹ * (letI := P.finite n; ∑ j : P.J n, f ⟨n, j⟩) := by
  unfold ScoreScale.total scale
  dsimp only
  letI := P.finite n
  rw [Finset.sum_map, Finset.mul_sum]
  rfl

theorem reads_iff (f : P.I → ℝ) (r : ℝ) :
    (scale P).Reads f r ↔
      Tendsto (fun n => letI := P.finite n; ∑ j : P.J n, f ⟨n, j⟩) PackFull.ultra (𝓝 (P.m * r)) := by
  constructor
  · intro h
    refine (Tendsto.const_mul P.m h).congr fun n => ?_
    rw [total_eq P f n, mul_inv_cancel_left₀ P.pos.ne']
  · intro h
    have g := Tendsto.const_mul P.m⁻¹ h
    rw [inv_mul_cancel_left₀ P.pos.ne'] at g
    exact g.congr fun n => (total_eq P f n).symm

theorem reads_mass : (scale P).Reads (fun i => (P.b i).mass) 1 := by
  rw [reads_iff, mul_one]; exact P.mass

theorem fine_mesh {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in (scale P).filter, (P.b i).δ ≤ ε :=
  (P.mesh ε hε).mono fun n hn i hi => by
    have hr : i.1 = n := ((scale P).mem_row).mp hi
    rcases i with ⟨m, j⟩
    change m = n at hr
    subst hr
    exact hn j

theorem reads_mesh : (scale P).Reads (fun i => (P.b i).δ * (P.b i).mass) 0 := by
  have hm : ∀ i : P.I, 0 ≤ (P.b i).mass := fun i => mass_nonneg (P.b i)
  have h0 : ∀ i : P.I, 0 ≤ (P.b i).δ * (P.b i).mass := fun i => mul_nonneg (P.b i).δ_nonneg (hm i)
  have hub : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in (scale P).filter, (P.b i).δ * (P.b i).mass ≤ ε * (P.b i).mass :=
    fun he => (fine_mesh P he).mono fun i hi => mul_le_mul_of_nonneg_right hi (hm i)
  have hb : (scale P).Bound (fun i => (P.b i).δ * (P.b i).mass) :=
    Bound.between' (scale P) (bound_zero (scale P)) (Reads.bound (scale P) (Reads.const_mul (scale P) (reads_mass P) 1))
      (Eventually.of_forall h0) (hub one_pos)
  obtain ⟨a, ha⟩ := Bound.reads (scale P) hb
  have ha0 : a = 0 := by
    refine le_antisymm ?_ (Reads.nonneg (scale P) ha h0)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact (Reads.le' (scale P) ha (Reads.const_mul (scale P) (reads_mass P) ε) (hub hε)).trans_eq (mul_one ε)
  exact ha0 ▸ ha

theorem bound_of_upper {f g : P.I → ℝ} (hg : (scale P).Bound g) (hl : ∀ i, g i ≤ f i)
    {C : ℝ} (hu : ∀ᶠ n in PackFull.ultra, (letI := P.finite n; ∑ j : P.J n, f ⟨n, j⟩) ≤ C) :
    (scale P).Bound f := by
  obtain ⟨L, hL⟩ := hg
  refine ⟨max L (P.m⁻¹ * C), ?_⟩
  filter_upwards [hu, hL] with n hn h
  refine abs_le.mpr ⟨(abs_le.mp (h.trans (le_max_left ..))).1.trans
    (total_mono (scale P) fun i _ => hl i), le_max_of_le_right ?_⟩
  rw [total_eq]
  exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr P.pos).le

theorem bound_iff_of_nonpos {f : P.I → ℝ} (hf : ∀ i, f i ≤ 0) :
    (scale P).Bound f ↔ ∃ C : ℝ, ∀ᶠ n in PackFull.ultra, C ≤ (letI := P.finite n; ∑ j : P.J n, f ⟨n, j⟩) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Bound.reads (scale P) h
    have ht := (reads_iff P f a).mp ha
    exact ht.isBoundedUnder_ge
  · rintro ⟨C, h⟩
    have h' := bound_of_upper P (f := fun i => -f i) (bound_zero (scale P))
      (fun i => neg_nonneg.mpr (hf i)) (C := -C)
      (h.mono fun n hn => by
        letI := P.finite n
        rw [Finset.sum_neg_distrib]; exact neg_le_neg hn)
    exact Bound.congr (scale P) (Bound.neg (scale P) h') fun i => neg_neg _

end PackFixedScale

end Conjectures.Bsd.FsRebuildFixed.PackScale

end

end FR05bRebuildScale

section FR06aTapeExtra

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Tape/{LossAPI,Profile,Bridge}.lean` + `FoldedSq/Heavy.lean`).

Clean `TapeFull` degree, optimizer, and history helpers layered directly over
`ShowCurtain.TapeProfile` and `ShowCurtain.OpBase` (zero `ShowTheory`, zero `p283`).
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.TapeExtra

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.ShowCurtain

variable {D : Script} {S : ShaAvImpossibleV1.SquareFull D} (t : TapeFull S)

/-! ## 1. `subPart` Helpers -/

private theorem subPart_mem_of_right {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hx : x ∈ K) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, x, hx, zero_add x⟩

private theorem subPart_mem_of_mem {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hxL : x ∈ L) (hxU : x ∈ U) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨x, ⟨hxL, hxU⟩, 0, zero_mem _, add_zero x⟩

private theorem subPart_le_left {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} (hKL : K ≤ L) :
    TapeFull.subPart U L K ≤ L := fun _ hx => by
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [show y + z = y - (-z) by abel]
  exact L.sg.sub_mem hy.1 (L.sg.neg_mem (hKL hz))

private theorem sub_cut_eq_bot_of_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K : T.Lat} (h : L ≤ K) :
    U.cut L K = ⊥ := by
  refine le_bot_iff.mp fun _ hz => ?_
  obtain ⟨⟨x, hxL⟩, _, rfl⟩ := Tower.Sub.mem_cut.mp hz
  exact (Tower.Lat.cls_eq_zero ..).mpr (h hxL)

/-! ## 2. History Cost & Monotonicity -/

@[simp] theorem scHistCost_nil : scHistCost t [] = 0 := rfl

@[simp] theorem scHistCost_cons (m : Move D.K t.Cut) (B : t.Hist) :
    scHistCost t (m :: B) = VPlaceWeight m.v.2 * m.d + scHistCost t B := rfl

@[simp] theorem scHistCost_append (A B : t.Hist) :
    scHistCost t (A ++ B) = scHistCost t A + scHistCost t B := by
  simp [scHistCost]

theorem tape_lat_mono_cons (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [tape_lat_cons]
  split_ifs with h
  · subst h
    exact subPart_le_left ((t.lat B m.v).down_le m.nonneg)
  · exact le_rfl

theorem tape_lat_append_le (A B : t.Hist) (v : AllVPlace D.K) :
    t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (tape_lat_mono_cons t m (A ++ B) v).trans ih

theorem tape_deg_diff_mono {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v)
    {X Y : t.Cut} (hxy : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg A Y - t.deg A X ≤ t.deg B Y - t.deg B X := by
  classical
  have hA := tape_wloss_support_finite t A
  have hB := tape_wloss_support_finite t B
  have hsub : (∑ᶠ v, VPlaceWeight v.2 * t.loss B v Y) -
      (∑ᶠ v, VPlaceWeight v.2 * t.loss B v X) ≤
      (∑ᶠ v, VPlaceWeight v.2 * t.loss A v Y) -
      (∑ᶠ v, VPlaceWeight v.2 * t.loss A v X) := by
    rw [← finsum_sub_distrib (hB Y) (hB X), ← finsum_sub_distrib (hA Y) (hA X)]
    refine finsum_le_finsum ((hB Y).sub (hB X)) ((hA Y).sub (hA X)) fun v => ?_
    rw [TapeFull.loss, TapeFull.loss, TapeFull.loss, TapeFull.loss, ← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (VPlaceWeight_pos v.2).le
    have a1 := (t.red v X).idx_add 0 (t.lat B v) (t.lat A v)
    have a2 := (t.red v Y).idx_add 0 (t.lat B v) (t.lat A v)
    have hidx := Tower.Sub.idx_mono (hxy v) (h v)
    linarith
  rw [TapeFull.deg, TapeFull.deg, TapeFull.deg, TapeFull.deg]
  linarith

theorem tape_rel_deg_append_le (hV : t.Valid) {X Y : t.Cut}
    (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) (A B : t.Hist) :
    t.deg (A ++ B) Y - t.deg (A ++ B) X ≤ t.deg B Y - t.deg B X :=
  tape_deg_diff_mono t (tape_lat_append_le t A B) fun v => hV.red_mono v hx hy hxy

theorem tape_deg_append_le (hV : t.Valid) {X : t.Cut} (hx : t.Adm X) (A B : t.Hist) :
    t.deg (A ++ B) X ≤ t.deg B X := by
  have hbot_deg : ∀ H : t.Hist, t.deg H ⊥ = 0 := fun H => by
    have hrb : ∀ v, t.red v ⊥ = ⊥ := fun v =>
      (Tower.Sub.eq_of_rank bot_le (by
        rw [hV.rank_red v (subset_closure (tape_small_bot t hV)), len_bot, Tower.Sub.rank_bot])).symm
    change -t.ht ⊥ - ∑ᶠ v, VPlaceWeight v.2 * (t.red v ⊥).idx 0 (t.lat H v) = 0
    have hht : t.ht ⊥ = 0 :=
      (ciSup_le fun w => by
        rw [len_bot, mul_zero, zero_sub, neg_nonpos]; exact Stage.Obj.Cut.len_nonneg _).antisymm
        (tape_ht_nonneg t hV (tape_small_bot t hV))
    simp [hht, hrb, Tower.Sub.idx_bot]
  have h := tape_rel_deg_append_le t hV (subset_closure (tape_small_bot t hV)) hx bot_le A B
  rw [hbot_deg, hbot_deg] at h
  linarith

theorem tape_deg_nonpos (hV : t.Valid) {X : t.Cut} (h : t.Small X) (B : t.Hist) :
    t.deg B X ≤ 0 := by
  have h1 := tape_deg_append_le t hV (subset_closure h) B []
  rw [List.append_nil, tape_deg_nil] at h1
  exact h1.trans (neg_nonpos.mpr (tape_ht_nonneg t hV h))

theorem tape_deg_cons_le (hV : t.Valid) {X : t.Cut} (hx : t.Adm X)
    (m : Move D.K t.Cut) (B : t.Hist) :
    t.deg (m :: B) X ≤ t.deg B X :=
  tape_deg_append_le t hV hx [m] B

theorem tape_deg_cons_of_le (hV : t.Valid) {m : Move D.K t.Cut} {X : t.Cut}
    (hX : t.Adm X) (hm : t.Adm m.X) (h : X ≤ m.X) (B : t.Hist) :
    t.deg (m :: B) X = t.deg B X := by
  rw [tape_deg_cons]
  let L := t.lat B m.v
  let K := TapeFull.subPart (t.red m.v m.X) L (L.down m.d)
  have hKL : K ≤ L := subPart_le_left (L.down_le m.nonneg)
  have h0 : (t.red m.v X).idx L K = 0 := by
    unfold Tower.Sub.idx
    rw [sub_cut_eq_bot_of_le _ hKL]
    have hLK : (t.red m.v X).cut L K = ⊥ := by
      refine le_bot_iff.mp fun _ hz => ?_
      obtain ⟨⟨x, hxL⟩, hxU, rfl⟩ := Tower.Sub.mem_cut.mp hz
      exact (Tower.Lat.cls_eq_zero ..).mpr
        (subPart_mem_of_mem hxL (hV.red_mono m.v hX hm h hxU))
    rw [hLK]; simp [Cut.len_bot]
  rw [h0, mul_zero, sub_zero]

theorem tape_deg_cons_of_ge (hV : t.Valid) {m : Move D.K t.Cut} {X : t.Cut}
    (hX : t.Adm X) (hm : t.Adm m.X) (h : m.X ≤ X) (B : t.Hist) :
    t.deg (m :: B) X = t.deg B X - (VPlaceWeight m.v.2 * m.d) * (len X - len m.X) := by
  rw [tape_deg_cons]
  let L := t.lat B m.v
  let K := TapeFull.subPart (t.red m.v m.X) L (L.down m.d)
  have h1 : (t.red m.v m.X).sg ≤ (t.red m.v X).sg := hV.red_mono m.v hm hX h
  have hDK : L.down m.d ≤ K := fun _ hx => subPart_mem_of_right hx
  have hKL : K ≤ L := subPart_le_left (L.down_le m.nonneg)
  have hidx : (t.red m.v X).idx L K = (len X - len m.X) * m.d := by
    have a := (t.red m.v X).idx_add L K (L.down m.d)
    rw [(t.red m.v X).idx_down, hV.rank_red m.v hX] at a
    have b : (t.red m.v X).idx K (L.down m.d) = (t.red m.v m.X).idx K (L.down m.d) := by
      unfold Tower.Sub.idx
      have hc : (t.red m.v X).cut K (L.down m.d) = (t.red m.v m.X).cut K (L.down m.d) := by
        apply le_antisymm _ (Tower.Sub.cut_mono h1 K (L.down m.d))
        rintro _ ⟨⟨x, hxK⟩, _, rfl⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hxK
        have hyK : y ∈ K := subPart_mem_of_mem hy.1 hy.2
        have hcls : K.cls (L.down m.d) ⟨y + z, hxK⟩ = K.cls (L.down m.d) ⟨y, hyK⟩ :=
          (Tower.Lat.cls_eq_cls ..).mpr (by
            change (y + z) - y ∈ L.down m.d
            rw [add_sub_cancel_left]; exact hz)
        exact ⟨⟨y, hyK⟩, hy.2, hcls.symm⟩
      rw [hc, sub_cut_eq_bot_of_le _ hDK, sub_cut_eq_bot_of_le _ hDK]
    have c := (t.red m.v m.X).idx_add L K (L.down m.d)
    rw [(t.red m.v m.X).idx_down, hV.rank_red m.v hm] at c
    have d0 : (t.red m.v m.X).idx L K = 0 := by
      unfold Tower.Sub.idx
      rw [sub_cut_eq_bot_of_le _ hKL]
      have hLK : (t.red m.v m.X).cut L K = ⊥ := by
        refine le_bot_iff.mp fun _ hz => ?_
        obtain ⟨⟨x, hxL⟩, hxU, rfl⟩ := Tower.Sub.mem_cut.mp hz
        exact (Tower.Lat.cls_eq_zero ..).mpr (subPart_mem_of_mem hxL hxU)
      rw [hLK]; simp [Cut.len_bot]
    linarith
  rw [hidx]; ring

theorem tape_deg_cons_top (hV : t.Valid) {m : Move D.K t.Cut}
    (hm : t.Adm m.X) (B : t.Hist) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - (VPlaceWeight m.v.2 * m.d) * (1 - len m.X) := by
  rw [tape_deg_cons_of_ge t hV (subset_closure (tape_small_top t hV)) hm le_top B,
    tape_len_top t hV]

/-! ## 3. Optimizer Preservation & Section Profile Helpers -/

theorem tape_opt_bound (hV : t.Valid) {B : t.Hist} {a : ℝ} {X Y : t.Cut}
    (h : t.Opt B a X) (hy : t.Small Y) :
    t.deg B Y + a * len Y ≤ t.deg B X + a * len X :=
  (tape_le_len_sol t hV B hy a).trans h.2.ge

theorem tape_opt_of_forall_le (hV : t.Valid) {B : t.Hist} {a : ℝ} {X : t.Cut}
    (hX : t.Small X)
    (h : ∀ Y, t.Small Y → t.deg B Y + a * len Y ≤ t.deg B X + a * len X) :
    t.Opt B a X := by
  obtain ⟨Y, hY, eq⟩ := (hV.delay_good B).attain a
  exact ⟨hX, ((hV.delay_good B).bound hX a).antisymm (eq ▸ h Y hY)⟩

theorem tape_opt_of_nested (hV : t.Valid) {B : t.Hist} {a : ℝ} {X : t.Cut}
    (hX : t.Small X)
    (h : ∀ Y, t.Small Y → (X ≤ Y ∨ Y ≤ X) →
      t.deg B Y + a * len Y ≤ t.deg B X + a * len X) :
    t.Opt B a X := by
  refine tape_opt_of_forall_le t hV hX fun Y hy => ?_
  have hd := hV.delay_good B
  have h1 := h (X ⊓ Y) (hd.inf hX hy) (.inr inf_le_left)
  have h2 := h (X ⊔ Y) (hd.sup hX hy) (.inl le_sup_left)
  have hsup' : t.deg B X + t.deg B Y ≤ t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) := hd.super hX hy
  have hval := len_val X Y
  linear_combination h1 + h2 + hsup' - a * hval

theorem tape_opt_cons_le (hV : t.Valid) {B : t.Hist} {a : ℝ} {X : t.Cut}
    {m : Move D.K t.Cut}
    (h : t.Opt B a X) (hm : t.Adm m.X) (hle : X ≤ m.X) :
    t.Opt (m :: B) a X :=
  tape_opt_of_forall_le t hV h.1 fun Y hy => by
    rw [tape_deg_cons_of_le t hV (subset_closure h.1) hm hle B]
    linarith [tape_deg_cons_le t hV (subset_closure hy) m B, tape_opt_bound t hV h hy]

theorem tape_opt_cons_ge (hV : t.Valid) {B : t.Hist} {a : ℝ} {X : t.Cut}
    {m : Move D.K t.Cut}
    (h : t.Opt B a X) (hm : t.Adm m.X) (hle : m.X ≤ X) :
    t.Opt (m :: B) (a + VPlaceWeight m.v.2 * m.d) X := by
  refine tape_opt_of_nested t hV h.1 fun Y hy k => ?_
  rcases k with k | k
  · rw [tape_deg_cons_of_ge t hV (subset_closure h.1) hm hle B,
      tape_deg_cons_of_ge t hV (subset_closure hy) hm (hle.trans k) B]
    linear_combination tape_opt_bound t hV h hy
  · have hrel := tape_le_rel_deg_append t hV (subset_closure hy) (subset_closure h.1) k [m] B
    simp only [List.singleton_append, scHistCost_cons, scHistCost_nil, add_zero] at hrel
    linear_combination tape_opt_bound t hV h hy + hrel

theorem tape_sec_cons_of_le (hV : t.Valid) {m : Move D.K t.Cut} {X : t.Cut}
    (hm : t.Small m.X) (hle : X ≤ m.X) (B : t.Hist) :
    t.sec (m :: B) X = t.sec B X := by
  funext w
  exact le_antisymm
    (inf_le_inf (hV.sol_anti m B w) le_rfl)
    (le_inf ((tape_sec_mono t B hle w).trans (hV.sol_cons hm B w)) inf_le_right)

theorem tape_opt_sec_eq (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : w ≤ s) :
    t.sec B X w = t.sol B w := by
  have hs : t.sec B X s = t.sol B s :=
    eq_of_len_eq (tape_sec_le_sol t B X s)
      ((tape_len_sec_opt t hV B h le_rfl).trans h.2)
  have hpr : (S.send 1 w s).comap (t.sec B X s) = t.sec B X w := by
    change (S.send 1 w s).comap (t.sol B s ⊓ t.sat X s) = t.sol B w ⊓ t.sat X w
    have h1ne : (1 : D.R) ≠ 0 := fun he => by
      letI := D.field; letI := D.idx; letI := D.ne
      exact op_scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := NSA.Hy D.K))
        (by rw [op_scalar_one, he])
    letI := D.field; letI := D.numberField; letI := D.idx; letI := D.fits; letI := D.ne
    rw [Hom.comap_inf, hV.prefixClosed_sol B hw,
      hV.comap_sat_scalar (op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large (S := D.S) (n := D.n))).1
        (script_scalar_one D) h1ne (script_wc_one hw)]
  rw [← hpr, hs, hV.prefixClosed_sol B hw]

theorem tape_opt_mono (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X Y : t.Cut}
    (h : t.Opt B s X) (k : t.Opt B w Y) (hw : s < w) : X ≤ Y := by
  have hd := hV.delay_good B
  have hinf := hd.inf h.1 k.1
  have hsup := hd.sup h.1 k.1
  have hlen : len (X ⊓ Y) + len (X ⊔ Y) = len X + len Y := len_val X Y
  have hsupd := hd.super h.1 k.1
  have hbs := hd.bound hsup w
  have hbi := hd.bound hinf s
  have h1 : (w - s) * (len (X ⊓ Y) - len X) ≥ 0 := by
    have hsw : s * len (X ⊓ Y) + s * len (X ⊔ Y) = s * len X + s * len Y := by
      have := congrArg (s * ·) hlen; linarith
    have hww : w * len (X ⊓ Y) + w * len (X ⊔ Y) = w * len X + w * len Y := by
      have := congrArg (w * ·) hlen; linarith
    have he1 : (t.delay B).deg X + s * len X = (t.delay B).value s := h.2
    have he2 : (t.delay B).deg Y + w * len Y = (t.delay B).value w := k.2
    linarith
  have h2 : len X ≤ len (X ⊓ Y) :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (sub_pos.mpr hw))
  exact (eq_of_len_eq inf_le_left (le_antisymm (len_mono inf_le_left) h2)).symm.le.trans inf_le_right

theorem tape_opt_hn_le (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : w < s) : t.hn B w ≤ X :=
  tape_opt_mono t hV (tape_opt_hn t hV B w) h hw

theorem tape_opt_le_hn (hV : t.Valid) {B : t.Hist} {s : ℝ} {X : t.Cut}
    (h : t.Opt B s X) : X ≤ t.hn B s :=
  le_csSup (show BddAbove {Y | t.Opt B s Y} from ⟨⊤, fun _ _ => le_top⟩) h

theorem tape_sol_growth (hV : t.Valid) (B : t.Hist) :
    Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)) := by
  simpa only [tape_sec_top, tape_len_top t hV, mul_one] using
    hV.sec_growth B (tape_small_top t hV)

theorem tape_prefix_tendsto_comap {T U : S.Sections} (h : S.PrefixClosed T)
    (k : Tendsto (fun w => dist (U w) (T w)) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun w => (S.send 1 v w).comap (U w)) atTop (𝓝 (T v)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k)
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [← h hw]
  exact Hom.dist_comap_le ..

end Conjectures.Bsd.FsRebuildFixed.TapeExtra

end

end FR06aTapeExtra

section FR05eBinCounts

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/{Counts,Stock}.lean`).

Complete `BinFull` section lengths, degree bounds, optimizer preservation,
`hit`, and `stock`/`sect` quotient space lemmas anchored directly on
`Conjectures.Bsd.ShaOpsSweetspotV2.BinFull` and `ShowCurtain.TapeProfile`.
Zero `p283`, zero `ShowTheory`, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.BinCounts

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.TapeExtra

section Counts

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} (b : BinFull S)

private theorem adm_of_fine {X : S.tape.Cut} (h : S.Fine X) : S.tape.Adm X :=
  S.tie.adm h.good

private theorem valid_fine_hn {B : S.tape.Hist} (h : FoldedValidFull S B) (w : ℝ) :
    S.Fine (S.tape.hn B w) :=
  ⟨S.tie.good_hn h.active (FoldedValidFull.good h) w, (tape_opt_hn S.tape S.tape_valid B w).1⟩

theorem score_hi_nil : -(b.δ * b.mass) ≤ b.score [] b.hi := by
  simp only [BinFull.score, BinFull.mass, BinFull.wt, List.nil_append]
  linear_combination tape_opt_bound S.tape S.tape_valid b.opt_hi b.fine_lo.small

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem binFine_score_nil_nonpos (hx : b.Fine X) : b.score [] X ≤ 0 := by
  simp only [BinFull.score, BinFull.wt, List.nil_append]
  linear_combination tape_opt_bound S.tape S.tape_valid b.opt_lo hx.cut.small

theorem binGood_score_le (hx : b.Good X) (B : S.tape.Hist) :
    b.score B X ≤ b.score [] X := by
  have h := tape_rel_deg_append_le S.tape S.tape_valid (adm_of_fine b.fine_lo) (S.tie.adm hx.cut) hx.lo B b.H
  simp only [BinFull.score, List.nil_append]
  linarith

theorem binFine_score_nonpos (hx : b.Fine X) (B : S.tape.Hist) :
    b.score B X ≤ 0 :=
  (binGood_score_le (binFine_good hx) B).trans (binFine_score_nil_nonpos hx)

theorem binGood_score_lower (hx : b.Good X) (B : S.tape.Hist) :
    b.score [] X - scHistCost S.tape B * b.wt X ≤ b.score B X := by
  simp only [BinFull.score, BinFull.wt, List.nil_append]
  linear_combination tape_le_rel_deg_append S.tape S.tape_valid
    (adm_of_fine b.fine_lo) (S.tie.adm hx.cut) hx.lo B b.H

theorem score_hi_cons (hm : b.Good m.X) (B : S.tape.Hist) :
    b.score (m :: B) b.hi =
      b.score B b.hi - (VPlaceWeight m.v.2 * m.d) * (b.mass - b.wt m.X) := by
  unfold BinFull.score BinFull.mass BinFull.wt
  rw [List.cons_append,
    tape_deg_cons_of_le S.tape S.tape_valid (adm_of_fine b.fine_lo) (S.tie.adm hm.cut) hm.lo (B ++ b.H),
    tape_deg_cons_of_ge S.tape S.tape_valid (adm_of_fine b.fine_hi) (S.tie.adm hm.cut) hm.hi (B ++ b.H)]
  ring

theorem binCount_nonneg (hx : b.lo ≤ X) (B : S.tape.Hist) (w : ℝ) :
    0 ≤ b.count B X w :=
  count_nonneg b hx B w (fun h => tape_sec_mono S.tape (B ++ b.H) h (b.a + w))

theorem binCount_le_value (hx : X ≤ b.hi) (B : S.tape.Hist) (w : ℝ) :
    b.count B X w ≤ b.value B w :=
  count_le_value b hx B w (fun h => tape_sec_mono S.tape (B ++ b.H) h (b.a + w))

theorem binValue_nonneg (b : BinFull S) (B : S.tape.Hist) (w : ℝ) :
    0 ≤ b.value B w :=
  binCount_nonneg b.le B w

theorem binValid_opt_lo (k : b.Valid B) : S.tape.Opt (B ++ b.H) b.a b.lo := by
  induction B with
  | nil => exact b.opt_lo
  | cons m B ih =>
    rw [List.cons_append]
    exact tape_opt_cons_le S.tape S.tape_valid (ih (binValid_tail k))
      (adm_of_fine (binValid_head k).cut) (binValid_head k).lo

theorem binValid_opt_hi (k : b.Valid B) :
    S.tape.Opt (B ++ b.H) (b.a + b.δ + scHistCost S.tape B) b.hi := by
  induction B with
  | nil => simpa [scHistCost] using b.opt_hi
  | cons m B ih =>
    rw [List.cons_append, scHistCost_cons, add_comm (VPlaceWeight m.v.2 * m.d), ← add_assoc]
    exact tape_opt_cons_ge S.tape S.tape_valid (ih (binValid_tail k))
      (adm_of_fine (binValid_head k).cut) (binValid_head k).hi

theorem binValid_sec_lo (k : b.Valid B) :
    S.tape.sec (B ++ b.H) b.lo = S.tape.sec b.H b.lo := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [List.cons_append,
      tape_sec_cons_of_le S.tape S.tape_valid (binValid_head k).cut.small (binValid_head k).lo (B ++ b.H),
      ih (binValid_tail k)]

theorem binValid_count_zero (k : b.Valid B) (hx : b.lo ≤ X) {w : ℝ} (hw : w ≤ 0) :
    b.count B X w = 0 := by
  refine le_antisymm ?_ (binCount_nonneg hx B w)
  rw [BinFull.count,
    tape_opt_sec_eq S.tape S.tape_valid (binValid_opt_lo k) (by linarith : b.a + w ≤ b.a)]
  exact sub_nonpos.mpr (len_mono (tape_sec_le_sol S.tape (B ++ b.H) X (b.a + w)))

theorem binValid_count_slope (k : b.Valid B) (hx : b.Fine X) {v w : ℝ}
    (hv : 0 ≤ v) (h : v ≤ w) :
    b.count B X w ≤ b.count B X v + (w - v) * b.wt X := by
  rw [BinFull.count, BinFull.count, BinFull.wt,
    tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_lo k) (by linarith : b.a ≤ b.a + w),
    tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_lo k) (by linarith : b.a ≤ b.a + v)]
  linear_combination S.tape_valid.len_sec_le (B ++ b.H) hx.cut.small
    (show b.a + v ≤ b.a + w by linarith)

theorem binValid_count_upper (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    b.count B X w ≤ max w 0 * b.wt X := by
  rcases le_total 0 w with h | h
  · simpa [max_eq_left h, binValid_count_zero k hx.lo le_rfl] using
      binValid_count_slope k hx le_rfl h
  · rw [binValid_count_zero k hx.lo h, max_eq_right h, zero_mul]

theorem binValid_count_lower (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    b.score B X + max w 0 * b.wt X ≤ b.count B X w := by
  rcases le_total 0 w with h | h
  · unfold BinFull.score BinFull.wt
    rw [max_eq_left h, BinFull.count,
      tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_lo k) (by linarith : b.a ≤ b.a + w)]
    linear_combination tape_le_len_sec S.tape S.tape_valid (B ++ b.H) hx.cut.small (b.a + w)
  · rw [max_eq_right h, zero_mul, add_zero]
    exact (binFine_score_nonpos hx B).trans (binCount_nonneg hx.lo B w)

theorem binValid_value_upper (k : b.Valid B) (w : ℝ) :
    b.value B w ≤ max w 0 * b.mass :=
  binValid_count_upper k (fine_high b) w

theorem binValid_value_zero (k : b.Valid B) {w : ℝ} (hw : w ≤ 0) :
    b.value B w = 0 :=
  binValid_count_zero k b.le hw

theorem binValid_value_final (k : b.Valid B) {w : ℝ}
    (hw : b.δ + scHistCost S.tape B ≤ w) :
    b.value B w = b.score B b.hi + w * b.mass := by
  have hw0 : 0 ≤ w := (add_nonneg b.δ_nonneg (scHistCost_nonneg S.tape B)).trans hw
  unfold BinFull.value BinFull.count BinFull.score BinFull.mass BinFull.wt
  rw [tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_hi k) (by linarith),
    tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_lo k) (by linarith)]
  ring

theorem binValid_hit (k : b.Valid B) {w : ℝ} (hw : 0 ≤ w) :
    ∃ X, b.Fine X ∧ b.value B w = b.score B X + w * b.wt X ∧
      S.tape.sec (B ++ b.H) X (b.a + w) = S.tape.sec (B ++ b.H) b.hi (b.a + w) := by
  rcases le_or_gt (b.δ + scHistCost S.tape B) w with h | h
  · exact ⟨_, fine_high b, binValid_value_final k h, rfl⟩
  · have l : b.a ≤ b.a + w := by linarith
    have u : b.a + w < b.a + b.δ + scHistCost S.tape B := by linarith
    have hlo : b.lo ≤ S.tape.hn (B ++ b.H) (b.a + w) :=
      (tape_opt_le_hn S.tape S.tape_valid (binValid_opt_lo k)).trans
        (tape_hn_mono S.tape S.tape_valid (B ++ b.H) l)
    have hhi : S.tape.hn (B ++ b.H) (b.a + w) ≤ b.hi :=
      tape_opt_hn_le S.tape S.tape_valid (binValid_opt_hi k) u
    refine ⟨_, ⟨hlo, hhi, valid_fine_hn (binValid_append k) (b.a + w)⟩, ?_, ?_⟩
    · rw [BinFull.value, BinFull.count,
        tape_opt_sec_eq S.tape S.tape_valid (binValid_opt_hi k) u.le,
        tape_len_sec_opt S.tape S.tape_valid (B ++ b.H) (binValid_opt_lo k) l,
        ← (tape_opt_hn S.tape S.tape_valid (B ++ b.H) (b.a + w)).2,
        BinFull.score, BinFull.wt]
      ring
    · rw [tape_opt_sec_eq S.tape S.tape_valid (binValid_opt_hi k) u.le,
        tape_opt_sec_eq S.tape S.tape_valid (tape_opt_hn S.tape S.tape_valid (B ++ b.H) (b.a + w)) le_rfl]

theorem value_nil_lower (b : BinFull S) (w : ℝ) :
    max w 0 * b.mass - b.δ * b.mass ≤ b.value [] w := by
  have h1 := score_hi_nil b
  have h2 := binValid_count_lower (valid_nil b) (fine_high b) w
  change b.score [] b.hi + max w 0 * b.mass ≤ b.value [] w at h2
  linarith

end Counts

end Conjectures.Bsd.FsRebuildFixed.BinCounts

end

end FR05eBinCounts

section FR05fPackLimits

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/{Inside,Limits}.lean`).

Complete `PackFull` limit section lengths, degrees, counts, asymptotes, and
`hit` theorem using weighted `histCost` (`VPlaceWeight m.v.2 * m.d`), anchored
directly on `Conjectures.Bsd.ShaOpsSweetspotV2.PackFull`. Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackLimitsFull

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.BinCounts
open Conjectures.Bsd.FsRebuildFixed.TapeExtra

section Limits

variable {D : Script} [TapeTheoryFull] (P : PackFull D)

def moveWtCost {K : Type} {X : Type*} [Field K] (m : Move K X) : ℝ :=
  VPlaceWeight m.v.2 * m.d

def histWtCost {K : Type} {X : Type*} [Field K] (B : History K X) : ℝ :=
  (B.map moveWtCost).sum

@[simp] theorem histWtCost_nil {K : Type} {X : Type*} [Field K] :
    histWtCost ([] : History K X) = 0 := rfl

@[simp] theorem histWtCost_cons {K : Type} {X : Type*} [Field K] (m : Move K X) (B : History K X) :
    histWtCost (m :: B) = moveWtCost m + histWtCost B := rfl

theorem histWtCost_run (B : P.Hist) (i : P.I) :
    scHistCost (P.S i.1).tape (P.run B i) = histWtCost B := by
  unfold scHistCost histWtCost moveWtCost PackFull.run History.instCut
  simp [List.map_map, Function.comp_def]

def length (X : P.Cuts) : ℝ := (scale P).score fun i => (P.b i).wt (X i)

def degree (B : P.Hist) (X : P.Cuts) : ℝ :=
  (scale P).score fun i => (P.b i).score (P.run B i) (X i)

def count (B : P.Hist) (X : P.Cuts) (w : ℝ) : ℝ :=
  (scale P).score fun i => (P.b i).count (P.run B i) (X i) w

@[simp] theorem length_hi : length P P.hi = 1 :=
  Reads.score (scale P) (reads_mass P)

variable {P} {X Y : P.Cuts} {B : P.Hist} {m : Move D.K P.Cuts}

theorem reads_congr {I : Type} {sc : ScoreScale I} {x y : I → ℝ} {a : ℝ}
    (h : sc.Reads x a) (he : ∀ i, x i = y i) : sc.Reads y a :=
  (show x = y from funext he) ▸ h

theorem reads_congr' {I : Type} {sc : ScoreScale I} {x y : I → ℝ} {a : ℝ}
    (h : sc.Reads x a) (he : ∀ᶠ i in sc.filter, x i = y i) : sc.Reads y a := by
  change Tendsto (sc.total y) sc.ultra (𝓝 a)
  change Tendsto (sc.total x) sc.ultra (𝓝 a) at h
  change ∀ᶠ n in sc.ultra, ∀ i ∈ sc.row n, x i = y i at he
  refine h.congr' (he.mono fun n hn => ?_)
  exact Finset.sum_congr rfl fun i hi => congrArg (sc.wt i * ·) (hn i hi)

theorem reads_unique {I : Type} {sc : ScoreScale I} {x : I → ℝ} {a b : ℝ}
    (ha : sc.Reads x a) (hb : sc.Reads x b) : a = b :=
  (Reads.score sc ha).symm.trans (Reads.score sc hb)

theorem bounded_good (h : P.Bounded X) : P.Good X :=
  fun i => binFine_good (h.fine i)

theorem good_rank (h : P.Good X) :
    (scale P).Reads (fun i => (P.b i).wt (X i)) (length P X) := by
  have hb : (scale P).Bound (fun i => (P.b i).wt (X i)) :=
    Bound.mono (scale P) (Reads.bound (scale P) (reads_mass P))
      (fun i => binGood_wt_nonneg (h i))
      (fun i => binGood_wt_le (h i))
  obtain ⟨a, ha⟩ := Bound.reads (scale P) hb
  have he : length P X = a := Reads.score (scale P) ha
  exact he.symm ▸ ha

theorem bounded_reads0 (h : P.Bounded X) :
    (scale P).Reads (fun i => (P.b i).score [] (X i)) (degree P [] X) := by
  have hb : (scale P).Bound (fun i => (P.b i).score [] (X i)) :=
    (bound_iff_of_nonpos P (fun i => binFine_score_nil_nonpos (h.fine i))).mpr h.bound
  obtain ⟨a, ha⟩ := Bound.reads (scale P) hb
  have he : degree P [] X = a := Reads.score (scale P) ha
  exact he.symm ▸ ha

theorem bounded_reads (h : P.Bounded X) (B : P.Hist) :
    (scale P).Reads (fun i => (P.b i).score (P.run B i) (X i)) (degree P B X) := by
  have ha := Reads.bound (scale P)
    (Reads.sub (scale P) (bounded_reads0 h) (Reads.const_mul (scale P) (good_rank (bounded_good h)) (histWtCost B)))
  have hb : (scale P).Bound (fun i => (P.b i).score (P.run B i) (X i)) :=
    Bound.between (scale P) ha (bound_zero (scale P))
      (fun i => by
        have hl := binGood_score_lower (bounded_good h i) (P.run B i)
        rw [histWtCost_run P B i] at hl
        exact hl)
      (fun i => binFine_score_nonpos (h.fine i) (P.run B i))
  obtain ⟨a, hre⟩ := Bound.reads (scale P) hb
  have he : degree P B X = a := Reads.score (scale P) hre
  exact he.symm ▸ hre

theorem bounded_of_lower (hx : ∀ i, (P.b i).Fine (X i))
    {f : P.I → ℝ} (hf : (scale P).Bound f)
    (hl : ∀ i, f i ≤ (P.b i).score [] (X i)) :
    P.Bounded X := by
  have hn : ∀ i, (P.b i).score [] (X i) ≤ 0 := fun i => binFine_score_nil_nonpos (hx i)
  exact ⟨hx, (bound_iff_of_nonpos P hn).mp (Bound.between (scale P) hf (bound_zero (scale P)) hl hn)⟩

theorem bounded_lo (P : PackFull D) : P.Bounded P.lo :=
  bounded_of_lower (fun i => fine_low (P.b i)) (bound_zero (scale P))
    (fun i => (score_lo (P.b i) []).ge)

theorem bounded_hi (P : PackFull D) : P.Bounded P.hi :=
  bounded_of_lower (fun i => fine_high (P.b i))
    (Bound.neg (scale P) (Reads.bound (scale P) (reads_mesh P)))
    (fun i => score_hi_nil (P.b i))

theorem degree_nil_hi (P : PackFull D) : degree P [] P.hi = 0 := by
  have h := bounded_reads0 (bounded_hi P)
  refine le_antisymm
    (Reads.le (scale P) h (reads_zero (scale P)) (fun i => binFine_score_nil_nonpos (fine_high (P.b i)))) ?_
  have hneg : (scale P).Reads (fun i => -((P.b i).δ * (P.b i).mass)) 0 := by
    have hr := Reads.const_mul (scale P) (reads_mesh P) (-1)
    rw [mul_zero] at hr
    exact reads_congr hr fun _ => by ring
  exact Reads.le (scale P) hneg h (fun i => score_hi_nil (P.b i))

theorem degree_cons_hi (hm : P.Good m.X) (B : P.Hist) :
    degree P (m :: B) P.hi = degree P B P.hi - moveWtCost m * (1 - length P m.X) := by
  have h1 := Reads.sub (scale P) (bounded_reads (bounded_hi P) B)
    (Reads.const_mul (scale P) (Reads.sub (scale P) (reads_mass P) (good_rank hm)) (moveWtCost m))
  have h2 : (scale P).Reads (fun i => (P.b i).score (P.run (m :: B) i) (P.b i).hi)
      (degree P B P.hi - moveWtCost m * (1 - length P m.X)) :=
    reads_congr h1 fun i => by
      have hs := (score_hi_cons (m := { v := m.v, d := m.d, X := m.X i, nonneg := m.nonneg }) (hm i) (P.run B i)).symm
      simpa [moveWtCost, PackFull.run, PackFull.hi, History.instCut] using hs
  exact reads_unique (bounded_reads (bounded_hi P) (m :: B)) h2

theorem valid_reads (h : P.Valid B) (hx : P.Good X) (w : ℝ) :
    (scale P).Reads (fun i => (P.b i).count (P.run B i) (X i) w) (count P B X w) := by
  have hb := Bound.mono (scale P) (Reads.bound (scale P) (Reads.const_mul (scale P) (reads_mass P) (max w 0)))
    (fun i => binCount_nonneg (hx i).lo (P.run B i) w)
    (fun i => (binCount_le_value (hx i).hi (P.run B i) w).trans (binValid_value_upper (pack_valid_run P h i) w))
  obtain ⟨a, ha⟩ := Bound.reads (scale P) hb
  have he : count P B X w = a := Reads.score (scale P) ha
  exact he.symm ▸ ha

theorem valid_reads_hi (h : P.Valid B) (w : ℝ) :
    (scale P).Reads (fun i => (P.b i).value (P.run B i) w) (count P B P.hi w) :=
  valid_reads h (pack_good_hi P) w

theorem valid_count_hi (h : P.Valid B) {w : ℝ} (hw : histWtCost B < w) :
    count P B P.hi w = degree P B P.hi + w := by
  refine reads_unique (valid_reads_hi h w) ?_
  have hsum := Reads.add (scale P) (bounded_reads (bounded_hi P) B)
    (Reads.const_mul (scale P) (reads_mass P) w)
  rw [mul_one] at hsum
  refine reads_congr' hsum ?_
  refine (fine_mesh P (sub_pos.mpr hw)).mono fun i hi => ?_
  have hfinal := binValid_value_final (pack_valid_run P h i) (w := w)
    (by rw [histWtCost_run P B i]; linarith)
  change (P.b i).score (P.run B i) (P.b i).hi + w * (P.b i).mass = (P.b i).value (P.run B i) w
  exact hfinal.symm

theorem valid_lower (h : P.Valid B) (hx : P.Bounded X) (w : ℝ) :
    degree P B X + max w 0 * length P X ≤ count P B X w :=
  Reads.le (scale P)
    (Reads.add (scale P) (bounded_reads hx B) (Reads.const_mul (scale P) (good_rank (bounded_good hx)) (max w 0)))
    (valid_reads h (bounded_good hx) w)
    (fun i => binValid_count_lower (pack_valid_run P h i) (hx.fine i) w)

theorem valid_upper (h : P.Valid B) (hx : P.Bounded X) (w : ℝ) :
    count P B X w ≤ max w 0 * length P X :=
  Reads.le (scale P)
    (valid_reads h (bounded_good hx) w)
    (Reads.const_mul (scale P) (good_rank (bounded_good hx)) (max w 0))
    (fun i => binValid_count_upper (pack_valid_run P h i) (hx.fine i) w)

theorem valid_slope (h : P.Valid B) (hx : P.Bounded X) {v w : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) :
    count P B X w ≤ count P B X v + (w - v) * length P X :=
  Reads.le (scale P)
    (valid_reads h (bounded_good hx) w)
    (Reads.add (scale P) (valid_reads h (bounded_good hx) v)
      (Reads.const_mul (scale P) (good_rank (bounded_good hx)) (w - v)))
    (fun i => binValid_count_slope (pack_valid_run P h i) (hx.fine i) hv hw)

theorem valid_asymptote (h : P.Valid B) (hx : P.Bounded X) :
    ∃ r : ℝ, Tendsto (fun w => count P B X w - w * length P X) atTop (𝓝 r) := by
  let f (w : ℝ) := count P B X w - w * length P X
  let g (w : ℝ) := f (max w 0)
  have bound : BddBelow (Set.range g) := by
    refine ⟨degree P B X, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hl := valid_lower h hx (max w 0)
    rw [max_eq_left (le_max_right w 0)] at hl
    dsimp only [g, f]
    linarith
  have anti : Antitone g := by
    intro x y le
    have k := valid_slope h hx (le_max_right x 0) (max_le_max le (le_refl 0))
    dsimp only [g, f]
    linear_combination k
  refine ⟨_, (tendsto_atTop_ciInf anti bound).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with w hw
  simp [g, f, max_eq_left hw]

theorem valid_hit (h : P.Valid B) {w : ℝ} (hw : 0 ≤ w) :
    ∃ X, P.Bounded X ∧
      count P B P.hi w = degree P B X + w * length P X ∧
      count P B X w = count P B P.hi w := by
  choose X hx e sec using fun i => binValid_hit (pack_valid_run P h i) hw
  have g : P.Good X := fun i => binFine_good (hx i)
  have bd : P.Bounded X := by
    refine bounded_of_lower hx
      (Bound.neg (scale P) (Reads.bound (scale P) (Reads.const_mul (scale P) (good_rank g) w))) ?_
    intro i
    refine le_trans ?_ (binGood_score_le (g i) (P.run B i))
    have hnn := binValue_nonneg (P.b i) (P.run B i) w
    linarith [e i]
  have hr1 : (scale P).Reads (fun i => (P.b i).score (P.run B i) (X i) + w * (P.b i).wt (X i))
      (count P B P.hi w) := reads_congr (valid_reads_hi h w) e
  have hr2 := Reads.add (scale P) (bounded_reads bd B) (Reads.const_mul (scale P) (good_rank g) w)
  have hr3 : (scale P).Reads (fun i => (P.b i).count (P.run B i) (X i) w) (count P B P.hi w) :=
    reads_congr (valid_reads_hi h w) fun i => by
      simp only [BinFull.value, BinFull.count, sec]
  exact ⟨X, bd, reads_unique hr1 hr2, reads_unique (valid_reads h g w) hr3⟩

theorem count_nil (P : PackFull D) (w : ℝ) : count P [] P.hi w = max w 0 := by
  have l := valid_lower (pack_valid_nil P) (bounded_hi P) w
  have u := valid_upper (pack_valid_nil P) (bounded_hi P) w
  rw [degree_nil_hi P, length_hi P, zero_add, mul_one] at l
  rw [length_hi P, mul_one] at u
  exact le_antisymm u l

end Limits

end Conjectures.Bsd.FsRebuildFixed.PackLimitsFull

end

end FR05fPackLimits

section FR01fOpRename

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/Rename.lean`).

Change of gate alphabet (`opRename`, `rename_zero`, `rename_add`, `rename_mul`,
`rename_one`, `rename_gate`, `rename_scalar`, `rename_pure`, `Supported.rename`,
`FiniteSupport.rename`, `Integral.rename`, `logHouse_rename_le`, `cost_rename`,
`Good.rename`, `Rat.rename`). Zero `p283`, zero `ShowTheory`, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpRename

open Classical
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.FsRebuildFixed.OpExt

section Rename

variable {S : Obj.{0}} {K G H : Type} [Field K] [Group G] [Group H] [HIdx S]

/-- Pure-germ change of gate alphabet on `Op S K G`. -/
def opRename (f : G →* H) (A : Op S K G) : Op S K H := by
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  let r := pm.choose
  let av := pm.choose_spec.choose
  let d := pay r.stage (fun k => (av k).map (MonoidAlgebra.mapDomain f))
  have hd : tok d = (opObj S K H).token := (tok_pay ..).trans (by
    rw [g_reidx r (fun k => Matrix ((obj_single_tok S).choose_spec.choose k)
      ((obj_single_tok S).choose_spec.choose k) (MonoidAlgebra K H)), ← op_tok_eq S K H])
  exact fromPayload (opObj S K H) d hd

theorem opRename_pay (f : G →* H) {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    pay r.stage (fun k => (av k).map (MonoidAlgebra.mapDomain f)) = payload (opRename f A) := by
  unfold opRename
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  have hdtok : tok (pay pm.choose.stage (fun k => (pm.choose_spec.choose k).map (MonoidAlgebra.mapDomain f))) =
      (opObj S K H).token := (tok_pay ..).trans (by
    rw [g_reidx pm.choose (fun k => Matrix ((obj_single_tok S).choose_spec.choose k)
      ((obj_single_tok S).choose_spec.choose k) (MonoidAlgebra K H)), ← op_tok_eq S K H])
  have heq : pay pm.choose.stage (fun k => (pm.choose_spec.choose k).map (MonoidAlgebra.mapDomain f)) =
      payload (opRename f A) := by
    unfold opRename
    exact (payload_fromPayload (I := opObj S K H) _ hdtok).symm
  refine Eq.trans ?_ heq
  let jt := r.stage.joint pm.choose.stage
  let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left r.stage pm.choose.stage)
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right r.stage pm.choose.stage)
  have h1 := op_reidx_pay ha q1
  have h2 := op_reidx_pay pm.choose_spec.choose_spec q2
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r (q1 k)) =
      (obj_single_tok S).choose_spec.choose (pm.choose (q2 k)) := by
    apply geq.mp
    calc NSA.GermKit.g jt (fun k => (obj_single_tok S).choose_spec.choose (r (q1 k)))
        = NSA.GermKit.g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
          g_reidx q1 (fun k => (obj_single_tok S).choose_spec.choose (r k))
      _ = S.token := (g_reidx r (fun k => (obj_single_tok S).choose_spec.choose k)).trans (elem_tok_rep S).symm
      _ = NSA.GermKit.g pm.choose.stage (fun k => (obj_single_tok S).choose_spec.choose (pm.choose k)) :=
          (elem_tok_rep S).trans (g_reidx pm.choose (fun k => (obj_single_tok S).choose_spec.choose k)).symm
      _ = NSA.GermKit.g jt (fun k => (obj_single_tok S).choose_spec.choose (pm.choose (q2 k))) :=
          (g_reidx q2 (fun k => (obj_single_tok S).choose_spec.choose (pm.choose k))).symm
  have hpeq : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r (q1 k))) (MonoidAlgebra K G), av (q1 k)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k)))
          ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k))) (MonoidAlgebra K G),
        pm.choose_spec.choose (q2 k)⟩ := by
    apply geq.mp; exact h1.trans h2.symm
  have hmap : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r (q1 k))) (MonoidAlgebra K H),
        (av (q1 k)).map (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k)))
          ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k))) (MonoidAlgebra K H),
        (pm.choose_spec.choose (q2 k)).map (MonoidAlgebra.mapDomain f)⟩ := by
    filter_upwards [hα, hpeq] with k hαk hpk
    have aux : ∀ (β γ : Type) (h : β = γ)
        (m1 : Matrix β β (MonoidAlgebra K G)) (m2 : Matrix γ γ (MonoidAlgebra K G)),
        (⟨Matrix β β (MonoidAlgebra K G), m1⟩ : D.{0}) = ⟨Matrix γ γ (MonoidAlgebra K G), m2⟩ →
        (⟨Matrix β β (MonoidAlgebra K H), m1.map (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
        ⟨Matrix γ γ (MonoidAlgebra K H), m2.map (MonoidAlgebra.mapDomain f)⟩ := by
      rintro β _ rfl m1 m2 hm
      have : m1 = m2 := by cases hm; rfl
      subst this; rfl
    exact aux _ _ hαk _ _ hpk
  have hq1 := pay_reidx q1 (fun k => (av k).map (MonoidAlgebra.mapDomain f))
  have hq2 := pay_reidx q2 (fun k => (pm.choose_spec.choose k).map (MonoidAlgebra.mapDomain f))
  exact hq1.symm.trans ((geq.mpr hmap).trans hq2)

@[simp] theorem opRename_zero (f : G →* H) : opRename f (0 : Op S K G) = 0 := by
  let r : Reidx (obj_single_tok S).choose := Reidx.grow le_rfl
  refine op_eq_of_pay (opRename_pay f (op_zero_pay r)) (op_zero_pay r)
    (Filter.Eventually.of_forall fun _ => ?_)
  apply Matrix.ext; intro i j
  exact MonoidAlgebra.mapDomain_zero _

theorem opRename_add (f : G →* H) (A B : Op S K G) :
    opRename f (A + B) = opRename f A + opRename f B := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  refine op_eq_of_pay (opRename_pay f (op_add_pay ha hb))
    (op_add_pay (opRename_pay f ha) (opRename_pay f hb))
    (Filter.Eventually.of_forall fun k => ?_)
  apply Matrix.ext; intro i j
  exact MonoidAlgebra.mapDomain_add ..

private theorem mat_map_mul_aux {α K G H : Type} [Field K] [Group G] [Group H]
    (hf : Fintype α) (f : G →* H) (A B : Matrix α α (MonoidAlgebra K G)) :
    ((@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _) A B).map
      (MonoidAlgebra.mapDomain f)) =
    (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _)
      (A.map (MonoidAlgebra.mapDomain f)) (B.map (MonoidAlgebra.mapDomain f))) := by
  let _ : Fintype α := hf
  exact Matrix.map_mul (f := MonoidAlgebra.mapDomainRingHom K f)

theorem opRename_mul (f : G →* H) (A B : Op S K G) :
    opRename f (A * B) = opRename f A * opRename f B := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hm := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd ha' hb'
  have hm2 := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd
    (opRename_pay f ha') (opRename_pay f hb')
  exact op_eq_of_pay (opRename_pay f hm) hm2
    (Filter.Eventually.of_forall fun k => mat_map_mul_aux (fv (qd k)) f _ _)

private theorem diag_map_single_aux {α K G H : Type} [Field K] [Group G] [Group H]
    (d : DecidableEq α) (f : G →* H) (g₀ : G) (c : K) :
    ((@Matrix.diagonal α (MonoidAlgebra K G) d _ (fun _ => MonoidAlgebra.single g₀ c)).map
      (MonoidAlgebra.mapDomain f)) =
    @Matrix.diagonal α (MonoidAlgebra K H) d _ (fun _ => MonoidAlgebra.single (f g₀) c) := by
  let _ : DecidableEq α := d
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · exact MonoidAlgebra.mapDomain_single
  · exact MonoidAlgebra.mapDomain_zero _

@[simp] theorem opRename_gate (f : G →* H) (g₀ : G) :
    opRename f (Op.gate (S := S) (K := K) g₀) = Op.gate (f g₀) := by
  obtain ⟨r1, fv1, dv1, _, hd1, hg1⟩ := op_gate_pay (S := S) (K := K) (G := G) g₀
  obtain ⟨r2, fv2, dv2, _, hd2, hg2⟩ := op_gate_pay (S := S) (K := K) (G := H) (f g₀)
  let jt := r1.stage.joint r2.stage
  let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left r1.stage r2.stage)
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right r1.stage r2.stage)
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r1 (q1 k)) =
      (obj_single_tok S).choose_spec.choose (r2 (q2 k)) := by
    apply geq.mp
    calc NSA.GermKit.g jt (fun k => (obj_single_tok S).choose_spec.choose (r1 (q1 k)))
        = NSA.GermKit.g r1.stage (fun k => (obj_single_tok S).choose_spec.choose (r1 k)) :=
          g_reidx q1 (fun k => (obj_single_tok S).choose_spec.choose (r1 k))
      _ = S.token := (g_reidx r1 (fun k => (obj_single_tok S).choose_spec.choose k)).trans (elem_tok_rep S).symm
      _ = NSA.GermKit.g r2.stage (fun k => (obj_single_tok S).choose_spec.choose (r2 k)) :=
          (elem_tok_rep S).trans (g_reidx r2 (fun k => (obj_single_tok S).choose_spec.choose k)).symm
      _ = NSA.GermKit.g jt (fun k => (obj_single_tok S).choose_spec.choose (r2 (q2 k))) :=
          (g_reidx q2 (fun k => (obj_single_tok S).choose_spec.choose (r2 k))).symm
  have hmat : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r1 (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r1 (q1 k))) (MonoidAlgebra K H),
        (letI := dv1 (q1 k); Matrix.diagonal (fun _ => MonoidAlgebra.single g₀ (1 : K))).map
          (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (r2 (q2 k)))
          ((obj_single_tok S).choose_spec.choose (r2 (q2 k))) (MonoidAlgebra K H),
        letI := dv2 (q2 k); Matrix.diagonal (fun _ => MonoidAlgebra.single (f g₀) (1 : K))⟩ := by
    filter_upwards [hα] with k hαk
    have aux : ∀ (β γ : Type) (h : β = γ) (d1 : DecidableEq β) (d2 : DecidableEq γ),
        (⟨Matrix β β (MonoidAlgebra K H),
          (@Matrix.diagonal β (MonoidAlgebra K G) d1 _ (fun _ => MonoidAlgebra.single g₀ (1 : K))).map
            (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
        ⟨Matrix γ γ (MonoidAlgebra K H),
          @Matrix.diagonal γ (MonoidAlgebra K H) d2 _ (fun _ => MonoidAlgebra.single (f g₀) (1 : K))⟩ := by
      rintro β _ rfl d1 d2
      have : d1 = d2 := Subsingleton.elim _ _
      subst this
      congr 1
      exact diag_map_single_aux d1 f g₀ 1
    exact aux _ _ hαk (dv1 (q1 k)) (dv2 (q2 k))
  exact payload_inj ((op_reidx_pay (opRename_pay f hg1) q1).symm.trans
    ((geq.mpr hmat).trans (op_reidx_pay hg2 q2)))

@[simp] theorem opRename_scalar (f : G →* H) (x : Hy K) :
    opRename f (Op.scalar (S := S) (G := G) x) = Op.scalar (S := S) (G := H) x := by
  obtain ⟨r1, dv1, xv1, hd1, hx1, hs1⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨r2, dv2, xv2, hd2, hx2, hs2⟩ := op_scalar_pay (S := S) (G := H) x
  let jt := r1.stage.joint r2.stage
  let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left r1.stage r2.stage)
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right r1.stage r2.stage)
  have hxe : ∀ᶠ k in base jt, xv1 (q1 k) = xv2 (q2 k) :=
    germ_eq.mp ((germ_reidx q1 xv1).trans (hx1.trans (hx2.symm.trans (germ_reidx q2 xv2).symm)))
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r1 (q1 k)) =
      (obj_single_tok S).choose_spec.choose (r2 (q2 k)) := by
    apply geq.mp
    calc NSA.GermKit.g jt _ = NSA.GermKit.g r1.stage _ := g_reidx q1 _
      _ = S.token := (g_reidx r1 _).trans (elem_tok_rep S).symm
      _ = NSA.GermKit.g r2.stage _ := (elem_tok_rep S).trans (g_reidx r2 _).symm
      _ = NSA.GermKit.g jt _ := (g_reidx q2 _).symm
  have hmat : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r1 (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r1 (q1 k))) (MonoidAlgebra K H),
        (letI := dv1 (q1 k); Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) (xv1 (q1 k)))).map
          (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (r2 (q2 k)))
          ((obj_single_tok S).choose_spec.choose (r2 (q2 k))) (MonoidAlgebra K H),
        letI := dv2 (q2 k); Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : H) (xv2 (q2 k)))⟩ := by
    filter_upwards [hα, hxe] with k hαk hxk
    have aux : ∀ (β γ : Type) (h : β = γ) (d1 : DecidableEq β) (d2 : DecidableEq γ) (c1 c2 : K),
        c1 = c2 →
        (⟨Matrix β β (MonoidAlgebra K H),
          (@Matrix.diagonal β (MonoidAlgebra K G) d1 _ (fun _ => MonoidAlgebra.single (1 : G) c1)).map
            (MonoidAlgebra.mapDomain f)⟩ : D.{0}) =
        ⟨Matrix γ γ (MonoidAlgebra K H),
          @Matrix.diagonal γ (MonoidAlgebra K H) d2 _ (fun _ => MonoidAlgebra.single (1 : H) c2)⟩ := by
      rintro β _ rfl d1 d2 c _ rfl
      have : d1 = d2 := Subsingleton.elim _ _
      subst this
      congr 1
      simp [map_one, diag_map_single_aux d1 f (1 : G) c]
    exact aux _ _ hαk (dv1 (q1 k)) (dv2 (q2 k)) _ _ hxk
  exact payload_inj ((op_reidx_pay (opRename_pay f hs1) q1).symm.trans
    ((geq.mpr hmat).trans (op_reidx_pay hs2 q2)))

theorem opRename_one (f : G →* H) : opRename f (1 : Op S K G) = 1 := by
  rw [← scalar_one (S := S) (K := K) (G := G), opRename_scalar, scalar_one]

theorem opRename_pure {A : Op S K G} (f : G →* G) (h : A.Pure) :
    opRename f A = A := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  have hp := (supported_iff_pay ha).mp h
  refine op_eq_of_pay (opRename_pay f ha) ha (hp.mono fun k hk => ?_)
  apply Matrix.ext; intro i j
  ext gp
  have hsupp : ∀ x ∈ (av k i j).coeff.support, x = 1 := fun x hx =>
    Set.mem_singleton_iff.mp (hk i j x (Finsupp.mem_support_iff.mp hx))
  change (Finsupp.mapDomain f (av k i j).coeff) gp = (av k i j).coeff gp
  rw [show (av k i j).coeff = Finsupp.single 1 ((av k i j).coeff 1) by
    ext x
    rw [Finsupp.single_apply]
    by_cases hx : x = 1
    · subst hx; simp
    · rw [ite_eq_right (Ne.symm hx)]
      by_contra hne
      exact hx (hsupp x (Finsupp.mem_support_iff.mpr hne))]
  rw [Finsupp.mapDomain_single, map_one]

theorem Supported.opRename {A : Op S K G} {s : Set G} (f : G →* H) (h : A.Supported s) :
    (opRename f A).Supported (f '' s) := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  have hs := (supported_iff_pay ha).mp h
  refine (supported_iff_pay (opRename_pay f ha)).mpr (hs.mono fun k hk i j gp hgp => ?_)
  change (Finsupp.mapDomain f (av k i j).coeff) gp ≠ 0 at hgp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hgp))
  exact ⟨x, hk i j x (Finsupp.mem_support_iff.mp hx), rfl⟩

theorem FiniteSupport.opRename {A : Op S K G} (f : G →* H) (h : A.FiniteSupport) :
    (opRename f A).FiniteSupport := by
  obtain ⟨s, hs, hsupp⟩ := h
  exact ⟨f '' s, hs.image f, Supported.opRename f hsupp⟩

theorem Integral.opRename {A : Op S K G} (f : G →* H) (hf : Function.Injective f)
    (h : A.Integral) : (opRename f A).Integral := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (integral_iff_pay (opRename_pay f ha)).mpr (((integral_iff_pay ha).mp h).mono fun k hk i j gp => ?_)
  change IsIntegral ℤ ((Finsupp.mapDomain f (av k i j).coeff) gp)
  by_cases hgp : gp ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hgp
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact hk i j x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hgp]
    exact isIntegral_zero

end Rename

end Conjectures.Bsd.FsRebuildFixed.OpRename

end

end FR01fOpRename

section FR01gOpRenameGood

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/Rename.lean`).

`logHouse_opRename`, `cost_opRename`, `Good.opRename`, and `Rat.opRename`
for injective group homomorphisms `f : G →* H`. Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpRename

open Classical
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

section RenameGood

variable {S : Obj.{0}} {K G H : Type} [Field K] [Group G] [Group H] [HIdx S]

private theorem coeff_mapDomain_bound_iff {α : Type} [NumberField K]
    (f : G →* H) (hf : Function.Injective f)
    (M : Matrix α α (MonoidAlgebra K G)) (c : ℝ) (hc : 0 ≤ c) :
    (∀ i j g (v : Arch K), ‖v (((M.map (MonoidAlgebra.mapDomain f)) i j).coeff g)‖ ≤ Real.exp c) ↔
    (∀ i j x (v : Arch K), ‖v ((M i j).coeff x)‖ ≤ Real.exp c) := by
  constructor
  · intro h i j x v
    have hx := h i j (f x) v
    change ‖v ((Finsupp.mapDomain f (M i j).coeff) (f x))‖ ≤ Real.exp c at hx
    rwa [Finsupp.mapDomain_apply_of_injective hf] at hx
  · intro h i j g v
    change ‖v ((Finsupp.mapDomain f (M i j).coeff) g)‖ ≤ Real.exp c
    by_cases hg : g ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hg
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact h i j x v
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hg, map_zero, norm_zero]
      exact (Real.exp_pos c).le

theorem logHouse_opRename [NumberField K] (f : G →* H) (hf : Function.Injective f)
    (A : Op S K G) : (opRename f A).logHouse = A.logHouse := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  rw [logHouse_eval (opRename_pay f ha), logHouse_eval ha]
  apply germ_eq.mpr
  filter_upwards with k
  congr 1; ext c
  exact and_congr_right fun hc => coeff_mapDomain_bound_iff f hf (av k) c hc

theorem cost_opRename [NumberField K] (f : G →* H) (hf : Function.Injective f)
    (n : Hy ℕ) (A : Op S K G) : (opRename f A).cost n = A.cost n := by
  unfold Op.cost
  rw [logHouse_opRename f hf A]

theorem Good.opRename [NumberField K] {n : Hy ℕ} {A : Op S K G}
    (f : G →* H) (hf : Function.Injective f) (h : Op.Good n A) :
    Op.Good n (opRename f A) :=
  ⟨FiniteSupport.opRename f h.supp,
   Integral.opRename f hf h.integral,
   by rw [logHouse_opRename f hf A]; exact h.bound⟩

theorem Rat.opRename [NumberField K] {n : Hy ℕ} {A : Op S K G}
    (f : G →* H) (hf : Function.Injective f) (h : Op.Rat n A) :
    Op.Rat n (opRename f A) := by
  obtain ⟨x, hx, hg, k⟩ := h
  refine ⟨x, hx, ?_, ?_⟩
  · simpa [opRename_scalar] using Good.opRename f hf hg
  · rw [← opRename_scalar (S := S) (K := K) (G := G) f x, ← opRename_mul]
    exact Good.opRename f hf k

end RenameGood

end Conjectures.Bsd.FsRebuildFixed.OpRename

end

end FR01gOpRenameGood

section FR07aBinRenameStable

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{Bin/Rename.lean, Bin/Stable.lean, Tape/Supported.lean}`).

Branchwise renaming (`scriptRename`), `Supported` stability on tapes, and
`BinFull.Respects.stable_rename*`. Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.BinRename

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.OpRename

/-! ## 1. Branchwise Renaming (`Bin/Rename.lean`) -/

def scriptRename (D : Script) (e : Gate →* Gate) : D.Bop →+* D.Bop where
  toFun T σ := opRename e (T σ)
  map_add' _ _ := funext fun _ => opRename_add ..
  map_mul' _ _ := funext fun _ => opRename_mul ..
  map_zero' := funext fun _ => opRename_zero ..
  map_one' := funext fun _ => opRename_one ..

theorem scriptRename_lift (D : Script) (e : Gate →* Gate) (T : D.R) :
    scriptRename D e (scriptLift D T) = scriptLift D (opRename e T) := rfl

theorem scriptRename_pure (D : Script) (e : Gate →* Gate) {T : D.Bop}
    (h : ∀ σ, (T σ).Pure) : scriptRename D e T = T :=
  funext fun σ => opRename_pure e (h σ)

@[simp] theorem scriptRename_pow (D : Script) (e : Gate →* Gate) (q : Nat.Primes) (d : ℝ) :
    scriptRename D e (scriptLift D (scriptPow D q d)) = scriptLift D (scriptPow D q d) :=
  scriptRename_pure D e fun _ => OpExt.pure_scalar _

@[simp] theorem scriptRename_proj (D : Script) (e : Gate →* Gate) (A : Set D.Br) :
    scriptRename D e (scriptProj D A) = scriptProj D A :=
  scriptRename_pure D e fun σ => by
    classical
    unfold scriptProj
    by_cases hσ : σ ∈ A
    · rw [ite_eq_left hσ]; exact pure_one
    · rw [ite_eq_right hσ]; exact pure_zero

theorem scriptBopRat_rename {D : Script} {e : Gate →* Gate} {T : D.Bop}
    (h : scriptBopRat D T) (he : Function.Injective e) :
    scriptBopRat D (scriptRename D e T) :=
  fun σ => Rat.opRename e he (h σ)

theorem scriptBopBlockConst_rename {D : Script} {e : Gate →* Gate} {T : D.Bop}
    {q : Nat.Primes} {u : FinEmb D.K q}
    (h : Script.Bop.BlockConst T u) :
    Script.Bop.BlockConst (scriptRename D e T) u :=
  fun σ τ k => congrArg (opRename e) (h σ τ k)

theorem scriptBopIntegralAtFixed_rename {D : Script} {e : Gate →* Gate} {T : D.Bop}
    {q : Nat.Primes} {u : FinEmb D.K q}
    (h : Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D T u) (he : Function.Injective e) :
    Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D (scriptRename D e T) u := by
  intro σ
  obtain ⟨r, av, ha⟩ := op_exists_pay (T σ)
  refine (integralAt_iff_pay (opRename_pay e ha)).mpr
    (((integralAt_iff_pay ha).mp (h σ)).mono fun k hk i j gp => ?_)
  change ‖D.emb u σ ((Finsupp.mapDomain e (av k i j).coeff) gp)‖ ≤ 1
  by_cases hgp : gp ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hgp
    rw [Finsupp.mapDomain_apply_of_injective he]
    exact hk i j x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hgp, map_zero, norm_zero]
    exact zero_le_one

/-! ## 2. Surviving Operator Stabilization (`Tape/Supported.lean`, `Bin/Stable.lean`) -/

private theorem piece_scalar_mul_aux {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [NSA.HIdx S]
    (x : NSA.Hy K) (T : Op S K G) (g₀ : G) :
    piece (Op.scalar x * T) g₀ = Op.scalar x * piece T g₀ := by
  apply op_ext; intro i j gp
  rw [coeff_piece, coeff_scalar_mul]
  split_ifs with h
  · rw [coeff_scalar_mul, coeff_piece, ite_eq_left h]
  · rw [coeff_scalar_mul, coeff_piece, ite_eq_right h, mul_zero]

private theorem rat_piece_aux {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [NSA.HIdx S]
    [NumberField K] {n : NSA.Hy ℕ} {T : Op S K G} (hT : Op.Rat n T) (g₀ : G) :
    Op.Rat n (piece T g₀) := by
  obtain ⟨x, hx, hs, hk⟩ := hT
  exact ⟨x, hx, hs, by rw [← piece_scalar_mul_aux]; exact Good.piece hk g₀⟩

private theorem rat_supp_aux {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [NSA.HIdx S]
    [NumberField K] {n : NSA.Hy ℕ} {T : Op S K G} (hT : Op.Rat n T) :
    ∃ s : Finset G, T.Supported (s : Set G) := by
  obtain ⟨x, hx, _, hk⟩ := hT
  obtain ⟨s, hs, hsupp⟩ := hk.supp
  classical
  refine ⟨hs.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hT_eq : T = Op.scalar x⁻¹ * (Op.scalar x * T) := by
    rw [← mul_assoc, ← scalar_mul, inv_mul_cancel₀ hx, scalar_one, one_mul]
  rw [hT_eq]
  exact Supported.scalar_mul hsupp x⁻¹

private theorem tape_sp_stable {D : Script} {S : SquareFull D} {t : TapeFull S}
    (hV : t.Valid) {f : D.R} {X : t.Cut}
    (hsp : t.Sp X) (hf : Op.Rat D.n f) (hp : f.Pure) :
    t.Stable f X := by
  obtain ⟨x, hx, hg, hg'⟩ := hf
  have hinv_eq : Op.scalar x * Op.scalar x⁻¹ = (1 : D.R) := by
    rw [← scalar_mul, mul_inv_cancel₀ hx, scalar_one]
  have hinv_eq2 : Op.scalar x⁻¹ * Op.scalar x = (1 : D.R) := by
    rw [← scalar_mul, inv_mul_cancel₀ hx, scalar_one]
  have hxs_rat : Op.Rat D.n (Op.scalar x) := OpExt.Good.rat hg
  have hxinv_rat : Op.Rat D.n (Op.scalar x⁻¹) :=
    ⟨x, hx, hg, by rw [hinv_eq]; exact OpExt.good_one⟩
  have hbi : Function.Bijective (t.act (Op.scalar x)) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := congrArg (t.act (Op.scalar x⁻¹)) hab
      change (t.act (Op.scalar x⁻¹) * t.act (Op.scalar x)) a =
        (t.act (Op.scalar x⁻¹) * t.act (Op.scalar x)) b at h1
      rwa [← hV.act_mul hxinv_rat hxs_rat, hinv_eq2, hV.act_one] at h1
    · intro b
      refine ⟨t.act (Op.scalar x⁻¹) b, ?_⟩
      change (t.act (Op.scalar x) * t.act (Op.scalar x⁻¹)) b = b
      rw [← hV.act_mul hxs_rat hxinv_rat, hinv_eq, hV.act_one]; rfl
  have hle : (t.act (Op.scalar x * f)).map X ≤ X :=
    hsp hg' (Pure.mul (OpExt.pure_scalar x) hp)
  have hmap_x : (t.act (Op.scalar x)).map X = X :=
    eq_of_len_eq (hsp hg (OpExt.pure_scalar x)) (Hom.len_map_of_injective hbi.1 X)
  have hcomap_x : (t.act (Op.scalar x)).comap X = X := by
    refine le_antisymm ?_ ((Hom.gc ..).mp (hsp hg (OpExt.pure_scalar x)))
    intro y hy
    have h1 : t.act (Op.scalar x) y ∈ (t.act (Op.scalar x)).map X := by
      rw [hmap_x]; exact Hom.mem_comap.mp hy
    obtain ⟨z, hz, hzy⟩ := Hom.mem_map.mp h1
    exact hbi.1 hzy ▸ hz
  rw [TapeFull.Stable]
  have hmul : t.act (Op.scalar x * f) = t.act (Op.scalar x) * t.act f :=
    hV.act_mul hxs_rat ⟨x, hx, hg, hg'⟩
  rw [hmul, Hom.mul_map] at hle
  have hgc := (Hom.gc (t.act (Op.scalar x)) ((t.act f).map X) X).mp hle
  rwa [hcomap_x] at hgc

theorem tape_stable_of_supported {D : Script} {S : SquareFull D} {t : TapeFull S}
    (hV : t.Valid) {T : D.R} {X : t.Cut} {s : Finset Gate}
    (hsp : t.Sp X) (hT : Op.Rat D.n T) (hs : T.Supported (s : Set Gate))
    (hg : ∀ g ∈ s, t.Stable (Op.gate g) X) : t.Stable T X := by
  have heq := Supported.expand hs
  rw [TapeFull.Stable, heq]
  have hact0 : t.act 0 = 0 := by
    have h1 := hV.act_add OpExt.rat_zero OpExt.rat_zero
    rw [add_zero] at h1
    exact add_right_cancel (a := t.act 0) (b := t.act 0) (c := 0) (by rw [zero_add]; exact h1.symm)
  have hrat_sum : ∀ (u : Finset Gate), Op.Rat D.n (∑ g ∈ u, piece T g * Op.gate g) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact OpExt.rat_zero
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha]
      exact OpExt.Rat.add (OpExt.Rat.mul (rat_piece_aux hT a) (OpExt.Good.rat (OpExt.good_gate a))) ih
  have hsum : ∀ (u : Finset Gate),
      (∀ g ∈ u, t.Stable (piece T g * Op.gate g) X) →
      (t.act (∑ g ∈ u, piece T g * Op.gate g)).map X ≤ X := by
    intro u hu
    classical
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hact0, Hom.zero_map]; exact bot_le
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha,
        hV.act_add (OpExt.Rat.mul (rat_piece_aux hT a) (OpExt.Good.rat (OpExt.good_gate a))) (hrat_sum v)]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Hom.mem_map.mp hx
      change t.act (piece T a * Op.gate a) y + t.act (∑ g ∈ v, piece T g * Op.gate g) y ∈ X
      exact X.sg.add_mem
        (hu a (Finset.mem_insert_self a v) (Hom.mem_map.mpr ⟨y, hy, rfl⟩))
        (ih (fun g hg' => hu g (Finset.mem_insert_of_mem hg')) (Hom.mem_map.mpr ⟨y, hy, rfl⟩))
  refine hsum s fun g hg' => ?_
  change (t.act (piece T g * Op.gate g)).map X ≤ X
  rw [hV.act_mul (rat_piece_aux hT g) (OpExt.Good.rat (OpExt.good_gate g)), Hom.mul_map]
  exact (Hom.map_mono _ (hg g hg')).trans (tape_sp_stable hV hsp (rat_piece_aux hT g) (pure_piece T g))

theorem tape_sp_stable_rename {D : Script} {S : SquareFull D} {t : TapeFull S}
    (hV : t.Valid) {e : Gate →* Gate} {T : D.R} {X : t.Cut}
    (hsp : t.Sp X) (he : Function.Injective e)
    (hg : ∀ g, t.Stable (Op.gate (e g)) X) (hT : Op.Rat D.n T) :
    t.Stable (opRename e T) X := by
  obtain ⟨s, hs⟩ := rat_supp_aux hT
  classical
  exact tape_stable_of_supported hV hsp (Rat.opRename e he hT)
    (by rw [Finset.coe_image]; exact Supported.opRename e hs)
    (by rintro _ hg'; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hg'; exact hg g)

section BinRespects
variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} {b : BinFull S}
  {e : Gate →* Gate} {T : D.R}

theorem resp_stable_rename_lo (h : b.Respects e) (hT : Op.Rat D.n T) :
    S.tape.Stable (opRename e T) b.lo :=
  tape_sp_stable_rename S.tape_valid b.sp_lo h.inj h.stable_lo hT

theorem resp_stable_rename_hi (h : b.Respects e) (hT : Op.Rat D.n T) :
    S.tape.Stable (opRename e T) b.hi :=
  tape_sp_stable_rename S.tape_valid b.sp_hi h.inj h.stable_hi hT

theorem resp_stable_rename (h : b.Respects e) (hT : Op.Rat D.n T) :
    b.H.On (S.tape.Stable (opRename e T)) :=
  fun m hm => tape_sp_stable_rename S.tape_valid (b.sp m hm) h.inj (fun g => h.stable g m hm) hT

end BinRespects

end Conjectures.Bsd.FsRebuildFixed.BinRename

end

end FR07aBinRenameStable

section FR08aGrade

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/Grade.lean`).

Grading (`score_grade`, `ker`, `img`, `Good.ker`, `Good.img`, `Bounded.grade`,
`Bounded.inf`, `Bounded.sup`) anchored directly on `ShaOpsSweetspotV2.PackFull`.
Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackGrade

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.OpRename
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.BinCounts
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.BinRename

section BinGrade

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} (b : BinFull S)

theorem bin_score_grade {X Y : S.tape.Cut} (hx : b.Fine X) (hy : b.Fine Y)
    {T : D.R} (ht : Op.Good D.n T) (stable : b.H.On (S.tape.Stable T)) :
    let K := X ⊓ (S.tape.act T).comap Y
    let I := (S.tape.act T).map X ⊔ Y
    b.score [] X + b.score [] Y ≤
      b.score [] K + b.score [] I + Op.cost D.n T * (b.wt I - b.wt Y) := by
  simp only [BinFull.score, BinFull.wt, List.nil_append]
  linear_combination S.tape_valid.deg_grade ht stable hx.cut.small hy.cut.small -
    b.a * Hom.len_grade (S.tape.act T) X Y

end BinGrade

section PackOps

variable {D : Script} [TapeTheoryFull] (P : PackFull D)

abbrev action (i : P.I) (T : D.R) := (P.S i.1).tape.act (opRename P.e T)

def ker (T : D.R) (X Y : P.Cuts) : P.Cuts := fun i =>
  X i ⊓ (action P i T).comap (Y i)

def img (T : D.R) (X Y : P.Cuts) : P.Cuts := fun i =>
  (action P i T).map (X i) ⊔ Y i

@[simp] theorem ker_one (X Y : P.Cuts) : ker P 1 X Y = X ⊓ Y := by
  funext i
  simp only [ker, action, opRename_one, (P.S i.1).tape_valid.act_one]
  exact congrArg (X i ⊓ ·) (Cut.ext fun _ => Iff.rfl)

@[simp] theorem img_one (X Y : P.Cuts) : img P 1 X Y = X ⊔ Y := by
  funext i
  simp only [img, action, opRename_one, (P.S i.1).tape_valid.act_one]
  exact congrArg (· ⊔ Y i) (Cut.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)

theorem resp (i : P.I) : (P.b i).Respects P.e := P.respects i.1 i.2

variable {P} {X Y : P.Cuts} {T : D.R}

theorem good_ker (hx : P.Good X) (hy : P.Good Y) (ht : Op.Good D.n T) :
    P.Good (ker P T X Y) := by
  intro i
  have htg : Op.Good D.n (opRename P.e T) := Good.opRename P.e (resp P i).inj ht
  have htr : Op.Rat D.n T := OpExt.Good.rat ht
  refine ⟨le_inf (hx i).lo ?_, inf_le_left.trans (hx i).hi,
    ((P.S i.1).tie.grade (hx i).cut (hy i).cut htg).1⟩
  rw [← Hom.gc]
  exact le_trans (resp_stable_rename_lo (resp P i) htr) (hy i).lo

theorem good_img (hx : P.Good X) (hy : P.Good Y) (ht : Op.Good D.n T) :
    P.Good (img P T X Y) := by
  intro i
  have htg : Op.Good D.n (opRename P.e T) := Good.opRename P.e (resp P i).inj ht
  have htr : Op.Rat D.n T := OpExt.Good.rat ht
  exact ⟨(hy i).lo.trans le_sup_right,
    sup_le ((Hom.map_mono _ (hx i).hi).trans (resp_stable_rename_hi (resp P i) htr)) (hy i).hi,
    ((P.S i.1).tie.grade (hx i).cut (hy i).cut htg).2⟩

theorem bounded_grade (hx : P.Bounded X) (hy : P.Bounded Y) (ht : Op.Good D.n T) :
    P.Bounded (ker P T X Y) ∧ P.Bounded (img P T X Y) := by
  let K := ker P T X Y
  let I := img P T X Y
  have htr : Op.Rat D.n T := OpExt.Good.rat ht
  have gk : P.Good K := good_ker (bounded_good hx) (bounded_good hy) ht
  have gi : P.Good I := good_img (bounded_good hx) (bounded_good hy) ht
  have fk : ∀ i, (P.b i).Fine (K i) := fun i =>
    let hg := Good.opRename P.e (resp P i).inj ht
    ⟨(gk i).lo, (gk i).hi, ⟨(gk i).cut,
      ((P.S i.1).tape_valid.delay_good []).inf (hx.fine i).cut.small
        ((P.S i.1).tape_valid.small_comap hg (hy.fine i).cut.small)⟩⟩
  have fi : ∀ i, (P.b i).Fine (I i) := fun i =>
    let hg := Good.opRename P.e (resp P i).inj ht
    ⟨(gi i).lo, (gi i).hi, ⟨(gi i).cut,
      ((P.S i.1).tape_valid.delay_good []).sup
        ((P.S i.1).tape_valid.small_map hg (hx.fine i).cut.small) (hy.fine i).cut.small⟩⟩
  have hbd : (scale P).Bound (fun i =>
      (P.b i).score [] (X i) + (P.b i).score [] (Y i) -
        Op.cost D.n T * ((P.b i).wt (I i) - (P.b i).wt (Y i))) :=
    Reads.bound (scale P)
      (Reads.sub (scale P) (Reads.add (scale P) (bounded_reads0 hx) (bounded_reads0 hy))
        (Reads.const_mul (scale P) (Reads.sub (scale P) (good_rank gi) (good_rank (bounded_good hy))) (Op.cost D.n T)))
  have cmp : ∀ i,
      (P.b i).score [] (X i) + (P.b i).score [] (Y i) -
        Op.cost D.n T * ((P.b i).wt (I i) - (P.b i).wt (Y i)) ≤
      (P.b i).score [] (K i) + (P.b i).score [] (I i) := by
    intro i
    have g := bin_score_grade (P.b i) (hx.fine i) (hy.fine i)
      (Good.opRename P.e (resp P i).inj ht) (resp_stable_rename (resp P i) htr)
    rw [cost_opRename P.e (resp P i).inj D.n T] at g
    exact sub_le_iff_le_add.mpr g
  exact ⟨bounded_of_lower fk hbd fun i =>
      (cmp i).trans (add_le_of_nonpos_right (binFine_score_nil_nonpos (fi i))),
    bounded_of_lower fi hbd fun i =>
      (cmp i).trans (add_le_of_nonpos_left (binFine_score_nil_nonpos (fk i)))⟩

theorem bounded_inf (hx : P.Bounded X) (hy : P.Bounded Y) : P.Bounded (X ⊓ Y) := by
  simpa using (bounded_grade hx hy OpExt.good_one).1

theorem bounded_sup (hx : P.Bounded X) (hy : P.Bounded Y) : P.Bounded (X ⊔ Y) := by
  simpa using (bounded_grade hx hy OpExt.good_one).2

end PackOps

end Conjectures.Bsd.FsRebuildFixed.PackGrade

end

end FR08aGrade

section FR08bImage

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/Image.lean`).

`PackFull.Image` criterion and its lattice/length/spectator/smallness lemmas
anchored directly on `Conjectures.Bsd.ShaOpsSweetspotV2.PackFull`.
Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackImage

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.OpRename
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.BinRename
open Conjectures.Bsd.FsRebuildFixed.PackGrade

section Image

variable {D : Script} [TapeTheoryFull] (P : PackFull D)

/-- Shadow image of a `PackFull` inside an exact basic square. -/
structure Image (S : SquareFull D) where
  slot : ∀ s : S.menu, P.Cuts → (S.slot s).obj.Cut
  lower (s : S.menu) : slot s P.lo = ⊥
  upper (s : S.menu) : slot s P.hi = ⊤
  grade (s : S.menu) {X Y : P.Cuts} (hx : P.Good X) (hy : P.Good Y)
      {T : D.R} (ht : Op.Good D.n T) :
    slot s (ker P T X Y) = slot s X ⊓ ((S.slot s).vert T).comap (slot s Y) ∧
    slot s (img P T X Y) = ((S.slot s).vert T).map (slot s X) ⊔ slot s Y
  split (s : S.menu) {X : P.Cuts} (hx : P.Good X) : (S.slot s).Split (slot s X)
  branch (s : S.menu) (σ : D.Br) {X : P.Cuts} (hx : P.Good X) :
    len ((S.slot s).branch σ (slot s X)) = s.val.width / scriptGFixed D * length P X
  cal (s : S.menu) (σ : D.Br) {X : P.Cuts} (hx : P.Bounded X) :
    (S.slot s).Cal ((S.slot s).branch σ (slot s X))
  sect : P.Hist → P.Cuts → S.Sections
  count {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X) (w : ℝ) :
    len (sect B X w) = count P B X w
  modules {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X) :
    S.Module (sect B X)
  neutral {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X) :
    ∀ w, (S.V w).deg (sect B X w) = 0
  inside {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X) :
    sect B X ≤ sect B P.hi
  ev {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (sect B X w) ≤ slot s X
  kernel {B : P.Hist} (k : P.Valid B) (s : S.menu) (w : ℝ) :
    len (sect B P.hi w ⊓ (S.ev s w).ker) = len (sect B P.hi (w - s.val.width))
  closed {B : P.Hist} (k : P.Valid B) : S.PrefixClosed (sect B P.hi)
  reflect {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (hx : P.Bounded X)
      {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f) (hne : f ≠ 0)
      {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    sect B P.hi v ⊓ (S.send f v w).comap (sect B X w) = sect B X v
  anchor {m : Move D.K P.Cuts} {B : P.Hist} (k : P.Valid (m :: B)) :
    sect B m.X ≤ sect (m :: B) P.hi
  clear {m : Move D.K P.Cuts} {B : P.Hist} (k : P.Valid (m :: B))
      {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f) (hne : f ≠ 0)
      (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) (hc : Op.cost D.n f ≤ moveWtCost m) (w : ℝ) :
    (S.send f (w - moveWtCost m) w).map (sect B P.hi (w - moveWtCost m)) ≤ sect (m :: B) P.hi w

section ImageAPI

variable {P} {S : SquareFull D} (I : Image P S) {X Y : P.Cuts} {T : D.R}

def seq (X : P.Cuts) : S.LongSeq := fun n => I.slot (S.long n) X

def lift (X : P.Cuts) : S.tape.Cut := S.tape.take (seq I X)

private theorem take_mono_aux {A B : S.LongSeq} (h : ∀ n, A n ≤ B n) :
    S.tape.take A ≤ S.tape.take B := by
  have heq : A ⊓ B = A := funext fun n => inf_eq_left.mpr (h n)
  calc S.tape.take A = S.tape.take (A ⊓ B) := by rw [heq]
    _ = S.tape.take A ⊓ S.tape.take B := S.tape_valid.take_inf A B
    _ ≤ S.tape.take B := inf_le_right

private theorem long_width_aux {D : Script} (S : SquareFull D) (n : ℕ) :
    (S.long n).val.width = (n + 1 : ℝ) := by
  change (4 * (n + 1 : ℝ)) * Real.log (Real.exp (1 / 4) / 1) = (n + 1 : ℝ)
  rw [div_one, Real.log_exp]
  ring

private theorem comap_one_aux {C : Stage} {X : C.Obj} (U : X.Cut) :
    Hom.comap (1 : Hom X X) U = U := Cut.ext fun _ => Iff.rfl

private theorem map_one_aux {C : Stage} {X : C.Obj} (U : X.Cut) :
    Hom.map (1 : Hom X X) U = U :=
  Cut.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem len_sup_add_len_inf_aux {C : Stage} {X : C.Obj} (U V : X.Cut) :
    len (U ⊔ V) + len (U ⊓ V) = len U + len V := by
  have h := Hom.len_grade (1 : Hom X X) U V
  rw [comap_one_aux, map_one_aux] at h
  linarith [h]

theorem len_slot (s : S.menu) (hx : P.Good X) :
    len (I.slot s X) = s.val.width * length P X := by
  have hrat : ∀ σ : D.Br, scriptBopRat D (scriptProj D {σ}) := fun σ τ => by
    classical
    unfold scriptProj
    by_cases hτ : τ ∈ ({σ} : Set D.Br)
    · rw [ite_eq_left hτ]; exact OpExt.Good.rat OpExt.good_one
    · rw [ite_eq_right hτ]; exact OpExt.rat_zero
  have hsum_rat : ∀ (u : Finset D.Br), scriptBopRat D (∑ σ ∈ u, scriptProj D {σ}) := fun u => by
    classical
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact FSBase.scriptBopRat_zero D
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha]
      intro τ; exact OpExt.Rat.add (hrat a τ) (ih τ)
  have hact0 : (S.slot s).act 0 = 0 := by
    have h0 := (S.slot s).act_add (FSBase.scriptBopRat_zero D) (FSBase.scriptBopRat_zero D)
    rw [add_zero] at h0
    exact add_left_cancel (a := (S.slot s).act 0) (b := (S.slot s).act 0) (c := 0)
      (by rw [add_zero]; exact h0.symm)
  have hsum_pr : ∑ σ : D.Br, (S.slot s).pr {σ} = 1 := by
    have hrec : ∀ (u : Finset D.Br),
        (S.slot s).act (∑ σ ∈ u, scriptProj D {σ}) = ∑ σ ∈ u, (S.slot s).pr {σ} := by
      intro u
      classical
      induction u using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, hact0]
      | @insert a v ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (hrat a) (hsum_rat v), ih]
    rw [← hrec Finset.univ, FSBase.sum_scriptProj D, (S.slot s).act_one]; rfl
  have hortho : StageOrtho (fun σ : D.Br => (S.slot s).pr {σ}) :=
    ⟨fun σ => FSBase.BAct.pr_sq (S.slot s).toBAction {σ} (hrat σ),
     fun {σ τ} hne => by
       change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {τ})) = 0
       rw [← (S.slot s).act_mul (hrat σ) (hrat τ),
         FSBase.scriptProj_mul_singleton D {σ} τ, ite_eq_right (by simp [hne.symm]), hact0]⟩
  have hlen : len (I.slot s X) = ∑ σ : D.Br, len ((S.slot s).branch σ (I.slot s X)) := by
    have hrec : ∀ (u : Finset D.Br),
        len (⨆ σ ∈ u, ((S.slot s).pr {σ}).map (I.slot s X)) =
          ∑ σ ∈ u, len (((S.slot s).pr {σ}).map (I.slot s X)) := by
      intro u
      classical
      induction u using Finset.induction_on with
      | empty => simp [len_bot]
      | @insert a v ha ih =>
        rw [Finset.iSup_insert, Finset.sum_insert ha]
        have hdisj : ((S.slot s).pr {a}).map (I.slot s X) ⊓
            (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (I.slot s X)) = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro x ⟨hxa, hxv⟩
          have ha0 : (S.slot s).pr {a} x = x := by
            obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp hxa
            change ((S.slot s).pr {a} * (S.slot s).pr {a}) y = _
            rw [hortho.sq a]
          have hv0 : (S.slot s).pr {a} x = 0 := by
            have hle : (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (I.slot s X)) ≤ ((S.slot s).pr {a}).ker := by
              refine iSup₂_le fun σ hσ => ?_
              intro z hz
              obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp hz
              rw [Hom.mem_ker]
              change ((S.slot s).pr {a} * (S.slot s).pr {σ}) y = 0
              have hne : a ≠ σ := fun he => ha (by subst he; exact hσ)
              rw [hortho.mul hne]
              rfl
            exact Hom.mem_ker.mp (hle hxv)
          rw [← ha0, hv0]; exact Cut.zero_mem _
        have hmod := len_sup_add_len_inf_aux (((S.slot s).pr {a}).map (I.slot s X))
          (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (I.slot s X))
        rw [hdisj, len_bot, add_zero] at hmod
        linarith [hmod, ih]
    have hsup_eq : (⨆ σ ∈ (Finset.univ : Finset D.Br), ((S.slot s).pr {σ}).map (I.slot s X)) =
        I.slot s X := by
      refine le_antisymm (iSup₂_le fun σ _ => I.split s hx σ) ?_
      exact StageOrtho.le_of_map_le hsum_pr fun σ =>
        le_iSup₂_of_le σ (Finset.mem_univ σ) le_rfl
    have := hrec Finset.univ
    rwa [hsup_eq] at this
  rw [hlen]
  simp only [I.branch s _ hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    FSBase.card_br_fixed D]
  have hg : scriptGFixed D ≠ 0 := (scriptGFixed_pos D).ne'
  field_simp [hg]

theorem len_lift (hx : P.Good X) : len (lift I X) = length P X := by
  apply S.tape_valid.len_take
  refine tendsto_const_nhds.congr fun n => ?_
  rw [seq, len_slot I _ hx, long_width_aux S n]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

theorem lift_lo : lift I P.lo = ⊥ := by
  have h : seq I P.lo = ⊥ := funext fun _ => I.lower _
  rw [lift, h, S.tape_valid.take_bot]

theorem lift_hi : lift I P.hi = ⊤ := by
  have h : seq I P.hi = ⊤ := funext fun _ => I.upper _
  rw [lift, h, S.tape_valid.take_top]

theorem lift_img (hx : P.Good X) (hy : P.Good Y) (ht : Op.Good D.n T) :
    lift I (img P T X Y) = (S.tape.act T).map (lift I X) ⊔ lift I Y := by
  unfold lift
  rw [← S.tape_valid.take_act (OpExt.Good.rat ht), ← S.tape_valid.take_sup]
  exact congrArg _ (funext fun n => (I.grade (S.long n) hx hy ht).2)

theorem lift_ker (hx : P.Good X) (hy : P.Good Y) (ht : Op.Good D.n T) :
    lift I (ker P T X Y) = lift I X ⊓ (S.tape.act T).comap (lift I Y) := by
  apply eq_of_len_eq
  · apply le_inf
    · exact take_mono_aux fun n => (I.grade (S.long n) hx hy ht).1.le.trans inf_le_left
    · rw [← Hom.gc, lift, ← S.tape_valid.take_act (OpExt.Good.rat ht)]
      exact take_mono_aux fun n => (Hom.gc ..).mpr
        ((I.grade (S.long n) hx hy ht).1.le.trans inf_le_right)
  · let s := S.long 0
    have hl : ∀ Z, P.Good Z → len (lift I Z) = len (I.slot s Z) := fun Z hz => by
      simp [s, len_lift I hz, len_slot I _ hz, long_width_aux S 0]
    apply add_right_cancel (b := len ((S.tape.act T).map (lift I X) ⊔ lift I Y))
    rw [Hom.len_grade (S.tape.act T), ← lift_img I hx hy ht,
      hl _ (good_ker hx hy ht), hl _ (good_img hx hy ht), hl _ hx, hl _ hy,
      (I.grade s hx hy ht).1, (I.grade s hx hy ht).2, Hom.len_grade]

theorem lift_inf (hx : P.Good X) (hy : P.Good Y) :
    lift I (X ⊓ Y) = lift I X ⊓ lift I Y := by
  have h := lift_ker I hx hy OpExt.good_one
  rw [ker_one, S.tape_valid.act_one, comap_one_aux] at h
  exact h

theorem lift_sup (hx : P.Good X) (hy : P.Good Y) :
    lift I (X ⊔ Y) = lift I X ⊔ lift I Y := by
  have h := lift_img I hx hy OpExt.good_one
  rw [img_one, S.tape_valid.act_one, map_one_aux] at h
  exact h

theorem slot_le (hx : P.Good X) (hy : P.Good Y) (s : S.menu)
    (h : lift I X ≤ lift I Y) : I.slot s X ≤ I.slot s Y := by
  rw [← inf_eq_left]
  apply eq_of_len_eq inf_le_left
  have hv1 : (S.slot s).vert 1 = 1 := (S.slot s).act_one
  have e : I.slot s (X ⊓ Y) = I.slot s X ⊓ I.slot s Y := by
    have hk := (I.grade s hx hy OpExt.good_one).1
    rw [ker_one, hv1, comap_one_aux] at hk
    exact hk
  have hinf : P.Good (X ⊓ Y) := by simpa [ker_one] using good_ker hx hy OpExt.good_one
  rw [← e, len_slot I s hinf, len_slot I s hx,
    ← len_lift I hx, ← len_lift I hinf, lift_inf I hx hy, inf_eq_left.mpr h]

theorem sp (hx : P.Good X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) : S.tape.Sp (lift I X) := by
  intro T ht hp
  rw [TapeFull.Stable, ← sup_eq_right, ← lift_img I hx hx ht]
  apply congrArg
  funext i
  rw [img, action, opRename_pure P.e hp]
  exact sup_eq_right.mpr (k i ht hp)

theorem lift_gate (hx : P.Good X) (g : Gate) :
    lift I (fun i => ((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (lift I X) := by
  have h := lift_img I hx (pack_good_lo P) (OpExt.good_gate g)
  rw [lift_lo I, sup_bot_eq] at h
  rw [← h]
  apply congrArg
  funext i
  rw [img, action, opRename_gate]
  refine (sup_eq_left.mpr ?_).symm
  let t := (P.S i.1).tape
  let f := t.act (Op.gate (P.e g))
  have hg_rat : Op.Rat D.n (Op.gate (S := D.S) (K := D.K) (P.e g)) :=
    OpExt.Good.rat (OpExt.good_gate (P.e g))
  have hg_inv_rat : Op.Rat D.n (Op.gate (S := D.S) (K := D.K) (P.e g)⁻¹) :=
    OpExt.Good.rat (OpExt.good_gate (P.e g)⁻¹)
  have hinj : Function.Injective f := fun a b hab => by
    have h1 := congrArg (t.act (Op.gate (P.e g)⁻¹)) hab
    change (t.act (Op.gate (P.e g)⁻¹) * t.act (Op.gate (P.e g))) a =
      (t.act (Op.gate (P.e g)⁻¹) * t.act (Op.gate (P.e g))) b at h1
    rwa [← (P.S i.1).tape_valid.act_mul hg_inv_rat hg_rat, ← OpExt.gate_mul,
      inv_mul_cancel, OpExt.gate_one, (P.S i.1).tape_valid.act_one] at h1
  have e : f.map (P.lo i) = P.lo i :=
    eq_of_len_eq ((resp P i).stable_lo g) (Hom.len_map_of_injective hinj _)
  exact e.ge.trans (Hom.map_mono _ (hx i).lo)

theorem le_sat {B : P.Hist} (k : P.Valid B) (hx : P.Bounded X) :
    I.sect B X ≤ S.tape.sat (lift I X) :=
  S.tape_valid.le_sat (I.modules k hx) (I.neutral k hx)
    (take_mono_aux fun n => I.ev k hx (S.long n) _)

theorem small (hx : P.Bounded X) : S.tape.Small (lift I X) := by
  refine ⟨-degree P [] X, fun w => ?_⟩
  have nn : 0 ≤ length P X :=
    Reads.nonneg (scale P) (good_rank (bounded_good hx)) fun i => sub_nonneg.mpr (len_mono (bounded_good hx i).lo)
  have h := len_mono (le_sat I (pack_valid_nil P) hx w)
  rw [I.count (pack_valid_nil P) hx w] at h
  rw [len_lift I (bounded_good hx)]
  linear_combination h + valid_lower (pack_valid_nil P) hx w +
    mul_le_mul_of_nonneg_right (le_max_left w 0) nn

end ImageAPI

end Image

end Conjectures.Bsd.FsRebuildFixed.PackImage

end

end FR08bImage
