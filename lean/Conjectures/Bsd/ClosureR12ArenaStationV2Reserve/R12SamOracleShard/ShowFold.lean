import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC00ShowTheoryParts
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC01OpBase
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC04FixedDefs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC05FuseCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaAvCoarseV1.M01GreenAndWorld
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I02FlagsAndMeter
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I05TapeAndOps
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0aContinuity
/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2025 OpenAI and 2026 Contributors.
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness/Core, Dense, Tape/Regular and Initial/Show.
   The local closure proof reuses the private part of merged FRCoarse06
   and the split branch argument of SC05FuseCore, for arbitrary squares. -/

noncomputable section
namespace Conjectures.Bsd.R12SamOracleShard
open Conjectures.Bsd.FsRebuildFixed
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
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.FsRebuildFixed.PackGrade
open Conjectures.Bsd.FsRebuildFixed.PackImage
open Conjectures.Bsd.FsRebuildFixed.PackIdentify
open Conjectures.Bsd.FsRebuildFixed.OpClear

/-! ## 1. Regular Delays & History Approximation (`Tape/Regular.lean`) -/

section Regular
variable {D : Script} {S : SquareFull D} (t : TapeFull S)

private def TapeRegular (B : t.Hist) (s : ℝ) : Prop := ContinuousAt (t.hn B) s

private structure TapeApprox (B : t.Hist) {ι : Type*} (f : ι → t.Cut → t.Cut) (l : Filter ι) : Prop where
  adm : B.On t.Adm
  adm' (i) : (B.instCut (f i)).On t.Adm
  limit : B.On fun X => Tendsto (fun i => f i X) l (𝓝 X)

private theorem on_instCut_iff {D : Script} {A B : Type*} (f : A → B)
    (P : B → Prop) (H : History D.K A) :
    (H.instCut f).On P ↔ H.On (fun X => P (f X)) := by
  constructor
  · intro h m hm
    exact h { v := m.v, d := m.d, nonneg := m.nonneg, X := f m.X }
      (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · intro h m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    exact h m0 hm0

private theorem at_instCut_iff {D : Script} {A B : Type*} (f : A → B)
    (P : AllVPlace D.K → Prop) (H : History D.K A) :
    (H.instCut f).At P ↔ H.At (fun v => P v) := by
  constructor
  · intro h m hm
    exact h { v := m.v, d := m.d, nonneg := m.nonneg, X := f m.X }
      (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · intro h m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    exact h m0 hm0

private theorem exists_approx {B : t.Hist} {P : t.Cut → Prop} (hp : ∀ X, P X → t.Adm X)
    (hB : B.On fun X => X ∈ closure {Y | P Y}) :
    ∃ f : ℕ → t.Cut → t.Cut, TapeApprox t B f atTop ∧ ∀ i, (B.instCut (f i)).On P := by
  classical
  have all : ∀ X : t.Cut, ∃ g : ℕ → t.Cut, X ∈ closure {Y | P Y} →
      (∀ i, P (g i)) ∧ Tendsto g atTop (𝓝 X) := fun X => by
    by_cases hx : X ∈ closure {Y | P Y}
    · obtain ⟨g, hg⟩ := mem_closure_iff_seq_limit.mp hx
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => X, fun h => (hx h).elim⟩
  choose g hg using all
  have him : ∀ i, (B.instCut fun X => g X i).On P := fun i =>
    (on_instCut_iff _ _ _).mpr fun m hm => (hg m.X (hB m hm)).1 i
  exact ⟨fun i X => g X i,
    ⟨fun m hm => closure_minimal (fun X => hp X) isClosed_closure (hB m hm),
     fun i m hm => hp _ (him i m hm),
     fun m hm => (hg m.X (hB m hm)).2⟩,
    him⟩

private theorem delay_gap_le (hV : t.Valid) (B : t.Hist) {X Y : t.Cut}
    (hx : t.Small X) (hy : t.Small Y) (a b : ℝ) :
    (b - a) * gap X Y ≤
      (len (t.sol B a) - (t.deg B X + a * len X)) +
        (len (t.sol B b) - (t.deg B Y + b * len Y)) := by
  have hd := hV.delay_good B
  have h1 := hd.bound (hd.inf hx hy) a
  have h2 := hd.bound (hd.sup hx hy) b
  have hs := hd.super hx hy
  change (b - a) * (len X - len (X ⊓ Y)) ≤ _
  have hm := Hom.len_grade (1 : Hom t.Reg t.Reg) X Y
  rw [show Hom.comap (1 : Hom t.Reg t.Reg) Y = Y from Cut.ext fun _ => Iff.rfl,
      show Hom.map (1 : Hom t.Reg t.Reg) X = X from
        Cut.ext fun x => ⟨fun ⟨y, hy', e⟩ => e ▸ hy', fun hx' => ⟨x, hx', rfl⟩⟩] at hm
  have h1' : t.deg B (X ⊓ Y) + a * len (X ⊓ Y) ≤ len (t.sol B a) := h1
  have h2' : t.deg B (X ⊔ Y) + b * len (X ⊔ Y) ≤ len (t.sol B b) := h2
  have hs' : t.deg B X + t.deg B Y ≤ t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) := hs
  have hmul : (b - a) * (len X - len (X ⊓ Y)) = b * (len X - len (X ⊓ Y)) - a * (len X - len (X ⊓ Y)) := by ring
  have hlen_eq : len (X ⊔ Y) = len X + len Y - len (X ⊓ Y) := by linarith [hm]
  have hX := hd.bound hx a
  have hY := hd.bound hy b
  -- Use `delay_gap_le` directly from `hd.bound` on `X ⊓ Y` and `X ⊔ Y` with `b ≥ a`:
  -- `(b - a) * (len X - len (X ⊓ Y))` needs `hX_b` or `hY_a`!
  -- Actually `gap X Y = len X - len (X ⊓ Y) = len (X ⊔ Y) - len Y`!
  have hg_sub : (b - a) * (len X - len (X ⊓ Y)) =
      (len (t.sol B a) - (t.deg B X + a * len X)) +
        (len (t.sol B b) - (t.deg B Y + b * len Y)) -
      ((len (t.sol B a) - (t.deg B (X ⊓ Y) + a * len (X ⊓ Y))) +
        (len (t.sol B b) - (t.deg B (X ⊔ Y) + b * len (X ⊔ Y))) +
        (t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) - t.deg B X - t.deg B Y)) := by
    rw [hlen_eq]; ring
  nlinarith [h1', h2', hs', hg_sub]

private theorem exists_regular_chain (hV : t.Valid) (B : t.Hist) (s : ℝ) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[>] s) ∧ (∀ n, s < v n) ∧ ∀ n, TapeRegular t B (v n) := by
  have hmono_hn : Monotone (t.hn B) := tape_hn_mono t hV B
  have hmono_len : Monotone (fun r => len (t.hn B r)) := fun x y hxy => len_mono (hmono_hn hxy)
  have hsub : {r | ¬ TapeRegular t B r} ⊆ {r | ¬ ContinuousAt (fun x => len (t.hn B x)) r} := by
    intro r hr hc
    apply hr
    rw [TapeRegular, Metric.continuousAt_iff]
    rw [Metric.continuousAt_iff] at hc
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hc ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hdx := h hx
    rw [Real.dist_eq] at hdx
    rcases le_total x r with hle | hle
    · rw [dist_rank_of_le (hmono_hn hle)]
      have h0 : len (t.hn B x) - len (t.hn B r) ≤ 0 := sub_nonpos.mpr (hmono_len hle)
      rwa [abs_of_nonpos h0, neg_sub] at hdx
    · rw [dist_comm, dist_rank_of_le (hmono_hn hle)]
      have h0 : 0 ≤ len (t.hn B x) - len (t.hn B r) := sub_nonneg.mpr (hmono_len hle)
      rwa [abs_of_nonneg h0] at hdx
  have hc : {r | ¬ TapeRegular t B r}.Countable :=
    hmono_len.countable_not_continuousAt.mono hsub
  have hd : Dense {r | TapeRegular t B r} := by
    simpa only [Set.compl_ofPred, not_not] using hc.dense_compl ℝ
  have h : Set.Ioi s ⊆ closure (Set.Ioi s ∩ {r | TapeRegular t B r}) :=
    fun r hr => isOpen_Ioi.inter_closure ⟨hr, hd r⟩
  have h' : s ∈ closure (Set.Ioi s ∩ {r | TapeRegular t B r}) :=
    closure_minimal h isClosed_closure (by simp [closure_Ioi])
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp h'
  exact ⟨v, tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => (hv n).1⟩,
    fun n => (hv n).1, fun n => (hv n).2⟩

private theorem approx_eventually_close {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (∀ w, dist (t.sol (B.instCut (f i)) w) (t.sol B w) < ε) ∧
      (∀ X, |t.deg (B.instCut (f i)) X - t.deg B X| < ε) := by
  obtain ⟨δ, hδ, k⟩ := hV.close_history h.adm hε
  have ev : ∀ᶠ i in l, ∀ m ∈ ({m | m ∈ B} : Set (Move D.K t.Cut)), dist (f i m.X) m.X < δ :=
    (eventually_all_finite B.finite_toSet).mpr fun m hm =>
      (Metric.tendsto_nhds.mp (h.limit m hm)) δ hδ
  exact ev.mono fun i hi => k (f i) fun m hm =>
    ⟨(on_instCut_iff _ _ _).mp (h.adm' i) m hm, hi m hm⟩

private theorem approx_tendsto_sol {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) (w : ℝ) :
    Tendsto (fun i => t.sol (B.instCut (f i)) w) l (𝓝 (t.sol B w)) :=
  Metric.tendsto_nhds.mpr fun _ hε => (approx_eventually_close t hV h hε).mono fun _ k => k.1 w

private theorem delay_stable (hV : t.Valid) (B : t.Hist) {s : ℝ}
    (hs : TapeRegular t B s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X, t.Small X → len (t.sol B s) - (t.deg B X + s * len X) < δ →
      dist X (t.hn B s) < ε := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, ha'⟩ : ∃ a < s, dist (t.hn B a) (t.hn B s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Set.Iio s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  obtain ⟨b, hb, hb'⟩ : ∃ b > s, dist (t.hn B b) (t.hn B s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  refine ⟨min ((s - a) * (ε / 4)) ((b - s) * (ε / 4)),
    lt_min (mul_pos (sub_pos.mpr ha) hε') (mul_pos (sub_pos.mpr hb) hε'), ?_⟩
  intro X hX hdef
  have oa := tape_opt_hn t hV B a
  have ob := tape_opt_hn t hV B b
  have hl := delay_gap_le t hV B oa.1 hX a s
  have hr := delay_gap_le t hV B hX ob.1 s b
  rw [oa.2, sub_self, zero_add] at hl
  rw [ob.2, sub_self, add_zero] at hr
  have hl' := (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp (hl.trans_lt (lt_min_iff.mp hdef).1)
  have hr' := (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp (hr.trans_lt (lt_min_iff.mp hdef).2)
  rw [dist_comm, dist_eq_d1] at ha'
  rw [dist_eq_d1] at hb'
  rw [dist_eq_d1, d1]
  have ht1 := gap_triangle X (t.hn B b) (t.hn B s)
  have ht2 := gap_triangle (t.hn B s) (t.hn B a) X
  have hg1 : gap (t.hn B b) (t.hn B s) ≤ d1 (t.hn B b) (t.hn B s) :=
    le_add_of_nonneg_right (gap_nonneg _ _)
  have hg2 : gap (t.hn B s) (t.hn B a) ≤ d1 (t.hn B s) (t.hn B a) :=
    le_add_of_nonneg_right (gap_nonneg _ _)
  linarith [ht1, ht2, hl', hr', hg1, hg2, ha', hb']

private theorem approx_tendsto_opt {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) {s : ℝ} (hr : TapeRegular t B s)
    {F : ι → t.Cut} (hF : ∀ᶠ i in l, t.Opt (B.instCut (f i)) s (F i)) :
    Tendsto F l (𝓝 (t.hn B s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, k⟩ := delay_stable t hV B hr hε
  filter_upwards [approx_eventually_close t hV h (half_pos hδ),
    ((continuous_len.tendsto (t.sol B s)).comp (approx_tendsto_sol t hV h s)).eventually_const_lt
      (show len (t.sol B s) - δ / 2 < len (t.sol B s) by linarith), hF] with i hi hs hFi
  have hFi2 : t.deg (B.instCut (f i)) (F i) + s * len (F i) = len (t.sol (B.instCut (f i)) s) := hFi.2
  have hdeg := (abs_lt.mp (hi.2 (F i))).2
  dsimp only [Function.comp_apply] at hs
  have h1 := k (F i) hFi.1
  have hdef : len (t.sol B s) - (t.deg B (F i) + s * len (F i)) < δ := by
    linarith [hFi2, hdeg, hs]
  exact h1 hdef

private theorem tape_hn_bot (hV : t.Valid) (B : t.Hist) {w : ℝ} (hw : w < 0) :
    t.hn B w = ⊥ := by
  have hop := tape_opt_hn t hV B w
  have hsol : len (t.sol B w) = 0 := sq_zero_len_V hw.le (t.sol B w)
  have hdeg_le : t.deg B (t.hn B w) ≤ 0 := by
    have h1 := tape_deg_append_le t hV (subset_closure hop.1 : t.Adm (t.hn B w)) B []
    rw [List.append_nil] at h1
    have h2 : t.deg [] (t.hn B w) = -t.ht (t.hn B w) := tape_deg_nil t (t.hn B w)
    have h3 : 0 ≤ t.ht (t.hn B w) := tape_ht_nonneg t hV hop.1
    linarith [h1, h2, h3]
  have hlen_nonneg : 0 ≤ len (t.hn B w) := len_nonneg _
  have hlen_le : len (t.hn B w) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : w * len (t.hn B w) < 0 := mul_neg_of_neg_of_pos hw hpos
    linarith [hop.2, hsol, hdeg_le]
  exact len_eq_zero.mp (le_antisymm hlen_le hlen_nonneg)

end Regular

/-! ## 2. Closedness of `Split` and `Cal`, Core Closure (`Core.lean`, `Dense.lean`) -/

section CoreAndDense
variable {D : Script} [TapeTheoryFull] {S : SquareFull D} {Good : S.tape.Cut → Prop}
  {view : ∀ s : S.menu, S.tape.Cut → (S.slot s).obj.Cut}

private theorem isClosed_split (s : S.menu) : IsClosed {X | (S.slot s).Split X} := by
  have eq : {X | (S.slot s).Split X} = ⋂ σ : D.Br, {X | (S.slot s).branch σ X ≤ X} := by
    ext X; simp [BAction.Split]
  rw [eq]
  exact isClosed_iInter fun σ =>
    isClosed_le (Hom.continuous_map ((S.slot s).pr {σ})) continuous_id

private theorem flow_eq_of_act {H : Stage} {M : H.Motion} {T : Tower M}
    {F G : T.Flow} (h : ∀ d, F.act d = G.act d) : F = G := by
  cases F; cases G; congr; exact funext h

private theorem isClosed_cal (s : S.menu) : IsClosed {X | (S.slot s).Cal X} := by
  have eq : {X | (S.slot s).Cal X} =
      (⋂ q : Nat.Primes, ⋂ d : ℝ, {X | ((S.slot s).vert (scriptPow D q d)).map X ≤ X}) ∩
      ⋂ u : FinPlace D.K, {X | (S.slot s).HasFlowRate u X (s.val.rate * len X)} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [eq]
  refine (isClosed_iInter fun q => isClosed_iInter fun d =>
    isClosed_le (Hom.continuous_map ((S.slot s).vert (scriptPow D q d))) continuous_id).inter
    (isClosed_iInter fun u => ?_)
  obtain ⟨F₀, hF₀, _⟩ := (S.slot s).calibrated.eq u
  have heq_u : {X | (S.slot s).HasFlowRate u X (s.val.rate * len X)} =
      {X | F₀.response ((S.slot s).red u X) = s.val.rate * len X} := by
    ext X; constructor
    · rintro ⟨F, hF, hres⟩
      have : F = F₀ := flow_eq_of_act fun d => (hF d).trans (hF₀ d).symm
      exact this ▸ hres
    · intro hres; exact ⟨F₀, hF₀, hres⟩
  rw [heq_u]
  have hcont : Continuous (fun X => F₀.response ((S.slot s).red u X)) :=
    WC.Bundle.continuous_idx_red (A := (S.slot s).can 0) (v := u) 0 (F₀.shift 1 0)
  exact isClosed_eq hcont (continuous_const.mul continuous_len)

private theorem branch_len_sum (S : SquareFull D) (s : S.menu) {Z : (S.slot s).obj.Cut}
    (hs : (S.slot s).Split Z) :
    ∑ σ : D.Br, len ((S.slot s).branch σ Z) = len Z := by
  have hortho : Ortho (fun σ : D.Br => (S.slot s).pr {σ}) := by
    refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {σ})) = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {τ})) = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ})]
      have hm : scriptProj D {σ} * scriptProj D {τ} = 0 := by
        rw [sc_proj_mul_singleton, ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      rw [hm]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  have hsum_pr : ∑ σ : D.Br, (S.slot s).pr {σ} = 1 := by
    classical
    have aux : ∀ A : Finset D.Br, scriptBopRat D (∑ σ ∈ A, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ A, scriptProj D {σ}) = ∑ σ ∈ A, (S.slot s).pr {σ} := fun A => by
      induction A using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          rw [Finset.sum_empty, Finset.sum_empty]
          have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a A ha ih =>
        have hrat_ins : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ A, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ A, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ih.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hrat_ins, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha, (S.slot s).act_add (sc_rat_proj D {a}) ih.1, ih.2]
    have h := (aux Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h
    exact h.symm
  exact (hortho.len_eq_sum hsum_pr hs).symm

private theorem core_len_view (H : SquareFull.CoreFixed S Good view) (s : S.menu)
    {X : S.tape.Cut} (hx : Good X) : len (view s X) = s.val.width * len X := by
  rw [← branch_len_sum S s (H.split s hx)]
  have hc : (Fintype.card D.Br : ℝ) = ShaInitialV2.Fixed.scriptGFixed D :=
    card_br_eq_scriptGFixed D
  simp only [H.len_branch s _ hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  have hg := (ShaInitialV2.Fixed.scriptGFixed_pos D).ne'
  field_simp [hg]

private theorem core_lipschitzOn (H : SquareFull.CoreFixed S Good view) (s : S.menu) :
    LipschitzOnWith ⟨s.val.width, (mul_pos s.val.t_pos s.val.toBand.ell_pos).le⟩ (view s) {X | Good X} :=
  LipschitzOnWith.of_dist_le_mul fun X hx Y hy => by
    have hcomap1_R : ∀ Z : S.tape.Cut, Hom.comap (1 : Hom S.tape.Reg S.tape.Reg) Z = Z :=
      fun _ => Cut.ext fun _ => Iff.rfl
    have hcomap1_S : ∀ Z : (S.slot s).obj.Cut, Hom.comap (1 : Hom (S.slot s).obj (S.slot s).obj) Z = Z :=
      fun _ => Cut.ext fun _ => Iff.rfl
    have hgap : ∀ A B, Good A → Good B → gap (view s A) (view s B) = s.val.width * gap A B := by
      intro A B hA hB
      have hiA := H.grade hA hB OpExt.good_one
      have hi : view s (A ⊓ B) = view s A ⊓ view s B := by
        have h := (H.show_grade s hA hB OpExt.good_one).1
        have hv1 : (S.slot s).vert 1 = (1 : Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
        rw [S.tape_valid.act_one, hv1, hcomap1_R, hcomap1_S] at h
        exact h
      have hgAB : Good (A ⊓ B) := by
        have h := hiA.1
        rw [S.tape_valid.act_one, hcomap1_R] at h
        exact h
      rw [gap, gap, ← hi, core_len_view H s hA, core_len_view H s hgAB, mul_sub]
    have hd := by
      calc dist (view s X) (view s Y) = d1 (view s X) (view s Y) := dist_eq_d1 _ _
        _ = gap (view s X) (view s Y) + gap (view s Y) (view s X) := rfl
        _ = s.val.width * gap X Y + s.val.width * gap Y X := by rw [hgap X Y hx hy, hgap Y X hy hx]
        _ = s.val.width * (gap X Y + gap Y X) := by ring
        _ = s.val.width * dist X Y := by rw [dist_eq_d1]; rfl
    exact hd.le

private def widen (_H : SquareFull.CoreFixed S Good view) (s : S.menu) (X : S.tape.Cut) :
    (S.slot s).obj.Cut :=
  (Filter.map (view s) (𝓝[{Y | Good Y}] X)).lim

private theorem tendsto_widen (H : SquareFull.CoreFixed S Good view) (s : S.menu)
    {F : ℕ → S.tape.Cut} {X : S.tape.Cut} (h : ∀ i, Good (F i)) (k : Tendsto F atTop (𝓝 X)) :
    Tendsto (fun i => view s (F i)) atTop (𝓝 (widen H s X)) := by
  have hn : Tendsto F atTop (𝓝[{Y | Good Y}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨k, Eventually.of_forall h⟩
  have hnb : (𝓝[{Y | Good Y}] X).NeBot := hn.neBot
  have hc : Cauchy (Filter.map (view s) (𝓝[{Y | Good Y}] X)) :=
    ((cauchy_nhds (a := X)).mono nhdsWithin_le_nhds).map_of_le
      (core_lipschitzOn H s).uniformContinuousOn (le_principal_iff.mpr self_mem_nhdsWithin)
  exact le_trans (Filter.tendsto_map.comp hn) hc.le_nhds_lim

private theorem dense_fold (H : SquareFull.DenseFixed S Good view) :
    ∃ (Gd : S.tape.Cut → Prop) (vw : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
      (ti : SquareFull.TieFixed S Gd vw),
      ∀ {X}, Good X → (FoldedSqFull.mk S Gd vw ti).Fine X := by
  have hwideCore : SquareFull.CoreFixed S (fun X => X ∈ closure {Y | Good Y}) (widen H.toCoreFixed) :=
    { adm := fun {X} h => closure_minimal (fun _ => H.adm) isClosed_closure h
      bot := subset_closure H.bot
      top := subset_closure H.top
      grade := fun {X Y} hx hy T h => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        obtain ⟨G, hG, kG⟩ := mem_closure_iff_seq_limit.mp hy
        have k := fun i => H.grade (hF i) (hG i) h
        exact ⟨mem_closure_iff_seq_limit.mpr ⟨_, fun i => (k i).1,
            kF.inf_nhds (((Hom.continuous_comap (S.tape.act T)).tendsto _).comp kG)⟩,
          mem_closure_iff_seq_limit.mpr ⟨_, fun i => (k i).2,
            (((Hom.continuous_map (S.tape.act T)).tendsto _).comp kF).sup_nhds kG⟩⟩
      show_grade := fun s {X Y} hx hy T h => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        obtain ⟨G, hG, kG⟩ := mem_closure_iff_seq_limit.mp hy
        have k := fun i => H.grade (hF i) (hG i) h
        have e := fun i => H.show_grade s (hF i) (hG i) h
        have fx := tendsto_widen H.toCoreFixed s hF kF
        have gy := tendsto_widen H.toCoreFixed s hG kG
        exact ⟨tendsto_nhds_unique_of_eventuallyEq
            (tendsto_widen H.toCoreFixed s (fun i => (k i).1)
              (kF.inf_nhds (((Hom.continuous_comap (S.tape.act T)).tendsto _).comp kG)))
            (fx.inf_nhds (((Hom.continuous_comap ((S.slot s).vert T)).tendsto _).comp gy))
            (Eventually.of_forall fun i => (e i).1),
          tendsto_nhds_unique_of_eventuallyEq
            (tendsto_widen H.toCoreFixed s (fun i => (k i).2)
              ((((Hom.continuous_map (S.tape.act T)).tendsto _).comp kF).sup_nhds kG))
            ((((Hom.continuous_map ((S.slot s).vert T)).tendsto _).comp fx).sup_nhds gy)
            (Eventually.of_forall fun i => (e i).2)⟩
      split := fun s {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact (isClosed_split s).mem_of_tendsto (tendsto_widen H.toCoreFixed s hF kF)
          (Eventually.of_forall fun i => H.split s (hF i))
      len_branch := fun s σ {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact tendsto_nhds_unique_of_eventuallyEq
          ((continuous_len.tendsto _).comp
            (((Hom.continuous_map ((S.slot s).pr {σ})).tendsto _).comp
              (tendsto_widen H.toCoreFixed s hF kF)))
          (((continuous_len.tendsto _).comp kF).const_mul _)
          (Eventually.of_forall fun i => H.len_branch s σ (hF i))
      cal_branch := fun s σ {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact (isClosed_cal s).mem_of_tendsto
          (((Hom.continuous_map ((S.slot s).pr {σ})).tendsto _).comp
            (tendsto_widen H.toCoreFixed s hF kF))
          (Eventually.of_forall fun i => H.cal_branch s σ (hF i)) }
  have hreg : ∀ {B : S.tape.Hist}, B.Active → B.On (fun X => X ∈ closure {Y | Good Y}) →
      ∀ {w : ℝ}, 0 ≤ w → TapeRegular S.tape B w →
      S.tape.hn B w ∈ closure {Y | Good Y} ∧
        ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ widen H.toCoreFixed s (S.tape.hn B w) := by
    intro B ha hb w hw hr
    obtain ⟨f, hf, kf⟩ := exists_approx S.tape (fun _ => H.adm) hb
    choose F hF kF e using fun i =>
      H.hits ((at_instCut_iff _ _ _).mpr ha) (kf i) w hw
    have k := approx_tendsto_opt S.tape S.tape_valid hf hr (Eventually.of_forall kF)
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨F, hF, k⟩, fun s => ?_⟩
    exact le_of_tendsto_of_tendsto'
      (((Hom.continuous_map (S.ev s w)).tendsto _).comp (approx_tendsto_sol S.tape S.tape_valid hf w))
      (tendsto_widen H.toCoreFixed s hF k) (fun i => e i s)
  have hall : ∀ {B : S.tape.Hist}, B.Active → B.On (fun X => X ∈ closure {Y | Good Y}) →
      ∀ w : ℝ,
      S.tape.hn B w ∈ closure {Y | Good Y} ∧
        ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ widen H.toCoreFixed s (S.tape.hn B w) := by
    intro B ha hb w
    rcases lt_or_ge w 0 with hw | hw
    · rw [tape_hn_bot S.tape S.tape_valid B hw, sq_bot_V hw.le (S.tape.sol B w)]
      refine ⟨subset_closure H.bot, fun s => ?_⟩
      rw [Hom.map_bot]; exact bot_le
    obtain ⟨v, hv, kv, hr⟩ := exists_regular_chain S.tape S.tape_valid B w
    have h := fun i => hreg ha hb (hw.trans (kv i).le) (hr i)
    have k := (tape_hn_right S.tape S.tape_valid B w).comp hv
    have hx := isClosed_closure.mem_of_tendsto k (Eventually.of_forall fun i => (h i).1)
    refine ⟨hx, fun s => ge_of_tendsto (((core_lipschitzOn hwideCore s).continuousOn _ hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨k, Eventually.of_forall fun i => (h i).1⟩)) ?_⟩
    refine Eventually.of_forall fun i => le_trans ?_ ((h i).2 s)
    have hc1 : Op.cost D.n (1 : D.R) = 0 := OpExt.Binary.cost_zero OpExt.binary_one D.n
    have hev := S.ev_send s OpExt.good_one (w := w) (w' := v i)
      (by rw [hc1, add_zero]; exact (kv i).le)
    rw [show (S.slot s).vert 1 = (S.slot s).obj.id from (S.slot s).act_one, Hom.id_comp] at hev
    rw [← hev, Hom.comp_map]
    exact Hom.map_mono _ (S.tape_valid.module_sol B OpExt.good_one
      (show OpScalar (1 : D.R) from ⟨1, (OpExt.scalar_one).symm⟩)
      (by rw [hc1, add_zero]; exact (kv i).le))
  refine ⟨fun X => X ∈ closure {Y | Good Y}, widen H.toCoreFixed,
    { toCoreFixed := hwideCore
      ev_kernel := fun {B} ha hb s w => by
        obtain ⟨f, hf, kf⟩ := exists_approx S.tape (fun _ => H.adm) hb
        exact tendsto_nhds_unique_of_eventuallyEq
          ((continuous_len.tendsto _).comp
            ((approx_tendsto_sol S.tape S.tape_valid hf w).inf_nhds tendsto_const_nhds))
          ((continuous_len.tendsto _).comp
            (approx_tendsto_sol S.tape S.tape_valid hf (w - s.val.width)))
          (Eventually.of_forall fun i =>
            H.ev_kernel ((at_instCut_iff _ _ _).mpr ha) (kf i) s w)
      closed := isClosed_closure
      dense := fun {_} h =>
        closure_mono (t := {Y | Y ∈ closure {Z | Good Z} ∧ S.tape.Small Y})
          (fun _ k => ⟨subset_closure k, H.small k⟩) h
      good_hn := fun ha hb w => (hall ha hb w).1
      ev_le := fun ha hb s w => (hall ha hb w).2 s },
    fun h => ⟨subset_closure h, H.small h⟩⟩

end CoreAndDense

section PrimeCount
open ShowTheoryParts.PNT

theorem count_eq_theta (x : ℝ) : W x = Chebyshev.theta (Real.exp x) := by
  classical
  have cutoff (p : Nat.Primes) : p ∈ primesLE x ↔ p.val ≤ ⌊Real.exp x⌋₊ := by
    rw [mem_primesLE, logp, Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (Real.exp_pos x).le]
  rw [W_eq_sum, Chebyshev.theta_eq_sum_primesLE]
  refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨(cutoff p).mp hp, p.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro n hn
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hn
    exact ⟨⟨n,hprime⟩, (cutoff _).mpr hle, rfl⟩
  · exact fun _ _ => rfl

theorem basic : ShowTheoryParts.PNT.Basic := by
  unfold ShowTheoryParts.PNT.Basic
  simp_rw [count_eq_theta]
  exact (Chebyshev.isEquivalent_theta_id.comp_tendsto Real.tendsto_exp_atTop).isLittleO

end PrimeCount

section Show
variable {D : Script} [TapeTheoryFull] {S : SquareFull D}

theorem dense_of_show (h : ShaInitialV2.W6.ShowUpstreamFull S) :
    ShaInitialV2.Fixed.SquareFull.DenseFixed S (S.Frugal S.tape)
      (fun s X => S.scene (S.tape.sat X) s) :=
  area_dense_w2e basic S.full h (show_core S.full h)

theorem fold_of_show (h : ShaInitialV2.W6.ShowUpstreamFull S) :
    ∃ (Gd : S.tape.Cut → Prop) (vw : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
      (ti : ShaInitialV2.Fixed.SquareFull.TieFixed S Gd vw),
      ∀ {X}, S.Frugal S.tape X → (FoldedSqFull.mk S Gd vw ti).Fine X :=
  dense_fold (dense_of_show h)

end Show
end Conjectures.Bsd.R12SamOracleShard
end
