import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A01ParamAndBounds

/-!
`ShaAccessExact.A02TerminalProbe`:
- `Terminal.loss`, `loss_two`, `loss_invariant`, `loss_sort`, `sort_le`
- `Terminal.Probe`, `Probe.link`, `Probe.free`, `Probe.cost_eq`
- `WC.Bundle.loss_rebate`, `WC.Bundle.lattice_good`
- `Assembly.EventV`, `EventV.probe`, `EventV.free`
Zero `p647` / blacklisted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAccessExact

open Filter Topology Set MeasureTheory
open scoped BigOperators
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.FsRebuildFixed.OpExt

/-! ## 1. Sorting Loss of a Graded Map (`Terminal/Loss.lean`) -/

section LossSec
variable {L M : Type*} [RankLat L] [RankLat M] {p : ℝ} {f g : L → M}

def sortLoss (f : L → M) (x y : L) : ℝ :=
  len (f (x ⊔ y)) - len (f x ⊔ f y)

theorem sortLoss_two (h : Grade p f) (x y : L) :
    2 * sortLoss f x y = p * dist x y - dist (f x) (f y) := by
  have v := len_val (f x) (f y)
  rw [h.len_eq, h.len_eq] at v
  rw [dist_eq_d1, dist_eq_d1, d1_eq_sub, d1_eq_sub, sortLoss, h.len_eq]
  linarith only [v, congrArg (p * ·) (len_val x y)]

theorem sortLoss_invariant (hf : Grade p f) (hg : Grade p g) {x y : L}
    (h : dist (f x) (f y) = dist (g x) (g y)) : sortLoss f x y = sortLoss g x y := by
  linarith [sortLoss_two hf x y, sortLoss_two hg x y]

theorem sortLoss_sort (h : Grade p f) (x y : L) :
    dist (f (x ⊓ y)) (f x ⊓ f y) + dist (f (x ⊔ y)) (f x ⊔ f y) = 2 * sortLoss f x y := by
  rw [sortLoss_two h, dist_eq_d1, dist_eq_d1, dist_eq_d1, dist_eq_d1,
    d1_of_le (le_inf (h.mono inf_le_left) (h.mono inf_le_right)),
    d1_of_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right)),
    d1_eq_sub, d1_eq_sub, h.len_eq, h.len_eq]
  ring

theorem sort_le (hf : Grade p f) (hg : Grade p g) (a b c d : L) :
    dist (f (a ⊓ c)) (g (b ⊓ d)) + dist (f (a ⊔ c)) (g (b ⊔ d)) ≤
      dist (f a) (g b) + dist (f c) (g d) + 2 * sortLoss f a c + 2 * sortLoss g b d := by
  refine (add_le_add (dist_triangle4_right _ _ (f a ⊓ f c) (g b ⊓ g d))
    (dist_triangle4_right _ _ (f a ⊔ f c) (g b ⊔ g d))).trans ?_
  have h := d1_sort (f a) (f c) (g b) (g d)
  simp_rw [← dist_eq_d1] at h
  linarith only [h, sortLoss_sort hf a c, sortLoss_sort hg b d]

end LossSec

/-! ## 2. Rebated Probe → `Link` (`Terminal/Probe.lean`) -/

universe u v

structure Probe {L : Type u} [RankLat L] {ι : Type*} (D : Set L) (e : Finset ι) where
  lattice : Terminal.IsSublattice D
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  ne : e.Nonempty
  g : ℝ
  hn : 0 ≤ g
  ht : L → ℝ
  nn {x} : x ∈ D → 0 ≤ ht x
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  M : ι → Type v
  [rankLat (i) : RankLat (M i)]
  q : (i : ι) → L → M i
  r : (i : ι) → L → M i
  p : ℝ
  pos : 0 < p
  gradeQ (i) : Grade p (q i)
  gradeR (i) : Grade p (r i)
  inv (i) {x y} : x ∈ D → y ∈ D → dist (q i x) (q i y) = dist (r i x) (r i y)
  rebate {x y} : x ∈ D → y ∈ D →
    ∑ i ∈ e, sortLoss (r i) x y ≤ g * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y)))

instance instProbeRankLat {L : Type u} [RankLat L] {ι : Type*} {D : Set L} {e : Finset ι}
    (b : Probe D e) (i : ι) : RankLat (b.M i) := b.rankLat i

namespace Probe
variable {L : Type u} [RankLat L] {ι : Type*} {D : Set L} {e : Finset ι} (b : Probe D e)

def den : ℝ := (e.card : ℝ) * b.p

theorem den_pos : 0 < b.den := mul_pos (by exact_mod_cast b.ne.card_pos) b.pos

def pgap (i : ι) (x y : L) : ℝ := dist (b.q i x) (b.r i y)

private theorem eq_bot_of_len_zero {M : Type*} [RankLat M] {x : M} (h : len x = 0) : x = ⊥ :=
  le_antisymm (gap_eq_zero.mp (by rw [gap, inf_bot_eq, len_bot, h, sub_zero])) bot_le

theorem pgap_bot (i : ι) : b.pgap i ⊥ ⊥ = 0 := by
  have hqb : b.q i ⊥ = ⊥ := eq_bot_of_len_zero (by simpa [len_bot] using (b.gradeQ i).len_eq ⊥)
  have hrb : b.r i ⊥ = ⊥ := eq_bot_of_len_zero (by simpa [len_bot] using (b.gradeR i).len_eq ⊥)
  rw [pgap, hqb, hrb, dist_self]

theorem pgap_top (i : ι) : b.pgap i ⊤ ⊤ = 0 := by
  rw [pgap, (b.gradeQ i).top, (b.gradeR i).top, dist_self]

def link : Link D where
  lattice := b.lattice
  bot_mem := b.bot_mem
  top_mem := b.top_mem
  fee x y := (2 * b.g * (b.ht x + b.ht y) + ∑ i ∈ e, b.pgap i x y) / b.den
  bot := by rw [b.ht_bot]; simp [b.pgap_bot]
  top := by rw [b.ht_top]; simp [b.pgap_top]
  bound {x y} hx hy := by
    rw [le_div_iff₀ b.den_pos]
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg zero_le_two b.hn)
      (add_nonneg (b.nn hx) (b.nn hy))) ?_
    rw [den, mul_comm _ ((e.card : ℝ) * _), mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := abs_sub_le_d1 (b.q i x) (b.r i y)
    rwa [(b.gradeQ i).len_eq, (b.gradeR i).len_eq, ← mul_sub, abs_mul, abs_of_pos b.pos,
      ← dist_eq_d1] at h
  submod {x y X Y} hx hy hX hY := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ b.den_pos.le
    have h (i : ι) : b.pgap i (x ⊓ X) (y ⊓ Y) + b.pgap i (x ⊔ X) (y ⊔ Y) ≤
        b.pgap i x y + b.pgap i X Y + 2 * sortLoss (b.r i) x X + 2 * sortLoss (b.r i) y Y := by
      rw [← sortLoss_invariant (b.gradeQ i) (b.gradeR i) (b.inv i hx hX)]
      exact sort_le (b.gradeQ i) (b.gradeR i) x y X Y
    have h' := Finset.sum_le_sum (s := e) (fun i _ => h i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h'
    linarith only [h', b.rebate hx hX, b.rebate hy hY]

theorem free {x y : L} (hx : x ∈ D) (hy : y ∈ D) (hz : b.ht x = 0) (hz' : b.ht y = 0)
    (h : ∀ i ∈ e, b.q i x = b.r i y) : b.link.Free x y := by
  refine ⟨hx, hy, ?_⟩
  unfold link; dsimp only
  rw [hz, hz', Finset.sum_eq_zero fun i hi => by rw [pgap, h i hi, dist_self]]
  simp

theorem cost_eq [FlagTheory.{1}] {L : Type 1} [RankLat L] {D : Set L} {e : Finset ι}
    (b : Probe.{1, 1} D e) {x y : F L}
    (hx : (Set.range (cut x)).Finite) (hy : (Set.range (cut y)).Finite)
    {a1 b1 a2 b2 : ℝ} (hc1 : InCap a1 b1 x) (hc2 : InCap a2 b2 y) :
    b.link.cost x y =
      (2 * b.g * ((∫ t, b.ht (cut x t)) + ∫ t, b.ht (cut y t)) +
        ∑ i ∈ e, ∫ t, b.pgap i (cut x t) (cut y t)) / b.den := by
  classical
  have hmeas_cut : ∀ {z : F L}, (Set.range (cut z)).Finite → ∀ u : L, MeasurableSet {t : ℝ | cut z t = u} := by
    intro z _ u
    exact (show Set.OrdConnected {t : ℝ | cut z t = u} from ⟨fun s hs t ht r hr =>
      le_antisymm (hs ▸ (isFil_cut z).anti hr.1) (ht ▸ (isFil_cut z).anti hr.2)⟩).measurableSet
  have hint1 : ∀ {z : F L} {a b0 : ℝ}, (Set.range (cut z)).Finite → InCap a b0 z →
      Integrable (fun t => b.ht (cut z t)) := by
    intro z a b0 hfin hab
    let fx := hfin.toFinset
    let S_set := fx.image (fun u => ‖b.ht u‖)
    have hne : S_set.Nonempty := ⟨‖b.ht (cut z 0)‖,
      Finset.mem_image_of_mem (fun u => ‖b.ht u‖) (hfin.mem_toFinset.mpr ⟨0, rfl⟩)⟩
    let S := S_set.max' hne
    have hbd : ∀ t, ‖b.ht (cut z t)‖ ≤ S := fun t =>
      Finset.le_max' S_set _ (Finset.mem_image_of_mem (fun u => ‖b.ht u‖) (hfin.mem_toFinset.mpr ⟨t, rfl⟩))
    have hsupp : ∀ t, t ∉ Set.Ioc a b0 → b.ht (cut z t) = 0 := fun t ht => by
      rcases not_and_or.mp ht with h1 | h2
      · rw [show cut z t = ⊤ from top_unique <| by
          have := le_iff_cut.mp hab.1 t; rwa [show cut (anchor a : F L) t = ⊤ from by
            change cut (shift (0 : F L) a) t = ⊤; rw [cut_shift, cut_zero, ite_eq_left (by linarith)]] at this,
          b.ht_top]
      · rw [show cut z t = ⊥ from bot_unique <| by
          have := le_iff_cut.mp hab.2 t; rwa [show cut (anchor b0 : F L) t = ⊥ from by
            change cut (shift (0 : F L) b0) t = ⊥; rw [cut_shift, cut_zero, ite_eq_right (by linarith)]] at this,
          b.ht_bot]
    have hmeas : Measurable (fun t => b.ht (cut z t)) := fun s _ => by
      have : (fun t => b.ht (cut z t)) ⁻¹' s = ⋃ u ∈ fx.filter (fun u => b.ht u ∈ s), {t | cut z t = u} := by
        ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
        constructor
        · intro h; exact ⟨cut z t, ⟨hfin.mem_toFinset.mpr ⟨t, rfl⟩, h⟩, rfl⟩
        · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
      rw [this]
      exact Finset.measurableSet_biUnion _ fun u _ => hmeas_cut hfin u
    have hdom : Integrable ((Set.Ioc a b0).indicator (fun _ => S)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (C := S) (s := Set.Ioc a b0) (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc a b0
    · rw [Set.indicator_of_mem ht]; exact hbd t
    · rw [Set.indicator_of_notMem ht, hsupp t ht, norm_zero]
  have hint2 : ∀ i, Integrable (fun t => b.pgap i (cut x t) (cut y t)) := fun i => by
    let a := min a1 a2; let b0 := max b1 b2
    let fx := hx.toFinset; let fy := hy.toFinset
    let fn : L × L → ℝ := fun p => ‖b.pgap i p.1 p.2‖
    let S := (fx ×ˢ fy).image fn
    have hne : S.Nonempty := ⟨fn (cut x 0, cut y 0),
      Finset.mem_image_of_mem fn (Finset.mem_product.mpr
        ⟨hx.mem_toFinset.mpr ⟨0, rfl⟩, hy.mem_toFinset.mpr ⟨0, rfl⟩⟩)⟩
    let M := S.max' hne
    have hM : ∀ t, ‖b.pgap i (cut x t) (cut y t)‖ ≤ M := fun t => by
      change fn (cut x t, cut y t) ≤ S.max' hne
      exact Finset.le_max' S (fn (cut x t, cut y t)) (Finset.mem_image_of_mem fn (Finset.mem_product.mpr
        ⟨hx.mem_toFinset.mpr ⟨t, rfl⟩, hy.mem_toFinset.mpr ⟨t, rfl⟩⟩))
    have hsupp : ∀ t, t ∉ Set.Ioc a b0 → b.pgap i (cut x t) (cut y t) = 0 := fun t ht => by
      rcases not_and_or.mp ht with hl | hr
      · have hta : t ≤ a := not_lt.mp hl
        have hx' : cut x t = ⊤ := top_unique <| by
          have := le_iff_cut.mp hc1.1 t; rwa [show cut (anchor a1 : F L) t = ⊤ from by
            change cut (shift (0 : F L) a1) t = ⊤; rw [cut_shift, cut_zero, ite_eq_left (by linarith [min_le_left a1 a2])]] at this
        have hy' : cut y t = ⊤ := top_unique <| by
          have := le_iff_cut.mp hc2.1 t; rwa [show cut (anchor a2 : F L) t = ⊤ from by
            change cut (shift (0 : F L) a2) t = ⊤; rw [cut_shift, cut_zero, ite_eq_left (by linarith [min_le_right a1 a2])]] at this
        rw [hx', hy', b.pgap_top]
      · have htb : b0 < t := lt_of_not_ge hr
        have hx' : cut x t = ⊥ := bot_unique <| by
          have := le_iff_cut.mp hc1.2 t; rwa [show cut (anchor b1 : F L) t = ⊥ from by
            change cut (shift (0 : F L) b1) t = ⊥; rw [cut_shift, cut_zero, ite_eq_right (by linarith [le_max_left b1 b2])]] at this
        have hy' : cut y t = ⊥ := bot_unique <| by
          have := le_iff_cut.mp hc2.2 t; rwa [show cut (anchor b2 : F L) t = ⊥ from by
            change cut (shift (0 : F L) b2) t = ⊥; rw [cut_shift, cut_zero, ite_eq_right (by linarith [le_max_right b1 b2])]] at this
        rw [hx', hy', b.pgap_bot]
    have hmeas : Measurable (fun t => b.pgap i (cut x t) (cut y t)) := fun s _ => by
      have : (fun t => b.pgap i (cut x t) (cut y t)) ⁻¹' s =
          ⋃ p ∈ (fx ×ˢ fy).filter (fun p => b.pgap i p.1 p.2 ∈ s),
            ({t | cut x t = p.1} ∩ {t | cut y t = p.2}) := by
        ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_product, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨(cut x t, cut y t), ⟨⟨hx.mem_toFinset.mpr ⟨t, rfl⟩, hy.mem_toFinset.mpr ⟨t, rfl⟩⟩, h⟩, rfl, rfl⟩
        · rintro ⟨⟨u, v⟩, ⟨_, h⟩, rfl, rfl⟩; exact h
      rw [this]
      exact Finset.measurableSet_biUnion _ fun p _ => (hmeas_cut hx p.1).inter (hmeas_cut hy p.2)
    have hdom : Integrable ((Set.Ioc a b0).indicator (fun _ => M)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (C := M) (s := Set.Ioc a b0) (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc a b0
    · rw [Set.indicator_of_mem ht]; exact hM t
    · rw [Set.indicator_of_notMem ht, hsupp t ht, norm_zero]
  have ix := hint1 hx hc1
  have iy := hint1 hy hc2
  have ig := hint2
  have hxy : Integrable (fun t => 2 * b.g * (b.ht (cut x t) + b.ht (cut y t))) :=
    (ix.add iy).const_mul _
  have hsum : Integrable (fun t => ∑ i ∈ e, b.pgap i (cut x t) (cut y t)) :=
    integrable_finsetSum _ fun i _ => ig i
  unfold Link.cost link; dsimp only
  rw [integral_div, integral_add hxy hsum, integral_const_mul, integral_add ix iy,
    integral_finsetSum _ fun i _ => ig i]

end Probe

/-! ## 3. `WC.Bundle` Rebate Loss & `EventV` (`Assembly/Event.lean`) -/

section BundleLoss
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem bundle_loss_rebate {A : W.Bundle} {X Y : A.obj.Cut} (hx : A.Good X) (hy : A.Good Y)
    (s : Finset V) (d : ℝ) :
    A.price X + A.price Y + ∑ v ∈ s, wt v * sortLoss (A.trace v d) X Y ≤
      A.price (X ⊓ Y) + A.price (X ⊔ Y) := by
  have hbar_id (v : V) : (WC.Sound.spec_id A v).bar d = Stage.Obj.id (A.bar v d) := by
    apply Obj.Hom.ext; intro z
    obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
    exact (Tower.Hom.win_cls (f := (A.loc v).id) _ _ x).trans rfl
  have h := WC.Sound.rebate (WC.Sound.integral_id A) X Y s (fun v => sortLoss (A.trace v d) X Y)
    (fun v _ => ⟨_, d, WC.Sound.spec_id A v, by
      unfold WC.Bundle.Spec.defect sortLoss
      rw [Stage.Obj.Hom.id_map, hbar_id v, Stage.Obj.Hom.id_map]⟩)
  rw [Stage.Obj.Hom.id_comap, Stage.Obj.Hom.id_map, WithBot.coe_zero, add_zero, hx.price, hy.price,
    (WC.Bundle.Good.inf' hx hy).price, (WC.Bundle.Good.sup' hx hy).price] at h
  simpa only [← WithBot.coe_add, WithBot.coe_le_coe] using h

theorem bundle_lattice_good (A : W.Bundle) : Terminal.IsSublattice {x | A.Good x} :=
  ⟨fun ha hb => WC.Bundle.Good.inf' ha hb, fun ha hb => WC.Bundle.Good.sup' ha hb⟩

end BundleLoss

end Conjectures.Bsd.ShaAccessExact
