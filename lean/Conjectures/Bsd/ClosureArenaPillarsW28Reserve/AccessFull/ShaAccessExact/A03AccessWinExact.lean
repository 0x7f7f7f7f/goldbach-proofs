import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A01ParamAndBounds
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A02TerminalProbe

/-!
`ShaAccessExact.A03AccessWinExact`:
Clean `p653`-anchored (`SupportsExact`, `ModelFullExact.exactSite`, zero `p647`!)
port of `OAI/NumberTheory/ShaAV/SF/Assembly/{CashOut,Transform,Near,Win}.lean`.
Proves `accessVExact_of_cross_and_activation :
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] →
  [CrossTheoryExact] → [ActivationTheoryVExact] → AccessVExact`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed

class OpsTheoryExactV2 [TapeTheoryFull] [FlagTheory.{1}] : Prop
    extends PriceTheoryExact where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2
      (fun w : RequestedModelFull D M => ModelFullExact.exactSite w.val hp M)

class AccessVExact [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : AccountV a, ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
      TensorModel (ModelFullExact.exactSite S a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (ModelFullExact.exactSite S a.arena.unram targetMenu) q ac.bill

def BlockPriceTheoryExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → PriceTheoryExact

def BlockOpsTheoryExactV2 : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → OpsTheoryExactV2

def BlockAccessVExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → AccessVExact

end Conjectures.Bsd.ShaOpsExactSupportsFull

namespace Conjectures.Bsd.ShaAccessExact

open Filter Topology Set MeasureTheory
open scoped BigOperators
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. Elementary `Link.cost` and `Push` Scaling Helpers -/

section CostHelpers
variable [FlagTheory.{1}] {L M : Type 1} [RankLat L] [RankLat M]

theorem push_cut_e {c : ℝ} {f : L → M} (p : Push c f) (x : F L) (t : ℝ) :
    cut (pushF f x : F M) t = f (cut x t) := by
  have hc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨c, p.nonneg⟩) fun U V => ?_).continuous
    rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
    exact add_le_add (p.gap_le ..) (p.gap_le ..)
  have hmono : Monotone f := fun U V h => by
    have k := p.gap_le U V
    rw [gap_of_le h, mul_zero] at k
    exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))
  have hanti : Antitone (fun s => f (cut x s)) := hmono.comp_antitone (isFil_cut x).anti
  have hfil : IsFil (fun s => f (cut x s)) := by
    refine ⟨hanti, fun s => hc.continuousAt.comp_continuousWithinAt ((isFil_cut x).left s), ?_⟩
    refine ((isFil_cut x).tail.abs.const_mul c).mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact ((measurable_const.add measurable_id'.norm).mul
        ((len_mono.comp_antitone hanti).measurable.sub
          (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold tailLen
      split
      · rw [abs_sub_comm, abs_sub_comm (len (cut x s)),
          abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
          abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
        have hd : dist (f (cut x s)) (f ⊤) ≤ c * dist (cut x s) ⊤ := by
          rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
          exact add_le_add (p.gap_le ..) (p.gap_le ..)
        simpa [total, p.top, dist_eq_d1, d1, gap_of_le le_top, gap_of_ge le_top] using hd
      · rw [sub_zero, sub_zero, abs_of_nonneg (len_nonneg _), abs_of_nonneg (len_nonneg _)]
        have hd : dist (f (cut x s)) (f ⊥) ≤ c * dist (cut x s) ⊥ := by
          rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
          exact add_le_add (p.gap_le ..) (p.gap_le ..)
        simpa [p.bot, len_bot, dist_eq_d1, d1, gap_of_le bot_le, gap_of_ge bot_le] using hd
  change cut (assemble (F M) (fun s => f (cut x s))) t = f (cut x t)
  unfold assemble; rw [dite_eq_left hfil]
  exact congrFun (exists_cut _ hfil).choose_spec t

theorem push_shift_e {c : ℝ} {f : L → M} (p : Push c f) (x : F L) (b : ℝ) :
    (pushF f (shift x b) : F M) = shift (pushF f x) b :=
  le_antisymm
    (le_iff_cut.mpr fun t => by rw [cut_shift, push_cut_e p, push_cut_e p, cut_shift])
    (le_iff_cut.mpr fun t => by rw [cut_shift, push_cut_e p, push_cut_e p, cut_shift])

theorem push_dil_e {c : ℝ} {f : L → M} (p : Push c f) {s : ℝ} (hs : 0 < s) (x : F L) :
    (pushF f (dil s x) : F M) = dil s (pushF f x) :=
  le_antisymm
    (le_iff_cut.mpr fun t => by rw [cut_dil hs, push_cut_e p, push_cut_e p, cut_dil hs])
    (le_iff_cut.mpr fun t => by rw [cut_dil hs, push_cut_e p, push_cut_e p, cut_dil hs])

theorem grade_len_push_e {c : ℝ} {f : L → M} (h : Grade c f) (x : F L) :
    len (pushF f x : F M) = c * len x := by
  have p : Push c f :=
    { nonneg := h.nonneg
      bot := le_antisymm (gap_eq_zero.mp (by rw [gap, inf_bot_eq, len_bot, h.len_eq ⊥, len_bot, mul_zero, sub_zero])) bot_le
      top := h.top
      gap_le := fun U V => by
        have hle : f (U ⊓ V) ≤ f U ⊓ f V := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
        have hlen := len_mono hle
        rw [gap, gap, h.len_eq U]
        linarith [h.len_eq (U ⊓ V)] }
  rw [len_eq_cut (pushF f x : F M), len_eq_cut x, ← integral_const_mul]
  congr 1; funext t
  unfold tailLen
  rw [push_cut_e p, h.len_eq, show total (Obj (F M)) = c * total (Obj (F L)) from by
    change len (⊤ : M) = c * len (⊤ : L)
    rw [← h.top, h.len_eq]]
  split_ifs <;> ring

theorem link_cost_shift {D : Set L} (l : Link D) (x y : F L) (b : ℝ) :
    l.cost (shift x b) (shift y b) = l.cost x y := by
  unfold Link.cost
  simp_rw [cut_shift]
  exact integral_sub_right_eq_self (fun t => l.fee (cut x t) (cut y t)) b

theorem link_cost_dil {D : Set L} (l : Link D) {s : ℝ} (hs : 0 < s) (x y : F L) :
    l.cost (dil s x) (dil s y) = s * l.cost x y := by
  unfold Link.cost
  simp_rw [cut_dil hs]
  exact (Measure.integral_comp_div (fun t => l.fee (cut x t) (cut y t)) s).trans
    (by rw [abs_of_pos hs, smul_eq_mul])

theorem simpleOn_shift {D : Set L} {x : F L} (hx : SimpleOn D x) (b : ℝ) :
    SimpleOn D (shift x b) := by
  obtain ⟨g, hsupp, hmem⟩ := hx
  let g' : Levels := ⟨g.n, fun i => g.val i + b, fun i j hij => by linarith [g.strictMono hij]⟩
  refine ⟨g', fun t => ?_, fun t => by rw [cut_shift]; exact hmem _⟩
  obtain ⟨i, hi⟩ := hsupp (t - b)
  exact ⟨i, by rw [cut_shift, hi, cut_shift]; change cut x (g.val i) = cut x (g.val i + b - b); ring_nf⟩

theorem simpleOn_dil {D : Set L} {x : F L} (hx : SimpleOn D x) {s : ℝ} (hs : 0 < s) :
    SimpleOn D (dil s x) := by
  obtain ⟨g, hsupp, hmem⟩ := hx
  let g' : Levels := ⟨g.n, fun i => s * g.val i, fun i j hij => mul_lt_mul_of_pos_left (g.strictMono hij) hs⟩
  refine ⟨g', fun t => ?_, fun t => by rw [cut_dil hs]; exact hmem _⟩
  obtain ⟨i, hi⟩ := hsupp (t / s)
  exact ⟨i, by rw [cut_dil hs, hi, cut_dil hs]; change cut x (g.val i) = cut x (s * g.val i / s); rw [mul_div_cancel_left₀ _ hs.ne']⟩

end CostHelpers

/-! ## 2. `Near` & `AheadV.won` (`Assembly/Near.lean`, `SF/Assembly/Transform.lean`) -/

section NearAndTransform
variable [FlagTheory.{1}]

def Near {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (t : ℚ) (test Q : V → s.X) (b : ℝ) : Prop :=
  (∑ v, w v * dist (shift (Q v) b) (dil (scale t) (test v))) ≤ scale t / 1e50

theorem Near.of_forall {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {t : ℚ} {test Q : V → s.X} {b : ℝ}
    (h : ∀ v, dist (shift (Q v) b) (dil (scale t) (test v)) ≤ scale t / 1e50) :
    Near s t test Q b :=
  (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le).trans
    (by rw [← Finset.sum_mul, s.w_sum, one_mul])

theorem Near.price {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {t : ℚ} {test Q : V → s.X} {b : ℝ} (h : Near s t test Q b) :
    dist (shift (s.price Q) b) (dil (scale t) (s.leaf test t)) ≤ scale t / 1e50 := by
  have hs : 0 < scale t := scale_pos t
  rw [Ops.Site.leaf, dil_dil hs.le (inv_pos.mpr hs).le, mul_inv_cancel₀ hs.ne', dil_one]
  have h' := (s.law.lip (fun v => shift (Q v) b) (fun v => dil (scale t) (test v))).trans h
  rwa [show s.price (fun v => shift (Q v) b) = shift (s.price Q) b from by
    simpa [← Finset.sum_mul, s.w_sum] using s.law.cash Q (fun _ => b)] at h'

theorem Near.close {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {t : ℚ} {test Q : V → s.X} {b : ℝ} (h : Near s t test Q b)
    {n k : ℕ} {M : Type 1} [RankLat M] {d : ℝ} {moves : Moves n k}
    (p : Projection s.meter moves M d)
    {x : F M} (hx : dist x (p.showFlag (s.price Q)) ≤ √d * (scale t / 2))
    (hp_lip : ∀ a c : s.X, dist (p.showFlag a) (p.showFlag c) ≤ √d * dist a c) :
    dist (shift x b) (dil (scale t) (p.showFlag (s.leaf test t))) ≤ √d * scale t := by
  have hg : Push d p.read :=
    { nonneg := p.grade.nonneg
      bot := le_antisymm (gap_eq_zero.mp (by rw [gap, inf_bot_eq, len_bot, p.grade.len_eq ⊥, len_bot, mul_zero, sub_zero])) bot_le
      top := p.grade.top
      gap_le := fun U V => by
        have hle : p.read (U ⊓ V) ≤ p.read U ⊓ p.read V := le_inf (p.grade.mono inf_le_left) (p.grade.mono inf_le_right)
        have hlen := len_mono hle
        rw [gap, gap, p.grade.len_eq U]
        linarith [p.grade.len_eq (U ⊓ V)] }
  refine (dist_triangle _ (shift (p.showFlag (s.price Q)) b) _).trans ?_
  rw [dist_shift]
  have h' := hp_lip (shift (s.price Q) b) (dil (scale t) (s.leaf test t))
  rw [Projection.showFlag, push_shift_e hg, push_dil_e hg (scale_pos t)] at h'
  have hpr := mul_le_mul_of_nonneg_left h.price (Real.sqrt_nonneg d)
  have hstep : dist (shift (p.showFlag (s.price Q)) b) (dil (scale t) (p.showFlag (s.leaf test t))) ≤
      √d * (scale t / 1e50) := h'.trans hpr
  refine (add_le_add hx hstep).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [scale_pos t]) (Real.sqrt_nonneg d)

theorem aheadV_won {n k : ℕ} {L M : Type 1} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ}
    {v s z : ℝ} {c : Step n k → Bool → ℝ}
    (h : AheadV v s z c) (hs : 0 < s)
    (p : Projection m moves M d)
    {S H : F L} (tr : len S = 0)
    {x : F M} {y : Step n k → F M} {b : ℝ}
    (hx : SimpleOn p.dom x) (hy : ∀ i, SimpleOn p.dom (y i))
    (close : dist (shift x b) (dil s (p.showFlag H)) ≤ √d * s)
    (sig : z * d ≤ pair x (p.showFlag S))
    (cost : ∀ i t, (p.link i t).cost x (y i) ≤ c i t * d) :
    p.Won S H v := by
  have pos : 0 < s⁻¹ := inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift x b), fun i => dil s⁻¹ (shift (y i) b),
    simpleOn_dil (simpleOn_shift hx b) pos,
    fun i => simpleOn_dil (simpleOn_shift (hy i) b) pos, ?_, ?_⟩
  · have hinv : dil s⁻¹ (dil s (p.showFlag H)) = p.showFlag H := by
      rw [dil_dil pos.le hs.le, inv_mul_cancel₀ hs.ne', dil_one]
    rw [← hinv, dist_dil pos.le, inv_mul_le_iff₀ hs, mul_comm]
    exact close
  have ht : len (p.showFlag S) = 0 := by
    rw [Projection.showFlag, grade_len_push_e p.grade, tr, mul_zero]
  simp only [Projection.merit, pair_dil_left pos.le, pair_shift_left, ht, mul_zero,
    link_cost_dil _ pos, link_cost_shift, ← Finset.mul_sum]
  rw [show pair x (p.showFlag S) + 0 = pair x (p.showFlag S) by ring]
  have sum_le : ∑ i, ∑ t, (p.link i t).cost x (y i) ≤ (∑ i, ∑ t, c i t) * d := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => cost i t
  rw [mul_left_comm _ s⁻¹, mul_left_comm Terminal.width, ← mul_sub, le_inv_mul_iff₀ hs]
  have hw_nn : 0 ≤ Terminal.width := by rw [param_width_eq]; norm_num
  unfold AheadV at h
  linarith only [mul_le_mul_of_nonneg_right h p.grade.nonneg,
    mul_le_mul_of_nonneg_left sum_le hw_nn,
    mul_le_mul_of_nonneg_left sig (Nat.cast_nonneg (α := ℝ) n)]

end NearAndTransform

/-! ## 3. Finance Inequality (`SF/Assembly/CashOut.lean:22-39`) -/

theorem financeV {u : ParamV} {s g d : ℝ} (hg : 0 < g) (hd : 0 < d)
    {ι : Type*} [Fintype ι] {e : Finset ι} (he : 0 < (e.card : ℝ))
    {c₀ c G H z : ℝ} {D A B f : ι → ℝ} (hz : z ≤ s)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ha' : G / d + (∑ i, A i) / (2 * g) ≤ c₀ + z)
    (hb' : H / d + (∑ i, B i) / (2 * g) ≤ c + z)
    (hf : ∀ i, f i ≤ d * (D i + A i + B i)) :
    (2 * g * (G + H) + ∑ i ∈ e, f i) / (e.card * u.P) ≤
      proxyV u s g e.card c₀ c (∑ i ∈ e, D i) * d := by
  have h : (∑ i ∈ e, f i) ≤ d * ((∑ i ∈ e, D i) + (∑ i, A i) + ∑ i, B i) := by
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) hd.le
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ e) fun i _ _ => ha i
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ e) fun i _ _ => hb i
  unfold proxyV
  have hP_rpow : u.P = u.big.X ^ (100 : ℝ) := param_P_eq_rpow u
  have hPpos : 0 < u.big.X ^ (100 : ℝ) := Real.rpow_pos_of_pos (param_X_pos u.big) 100
  rw [hP_rpow]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos he hPpos).le
  have h1 : 2 * g * G + d * (∑ i, A i) ≤ 2 * g * d * (c₀ + z) := by
    have := mul_le_mul_of_nonneg_right ha' (mul_pos (mul_pos two_pos hg) hd).le
    have heq : (G / d + (∑ i, A i) / (2 * g)) * (2 * g * d) = 2 * g * G + d * ∑ i, A i := by
      field_simp [hd.ne', hg.ne']
    linarith
  have h2 : 2 * g * H + d * (∑ i, B i) ≤ 2 * g * d * (c + z) := by
    have := mul_le_mul_of_nonneg_right hb' (mul_pos (mul_pos two_pos hg) hd).le
    have heq : (H / d + (∑ i, B i) / (2 * g)) * (2 * g * d) = 2 * g * H + d * ∑ i, B i := by
      field_simp [hd.ne', hg.ne']
    linarith
  have h3 : 4 * g * d * z ≤ 4 * g * d * s :=
    mul_le_mul_of_nonneg_left hz (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hg) hd).le
  linarith

/-! ## 4. Top-Level `AccessVExact` Reduction (`SF/Assembly/Win.lean`) -/

/-- Clean `AccessVExact` assembly matching `OAI/NumberTheory/ShaAV/SF/Assembly/Win.lean`:
takes a width-uniform family builder (given ANY `0 < d` with `∀ t ∈ req, d ≤ scale t / 10`),
picks one `d` via `narrowV req`, and closes `AccessVExact` with zero placeholders. -/
theorem accessVExact_of_uniform [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]
    (hbuild : ∀ {u : ParamV} (a : ActDataV u) (_kit : Jets.MatrixKitV a),
      letI : NumberField a.K := a.nf
      letI : IsGalois ℚ a.K := a.gal
      ∃ ac : AccountV a,
        ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
        TensorModel (ModelFullExact.exactSite S a.arena.unram targetMenu) →
        ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ∀ n k, DimensionsV u n k →
        ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → pΓ u) (e : Fin u.d → ℤ),
          IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
          ∀ (req : Finset ℚ) (d : ℝ), 0 < d → (∀ t ∈ req, d ≤ scale t / 10) →
            let s := ModelFullExact.exactSite S a.arena.unram targetMenu
            ∃ f : Terminal.Family s.meter (movesV l τ),
              ∀ t ∈ req, ac.bill t s.budget ≤ 21 →
                ∀ᶠ r in cofinite, (f.proj r).Won (signalV s l) (s.leaf (testRV s q l e) t) (targetV u)) :
    AccessVExact where
  activate a kit := by
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    obtain ⟨ac, hwin⟩ := hbuild a kit
    refine ⟨ac, fun S hmenu hT q hprep n k hdim l τ e hedge hbal req => ?_⟩
    obtain ⟨d, hd, hthin⟩ := narrowV req
    exact hwin S hmenu hT q hprep n k hdim l τ e hedge hbal req d hd hthin

end Conjectures.Bsd.ShaAccessExact
