import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ConvexAndProd

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# ArenaTopClean.TerminalAndTail — `Terminal.{Link,Stage,Short,Renew,Interpolate,Switch,Tail}`

Clean self-contained proof stack over merged `M20Edge`.
-/

noncomputable section

namespace Conjectures.Bsd.ArenaTopClean.EdgeCtx.Term

open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR
open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ArenaTopClean.EdgeCtx
open Filter MeasureTheory Topology
open Set hiding pair_comm
open scoped unitInterval

def cutoff : ℝ := 1e90
def tail : ℝ := 1e-100
def width : ℝ := cutoff + cutoff

lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
lemma width_pos : 0 < width := add_pos cutoff_pos cutoff_pos
lemma tail_pos : 0 < tail := by norm_num [tail]

def side {k : ℕ} (i : Fin k) : Bool → Fin (k + 1)
  | false => i.castSucc
  | true => i.succ

lemma side_false {k : ℕ} (i : Fin k) : side i false = i.castSucc := rfl
lemma side_true {k : ℕ} (i : Fin k) : side i true = i.succ := rfl

abbrev Step (n k : ℕ) := Fin n × Fin k
abbrev Moves (n k : ℕ) := Step n k → Bool → Set Gate

def trim {X : Type*} [BTCone X] (a x : X) : X :=
  x ⊓ shift a cutoff ⊔ shift a (-cutoff)

def Invariant [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (H : F L) : Prop :=
  ∀ step b g, g ∈ moves step b → m.act g H = H

lemma act_trim [FlagTheory.{1}] {L : Type 1} [RankLat L] (m : Meter (F L)) (g : Gate) (a x : F L) :
    m.act g (trim a x) = trim (m.act g a) (m.act g x) := by
  have h := (m.action g).embed
  unfold trim Meter.act gateAct
  rw [h.push_sup, h.push_inf, h.toPush.push_shift, h.toPush.push_shift]

/-! ## 1. `Link` and `Short` (`Terminal/Link.lean`, `Terminal/Short.lean`) -/

structure Link {L : Type 1} [RankLat L] (dom : Set L) where
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  fee : L → L → ℝ
  bot : fee ⊥ ⊥ = 0
  top : fee ⊤ ⊤ = 0
  bound {a b} : a ∈ dom → b ∈ dom → |len a - len b| ≤ fee a b
  submod {a b c d} : a ∈ dom → b ∈ dom → c ∈ dom → d ∈ dom →
    fee (a ⊓ c) (b ⊓ d) + fee (a ⊔ c) (b ⊔ d) ≤ fee a b + fee c d

namespace Link
variable {L : Type 1} [RankLat L] {D : Set L} (p : Link D)

structure Free (a b : L) : Prop where
  left : a ∈ D
  right : b ∈ D
  zero : p.fee a b = 0

def cost [FlagTheory.{1}] (x y : F L) : ℝ := ∫ t, p.fee (cut x t) (cut y t)

theorem nonneg {a b} (ha : a ∈ D) (hb : b ∈ D) : 0 ≤ p.fee a b :=
  (abs_nonneg _).trans (p.bound ha hb)

theorem free_top : p.Free ⊤ ⊤ := ⟨p.top_mem, p.top_mem, p.top⟩
theorem free_bot : p.Free ⊥ ⊥ := ⟨p.bot_mem, p.bot_mem, p.bot⟩

variable {p} {a b c d : L}

theorem Free.len_eq (h : p.Free a b) : len a = len b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp ((p.bound h.left h.right).trans h.zero.le))

theorem Free.lattice (h : p.Free a b) (k : p.Free c d) :
    p.Free (a ⊓ c) (b ⊓ d) ∧ p.Free (a ⊔ c) (b ⊔ d) := by
  have i := p.lattice.infClosed h.left k.left
  have i' := p.lattice.infClosed h.right k.right
  have j := p.lattice.supClosed h.left k.left
  have j' := p.lattice.supClosed h.right k.right
  have l := p.submod h.left h.right k.left k.right
  rw [h.zero, k.zero] at l
  exact ⟨⟨i, i', by linarith [p.nonneg i i', p.nonneg j j']⟩,
    ⟨j, j', by linarith [p.nonneg i i', p.nonneg j j']⟩⟩

variable [FlagTheory.{1}] (p)

def Match (x y : F L) : Prop := ∀ t, p.Free (cut x t) (cut y t)

variable {x y z w : F L} {p}

theorem Match.len_eq (h : p.Match x y) : len x = len y := by
  rw [len_eq_cut, len_eq_cut]
  simp_rw [tailLen, fun t => (h t).len_eq]

theorem Match.cost (h : p.Match x y) : p.cost x y = 0 := by
  simp [Link.cost, fun t => (h t).zero]

theorem Match.shift (h : p.Match x y) (r : ℝ) : p.Match (shift x r) (shift y r) :=
  fun t => by rw [cut_shift, cut_shift]; exact h _

private abbrev Duo (L : Type 1) := WProd (fun _ : Bool => L) (fun _ => ⟨1, one_pos⟩)
private def bothCut (a b : L) : Duo L := WProd.mk (fun i => if i then b else a)
private def both (x y : F L) : F (Duo L) := WProd.join (fun i => if i then y else x)

private theorem both_cut (x y : F L) (t : ℝ) :
    cut (both x y) t = bothCut (cut x t) (cut y t) := by
  rw [both, WProd.cut_join]
  exact WProd.ext (by rintro (_ | _) <;> rfl)

private theorem both_chord (x y z w : F L) (t : I) :
    both (chord x z t) (chord y w t) = chord (both x y) (both z w) t := by
  apply WProd.get_ext
  rintro (_ | _) <;> rw [both, WProd.get_join, WProd.get_chord,
    both, both, WProd.get_join, WProd.get_join] <;> rfl

theorem cost_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hz : SimpleOn D z) (hw : SimpleOn D w) (t : I) :
    p.cost (chord x z t) (chord y w t) ≤
      (1 - (t : ℝ)) * p.cost x y + t * p.cost z w := by
  let U : Set (Duo L) := {a | ∀ i, a i ∈ D}
  have hU : IsSublattice U :=
    ⟨fun ha hb i => p.lattice.infClosed (ha i) (hb i),
     fun ha hb i => p.lattice.supClosed (ha i) (hb i)⟩
  have s {x y} (hx : SimpleOn D x) (hy : SimpleOn D y) : SimpleOn U (both x y) := by
    constructor
    · apply (hx.simple.finite.image2 bothCut hy.simple.finite).subset
      rintro _ ⟨r, rfl⟩
      rw [both_cut]
      exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
    · intro r; rw [both_cut]; rintro (_ | _)
      · exact hx.mem r
      · exact hy.mem r
  let f (a : Duo L) := p.fee (a false) (a true)
  have e (x y) : p.cost x y = spread f (both x y) := by
    rw [spread_eq_integral (show f ⊤ = 0 from p.top)]
    simp_rw [both_cut]
    rfl
  rw [e, e, e, both_chord]
  exact (s hx hy).spread_chord_le (s hz hw) hU p.bot
    (fun _ ha _ hb => p.submod (ha _) (ha _) (hb _) (hb _)) t

private theorem area {R M : ℝ} (hR : 0 ≤ R) (w : ℝ → ℝ)
    (hw : Monotone w) (lo : ∀ t, 0 ≤ w t) (hi : ∀ t, w t ≤ M)
    {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ t, |f t| ≤ w t - w (t - R)) :
    |∫ t, f t| ≤ R * M := by
  refine abs_integral_le_integral_abs.trans ?_
  have hl := tendsto_setIntegral_of_monotone (s := fun a : ℝ => Ioc (-a) a)
    (fun _ => measurableSet_Ioc) (fun _ _ hab => Ioc_subset_Ioc (neg_le_neg hab) hab)
    hf.abs.integrableOn
  have he : (⋃ a : ℝ, Ioc (-a) a) = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr ⟨|x| + 1, by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  rw [he, setIntegral_univ] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have e : -a ≤ a := by linarith
  rw [← intervalIntegral.integral_of_le e]
  have i {s t} : IntervalIntegrable w volume s t := hw.intervalIntegrable
  have j : IntervalIntegrable (fun t => w (t - R)) volume (-a) a :=
    Monotone.intervalIntegrable (fun _ _ h => hw (by gcongr))
  apply (intervalIntegral.integral_mono e hf.abs.intervalIntegrable (i.sub j) h).trans
  rw [intervalIntegral.integral_sub i j, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm i i i,
    intervalIntegral.integral_symm _ (-a), intervalIntegral.integral_symm _ a]
  have l : 0 ≤ ∫ t in -a - R..-a, w t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => lo _)
  have u : (∫ t in a - R..a, w t) ≤ ∫ _t in a - R..a, M :=
    intervalIntegral.integral_mono (by linarith) i intervalIntegrable_const hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at u
  linarith

private theorem fell (hc : c ∈ D) (hd : d ∈ D) (h : p.Free a b) :
    p.fee (a ⊔ c) (b ⊔ d) ≤ p.fee c d := by
  linarith [p.submod h.left h.right hc hd, h.zero, p.nonneg
    (p.lattice.infClosed h.left hc) (p.lattice.infClosed h.right hd)]

private theorem inc {a' : L} (c : L) (ha : a ≤ a') :
    len (a' ⊓ c) - len (a ⊓ c) = len (a' ⊓ (a ⊔ c)) - len a := by
  have h := len_val a' (a ⊔ c)
  rw [← sup_assoc, sup_eq_left.mpr ha] at h
  linarith [len_val a' c, len_val a c]

private theorem drop {a' b' : L} (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    |(len (a' ⊓ c) - len (a ⊓ c)) - (len (b' ⊓ d) - len (b ⊓ d))| ≤
    p.fee (a ⊔ c) (b ⊔ d) - p.fee (a' ⊔ c) (b' ⊔ d) := by
  rw [inc _ ha, inc _ hb, h.len_eq, sub_sub_sub_cancel_right]
  have i := p.lattice.supClosed h.left hc
  have j := p.lattice.supClosed h.right hd
  apply (p.bound (p.lattice.infClosed h'.left i) (p.lattice.infClosed h'.right j)).trans
  have k := p.submod h'.left h'.right i j
  rw [← sup_assoc, sup_eq_left.mpr ha, ← sup_assoc, sup_eq_left.mpr hb, h'.zero] at k
  linarith

private theorem falls {a' b' : L} (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    p.fee (a' ⊔ c) (b' ⊔ d) ≤ p.fee (a ⊔ c) (b ⊔ d) := by
  have k := p.submod h'.left h'.right (p.lattice.supClosed h.left hc) (p.lattice.supClosed h.right hd)
  rw [← sup_assoc, sup_eq_left.mpr ha, ← sup_assoc, sup_eq_left.mpr hb, h'.zero] at k
  linarith [p.nonneg (p.lattice.infClosed h'.left (p.lattice.supClosed h.left hc))
    (p.lattice.infClosed h'.right (p.lattice.supClosed h.right hd))]

structure Short (p : Link D) (x y x' y' : F L) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  start : p.Match x y
  stop : p.Match x' y'
  left : x' ∈ Icc x (shift x R)
  right : y' ∈ Icc y (shift y R)

private def tile (x z : F L) : ℝ → ℝ := layer (fun U => pair (ind U) z) x

private theorem quad (x z x' z' y w y' w' : F L) :
    (pair x' z' - pair x z) - (pair y' w' - pair y w) =
      ∫ t, (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t) := by
  have h1 : Integrable (tile x' z') := integrable_layer_pair x' z'
  have h2 : Integrable (tile x z) := integrable_layer_pair x z
  have h3 : Integrable (tile y' w') := integrable_layer_pair y' w'
  have h4 : Integrable (tile y w) := integrable_layer_pair y w
  have s1 := integral_sub (h1.sub h2) (h3.sub h4)
  have s2 := integral_sub h1 h2
  have s3 := integral_sub h3 h4
  dsimp only [Pi.sub_apply] at s1 s2 s3
  rw [s1, s2, s3]
  unfold tile
  simp only [integral_layer_pair]

private theorem quad_int (x z x' z' y w y' w' : F L) :
    Integrable (fun t => (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t)) :=
  ((integrable_layer_pair ..).sub (integrable_layer_pair ..)).sub
    ((integrable_layer_pair ..).sub (integrable_layer_pair ..))

theorem Short.indicator {x y x' y' : F L} {R : ℝ}
    (s : p.Short x y x' y' R) (hc : c ∈ D) (hd : d ∈ D) :
    |(pair (ind c) x' - pair (ind c) x) - (pair (ind d) y' - pair (ind d) y)| ≤
    R * p.fee c d := by
  rw [pair_comm _ x', pair_comm _ x, pair_comm _ y', pair_comm _ y, quad]
  refine area s.nonneg (fun t => p.fee (cut x t ⊔ c) (cut y t ⊔ d)) ?_ ?_ ?_ (quad_int ..) ?_
  · intro r t h
    exact falls hc hd (s.start t) (s.start r) (antitone_cut x h) (antitone_cut y h)
  · exact fun t => p.nonneg (p.lattice.supClosed (s.start t).left hc)
      (p.lattice.supClosed (s.start t).right hd)
  · exact fun t => fell hc hd (s.start t)
  intro t
  simp only [tile, layer, pair_ind, sub_sub_sub_cancel_right]
  apply (drop hc hd (s.start t) (s.stop t)
    (le_iff_cut.mp s.left.1 t) (le_iff_cut.mp s.right.1 t)).trans
  refine sub_le_sub le_rfl (falls hc hd (s.stop t) (s.start (t - R)) ?_ ?_) <;> rw [← cut_shift]
  · exact le_iff_cut.mp s.left.2 t
  · exact le_iff_cut.mp s.right.2 t

theorem Short.bound {x y x' y' : F L} {R : ℝ} (s : p.Short x y x' y' R)
    {z w : F L} (hz : SimpleOn D z) (hw : SimpleOn D w) :
    |(pair z x' - pair z x) - (pair w y' - pair w y)| ≤ R * p.cost z w := by
  rw [quad, cost, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (quad_int ..).abs
    ((hz.simple.integrable₂ hw.simple p.bot p.top).const_mul R) ?_
  intro t
  have e (v : F L) : pair (anchor 1) v = len v := by rw [pair_comm, pair_anchor, one_mul]
  simp only [tile, layer, ind_top, e, s.start.len_eq, s.stop.len_eq]
  apply le_of_eq_of_le _ (s.indicator (hz.mem t) (hw.mem t))
  congr 1; ring

end Link

/-! ## 2. `Projection`, `Family`, `Schedule`, and `switching_of_tail` (`Terminal/Tail.lean`) -/

section SwitchSec
variable [FlagTheory.{1}] {n k : ℕ} {L M : Type 1} [RankLat L] [RankLat M]
  {m : Meter (F L)} {moves : Moves n k} {d : ℝ} {S H : F L}

structure Projection (m : Meter (F L)) (moves : Moves n k) (M : Type 1) [RankLat M] (d : ℝ) where
  read : L → M
  grade : Grade d read
  add {x y} : m.Ch univ x → m.Ch univ y →
    pushF read (cadd x y) = cadd (pushF read x) (pushF read y)
  gate (g x y) :
    pair (pushF read (m.act g x)) (pushF read (m.act g y)) =
      pair (pushF read x) (pushF read y)
  dom : Set M
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  mem (a) : read a ∈ dom
  link (step : Step n k) (b : Bool) : Link dom
  free (step b) {a c} :
    (∀ g ∈ moves step b, m.action g a = c) →
    (link step b).Free (read a) (read c)

namespace Projection
variable (p : Projection m moves M d)

abbrev showFlag : F L → F M := pushF p.read

def merit (S : F L) (x : F M) (y : Step n k → F M) : ℝ :=
  n * pair x (p.showFlag S) - width * ∑ step, ∑ b, (p.link step b).cost x (y step)

def Carries (S : F L) (H : F M) (r value : ℝ) : Prop :=
  ∃ x y, SimpleOn p.dom x ∧ (∀ step, SimpleOn p.dom (y step)) ∧
    dist x H ≤ r ∧ value ≤ p.merit S x y

def Won (S H : F L) (v : ℝ) : Prop :=
  p.Carries S (p.showFlag H) (√d) (v * d)

lemma dist_le (x y : F L) : dist (p.showFlag x) (p.showFlag y) ≤ √d * dist x y := by
  simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
    (p.grade.toPush.lipschitz_push (Y := F M)).dist_le_mul x y

lemma matched (step : Step n k) (b : Bool) {x y}
    (h : ∀ g ∈ moves step b, m.act g x = y) :
    (p.link step b).Match (p.showFlag x) (p.showFlag y) := by
  intro t
  rw [p.grade.toPush.cut_push, p.grade.toPush.cut_push]
  exact p.free step b (fun g hg => by rw [← h g hg]; exact ((m.action g).toPush.cut_push ..).symm)

variable {p}

lemma fallback (p : Projection m moves M d) (hd : 0 < d)
    (h : Invariant m moves H) (hS : pair H S = 0) {v : ℝ} (hv : v < 0) :
    p.Won S H v := by
  have win : v * d < n * pair (p.showFlag H) (p.showFlag S) := by
    refine lt_of_lt_of_le (mul_neg_of_neg_of_pos hv hd) (mul_nonneg (Nat.cast_nonneg _) ?_)
    have e := p.grade.le_pair_push (Y := F M) H S
    rw [hS, mul_zero] at e
    exact e
  have ht := Levels.tendsto_round_approx (p.showFlag H)
  have hpair : Tendsto (fun i => pair ((Levels.approx i).round (p.showFlag H)) (p.showFlag S))
      atTop (𝓝 (pair (p.showFlag H) (p.showFlag S))) := by
    simp_rw [pair, size]
    exact (((ht.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds |>.sub
      ((ht.dist tendsto_const_nhds).pow 2)).div_const 2
  obtain ⟨i, hi, hi'⟩ := ((hpair.const_mul (n : ℝ)).eventually_const_lt win
    |>.and (Metric.tendsto_nhds.mp ht (√d) (Real.sqrt_pos.mpr hd))).exists
  let x := (Levels.approx i).round (p.showFlag H)
  have supp : (Levels.approx i).Supports x := Levels.supports_round ..
  have me : SimpleOn p.dom x := by
    refine ⟨supp.simple, supp.cases_cut (X := F M) (P := (· ∈ p.dom)) p.top_mem p.bot_mem ?_⟩
    intro j
    unfold x
    rw [Levels.cut_round, p.grade.toPush.cut_push]
    exact p.mem _
  have costs (step b) : (p.link step b).cost x x = 0 := by
    apply Link.Match.cost
    refine supp.cases_cut (X := F M) (P := fun a => (p.link step b).Free a a)
      (p.link step b).free_top (p.link step b).free_bot ?_
    intro j
    unfold x
    rw [Levels.cut_round]
    exact p.matched step b (h step b) _
  refine ⟨x, fun _ => x, me, fun _ => me, hi'.le, ?_⟩
  simp only [merit, costs, Finset.sum_const_zero, mul_zero, sub_zero]
  exact hi.le

variable {r v : ℝ} {a : F M}

lemma Carries.change (h : p.Carries S a r v)
    {a' : F M} {r' v' : ℝ} (ha : r + dist a a' ≤ r') (hv : v' ≤ v) :
    p.Carries S a' r' v' := by
  obtain ⟨x, y, hx, hy, gap, credit⟩ := h
  exact ⟨x, y, hx, hy, (dist_triangle ..).trans ((add_le_add gap le_rfl).trans ha), hv.trans credit⟩

lemma Carries.interpolate {a' : F M} {v' : ℝ}
    (h : p.Carries S a r v) (h' : p.Carries S a' r v') (t : I) :
    p.Carries S (chord a a' t) r ((1 - (t : ℝ)) * v + t * v') := by
  obtain ⟨x, y, hx, hy, gap, credit⟩ := h
  obtain ⟨x', y', hx', hy', gap', credit'⟩ := h'
  have hl := sub_nonneg.mpr t.prop.2
  have hr := t.prop.1
  refine ⟨_, _, hx.chord hx' p.lattice t, fun step => (hy step).chord (hy' step) p.lattice t, ?_, ?_⟩
  · apply (dist_chord_le ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left gap hl) (mul_le_mul_of_nonneg_left gap' hr)).trans
    exact le_of_eq (by ring)
  · apply (add_le_add (mul_le_mul_of_nonneg_left credit hl) (mul_le_mul_of_nonneg_left credit' hr)).trans
    have cost := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun step _ =>
        Finset.sum_le_sum (s := Finset.univ) fun b _ =>
          (p.link step b).cost_chord hx (hy step) hx' (hy' step) t) width_pos.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at cost
    have lp := pair_chord x x' (p.showFlag S) t
    have nm := mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n)
    unfold merit; linarith

end Projection

structure Family (m : Meter (F L)) (moves : Moves n k) where
  d : ℝ
  pos : 0 < d
  M : Type 1
  [rankLat : RankLat M]
  proj : Nat.Primes → Projection m moves M d
  limit (x y) :
    Tendsto (fun q => dist ((proj q).showFlag x) ((proj q).showFlag y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2))

instance (f : Family m moves) : RankLat f.M := f.rankLat

namespace Family
variable (f : Family m moves)

lemma pair_limit (x y) :
    Tendsto (fun q => pair ((f.proj q).showFlag x) ((f.proj q).showFlag y))
      cofinite (𝓝 (f.d * pair x y)) := by
  simp_rw [pair, ← mul_div_assoc, mul_sub, mul_add]
  have e (q z) : size ((f.proj q).showFlag z) ^ 2 = f.d * size z ^ 2 :=
    (f.proj q).grade.size_push_sq z
  simp_rw [e]
  exact ((f.limit x y).const_sub _).div_const _

lemma chord_limit (x y : F L) (t : I) :
    Tendsto (fun q => dist (chord ((f.proj q).showFlag x) ((f.proj q).showFlag y) t)
      ((f.proj q).showFlag (chord x y t))) cofinite (𝓝 0) := by
  have hi := (((f.limit x y).const_sub (f.d * dist x y ^ 2)).const_mul
    ((1 - (t : ℝ)) * t)).sqrt
  rw [sub_self, mul_zero, Real.sqrt_zero] at hi
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hi
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (chord_defect (f.proj q).grade.toPush.dist_push_sq_le x y t)

def Won (S H : F L) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in cofinite, (f.proj q).Carries S ((f.proj q).showFlag H)
    (√f.d + ε) (v * f.d)

variable {f} {v : ℝ}

lemma won_of_eventually (h : ∀ᶠ q in cofinite, (f.proj q).Won S H v) : f.Won S H v := by
  intro ε hε
  filter_upwards [h] with q hq
  exact Projection.Carries.change hq (by simpa using hε.le) le_rfl

lemma Won.interpolate {H' : F L} {v' : ℝ} (h : f.Won S H v) (h' : f.Won S H' v') (t : I) :
    f.Won S (chord H H' t) ((1 - (t : ℝ)) * v + t * v') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε),
    (f.chord_limit H H' t).eventually_lt_const (half_pos hε)] with q a b c
  exact (a.interpolate b t).change (by linarith) (le_of_eq (by ring))

end Family

def Winnable {α : Type*} (m : Meter (F L)) (moves : Moves n k) (S : F L)
    (leaf : α → F L) (good : α → Prop) (v : ℝ) : Prop :=
  ∀ req : Finset α, ∃ f : Family m moves, ∀ a ∈ req, good a →
    ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v

structure Schedule (m : Meter (F L)) (moves : Moves n k) (S : F L) where
  T : Fin (n + 1) → F L
  D : Fin n → Fin (k + 1) → F L
  A : Fin n → F L
  ch_S : m.Ch univ S
  ch_D j i : m.Ch univ (D j i)
  start j : D j 0 = T j.castSucc
  renew j : cadd (D j (Fin.last k)) S = T j.succ
  span : dist (T (Fin.last n)) (T 0) ≤ √n
  tail_le j i : dist (D j i) (trim (A j) (D j i)) ≤ tail
  exists_move j i b : (moves (j, i) b).Nonempty
  step_D j i b g : g ∈ moves (j, i) b → m.act g (D j (side i b)) = D j i.castSucc
  step_A j i b g : g ∈ moves (j, i) b → m.act g (A j) = A j

namespace Schedule
variable (s : Schedule m moves S)

def C (j : Fin n) (i : Fin (k + 1)) : F L := trim (s.A j) (s.D j i)
def gain (H : F L) : ℝ := pair H (s.T (Fin.last n)) - pair H (s.T 0)

lemma step_C j i b g (hg : g ∈ moves (j, i) b) :
    m.act g (s.C j (side i b)) = s.C j i.castSucc := by
  rw [C, act_trim, s.step_A j i b g hg, s.step_D j i b g hg, C]

lemma short (p : Projection m moves M d) (j : Fin n) (i : Fin k) (b : Bool) :
    (p.link (j, i) b).Short
      (shift (p.showFlag (s.A j)) (-cutoff)) (shift (p.showFlag (s.A j)) (-cutoff))
      (p.showFlag (s.C j (side i b))) (p.showFlag (s.C j i.castSucc)) width := by
  have h (a) : p.showFlag (s.C j a) ∈ Icc (shift (p.showFlag (s.A j)) (-cutoff))
      (shift (shift (p.showFlag (s.A j)) (-cutoff)) width) := by
    rw [shift_shift, show -cutoff + width = cutoff by unfold width; ring,
      Projection.showFlag, pushF, ← p.grade.toPush.push_shift, ← p.grade.toPush.push_shift]
    exact ⟨p.grade.toPush.push_mono le_sup_right, p.grade.toPush.push_mono
      (sup_le inf_le_right (monotone_shift _ (by linarith [cutoff_pos])))⟩
  exact ⟨width_pos.le, (p.matched _ b (s.step_A j i b)).shift _,
    p.matched _ b (s.step_C j i b), h _, h _⟩

variable {τ : ℝ} (ht : ∀ j i, dist (s.D j i) (s.C j i) ≤ τ)
include ht

lemma step_bound_of_tail (p : Projection m moves M d) (invariant : Invariant m moves H)
    {x y : F M} (hx : SimpleOn p.dom x) (hy : SimpleOn p.dom y)
    {r} (gap : dist x (p.showFlag H) ≤ r) (j : Fin n) (i : Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width * (∑ b, (p.link (j, i) b).cost x y) + 2 * (r * √d * τ) := by
  have change_trim : pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b, (p.link (j, i) b).cost x y := by
    have f := (abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t := (abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f; rw [side_true] at t; rw [Fintype.sum_bool]; linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d * τ := by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (ht j a) (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  obtain ⟨g, hg⟩ := s.exists_move j i true
  have gate (z) :
      pair (p.showFlag (m.act g H)) (p.showFlag (m.act g z)) =
        pair (p.showFlag H) (p.showFlag z) := p.gate ..
  rw [invariant _ _ _ hg] at gate
  have gD := gate (s.D j (side i true))
  have gC := gate (s.C j (side i true))
  rw [s.step_D j i true g hg, side_true] at gD
  rw [s.step_C j i true g hg, side_true] at gC
  have f := (abs_le.mp (four i.castSucc)).2
  have t := (abs_le.mp (four i.succ)).1
  rw [cross_eq, gC, gD] at f; rw [cross_eq] at t
  linarith only [f, t, change_trim]

theorem carries_bound_of_tail {p : Projection m moves M d} (invariant : Invariant m moves H)
    {r value} (h : p.Carries S (p.showFlag H) r value) :
    value ≤ pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n * k * (2 * (r * √d * τ)) + r * √d * √n := by
  obtain ⟨x, y, hx, hy, gap, credit⟩ := h
  let f z := pair x (p.showFlag z)
  let bill step := ∑ b, (p.link step b).cost x (y step)
  let err := 2 * (r * √d * τ)
  have block (j : Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ) ≤ width * (∑ i, bill (j, i)) + k * err - f S := by
    have a : f (s.D j 0) - f (s.D j (Fin.last k)) ≤ width * (∑ i, bill (j, i)) + k * err := by
      rw [← sum_steps (fun i => f (s.D j i)), show (k : ℝ) * err = ∑ _ : Fin k, err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s.step_bound_of_tail ht p invariant hx (hy _) gap j i
    have b : f (s.D j (Fin.last k)) + f S ≤ f (s.T j.succ) := by
      rw [← s.renew j]
      unfold f Projection.showFlag
      rw [p.add (s.ch_D _ _) s.ch_S, pair_comm, pair_comm x _, pair_comm x _]
      exact pair_cadd ..
    rw [s.start] at a
    linarith only [a, b]
  have total : f (s.T 0) - f (s.T (Fin.last n)) ≤
      width * (∑ step, bill step) + n * (k * err) - n * f S := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block j)
    rw [sum_steps (fun j => f (s.T j)), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at a
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using a
  have four : cross x (p.showFlag H) (p.showFlag (s.T (Fin.last n)))
      (p.showFlag (s.T 0)) ≤ r * √d * √n := by
    rw [mul_assoc]
    exact (cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  rw [cross_eq] at four
  dsimp only [f, err] at total
  apply credit.trans
  change n * pair x (p.showFlag S) - width * ∑ step, bill step ≤ _
  linarith only [four, total]

theorem won_bound_of_tail {f : Family m moves} {v : ℝ} {nearby : F L}
    (invariant : Invariant m moves H) (approx : dist nearby H ≤ 1)
    (win : f.Won S nearby v) :
    v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  have lim := (((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d * (n * k * (6 * τ)))).add_const (f.d * (3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h
  have close := ((f.proj q).dist_le nearby H).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a := s.carries_bound_of_tail ht invariant (r := 3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d), Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]

theorem switching_of_tail {α : Type*} (leaf : α → F L) (good : α → Prop) [DecidablePred good]
    (leaf_invariant : ∀ a, Invariant m moves (leaf a)) (orthog : ∀ a, pair (leaf a) S = 0)
    (invariant : Invariant m moves H)
    (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
    (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
    {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  let indicator a := if good a then (1 : ℝ) else 0
  have key (t : Blend α) : ∃ req : Finset α, ∀ f : Family m moves,
      (∀ a ∈ req, good a → ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2 * t.avg indicator - 1) * v) := by
    induction t with
    | leaf a =>
      refine ⟨{a}, fun f h => Family.won_of_eventually ?_⟩
      by_cases ha : good a
      · norm_num [Blend.avg, indicator, ha]; exact h a (by simp) ha
      · exact .of_forall fun q => (f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg, indicator, ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A, hA⟩ := hl
      obtain ⟨B, hB⟩ := hr
      classical
      refine ⟨A ∪ B, fun f h => ?_⟩
      rw [Blend.avg, Blend.eval]
      convert (hA f (fun a ha => h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha => h a (Finset.mem_union_right _ ha))) u using 1
      ring
  obtain ⟨req, hr⟩ := key tree
  obtain ⟨f, hf⟩ := avail req
  apply le_trans _ (s.won_bound_of_tail ht invariant approx (hr f hf))
  change 9 / 10 ≤ tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

end Schedule
end SwitchSec
end Conjectures.Bsd.ArenaTopClean.EdgeCtx.Term
