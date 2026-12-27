import Conjectures.Bsd.PortNeutralUnitary.A23

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
@[simp] alias PortAuxPortNeutralUnitary.chargeBot := Conjectures.Bsd.SeedC03.Sheet.Charge.zero
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Loc.Panel.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Coh.Place.Bound
open Conjectures.Bsd.SeedC03.Coh.Place.Dom
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Comm.dom_iff {v : W.Place} (h : W.Comm A B) : v.Dom A X ↔ v.Dom B X :=
  ⟨fun x => ⟨h.host_iff.mp x.toHost, (or_congr Iff.rfl h.reg_iff).mp x.ok⟩,
   fun x => ⟨h.host_iff.mpr x.toHost, (or_congr Iff.rfl h.reg_iff).mpr x.ok⟩⟩
namespace Place
variable (v : W.Place) {l m u : ℝ} {U V : W.C.Cut}

theorem comm_shift_right (a : W.Bundle A) (t) :
    W.Comm A (v.shift t A) := by
  rcases le_total t 0 with p | p
  · simpa using (v.shift_mono p a).comm.symm
  · exact (v.below_outgoing p a).comm

theorem meet_shift (t) (h : W.Comm A B) :
    W.meet (v.shift t A) (v.shift t B) = v.shift t (W.meet A B) :=
  h.mul_meet (v.bundle_line t)

theorem join_shift (t) (h : W.Comm A B) :
    W.join (v.shift t A) (v.shift t B) = v.shift t (W.join A B) :=
  h.mul_join (v.bundle_line t)
namespace Bound
variable {v} (b : v.Bound l u A B)
include b

theorem comm : W.Comm A B :=
  (v.comm_shift_right b.bundle _).trans b.lo.comm
variable (c : v.Bound l u A C)
include c

theorem meet : v.Bound l u A (W.meet B C) :=
  ⟨b.le, b.bundle, b.lo.meet c.lo, b.hi.meet_below c.hi⟩

theorem join : v.Bound l u A (W.join B C) :=
  ⟨b.le, b.bundle, b.lo.trans (b.hi.comm_left c.hi).join_left, b.hi.join c.hi⟩

theorem latticeCut_join :
    v.latticeCut l u A (W.join B C) = v.latticeCut l u A B ⊔ v.latticeCut l u A C := by
  unfold latticeCut
  rw [b.hi.im_join c.hi, map_sup]

theorem latticeCut_meet :
    v.latticeCut l u A (W.meet B C) = v.latticeCut l u A B ⊓ v.latticeCut l u A C := by
  have e :
      (v.winProj l u A).comap (v.latticeCut l u A (W.meet B C)) =
      (v.winProj l u A).comap (v.latticeCut l u A B ⊓ v.latticeCut l u A C) := by
    rw [comap_inf, (b.meet c).comap_latticeCut,
      b.comap_latticeCut, c.comap_latticeCut, b.hi.im_meet c.hi]
  (focus (rewrite [← (v.epi_winProj l u A).map_comap (U := v.latticeCut l u A (W.meet B C)),
      e, (v.epi_winProj l u A).map_comap]; rotate_left; exact le_trans inf_le_left (le_trans (latticeCut_le v l u A B) (Eq.mpr (congrArg (fun x => (v.win l u A).full ≤ x.full) (tgt_winProj v l u A)) (le_refl (v.win l u A).full))); exact le_trans (latticeCut_le v l u A (W.meet B C)) (Eq.mpr (congrArg (fun x => (v.win l u A).full ≤ x.full) (tgt_winProj v l u A)) (le_refl (v.win l u A).full)); try with_reducible rfl))

theorem gap_latticeCut :
    W.charge.gap (v.latticeCut l u A B) (v.latticeCut l u A C) = W.formGap B C := by
  rw [Charge.gap, ← b.latticeCut_meet c,
    b.charge_latticeCut, (b.meet c).charge_latticeCut,
    (b.hi.comm_left c.hi).gap_meet]
  ring
end Bound
namespace Lat
variable {v}

theorem comm (b : v.Lat A B) : W.Comm A B := by
  obtain ⟨_,_,h⟩ := b
  exact h.comm

theorem meet (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.meet B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.meet k).lat

theorem join (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.join B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.join k).lat
end Lat
section
variable (p : l ≤ u) (a : W.Bundle A)
  (s : U ≤ (v.win l u A).full) (t : V ≤ (v.win l u A).full)
include p a s t

theorem latticeOf_inf :
    v.latticeOf l u A (U ⊓ V) = W.meet (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).meet (v.bound_latticeOf p a V))).mp
  (focus (rewrite [(v.bound_latticeOf p a U).latticeCut_meet (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]; rotate_left; exact p; exact a; exact t; exact p; exact a; exact s; exact p; exact a; exact le_trans inf_le_left s; try with_reducible rfl))

theorem latticeOf_sup :
    v.latticeOf l u A (U ⊔ V) = W.join (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).join (v.bound_latticeOf p a V))).mp
  (focus (rewrite [(v.bound_latticeOf p a U).latticeCut_join (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]; rotate_left; exact p; exact a; exact t; exact p; exact a; exact s; exact p; exact a; exact sup_le s t; try with_reducible rfl))

theorem gap_latticeOf :
    W.formGap (v.latticeOf l u A U) (v.latticeOf l u A V) = W.charge.gap U V := by
  (focus (rewrite [← (v.bound_latticeOf p a U).gap_latticeCut (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf]; rotate_left; exact p; exact a; exact t; exact p; exact a; exact s; try with_reducible rfl))
end
section
variable (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
include p q a

theorem latticeOf_im_winUp :
    v.latticeOf l u A (v.winUp l m u A).im = v.shift m A := by
  have e := v.latticeOf_winUp p q a le_rfl
  (focus (rewrite [map_full, latticeOf_full] at e; rotate_left; exact p; exact a; exact src_winUp v l m u A; try with_reducible rfl))
  exact e
variable (s : U ≤ (v.win l u A).full)
include s

theorem meet_latticeOf_shift :
    W.meet (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf l m A ((v.winUp l m u A).comap U) := by
  have r := p.trans q
  (focus (rewrite [← v.latticeOf_im_winUp p q a, ← latticeOf_inf,
    inf_comm, ← map_comap, latticeOf_winUp]; rotate_left; exact p; exact q; exact a; exact le_trans (comap_le_full (v.winUp l m u A) U) (Eq.mpr (congrArg (fun x => x.full ≤ (v.win l m A).full) (src_winUp v l m u A)) (le_refl (v.win l m A).full)); exact r; exact a; exact s; exact le_trans (im_le_full (v.winUp l m u A)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.win l u A).full) (tgt_winUp v l m u A)) (le_refl (v.win l u A).full)); try with_reducible rfl))

theorem join_latticeOf_shift :
    W.join (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf m u A ((v.winDown l m u A).map U) := by
  have r := p.trans q
  (focus (rewrite [← v.latticeOf_im_winUp p q a, ← latticeOf_sup,
      (v.exact_winUp_winDown p q A).eq,
      ← v.latticeOf_winDown p q A ((v.winDown l m u A).map U),
      comap_map, src_winDown, inf_of_le_left s, sup_comm]; rotate_left; exact r; exact a; exact s; exact le_trans (im_le_full (v.winUp l m u A)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.win l u A).full) (tgt_winUp v l m u A)) (le_refl (v.win l u A).full)); try with_reducible rfl))
end

theorem panel_bot (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A ⊥ = v.shift l A := by
  rw [panel, v.winSpec_bot p a, v.latticeOf_bot p a]

theorem panel_full (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A (W.η.ob A).full = v.shift u A := by
  rw [panel, v.winSpec_full p a, v.latticeOf_full p a]

theorem panel_neg_zero (h A X) :
    v.panel (-h) 0 A X = v.modif h A (v.spec h A X) := by
  rw [panel, latticeOf_neg_zero, winSpec_neg_zero]

theorem shift_panel (l u t A X) :
    v.shift t (v.panel l u A X) = v.panel (l+t) (u+t) A X := by
  rw [panel, shift_latticeOf, shiftCut_winSpec, panel]
namespace Dom
variable {v} (x : v.Dom A X)
include x

theorem bound_panel (p : l ≤ u) :
    v.Bound l u A (v.panel l u A X) :=
  v.bound_latticeOf p x.bundle _

theorem lo_panel (p : l ≤ u) : W.Below (v.shift l A) (v.panel l u A X) :=
  (x.bound_panel p).lo

theorem hi_panel (p : l ≤ u) : W.Below (v.panel l u A X) (v.shift u A) :=
  (x.bound_panel p).hi

theorem panel_point (t) : v.panel t t A X = v.shift t A :=
  (x.hi_panel le_rfl).antisymm (x.lo_panel le_rfl)

theorem panel_eq_modif (p : l ≤ u) :
    v.panel l u A X =
      v.modif (u-l) (v.shift u A) (v.spec (u-l) (v.shift u A) X) := by
  rw [panel, latticeOf_eq_modif, x.winSpec_eq_spec p]

theorem panel_shift (p : l ≤ u) (w : W.Place) (t) :
    v.panel l u (w.shift t A) X = w.shift t (v.panel l u A X) := by
  rw [panel, x.winSpec_shift p, latticeOf_shift, panel]

theorem latticeCut_panel (p : l ≤ u) :
    v.latticeCut l u A (v.panel l u A X) = v.winSpec l u A X :=
  v.latticeCut_latticeOf p x.bundle (x.winSpec_le p)

theorem d_panel (p : l ≤ u) :
    W.d (v.panel l u A X) = W.d (v.shift l A) + v.weight * (u-l) * len X := by
  rw [panel, v.d_latticeOf p x.bundle (x.winSpec_le p), x.charge_winSpec p]

theorem gap_panel_le (p : l ≤ u) (y : v.Dom A Y) :
    W.formGap (v.panel l u A X) (v.panel l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [← (x.bound_panel p).gap_latticeCut (y.bound_panel p),
      x.latticeCut_panel p, y.latticeCut_panel p]
  exact x.gap_winSpec_le p y

theorem panel_meet (p : l ≤ m) (q : m ≤ u) :
    W.meet (v.panel l u A X) (v.shift m A) = v.panel l m A X := by
  rw [panel, v.meet_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winUp_winSpec p q, panel]

theorem panel_join (p : l ≤ m) (q : m ≤ u) :
    W.join (v.panel l u A X) (v.shift m A) = v.panel m u A X := by
  rw [panel, v.join_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winDown_winSpec p q, panel]

theorem panel_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u A Y) :=
  v.latticeOf_mono p x.bundle (x.winSpec_mono p y le)

theorem comm_panel_shift (p : l ≤ u) (t) :
    W.Comm (v.panel l u A X) (v.shift t A) :=
  (x.bound_panel p).comm.symm.trans (v.comm_shift_right x.bundle t)

theorem panel_upper (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l m A X) (v.panel l u A X) := by
  rw [← x.panel_meet p q]
  exact (x.comm_panel_shift (p.trans q) _).meet_left

theorem panel_lower (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l u A X) (v.panel m u A X) := by
  rw [← x.panel_join p q]
  exact (x.comm_panel_shift (p.trans q) _).join_left

theorem integral_panel {g} (p : l ≤ u) (y : v.Dom B Y)
    (i : W.Integral A B g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel l u B Y) g := by
  apply (v.integral_latticeOf_iff p i (x.winSpec_le p) _).mpr
  exact x.map_winSpec p y (W.lift_on ..) (by rwa [i.eta_lift])
variable {s t : ℝ}

theorem panel_interval_mono (p : l ≤ u) (q : s ≤ t) (ls : l ≤ s) (ut : u ≤ t) :
    W.Below (v.panel l u A X) (v.panel s t A X) :=
  (x.panel_upper p ut).trans (x.panel_lower ls q)

theorem integral_panel_eq_width {g} (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (i : W.Integral (v.shift u A) (v.shift t B) g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel s t B Y) g := by
  have q := sub_nonneg.mpr p
  rw [x.panel_eq_modif p, y.panel_eq_modif (sub_nonneg.mp (e.symm ▸ q)), e,
    v.integral_modif_iff q i ((x.shift v u).spec_le q)]
  exact (x.shift v u).map_spec q (y.shift v t) (W.lift_on ..) (by rwa [i.eta_lift])

theorem below_panel_eq_width (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (h : W.Below (v.shift u A) (v.shift t B)) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel s t B Y) := by
  constructor
  rw [(x.hi_panel p).eta]
  apply x.integral_panel_eq_width p e y h.toIntegral
  rw [map_id]
  exact inf_le_left.trans le

theorem below_panel (p : l ≤ u) (y : v.Dom B Y) (h : W.Below A B) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u B Y) :=
  x.below_panel_eq_width p rfl y (h.shift v u) le

theorem mul_panel (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y) :
    W.Below (v.panel l u A X * v.panel s t B Y)
      (v.panel (l+t) (u+t) (A * B) (X * Y)) := by
  have q : s ≤ t := sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr p)
  have x' := x.winSpec_le p
  have y' := y.winSpec_le q
  rw [win_eq_red] at x'
  rw [win_eq_red, e] at y'
  unfold panel
  rw [latticeOf_eq_modif, latticeOf_eq_modif, latticeOf_eq_modif,
      ← x.winSpec_mul_winSpec p y e, e, add_sub_add_right_eq_sub, ← shift_mul_shift]
  exact v.modif_mul_le (sub_nonneg.mpr p) (x.bundle.shift v u) (y.bundle.shift v t) x' y'

theorem panel_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (A * B) (X * (W.η.ob B).full) = v.panel l u A X * B := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_mul_full p b, shift_mul, latticeOf_eq_modif]
  exact v.modif_mul_full (sub_nonneg.mpr p) (x.bundle.shift v u) b s

theorem panel_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (B * A) ((W.η.ob B).full * X) = B * v.panel l u A X := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_full_mul p b, mul_shift, latticeOf_eq_modif]
  exact v.modif_full_mul (sub_nonneg.mpr p) b (x.bundle.shift v u) s
end Dom
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.Component.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Below
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable (W : Coh)

structure Forms (A : W.C.Ob) where
  val : W.C.Ob
  mem : W.Comm A val
variable {W} [W.Strict] {A B C D : W.C.Ob}
namespace Forms

omit [W.Strict] in
theorem ext {x y : W.Forms A} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

omit [W.Strict] in
theorem bundle (x : W.Forms A) : W.Bundle x.val := x.mem.right

omit [W.Strict] in
theorem eta (x : W.Forms A) : W.η.ob x.val = W.η.ob A := x.mem.eta.symm

theorem comm (x y : W.Forms A) : W.Comm x.val y.val :=
  x.mem.symm.trans y.mem

def base (a : W.Bundle A) : W.Forms A := ⟨A, a.comm⟩

instance : ValLat (W.Forms A) where
  le x y := W.Below x.val y.val
  le_refl x := x.bundle.below
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h k := ext (h.antisymm k)
  sup x y := ⟨_, x.mem.trans (x.comm y).join_left.comm⟩
  le_sup_left x y := (x.comm y).join_left
  le_sup_right x y := (x.comm y).join_right
  sup_le _ _ _ := Below.join
  inf x y := ⟨_, x.mem.trans (x.comm y).meet_left.comm.symm⟩
  inf_le_left x y := (x.comm y).meet_left
  inf_le_right x y := (x.comm y).meet_right
  le_inf _ _ _ := Below.meet
  len x := W.d x.val
  len_mono _ _ := Below.d_le
  len_val x y := (add_comm _ _).trans (x.comm y).valuation

theorem le_iff (x y : W.Forms A) : x ≤ y ↔ W.Below x.val y.val := Iff.rfl

@[simp] theorem val_inf (x y : W.Forms A) :
    (x ⊓ y).val = W.meet x.val y.val := rfl

@[simp] theorem val_sup (x y : W.Forms A) :
    (x ⊔ y).val = W.join x.val y.val := rfl

@[simp] theorem d_val (x : W.Forms A) : W.d x.val = len x := rfl

@[simp] theorem formGap_val (x y : W.Forms A) : W.formGap x.val y.val = gap x y :=
  (x.comm y).gap_meet

instance : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict (W.Forms A) where
  strictMono_len _ _ lt := lt_of_not_ge fun le => lt.ne
    (ext (((le_iff ..).mp lt.le).eq_of_d le))

instance : MetricSpace (W.Forms A) := rankMetric _

theorem dist_eq (x y : W.Forms A) : dist x y = d1 x y := rfl

@[simp] theorem formDist_val (x y : W.Forms A) : W.formDist x.val y.val = dist x y := by
  rw [Coh.formDist, formGap_val, formGap_val, dist_eq, d1]

instance : SortMetric (W.Forms A) := rankSortMetric _ dist_eq

instance : TopologicalLattice (W.Forms A) := SortMetric.topo

instance : OrderClosedTopology (W.Forms A) := SortMetric.closed

theorem len_lipschitz : LipschitzWith 1 (len : W.Forms A → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen (W.Forms A) := ⟨len_lipschitz.continuous⟩

theorem dist_of_le {x y : W.Forms A} (le : x ≤ y) : dist x y = len y - len x :=
  d1_of_le le
section
variable [W.FormComplete]

theorem hasLim_inc (u : ℕ → W.Forms A) (m : Monotone u)
    (c : ℝ) (bd : ∀ n, len (u n) ≤ c) : ∃ x, Tendsto u atTop (𝓝 x) := by
  have t := tendsto_atTop_ciSup (len_mono.comp m) ⟨c, Set.forall_mem_range.mpr bd⟩
  obtain ⟨X,l,d⟩ := FormComplete.inc (fun n => (u n).val) _
    (fun n => m (Nat.le_succ n)) t
  let x : W.Forms A := ⟨X, (u 0).mem.trans (l 0).comm⟩
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change len x = _ at d
  have t' : Tendsto (len ∘ u) atTop (𝓝 (len x)) := d.symm ▸ t
  simpa only [dist_of_le (show u _ ≤ x from l _), sub_self, Function.comp_apply] using t'.const_sub (len x)

theorem hasLim_dec (u : ℕ → W.Forms A) (m : Antitone u)
    (c : ℝ) (bd : ∀ n, c ≤ len (u n)) : ∃ x, Tendsto u atTop (𝓝 x) := by
  have t := tendsto_atTop_ciInf (len_mono.comp_antitone m) ⟨c, Set.forall_mem_range.mpr bd⟩
  obtain ⟨X,l,d⟩ := FormComplete.dec (fun n => (u n).val) _
    (fun n => m (Nat.le_succ n)) t
  let x : W.Forms A := ⟨X, (u 0).mem.trans (l 0).comm.symm⟩
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change len x = _ at d
  have t' : Tendsto (len ∘ u) atTop (𝓝 (len x)) := d.symm ▸ t
  simpa only [dist_comm _ x, dist_of_le (show x ≤ u _ from l _), sub_self, Function.comp_apply]
    using t'.sub_const (len x)

private theorem tail_sup (u : ℕ → W.Forms A) (r : ℕ → ℝ) (r0 : ∀ n, 0 ≤ r n)
    (small : ∀ n, dist (u (n+1)) (u n) ≤ r n - r (n+1)) (k : ℕ) :
    ∃ x, IsLUB (Set.range (fun n => u (k+n))) x ∧ len x ≤ len (u k) + r k := by
  let v : ℕ → W.Forms A := Nat.rec (u k) (fun n z => u (k+n+1) ⊔ z)
  have mono : Monotone v := monotone_nat_of_le_succ (fun _ => le_sup_right)
  have le (n) : u (k+n) ≤ v n := by cases n; exact le_rfl; exact le_sup_left
  have step (n) : len (v n) ≤ len (u k) + r k - r (k+n) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      have g : gap (u (k+n+1)) (v n) ≤ _ := (gap_anti_right _ (le n)).trans
        ((gap_le_d1 ..).trans (small (k+n)))
      rw [gap_eq_sup] at g
      change len (v (n+1)) - _ ≤ _ at g
      rw [← Nat.add_assoc]
      linarith
  have bd (n) : len (v n) ≤ len (u k) + r k := (step n).trans (sub_le_self _ (r0 _))
  obtain ⟨x, t⟩ := hasLim_inc v mono _ bd
  refine ⟨x, ⟨?_, ?_⟩, le_of_tendsto_of_tendsto' t.len tendsto_const_nhds bd⟩
  · rintro _ ⟨n,rfl⟩
    exact ge_of_tendsto t ((eventually_ge_atTop n).mono (fun _ h => (le n).trans (mono h)))
  · intro y upper
    refine le_of_tendsto_of_tendsto' t tendsto_const_nhds (fun n => ?_)
    induction n with
    | zero => exact upper ⟨0,rfl⟩
    | succ n ih => exact sup_le (upper ⟨n+1,rfl⟩) ih

instance : CompleteSpace (W.Forms A) := by
  obtain ⟨r,m,r0,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let e := fun n => r n - r (n+1)
  apply Metric.complete_of_convergent_controlled_sequences e
    (fun n => sub_pos.mpr (m (Nat.lt_succ_self n)))
  intro u hu
  choose v lub bd using tail_sup u r (fun n => (r0 n).le)
    (fun n => (hu n _ _ (Nat.le_succ n) le_rfl).le)
  have le (n) : u n ≤ v n := (lub n).1 ⟨0,rfl⟩
  have anti : Antitone v := by
    intro i j h
    apply (lub j).2
    rintro _ ⟨n,rfl⟩
    exact (lub i).1 ⟨j+n-i, congrArg u (by omega)⟩
  have lo (n) : len (u 0) - e 0 ≤ len (v n) := by
    apply le_trans _ (len_mono (le n))
    have l := (abs_sub_le_d1 (u 0) (u n)).trans (hu 0 _ _ le_rfl (Nat.zero_le n)).le
    linarith [le_abs_self (len (u 0) - len (u n))]
  obtain ⟨x,tv⟩ := hasLim_dec v anti _ lo
  refine ⟨x,tv.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t)⟩
  rw [dist_comm, dist_of_le (le n)]
  linarith [bd n]
end
end Forms

theorem Tor.exists_band (h : W.Tor A) :
    ∃ B C, W.Below B C ∧ W.band B C = A := by
  have k : W.FullCut (W.roof A).src (W.roof A).ker :=
    ⟨W.roof_src A, by exact Arr.ker_le_full (W.roof A), by rw [W.η.cut_kerT,h.eta_arr_zero (W.roof_tgt A), Ob.ker_zero]⟩
  exact ⟨_, _, k.below, by rw [band,k.im_incl,h.quot_roof]⟩
namespace Below
variable {U V : W.C.Cut}

theorem gap_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.charge.gap (W.bandCut A B C) (W.bandCut A B D) = W.formGap C D := by
  (focus (rewrite [bandCut, W.charge.gap_map, l.comap_bandCut k, h.gap_im k]; rotate_left; exact le_trans (Arr.im_le_full (W.incl C B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.bandProj A B).src.full) (tgt_incl_bundle W C B)) (congrArg (fun x => B.full ≤ x.full) (src_bandProj W A B))) (le_refl B.full)); try with_reducible rfl))

theorem d1_bandCut (h : W.Below A C) (k : W.Below C B) (l : W.Below A D)
    (m : W.Below D B) :
    W.charge.d1 (W.bandCut A B C) (W.bandCut A B D) = W.formDist C D := by
  rw [Charge.d1, k.gap_bandCut l m, m.gap_bandCut h k, Coh.formDist]

theorem gap_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) (v : V ≤ (W.band A B).full) :
    W.formGap (W.bandForm A B U) (W.bandForm A B V) = W.charge.gap U V := by
  rw [← (h.bandForm_right U).gap_bandCut (h.bandForm_left V) (h.bandForm_right V),
    h.bandCut_bandForm u, h.bandCut_bandForm v]

theorem dist_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) (v : V ≤ (W.band A B).full) :
    W.formDist (W.bandForm A B U) (W.bandForm A B V) = W.charge.d1 U V := by
  rw [Coh.formDist,h.gap_bandForm u v,h.gap_bandForm v u,Charge.d1]

theorem completeOn_band [W.FormComplete] (h : W.Below A B) :
    W.charge.CompleteOn (W.band A B).full := by
  refine ⟨h.tor_band.strict, ?_⟩
  intro u le c
  let v : ℕ → W.Forms A := fun n => ⟨_, (h.bandForm_left (u n)).comm⟩
  have cv : CauchySeq v := Metric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨N,hN⟩ := c ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [← Forms.formDist_val]
    exact (h.dist_bandForm (le i) (le j)).trans_lt (hN i hi j hj))
  obtain ⟨x,t⟩ := cauchySeq_tendsto_of_complete cv
  have b : Forms.base h.left ≤ x :=
    ge_of_tendsto t (Eventually.of_forall (fun n => h.bandForm_left (u n)))
  have a : x ≤ (⟨_, h.comm⟩ : W.Forms A) :=
    le_of_tendsto t (Eventually.of_forall (fun n => h.bandForm_right (u n)))
  refine ⟨W.bandCut A B x.val, by exact bandCut_le W A B x.val, (tendsto_iff_dist_tendsto_zero.mp t).congr (fun i => ?_)⟩
  rw [← Forms.formDist_val]
  exact ((h.bandForm_left (u i)).d1_bandCut (h.bandForm_right (u i)) b a).symm.trans
    (by rw [h.bandCut_bandForm (le i)])
end Below

theorem torComplete (W : Coh) [W.Strict] [W.FormComplete] : W.TorComplete where
  completeOn h := by
    obtain ⟨_,_,b,rfl⟩ := h.exists_band
    exact b.completeOn_band
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Slope.FlagMod.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A : W.C.Ob}

private lemma glue {b p m : W.C.Ob} (h : W.Below b m) (k : W.Comm p m)
    (l : W.Below (W.meet p m) b) :
    W.meet (W.join p b) m = b ∧ W.join (W.join p b) m = W.join p m := by
  let x : W.Forms m := ⟨p, k.symm⟩
  let y : W.Forms m := ⟨b, h.comm.symm⟩
  let z : W.Forms m := Forms.base k.right
  have yz : y ≤ z := h
  have inf : z ⊓ x ≤ y := inf_comm x z ▸ (show x ⊓ z ≤ y from l)
  have e : (x ⊔ y) ⊓ z = y := by
    rw [inf_comm, ← inf_sup_assoc_of_le x yz, sup_of_le_right inf]
  have f : (x ⊔ y) ⊔ z = x ⊔ z := by rw [sup_assoc, sup_of_le_right yz]
  exact ⟨congrArg Forms.val e, congrArg Forms.val f⟩
variable [W.Metric] {X : W.G.Ob}
namespace Place

structure Builds (v : W.Place) (A : W.C.Ob) (x : X.Flag) (g : Levels)
    (B : Fin (g.n+1) → W.C.Ob) : Prop where
  rflag : W.RFlag A x
  supports : g.Supports x
  start : B 0 = v.shift g.lo A
  step (i : Fin g.n) :
    B i.succ = W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc)
variable {x : X.Flag} {g : Levels}

omit [W.Strict] in
lemma builds_exists (v : W.Place) (h : W.RFlag A x) (hg : g.Supports x) :
    ∃ B, v.Builds A x g B :=
  ⟨Fin.induction (v.shift g.lo A)
    (fun i => W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ)))),
   h, hg, rfl, fun _ => Fin.induction_succ ..⟩
namespace Builds
variable {v : W.Place} {B} (h : v.Builds A x g B)
include h

omit [W.Strict] in
private lemma dom (t) : v.Dom A (x.atCut t) := (h.rflag.reg t).dom v

lemma bound (i) : v.Bound g.lo (g i) A (B i) := by
  induction i using Fin.induction with
  | zero => rw [h.start]; exact v.bound_shift h.rflag.bundle _
  | succ i ih =>
    rw [h.step]
    exact ((h.dom _).bound_panel (g.lo_le _)).join
      (ih.widen le_rfl (g.lt_succ i).le)

private lemma step_comm (i : Fin g.n) :
    W.Comm (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc) :=
  ((h.dom _).bound_panel (g.lo_le _)).comm.symm.trans (h.bound _).comm

lemma mono {i j} (le : i ≤ j) : W.Below (B i) (B j) := by
  let b : _ → W.Forms A := fun i => ⟨B i, (h.bound i).comm⟩
  have hm : Monotone b := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    change W.Below (B _) (B _)
    rw [h.step k]
    exact (h.step_comm k).join_right
  exact hm le

lemma generated (i) :
    W.Below (v.panel g.lo (g i) A (x.atCut (g i))) (B i) := by
  cases i using Fin.cases with
  | zero => rw [h.start]; exact (h.dom _).hi_panel le_rfl
  | succ i => rw [h.step]; exact (h.step_comm i).join_left

lemma grades (i : Fin g.n) :
    W.meet (B i.succ) (v.shift (g i.castSucc) A) = B i.castSucc ∧
    W.join (B i.succ) (v.shift (g i.castSucc) A) =
      v.panel (g i.castSucc) (g i.succ) A (x.atCut (g i.succ)) := by
  have st := (g.lt_succ i).le
  rw [h.step, ← (h.dom _).panel_join (g.lo_le i.castSucc) st]
  apply glue (h.bound _).hi ((h.dom _).comm_panel_shift (g.lo_le _) _)
  rw [(h.dom _).panel_meet (g.lo_le _) st]
  exact ((h.dom _).panel_mono (g.lo_le _) (h.dom _) (atCut_antitone x st)).trans
    (h.generated _)

lemma d_step (i : Fin g.n) : W.d (B i.succ) - W.d (B i.castSucc) =
    v.weight * (g.jump i * len (x.atCut (g i.succ))) := by
  have val := ((h.bound i.succ).comm.symm.trans
    (v.comm_shift_right h.rflag.bundle (g i.castSucc))).valuation
  rw [(h.grades i).1, (h.grades i).2, (h.dom _).d_panel (g.lt_succ i).le] at val
  unfold Levels.jump
  linear_combination -val

lemma d_last : W.d (B (.last _)) = W.d A + v.weight * len x := by
  have e := sum_rises (fun i => W.d (B i))
  simp only [h.d_step, ← Finset.mul_sum, h.start, d_shift] at e
  have r : rate X.Flag = W.r A := by rw [X.rate_flag, ← h.rflag.eta]; rfl
  have ll : len x = g.lo * W.r A + ∑ i : Fin g.n, g.jump i * len (x.atCut (g i.succ)) := by
    rw [← r]
    exact h.supports.len_eq
  rw [ll]
  linear_combination -e

private lemma contains_base {t : ℝ} (le : g.lo ≤ t) :
    W.Below (v.panel g.lo t A (x.atCut t)) (B (.last _)) := by
  rcases le.eq_or_lt with e | ht
  · subst t
    exact ((h.dom _).hi_panel le_rfl).trans (h.bound _).lo
  rcases le_or_gt t g.hi with ht' | ht'
  · obtain ⟨i,lo,hi⟩ := g.exists_Ioc ht ht'
    have eq : x.atCut t = x.atCut (g i.succ) :=
      congrArg Subtype.val (h.supports.gap i lo hi)
    rw [eq]
    exact (((h.dom _).panel_upper le hi).trans (h.generated _)).trans
      (h.mono (Fin.le_last _))
  · have eq : x.atCut t = ⊥ := congrArg Subtype.val (h.supports.hi ht')
    rw [eq, v.panel_bot le h.rflag.bundle]
    exact (h.bound _).lo

lemma contains {l t : ℝ} (lo : anchor l ≤ x) (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (B (.last _)) := by
  rcases le_total l g.lo with e | e
  · rcases le_total t g.lo with f | f
    · exact (((h.dom _).hi_panel le).trans (v.shift_mono f h.rflag.bundle)).trans
        (h.bound _).lo
    · exact ((h.dom _).panel_lower e f).trans (h.contains_base f)
  have eq : x.atCut l = (W.η.ob A).full := by
    rw [h.rflag.eta]
    exact congrArg Subtype.val (anchor_le_iff.mp lo)
  have b := h.contains_base e
  rw [eq, v.panel_full e h.rflag.bundle] at b
  rw [← (h.dom _).panel_join e le]
  exact (h.contains_base (e.trans le)).join b

private lemma join_closure (P : W.C.Ob → Prop)
    (gen : ∀ i, P (v.panel g.lo (g i) A (x.atCut (g i))))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D))
    (j) : P (B j) := by
  induction j using Fin.induction with
  | zero =>
    have p := gen 0
    rw [Levels.val_zero, (h.dom _).panel_point] at p
    rwa [h.start]
  | succ j ih =>
    rw [h.step]
    exact join (h.step_comm j) (gen _) ih

lemma last : B (.last _) = v.flagMod A x := by
  have spec : v.Lat A (v.flagMod A x) ∧
      W.d (v.flagMod A x) = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
    let P (L) := v.Lat A L ∧ W.d L = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) L
    exact Classical.epsilon_spec (show ∃ L, P L from
      ⟨_, (h.bound (.last _)).lat, h.d_last, fun _ _ => h.contains⟩)
  exact (h.join_closure (fun L => W.Below L (v.flagMod A x))
    (fun i => spec.2.2 h.supports.cap.1 (g.lo_le i))
    (fun _ _ _ => Below.join) _).eq_of_d (spec.2.1.trans h.d_last.symm).le
end Builds
end Place
namespace RFlag
variable {x : X.Flag} (h : W.RFlag A x) (v : W.Place) {l u : ℝ}
include h

lemma bound (le : l ≤ u) (cap : InCap l u x) : v.Bound l u A (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.bound _

lemma lattice : v.Lat A (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  exact (h.bound v g.lo_le_hi hg.cap).lat

lemma d : W.d (v.flagMod A x) = W.d A + v.weight * len x := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.d_last

lemma contains (lo : anchor l ≤ x) {t : ℝ} (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.contains lo le

lemma join_closure (le : l ≤ u) (cap : InCap l u x)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel l t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.join_closure P (fun i => gen _ (g.lo_le i) (g.le_hi i)) join _

lemma join_closure_width (le : l ≤ u) (cap : InCap l u x)
    {w : ℝ} (hw : u-l ≤ w)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel (t-w) t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  refine h.join_closure v le cap ?_ join
  intro t ht ht'
  have r : t - w ≤ l := by linarith
  have xdom := (h.reg t).dom v
  rw [← xdom.panel_join r ht]
  apply join (xdom.comm_panel_shift (r.trans ht) _) (gen t ht ht')
  have e : x.atCut l = (W.η.ob A).full := by
    rw [h.eta]
    exact congrArg Subtype.val (cap.cut_top le_rfl)
  have H := gen l le_rfl le
  rwa [e, v.panel_full (by linarith) h.bundle] at H
end RFlag
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Places.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Map
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Map.Places
open Conjectures.Bsd.SeedC03.Coh.Map.SpecPlaces
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
open Sheet Arr Ob
variable {W V Z : Coh} [W.Strict] [V.Strict] [Z.Strict]
variable {v : W.Place} {w : V.Place} {z : Z.Place}
variable {F : W.Map V} {G : V.Map Z} {A B : W.C.Ob} {X : W.G.Cut}

theorem line (F : W.Map V) (a : W.Line A) : V.Line (F.c.ob A) :=
  ⟨F.bundle a.bundle, by rw [F.eta_ob, a.eta, F.g.ob_one]⟩

noncomputable def pushPlace (F : W.Map V) (v : W.Place) : V.Place :=
  .basic v.weight (fun t => F.c.ob (v.line t)) v.pos
    (by rw [v.zero, F.c.ob_one])
    (by intros; rw [v.add, F.c.ob_mulT])
    (fun t => F.line (v.isLine t))
    (fun p => F.below (v.mono p))
    (fun t => (F.d (v.line t)).trans (v.d_line t))

theorem places_pushPlace (F : W.Map V) (v) : F.Places v (F.pushPlace v) :=
  ⟨fun _ => rfl⟩

theorem places_id (v : W.Place) : (id W).Places v v := ⟨fun _ => rfl⟩
namespace Places

theorem comp (q : G.Places w z) (p : F.Places v w) :
    (G.comp F).Places v z where
  line t := by rw [comp_c_ob, p.line, q.line]
variable (p : F.Places v w)
include p

theorem weight : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem shift (t A) : F.c.ob (v.shift t A) = w.shift t (F.c.ob A) := by
  rw [Place.shift, F.c.ob_mulT, p.line, Place.shift]

theorem shiftArr (t f) : F.c.arr (v.shiftArr t f) = w.shiftArr t (F.c.arr f) := by
  rw [Place.shiftArr, F.c.arr_mulT, F.c.arr_idT, p.line, Place.shiftArr]

theorem shiftCut (t U) : F.c.cut (v.shiftCut t U) = w.shiftCut t (F.c.cut U) := by
  rw [Place.shiftCut, F.c.cut_mul, F.c.cut_fullT, p.line, Place.shiftCut]

theorem step (s t A) : F.c.arr (v.step s t A) = w.step s t (F.c.ob A) := by
  rcases le_or_gt s t with e|e
  · unfold Place.step
    rw [F.c.arr_mulT, F.arr_incl (v.mono e), p.line, p.line, F.c.arr_idT]
  · rw [v.step_eq_zero_of_lt e, w.step_eq_zero_of_lt e,
        F.c.arr_zeroT, p.shift, p.shift]

theorem incoming (h A) : F.c.arr (v.incoming h A) = w.incoming h (F.c.ob A) := by
  rw [v.incoming_eq, p.step, w.incoming_eq]

theorem outgoing (h A) : F.c.arr (v.outgoing h A) = w.outgoing h (F.c.ob A) := by
  rw [v.outgoing_eq, p.step, w.outgoing_eq]

theorem power (h A) : F.c.cut (v.power h A) = w.power h (F.c.ob A) := by
  unfold Place.power
  rw [F.c.cut_imT, p.incoming]

theorem red (h A) : F.c.ob (v.red h A) = w.red h (F.c.ob A) := by
  (focus (rewrite [v.red_eq_quot, F.c.ob_quotT, p.power, w.red_eq_quot]; rotate_left; exact Place.power_le v h A; try with_reducible rfl))

theorem reduce (h A) : F.c.arr (v.reduce h A) = w.reduce h (F.c.ob A) := by
  (focus (rewrite [v.reduce_eq_proj, F.c.arr_projT, p.power, w.reduce_eq_proj]; rotate_left; exact Place.power_le v h A; try with_reducible rfl))

theorem tape (h) : F.c.ob (v.tape h) = w.tape h := by
  rw [← v.red_one, p.red, F.c.ob_one, w.red_one]

theorem tapeProj (h) : F.c.arr (v.tapeProj h) = w.tapeProj h := by
  rw [← v.reduce_one, p.reduce, F.c.ob_one, w.reduce_one]

theorem redArr (h f) : F.c.arr (v.redArr h f) = w.redArr h (F.c.arr f) := by
  unfold Place.redArr
  rw [F.c.arr_mulT, F.c.arr_idT, p.tape]

theorem down (h k A) : F.c.arr (v.down h k A) = w.down h k (F.c.ob A) := by
  unfold Place.down
  rw [p.reduce, p.red]

theorem up (h k A) : F.c.arr (v.up h k A) = w.up h k (F.c.ob A) := by
  apply (F.c.epi_arrT (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A))).cancel (by exact Eq.trans (Eq.trans (F.c.tgt_arr (v.shiftArr (h - k) (v.reduce h A))) (congrArg (fun x => F.c.5 x) (Eq.trans (Place.tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (Place.tgt_reduce v h A))))) (Eq.symm (Eq.trans (F.c.src_arr (v.up h k A)) (congrArg (fun x => F.c.5 x) (Place.src_up v h k A)))))
  · rw [p.shiftArr, p.reduce]
    exact Eq.trans (Eq.trans (Place.tgt_shiftArr w (h - k) (w.reduce h (F.c.ob A))) (congrArg (fun x => w.shift (h - k) x) (Place.tgt_reduce w h (F.c.ob A)))) (Eq.symm (Place.src_up w h k (F.c.ob A)))
  · have e : -(k-h) = h-k := neg_sub ..
    (focus (rewrite [← F.c.arr_compT, v.up_reduce, F.c.arr_compT,
         p.reduce, p.incoming, p.shiftArr, p.reduce, w.up_reduce]; rotate_left; exact Eq.trans (Place.tgt_incoming v (k - h) A) (Eq.symm (Place.src_reduce v k A)); exact Eq.trans (Eq.trans (Place.tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (Place.tgt_reduce v h A))) (Eq.symm (Place.src_up v h k A)); try with_reducible rfl))

theorem killed_iff {h} : w.Killed h (F.c.ob A) ↔ v.Killed h A := by
  have e : w.power h (F.c.ob A) = ⊥ ↔ v.power h A = ⊥ := by
    rw [← F.c.cut_injT (v.power_le h A) bot_le, F.c.cut_bot, p.power]
  exact ⟨fun a => ⟨a.nonneg, e.mp a.power⟩, fun a => ⟨a.nonneg, e.mpr a.power⟩⟩

theorem killed {h} (a : v.Killed h A) : w.Killed h (F.c.ob A) :=
  p.killed_iff.mpr a

theorem local_iff : w.Local (F.c.ob A) ↔ v.Local A :=
  exists_congr fun _ => p.killed_iff

theorem coprime_iff {v' w'} (p' : F.Places v' w') :
    w.Coprime w' ↔ v.Coprime v' := by
  apply forall_congr' fun h => forall_congr' fun k => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← F.c.cut_injT (sup_le (v.power_le h _) (v'.power_le k 1)) le_rfl,
      F.c.cut_sup, p.power, p'.power, F.c.cut_fullT, F.c.ob_one]

theorem coprime {v' w'} (p' : F.Places v' w') (h : v.Coprime v') :
    w.Coprime w' :=
  (p.coprime_iff p').mpr h

theorem spec_reg {h} (e : 0 ≤ h) (x : W.Reg A X) :
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X) := by
  rw [v.spec_reg e x, w.spec_reg e (F.reg x),
    ← Place.tape, ← Place.tape, F.c.cut_mul, F.c.cut_fullT, p.tape, F.cut_sat x]

theorem win (l u A) :
    F.c.ob (v.win l u A) = w.win l u (F.c.ob A) := by
  unfold Place.win
  rw [p.shift, p.red]

theorem winArr (l u A) :
    F.c.arr (v.winArr l u A) = w.winArr l u (F.c.arr A) := by
  unfold Place.winArr
  rw [p.shiftArr, p.redArr]

theorem winProj (l u A) :
    F.c.arr (v.winProj l u A) = w.winProj l u (F.c.ob A) := by
  unfold Place.winProj
  rw [p.shiftArr, p.reduce]

theorem winDown (l m u A) :
    F.c.arr (v.winDown l m u A) = w.winDown l m u (F.c.ob A) := by
  unfold Place.winDown
  rw [p.shiftArr, p.down]

theorem winUp (l m u A) :
    F.c.arr (v.winUp l m u A) = w.winUp l m u (F.c.ob A) := by
  unfold Place.winUp
  rw [p.shiftArr, p.up]

theorem winSpec_reg {l u} (e : l ≤ u) (x : W.Reg A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec_reg (sub_nonneg.mpr e) x]

theorem bound {l u} (b : v.Bound l u A B) :
    w.Bound l u (F.c.ob A) (F.c.ob B) where
  le := b.le
  bundle := F.bundle b.bundle
  lo := p.shift l A ▸ F.below b.lo
  hi := p.shift u A ▸ F.below b.hi

theorem lat (b : v.Lat A B) :
    w.Lat (F.c.ob A) (F.c.ob B) := by
  obtain ⟨l,u,b⟩ := b
  exact ⟨l,u,p.bound b⟩

theorem modif {h U} (e : U ≤ (v.red h A).full) :
    F.c.ob (v.modif h A U) = w.modif h (F.c.ob A) (F.c.cut U) := by
  unfold Place.modif
  (focus (rewrite [F.c.ob_subT, F.c.cut_comapT, p.reduce]; rotate_left; exact le_trans e (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (Place.tgt_reduce v h A)) (le_refl (v.red h A).full)); exact le_trans (comap_le_full (v.reduce h A) U) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Place.src_reduce v h A)) (le_refl A.full)); try with_reducible rfl))

theorem modifCut (h) (b : W.Below B A) :
    F.c.cut (v.modifCut h A B) = w.modifCut h (F.c.ob A) (F.c.ob B) := by
  unfold Place.modifCut
  (focus (rewrite [F.c.cut_mapT, p.reduce, F.c.cut_imT, F.arr_incl b]; rotate_left; exact le_trans (im_le_full (W.incl B A)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h A).src.full) (tgt_incl_bundle W B A)) (congrArg (fun x => A.full ≤ x.full) (Place.src_reduce v h A))) (le_refl A.full)); try with_reducible rfl))

theorem latticeOf {l u U} (e : U ≤ (v.win l u A).full) :
    F.c.ob (v.latticeOf l u A U) = w.latticeOf l u (F.c.ob A) (F.c.cut U) := by
  unfold Place.latticeOf
  (focus (rewrite [F.c.ob_subT, F.c.cut_comapT, p.shift, p.winProj]; rotate_left; exact le_trans e (Eq.mpr (congrArg (fun x => (v.win l u A).full ≤ x.full) (Place.tgt_winProj v l u A)) (le_refl (v.win l u A).full)); exact le_trans (comap_le_full (v.winProj l u A) U) (Eq.mpr (congrArg (fun x => x.full ≤ (v.shift u A).full) (Place.src_winProj v l u A)) (le_refl (v.shift u A).full)); try with_reducible rfl))

theorem latticeCut {l u} (b : v.Bound l u A B) :
    F.c.cut (v.latticeCut l u A B) = w.latticeCut l u (F.c.ob A) (F.c.ob B) := by
  unfold Place.latticeCut
  (focus (rewrite [F.c.cut_mapT, p.winProj, F.c.cut_imT, F.arr_incl b.hi, p.shift]; rotate_left; exact le_trans (im_le_full (W.incl B (v.shift u A))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.winProj l u A).src.full) (tgt_incl_bundle W B (v.shift u A))) (congrArg (fun x => (v.shift u A).full ≤ x.full) (Place.src_winProj v l u A))) (le_refl (v.shift u A).full)); try with_reducible rfl))

theorem val (A B) :
    w.val (F.c.ob A) (F.c.ob B) = v.val A B := by
  unfold Place.val
  rw [F.d, F.d, p.weight]
end Places

theorem specPlaces_id (e : v.Extended) : (id W).SpecPlaces v v where
  toPlaces := places_id v
  left := e
  right := e
  spec _ _ := rfl
namespace SpecPlaces

theorem comp (q : G.SpecPlaces w z) (p : F.SpecPlaces v w) :
    (G.comp F).SpecPlaces v z where
  toPlaces := q.toPlaces.comp p.toPlaces
  left := p.left
  right := q.right
  spec h x := by
    rw [comp_c_cut, p.spec h x, q.spec h (F.host x)]
    rfl
variable (p : F.SpecPlaces v w)
include p

theorem dom (x : v.Dom A X) : w.Dom (F.c.ob A) (F.g.cut X) :=
  p.right.dom (F.host x.toHost)

theorem winSpec {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec (sub_nonneg.mpr e) x]

theorem panel {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  have s : v.winSpec l u A X ≤ (v.win l u A).full :=
    v.shiftCut_le_full u (p.left.spec_le (sub_nonneg.mpr e) x)
  rw [p.latticeOf s, p.winSpec e x]
end SpecPlaces
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
end
end

-- C03.Loc.J.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Comm
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Coh.Place.Dom
open Conjectures.Bsd.SeedC03.Coh.Reg
open Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C : W.C.Ob}
namespace Comm
variable (h : W.Comm A B)
include h

theorem meet_meet_of_below (k : W.Below C B) :
    W.meet (W.meet A B) C = W.meet A C := by
  have x := h.meet_right.comm_left k
  have y := h.trans k.comm.symm
  exact ((x.meet_left.trans h.meet_left).meet x.meet_right).antisymm
    ((y.meet_left.meet (y.meet_right.trans k)).meet y.meet_right)

theorem join_join_of_below (k : W.Below B C) :
    W.join (W.join A B) C = W.join A C := by
  have x := h.join_right.comm_right k
  have y := h.trans k.comm
  exact ((y.join_left.join (k.trans y.join_right)).join y.join_right).antisymm
    ((h.join_left.trans x.join_left).join x.join_right)

theorem gap_join_of_below (k : W.Below B C) :
    W.formGap (W.join A B) C = W.formGap A C := by
  rw [(h.join_right.comm_right k).gap_join, h.join_join_of_below k, (h.trans k.comm).gap_join]

theorem gap_meet_of_below (k : W.Below C B) :
    W.formGap (W.meet A B) C = W.formGap A C - W.formGap A B := by
  rw [(h.meet_right.comm_left k).gap_meet, h.meet_meet_of_below k,
    (h.trans k.comm.symm).gap_meet, h.gap_meet]
  ring
end Comm
namespace Place
variable {v : W.Place} {X Y : W.G.Cut} {l u l' u' : ℝ}
namespace Dom
variable (x : v.Dom A X)
include x

private noncomputable def fee (v : W.Place) (l u : ℝ) (A B : W.C.Ob) (X : W.G.Cut) :=
  v.weight * u * len X - W.formGap (v.panel l u A X) B

private theorem fee_meet (b : v.Bound l u A B) :
    fee v l u A B X = v.weight * l * len X +
      (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [fee, ((x.hi_panel b.le).comm_left b.hi).gap_meet,
    x.d_panel b.le]
  ring

private theorem fee_lower (b : v.Bound l u A B) (p : l' ≤ l) :
    fee v l' u A B X = fee v l u A B X := by
  rw [fee, fee, ← x.panel_join p b.le, (x.comm_panel_shift (p.trans b.le) l).gap_join_of_below b.lo]

private theorem fee_upper (b : v.Bound l u A B) (p : u ≤ u') :
    fee v l u' A B X = fee v l u A B X := by
  rw [x.fee_meet (b.widen le_rfl p), x.fee_meet b, ← x.panel_meet b.le p,
    (x.comm_panel_shift (b.le.trans p) u).meet_meet_of_below b.hi]

private theorem fee_widen (b : v.Bound l u A B) (p : l' ≤ l) (q : u ≤ u') :
    fee v l' u' A B X = fee v l u A B X :=
  (x.fee_upper (b.widen p le_rfl) q).trans (x.fee_lower b p)

private theorem fee_indep (b : v.Bound l u A B) (b' : v.Bound l' u' A B) :
    fee v l u A B X = fee v l' u' A B X :=
  (x.fee_widen b (min_le_left ..) (le_max_left ..)).symm.trans
    (x.fee_widen b' (min_le_right ..) (le_max_right ..))

private theorem fee_formula (b : v.Bound l u A B) :
    fee v l u A B X / v.weight = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight := by
  rw [fee, ← (x.bound_panel b.le).gap_latticeCut b, x.latticeCut_panel b.le,
    Charge.gap, x.charge_winSpec b.le]
  have := v.pos
  field_simp
  ring

theorem J_eq (b : v.Bound l u A B) :
    v.J A B X = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight :=
  Classical.epsilon_spec (show ∃ r : ℝ, ∀ ⦃l u⦄, v.Bound l u A B →
      r = l * len X +
        W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight from
    ⟨fee v l u A B X / v.weight, fun _ _ b' => by
        rw [x.fee_indep b b', x.fee_formula b']⟩) b

private theorem weight_J (b : v.Bound l u A B) :
    v.weight * v.J A B X = fee v l u A B X := by
  rw [x.J_eq b, ← x.fee_formula b, mul_div_cancel₀ _ v.pos.ne']

theorem J_gap (b : v.Bound l u A B) :
    v.weight * v.J A B X = v.weight * u * len X - W.formGap (v.panel l u A X) B :=
  x.weight_J b

theorem J_meet (b : v.Bound l u A B) :
    v.weight * v.J A B X =
      v.weight * l * len X + (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) :=
  (x.weight_J b).trans (x.fee_meet b)

theorem J_self : v.J A A X = 0 := by
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (v.bound_refl x.bundle), x.panel_point, shift_zero, x.bundle.formGap_self]
  ring

theorem J_shift_right (b : v.Lat A B) (t) :
    v.J A (v.shift t B) X = v.J A B X + t * len X := by
  obtain ⟨l,u,b⟩ := b
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (b.shift_right t), ← v.shift_panel,
    v.formGap_shift t ((x.hi_panel b.le).comm_left b.hi),
    mul_add _ (v.J ..), x.J_gap b]
  ring

theorem J_shift (t) : v.J A (v.shift t A) X = t * len X := by
  rw [x.J_shift_right (v.lat_refl x.bundle), x.J_self, zero_add]

theorem J_gap_le (b : v.Lat A B) (c : v.Lat A C) :
    v.weight * (v.J A B X - v.J A C X) ≤ W.formGap B C := by
  obtain ⟨l,u,b,c⟩ := b.common c
  rw [mul_sub, x.J_gap b, x.J_gap c]
  linarith only [((x.hi_panel b.le).comm_left b.hi).gap_triangle (b.hi.comm_left c.hi)]

theorem J_mono (b : v.Lat A B) (c : v.Lat A C) (h : W.Below B C) :
    v.J A B X ≤ v.J A C X := by
  have k := x.J_gap_le b c
  rwa [h.formGap, ← mul_zero v.weight, mul_le_mul_iff_right₀ v.pos, sub_nonpos] at k

theorem J_between (b : v.Bound l u A B) :
    l * len X ≤ v.J A B X ∧ v.J A B X ≤ u * len X := by
  rw [← x.J_shift, ← x.J_shift]
  exact ⟨x.J_mono (v.lat_shift x.bundle l) b.lat b.lo,
    x.J_mono b.lat (v.lat_shift x.bundle u) b.hi⟩

theorem J_sub_le (y : v.Dom A Y) (b : v.Bound l u A B) :
    v.J A B X - v.J A B Y ≤ u * gap X Y - l * gap Y X := by
  apply (mul_le_mul_iff_right₀ v.pos).mp
  rw [mul_sub, x.J_gap b, y.J_gap b]
  have e : len X = gap X Y - gap Y X + len Y := by
    rw [gap, gap, inf_comm]; ring
  rw [e]
  have c := (y.hi_panel b.le).comm_left (x.hi_panel b.le)
  linarith only [c.gap_triangle ((x.hi_panel b.le).comm_left b.hi), y.gap_panel_le b.le x]

theorem J_inc (y : v.Dom A Y) (b : v.Bound l u A B) (le : X ≤ Y) :
    l * (len Y - len X) ≤ v.J A B Y - v.J A B X ∧
    v.J A B Y - v.J A B X ≤ u * (len Y - len X) := by
  have e : gap X Y = 0 := by rw [gap, inf_of_le_left le, sub_self]
  have f : gap Y X = len Y - len X := by rw [gap, inf_of_le_right le]
  have h := x.J_sub_le y b
  have k := y.J_sub_le x b
  rw [e, f] at h k
  constructor <;> linarith only [h, k]

theorem lat (b : v.Lat A B) : v.Dom B X := b.comm.dom_iff.mp x
variable {s t : ℝ}

theorem panel_change (b : v.Lat A B) (p : l ≤ u) (q : s ≤ t)
    (lo : W.Below (v.shift l A) (v.shift s B))
    (hi : W.Below (v.shift t B) (v.shift u A)) :
    v.panel s t B X =
      W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B) := by
  have y := x.lat b
  have st := v.shift_mono q y.bundle
  have bs : v.Bound l u A (v.shift s B) := ⟨p, x.bundle, lo, st.trans hi⟩
  have bt : v.Bound l u A (v.shift t B) := ⟨p, x.bundle, lo.trans st, hi⟩
  have c := (x.hi_panel p).comm_left hi
  have d := c.meet_right.comm_left st
  have le : W.Below (v.panel s t B X)
      (W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B)) := by
    have e : t - (u-l) ≤ t := sub_le_self t (sub_nonneg.mpr p)
    have k := (y.below_panel_eq_width e (sub_sub_cancel _ _).symm x hi le_rfl).meet
      (y.hi_panel e)
    rcases le_total s (t-(u-l)) with h | h
    · exact ((y.panel_lower h e).trans k).trans d.join_left
    · rw [← y.panel_join h q]
      exact (k.trans d.join_left).join d.join_right
  apply le.eq_of_d
  rw [d.d_join, d.gap_meet, c.meet_meet_of_below st, y.d_panel q]
  have e := x.J_meet bs
  have f := x.J_meet bt
  rw [x.J_shift_right b] at e f
  linarith only [e, f]

theorem J_cocycle (b : v.Lat A B) (c : v.Lat B C) :
    v.J A C X = v.J A B X + v.J B C X := by
  obtain ⟨s,t,c⟩ := c
  obtain ⟨l,u,bs,bt⟩ := (b.shift_right s).common (b.shift_right t)
  have ac : v.Bound l u A C :=
    ⟨bs.le, x.bundle, bs.lo.trans c.lo, c.hi.trans bt.hi⟩
  have e := (x.hi_panel bt.le).comm_left bt.hi
  have d := e.meet_right.comm_left (c.lo.trans c.hi)
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap ac, mul_add, (x.lat b).J_gap c,
      x.panel_change b bs.le c.le bs.lo bt.hi,
      d.gap_join_of_below c.lo, e.gap_meet_of_below c.hi]
  have eq := x.J_gap bt
  rw [x.J_shift_right b] at eq
  linarith only [eq]

theorem J_symm (b : v.Lat A B) : v.J B A X = -v.J A B X :=
  eq_neg_of_add_eq_zero_right ((x.J_cocycle b b.symm).symm.trans x.J_self)
end Dom
end Place
namespace Reg
variable {v : W.Place} {X : W.G.Cut} {l u : ℝ} (x : W.Reg A X)
include x

theorem deg_lat (b : v.Lat A B) : W.deg B X = W.deg A X + v.weight * v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have y := x.shift v u
  have e : W.sat B X =
      (W.incl B (v.shift u A)).comap (W.sat (v.shift u A) X) := by
    rw [← y.sat_comap (W.incl_bundle_on ..), b.hi.eta_incl,
        comap_id, b.hi.eta, inf_of_le_left y.le]
  (focus (rewrite [(x.dom v).J_gap b,
    ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, x.winSpec_eq_proj v b.le,
    W.charge.gap_map, b.comap_latticeCut, Charge.gap, charge_sat,
    v.deg_shift u x, inf_comm,
    ← W.charge.comap_mono_arr b.hi.mono_incl, ← e, charge_sat]; rotate_left; exact le_trans (sat_le y) (Eq.mpr (congrArg (fun x => (v.shift u A).full ≤ x.full) (Place.src_winProj v l u A)) (le_refl (v.shift u A).full)); try with_reducible rfl))
  ring

theorem deg_bound (b : v.Bound l u A B) :
    W.deg B X - W.deg A X =
      v.weight * l * len X +
        (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [x.deg_lat b.lat, add_sub_cancel_left, (x.dom v).J_meet b]

theorem deg_modif {h} {U} (p : 0 ≤ h) (u : U ≤ (v.red h A).full) :
    W.deg (v.modif h A U) X =
      W.deg A X - W.charge.gap (v.spec h A X) U := by
  have b := v.bound_modif p x.bundle U
  rw [x.deg_lat b.lat, (x.dom v).J_gap b, ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, v.winSpec_neg_zero, v.latticeCut_neg_zero,
    v.modifCut_modif p x.bundle u]
  ring
end Reg
namespace Place.Lat
variable {v : W.Place} (b : v.Lat A B)
include b

theorem J_bot : v.J A B ⊥ = 0 := by
  have e := b.left.reg_bot.deg_lat b
  rw [b.left.deg_bot, b.right.deg_bot, zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left v.pos.ne'

theorem J_full : v.J A B (W.η.ob A).full = v.val A B := by
  unfold val
  rw [eq_div_iff v.pos.ne', mul_comm]
  have e := b.left.reg_full.deg_lat b
  rw [deg_full, b.comm.eta, deg_full, ← b.comm.eta] at e
  exact (eq_sub_iff_add_eq').mpr e.symm
end Place.Lat
namespace Map
variable {V : Coh} [V.Strict] {F : W.Map V} {v : W.Place} {w : V.Place} {X : W.G.Cut}

theorem Places.panel_reg (p : F.Places v w) (x : W.Reg A X) {l u} (e : l ≤ u) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  rw [p.latticeOf ((x.dom v).winSpec_le e), p.winSpec_reg e x]

theorem Places.J_reg (p : F.Places v w) (x : W.Reg A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  have e := (F.reg x).deg_lat (p.lat b)
  rw [F.deg x, F.deg (b.comm.reg_iff.mp x), p.weight, x.deg_lat b] at e
  exact mul_left_cancel₀ v.pos.ne' (add_left_cancel e.symm)

theorem SpecPlaces.J (p : F.SpecPlaces v w) (x : W.Host A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have d := p.left.dom x
  apply mul_left_cancel₀ w.pos.ne'
  rw [(p.dom d).J_gap (p.bound b), p.weight, d.J_gap b, F.len_cut x.le, ← p.panel b.le x,
      F.formGap ((d.hi_panel b.le).comm_left b.hi)]
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Loss.Defs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh)

def loss (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

def cutLoss (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y
namespace Place
variable {W} (v : W.Place)

def defect (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

def cutDefect (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Loss.Basic.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Isogeny
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {f g : W.C.Arr} {A B : W.C.Ob}
  {X X' Y Y' Z : W.G.Cut}

theorem loss_eq (hf : (Sheet.Arr.On f A B)) :
    W.loss f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [loss, hf.src, hf.tgt]

theorem cutLoss_eq (hf : (Sheet.Arr.On f A B)) (X Y : W.G.Cut) :
    W.cutLoss f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cutLoss, hf.src, hf.tgt]

theorem cutLoss_id (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob A).full) :
    W.cutLoss A.id X Y =
      W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y := by
  rw [cutLoss_eq W (show (Sheet.Arr.On A.id A A) from ⟨rfl, rfl⟩), W.η.arr_id, Ob.map_id,
    Ob.comap_id, inf_of_le_left hx, inf_of_le_left hy]
  simp

theorem cutLoss_split (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y =
      W.cutLoss f (X ⊓ (W.η.arr f).comap Y') Y + W.cutLoss f X Y' := by
  have hm : (W.η.arr f).map X ⊔ Y' = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  unfold cutLoss
  rw [inf_assoc, inf_of_le_right ((W.η.arr f).comap_mono h), hm, Arr.map_inf_comap,
    inf_comm _ Y', inf_sup_assoc_of_le _ h, inf_of_le_left h']
  abel

theorem cutLoss_comp (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss ((Sheet.Arr.comp g f)) X Z =
      W.cutLoss f X ((W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X ⊔ (W.η.arr g).comap Z) Z := by
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.map_sup, Arr.map_comap,
    sup_assoc, show ∀ a b : W.G.Cut, (a ⊔ b) ⊓ b = b from fun _ _ => inf_of_le_right le_sup_right,
    show ∀ a b : W.G.Cut, (a ⊓ b) ⊔ b = b from fun _ _ => sup_of_le_right inf_le_right, Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_comp' (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss ((Sheet.Arr.comp g f)) X Z =
      W.cutLoss f X ((W.η.arr f).map X ⊓ (W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X) Z := by
  have he : X ⊓ (W.η.arr f).comap ((W.η.arr g).comap Z) ≤
      (W.η.arr f).comap ((W.η.arr f).map X) := by
    apply (Arr.map_le_iff_le_comap (inf_le_right.trans <| Arr.comap_le_full _ _)).mp
    exact (W.η.arr f).map_mono inf_le_left
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.comap_inf, sup_inf_self,
    inf_comm ((W.η.arr f).comap ((W.η.arr f).map X)), ← inf_assoc, inf_of_le_left he,
    Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_split' (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X')
    (hx : X' ≤ (W.η.ob f.src).full) :
    W.cutLoss f X Y =
      W.cutLoss f X' Y + W.cutLoss f X ((W.η.arr f).map X' ⊔ Y) := by
  rw [W.cutLoss_split (Y' := (W.η.arr f).map X' ⊔ Y) le_sup_right
    (sup_le_sup ((W.η.arr f).map_mono h) le_rfl), sup_comm _ Y,
    Arr.comap_sup_map, Map.src_arr, inf_of_le_left hx, ← inf_sup_assoc_of_le _ h,
    sup_of_le_right h']
variable {W}
namespace Isogeny
variable {D E : W.C.Ob}

theorem mono (h : W.Isogeny A B f) : f.Mono :=
  h.source.mono h.on.src h.generic.mono

theorem d_le (h : W.Isogeny A B f) : W.d A ≤ W.d B :=
  h.source.d_le h.on h.generic

theorem iso (h : W.Isogeny A B f) (e : W.d B ≤ W.d A) : f.Iso :=
  h.source.iso h.on h.generic e

theorem r_eq (h : W.Isogeny A B f) : W.r A = W.r B := by
  simpa [h.on.src, h.on.tgt] using h.generic.rk_eq

theorem of_mono (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B)
    (hm : f.Mono) (hr : W.r B ≤ W.r A) : W.Isogeny A B f :=
  ⟨hb.of_mono hf hm, hb, hf, W.eta_iso_of_mono hf hm hr⟩

theorem of_iso (hf : (Sheet.Arr.On f A B)) (ha : W.Bundle A) (hi : f.Iso) :
    W.Isogeny A B f :=
  ⟨ha, ha.of_iso hf hi, hf, W.η.iso_arrT hi⟩

theorem id (ha : W.Bundle A) : W.Isogeny A A A.id :=
  of_iso ⟨rfl, rfl⟩ ha (by exact Ob.iso_id A)

theorem comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.Isogeny A D ((Sheet.Arr.comp g f)) :=
  of_mono (hg.on.comp hf.on) hg.target (hg.mono.comp hf.mono
    (hf.on.tgt.trans hg.on.src.symm)) (hf.r_eq.trans hg.r_eq).ge

theorem plus (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny ((Sheet.HasPlus.plus A D)) ((Sheet.HasPlus.plus B E)) ((Sheet.HasPlus.plus f g)) :=
  of_mono (hf.on.plus hg.on) (hf.target.plus hg.target) (hf.mono.plus hg.mono)
    (by simp [hf.r_eq, hg.r_eq])

theorem mul (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A * D) (B * E) (f * g) := by
  refine ⟨hf.source.mul hg.source, hf.target.mul hg.target, hf.on.mul hg.on, ?_⟩
  let s := W.η.splits.split
  have i₁ := W.η.splits.split_iso f.src g.src (by simp) (by simp)
  have i₂ := W.η.splits.split_iso f.tgt g.tgt (by simp) (by simp)
  have e₁ := W.η.splits.split_on f.src g.src
  have e₂ := W.η.splits.split_on f.tgt g.tgt
  have h : ((Sheet.Arr.comp (s f.tgt g.tgt) (W.η.arr (f * g)))).Iso := by
    rw [show (Sheet.Arr.comp (s f.tgt g.tgt) (W.η.arr (f * g))) = (Sheet.Arr.comp (W.η.arr f * W.η.arr g) (s f.src g.src)) from
      (Sheet.Map.Sym.natural f g (by simp) (by simp) (by simp) (by simp)).symm]
    exact (hf.generic.mul hg.generic).comp i₁ (by simp [s, e₁.tgt])
  refine h.mono.of_comp.iso_of_le ?_
  rw [show (W.η.arr (f * g)).tgt = (s f.tgt g.tgt).src by simp [s, e₂.src]]
  exact (i₂.rk_eq.trans h.rk_eq.symm).le

theorem map {V : Coh} [W.Strict] [V.Strict] (hf : W.Isogeny A B f) (F : W.Map V) :
    V.Isogeny (F.c.ob A) (F.c.ob B) (F.c.arr f) := by
  refine ⟨F.bundle hf.source, F.bundle hf.target, F.c.arr_on hf.on, ?_⟩
  rw [F.eta_arr]
  exact F.g.iso_arrT hf.generic

theorem of_comp_right (hf : W.Isogeny A B f) (hg : (Sheet.Arr.On g B D))
    (h : W.Isogeny A D ((Sheet.Arr.comp g f))) : W.Isogeny B D g := by
  refine ⟨hf.target, h.target, hg, ?_⟩
  have h₁ := h.generic
  rw [W.η.arr_compT (hf.on.tgt.trans hg.src.symm)] at h₁
  refine h₁.epi.of_comp.iso_of_le ?_
  rw [W.η.src_arr, W.η.tgt_arr, hg.src, hg.tgt]
  exact (hf.r_eq.symm.trans h.r_eq).le

theorem of_comp_left (hg : W.Isogeny B D g) (hf : (Sheet.Arr.On f A B))
    (h : W.Isogeny A D ((Sheet.Arr.comp g f))) : W.Isogeny A B f :=
  of_mono hf hg.source h.mono.of_comp (hg.r_eq.trans h.r_eq.symm).le
end Isogeny
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Loss.Defect.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Coh.Isogeny
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}
namespace Place
variable (v : W.Place)

theorem cutDefect_eq (h : ℝ) (hf : (Sheet.Arr.On f A B)) (X Y : W.G.Cut) :
    v.cutDefect h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cutDefect, hf.src, hf.tgt]
section
variable (p : 0 ≤ h) (hf : (Sheet.Arr.On f A B)) (a : v.Dom A X) (b : v.Dom B Y)
include p hf a b

theorem cutDefect_eq_sup :
    v.cutDefect h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [v.cutDefect_eq h hf, gap_eq_sup, mul_sub, W.charge.gap_eq_sup, b.charge_spec p,
    ((a.map b.bundle hf).sup b).charge_spec p]
  abel

theorem cutDefect_sup_le :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (a.map_spec_le p b.bundle hf) le_rfl).trans
    ((a.map b.bundle hf).le_spec_sup p b)

theorem cutDefect_eq_inf :
    v.cutDefect h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  (focus (rewrite [v.cutDefect_eq h hf, Arr.gap_map, W.charge.gap_map, gap, Charge.gap, a.charge_spec p,
    (a.inf (b.comap a.bundle hf)).charge_spec p, mul_sub]; rotate_left; exact le_trans (Dom.spec_le a p) (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); exact le_trans a.le (Eq.mpr (congrArg (fun x => (W.η.ob A).full ≤ x.full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))) (le_refl (W.η.ob A).full)); try with_reducible rfl))
  abel

theorem cutDefect_inf_le :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (a.spec_inf_le p (b.comap a.bundle hf)).trans
    (inf_le_inf le_rfl (b.spec_comap_le p a.bundle hf))

theorem cutDefect_nonneg : 0 ≤ v.cutDefect h f X Y := by
  rw [v.cutDefect_eq_inf p hf a b, sub_nonneg]
  exact (v.tor_red p A).strict.mono_le (by exact le_trans inf_le_left (Dom.spec_le a p)) (v.cutDefect_inf_le p hf a b)

theorem cutDefect_le : v.cutDefect h f X Y ≤
    v.weight * h * gap ((W.η.arr f).map X) Y := by
  rw [v.cutDefect_eq h hf, Charge.gap, sub_le_self_iff, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (by exact le_trans (map_le_full (v.redArr h f) (v.spec h A X)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h B).full) (Eq.trans (tgt_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).right))) (le_refl (v.red h B).full))) inf_le_left

theorem cutDefect_zero_sup :
    v.cutDefect h f X Y = 0 ↔
      v.spec h B ((W.η.arr f).map X ⊔ Y) =
        (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y := by
  rw [v.cutDefect_eq_sup p hf a b, Base.sub_eq_zero]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt
    (((a.map b.bundle hf).sup b).spec_le p)
    ((v.cutDefect_sup_le p hf a b).lt_of_ne (Ne.symm n))).ne' e

theorem cutDefect_zero_inf :
    v.cutDefect h f X Y = 0 ↔
      v.spec h A (X ⊓ (W.η.arr f).comap Y) =
        v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) := by
  rw [v.cutDefect_eq_inf p hf a b, Base.sub_eq_zero, eq_comm]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by exact le_trans inf_le_left (Dom.spec_le a p))
    ((v.cutDefect_inf_le p hf a b).lt_of_ne n)).ne e
end

theorem down_map_red_spec (p : 0 ≤ h) (le : h ≤ k) (hf : (Sheet.Arr.On f A B))
    (a : v.Dom A X) :
    (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
  have t := v.redArr_reduce h (v.redArr_on k hf)
  rw [v.redArr_redArr_of_le p le] at t
  rw [← a.down_spec p le, down, down, ← map_comp, ← t, map_comp]

private theorem charge_map_bound {A} {U V : W.C.Cut} (t : W.Tor A)
    (s : f.src = A) (u : U ≤ A.full) (l : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  (focus (rewrite [W.charge.map_eq_gap, W.charge.map_eq_gap, Charge.gap, Charge.gap,
    sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]; rotate_left; exact le_trans l (le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) s) (le_refl A.full))); exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) s) (le_refl A.full)); try with_reducible rfl))
  exact t.strict.mono_le (by exact le_trans inf_le_left u) (inf_le_inf l le_rfl)

theorem cutDefect_mono (p : 0 ≤ h) (le : h ≤ k) (hf : (Sheet.Arr.On f A B))
    (a : v.Dom A X) (b : v.Dom B Y) :
    v.cutDefect h f X Y ≤ v.cutDefect k f X Y := by
  have q := p.trans le
  have c := (a.map b.bundle hf).sup b
  rw [v.cutDefect_eq_sup p hf a b, v.cutDefect_eq_sup q hf a b,
    ← c.down_spec p le, ← b.down_spec p le,
    ← v.down_map_red_spec p le hf a, ← map_sup]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.cutDefect_sup_le q hf a b)

theorem cutDefect_full_bot (p : 0 ≤ h) (hf : (Sheet.Arr.On f A B)) (a : W.Bundle A) (b : W.Bundle B) :
    v.cutDefect h f (W.η.ob A).full ⊥ = v.defect h f := by
  (focus (rewrite [v.cutDefect_eq h hf, v.spec_full p a, v.spec_bot p b, map_full, map_full]; rotate_left; exact Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left); exact Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left); try with_reducible rfl))
  simp [defect, gap, Charge.gap]

theorem cutDefect_id (p : 0 ≤ h) (a : v.Dom A X) (Y : W.G.Cut) :
    v.cutDefect h A.id X Y =
      v.weight * h * gap X Y - W.charge.gap (v.spec h A X) (v.spec h A Y) := by
  (focus (rewrite [v.cutDefect_eq h (A := A) (B := A), W.η.arr_idT, map_id, redArr_id, map_id,
    inf_of_le_left, inf_of_le_left]; rotate_left; exact Dom.spec_le a p; exact a.le; exact on_iff.mpr ⟨src_id A, tgt_id A⟩; try with_reducible rfl))

theorem im_red_le (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
  rw [v.im_redArr h t, (b.reg_im t).spec_eq_reduce v p]
  apply map_mono
  (focus (rewrite [(b.reg_im t).le_sat_iff, W.η.cut_imT]; rotate_left; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) t) (le_refl B.full)); try with_reducible rfl))

theorem defect_eq_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  rw [((b.reg_im t).dom v).charge_spec p, defect, len_im]

theorem defect_nonneg (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    0 ≤ v.defect h f := by
  rw [v.defect_eq_im p t b, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (((b.reg_im t).dom v).spec_le p) (v.im_red_le p t b)

theorem defect_zero_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = 0 ↔ v.spec h B (W.η.arr f).im = (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, Base.sub_eq_zero]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt (((b.reg_im t).dom v).spec_le p)
    ((v.im_red_le p t b).lt_of_ne (Ne.symm n))).ne' e

theorem defect_of_eta_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, charge_full]

theorem defect_zero_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = 0 ↔ (v.redArr h f).Epi := by
  rw [v.defect_zero_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, Epi, tgt_redArr, t, eq_comm]

theorem defect_le (p : 0 ≤ h) (f : W.C.Arr) :
    v.defect h f ≤ v.weight * h * len (W.η.arr f) := by
  rw [defect, sub_le_self_iff, ← W.charge.zero]
  exact (v.tor_red p f.tgt).strict.mono_le (by exact le_trans (im_le_full (v.redArr h f)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h f.tgt).full) (tgt_redArr v h f)) (le_refl (v.red h f.tgt).full))) bot_le

theorem down_im_red (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) :
    (v.down k h B).map (v.redArr k f).im = (v.redArr h f).im := by
  rw [v.im_redArr k t, v.im_redArr h t, down, ← map_comp, v.reduce_reduce_of_le p le]

theorem defect_mono (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ v.defect k f := by
  have q := p.trans le
  have c := (b.reg_im t).dom v
  rw [v.defect_eq_im p t b, v.defect_eq_im q t b, ← c.down_spec p le, ← v.down_im_red p le t]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.im_red_le q t b)
section
variable (p : 0 ≤ h) (hf : (Sheet.Arr.On f A B)) (a : W.Bundle A) (b : W.Bundle B)
include p hf a b

theorem le_ker_red :
    v.spec h A (W.η.arr f).ker ≤ (v.redArr h f).ker := by
  have le := (b.dom_bot v).spec_comap_le p a hf
  rwa [v.spec_bot p b, comap_bot, comap_bot] at le

theorem defect_eq_ker :
    v.defect h f = W.charge (v.redArr h f).ker - W.charge (v.spec h A (W.η.arr f).ker) := by
  (focus (rewrite [← v.cutDefect_full_bot p hf a b, v.cutDefect_eq_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]; rotate_left; exact le_trans (ker_le_full (W.η.arr f)) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))) (le_refl (W.η.5 A).full)); exact le_trans (ker_le_full (v.redArr h f)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); try with_reducible rfl))

theorem defect_zero_ker :
    v.defect h f = 0 ↔ v.spec h A (W.η.arr f).ker = (v.redArr h f).ker := by
  (focus (rewrite [← v.cutDefect_full_bot p hf a b, v.cutDefect_zero_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]; rotate_left; exact le_trans (ker_le_full (v.redArr h f)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); exact le_trans (ker_le_full (W.η.arr f)) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))) (le_refl (W.η.5 A).full)); try with_reducible rfl))

theorem defect_of_eta_mono (m : (W.η.arr f).Mono) :
    v.defect h f = W.charge (v.redArr h f).ker := by
  rw [v.defect_eq_ker p hf a b, m.ker, v.spec_bot p a, W.charge.zero, sub_zero]

theorem defect_zero_mono (m : (W.η.arr f).Mono) :
    v.defect h f = 0 ↔ (v.redArr h f).Mono := by
  rw [v.defect_zero_ker p hf a b, m.ker, v.spec_bot p a, eq_comm]
  rfl
end
end Place
namespace Isogeny
variable (hf : W.Isogeny A B f) (v : W.Place) (p : 0 ≤ h)
include hf p

theorem defect_eq_ker : v.defect h f = W.charge (v.redArr h f).ker :=
  v.defect_of_eta_mono p hf.on hf.source hf.target hf.generic.mono

theorem defect_zero : v.defect h f = 0 ↔ (v.redArr h f).Iso := by
  have a := v.defect_zero_mono p hf.on hf.source hf.target hf.generic.mono
  have b := v.defect_zero_epi p hf.on.tgt hf.target hf.generic.epi
  exact ⟨fun e => ⟨a.mp e, b.mp e⟩, fun i => a.mpr i.mono⟩
end Isogeny
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Loss.Generic.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Isogeny
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {f g : W.C.Arr} {A B D : W.C.Ob}
  {X X' Y Y' : W.G.Cut}

theorem loss_nonneg (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) : 0 ≤ W.loss f := by
  rw [W.loss_eq hf]
  exact sub_nonneg.mpr (W.deg_ker_im hf hb)

theorem loss_eq_sub (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) :
    W.loss f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ W.charge.arr_add_ker f
  rw [W.loss_eq hf, deg, hb.sat_ker hf, ← e]; abel

theorem loss_eq_zero (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) :
    W.loss f = 0 ↔ W.Saturated B f.im := by
  rw [W.loss_eq_sub hf hb, sub_eq_zero]
  constructor
  · intro e
    exact W.sat_eq_of_le (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full))) (W.η.cut_imT f) e.le ▸ (hb.reg_im hf.tgt).saturated
  · intro h
    exact h.deg_eq (W.η.cut_imT f)

theorem loss_of_epi (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) (he : f.Epi) :
    W.loss f = 0 :=
  (W.loss_eq_zero hf hb).mpr (by rw [he.im, hf.tgt]; exact saturated_full W B)

theorem loss_of_mono (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) (hm : f.Mono) :
    W.loss f = W.deg B (W.η.arr f).im - W.d A := by
  rw [W.loss_eq_sub hf hb, W.d_im hf.src hm]

theorem loss_of_eta_epi (hf : (Sheet.Arr.On f A B)) (he : (W.η.arr f).Epi) :
    W.loss f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [W.loss_eq hf, he.im, (W.η.arr_on hf).tgt, deg_full]

theorem loss_eq_zero_iff_epi (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B)
    (he : (W.η.arr f).Epi) :
    W.loss f = 0 ↔ f.Epi := by
  refine ⟨fun e => ?_, W.loss_of_epi hf hb⟩
  unfold Arr.Epi
  rw [hf.tgt]
  refine ((W.loss_eq_zero hf hb).mp e).eq_of_eta (W.saturated_full B) ?_
  rw [W.η.cut_imT, he.im, (W.η.arr_on hf).tgt, W.η.cut_fullT]

theorem cutLoss_nonneg (hf : (Sheet.Arr.On f A B)) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_eq hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (W.map_supermod hf hx hy)

theorem cutLoss_eq_sub (hf : (Sheet.Arr.On f A B)) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq hf, sub_sub, W.map_balance hf hx hy, sup_comm (f.map _)]
  abel

theorem cutLoss_eq_zero (hf : (Sheet.Arr.On f A B)) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y = 0 ↔ W.Saturated B (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq_sub hf hx hy, sup_comm (f.map _), sup_comm _ Y, sub_eq_zero]
  constructor
  · intro e
    rw [← W.sat_eq_of_le (by exact sup_le (Reg.sat_le hy) (le_trans (Arr.map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)))) (W.eta_sup_map_sat hf hx hy) e.le]
    exact (hy.sup (hx.map hy.bundle hf)).saturated
  · intro h
    exact h.deg_eq (W.eta_sup_map_sat hf hx hy)

theorem cutLoss_full_bot (hf : (Sheet.Arr.On f A B)) (hb : W.Bundle B) :
    W.cutLoss f (W.η.ob A).full ⊥ = W.loss f := by
  rw [W.cutLoss_eq hf, hb.deg_bot, W.deg_full, sub_zero, Arr.comap_bot,
    Arr.map_full (W.η.arr_on hf).src, sup_bot_eq, inf_of_le_right (by exact le_trans (Arr.ker_le_full (W.η.arr f)) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hf).left))) (le_refl (W.η.5 A).full))), W.loss_eq hf]

theorem cutLoss_le_of_split (hf : (Sheet.Arr.On f A B))
    (hx : W.Reg A X) (hy : W.Reg B Y) (hy' : W.Reg B Y')
    (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y' ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split h h']
  exact le_add_of_nonneg_left (W.cutLoss_nonneg hf (hx.inf (hy'.comap hx.bundle hf)) hy)

theorem cutLoss_le_of_split' (hf : (Sheet.Arr.On f A B))
    (hx : W.Reg A X) (hx' : W.Reg A X') (hy : W.Reg B Y)
    (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X') :
    W.cutLoss f X' Y ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split' h h' (hf.src.symm ▸ hx'.le)]
  exact le_add_of_nonneg_right (W.cutLoss_nonneg hf hx ((hx'.map hy.bundle hf).sup hy))

theorem loss_comp_eq_add (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B D))
    (hb : W.Bundle B) (hd : W.Bundle D)
    (he : (W.η.arr f).Epi) (hm : (W.η.arr g).Mono) :
    W.loss ((Sheet.Arr.comp g f)) = W.loss f + W.loss g := by
  rw [← W.cutLoss_full_bot (hg.comp hf) hd, W.cutLoss_comp (hf.tgt.trans hg.src.symm),
    Arr.comap_bot, hm.ker, sup_bot_eq, Arr.map_full (W.η.arr_on hf).src, he.im,
    (W.η.arr_on hf).tgt, W.cutLoss_full_bot hf hb, W.cutLoss_full_bot hg hd]
namespace Isogeny
variable {W}

theorem loss (h : W.Isogeny A B f) : W.loss f = W.d B - W.d A := by
  rw [W.loss_of_mono h.on h.target h.mono, h.generic.epi.im, (W.η.arr_on h.on).tgt, deg_full]

theorem loss_eq_zero (h : W.Isogeny A B f) : W.loss f = 0 ↔ f.Iso := by
  rw [W.loss_eq_zero_iff_epi h.on h.target h.generic.epi]
  exact ⟨fun e => ⟨h.mono, e⟩, Arr.Iso.epi⟩

theorem loss_comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.loss ((Sheet.Arr.comp g f)) = W.loss f + W.loss g :=
  W.loss_comp_eq_add hf.on hg.on hf.target hg.target hf.generic.epi hg.generic.mono

theorem loss_plus {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss ((Sheet.HasPlus.plus f g)) = W.loss f + W.loss g := by
  rw [(hf.plus hg).loss, hf.loss, hg.loss, d_plus, d_plus]
  abel

theorem loss_mul {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss (f * g) = W.r A * W.loss g + W.loss f * W.r D := by
  rw [(hf.mul hg).loss, hf.loss, hg.loss, W.d_mul hf.target, W.d_mul hf.source,
    hf.r_eq, hg.r_eq, mul_sub, sub_mul]
  abel
end Isogeny
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Loss.CRT.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {ι : Type*} (W : Coh) {A : W.C.Ob} {X Y K : W.C.Cut}

theorem sum_gap_map_le (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hX : X ≤ A.full) (hK : K ≤ X)
    (he : W.η.cut K = W.η.cut X)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map Y) :
    ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y)
      ≤ W.charge X - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (W.charge_le hK hX he)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (W.η.cut_mono hK') ((W.η.cut_mono h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' := inf_le_inf_left _ ((f i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX, Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X') (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [hsame j hj]))

theorem gap_map_eq_sum (s : Finset ι) (f : ι → W.C.Arr) (g : W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hg : g.src = A)
    (hker : ∀ i ∈ s, g.ker ≤ (f i).ker)
    (hfull : W.η.cut g.ker = (W.η.ob A).full)
    (htotal : W.charge g.im = ∑ i ∈ s, W.charge (f i).im)
    (hX : X ≤ A.full) (hY : Y ≤ A.full) :
    W.charge.gap (g.map X) (g.map Y) =
      ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y) := by
  let q (U : W.C.Cut) := W.charge (g.map U)
  let p (U : W.C.Cut) := ∑ i ∈ s, W.charge ((f i).map U)
  have hle (U V : W.C.Cut) (hle : V ≤ U) (hu : U ≤ A.full) :
      p U - p V ≤ q U - q V := by
    have hv := hle.trans hu
    have e : q U - q V = W.charge U - W.charge (U ⊓ g.comap (g.map V)) := by
      change _ = W.charge.gap U _
      rw [← W.charge.gap_map g (by exact le_trans hu (Eq.mpr (congrArg (fun x => A.full ≤ x.full) hg) (le_refl A.full)))]
      rw [Charge.gap, inf_of_le_right (g.map_mono hle)]
    rw [e]
    apply le_trans _ (W.sum_gap_map_le (Y := V) s f hf crt hu inf_le_left ?_ ?_)
    · unfold p
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun i _ => by rw [Charge.gap, inf_of_le_right ((f i).map_mono hle)])
    · rw [W.η.cut_infT hu (by exact le_trans (Arr.comap_le_full g (g.map V)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) hg) (le_refl A.full)))]
      exact inf_of_le_left <| (W.η.cut_le_fullT hu).trans
        (hfull.ge.trans <| W.η.cut_mono <| g.ker_le_comap _)
    · intro i hi
      have h := hf i hi
      (focus (rewrite [Arr.map_le_iff_le_comap, Arr.comap_map, Arr.comap_map]; rotate_left; exact le_trans inf_le_left (le_trans hu (Eq.mpr (congrArg (fun x => A.full ≤ x.full) h) (le_refl A.full))); try with_reducible rfl))
      rw [h, hg]
      exact inf_le_right.trans (sup_le_sup (hker i hi) le_rfl)
  have hbot : p ⊥ = q ⊥ := by simp [p, q]
  have htop : p A.full = q A.full := by
    unfold q p
    rw [Arr.map_full hg, htotal]
    exact Finset.sum_congr rfl (fun i hi => by rw [Arr.map_full (hf i hi)])
  have eq (U : W.C.Cut) (hu : U ≤ A.full) : p U = q U := by
    have hl := hle U ⊥ bot_le hu
    have hr := hle A.full U hu le_rfl
    rw [hbot] at hl
    rw [htop] at hr
    exact le_antisymm (sub_le_sub_iff_right _ |>.mp hl) (sub_le_sub_iff_left _ |>.mp hr)
  rw [W.charge.gap_eq_sup, ← Arr.map_sup]
  change q _ - q _ = _
  rw [← eq _ (sup_le hX hY), ← eq _ hY]
  simp_rw [p, ← Finset.sum_sub_distrib, Charge.gap_eq_sup, Arr.map_sup]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
