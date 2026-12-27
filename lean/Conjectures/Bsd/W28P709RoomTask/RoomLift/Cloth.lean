import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08OptimizerTheory
import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08CoreTheory
import Conjectures.Bsd.ClosureC08AlgebraTheory
import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08SectionTheory
import Conjectures.Bsd.ClosureC08RectangleTheory
import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08StarTheory
import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08PriceTheory
import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureTensorPressureTheory
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Root

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09 Star, Cloth and Volume. Directed sections and probes. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

namespace Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomC08Spine (OptimizerTheory)

theorem starTheory : StarTheory.{0} := by
  have : AlgebraTheory := ClosureC08AlgebraTheory
  have : CoreTheory := ClosureC08CoreTheory
  have : SectionTheory := ClosureC08SectionTheory
  have : TensorPressureTheory := ClosureTensorPressureTheory
  have : OptimizerTheory := ClosureC08OptimizerTheory
  have : RectangleTheory := ClosureC08RectangleTheory
  exact ClosureC08StarTheory

theorem priceTheory : PriceTheory := by
  have : AlgebraTheory := ClosureC08AlgebraTheory
  have : CoreTheory := ClosureC08CoreTheory
  have : SectionTheory := ClosureC08SectionTheory
  have := starTheory
  exact ClosureC08PriceTheory

end Conjectures.Bsd.SpineP677.C09.Raw

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomMegaC07C08 (KNet DiagAlgebra PriceTheory
  PriceSpec CoreTheory KernelPriceBasic AlgebraTheory SectionTheory RectangleTheory cohCell)
open Conjectures.Bsd.LowerWaveFV1 (PacketBound)
open Filter MeasureTheory Topology
open Conjectures.Bsd.RadcomMegaC07C08.KernelExt (diag)
open scoped Classical

/- C09/Star/Cloth -/
namespace Conjectures.Bsd.SpineP677.C09.Raw
open Sheet
open scoped Classical

/-- Tape data at every width. -/
structure Weaver (W : Coh) (G : QGroup) where
  spool : ℝ → W.C.Ob
  ker : ℝ → Profile G → W.G.Cut
  second : ℝ → Profile G → W.G.Cut
  maskBase : ℝ → ℝ → ℝ → W.G.Cut

namespace Weaver
variable {W : Coh} {G : QGroup} (L : Weaver W G)

/-- Product description: name each factor with a distinct color and
give it a width (before clipping). -/
structure Cloth (_L : Weaver W G) (ι : Type) where
  color : ι ↪ ℝ
  width : ι → ℝ

def base (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.ker w, max w 0, 1⟩

def shadeBase (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.second w, max w 0, 1⟩

section Slot
variable [W.Strict]

/-- Tape, tagged with color `c`. -/
def tape (c w : ℝ) : Kernel W G := (L.base w).tag c

/-- Second generation tape, differing only on kernel assignments. -/
def shade (c w : ℝ) : Kernel W G := (L.shadeBase w).tag c

/-- Mask at a half-open portion. -/
def mask (c w l r : ℝ) : W.G.Cut :=
  ((W.η.ob (L.spool w)).enter c).map (L.maskBase w l r)

end Slot

variable {L}

/-- Two sublists form a partition. -/
structure Divides {ι J K : Type} (f : J ↪ ι) (g : K ↪ ι) : Prop where
  disj : ∀ j k, f j ≠ g k
  cover : ∀ i, i ∈ Set.range f ∨ i ∈ Set.range g

/-- Remaining vertices at a star center. -/
structure Removes {ι J : Type} (i : ι) (f : J ↪ ι) : Prop where
  ne : ∀ j, f j ≠ i
  cover : ∀ k, k ≠ i → k ∈ Set.range f

/-- All indices, as a finite set. -/
def indices (ι : Type) [Finite ι] : Finset ι := Set.toFinite Set.univ |>.toFinset

/-- Product over all indices. -/
def batch {ι : Type} [Finite ι] {M : Type*} [Monoid M] (X : ι → M) : M :=
  (indices ι).ten X

namespace Cloth
variable {ι J : Type} (c : L.Cloth ι)

theorem ext {d : L.Cloth ι} (h : c.color = d.color) (k : c.width = d.width) :
    c = d := by cases c; cases d; congr

def pull (f : J ↪ ι) : L.Cloth J :=
  ⟨f.trans c.color, c.width ∘ f⟩

def erase (i : ι) : L.Cloth {j // j ≠ i} :=
  c.pull (.subtype _)

def erase₂ (i j : ι) : L.Cloth {k // k ≠ i ∧ k ≠ j} :=
  c.pull (.subtype _)

def recolor (d : ι ↪ ℝ) : L.Cloth ι :=
  ⟨d, c.width⟩

variable [W.Strict]

def slot (i : ι) : Kernel W G :=
  L.tape (c.color i) (c.width i)

def shade (i : ι) : Kernel W G :=
  L.shade (c.color i) (c.width i)

def mask (i : ι) (l r : ℝ) : W.G.Cut :=
  L.mask (c.color i) (c.width i) l r

variable [Finite ι]

/-- Product of tapes. -/
def obj : W.C.Ob := batch fun i => (c.slot i).obj

/-- Its full cut. -/
def full : W.G.Cut := (W.η.ob c.obj).full

/-- A diagonal constraint as a cylinder on the product. For distinct indices only. -/
def edge (i j : ι) (P : Profile G) : W.G.Cut :=
  Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag (c.slot i) (c.slot j) P * (c.erase₂ i j).full

/-- Section. -/
def sec (E : Edges ι (Profile G)) : W.G.Cut :=
  meets c.full fun ij : {ij : ι × ι // ij.1 ≠ ij.2} =>
    c.edge ij.1.1 ij.1.2 (E ij.1.1 ij.1.2)

/-- Product of slot kernels. -/
def kernels (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.slot i).ker (F i)

/-- Product of second generation kernels. -/
def shades (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.shade i).ker (F i)

/-- Net on the product of tapes with given cut imposed. -/
def net (M : W.G.Cut) : KNet W G ι where
  obj := c.obj
  mask := M
  tape := c.slot
  side i := (c.erase i).obj
  arrow _ := (W.η.ob c.obj).id

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw


/- C09/Star/Ready -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver

variable {W : Coh} [W.Strict] {G : QGroup}

class Ready (L : Weaver W G) : Prop where
  basic (c w) : (L.tape c w).Basic
  algebra (c w d v) : DiagAlgebra (L.tape c w) (L.tape d v)
  clear_diag (c w d v P) :
    W.Clear ((L.tape c w).obj * (L.tape d v).obj) (Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag (L.tape c w) (L.tape d v) P)

export Ready (basic algebra clear_diag)

/-- Second generation tape assumptions:
clear kernels, exactly the same diagonals. -/
class Shaded (L : Weaver W G) : Prop where
  basic_shade (c w) : (L.shade c w).Basic
  clear_shade (c w P) : W.Clear (L.tape c w).obj ((L.shade c w).ker P)
  diag_shade (c w d v P) :
    Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag (L.shade c w) (L.shade d v) P = Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag (L.tape c w) (L.tape d v) P

export Shaded (basic_shade clear_shade diag_shade)

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/Masked -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {ι : Type}

/-- Generic trial cut. `T` is center, `B` opposite bundle;
`D` gives diagonal constraints at center. -/
def trialCut (T B : W.C.Ob) (D : W.G.Cut) (X : W.C.Ob) (M : W.G.Cut)
    (K C : ι → W.G.Cut) : W.G.Cut :=
  meets (D * (W.η.ob X).full ⊓ (W.η.ob T).full * M)
    fun j => W.cyl T (B * X) (K j) (C j)

/-- Penalties counted by portion lengths. -/
def fees (l r : ι → ℝ) (C : ι → W.G.Cut) : Pens ι W.G.Cut :=
  ⟨fun j => max (r j - l j) 0, C⟩

variable [W.Strict] {L : Weaver W G}

/-- All diagonal constraints for incident profiles. -/
def Cloth.incident [Finite ι] (c : L.Cloth ι) (T : Kernel W G) (P : ι → Profile G) :
    W.G.Cut :=
  (c.net c.full).diag T (W.η.ob T.obj).full P

class Masked (L : Weaver W G) : Prop where
  clear_mask (d w l r) : W.Clear (L.tape d w).obj (L.mask d w l r)
  mask_anti (d w) {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    L.mask d w l r ≤ L.mask d w l' r'
  len_mask (d w l r) :
    len (L.mask d w l r) = max (w - max (r - l) 0) 0
  pressure (d w) {I J : Type} [Finite I] [Fintype J]
      (c : L.Cloth I) {P : I → Profile G} (hp : ∀ i, (P i).Lsc)
      {X : W.C.Ob} (hx : W.Neutral X)
      {M : W.G.Cut} (hm : W.Clear (c.obj * X) M)
      {l r : J → ℝ} (hd : Pairwise fun i j =>
        Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
      {C : J → W.G.Cut} (hc : ∀ j, W.Clear (c.obj * X) (C j)) :
    len (trialCut (L.tape d w).obj c.obj (c.incident (L.tape d w) P) X M
        (fun j => L.mask d w (l j) (r j)) C) =
      ((W.D (c.obj * X)).restrict (· ≤ M ⊓ c.kernels P * (W.η.ob X).full)).P (fees l r C) w

export Masked (clear_mask mask_anti len_mask pressure)

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/Link -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Strict] {G : QGroup} {a : ℕ}

structure Normal (L : Weaver W G) (R : Rotor W G) : Prop where
  normal (c w) : (L.tape c w).Normal R

/-- Main interface. With a link `h` one can use
`have := h.ready; have := h.shaded`. -/
structure Link (L : Weaver W G) (R : Rotor W G) (S : Sky G a) : Prop
    extends L.Normal R where
  ready : L.Ready
  shaded : L.Shaded
  regular : S.regular = (price R).Regular
  reg (c w) {P} (h : S.regular P) :
    W.Reg (L.tape c w).obj ((L.tape c w).ker P)
  price (c w) {P} (h : S.regular P) :
    S.price w P = -W.deg (L.tape c w).obj ((L.tape c w).ker P)
  layer (c w) {P Q} (hP : S.regular P) (hQ : S.regular Q) (h : P ≤ Q) :
    S.layer w P Q =
      (W.slope (cohCell W (L.tape c w).obj ((L.tape c w).ker Q) ((L.tape c w).ker P))).μ
  len_sec {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)} (h : E.Lsc) :
    len (c.sec E) = S.raw E c.width
  deletion {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)} (h : E.Lsc) (F H : ι → Profile G) :
    len (c.sec E ⊓ c.kernels F ⊓ c.shades H) =
      S.raw E (fun i => c.width i - (F i).mass - (H i).mass)
  tendsto_raw {ι : Type} [Finite ι] {E : ℕ → Edges ι (Profile G)}
      {F : Edges ι (Profile G)} (he : ∀ n, (E n).Lsc)
      (hm : ∀ i j, Monotone (fun n => E n i j))
      (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z)))
      {w : ℕ → ι → ℝ} {v : ι → ℝ} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => S.raw (E n) (w n)) atTop (𝓝 (S.raw F v))

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/Service -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver

class Service : Prop where
  exists_link {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [Monster W]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [HasTapes R]
      {a : ℕ} (ha : 0 < a) (hb : PacketBound a (price R).cost) :
    ∃ (L : Weaver W G) (S : Sky G a), L.Link R S ∧ L.Masked ∧ S.Basic

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/MaskService -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver

class MaskService : Prop where
  masks {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [Monster W]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [HasTapes R]
      {a : ℕ} (ha : 0 < a) (hb : PacketBound a (price R).cost) :
    ∃ (L : Weaver W G), (∀ w, (L.base w).Normal R) ∧
      L.Normal R ∧ L.Ready ∧ L.Masked

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/BaseService -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver

class BaseService : Prop where
  base {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [Monster W]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [HasTapes R]
      {a : ℕ} (ha : 0 < a) (hb : PacketBound a (price R).cost)
      (L : Weaver W G) (hbase : ∀ w, (L.base w).Normal R)
      (hn : L.Normal R) (hr : L.Ready) :
    ∃ z, ∃ (S : Sky G a), Link {L with second := z} R S ∧ S.Basic

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


/- C09/Star/WeaverService -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver

theorem copy_masked {W : Coh} [W.Strict] {G : QGroup}
    (L : Weaver W G) [L.Masked] (z) : Masked {L with second := z} where
  clear_mask := L.clear_mask
  mask_anti := L.mask_anti
  len_mask := L.len_mask
  pressure d w _ _ _ _ c _ hp _ hx _ hm _ _ hd _ hc :=
    L.pressure d w ⟨c.color, c.width⟩ hp hx hm hd hc

theorem service [MaskService] [BaseService] : Service where
  exists_link hG R _ _ _ ha hb := by
    obtain ⟨L, base, hn, hr, hm⟩ := MaskService.masks hG R ha hb
    obtain ⟨z, S, k, b⟩ := BaseService.base hG R ha hb L base hn hr
    exact ⟨_, S, k, copy_masked L z, b⟩

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver


namespace Conjectures.Bsd.SpineP677.C09.Raw
variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
variable {R : Rotor W G} [R.Law] [HasTapes R]

theorem price_spec (R : Rotor W G) [R.Law] [HasTapes R] : PriceSpec R :=
  @PriceTheory.spec priceTheory W _ _ G R _ _

theorem packet_regular (h : PacketBound a (price R).cost)
    (hg : G.Full) (p : Packet) : (price R).Regular (p.profile G) := by
  obtain ⟨_,_,he⟩ := h
  exact (price_spec R).basic.regular (p.lsc_profile G)
    (by rw [p.mass_profile hg]; exact lt_add_of_pos_left _ zero_lt_one)
    (he p zero_lt_one).2.1

lemma kernel_regular {T : Kernel W G} (h : T.Input R) {P : Profile G}
    (hp : (price R).Regular P) : W.Reg T.obj (T.ker P) := by
  have hw : T.width = max T.width 0 := (max_eq_left h.width_nonneg).symm
  have finite : T.cost P ≠ ⊤ := by
    rw [(price_spec R).cost h hp.lsc hw]
    exact hp.finite _
  by_contra bad
  exact finite (by simp only [Kernel.cost, ite_eq_right bad])

namespace Weaver
variable {L : Weaver W G} {S : Sky G a}

theorem ready_of_normal (h : L.Normal R) : L.Ready where
  basic d w := (h.normal d w).toBasic
  algebra d w c u := Conjectures.Bsd.ClosureC08AlgebraTheory.diag_algebra
    (h.normal d w).toBasic (h.normal c u).toBasic
  clear_diag d w c u := by
    have : CoreTheory := Conjectures.Bsd.ClosureC08CoreTheory
    have : SectionTheory := Conjectures.Bsd.ClosureC08SectionTheory
    have : RectangleTheory := Conjectures.Bsd.ClosureC08RectangleTheory
    exact (RectangleTheory.spec R).clear_diag (h.normal d w).toInput (h.normal c u).toInput

lemma Normal.reg (h : L.Normal R) (c w) {P} (hp : (price R).Regular P) :
    W.Reg (L.tape c w).obj ((L.tape c w).ker P) :=
  kernel_regular (h.normal c w).toInput hp

lemma Normal.tape_price (h : L.Normal R) (c w : ℝ) {P} (hp : (price R).Regular P) :
    ((price R).cost w P).toReal = -W.deg (L.tape c w).obj ((L.tape c w).ker P) := by
  have hi := (h.normal c w).toInput
  have hw : (L.tape c w).width = max w 0 := rfl
  rw [← (price_spec R).cost hi hp.lsc hw, Kernel.cost, ite_eq_left (h.reg c w hp),
      show (L.tape c w).ρ = 1 from rfl, div_one, EReal.toReal_coe]

end Weaver
variable {L : Weaver W G} {S : Sky G a}
namespace Weaver.Link

lemma shrinkLaw (h : L.Link R S) : S.ShrinkLaw where
  raw_shrink B _ :=
    h.tendsto_raw (E := fun n => (B.shrink n).profile G) (F := B.profile G)
      (fun _ => Edges.profile_lsc _ _)
      (fun i j => (B i j).monotone_profile_shrink G)
      (fun i j => (B i j).tendsto_profile_shrink)
      tendsto_const_nhds

lemma focus 
    [S.Basic]
    (h : L.Link R S) {w : ℝ} (hw : 0 < w) :
    ∃ F : ℕ → Profile G,
      (∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, (F i).ThinAt 1 ε) ∧
      Tendsto (fun i => (F i).mass) atTop (𝓝 0) ∧
      Tendsto (fun i => (F i).comass / (F i).mass) atTop (𝓝 1) ∧
      Tendsto (fun i => (∫ z, |z-w| ∂S.layer w 0 (F i)) / (F i).mass) atTop (𝓝 0) := by
  have hT := h.normal 0 w
  have we : (L.tape 0 w).width = w := max_eq_left hw.le
  let M := (W.η.ob (L.tape 0 w).obj).full
  have ml : len M = w := hT.rank_eq.trans we
  let e (i : ℕ) := 1 / (i+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold M at ml
  choose F hf using fun i => (Conjectures.Bsd.ClosureC08CoreTheory.focus R).exists_focus (T := L.tape 0 w) ⟨hT.toInput,hT.unit⟩ (by rwa [we]) 1 (e i) (by unfold e; positivity)
  have good : ∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass := by
    filter_upwards [he.eventually (gt_mem_nhds hw)] with i hi
    rw [h.regular]
    exact ⟨(price_spec R).basic.regular (hf i).lsc
      ((hf i).mass_le.trans_lt hi) (by
        rw [← (price_spec R).cost hT.toInput (hf i).lsc (show (L.tape 0 w).width = max w 0 from rfl),
          Kernel.cost, ite_eq_left (hf i).reg]
        exact EReal.coe_ne_top _), (hf i).mass_pos⟩
  refine ⟨F,good,fun ε hε => ?_, ?_, ?_, ?_⟩
  · filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact (hf i).thin.mono (le_of_lt hi)
  · exact squeeze_zero (fun i => (hf i).mass_pos.le) (fun i => (hf i).mass_le) he
  · refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he)
    rw [Real.dist_eq, div_sub_one (hf i).mass_pos.ne', abs_div, abs_of_pos (hf i).mass_pos,
        div_le_iff₀ (hf i).mass_pos]
    simpa using (hf i).comass_close
  · refine squeeze_zero' (.of_forall fun i => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (hf i).mass_pos.le) ?_ he
    filter_upwards [good] with i hi
    rw [div_le_iff₀ hi.2, h.layer 0 _ S.regular_zero hi.1 zero_le,
      hT.toBasic.ker_zero]
    simpa only [Z.R_one, one_mul, mul_one, inf_eq_right.mpr (hT.toBasic.ker_le _), ml, SLaw.dev]
      using (hf i).dev

end Weaver.Link


end Conjectures.Bsd.SpineP677.C09.Raw
namespace Finset
open scoped Function Classical

variable {ι κ ν A : Type*} [Monoid A] {g : ι → A}

lemma ten_map_embedding (e : κ ↪ ι) (s : Finset κ)
    (h : Pairwise (Commute on g)) {f : κ → A} (he : ∀ k ∈ s, g (e k) = f k) :
    (s.map e).ten g = s.ten f := by
  refine Eq.symm (ten_bijOn (e := e) ?_ (fun k hk => (he k hk).symm) ?_)
  · rw [coe_map]
    exact ⟨Set.mapsTo_image .., e.injective.injOn, fun _ hv => hv⟩
  · intro k hk l hl hd
    change Commute (f k) (f l)
    rw [← he k hk, ← he l hl]
    exact h (e.injective.ne hd)

end Finset

section
variable {ι : Type*} {s : Finset ι} {l : List ι}

section

variable {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
  {f g : ι → M}

lemma List.ten_le_ten (h : ∀ i ∈ l, f i ≤ g i) : l.ten f ≤ l.ten g := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.ten_cons, List.ten_cons]
    exact mul_le_mul' (h i List.mem_cons_self) (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

lemma Finset.ten_le_ten (h : ∀ i ∈ s, f i ≤ g i) : s.ten f ≤ s.ten g :=
  List.ten_le_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end


namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] [C.Rectangle] {X : ι → C.Ob}
lemma Ob.full_list_ten (l : List ι) (X : ι → C.Ob) :
    (l.ten X).full = l.ten (fun i => (X i).full) := by
  induction l <;> simp only [List.ten_nil, List.ten_cons, full_one, full_mul, *]

lemma Ob.full_ten (s : Finset ι) (X : ι → C.Ob) :
    (s.ten X).full = s.ten (fun i => (X i).full) :=
  full_list_ten s.toList X


end Conjectures.Bsd.SeedC03.Sheet
end

namespace Conjectures.Bsd.RadcomC08Spine.Kernel
variable {W : Coh} {G : QGroup}
abbrev diag := @Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag W G
abbrev DiagAlgebra := @Conjectures.Bsd.RadcomMegaC07C08.DiagAlgebra W G
theorem diag_antitone [W.Metric] (T U : Kernel W G) : Antitone (T.diag U) := by
  intro P Q h
  letI : Nonempty (Conjectures.Bsd.RadcomMegaC07C08.KernelExt.ProfileBox P) :=
    ⟨⟨0, 0, by intro x y hx hy; exact absurd hx (lt_irrefl (0 : ℝ))⟩⟩
  unfold diag Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag
  refine le_ciInf fun b => ?_
  exact ciInf_le (OrderBot.bddBelow _) (⟨b.left, b.right, b.rect.mono h⟩ :
    Conjectures.Bsd.RadcomMegaC07C08.KernelExt.ProfileBox Q)
end Conjectures.Bsd.RadcomC08Spine.Kernel

namespace Conjectures.Bsd.SeedC03.Sheet.Ob
variable {C : Sheet} [C.Tensor] [C.Tag] {s : Set ℝ}
variable {ι : Type*} {A : ι → C.Ob} {t : Finset ι}
theorem colors_ten (h : ∀ i ∈ t, (A i).Colors s) : (t.ten A).Colors s :=
  Finset.ten_induction (fun x : C.Ob => x.Colors s) (fun _ _ => Colors.mul) (.one s) h
end Conjectures.Bsd.SeedC03.Sheet.Ob

/- C09/Cloth/Fabric -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}

theorem Divides.symm (d : Divides f g) : Divides g f where
  disj k j := (d.disj j k).symm
  cover i := (d.cover i).symm

theorem dividesCompl (f : J ↪ ι) :
    Divides f (.subtype (· ∉ Set.range f)) where
  disj j k e := k.2 ⟨j,e⟩
  cover i := or_iff_not_imp_left.mpr fun h => ⟨⟨i,h⟩,rfl⟩

theorem Removes.mem {i} (h : Removes i f) (k) : k ∈ Set.range f ↔ k ≠ i := by
  constructor
  · rintro ⟨j,rfl⟩
    exact h.ne j
  exact h.cover k

theorem removesSubtype (i : ι) : Removes i (.subtype (· ≠ i)) where
  ne j := j.2
  cover k h := ⟨⟨k,h⟩,rfl⟩

/-- One point. -/
def spot (i : ι) : Unit ↪ ι :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩

theorem Removes.divides {i} (h : Removes i f) : Divides f (spot i) where
  disj j _ := h.ne j
  cover j := by
    by_cases e : j = i
    · subst j; exact .inr ⟨(),rfl⟩
    exact .inl (h.cover _ e)

/-- Choose fresh colors on a finite index. -/
def palette (ι : Type) [Finite ι] : ι ↪ ℝ :=
  (Encodable.ofCountable ι).encode'.trans (Infinite.natEmbedding _)

@[simp] theorem mem_indices [Finite ι] (i : ι) : i ∈ indices ι := by simp [indices]

theorem indices_univ (ι : Type) [Fintype ι] : indices ι = Finset.univ :=
  Finset.eq_univ_of_forall mem_indices

section Batch
variable {M : Type*} [Monoid M] [Finite J] [Finite K] {X : ι → M}

theorem batch_image (h : Pairwise (Commute on X)) (f : J ↪ ι) :
    batch (X ∘ f) = ((indices J).map f).ten X :=
  (Finset.ten_map_embedding _ _ h (fun _ _ => rfl)).symm

theorem batch_range (h : Pairwise (Commute on X)) (e : Set.range f = Set.range g) :
    batch (X ∘ f) = batch (X ∘ g) := by
  rw [batch_image h, batch_image h]
  apply Finset.ten_congr _ (fun _ _ => rfl)
  ext i
  simpa using congrArg (i ∈ ·) e

theorem batch_region {H : Type} [Finite H] {a : H ↪ ι} (h : Pairwise (Commute on X))
    (e : Set.range a = Set.range f ∪ Set.range g)
    (d : ∀ j k, f j ≠ g k) :
    batch (X ∘ a) = batch (X ∘ f) * batch (X ∘ g) := by
  rw [batch_image h, batch_image h, batch_image h, ← Finset.ten_union]
  · apply Finset.ten_congr _ (fun _ _ => rfl)
    ext i
    simpa using congrArg (i ∈ ·) e
  · refine Finset.disjoint_left.mpr fun _ hj hk => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hk
    exact d j k hk.symm
  exact fun _ _ _ _ ne => h ne

variable [Finite ι]

theorem batch_reindex (h : Pairwise (Commute on X)) (e : Function.Surjective f) :
    batch X = batch (X ∘ f) := by
  apply batch_range (f := .refl _) h
  rw [Set.range_eq_univ.mpr e, Set.range_eq_univ.mpr (by exact fun i => ⟨i,rfl⟩)]

theorem batch_empty [IsEmpty ι] (X : ι → M) : batch X = 1 := by
  rw [batch, (show indices ι = ∅ from Finset.eq_empty_of_isEmpty _), Finset.ten_empty]

theorem batch_single [Subsingleton ι] (X : ι → M) (i : ι) : batch X = X i := by
  have : indices ι = {i} := by ext; simp [Subsingleton.elim _ i]
  rw [batch, this, Finset.ten_singleton]

theorem batch_split (h : Pairwise (Commute on X)) (d : Divides f g) :
    batch X = batch (X ∘ f) * batch (X ∘ g) := by
  apply batch_region (a := .refl _) h _ d.disj
  ext i
  exact ⟨fun _ => d.cover i, fun _ => ⟨i,rfl⟩⟩

theorem batch_peel (h : Pairwise (Commute on X)) {i} (d : Removes i f) :
    batch X = X i * batch (X ∘ f) := by
  rw [batch_split h d.divides.symm, batch_single _ ()]
  rfl

theorem batch_rest (h : Pairwise (Commute on X)) {i} (d : Removes i f) :
    batch (X ∘ (Function.Embedding.subtype (· ≠ i))) = batch (X ∘ f) := by
  apply batch_range h
  ext k
  rw [(removesSubtype i).mem, d.mem]

theorem batch_two_rest (h : Pairwise (Commute on X)) {i} (d : Removes i f) (j : J) :
    batch (fun k : {k // k ≠ i ∧ k ≠ f j} => X k.val) =
      batch (fun l : {l // l ≠ j} => X (f l.val)) := by
  apply batch_range (f := .subtype _) (g := (Function.Embedding.subtype _).trans f) h
  ext k
  constructor
  · rintro ⟨⟨k,hki,hkj⟩,rfl⟩
    obtain ⟨l,rfl⟩ := d.cover k hki
    exact ⟨⟨l,fun e => hkj (congrArg _ e)⟩,rfl⟩
  · rintro ⟨⟨l,hl⟩,rfl⟩
    exact ⟨⟨f l,d.ne _, f.injective.ne hl⟩,rfl⟩

theorem batch_peel_pair (h : Pairwise (Commute on X)) {i j} (hne : i ≠ j) :
    batch X = X i * X j * batch (fun k : {k // k ≠ i ∧ k ≠ j} => X k.val) := by
  let r := Function.Embedding.subtype (· ≠ i)
  let b : {k // k ≠ i} := ⟨j,hne.symm⟩
  have h' : Pairwise (Commute on X ∘ r) := fun _ _ ne => h (r.injective.ne ne)
  rw [batch_peel h (removesSubtype i), batch_peel h' (removesSubtype b), mul_assoc]
  exact congrArg (fun z => X i * (X j * z)) (batch_two_rest h (removesSubtype i) b).symm

end Batch

namespace Cloth
variable (c : L.Cloth ι)

omit [W.Strict] in
@[simp] theorem color_pull (f : J ↪ ι) : (c.pull f).color = f.trans c.color := rfl
omit [W.Strict] in
@[simp] theorem width_pull (f : J ↪ ι) : (c.pull f).width = c.width ∘ f := rfl
@[simp] theorem slot_pull (f : J ↪ ι) (j) : (c.pull f).slot j = c.slot (f j) := rfl
@[simp] theorem shade_pull (f : J ↪ ι) (j) : (c.pull f).shade j = c.shade (f j) := rfl
omit [W.Strict] in
@[simp] theorem mask_pull (f : J ↪ ι) (j) : (c.pull f).mask j = c.mask (f j) := rfl

/-- Generic fiber at a slot. -/
abbrev fiber (i : ι) : W.G.Ob := W.η.ob (c.slot i).obj
abbrev baseOb [Finite ι] : W.G.Ob := W.η.ob c.obj

@[simp] theorem fiber_pull (f : J ↪ ι) (j) : (c.pull f).fiber j = c.fiber (f j) := rfl

theorem apart {i j} (h : i ≠ j) : (c.slot i).obj.Apart (c.slot j).obj :=
  tag_apart _ _ (c.color.injective.ne h)

theorem aparte {i j} (h : i ≠ j) : (c.fiber i).Apart (c.fiber j) :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart h)

theorem pairwise_obj : Pairwise (Commute on fun i => (c.slot i).obj) :=
  fun _ _ h => (c.apart h).commute

theorem pairwise_cut {u : ι → W.G.Cut} (hu : ∀ i, u i ≤ (c.fiber i).full) :
    Pairwise (Commute on u) :=
  fun i j h => (c.aparte h).commute_cut (hu i) (hu j)

variable [Finite J] [Finite K]

theorem apart_pull (h : ∀ j k, f j ≠ g k) :
    (c.pull f).obj.Apart (c.pull g).obj :=
  ten_apart fun j _ => apart_ten fun k _ => c.apart (h j k)

theorem apart_peel {i} (h : Removes i f) : (c.slot i).obj.Apart (c.pull f).obj :=
  apart_ten fun j _ => c.apart (h.ne j).symm

theorem aparte_pull (h : ∀ j k, f j ≠ g k) :
    (c.pull f).baseOb.Apart (c.pull g).baseOb :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart_pull h)

theorem aparte_peel {i} (h : Removes i f) :
    (c.fiber i).Apart (c.pull f).baseOb :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart_peel h)

variable [Finite ι]

theorem colors : c.obj.Colors (Set.range c.color) :=
  colors_ten fun i _ => (colors_tag _ _).mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

theorem obj_reindex (h : Function.Surjective f) : c.obj = (c.pull f).obj :=
  batch_reindex c.pairwise_obj h
theorem obj_split (d : Divides f g) : c.obj = (c.pull f).obj * (c.pull g).obj :=
  batch_split c.pairwise_obj d
theorem obj_peel {i} (d : Removes i f) : c.obj = (c.slot i).obj * (c.pull f).obj :=
  batch_peel c.pairwise_obj d

theorem obj_empty [IsEmpty ι] : c.obj = 1 := batch_empty _
theorem obj_single [Subsingleton ι] (i) : c.obj = (c.slot i).obj := batch_single _ i

theorem obj_rest {i} (d : Removes i f) : (c.erase i).obj = (c.pull f).obj :=
  batch_rest c.pairwise_obj d
theorem obj_two_rest {i} (d : Removes i f) (j : J) :
    (c.erase₂ i (f j)).obj = ((c.pull f).erase j).obj :=
  batch_two_rest c.pairwise_obj d j
theorem obj_peel_pair {i j} (h : i ≠ j) :
    c.obj = (c.slot i).obj * (c.slot j).obj * (c.erase₂ i j).obj :=
  batch_peel_pair c.pairwise_obj h
theorem obj_two_symm (i j) :
    (c.erase₂ i j).obj = (c.erase₂ j i).obj := by
  apply batch_range (f := .subtype _) (g := .subtype _) c.pairwise_obj
  ext k
  simp [and_comm]

theorem base_split (d : Divides f g) :
    c.baseOb = (c.pull f).baseOb * (c.pull g).baseOb := by
  rw [baseOb, c.obj_split d, W.η.ob_mulT]
theorem base_peel {i} (d : Removes i f) :
    c.baseOb = c.fiber i * (c.pull f).baseOb := by
  rw [baseOb, c.obj_peel d, W.η.ob_mulT]
theorem base_peel_pair {i j} (h : i ≠ j) :
    c.baseOb = c.fiber i * c.fiber j * (c.erase₂ i j).baseOb := by
  rw [baseOb, c.obj_peel_pair h, W.η.ob_mulT, W.η.ob_mulT]

theorem base_batch : c.baseOb = batch c.fiber :=
  Finset.map_ten' _ W.η.ob_one (W.η.ob_mulT) _ _

theorem full_batch : c.full = batch (fun i => (c.fiber i).full) := by
  change c.baseOb.full = _
  rw [c.base_batch]
  exact full_ten ..

theorem batch_le {u : ι → W.G.Cut} (hu : ∀ i, u i ≤ (c.fiber i).full) : batch u ≤ c.full := by
  rw [c.full_batch]
  exact Finset.ten_le_ten (fun i _ => hu i)

theorem full_empty [IsEmpty ι] : c.full = 1 := c.full_batch.trans (batch_empty _)
theorem full_single [Subsingleton ι] (i) : c.full = (c.fiber i).full :=
  c.full_batch.trans (batch_single _ i)

theorem full_reindex (h : Function.Surjective f) : c.full = (c.pull f).full := by
  rw [full, c.obj_reindex h]; rfl
theorem full_rest {i} (d : Removes i f) : (c.erase i).full = (c.pull f).full := by
  rw [full, c.obj_rest d]; rfl
theorem full_two_rest {i} (d : Removes i f) (j : J) :
    (c.erase₂ i (f j)).full = ((c.pull f).erase j).full := by
  rw [full, c.obj_two_rest d]; rfl

theorem full_split (d : Divides f g) : c.full = (c.pull f).full * (c.pull g).full := by
  rw [full, c.obj_split d, W.η.ob_mulT, full_mul]; rfl
theorem full_peel {i} (d : Removes i f) :
    c.full = (c.fiber i).full * (c.pull f).full := by
  rw [full, c.obj_peel d, W.η.ob_mulT, full_mul]; rfl

theorem full_peel_pair {i j} (h : i ≠ j) :
    c.full = (c.fiber i).full * (c.fiber j).full * (c.erase₂ i j).full := by
  rw [full, c.obj_peel_pair h, W.η.ob_mulT, W.η.ob_mulT, full_mul, full_mul]; rfl

theorem obj_two_split (d : Divides f g) (i j : J) :
    (c.erase₂ (f i) (f j)).obj = ((c.pull f).erase₂ i j).obj * (c.pull g).obj := by
  apply batch_region (a := .subtype _) (f := (Function.Embedding.subtype _).trans f)
    (g := g) c.pairwise_obj _ (fun j k => d.disj j.val k)
  ext l
  constructor
  · rintro ⟨⟨l,hli,hlj⟩,rfl⟩
    rcases d.cover l with ⟨m,rfl⟩ | h
    · exact .inl ⟨⟨m,ne_of_apply_ne _ hli,ne_of_apply_ne _ hlj⟩,rfl⟩
    exact .inr h
  · rintro (⟨⟨m,hmi,hmj⟩,rfl⟩|⟨k,rfl⟩)
    · exact ⟨⟨f m,f.injective.ne hmi,f.injective.ne hmj⟩,rfl⟩
    · exact ⟨⟨g k,(d.disj i k).symm,(d.disj j k).symm⟩,rfl⟩

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Cloth/Edge -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

@[simp] theorem slot_width (i) : (c.slot i).width = max (c.width i) 0 := rfl
@[simp] theorem slot_ρ (i) : (c.slot i).ρ = 1 := rfl

section
variable [L.Ready]

theorem basic (i) : (c.slot i).Basic := Ready.basic ..

theorem algebra (i j) : (c.slot i).DiagAlgebra (c.slot j) := Ready.algebra ..

theorem diag_le (i j P) :
    diag (c.slot i) (c.slot j) P ≤ (c.fiber i * c.fiber j).full := by
  simpa only [W.η.ob_mulT] using (c.algebra i j).diag_le P

theorem diag_swap {i j} (h : i ≠ j) (P) :
    diag (c.slot i) (c.slot j) P = diag (c.slot j) (c.slot i) P.rev := by
  rw [← (c.algebra i j).swap, (c.aparte h).swap, Ob.map_id]
  exact (inf_eq_left.mpr (c.diag_le i j P)).symm

variable [Finite ι]

theorem edge_le {i j} (h : i ≠ j) (P) : c.edge i j P ≤ c.full := by
  rw [edge, c.full_peel_pair h]
  exact mul_le_mul' (by simpa only [full_mul] using c.diag_le i j P) le_rfl

theorem edge_zero {i j} (h : i ≠ j) : c.edge i j 0 = c.full := by
  rw [edge, (c.algebra i j).diag_zero, c.full_peel_pair h, W.η.ob_mulT, full_mul]

theorem edge_swap {i j} (h : i ≠ j) (P) : c.edge i j P = c.edge j i P.rev := by
  rw [edge, c.diag_swap h, edge, full, c.obj_two_symm]; rfl

theorem edge_flip (E : Edges ι (Profile G)) {i j} (h : i ≠ j) :
    c.edge i j (E i j) = c.edge j i (E j i) := by
  rw [c.edge_swap h, ← E.flip i j]; rfl

end

variable [Finite ι] [Finite J] [Finite K]

theorem edge_split (d : Divides f g) (i j P) :
    c.edge (f i) (f j) P = (c.pull f).edge i j P * (c.pull g).full := by
  rw [edge, full, c.obj_two_split d, W.η.ob_mulT, full_mul, ← mul_assoc]; rfl

theorem edge_peel {i} (d : Removes i f) (j P) :
    c.edge i (f j) P =
      diag (c.slot i) ((c.pull f).slot j) P * ((c.pull f).erase j).full := by
  rw [edge, c.full_two_rest d, slot_pull]

variable [W.Metric] {X : W.G.Cut}

theorem edge_antitone (i j) : Antitone (c.edge i j) :=
  fun _ _ h => mul_le_mul' ((c.slot i).diag_antitone (c.slot j) h) le_rfl

theorem le_sec {E} : X ≤ c.sec E ↔ X ≤ c.full ∧
    ∀ i j, i ≠ j → X ≤ c.edge i j (E i j) := by
  rw [sec, le_meets_iff]
  exact and_congr_right fun _ => ⟨fun h i j e => h ⟨⟨i,j⟩,e⟩, fun h ij => h _ _ ij.2⟩

theorem sec_le (E) : c.sec E ≤ c.full :=
  (c.le_sec.mp le_rfl).1

theorem sec_le_edge (E) {i j} (h : i ≠ j) : c.sec E ≤ c.edge i j (E i j) :=
  (c.le_sec.mp le_rfl).2 i j h

theorem sec_anti {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) :
    c.sec F ≤ c.sec E :=
  c.le_sec.mpr ⟨c.sec_le _,fun i j ij => (c.sec_le_edge _ ij).trans
    (c.edge_antitone i j (h _ _))⟩

theorem sec_single [Subsingleton ι] (E) : c.sec E = c.full :=
  le_antisymm (c.sec_le _) <| c.le_sec.mpr
    ⟨le_rfl,fun i j ij => (ij (Subsingleton.elim i j)).elim⟩

variable [L.Ready]

@[simp] theorem sec_zero : c.sec 0 = c.full :=
  le_antisymm (c.sec_le _) <| c.le_sec.mpr ⟨le_rfl,fun _ _ ij => (c.edge_zero ij).ge⟩

/-- Internal edges in a subblock cut out that block's section as cylinder. -/
theorem le_sec_block (d : Divides f g) (E : Edges ι (Profile G)) :
    X ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).full ↔ X ≤ c.full ∧
    ∀ i j, i ≠ j → X ≤ c.edge (f i) (f j) (E (f i) (f j)) := by
  rw [sec, meets_mul_cut (X := (c.pull f).baseOb) (Y := (c.pull g).baseOb)
      (by exact le_rfl) (fun ij => (c.pull f).edge_le ij.2 _) (by exact le_rfl),
    ← c.full_split d, le_meets_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j ij
    rw [c.edge_split d]
    exact h ⟨⟨i,j⟩,ij⟩
  · rintro h ⟨⟨i,j⟩,ij⟩
    specialize h i j ij
    rw [c.edge_split d] at h
    exact h

theorem sec_le_block (d : Divides f g) (E) :
    c.sec E ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).full :=
  (c.le_sec_block d E).mpr ⟨c.sec_le _, fun _ _ h => c.sec_le_edge E (f.injective.ne h)⟩

theorem sec_le_split (d : Divides f g) (E) :
    c.sec E ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) := by
  rw [← exchange ((c.pull f).sec_le _) ((c.pull g).sec_le _)]
  refine le_inf (c.sec_le_block d E) ?_
  have comm := (c.aparte_pull d.disj).commute_cut le_rfl ((c.pull g).sec_le (E.submatrix g))
  rw [comm.eq]
  exact c.sec_le_block d.symm E

/-- Split estimate plus the remaining incidence constraints. -/
theorem le_sec_split (d : Divides f g) (E) : X ≤ c.sec E ↔
    X ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) ∧
    ∀ i j, X ≤ c.edge (f i) (g j) (E (f i) (g j)) := by
  refine ⟨fun h => ⟨h.trans (c.sec_le_split d E), fun i j =>
    h.trans (c.sec_le_edge _ (d.disj i j))⟩,?_⟩
  rintro ⟨hm,h⟩
  have hf := (c.le_sec_block d E).mp (hm.trans (mul_le_mul' le_rfl ((c.pull g).sec_le _)))
  rw [((c.aparte_pull d.disj).commute_cut ((c.pull f).sec_le _) ((c.pull g).sec_le _)).eq] at hm
  have hg := (c.le_sec_block d.symm E).mp (hm.trans (mul_le_mul' le_rfl ((c.pull f).sec_le _)))
  refine c.le_sec.mpr ⟨hf.1, fun i j ij => ?_⟩
  rcases d.cover i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases d.cover j with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact hf.2 i j (ne_of_apply_ne _ ij)
  · exact h i j
  · rw [c.edge_flip E ij]; exact h j i
  · exact hg.2 i j (ne_of_apply_ne _ ij)

theorem sec_split (d : Divides f g) {E : Edges ι (Profile G)}
    (h : ∀ i j, E (f i) (g j) = 0) :
    c.sec E = (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) := by
  refine le_antisymm (c.sec_le_split d E) <| (c.le_sec_split d E).mpr ⟨le_rfl,fun i j => ?_⟩
  rw [h, c.edge_zero (d.disj i j), c.full_split d]
  exact mul_le_mul' ((c.pull f).sec_le _) ((c.pull g).sec_le _)

theorem sec_reindex (h : Function.Surjective f) (E) :
    c.sec E = (c.pull f).sec (E.submatrix f) := by
  have : IsEmpty {i // i ∉ Set.range f} := ⟨fun i => i.2 (h i)⟩
  rw [c.sec_split (dividesCompl f) (fun _ i => isEmptyElim i), sec_single (c := c.pull (.subtype _)),
    full_empty, mul_one]

theorem le_sec_peel {i} (d : Removes i f) (E) : X ≤ c.sec E ↔
    X ≤ (c.fiber i).full * (c.pull f).sec (E.submatrix f) ∧
    ∀ j, X ≤ c.edge i (f j) (E i (f j)) := by
  rw [c.le_sec_split d.divides.symm, (c.pull (spot i)).sec_single, (c.pull (spot i)).full_single ()]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem sec_le_peel {i} (d : Removes i f) (E) :
    c.sec E ≤ (c.fiber i).full * (c.pull f).sec (E.submatrix f) :=
  ((c.le_sec_peel d E).mp le_rfl).1

theorem tendsto_sec {E : ℕ → Edges ι (Profile G)} {F : Edges ι (Profile G)}
    (h : ∀ n i j, (E n i j).Lsc) (hm : ∀ i j, Monotone (fun n => E n i j))
    (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z))) :
    Tendsto (fun n => c.sec (E n)) atTop (𝓝 (c.sec F)) := by
  refine _tendsto_meets tendsto_const_nhds ?_
  rintro ⟨⟨i,j⟩,_⟩
  exact ((c.algebra i j).tendsto (fun n => h n _ _) (hm i j) (hl i j)).mul tendsto_const_nhds

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw



/- C09/Cloth/Slots -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}



/-- Admissible family of kernels. -/
class Mode (L : Weaver W G) (b : Bool) : Prop where
  shaded : b = true → L.Shaded

instance : L.Mode false where
  shaded h := by cases h

instance (priority := low) [L.Shaded] (b : Bool) : L.Mode b where
  shaded _ := inferInstance

theorem batch_mono {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
    [Finite ι] {u v : ι → M} (h : ∀ i, u i ≤ v i) : batch u ≤ batch v :=
  Finset.ten_le_ten (fun i _ => h i)

namespace Cloth
variable [Finite ι] (c : L.Cloth ι)

def cyl (i : ι) (U : W.G.Cut) : W.G.Cut :=
  U * (c.erase i).full

theorem cyl_peel [Finite J] {i} (d : Removes i f) (U) :
    c.cyl i U = U * (c.pull f).full := by
  rw [cyl, c.full_rest d]

theorem cyl_mono (i) : Monotone (c.cyl i) :=
  fun _ _ h => mul_le_mul' h le_rfl

theorem cyl_full (i) : c.cyl i (c.fiber i).full = c.full :=
  (c.full_peel (removesSubtype i)).symm

section Cylinders
variable {u v : ι → W.G.Cut} {X : W.G.Cut}

theorem cyl_le {i U} (h : U ≤ (c.fiber i).full) : c.cyl i U ≤ c.full :=
  (c.cyl_mono i h).trans_eq (c.cyl_full i)

theorem cyl_inf {i U V} (h : U ≤ (c.fiber i).full) (hv : V ≤ (c.fiber i).full) :
    c.cyl i (U ⊓ V) = c.cyl i U ⊓ c.cyl i V :=
  inf_mul_cut h hv (le_refl (c.erase i).baseOb.full)

theorem batch_le_cyl (h : ∀ i, u i ≤ (c.fiber i).full) (i) :
    batch u ≤ c.cyl i (u i) := by
  rw [batch_peel (c.pairwise_cut h) (removesSubtype i)]
  exact mul_le_mul' le_rfl ((c.erase i).batch_le (fun j => h j))

theorem le_batch (h : ∀ i, u i ≤ (c.fiber i).full) :
    X ≤ batch u ↔ X ≤ c.full ∧ ∀ i, X ≤ c.cyl i (u i) := by
  refine ⟨fun a => ⟨a.trans (c.batch_le h), fun i => a.trans (c.batch_le_cyl h i)⟩,?_⟩
  rintro ⟨hall,hX⟩
  let t (s : Finset ι) (i : ι) := if i ∈ s then u i else (c.fiber i).full
  have ht (s i) : t s i ≤ (c.fiber i).full := by unfold t; split; exact h i; exact le_rfl
  have claim (s : Finset ι) : X ≤ batch (t s) := by
    induction s using Finset.induction with
    | empty => simpa [t, c.full_batch] using hall
    | @insert i s hi ih =>
      let r := Function.Embedding.subtype (· ≠ i)
      have eq : t (insert i s) ∘ r = t s ∘ r := by
        funext j
        simp [t,r,j.2]
      have hi₁ : t (insert i s) i = u i := by simp [t]
      have hi₂ : t s i = (c.fiber i).full := by simp [t,hi]
      have hub : batch (t s ∘ r) ≤ (c.erase i).full :=
        (c.erase i).batch_le fun j => ht s j
      rw [batch_peel (c.pairwise_cut (ht _)) (removesSubtype i), eq, hi₁, ← exchange (h i) hub]
      rw [batch_peel (c.pairwise_cut (ht _)) (removesSubtype i), hi₂] at ih
      exact le_inf (hX i) ih
  simpa [t] using claim (indices ι)

theorem batch_inf (h : ∀ i, u i ≤ (c.fiber i).full) (hv : ∀ i, v i ≤ (c.fiber i).full) :
    batch (fun i => u i ⊓ v i) = batch u ⊓ batch v := by
  refine le_antisymm (le_inf (batch_mono fun _ => inf_le_left)
    (batch_mono fun _ => inf_le_right)) <|
    (c.le_batch fun i => inf_le_left.trans (h i)).mpr
      ⟨inf_le_left.trans (c.batch_le h), fun i => ?_⟩
  rw [c.cyl_inf (h i) (hv i)]
  exact inf_le_inf (c.batch_le_cyl h i) (c.batch_le_cyl hv i)

end Cylinders

theorem obj_two_diag (i) : (c.erase₂ i i).obj = (c.erase i).obj := by
  apply batch_range (f := .subtype _) (g := .subtype _) c.pairwise_obj
  ext
  simp

theorem cyl_split [Finite J] [Finite K] (d : Divides f g) (i U) :
    c.cyl (f i) U = (c.pull f).cyl i U * (c.pull g).full := by
  rw [cyl, full, ← c.obj_two_diag, c.obj_two_split d, (c.pull f).obj_two_diag,
    W.η.ob_mulT, full_mul, ← mul_assoc]; rfl

omit [Finite ι] in
/-- Ordinary kernels or second-generation shades. -/
def needle (b : Bool) (i : ι) : Profile G → W.G.Cut :=
  bif b then (c.shade i).ker else (c.slot i).ker

def kAt (b : Bool) (i : ι) (P : Profile G) : W.G.Cut := c.cyl i (c.needle b i P)
def kAll (b : Bool) (F : ι → Profile G) : W.G.Cut := batch fun i => c.needle b i (F i)

omit [Finite ι] in
theorem needle_slot (i) : c.needle false i = (c.slot i).ker := rfl
omit [Finite ι] in
theorem needle_shade (i) : c.needle true i = (c.shade i).ker := rfl
omit [Finite ι] in
@[simp] theorem needle_pull (b : Bool) (f : J ↪ ι) (i) :
    (c.pull f).needle b i = c.needle b (f i) := rfl

theorem kAll_false : c.kAll false = c.kernels := rfl
theorem kAll_true : c.kAll true = c.shades := rfl

theorem kAt_peel [Finite J] (b : Bool) {i} (d : Removes i f) (P) :
    c.kAt b i P = c.needle b i P * (c.pull f).full := c.cyl_peel d _

theorem kAt_split [Finite J] [Finite K] (b : Bool) (d : Divides f g) (i P) :
    c.kAt b (f i) P = (c.pull f).kAt b i P * (c.pull g).full :=
  c.cyl_split d i _

omit [Finite ι] in
def needleTape (b : Bool) (i : ι) : Kernel W G :=
  { c.slot i with ker := c.needle b i }

variable [L.Ready] (b : Bool) [L.Mode b]

section
omit [Finite ι]

theorem basic_needle (i) : (c.needleTape b i).Basic := by
  cases b with
  | false => exact c.basic i
  | true =>
    have : L.Shaded := Mode.shaded (b := true) rfl
    exact Shaded.basic_shade ..

theorem needle_le (i P) : c.needle b i P ≤ (c.fiber i).full :=
  (c.basic_needle b i).ker_le _

theorem needle_zero (i) : c.needle b i 0 = (c.fiber i).full :=
  (c.basic_needle b i).ker_zero

theorem needle_sup (i P Q) : c.needle b i (P ⊔ Q) = c.needle b i P ⊓ c.needle b i Q :=
  (c.basic_needle b i).ker_sup ..

theorem needle_anti (i) : Antitone (c.needle b i) := (c.basic_needle b i).ker_anti
theorem continuous_needle (i) : Continuous (c.needle b i) :=
  (c.basic_needle b i).continuous_ker

end

theorem kAt_le (i P) : c.kAt b i P ≤ c.full := c.cyl_le (c.needle_le b i P)

theorem kAt_zero (i) : c.kAt b i 0 = c.full := by rw [kAt, c.needle_zero, c.cyl_full]

theorem kAt_anti (i) : Antitone (c.kAt b i) :=
  fun _ _ h => c.cyl_mono i (c.needle_anti b i h)

theorem kAt_sup (i P Q) : c.kAt b i (P ⊔ Q) = c.kAt b i P ⊓ c.kAt b i Q := by
  unfold kAt
  rw [c.needle_sup, c.cyl_inf (c.needle_le ..) (c.needle_le ..)]

theorem continuous_kAt (i) : Continuous (c.kAt b i) :=
  (c.continuous_needle b i).mul continuous_const

theorem kAll_le (F) : c.kAll b F ≤ c.full :=
  c.batch_le fun _ => c.needle_le ..

theorem kAll_zero : c.kAll b 0 = c.full := by simp [kAll, c.full_batch, c.needle_zero]

theorem kAll_anti : Antitone (c.kAll b) :=
  fun _ _ h => batch_mono fun i => c.needle_anti b i (h i)

theorem kAll_sup (F H) : c.kAll b (F ⊔ H) = c.kAll b F ⊓ c.kAll b H := by
  unfold kAll
  rw [← c.batch_inf (fun _ => c.needle_le ..) (fun _ => c.needle_le ..)]
  exact congrArg _ (funext fun _ => c.needle_sup ..)

theorem kAll_le_kAt (F i) : c.kAll b F ≤ c.kAt b i (F i) :=
  c.batch_le_cyl (fun _ => c.needle_le ..) i

theorem le_kAll {F X} : X ≤ c.kAll b F ↔ X ≤ c.full ∧ ∀ i, X ≤ c.kAt b i (F i) :=
  c.le_batch fun _ => c.needle_le ..

theorem kAll_meets [W.Metric] (F) :
    c.kAll b F = meets c.full (fun i => c.kAt b i (F i)) :=
  eq_of_forall_le_iff fun _ => (c.le_kAll b).trans le_meets_iff.symm

theorem continuous_kAll [W.Metric] : Continuous (c.kAll b) := by
  rw [show c.kAll b = _ from funext (c.kAll_meets b)]
  exact continuous_const.meets fun i => (c.continuous_kAt b i).comp (continuous_apply i)

theorem kAll_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.kAll b F = (c.pull f).kAll b (F ∘ f) :=
  batch_reindex (c.pairwise_cut (fun _ => c.needle_le ..)) h

theorem kAll_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.kAll b F = (c.pull f).kAll b (F ∘ f) * (c.pull g).kAll b (F ∘ g) :=
  batch_split (c.pairwise_cut (fun _ => c.needle_le ..)) d

theorem kAll_peel [Finite J] {i} (d : Removes i f) (F) :
    c.kAll b F = c.needle b i (F i) * (c.pull f).kAll b (F ∘ f) :=
  batch_peel (c.pairwise_cut (fun _ => c.needle_le ..)) d

theorem kAll_atOne (i P) : c.kAll b (atOne i P) = c.kAt b i P := by
  apply le_antisymm
  · simpa only [atOne_self] using c.kAll_le_kAt b (atOne i P) i
  · refine (c.le_kAll b).mpr ⟨c.kAt_le .., fun j => ?_⟩
    by_cases e : j = i
    · rw [e, atOne_self]
    rw [atOne_other e, c.kAt_zero]
    exact c.kAt_le ..

theorem le_kAt_finset_sup {α : Type*} (i) (s : Finset α) (P : α → Profile G)
    {X} (hx : X ≤ c.full) :
    X ≤ c.kAt b i (s.sup P) ↔ ∀ j ∈ s, X ≤ c.kAt b i (P j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change X ≤ c.kAt b i 0 ↔ _
    simp [c.kAt_zero, hx]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, c.kAt_sup, le_inf_iff, ih, Finset.forall_mem_insert]

theorem le_kAll_finset_sup {α : Type*} (s : Finset α) (P : α → ι → Profile G)
    {X} (hx : X ≤ c.full) :
    X ≤ c.kAll b (s.sup P) ↔ ∀ j ∈ s, X ≤ c.kAll b (P j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change X ≤ c.kAll b 0 ↔ _
    simp [c.kAll_zero, hx]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, c.kAll_sup, le_inf_iff, ih, Finset.forall_mem_insert]

theorem kernels_le (F) : c.kernels F ≤ c.full := c.kAll_le false F

@[simp] theorem kernels_zero : c.kernels 0 = c.full := c.kAll_zero false

theorem kernels_anti : Antitone c.kernels := c.kAll_anti false

theorem kernels_sup (F H) : c.kernels (F ⊔ H) = c.kernels F ⊓ c.kernels H :=
  c.kAll_sup false F H

theorem kernels_atOne (i P) : c.kernels (atOne i P) = c.kAt false i P :=
  c.kAll_atOne false i P

theorem continuous_kernels [W.Metric] : Continuous c.kernels := c.continuous_kAll false

theorem kernels_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.kernels F = (c.pull f).kernels (F ∘ f) := c.kAll_reindex false h F

theorem kernels_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.kernels F = (c.pull f).kernels (F ∘ f) * (c.pull g).kernels (F ∘ g) :=
  c.kAll_split false d F

theorem kernels_peel [Finite J] {i} (d : Removes i f) (F) :
    c.kernels F = (c.slot i).ker (F i) * (c.pull f).kernels (F ∘ f) :=
  c.kAll_peel false d F

variable [L.Shaded]

theorem shades_le (F) : c.shades F ≤ c.full := c.kAll_le true F

@[simp] theorem shades_zero : c.shades 0 = c.full := c.kAll_zero true

theorem shades_anti : Antitone c.shades := c.kAll_anti true

theorem shades_sup (F H) : c.shades (F ⊔ H) = c.shades F ⊓ c.shades H :=
  c.kAll_sup true F H

theorem shades_atOne (i P) : c.shades (atOne i P) = c.kAt true i P :=
  c.kAll_atOne true i P

theorem continuous_shades [W.Metric] : Continuous c.shades := c.continuous_kAll true

theorem shades_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.shades F = (c.pull f).shades (F ∘ f) := c.kAll_reindex true h F

theorem shades_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.shades F = (c.pull f).shades (F ∘ f) * (c.pull g).shades (F ∘ g) :=
  c.kAll_split true d F

theorem shades_peel [Finite J] {i} (d : Removes i f) (F) :
    c.shades F = (c.shade i).ker (F i) * (c.pull f).shades (F ∘ f) :=
  c.kAll_peel true d F

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Cloth/Net -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable [Finite ι] [Finite J] [W.Metric]
variable {T : Kernel W G} {M U X : W.G.Cut}

theorem le_net_diag (hu : U ≤ (W.η.ob T.obj).full) (hm : M ≤ c.full)
    {P} : X ≤ (c.net M).diag T U P ↔ X ≤ U * M ∧
      ∀ i, X ≤ diag T (c.slot i) (P i) * (c.erase i).full := by
  rw [(c.net M).le_diag_iff]
  refine and_congr_right fun h => forall_congr' fun i => ?_
  change X ≤ ((W.η.ob T.obj).id * c.baseOb.id).comap _ ↔ _
  rw [← Ob.id_mul, Ob.comap_id, le_inf_iff]
  exact and_iff_left_of_imp (fun _ => h.trans (mul_le_full hu hm))

theorem le_incident {P} : X ≤ c.incident T P ↔
    X ≤ (W.η.ob T.obj).full * c.full ∧
      ∀ i, X ≤ diag T (c.slot i) (P i) * (c.erase i).full :=
  c.le_net_diag le_rfl le_rfl

theorem incident_le (T P) : c.incident T P ≤ (W.η.ob T.obj).full * c.full :=
  (c.le_incident.mp le_rfl).1

theorem incident_le_slot (T P i) :
    c.incident T P ≤ diag T (c.slot i) (P i) * (c.erase i).full :=
  (c.le_incident.mp le_rfl).2 i

theorem incident_meets (T P) :
    c.incident T P = meets ((W.η.ob T.obj).full * c.full)
      (fun i => diag T (c.slot i) (P i) * (c.erase i).full) :=
  eq_of_forall_le_iff fun _ => c.le_incident.trans le_meets_iff.symm

theorem incident_anti (T) : Antitone (c.incident T) := by
  intro P Q h
  refine c.le_incident.mpr ⟨c.incident_le ..,fun i => (c.incident_le_slot T Q i).trans ?_⟩
  exact mul_le_mul' (T.diag_antitone _ (h i)) le_rfl

theorem net_diag (hu : U ≤ (W.η.ob T.obj).full) (hm : M ≤ c.full) (P) :
    (c.net M).diag T U P = c.incident T P ⊓ U * M := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [c.le_net_diag hu hm, le_inf_iff, c.le_incident]
  exact ⟨fun ⟨h,p⟩ => ⟨⟨h.trans (mul_le_mul' hu hm),p⟩,h⟩,fun ⟨⟨_,p⟩,h⟩ => ⟨h,p⟩⟩

variable [L.Ready]

theorem net_kernel (hm : M ≤ c.full) (P z) :
    (c.net M).kernel P z = M ⊓ c.kernels (fun i => (P i).rt z) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [(c.net M).le_kernel_iff, le_inf_iff, ← c.kAll_false, c.le_kAll]
  refine and_congr_right (fun h => ?_)
  rw [and_iff_right (h.trans hm)]
  refine forall_congr' fun i => ?_
  change X ≤ c.baseOb.id.comap (c.kAt false i ((P i).rt z)) ↔ _
  rw [Ob.comap_id, le_inf_iff]
  exact and_iff_left (h.trans hm)

theorem sec_peel {i} (d : Removes i f) (E) :
    c.sec E = ((c.pull f).net ((c.pull f).sec (E.submatrix f))).diag
      (c.slot i) (c.fiber i).full (fun j => E i (f j)) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [c.le_sec_peel d, (c.pull f).le_net_diag le_rfl ((c.pull f).sec_le _)]
  simp_rw [c.edge_peel d]

theorem sec_peel_incident {i} (d : Removes i f) (E) :
    c.sec E = (c.pull f).incident (c.slot i) (fun j => E i (f j)) ⊓
      (c.fiber i).full * (c.pull f).sec (E.submatrix f) :=
  (c.sec_peel d E).trans ((c.pull f).net_diag le_rfl ((c.pull f).sec_le _) _)

theorem sec_le_incident {i} (d : Removes i f) (E) :
    c.sec E ≤ (c.pull f).incident (c.slot i) (fun j => E i (f j)) :=
  (c.sec_peel_incident d E).le.trans inf_le_left

theorem sec_inf_peel {i} (d : Removes i f) (E)
    (hu : U ≤ (c.fiber i).full) (hm : M ≤ (c.pull f).full) :
    c.sec E ⊓ U * M = ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ M)).diag
      (c.slot i) U (fun j => E i (f j)) := by
  rw [c.sec_peel_incident d, (c.pull f).net_diag hu (inf_le_right.trans hm),
    inf_assoc, mul_inf_mul_cut le_rfl hu ((c.pull f).sec_le _) hm, inf_eq_right.mpr hu]

theorem sec_kAll_peel {i} (d : Removes i f) (b : Bool) [L.Mode b] (E F) :
    c.sec E ⊓ c.kAll b F =
      ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kAll b (F ∘ f))).diag
        (c.slot i) (c.needle b i (F i)) (fun j => E i (f j)) := by
  rw [c.kAll_peel b d, c.sec_inf_peel d E (c.needle_le ..) ((c.pull f).kAll_le ..)]

theorem sec_kernels_peel {i} (d : Removes i f) (E F) :
    c.sec E ⊓ c.kernels F =
      ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kernels (F ∘ f))).diag
        (c.slot i) ((c.slot i).ker (F i)) (fun j => E i (f j)) :=
  c.sec_kAll_peel d false E F

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Cloth/Clear -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable {a : ℕ} {S : Sky G a} {R : Rotor W G}

theorem normal (h : L.Normal R) (i) : (c.slot i).Normal R := h.normal ..

theorem reg_slot (h : L.Link R S) (i) {P} (hp : S.regular P) :
    W.Reg (c.slot i).obj ((c.slot i).ker P) :=
  h.reg _ _ hp

theorem clear_shade [L.Shaded] (i P) :
    W.Clear (c.slot i).obj ((c.shade i).ker P) :=
  Shaded.clear_shade ..

theorem reg_needle (h : L.Link R S) (b : Bool) (i) {P} (hp : b = false → S.regular P) :
    W.Reg (c.slot i).obj (c.needle b i P) := by
  cases b
  · exact c.reg_slot h i (hp rfl)
  have := h.shaded
  exact (c.clear_shade i P).reg

section
variable [L.Ready]

theorem r_slot (i) : W.r (c.slot i).obj = max (c.width i) 0 := by
  rw [(c.basic i).rank, c.slot_width, c.slot_ρ, one_mul]

theorem len_needle (b : Bool) [L.Mode b] (i P) :
    len (c.needle b i P) = max (c.width i - P.mass) 0 := by
  rw [show len (c.needle b i P) = 1 * max (max (c.width i) 0 - P.mass) 0
    from (c.basic_needle b i).len_ker P, one_mul, ← max_sub_sub_right,
    max_assoc, max_eq_right (sub_nonpos.mpr P.mass_nonneg)]

theorem len_slot_ker (i P) :
    len ((c.slot i).ker P) = max (c.width i - P.mass) 0 := c.len_needle false i P

theorem neutral_slot (i) : W.Neutral (c.slot i).obj := (c.basic i).neutral

theorem clear_diag (i j P) :
    W.Clear ((c.slot i).obj * (c.slot j).obj) (diag (c.slot i) (c.slot j) P) :=
  Ready.clear_diag ..

theorem r_obj [Finite ι] : W.r c.obj = ∏ i ∈ indices ι, max (c.width i) 0 := by
  rw [obj, batch, Finset.map_ten' _ W.r_one W.r_mul, Finset.ten_eq_prod]
  simp_rw [c.r_slot]

theorem r_obj_univ [Fintype ι] : W.r c.obj = ∏ i, max (c.width i) 0 := by
  rw [c.r_obj, indices_univ]

end

variable [Finite ι]

theorem len_full : len c.full = W.r c.obj := rfl

theorem reg_batch {u} (h : ∀ i, W.Reg (c.slot i).obj (u i)) :
    W.Reg c.obj (batch u) :=
  Coh.reg_ten fun i _ => h i

theorem reg_kernels_of {F} (h : ∀ i, W.Reg (c.slot i).obj ((c.slot i).ker (F i))) :
    W.Reg c.obj (c.kernels F) :=
  c.reg_batch h

theorem reg_kernels (h : L.Link R S) {F} (hF : ∀ i, S.regular (F i)) :
    W.Reg c.obj (c.kernels F) :=
  c.reg_batch fun i => c.reg_slot h i (hF i)

theorem reg_kAll (h : L.Link R S) (b : Bool) {F} (hF : b = false → ∀ i, S.regular (F i)) :
    W.Reg c.obj (c.kAll b F) :=
  c.reg_batch fun i => c.reg_needle h b i (fun e => hF e i)

variable [W.Metric] [W.TensorCompat]

theorem clear_batch {u} (h : ∀ i, W.Clear (c.slot i).obj (u i)) :
    W.Clear c.obj (batch u) :=
  Coh.clear_ten fun i _ => h i

theorem clear_shades [L.Shaded] (F) : W.Clear c.obj (c.shades F) :=
  c.clear_batch fun i => c.clear_shade i (F i)

section
variable [L.Ready]

theorem neutral : W.Neutral c.obj := Coh.neutral_ten fun i _ => c.neutral_slot i

theorem bundle : W.Bundle c.obj := c.neutral.bundle

theorem clear_full : W.Clear c.obj c.full := c.neutral.clear_full

theorem reg_cyl {i U} (h : W.Reg (c.slot i).obj U) : W.Reg c.obj (c.cyl i U) := by
  rw [c.obj_peel (removesSubtype i)]
  exact h.mul (c.erase i).clear_full.reg

theorem clear_cyl {i U} (h : W.Clear (c.slot i).obj U) : W.Clear c.obj (c.cyl i U) := by
  rw [c.obj_peel (removesSubtype i)]
  exact h.mul (c.erase i).clear_full

theorem clear_kAt [L.Shaded] (i P) : W.Clear c.obj (c.kAt true i P) :=
  c.clear_cyl (c.clear_shade i P)

theorem clear_edge {i j} (h : i ≠ j) (P) : W.Clear c.obj (c.edge i j P) := by
  rw [c.obj_peel_pair h]
  exact (c.clear_diag i j P).mul (c.erase₂ i j).clear_full

theorem clear_sec (E) : W.Clear c.obj (c.sec E) :=
  c.clear_full.meets fun ij => c.clear_edge ij.2 _

theorem reg_sec (E) : W.Reg c.obj (c.sec E) := (c.clear_sec E).reg

theorem clear_incident_of {T : Kernel W G} (P)
    (hT : W.Neutral T.obj)
    (h : ∀ i, W.Clear (T.obj * (c.slot i).obj) (diag T (c.slot i) (P i))) :
    W.Clear (T.obj * c.obj) (c.incident T P) := by
  rw [incident_meets]
  refine (hT.clear_full.mul c.clear_full).meets fun i => ?_
  rw [c.obj_peel (removesSubtype i), ← mul_assoc]
  exact (h i).mul (c.erase i).clear_full

theorem clear_incident (r w P) :
    W.Clear ((L.tape r w).obj * c.obj) (c.incident (L.tape r w) P) :=
  c.clear_incident_of P (Ready.basic r w).neutral fun _ => Ready.clear_diag ..

variable {M : W.G.Cut}

theorem neutral_net_side (M i) : W.Neutral ((c.net M).side i) :=
  (c.erase i).neutral

theorem basic_net (hm : W.Reg c.obj M) : (c.net M).Basic where
  mask := hm
  tape i := c.basic i
  side i := (c.erase i).bundle
  arrow i := by
    change W.Integral c.obj ((c.slot i).obj * (c.erase i).obj) c.baseOb.id
    have e : c.obj = (c.slot i).obj * (c.erase i).obj :=
      c.obj_peel (removesSubtype i)
    rw [← e]
    exact W.integral_id c.bundle

theorem clear_net (hm : W.Clear c.obj M) : (c.net M).Clear where
  mask := hm
  side i := c.neutral_net_side M i

theorem input_net (h : L.Normal R) (hm : W.Reg c.obj M) : (c.net M).Input R where
  toBasic := c.basic_net hm
  input i := (c.normal h i).toInput

end

theorem reg_kAt (h : L.Link R S) (b : Bool) (i) {P} (hp : b = false → S.regular P) :
    W.Reg c.obj (c.kAt b i P) := by
  have := h.ready
  exact c.reg_cyl (c.reg_needle h b i hp)

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

namespace Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.RadcomMegaC07C08 (StarTheory StarSpec cohCapAt)
variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    {R : Rotor W G} [R.Law] [HasTapes R] {T : Kernel W G}

theorem star_spec (h : T.Normal R) : StarSpec.{0} T R := by
  have := starTheory
  exact StarTheory.spec ⟨h.toInput,h.unit⟩

theorem cap_one (W : Coh) (A X w) :
    cohCapAt W 1 A X w = W.cap A X w := Coh.capAt_one W A X w
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Cloth/Rectangle -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable [Finite ι]

theorem cross_cyl_slot (X : W.G.Ob) (U) (i V) :
    X.cross c.baseOb U (c.cyl i V) =
      X.cross (c.fiber i) U V * (c.erase i).full := by
  unfold Ob.cross
  rw [c.base_peel (removesSubtype i), full_mul, sup_mul_cut, mul_assoc, mul_assoc]; rfl

variable [Finite J] [W.Metric] [L.Ready]

/-- Transfer pair-by-pair to a single cross with the opposite block.
Allows retaining an additional opposite condition M. -/
theorem le_cross_all (b : Bool) [L.Mode b] {X : W.G.Ob} {U} (hu : U ≤ X.full)
    {M} (hm : M ≤ c.full) {H} {Y} (hy : Y ≤ X.full * M)
    (h : ∀ i, Y ≤ X.cross (c.fiber i) U (c.needle b i (H i)) * (c.erase i).full) :
    Y ≤ X.cross c.baseOb U (M ⊓ c.kAll b H) := by
  rw [cross_inf_right hu hm (c.kAll_le ..), kAll_meets,
    cross_meets_right hu (show c.full ≤ c.baseOb.full from le_rfl) (fun i => c.kAt_le b i (H i))]
  refine le_inf (hy.trans le_sup_right) (le_meets_iff.2 ⟨?_,?_⟩)
  · exact (hy.trans <| mul_le_mul' le_rfl hm).trans le_sup_right
  intro i
  rw [kAt, c.cross_cyl_slot]
  exact h i

variable {i : ι} {E : Edges ι (Profile G)}

omit [Finite ι] [L.Ready] in
theorem diag_rect (b : Bool) [L.Mode b] (i j) {P F H} (h : Profile.Rect P F H) :
    (c.slot i).diag (c.slot j) P ≤
      (c.fiber i).cross (c.fiber j) (c.needle b i F) (c.needle b j H) := by
  cases b with
  | false => exact C08RectAux.diag_le_rect (T := c.slot i) (S := c.slot j) h
  | true =>
    have : L.Shaded := Mode.shaded (b := true) rfl
    exact (Shaded.diag_shade ..).ge.trans (C08RectAux.diag_le_rect (T := c.shade i) (S := c.shade j) h)

theorem sec_rect_aux (d : Removes i f) (b : Bool) [L.Mode b]
    {F H} (h : ∀ j, (E i (f j)).Rect F (H j))
    {Y M} (hy : Y ≤ c.sec E) (hm : M ≤ (c.pull f).full)
    (hy' : Y ≤ (c.fiber i).full * M) :
    Y ≤ (c.fiber i).cross (c.pull f).baseOb (c.needle b i F)
      (M ⊓ (c.pull f).kAll b H) := by
  apply (c.pull f).le_cross_all b (c.needle_le ..) hm hy'
  intro j
  refine (hy.trans (c.sec_le_edge E (d.ne j).symm)).trans ?_
  rw [c.edge_peel d]
  exact mul_le_mul' (c.diag_rect b i (f j) (h j)) le_rfl

/-- Rectangle containment for either generation of slots. -/
theorem sec_rect (d : Removes i f) (b : Bool) [L.Mode b]
    {F H} (h : ∀ j, (E i (f j)).Rect F (H j)) :
    c.sec E ≤ (c.fiber i).cross (c.pull f).baseOb (c.needle b i F)
      ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kAll b H) :=
  c.sec_rect_aux d b h le_rfl ((c.pull f).sec_le _) (c.sec_le_peel d E)

/-- When already in slots, use the stronger rectangle property on
ordinary slots to put the increments on top of existing profiles. -/
theorem sec_increment {R : Rotor W G} (spec : Conjectures.Bsd.RadcomMegaC07C08.RectangleSpec R) (hN : L.Normal R)
    (d : Removes i f) {F H} (h : ∀ j, (E i (f j)).Rect F (H j)) (P Q)
    {Y} (hy : Y ≤ c.sec E)
    (hy' : Y ≤ (c.slot i).ker P * (c.pull f).kernels Q) :
    Y ≤ (c.fiber i).cross (c.pull f).baseOb ((c.slot i).ker (P + F))
      ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kernels (Q + H)) := by
  apply (c.pull f).le_cross_all false ((c.basic i).ker_le _) ((c.pull f).sec_le _)
    (hy.trans (c.sec_le_peel d E))
  intro j
  have sub : Y ≤ ((c.slot i).diag (c.slot (f j)) (E i (f j)) ⊓
      ((c.slot i).ker P * (c.slot (f j)).ker (Q j))) * ((c.pull f).erase j).full := by
    rw [inf_mul_cut (c.diag_le ..)
      (mul_le_full ((c.basic i).ker_le _) ((c.basic (f j)).ker_le _))
      (show ((c.pull f).erase j).full ≤ ((c.pull f).erase j).baseOb.full from le_rfl)]
    apply le_inf
    · exact (hy.trans (c.sec_le_edge E (d.ne j).symm)).trans_eq (c.edge_peel d j _)
    rw [mul_assoc]
    exact hy'.trans (mul_le_mul' le_rfl ((c.pull f).kAll_le_kAt false Q j))
  exact sub.trans (mul_le_mul' (spec.increment (c.normal hN i).toInput
    (c.normal hN (f j)).toInput (h j) P (Q j)) le_rfl)

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Iris -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

namespace Sky
variable (S) [S.Basic]

theorem iris_reindex (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (e : J ≃ ι) (w t) :
    S.iris (E.submatrix e) (q ∘ e) (w ∘ e) t = S.iris E q w t := by
  let e' := e.sumCongr (Equiv.refl Unit)
  have he : (E.aug (fun i => (q i).rev)).submatrix e' =
      (E.submatrix e).aug (fun i => (q (e i)).rev) := by
    apply Edges.ext; rintro (_|_) (_|_) <;> rfl
  have hw : vaug w t ∘ e' = vaug (w ∘ e) t := by funext i; cases i <;> rfl
  unfold iris
  simp only [Function.comp_apply]
  rw [← he, ← hw]
  exact S.raw_reindex (hE.aug fun i => (hq i).rev) _ _

theorem raw_as_iris (hE : E.Lsc) (w) (i : ι) :
    S.raw E w = S.iris (E.erase i) (E.out i) (verase w i) (w i) := by
  have rev : (fun j => ((E.out i) j).rev) = fun j => E j.val i :=
    funext fun j => E.flip i j
  rw [iris, rev, ← Edges.submatrix_eraseEquiv, ← comp_eraseEquiv, S.raw_reindex hE]

theorem raw_as_iris_add (hE : E.Lsc) (w) (i : ι) (x) :
    S.raw E (w + atOne i x) = S.iris (E.erase i) (E.out i) (verase w i) (w i + x) := by
  rw [S.raw_as_iris hE _ i, verase_add, verase_atOne, add_zero, Pi.add_apply, atOne_self]

theorem raw_aug_as_iris (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (w s) (i : ι) :
    S.raw (E.aug q) (vaug w s) =
      S.iris ((E.erase i).aug (verase q i)) (vaug (E.out i) (q i))
        (vaug (verase w i) s) (w i) := by
  have eq : (E.aug q).out (.inl i) ∘ eraseInl i Unit = vaug (E.out i) (q i) := by
    funext j; cases j <;> rfl
  rw [S.raw_as_iris (hE.aug hq) _ (.inl i),
    ← S.iris_reindex ((hE.aug hq).erase _) _ (eraseInl i Unit),
    eq, Edges.submatrix_eraseInl, comp_eraseInl, vaug_inl]
  exact fun _ => hE.aug hq _ _

end Sky

/-! ### Sum indices -/

abbrev embedLeft (ι J : Type) : ι ↪ ι ⊕ J :=
  ⟨Sum.inl, Sum.inl_injective⟩

abbrev embedRight (ι J : Type) : J ↪ ι ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

theorem dividesSum (ι J : Type) : Divides (embedLeft ι J) (embedRight ι J) where
  disj _ _ := Sum.inl_ne_inr
  cover
    | .inl i => .inl ⟨i,rfl⟩
    | .inr j => .inr ⟨j,rfl⟩

abbrev rootSlot (ι : Type) : ι ⊕ Unit := .inr ()
abbrev bud (ι : Type) : ι ↪ ι ⊕ Unit := embedLeft ι Unit

theorem removesRoot (ι : Type) : Removes (rootSlot ι) (bud ι) where
  ne _ := Sum.inl_ne_inr
  cover
    | .inl i, _ => ⟨i,rfl⟩
    | .inr _, h => (h rfl).elim

@[simp] theorem comp_bud_vaug {ι α : Type} (w : ι → α) (s : α) :
    vaug w s ∘ bud ι = w := rfl

@[simp] theorem vaug_root {ι α : Type} (w : ι → α) (s : α) :
    vaug w s (rootSlot ι) = s := rfl

omit [Finite ι] in
@[simp] theorem Edges.submatrix_bud (E : Edges ι (Profile G)) (p) :
    (E.aug p).submatrix (bud ι) = E := rfl

omit [Finite ι] in
@[simp] theorem Edges.aug_root (E : Edges ι (Profile G)) (p) (i) :
    E.aug p (rootSlot ι) (bud ι i) = (p i).rev := rfl

namespace Weaver.Cloth
variable (c : L.Cloth ι)

/-- The opposite cut seen by a probe. -/
def fieldCut (E : Edges ι (Profile G)) (q : ι → Profile G) : W.G.Cut :=
  c.sec E ⊓ c.kernels q

theorem field_le_sec (E q) : c.fieldCut E q ≤ c.sec E := inf_le_left
theorem field_le_kernels (E q) : c.fieldCut E q ≤ c.kernels q := inf_le_right
theorem field_le (E q) : c.fieldCut E q ≤ c.full := (c.field_le_sec ..).trans (c.sec_le _)

theorem reg_field (h : L.Link R S) (E) (hq : ∀ i, S.regular (q i)) :
    W.Reg c.obj (c.fieldCut E q) := by
  have := h.ready
  exact (c.reg_sec E).inf (c.reg_kernels h hq)

section
variable [L.Ready]

@[simp] theorem field_zero (E) : c.fieldCut E 0 = c.sec E := by
  rw [fieldCut, c.kernels_zero, inf_eq_left.mpr (c.sec_le _)]

@[simp] theorem zero_field (q) : c.fieldCut 0 q = c.kernels q := by
  rw [fieldCut, c.sec_zero, inf_eq_right.mpr (c.kernels_le _)]

theorem field_sup (E q r) : c.fieldCut E (q ⊔ r) = c.fieldCut E q ⊓ c.fieldCut E r := by
  unfold fieldCut
  rw [c.kernels_sup, inf_inf_inf_comm, inf_idem]

theorem field_anti (E) : Antitone (c.fieldCut E) :=
  fun _ _ h => inf_le_inf le_rfl (c.kernels_anti h)

theorem field_le_split (d : Divides f g) (E q) :
    c.fieldCut E q ≤
      (c.pull f).fieldCut (E.submatrix f) (q ∘ f) *
      (c.pull g).fieldCut (E.submatrix g) (q ∘ g) := by
  unfold fieldCut
  rw [← Cut.mul_inf_mul_cut ((c.pull f).sec_le _) ((c.pull f).kernels_le _)
    ((c.pull g).sec_le _) ((c.pull g).kernels_le _), c.kernels_split d]
  exact inf_le_inf (c.sec_le_split d E) le_rfl

theorem field_peel {i} (d : Removes i f) (E q) :
    c.fieldCut E q =
      (c.pull f).incident (c.slot i) (fun j => E i (f j)) ⊓
        (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  rw [fieldCut, c.sec_kernels_peel d, (c.pull f).net_diag ((c.basic i).ker_le _)
    (inf_le_left.trans ((c.pull f).sec_le _))]
  rfl

theorem field_le_peel {i} (d : Removes i f) (E q) :
    c.fieldCut E q ≤
      (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  rw [c.field_peel d]; exact inf_le_right

theorem field_eq_peel {i} (d : Removes i f) (h : ∀ j, E i (f j) = 0) (q) :
    c.fieldCut E q =
      (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  apply le_antisymm (c.field_le_peel d E q)
  have sec : c.sec E = (c.fiber i).full * (c.pull f).sec (E.submatrix f) := by
    rw [c.sec_split d.divides.symm (fun _ j => h j),
      (c.pull (spot i)).sec_single, (c.pull (spot i)).full_single ()]; rfl
  conv_rhs => rw [fieldCut, sec, c.kernels_peel d]
  exact le_inf (mul_le_mul' ((c.basic i).ker_le _) ((c.pull f).field_le_sec ..))
    (mul_le_mul' le_rfl ((c.pull f).field_le_kernels ..))

end

/-- Extend with a probe at a fresh color. -/
def grow {z : ℝ} (hz : z ∉ Set.range c.color) (t : ℝ) : L.Cloth (ι ⊕ Unit) where
  color := ⟨vaug (c.color) z, by
    rintro (i|_) (j|_) h
    · exact congrArg _ (c.color.injective h)
    · exact (hz ⟨i,h⟩).elim
    · exact (hz ⟨j,h.symm⟩).elim
    · rfl⟩
  width := vaug c.width t

omit [W.Core] [Finite ι] in
@[simp] theorem grow_pull {z : ℝ} (hz : z ∉ Set.range c.color) (t) :
    (c.grow hz t).pull (bud ι) = c := rfl

omit [Finite ι] in
@[simp] theorem grow_slot {z : ℝ} (hz : z ∉ Set.range c.color) (t) :
    (c.grow hz t).slot (rootSlot ι) = L.tape z t := rfl

omit [W.Core] in
theorem fresh : ∃ z, z ∉ Set.range c.color :=
  (Set.finite_range c.color).exists_notMem

/-- Deletion read off by lengths of a diagonal with opposite masks. -/
theorem len_probe (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {z} (hz : z ∉ Set.range c.color) (t) (F H : ι → Profile G) :
    len ((c.net (c.fieldCut E F ⊓ c.shades H)).diag
      (L.tape z t) (W.η.ob (L.tape z t).obj).full q) =
      S.iris E q (fun i => c.width i - (F i).mass - (H i).mass) t := by
  have := h.ready
  have := h.shaded
  let b := c.grow hz t
  let i := rootSlot ι
  let A := E.aug (fun j => (q j).rev)
  have hy : b.kernels (vaug F 0) ⊓ b.shades (vaug H 0) =
      (b.fiber i).full * (c.kernels F ⊓ c.shades H) := by
    rw [← b.kAll_false, ← b.kAll_true, b.kAll_peel false (removesRoot ι),
      b.kAll_peel true (removesRoot ι), vaug_root, vaug_root, b.needle_zero, b.needle_zero]
    exact (Cut.mul_inf_cut (le_refl (b.fiber i).full) (c.kernels_le F) (c.shades_le H)).symm
  have hA : A.Lsc := hE.aug fun j => (hq j).rev
  have row : (fun j => A i (bud ι j)) = q := funext fun j => (q j).rev_rev
  have hw : (fun j => b.width j - (vaug F 0 j).mass - (vaug H 0 j).mass) =
      vaug (fun j => c.width j - (F j).mass - (H j).mass) t := by
    funext j
    cases j with
    | inl _ => rfl
    | inr u => simp [b, grow]
  have eq := h.deletion b hA (vaug F 0) (vaug H 0)
  rw [hw, inf_assoc, hy, b.sec_inf_peel (removesRoot ι) A le_rfl
    (inf_le_left.trans (c.kernels_le F)), row] at eq
  rw [fieldCut, inf_assoc]
  exact eq

theorem len_field_shades (h : L.Link R S) (hE : E.Lsc) (p H) :
    len (c.fieldCut E p ⊓ c.shades H) =
      S.irisLen E p (fun i => c.width i - (H i).mass) := by
  rw [fieldCut, h.deletion c hE, Sky.irisLen]
  exact congrArg _ (funext fun _ => sub_right_comm ..)

theorem len_field (h : L.Link R S) (hE : E.Lsc) (p) :
    len (c.fieldCut E p) = S.irisLen E p c.width := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E p)] using c.len_field_shades h hE p 0

theorem len_probe_field (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {z} (hz : z ∉ Set.range c.color) (t) (F) :
    len ((c.net (c.fieldCut E F)).diag (L.tape z t) (W.η.ob (L.tape z t).obj).full q) =
      S.iris E q (fun i => c.width i - (F i).mass) t := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E F)] using c.len_probe h hE hq hz t F 0

variable [W.Scaled] [R.Law] [HasTapes R]

theorem cap_field_shades (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc) (H t) :
    W.cap c.obj (c.fieldCut E q ⊓ c.shades H) t =
      S.iris E q (fun i => c.width i - (H i).mass) t := by
  have := h.ready
  have := h.shaded
  obtain ⟨z,hz⟩ := c.fresh
  let M := c.fieldCut E 0 ⊓ c.shades H
  have hm : W.Clear c.obj M := by
    unfold M; rw [field_zero]; exact (c.clear_sec E).inf (c.clear_shades H)
  have ker : (c.net M).kernel q 1 = c.fieldCut E q ⊓ c.shades H := by
    rw [c.net_kernel hm.le]
    simp [M, inf_right_comm (c.sec E) (c.shades H)]
    rfl
  calc
    _ = W.cap c.obj _ (max t 0) := by
      rcases le_total t 0 with ht|ht
      · rw [max_eq_right ht, c.neutral.cap_zero, c.neutral.cap_nonpos _ ht]
      · rw [max_eq_left ht]
    _ = len ((c.net M).diag (L.tape z t) (W.η.ob (L.tape z t).obj).full q) := by
      have eq := (star_spec (h.normal z t)).clear
        (c.input_net h.toNormal hm.reg) (c.clear_net hm) hq 1
      rw [Z.R_one, cap_one, ker] at eq
      exact eq
    _ = _ := by simpa only [Pi.zero_apply, Profile.mass_zero, sub_zero]
      using c.len_probe h hE hq hz t 0 H

theorem cap_field (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc) (t) :
    W.cap c.obj (c.fieldCut E q) t = S.iris E q c.width t := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E q)] using c.cap_field_shades h hE hq 0 t

end Weaver.Cloth
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/OptSplit -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh}

section
variable [W.Metric] {A : W.C.Ob} (b : W.Bundle A)
include b

/-- Two lower domains X,Y of Z. Their capacity gains on [s,t] add to
at most that for Z plus a charge for the overlap. We sort the optimizing
cuts themselves, avoiding integration: the three sort into a cut of X,
one of Y, and the union in Z, with union rank at least sum of the two
t-side ranks minus overlap. -/
lemma split_capacity {X Y Z : W.G.Cut} (hx : X ≤ Z) (hy : Y ≤ Z)
    {s t : ℝ} (h : s ≤ t) :
    (W.cap A X t - W.cap A X s) + (W.cap A Y t - W.cap A Y s) ≤
      W.cap A Z t - W.cap A Z s + (t-s) * len (X ⊓ Y) := by
  obtain ⟨x,p,hx',ex⟩ := b.exists_cap X t
  obtain ⟨y,q,hy',ey⟩ := b.exists_cap Y t
  obtain ⟨z,r,hz,ez⟩ := b.exists_cap Z s
  have rank : len x + len y ≤ len ((z ⊔ x) ⊔ y) + len (X ⊓ Y) := by
    rw [← len_val x y, add_comm]
    exact add_le_add (len_mono (sup_le_sup le_sup_right le_rfl))
      (len_mono (inf_le_inf hx' hy'))
  have e := b.le_cap (r.inf p) (inf_le_right.trans hx') s
  have f := b.le_cap ((r.sup p).inf q) (inf_le_right.trans hy') s
  have g := b.le_cap ((r.sup p).sup q) (sup_le (sup_le hz (hx'.trans hx)) (hy'.trans hy)) t
  have m := W.supermod r p
  have n := W.supermod (r.sup p) q
  have k := mul_le_mul_of_nonneg_left rank (sub_nonneg.mpr h)
  linear_combination e + f + g - ex - ey - ez + m + n + k
    - s * len_val z x - s * len_val (z ⊔ x) y

/-- A cut carrying full capacity remains so on smaller domains. -/
lemma cap_on_opt {M N X : W.G.Cut} {t : ℝ} (hN : N ≤ M)
    (e : W.cap A M t ≤ W.cap A N t) (hX : X ≤ M) :
    W.cap A X t ≤ W.cap A (X ⊓ N) t := by
  linarith [b.cap_sort X N (le_refl t), b.cap_mono (sup_le hX hN) t]

end

namespace Weaver.Link
variable [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
  {L : Weaver W G} {R : Rotor W G} [R.Law] [HasTapes R]
  {S : Sky G a} (h : L.Link R S) {ι : Type} [Finite ι]
include h

theorem splitRaw [S.Basic] : S.SplitRaw := by
  intro ι _ E hE w s t hs p q r hp hq hr hpq hpr
  have := h.ready
  let c : L.Cloth ι := ⟨palette ι, w⟩
  have k (p) (hp : ∀ i, S.regular (p i)) :
      S.irisInc E w s t p =
        W.cap c.obj (c.fieldCut E p) t - W.cap c.obj (c.fieldCut E p) s := by
    have e := c.cap_field h hE (fun i => Sky.Basic.regular_lsc (hp i))
    rw [e,e]
    rfl
  have e : S.irisLen E (q ⊔ r) w = len (c.fieldCut E q ⊓ c.fieldCut E r) := by
    rw [← c.field_sup]
    exact (c.len_field h hE _).symm
  rw [k _ hp, k _ hq, k _ hr, e]
  exact split_capacity c.bundle (c.field_anti E hpq) (c.field_anti E hpr) hs

private theorem iris_zip (p r : ι → Profile G)
    (hp : ∀ i, (p i).Lsc) (hr : ∀ i, (r i).Lsc) (hs : ∀ i, (r i).CompactlyBelow (p i))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E D : Edges ι (Profile G)} (_ : E.Lsc) (_ : D.Lsc)
      (_ : ∀ i j, D i j ≤ E i j) (w) {q : ι → Profile G} (_ : ∀ i, (q i).Lsc),
      S.iris E (p+q) w t ≤ S.iris D r (fun i => w i - (q i).mass) t +
        ε * S.irisLen E q w + C * (t * S.irisLen E q w - S.iris E q w t) := by
  have := h.ready
  obtain ⟨z,hz⟩ := (Set.finite_range (palette ι)).exists_notMem
  let T := L.tape z t
  have width : T.width = t := max_eq_left ht.le
  obtain ⟨C,hC,unif⟩ := (star_spec (h.normal z t)).uniform hp hr hs hε
  refine ⟨C,hC,?_⟩
  intro E D hE hD hle w q hq
  let c : L.Cloth ι := ⟨palette ι,w⟩
  let A := c.obj
  let M := c.fieldCut E q
  let X := c.fieldCut E (p+q)
  let Y := c.fieldCut D q
  obtain ⟨N,rN,hN,opt⟩ := c.bundle.exists_cap M t
  have fullcap : W.cap A M t ≤ W.cap A N t :=
    opt ▸ c.bundle.le_cap rN le_rfl t
  have hX : X ≤ M := c.field_anti E (fun i => le_add_of_nonneg_left zero_le)
  have sub : X ⊓ N ≤ (c.net N).kernel p 1 := by
    rw [c.net_kernel rN.le]
    simp_rw [Profile.rt_one]
    exact le_inf inf_le_right
      (inf_le_left.trans ((c.field_le_kernels ..).trans
        (c.kernels_anti (fun i => le_add_of_nonneg_right zero_le))))
  let Dg (N) := (c.net N).diag T (W.η.ob T.obj).full r
  have dg : Dg N ≤ Dg Y := by
    unfold Dg
    rw [c.net_diag le_rfl rN.le, c.net_diag le_rfl (c.field_le ..)]
    exact inf_le_inf le_rfl (mul_le_mul' le_rfl (hN.trans (inf_le_inf (c.sec_anti hle) le_rfl)))
  have bound := (unif (c.input_net h.toNormal rN) c.neutral (c.neutral_net_side N) 1).1
  rw [Z.R_one, cap_one, width, div_one] at bound
  have eM : W.cap A M t = S.iris E q w t := c.cap_field h hE hq t
  have lM : len M = S.irisLen E q w := c.len_field h hE q
  have eY : len (Dg Y) = S.iris D r (fun i => w i - (q i).mass) t :=
    c.len_probe_field h hD hr hz t q
  rw [← eY, ← lM, ← eM]
  calc
    _ = W.cap A X t := (c.cap_field h hE (fun i => (hp i).add (hq i)) t).symm
    _ ≤ W.cap A (X ⊓ N) t := cap_on_opt c.bundle hN fullcap hX
    _ ≤ len (Dg N) + (ε * len N - C * W.deg A N) :=
      (c.bundle.cap_mono sub t).trans bound
    _ = len (Dg N) + ε * len N + C * (t * len N - W.cap A M t) := by
      rw [← opt]
      dsimp [A]
      ring
    _ ≤ _ := by
      have ld := len_mono dg
      have ln := len_mono hN
      gcongr

theorem zip [S.Basic] : S.Zip := by
  constructor
  intro ι _ B x n u ε hu hε
  let p := (B.profile G).out x
  let D := B.shrink n
  let r := (D.profile G).out x
  obtain ⟨C,hC,hzip⟩ := h.iris_zip p r
    (fun _ => Packet.lsc_profile G _) (fun _ => Packet.lsc_profile G _)
    (fun j => (B x j).shrink_compactlyBelow G n) hu hε
  refine ⟨C,hC,?_⟩
  intro A w hw w' m
  let q := (A.profile G).out x
  have row : ((B+A).profile G).out x = p + q :=
    funext fun j => Packet.profile_add G (B x j) (A x j)
  have row' : ((D+A.away x).profile G).out x = r := by
    funext j; simp [r, Edges.out]
  have row'' : ((B.away x + A).profile G).out x = q := by
    funext j; simp [q, Edges.out]
  have sx : w' x = u := by simp [w',hw]
  have widths : verase w' x = fun j => verase w x j - (q j).mass := by
    funext j
    change w j - (A x j).mass = w j - ((A x j).profile G).mass
    rw [Packet.mass_profile _ S.full]
  rw [S.raw_as_iris ((B+A).profile_lsc G) w x, row,
    S.raw_as_iris ((B.shrink n+A.away x).profile_lsc G) w' x, row',
    S.raw_as_iris ((B.away x + A).profile_lsc G) w x, row'', hw, sx]
  unfold m
  simp only [widths, ← Edges.profile_erase, Edges.erase_add, Edges.erase_away]
  refine hzip (Edges.profile_lsc _ G) (Edges.profile_lsc _ G) ?_ _ (fun i => (A x i).lsc_profile _)
  intro i j
  simp only [Edges.profile_add, Edges.add_apply]
  exact add_le_add_left ((B i j).profile_shrink_le G n) _

end Weaver.Link
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/TensorLoss -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} [C.Length]

section
variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
variable {X Y : C.Ob} {U V U' V' : C.Cut}

lemma gap_mul_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (U*V) (X.cross Y U' V') = gap U U' * gap V V' := by
  rw [gap_eq, gap_eq, gap_eq, Cut.len_mul hu hv, Cut.mul_inf_cross hu hu' hv hv']
  have hu₂ : U ⊓ U' ≤ X.full := inf_le_left.trans hu
  have hv₂ : V ⊓ V' ≤ Y.full := inf_le_left.trans hv
  have z := len_val ((U ⊓ U')*V) (U*(V ⊓ V'))
  rw [Cut.len_mul hu₂ hv, Cut.len_mul hu hv₂, Cut.mul_inf_mul_cut hu₂ hu hv hv₂,
      inf_eq_left.mpr inf_le_left, inf_eq_right.mpr inf_le_left, Cut.len_mul hu₂ hv₂] at z
  linarith only [z]

end

variable [C.Complete] {ι : Type*}

lemma gap_meets_le [Fintype ι] {U X : C.Cut} (h : U ≤ X) (V : ι → C.Cut) :
    gap U (meets X V) ≤ ∑ i, gap U (V i) := by
  classical
  rw [← meetsFin_univ]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => rw [meetsFin_empty, Finset.sum_empty, gap_of_le h]
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi, add_comm]
    have z := gap_inf_le U U (meetsFin X V s) (V i)
    rw [inf_idem] at z
    exact z.trans (add_le_add ih le_rfl)

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
variable {X Y : C.Ob}

lemma gap_grid [Fintype ι] {U V : ι → C.Cut}
    (hu : ∀ i, U i ≤ X.full) (hv : ∀ i, V i ≤ Y.full)
    {S : C.Cut} (hs : ∀ i, S ≤ X.cross Y (U i) (V i))
    {L N : C.Cut} (hl : L ≤ Y.full) (hn : N ≤ Y.full) :
    gap (S ⊓ X.cross Y (meets X.full U) N) (X.cross Y (meets X.full U) L)
      ≤ ∑ i, gap X.full (U i) * gap (V i ⊓ N) L := by
  rw [map_meets_finite (fun Z => X.cross Y Z L)
        (fun i _ hz => Ob.cross_inf_left hz (hu i) hl),
      Ob.cross_full_left _ hl]
  refine (gap_meets_le
      (inf_le_right.trans (Ob.cross_le_full (meets_le_self ..) hn)) _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← gap_mul_cross le_rfl (hu i) (inf_le_right.trans hn) hl]
  have bound : S ⊓ X.cross Y (meets X.full U) N ≤ X.cross Y (U i) (V i ⊓ N) := by
    rw [Ob.cross_inf_right (hu i) (hv i) hn]
    exact inf_le_inf (hs i) (Ob.cross_mono _ _ (meets_le _ _ i) le_rfl)
  rw [← gap_sup' (X.full * _) _]
  exact gap_mono_left (bound.trans (sup_le_sup le_sup_left le_rfl)) _

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/PairGrid -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

theorem Cells.sum_mass (U : Cells G) :
    ∑ n : U.s, (U.cell n).mass = U.total.mass :=
  (U.s.sum_attach (fun n => (U.cell n).mass)).trans U.sum_eq

namespace Weaver.Cloth
variable (c : L.Cloth ι)

section
variable [L.Ready] (b : Bool) [L.Mode b]

omit [Finite ι] in
theorem gap_needle (i P) : gap (c.fiber i).full (c.needle b i P) ≤ P.mass := by
  simpa [needleTape] using (c.basic_needle b i).gap_full_ker_le P

omit [Finite ι] in
theorem needle_total (i) (U : Cells G) :
    c.needle b i U.total =
      meets (c.fiber i).full (fun n : U.s => c.needle b i (U.cell n)) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_meets_iff]
  refine (and_iff_right_of_imp (fun h => h.trans (c.needle_le ..))).symm.trans
    (and_congr_right fun h => ?_)
  exact ((c.basic_needle b i).le_ker_finset_sup U.s U.cell h).trans
    ⟨fun h n => h n n.2, fun h n hn => h ⟨n,hn⟩⟩

theorem kAt_remainder {i} (d : Removes i f) (j : J) (P) :
    c.kAt b (f j) P = (c.fiber i).full * (c.pull f).kAt b j P := by
  rw [c.kAt_split b d.divides, (c.pull (spot i)).full_single ()]
  exact ((c.aparte_peel d).commute_cut le_rfl ((c.pull f).kAt_le ..)).eq.symm

/-- Induced slots opposite the n-th cell centered at i. -/
def induced (b : Bool) (E : Edges ι (Profile G)) (i : ι)
    (P : {j // j ≠ i} → Profile G) (U : Cells G) (n : ℕ) :=
  (c.erase i).sec (E.erase i) ⊓
    (c.erase i).kAll b (fun j => (P j).rt (U.z n))

theorem grid {i} {P : {j // j ≠ i} → Profile G} {U : Cells G}
    (rect : ∀ j n, (E.out i j).Rect (U.cell n) ((P j).rt (U.z n)))
    {N M} (hn : N ≤ (c.erase i).full) (hm : M ≤ (c.erase i).full)
    {g} (loss : ∀ n, gap (c.induced b E i P U n ⊓ N) M = g) :
    gap (c.sec E ⊓ (c.kAt b i U.total ⊔ (c.fiber i).full * N))
      (c.kAt b i U.total ⊔ (c.fiber i).full * M) ≤ U.total.mass * g := by
  change gap (c.sec E ⊓ (c.fiber i).cross (c.erase i).baseOb (c.needle b i U.total) N)
    ((c.fiber i).cross (c.erase i).baseOb (c.needle b i U.total) M) ≤ _
  rw [needle_total]
  have bound (n : U.s) : c.sec E ≤ (c.fiber i).cross (c.erase i).baseOb
      (c.needle b i (U.cell n)) (c.induced b E i P U n) :=
    c.sec_rect (removesSubtype i) b (fun j => rect j n)
  have le (n : U.s) : c.induced b E i P U n ≤ (c.erase i).baseOb.full :=
    inf_le_left.trans ((c.erase i).sec_le _)
  refine (gap_grid (fun _ => c.needle_le ..) le bound hm hn).trans ?_
  rw [← U.sum_mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← loss n]
  exact mul_le_mul_of_nonneg_right (c.gap_needle ..) (gap_nonneg ..)

end

variable (h : L.Link R S)

include h

theorem len_both (hE : E.Lsc) (b : Bool) (P Q) :
    len (c.sec E ⊓ c.kAll b P ⊓ c.kAll (!b) Q) =
    S.raw E (fun j => c.width j - (P j).mass - (Q j).mass) := by
  cases b with
  | false => exact h.deletion c hE P Q
  | true =>
    rw [inf_right_comm]
    exact (h.deletion c hE Q P).trans (congrArg _ (funext fun _ => sub_right_comm ..))

theorem len_single (hE : E.Lsc) (b : Bool) (P) :
    len (c.sec E ⊓ c.kAll b P) =
    S.raw E (fun j => c.width j - (P j).mass) := by
  have := h.ready
  have := h.shaded
  have e := c.len_both h hE b P 0
  rw [c.kAll_zero, inf_eq_left.mpr (inf_le_left.trans (c.sec_le _))] at e
  simpa using e

theorem len_single_at (hE : E.Lsc) (b : Bool) (i P) :
    len (c.sec E ⊓ c.kAt b i P) = S.raw E (c.width - atOne i P.mass) := by
  have := h.ready
  have := h.shaded
  rw [← kAll_atOne, c.len_single h hE]
  refine congrArg _ (funext fun j => ?_)
  by_cases e : j = i <;> simp [e]

theorem len_induced (hE : E.Lsc) (b : Bool) (i P U n) :
    len (c.induced b E i P U n) = S.ghost E c.width i (fun j => (P j).mass) := by
  rw [induced, (c.erase i).len_single h (hE.erase i)]
  simp_rw [Profile.mass_rt]
  rfl

theorem len_induced_at (hE : E.Lsc) (b : Bool) (i P U n j Q) :
    len (c.induced b E i P U n ⊓ (c.erase i).kAt (!b) j Q) =
    S.ghost E (c.width - atOne j.val Q.mass) i (fun k => (P k).mass) := by
  have := h.ready
  have := h.shaded
  rw [induced, ← kAll_atOne, (c.erase i).len_both h (hE.erase i), Sky.ghost]
  refine congrArg _ (funext fun k => ?_)
  rw [Profile.mass_rt, sub_right_comm]
  change c.width k - (atOne j Q k).mass - _ =
    c.width k - atOne j.val Q.mass k - _
  by_cases e : k = j
  · simp [e]
  · have : k.val ≠ j.val := fun f => e (Subtype.ext f)
    rw [atOne_other e, Profile.mass_zero, atOne_other this]

/-- Bounds on the loss before and after restricting by the shared cross.
These will be applied in opposite orientations. -/
theorem grid_pair (hE : E.Lsc) (b : Bool)
    {i} {P : {j // j ≠ i} → Profile G} {U : Cells G}
    (rect : ∀ j n, (E.out i j).Rect (U.cell n) ((P j).rt (U.z n)))
    {k} (hk : k ≠ i) (Q) :
    let X := c.kAt b i U.total
    let Y := c.kAt (!b) k Q
    let v := S.ghost E c.width i (fun j => (P j).mass)
    let v' := S.ghost E (c.width - atOne k Q.mass) i (fun j => (P j).mass)
    gap (c.sec E) (X ⊔ Y) ≤ U.total.mass * (v - v') ∧
    gap (c.sec E ⊓ (X ⊔ Y)) X ≤ U.total.mass * v' := by
  have := h.ready
  have := h.shaded
  intro X Y v v'
  let M := (c.erase i).kAt (!b) ⟨k,hk⟩ Q
  have hm : M ≤ (c.erase i).full := (c.erase i).kAt_le ..
  have hy : Y = (c.fiber i).full * M :=
    c.kAt_remainder (!b) (removesSubtype i) ⟨k,hk⟩ Q
  rw [hy]
  constructor
  · have le : c.sec E ≤ X ⊔ (c.fiber i).full * (c.erase i).full :=
      (c.sec_le E).trans ((c.full_peel (removesSubtype i)).le.trans le_sup_right)
    rw [← inf_eq_left.mpr le]
    apply c.grid b rect le_rfl hm
    intro n
    have le' : c.induced b E i P U n ≤ (c.erase i).full :=
      inf_le_left.trans ((c.erase i).sec_le _)
    rw [inf_eq_left.mpr le', gap_eq, c.len_induced h hE]
    unfold M
    rw [c.len_induced_at h hE]
  · have loss (n) : gap (c.induced b E i P U n ⊓ M) ⊥ = v' := by
      unfold M
      rw [gap_eq, inf_bot_eq, Cut.len_bot, sub_zero, c.len_induced_at h hE]
    simpa using c.grid b rect hm bot_le loss

end Weaver.Cloth

theorem Weaver.Link.twoRaw (h : L.Link R S) : S.TwoRaw := by
  intro ι _ E hE w x z ne P Q hp hq s t hs ht
  obtain ⟨U,hU,rU⟩ := Cells.exists_rect (E.out x) P (fun _ => hE _ _) hp.below hs
  obtain ⟨V,hV,rV⟩ := Cells.exists_rect (E.out z) Q (fun _ => hE _ _) hq.below ht
  let c : L.Cloth ι := ⟨palette ι,w⟩
  let X := c.kAt true x U.total
  let Y := c.kAt false z V.total
  let A := c.sec E
  have d : gap A X = gap A (Y ⊔ X) + gap (A ⊓ (X ⊔ Y)) X := by
    rw [sup_comm Y, gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr (show X ≤ X ⊔ Y from le_sup_left)]
    ring
  rw [← hU, ← hV]
  have a : len A = S.raw E w := h.len_sec c hE
  have b : len (A ⊓ X) = S.raw E (w - atOne x U.total.mass) :=
    c.len_single_at h hE true x U.total
  rw [← a, ← b, ← gap_eq, d]
  exact add_le_add (c.grid_pair h hE false rV ne U.total).1
    (c.grid_pair h hE true rU ne.symm V.total).2

end Conjectures.Bsd.SpineP677.C09.Raw


/- C09/Volume/LawService -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

/-- From section geometry to all raw numerical inequalities. -/
class LawService : Prop where
  proveLaws {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
      {L : Weaver W G} {R : Rotor W G} [R.Law] [HasTapes R]
      {S : Sky G a} [S.Basic] (h : L.Link R S) : S.Laws

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

namespace Conjectures.Bsd.SpineP677.C10.Room
open C09.Raw

class LeafService : Prop where
  actual {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (R : Rotor W G) [R.Law] [HasTapes R]
      (L : Weaver W G) [L.Masked] (S : Sky G a) [S.Basic] (h : L.Link R S) :
    ∃ r : Room W G a, r.Φ = R.action ∧ r.sky = S ∧ r.Actual

end Conjectures.Bsd.SpineP677.C10.Room

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open SpineP677 C09.Raw
open Conjectures.Bsd.SeedC04 (EvalTheory)

/-- The mask and base constructions must use the same tapes.
    The leaf construction returns both defining equalities for its room. -/
theorem roomTask_of_link_services
    (masks : ∀ [EvalTheory] [UPTheory], Weaver.MaskService)
    (base : ∀ [EvalTheory] [UPTheory], Weaver.BaseService)
    (law : Sky.LawService) (leaf : C10.Room.LeafService) : SpineP677.RoomTask := by
  apply roomTask_of_actual_laws
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  have := @masks ev up
  have := @base ev up
  have := Weaver.service
  obtain ⟨L, S, hk, hm, hb⟩ := Weaver.Service.exists_link hG R ha hp
  obtain ⟨r, heq, hs, hr⟩ := leaf.actual hG R L S hk
  exact ⟨r, heq, hr, hs.symm ▸ law.proveLaws hk⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
