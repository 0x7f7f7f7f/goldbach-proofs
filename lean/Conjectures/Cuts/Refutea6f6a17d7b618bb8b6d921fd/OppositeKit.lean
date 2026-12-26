import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetRectangles
import Conjectures.Bsd.WavebC14BackRules.H
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- Adapted from the verified BSD community modules ClosureMegaBackApi and WavebC14BackRules.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet

/-! Consequences of core mirror laws. Used in both proof and applications of BackAPI. -/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Sheet.Mirror.Laws

variable {C : Sheet} {m : Mirror C} (L : m.Laws)
include L

theorem src_back (f) : (m.arr f).src = m.ob f.tgt := (L.arr_on f).src
theorem tgt_back (f) : (m.arr f).tgt = m.ob f.src := (L.arr_on f).tgt

theorem back_par (f g) : (m.arr f).Par (m.arr g) ↔ f.Par g := by
  simp only [Arr.par_iff, L.src_back, L.tgt_back, EmbeddingLike.apply_eq_iff_eq]
  exact and_comm

theorem perp_orth_eq {X V} (h : V ≤ (m.ob X).full) :
    m.perp X (m.orth X V) = V :=
  (L.perp_orth ..).trans (inf_of_le_left h)
theorem orth_perp_eq {X U} (h : U ≤ X.full) :
    m.orth X (m.perp X U) = U :=
  (L.orth_perp ..).trans (inf_of_le_left h)

theorem perp_inf_full (X U) : m.perp X (U ⊓ X.full) = m.perp X U := by
  rw [← L.orth_perp, L.perp_orth_eq (L.perp_le ..)]
theorem orth_inf_full (X V) :
    m.orth X (V ⊓ (m.ob X).full) = m.orth X V := by
  rw [← L.perp_orth, L.orth_perp_eq (L.orth_le ..)]

theorem perp_le_iff {X U V} : m.perp X U ≤ V ↔ m.orth X V ≤ U :=
  ⟨fun h => le_trans (L.orth_anti _ h) ((L.orth_perp ..).trans_le inf_le_left),
   fun h => le_trans (L.perp_anti _ h) ((L.perp_orth ..).trans_le inf_le_left)⟩

theorem le_perp_iff {X U V} (hu : U ≤ X.full) (hv : V ≤ (m.ob X).full) :
    V ≤ m.perp X U ↔ U ≤ m.orth X V :=
  ⟨fun h => (L.orth_perp_eq hu).symm.trans_le (L.orth_anti _ h),
   fun h => (L.perp_orth_eq hv).symm.trans_le (L.perp_anti _ h)⟩

theorem perp_le_perp_iff {X U U'} (hu : U' ≤ X.full) :
    m.perp X U ≤ m.perp X U' ↔ U' ≤ U := by rw [L.perp_le_iff, L.orth_perp_eq hu]
theorem orth_le_orth_iff {X V V'} (hv : V' ≤ (m.ob X).full) :
    m.orth X V ≤ m.orth X V' ↔ V' ≤ V := by rw [← L.perp_le_iff, L.perp_orth_eq hv]

theorem perp_inj {X U U'} (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    m.perp X U = m.perp X U' ↔ U = U' :=
  ⟨fun e => by rw [← L.orth_perp_eq hu, e, L.orth_perp_eq hu'], congrArg _⟩
theorem orth_inj {X V V'} (hv : V ≤ (m.ob X).full) (hv' : V' ≤ (m.ob X).full) :
    m.orth X V = m.orth X V' ↔ V = V' :=
  ⟨fun e => by rw [← L.perp_orth_eq hv, e, L.perp_orth_eq hv'], congrArg _⟩

theorem perp_full (X) : m.perp X X.full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mpr (L.orth_le ..))
theorem orth_full (X) : m.orth X (m.ob X).full = ⊥ :=
  le_bot_iff.mp (L.perp_le_iff.mp (L.perp_le ..))
theorem perp_bot (X) : m.perp X ⊥ = (m.ob X).full := by
  rw [← L.orth_full X, L.perp_orth_eq le_rfl]
theorem orth_bot (X) : m.orth X ⊥ = X.full := by
  rw [← L.perp_full X, L.orth_perp_eq le_rfl]

theorem perp_inf (X U U') :
    m.perp X (U ⊓ U') = m.perp X U ⊔ m.perp X U' := by
  refine eq_of_forall_ge_iff fun V => ?_
  rw [sup_le_iff, L.perp_le_iff, L.perp_le_iff, L.perp_le_iff, le_inf_iff]
theorem orth_inf (X V V') :
    m.orth X (V ⊓ V') = m.orth X V ⊔ m.orth X V' := by
  refine eq_of_forall_ge_iff fun U => ?_
  rw [sup_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, ← L.perp_le_iff, le_inf_iff]

theorem perp_sup (X U U') :
    m.perp X (U ⊔ U') = m.perp X U ⊓ m.perp X U' := by
  refine (L.orth_inj (L.perp_le ..) (inf_le_of_left_le (L.perp_le ..))).mp ?_
  rw [L.orth_inf, L.orth_perp, L.orth_perp, L.orth_perp, Cut.sup_inf_full_distrib]
theorem orth_sup (X V V') :
    m.orth X (V ⊔ V') = m.orth X V ⊓ m.orth X V' := by
  refine (L.perp_inj (L.orth_le ..) (inf_le_of_left_le (L.orth_le ..))).mp ?_
  rw [L.perp_inf, L.perp_orth, L.perp_orth, L.perp_orth, Cut.sup_inf_full_distrib]

theorem perp_comap_all (f : C.Arr) (U) :
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U) := by
  rw [← f.comap_inf_tgt, L.perp_comap f inf_le_right, L.perp_inf_full]
theorem orth_map (f : C.Arr) (V) :
    m.orth f.src ((m.arr f).map V) = f.comap (m.orth f.tgt V) := by
  refine (L.perp_inj (L.orth_le ..) (f.comap_le_full _)).mp ?_
  rw [L.perp_comap_all, L.perp_orth, L.perp_orth, ← L.tgt_back, ← L.src_back,
    Arr.map_inf_src, inf_of_le_left (Arr.map_le_full ..)]

theorem perp_map (f : C.Arr) (U) :
    m.perp f.tgt (f.map U) = (m.arr f).comap (m.perp f.src U) := by
  suffices e : ∀ V ≤ (m.ob f.tgt).full, V ≤ m.perp f.tgt (f.map U) ↔
      V ≤ (m.arr f).comap (m.perp f.src U) by
    exact le_antisymm ((e _ (L.perp_le ..)).mp le_rfl)
      ((e _ (by rw [← L.src_back]; exact Arr.comap_le_full ..)).mpr le_rfl)
  intro V hV
  rw [L.le_perp_iff (f.map_le_full _) hV, Arr.map_le_iff_inf_le_comap,
    ← (m.arr f).map_le_iff_le_comap (by rwa [L.src_back]),
    ← L.perp_inf_full f.src U, L.le_perp_iff inf_le_right, L.orth_map]
  rw [← L.tgt_back]; exact Arr.map_le_full ..

theorem orth_comap (f : C.Arr) (V) :
    m.orth f.tgt ((m.arr f).comap V) = f.map (m.orth f.src V) := by
  refine (L.perp_inj (L.orth_le ..) (f.map_le_full _)).mp ?_
  rw [L.perp_map, L.perp_orth, L.perp_orth, ← L.src_back, ← L.tgt_back,
    Arr.comap_inf_tgt, inf_of_le_left (Arr.comap_le_full ..)]

theorem perp_im (f : C.Arr) : m.perp f.tgt f.im = (m.arr f).ker := by
  rw [Arr.im, L.perp_map, L.perp_full]; rfl
theorem perp_ker (f : C.Arr) : m.perp f.src f.ker = (m.arr f).im := by
  rw [Arr.ker, L.perp_comap_all, L.perp_bot, ← L.src_back]; rfl
theorem orth_im (f : C.Arr) : m.orth f.src (m.arr f).im = f.ker := by
  rw [← L.perp_ker, L.orth_perp_eq f.ker_le_full]
theorem orth_ker (f : C.Arr) : m.orth f.tgt (m.arr f).ker = f.im := by
  rw [← L.perp_im, L.orth_perp_eq f.im_le_full]

theorem mono_back (f : C.Arr) : (m.arr f).Mono ↔ f.Epi := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_im, ← L.perp_full f.tgt, L.perp_inj f.im_le_full le_rfl]
theorem epi_back (f : C.Arr) : (m.arr f).Epi ↔ f.Mono := by
  rw [Arr.Mono, Arr.Epi, ← L.perp_ker, L.tgt_back, ← L.perp_bot, L.perp_inj f.ker_le_full bot_le]

theorem exact_back (f g : C.Arr) : Exact (m.arr g) (m.arr f) ↔ Exact f g := by
  constructor
  · intro e
    have mid : f.tgt = g.src := m.ob.injective (by rw [← L.src_back, ← L.tgt_back, e.mid])
    exact ⟨mid, by rw [← L.orth_ker, mid, ← e.eq, L.orth_im]⟩
  · intro e
    exact ⟨by rw [L.src_back, L.tgt_back, e.mid],
      by rw [← L.perp_im, e.mid, e.eq, L.perp_ker]⟩

theorem back_zero_arr (X Y : C.Ob) :
    m.arr (X.zero Y) = (m.ob Y).zero (m.ob X) := by
  apply (Arr.eq_zero_iff_im (L.arr_on (X.zero Y))).mpr
  rw [ ← L.perp_ker]
  rw [Ob.ker_zero, Ob.src_zero, L.perp_full]

theorem back_comp (g f : C.Arr) : m.arr (Arr.comp g f) = Arr.comp (m.arr f) (m.arr g) := by
  by_cases e : g.src = f.tgt
  · exact L.arr_comp e.symm
  rw [Arr.comp_of_ne e, L.back_zero_arr, Arr.comp_of_ne, L.src_back, L.tgt_back]
  rw [L.src_back, L.tgt_back]
  exact m.ob.injective.ne (Ne.symm e)

end Conjectures.Bsd.MegaC14C15.Sheet.Mirror.Laws
end

namespace Conjectures.Bsd.MegaC14C15.Sheet
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Mirror
variable {C : Sheet} (m : Mirror C)

abbrev laws [Fact m.Laws] : m.Laws := Fact.out

section Ab
variable [C.Ab] [Fact m.Laws]

local instance abInst : m.cat.Ab where
  incl X V _ := m.arr <| (m.ob.symm X).proj (m.orth (m.ob.symm X) V)
  incl_tgt X V _ := by rw [m.laws.tgt_back, Ob.src_proj, Equiv.apply_symm_apply]
  incl_mono X V _ := (m.laws.mono_back _).mpr (Ob.epi_proj ..)
  incl_im X V h := by rw [← m.laws.perp_ker, Ob.src_proj, Ob.ker_proj (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]
  proj X V _ := m.arr <| (m.ob.symm X).incl (m.orth (m.ob.symm X) V)
  proj_src X V _ := by rw [m.laws.src_back, Ob.tgt_incl, Equiv.apply_symm_apply]
  proj_epi X V _ := (m.laws.epi_back _).mpr (Ob.mono_incl ..)
  proj_ker X V h := by rw [← m.laws.perp_im, Ob.tgt_incl, Ob.im_incl (m.laws.orth_le ..),
    m.laws.perp_orth, Equiv.apply_symm_apply, inf_of_le_left h]

lemma arr_incl (X U) : m.arr (X.incl U) = (m.ob X).proj (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).incl (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.incl_inf]

lemma arr_proj (X U) : m.arr (X.proj U) = (m.ob X).incl (m.perp X U) := by
  change _ = m.arr ((m.ob.symm (m.ob X)).proj (m.orth _ (_ ⊓ _)))
  rw [Equiv.symm_apply_apply, m.laws.orth_inf_full, m.laws.orth_perp, Ob.proj_inf]

end Ab

section Tensor
variable [C.Tensor]

section Monoid
local instance obMonoid : Monoid m.cat.Ob := m.ob.symm.monoid
local instance arrMonoid : Monoid m.cat.Arr := m.arr.symm.monoid

lemma one_ob : 1 = m.ob 1 := rfl
lemma one_arr : 1 = m.arr 1 := rfl

lemma mul_ob (X Y) : m.ob X * m.ob Y = m.ob (X * Y) := by
  change m.ob (m.ob.symm _ * m.ob.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
lemma mul_arr (f g) : m.arr f * m.arr g = m.arr (f * g) := by
  change m.arr (m.arr.symm _ * m.arr.symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def braid (X Y) := m.arr <| (m.ob.symm Y).swap (m.ob.symm X)
lemma braid_ob (X Y) : m.braid (m.ob X) (m.ob Y) = m.arr (Y.swap X) := by simp [braid]

variable [Fact m.Laws]

local instance tensorInst : m.cat.Tensor where
  braid := m.braid
  src_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.src_back, m.laws.src_back, m.laws.src_back, Tensor.tgt_mul, mul_ob]
  tgt_mul f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, m.laws.tgt_back, m.laws.tgt_back, m.laws.tgt_back, Tensor.src_mul, mul_ob]
  id_one := by rw [m.one_ob, ← m.laws.arr_id, Tensor.id_one, m.one_arr]
  id_mul X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [mul_ob, ← m.laws.arr_id, ← m.laws.arr_id, ← m.laws.arr_id, mul_arr, Tensor.id_mul]
  comp_mul_comp {f g h k} e e' := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    obtain ⟨k, rfl⟩ := m.arr.surjective k
    rw [m.laws.tgt_back, m.laws.src_back] at e e'
    rw [← m.laws.back_comp, ← m.laws.back_comp, mul_arr, mul_arr, mul_arr, ← m.laws.back_comp,
      Tensor.comp_mul_comp (m.ob.injective e.symm) (m.ob.injective e'.symm)]
  addMul {f g} p h := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    obtain ⟨h, rfl⟩ := m.arr.surjective h
    have pf := (m.laws.back_par ..).mp p
    rw [← m.laws.arr_add pf, mul_arr, mul_arr, mul_arr, Tensor.add_mul pf,
      m.laws.arr_add (pf.mul (.refl _))]
  braid_on X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, mul_ob, mul_ob]
    simpa only [Ob.tgt_swap, Ob.src_swap] using m.laws.arr_on (Y.swap X)
  braid_braid X Y := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    rw [braid_ob, braid_ob, ← m.laws.back_comp, Ob.swap_swap, m.laws.arr_id, mul_ob]
  braid_nat f g := by
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [m.laws.tgt_back, m.laws.tgt_back, m.laws.src_back, m.laws.src_back,
      braid_ob, braid_ob, mul_arr, mul_arr, ← m.laws.back_comp, ← m.laws.back_comp, Ob.swap_nat]
  braid_mul X Y Z := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨Y, rfl⟩ := m.ob.surjective Y
    obtain ⟨Z, rfl⟩ := m.ob.surjective Z
    rw [mul_ob, braid_ob, braid_ob, braid_ob, ← m.laws.arr_id, ← m.laws.arr_id,
      mul_arr, mul_arr, ← m.laws.back_comp, Ob.swap_mul_right]

end Monoid
end Tensor

variable [Fact m.Laws]

local instance dualAb [C.Ab] : m.cat.Ab := m.abInst
local instance dualTensor [C.Tensor] : m.cat.Tensor := m.tensorInst

local instance biInst [C.Tensor] [C.Biexact] : m.cat.Biexact where
  flat X f g h := by
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [← m.laws.arr_id, mul_arr, mul_arr, m.laws.exact_back]
    exact Biexact.flat X ((m.laws.exact_back ..).mp h)

local instance rectInst [C.Tensor] [C.Ab] [C.Biexact] : m.cat.Rectangle :=
  regRectangle _

section Charge
variable (q : C.Charge)

def price (X V) :=
  q.obj (m.ob.symm X) - q (m.orth (m.ob.symm X) V)

def charge : m.cat.Charge :=
  Charge.ofFiber (m.price q)
    (by
      intro X U V _ _
      unfold price
      rw [m.laws.orth_inf, m.laws.orth_sup]
      linear_combination -q.val (m.orth (m.ob.symm X) U) (m.orth (m.ob.symm X) V))
    (by
      intro f U _
      obtain ⟨f, rfl⟩ := m.arr.surjective f
      unfold price
      rw [m.laws.src_back, m.laws.tgt_back, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        m.laws.orth_map, m.laws.orth_inf, m.laws.orth_ker,
        q.comap, sup_comm _ f.im]
      have e := q.arr_add_ker f
      rw [Charge.arr] at e
      linear_combination -q.val f.im (m.orth f.tgt U) - e)

lemma charge_eval {X V} (h : V ≤ (m.ob X).full) :
    m.charge q V = q.obj X - q (m.orth X V) := by
  rw [charge, Charge.ofFiber_eval h, price, Equiv.symm_apply_apply]

lemma charge_perp {X U} (h : U ≤ X.full) :
    m.charge q (m.perp X U) = q.obj X - q U := by
  rw [charge_eval _ _ (m.laws.perp_le ..), m.laws.orth_perp_eq h]

end Charge

section Length
variable [C.Length]

local instance lengthInst : m.cat.Length :=
  (m.charge (Length.charge C)).toLength (Charge.mono_of_fiber _ (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.charge_eval _ (h.trans hV), m.charge_eval _ hV]
    exact sub_le_sub_left (Length.mono (m.laws.orth_anti _ h)) _))

lemma len_eval {X V} (h : V ≤ (m.ob X).full) :
    len V = X.rk - len (m.orth X V) := m.charge_eval (Length.charge C) h

lemma len_perp {X U} (h : U ≤ X.full) :
    len (m.perp X U) = X.rk - len U := m.charge_perp (Length.charge C) h

lemma len_arr (f : C.Arr) : len (m.arr f) = len f := by
  rw [← Arr.len_im, ← m.laws.perp_ker, len_perp _ f.ker_le_full, ← f.len_add_ker]
  abel

local instance rankedInst [C.Ranked] : m.cat.Ranked :=
  Ranked.ofFiber (by
    intro X U V h hV
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    rw [m.len_eval (h.le.trans hV), m.len_eval hV]
    exact sub_lt_sub_left (Ranked.strict <| lt_of_le_not_ge (m.laws.orth_anti _ h.le)
      (mt (m.laws.orth_le_orth_iff hV).mp h.not_ge)) _)

lemma dist_perp {X U U'} (h : U ≤ X.full) (h' : U' ≤ X.full) :
    dist (m.perp X U) (m.perp X U') = dist U U' := by
  simp only [Cut.dist_eq, d1, gap]
  rw [inf_comm (m.perp X U'), ← m.laws.perp_sup, inf_comm U' U, m.len_perp h,
    m.len_perp h', m.len_perp (sup_le h h')]
  linear_combination 2 * len_val U U'

local instance completeInst [C.Complete] : m.cat.Complete :=
  Complete.ofFiber (by
    intro X
    obtain ⟨X, rfl⟩ := m.ob.surjective X
    let f (U : Set.Iic X.full) := m.perp X U
    have iso : Isometry f :=
      Isometry.of_dist_eq fun U U' ↦ m.dist_perp U.prop U'.prop
    have := Complete.complete X.full
    have r : Set.range f = Set.Iic (m.ob X).full :=
      Set.Subset.antisymm
        (Set.range_subset_iff.mpr fun _ => m.laws.perp_le ..)
        (fun V h => ⟨⟨_, m.laws.orth_le X V⟩, m.laws.perp_orth_eq h⟩)
    exact r ▸ iso.isUniformInducing.isComplete_range)

local instance prodInst [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.ProductLength] :
    m.cat.ProductLength := by
  refine ProductLength.ofArr ?_ ?_
  · rw [m.one_arr, m.len_arr, Arr.len_one]
  · intro f g
    obtain ⟨f, rfl⟩ := m.arr.surjective f
    obtain ⟨g, rfl⟩ := m.arr.surjective g
    rw [mul_arr, len_arr, len_arr, len_arr, Arr.len_mul]

end Length

def kit : BackKit C where
  toMirror := m
  ab := m.abInst
  tens := m.tensorInst
  rect := m.rectInst
  bi := m.biInst
  charge := m.charge
  length := m.lengthInst
  ranked := m.rankedInst
  complete := m.completeInst
  prod := m.prodInst

theorem kit_laws : m.kit.Laws where
  toLaws := m.laws
  arr_incl := m.arr_incl
  arr_proj := m.arr_proj
  ob_one := m.one_ob.symm
  ob_mul X Y := (m.mul_ob X Y).symm
  arr_mul f g := (m.mul_arr f g).symm
  arr_swap X Y := (m.braid_ob Y X).symm
  charge_perp := m.charge_perp
  len_perp := m.len_perp

end Mirror

end
end Conjectures.Bsd.MegaC14C15.Sheet

theorem ReadingBoundary.back_available : BackAPI := by
  have hm : Conjectures.Bsd.MegaC14C15.Sheet.MirrorExists := by
    constructor
    intro C
    obtain ⟨D, ob, arr, perp, orth, h⟩ := WavebC14BackRulesAux.mirrorBase C
    exact ⟨⟨D, ob, arr, perp, orth⟩,
      { arr_on := h.arr_on
        ob_zero := h.ob_zero
        ob_plus := h.ob_plus
        arr_id := h.arr_id
        arr_comp := h.arr_comp
        arr_add := h.arr_add
        arr_fst := h.arr_fst
        arr_snd := h.arr_snd
        perp_le := h.perp_le
        orth_le := h.orth_le
        perp_orth := h.perp_orth
        orth_perp := h.orth_perp
        perp_anti := h.perp_anti
        orth_anti := h.orth_anti
        perp_comap := h.perp_comap }⟩

  refine ⟨fun C => (BackKit.pick C).property ?_⟩
  obtain ⟨m,h⟩ := @MirrorExists.mirror hm C
  let : Fact m.Laws := ⟨h⟩
  exact ⟨_, m.kit_laws⟩
