import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetLengths

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M04b_MissingDefs and M05_SliceNarrow.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Slice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

variable {C : Sheet}

namespace Slice

structure Valid (s : C.Slice) : Prop where
  i : (Arr.On (s.i) (s.mid) (s.host))
  p : (Arr.On (s.p) (s.mid) (s.obj))
  mono : s.i.Mono
  epi : s.p.Epi

def pull (s : C.Slice) (V : C.Cut) : C.Cut := s.i.map (s.p.comap V)

def push (s : C.Slice) (U : C.Cut) : C.Cut := s.p.map (s.i.comap U)

def lo (s : C.Slice) : C.Cut := s.pull ⊥
def hi (s : C.Slice) : C.Cut := s.i.im

def Rel (s : C.Slice) (x y : C.El) : Prop :=
  ∃ z ∈ s.mid.full, s.i z = x ∧ s.p z = y

structure Span (s t : C.Slice) (f : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Arr.On (f) (s.host) (t.host))
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Arr.On (f) (s.host) (t.host))
  obj : (Arr.On (g) (s.obj) (t.obj))
  sq : ∃ h : C.Arr, ((Arr.On (h) (s.mid) (t.mid))) ∧
    (Arr.comp (f) (s.i)) = (Arr.comp (t.i) (h)) ∧ (Arr.comp (g) (s.p)) = (Arr.comp (t.p) (h))

noncomputable def actChoice (s t : C.Slice) (f : C.Arr) : {g // (∃ g, Over s t f g) → Over s t f g} := by
  classical
  exact if h : ∃ g, Over s t f g then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s.obj.zero t.obj, fun hyp => (h hyp).elim⟩

def act (s t : C.Slice) (f : C.Arr) : C.Arr := (actChoice s t f).1

structure Same (s t : C.Slice) : Prop where
  src : s.Valid
  tgt : t.Valid
  host : s.host = t.host
  obj : s.obj = t.obj
  rel : s.Rel = t.Rel

structure Flatten (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel (x z) : u.Rel x z ↔ ∃ y, s.Rel x y ∧ t.Rel y z

noncomputable def compositeChoice (s t : C.Slice) : {u // (∃ u, Flatten s t u) → Flatten s t u} := by
  classical
  exact if h : ∃ u, Flatten s t u then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s, fun hyp => (h hyp).elim⟩

def compositeCore (s t : C.Slice) : C.Slice := (compositeChoice s t).1

def thenDo (s t : C.Slice) : C.Slice :=
  { compositeCore s t with host := s.host, obj := t.obj }

theorem flatten_thenDo_of_exists {s t : C.Slice} (h : ∃ u, Flatten s t u) :
    Flatten s t (s.thenDo t) := by
  have hc : Flatten s t (compositeCore s t) := by
    exact (compositeChoice s t).2 h
  have e : s.thenDo t = compositeCore s t := by
    unfold thenDo
    generalize compositeCore s t = c at *
    rw [←hc.host, ←hc.obj]
  exact e.symm ▸ hc

instance : HasPlus C.Slice where
  plus s t := ⟨(HasPlus.plus (s.host) (t.host)), (HasPlus.plus (s.mid) (t.mid)), (HasPlus.plus (s.obj) (t.obj)), (HasPlus.plus (s.i) (t.i)), (HasPlus.plus (s.p) (t.p))⟩

end Slice

def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Slice

theorem pull_mono (s : C.Slice) (h : U ≤ V) : s.pull U ≤ s.pull V :=
  s.i.map_mono (s.p.comap_mono h)

theorem push_mono (s : C.Slice) (h : U ≤ V) : s.push U ≤ s.push V :=
  s.p.map_mono (s.i.comap_mono h)

@[simp] theorem pull_bot (s : C.Slice) : s.pull ⊥ = s.lo := rfl

theorem lo_le_pull (s : C.Slice) (U : C.Cut) : s.lo ≤ s.pull U := s.pull_mono bot_le

theorem pull_le_hi (s : C.Slice) (U : C.Cut) : s.pull U ≤ s.hi := s.i.map_le_im _

theorem lo_le_hi (s : C.Slice) : s.lo ≤ s.hi := s.pull_le_hi ⊥

theorem lo_eq (s : C.Slice) : s.lo = s.i.map s.p.ker := rfl

theorem hi_eq (s : C.Slice) : s.hi = s.i.im := rfl

theorem push_sup (s : C.Slice) (hV : V ≤ s.hi) (U : C.Cut) : s.push (U ⊔ V) = s.push U ⊔ s.push V := by
  rw [push, s.i.comap_sup hV, Arr.map_sup]; rfl

theorem Rel.hi (h : s.Rel x y) : x ∈ s.hi := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact s.i.apply_mem_im _

theorem rel_zero (s : C.Slice) : s.Rel 0 0 :=
  ⟨0, Cut.zero_mem _, map_zero _, map_zero _⟩

theorem Rel.add {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x + x') (y + y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z + z'), Cut.add_mem _ hz hz', map_add _ _ _, map_add _ _ _⟩

theorem Rel.neg (h : s.Rel x y) :
    s.Rel (-x) (-y) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(-z), Cut.neg_mem _ hz, map_neg _ _, map_neg _ _⟩

theorem Rel.sub {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x - x') (y - y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z - z'), Cut.sub_mem _ hz hz', map_sub _ _ _, map_sub _ _ _⟩

theorem rel_of_mem (hz : x ∈ s.mid.full) : s.Rel (s.i x) (s.p x) :=
  ⟨x, hz, rfl, rfl⟩

namespace Valid

variable (h : s.Valid)
include h

theorem hi_le : s.hi ≤ s.host.full := by
  rw [← h.i.tgt]
  exact s.i.im_le_full

theorem lo_le : s.lo ≤ s.host.full := s.lo_le_hi.trans h.hi_le

theorem pull_le (U : C.Cut) : s.pull U ≤ s.host.full := (s.pull_le_hi _).trans h.hi_le

theorem push_le (U : C.Cut) : s.push U ≤ s.obj.full := by
  rw [← h.p.tgt]
  exact s.p.map_le_full _

theorem p_src : s.p.src = s.i.src := h.p.src.trans h.i.src.symm

theorem pull_full : s.pull s.obj.full = s.hi := by
  rw [pull, Arr.comap_full h.p.tgt, h.p_src]; rfl

theorem pull_inf_full (U : C.Cut) : s.pull (U ⊓ s.obj.full) = s.pull U := by
  rw [pull, ← h.p.tgt, Arr.comap_inf_tgt]; rfl

theorem pull_inf (U V : C.Cut) : s.pull (U ⊓ V) = s.pull U ⊓ s.pull V := by
  rw [pull, Arr.comap_inf, h.mono.map_inf]; rfl

theorem pull_sup (U V : C.Cut) : s.pull (U ⊔ V) = s.pull U ⊔ s.pull V := by
  rw [pull, h.epi.comap_sup, Arr.map_sup]; rfl

theorem push_inf_hi (U : C.Cut) : s.push (U ⊓ s.hi) = s.push U := by
  rw [push, Arr.comap_inf, hi, Arr.comap_im, ← h.p_src, Arr.map_inf_src]; rfl

theorem comap_pull (U : C.Cut) : s.i.comap (s.pull U) = s.p.comap U := by
  apply h.mono.comap_map
  rw [← h.p_src]; exact s.p.comap_le_full _

theorem comap_lo : s.i.comap s.lo = s.p.ker := h.comap_pull ⊥

theorem push_inf (hV : s.lo ≤ V) (U : C.Cut) : s.push (U ⊓ V) = s.push U ⊓ s.push V := by
  have hl : s.p.ker ≤ s.i.comap V := h.comap_lo ▸ s.i.comap_mono hV
  rw [push, Arr.comap_inf, Arr.map_inf hl]; rfl

theorem pull_push' (U : C.Cut) : s.pull (s.push U) = U ⊓ s.hi ⊔ s.lo := by
  rw [pull, push, Arr.comap_map, Arr.map_sup, h.p_src, Arr.map_inf_src, Arr.map_comap,
    inf_comm, sup_comm]; rfl

theorem pull_push (hl : s.lo ≤ U) (hu : U ≤ s.hi) : s.pull (s.push U) = U := by
  rw [h.pull_push', inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_pull' (U : C.Cut) : s.push (s.pull U) = U ⊓ s.obj.full := by
  rw [push, h.comap_pull, Arr.map_comap, h.epi.im, h.p.tgt, inf_comm]

theorem push_pull (hu : U ≤ s.obj.full) : s.push (s.pull U) = U := by
  rw [h.push_pull', inf_eq_left.mpr hu]

theorem pull_le_pull_iff (hu : U ≤ s.obj.full) : s.pull U ≤ s.pull V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, s.pull_mono⟩
  have H := s.push_mono hle
  rwa [h.push_pull hu, h.push_pull', le_inf_iff, and_iff_left hu] at H

theorem pull_inj (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    s.pull U = s.pull V ↔ U = V := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hu, h.pull_le_pull_iff hv, ← le_antisymm_iff]

theorem push_lo : s.push s.lo = ⊥ := h.push_pull bot_le

theorem push_bot : s.push ⊥ = ⊥ :=
  bot_unique ((s.push_mono bot_le).trans h.push_lo.le)

theorem push_hi : s.push s.hi = s.obj.full := h.pull_full ▸ h.push_pull le_rfl

theorem push_full : s.push s.host.full = s.obj.full := by
  rw [← h.push_inf_hi, inf_eq_right.mpr h.hi_le, h.push_hi]

theorem push_sup_lo (U : C.Cut) : s.push (U ⊔ s.lo) = s.push U := by
  rw [s.push_sup s.lo_le_hi, h.push_lo, sup_bot_eq]

theorem push_le_iff (hu : U ≤ s.hi) : s.push U ≤ V ↔ U ≤ s.pull V := by
  rw [← h.pull_le_pull_iff (h.push_le _), h.pull_push', inf_eq_left.mpr hu, sup_le_iff,
      and_iff_left (s.lo_le_pull V)]

theorem push_eq_bot_iff (hu : U ≤ s.hi) : s.push U = ⊥ ↔ U ≤ s.lo := by
  rw [← le_bot_iff, h.push_le_iff hu, pull_bot]

theorem push_le_push_iff (hu : U ≤ s.hi) (hl : s.lo ≤ V) :
    s.push U ≤ s.push V ↔ U ≤ V := by
  rw [h.push_le_iff hu, h.pull_push',
      sup_eq_left.mpr (le_inf hl s.lo_le_hi), le_inf_iff, and_iff_left hu]

theorem push_inj (lu : s.lo ≤ U) (hu : U ≤ s.hi) (lv : s.lo ≤ V) (hv : V ≤ s.hi) :
    s.push U = s.push V ↔ U = V := by
  rw [le_antisymm_iff, h.push_le_push_iff hu lv, h.push_le_push_iff hv lu, ← le_antisymm_iff]

theorem rel (z : C.El) : s.Rel (s.i z) (s.p z) :=
  ⟨s.mid.id z, Ob.id_mem _ _, Arr.apply_id h.i.src z, Arr.apply_id h.p.src z⟩

theorem host_mem (r : s.Rel x y) : x ∈ s.host.full := h.hi_le r.hi

theorem obj_mem (r : s.Rel x y) : y ∈ s.obj.full := by
  obtain ⟨_, _, _, rfl⟩ := r
  exact h.p.apply_mem _

theorem mem_hi : x ∈ s.hi ↔ ∃ y, s.Rel x y := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, h.rel z⟩
  · rintro ⟨_, r⟩
    exact r.hi

theorem exists_rel (hy : y ∈ s.obj.full) : ∃ x, s.Rel x y := by
  obtain ⟨z, _, rfl⟩ := h.epi.surj (by rw [h.p.tgt]; exact hy)
  exact ⟨_, h.rel z⟩

theorem unique {z : C.El} (r : s.Rel x y) (r' : s.Rel x z) : y = z := by
  unfold Rel at *
  rw [← h.i.src] at r r'
  obtain ⟨_, ha, rfl, rfl⟩ := r
  obtain ⟨_, hb, e, rfl⟩ := r'
  rw [h.mono.inj hb ha e]

theorem mem_pull : x ∈ s.pull U ↔ ∃ y ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hy, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.p.src]; exact hz, hy⟩, rfl⟩

theorem mem_push : y ∈ s.push U ↔ ∃ x ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hx, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.i.src]; exact hz, hx⟩, rfl⟩

theorem mem_lo : x ∈ s.lo ↔ s.Rel x 0 := by
  simp only [lo, h.mem_pull, Cut.mem_bot, exists_eq_left]

theorem mem_pull_iff (r : s.Rel x y) : x ∈ s.pull U ↔ y ∈ U := by
  rw [h.mem_pull]
  refine ⟨?_, fun hy => ⟨_, hy, r⟩⟩
  rintro ⟨z, hz, r'⟩
  rwa [h.unique r r']

theorem mem_push_iff (r : s.Rel x y) (hlo : s.lo ≤ U) : y ∈ s.push U ↔ x ∈ U := by
  rw [← h.mem_pull_iff r, h.pull_push', sup_eq_left.mpr (le_inf hlo s.lo_le_hi),
    Cut.mem_inf, and_iff_left r.hi]

theorem mem_lo_iff (r : s.Rel x y) : x ∈ s.lo ↔ y = 0 := h.mem_pull_iff r

theorem sub_mem_lo_iff {x' y' : C.El} (r : s.Rel x y) (r' : s.Rel x' y') :
    x - x' ∈ s.lo ↔ y = y' := by
  rw [h.mem_lo_iff (r.sub r'), sub_eq_zero]

end Valid
end Slice

namespace Ob
open Slice

@[simp] theorem host_whole (X : C.Ob) :
    (X.whole).host = X := rfl

@[simp] theorem mid_whole (X : C.Ob) :
    (X.whole).mid = X := rfl

@[simp] theorem obj_whole (X : C.Ob) :
    (X.whole).obj = X := rfl

@[simp] theorem i_whole (X : C.Ob) :
    (X.whole).i = X.id := rfl

@[simp] theorem p_whole (X : C.Ob) :
    (X.whole).p = X.id := rfl

@[simp] theorem valid_whole (X : C.Ob) : X.whole.Valid :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, X.mono_id, X.epi_id⟩

theorem rel_whole_iff : X.whole.Rel x y ↔ x = y ∧ x ∈ X.full := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    exact ⟨rfl, id_mem _ _⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, id_apply hx, id_apply hx⟩

theorem pull_whole (X : C.Ob) (U : C.Cut) : X.whole.pull U = U ⊓ X.full := by
  rw [pull, i_whole, p_whole, Arr.map_comap, im_id, inf_comm]

theorem push_whole (X : C.Ob) (U : C.Cut) : X.whole.push U = U ⊓ X.full :=
  pull_whole X U

@[simp] theorem lo_whole (X : C.Ob) : X.whole.lo = ⊥ := by rw [lo, pull_whole, bot_inf_eq]

@[simp] theorem hi_whole (X : C.Ob) : X.whole.hi = X.full := im_id X

section
variable [C.Reg]

@[simp] theorem host_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).host = X := rfl

@[simp] theorem mid_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).mid = X.sub U := rfl

@[simp] theorem obj_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).obj = X.sub U := rfl

@[simp] theorem i_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).i = X.incl U := rfl

@[simp] theorem p_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).p = (X.sub U).id := rfl

@[simp] theorem valid_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).Valid :=
  ⟨incl_on X U, ⟨rfl,rfl⟩, mono_incl X U, epi_id (X.sub U)⟩

theorem pull_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).pull V = (X.incl U).map V := by
  rw [pull, i_subSlice, p_subSlice, comap_id]
  exact Arr.map_inf_src _ _

theorem push_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).push V = (X.incl U).comap V := by
  rw [push, i_subSlice, p_subSlice, map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

@[simp] theorem lo_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).lo = ⊥ := by
  rw [lo, pull_subSlice, Arr.map_bot]

theorem hi_subSlice (h : U ≤ X.full) : (X.subSlice U).hi = U := im_incl h
end

section
variable [C.Coker]

@[simp] theorem host_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).host = X := rfl

@[simp] theorem mid_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).mid = X := rfl

@[simp] theorem obj_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).obj = X.quot U := rfl

@[simp] theorem i_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).i = X.id := rfl

@[simp] theorem p_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).p = X.proj U := rfl

@[simp] theorem valid_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).Valid :=
  ⟨⟨rfl,rfl⟩, proj_on X U, mono_id X, epi_proj X U⟩

theorem pull_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).pull V = (X.proj U).comap V := by
  rw [pull, i_quotSlice, p_quotSlice, map_id, ← show (X.proj U).src.full = X.full by simp]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem push_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).push V = (X.proj U).map V := by
  rw [push, i_quotSlice, p_quotSlice, comap_id]
  simpa only [src_proj] using Arr.map_inf_src (X.proj U) V

theorem lo_quotSlice (h : U ≤ X.full) : (X.quotSlice U).lo = U := by
  rw [lo, pull_quotSlice, Arr.comap_bot, ker_proj h]

@[simp] theorem hi_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).hi = X.full := im_id X
end

section
variable [C.Ab]

@[simp] theorem host_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).host = X := rfl

@[simp] theorem mid_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).mid = X.sub V := rfl

@[simp] theorem obj_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).obj = X.cell U V := rfl

@[simp] theorem i_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).i = X.incl V := rfl

@[simp] theorem p_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).p = X.cls U V := rfl

@[simp] theorem valid_slice (X : C.Ob) (U V : C.Cut) : (X.slice U V).Valid :=
  ⟨incl_on X V, ⟨src_cls X U V, tgt_cls X U V⟩, mono_incl X V, epi_cls X U V⟩

theorem lo_slice (h : U ≤ V) (hv : V ≤ X.full) : (X.slice U V).lo = U :=
  map_ker_cls h hv

theorem hi_slice (hv : V ≤ X.full) : (X.slice U V).hi = V := im_incl hv
end

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr}

theorem Span.exists_mid (h : Span s t f) :
    ∃ a, ((Arr.On (a) (s.mid) (t.mid))) ∧ (Arr.comp (f) (s.i)) = (Arr.comp (t.i) (a)) := by
  have hi : ((Arr.comp (f) (s.i))).im ≤ t.i.im := by rw [Arr.im_comp]; exact h.hi
  have ht : ((Arr.comp (f) (s.i))).tgt = t.i.tgt := h.arr.tgt.trans h.tgt.i.tgt.symm
  obtain ⟨a, ha, e⟩ := (Arr.exists_comp_eq_iff h.tgt.mono ht).mpr hi
  rw [Arr.src_comp, h.src.i.src, h.tgt.i.src] at ha
  exact ⟨a, ha, e.symm⟩

theorem Span.exists_over (h : Span s t f) : ∃ g, Over s t f g := by
  obtain ⟨a, ha, e⟩ := h.exists_mid
  have hs : ((Arr.comp (t.p) (a))).src = s.p.src := ha.src.trans h.src.p.src.symm
  have hv : a.map s.p.ker ≤ t.p.ker := by
    rw [← h.tgt.mono.map_le_map_iff, ← Arr.map_comp, ← e, Arr.map_comp]
    · exact h.lo
    rw [h.tgt.i.src, ← ha.tgt]
    exact Arr.map_le_full _ _
  have hk : s.p.ker ≤ ((Arr.comp (t.p) (a))).ker := by
    rw [Arr.ker_comp (ha.tgt.trans h.tgt.p.src.symm), ← Arr.map_le_iff_le_comap]
    · exact hv
    rw [ha.src, ← h.src.p.src]
    exact s.p.ker_le_full
  obtain ⟨g, hg, r⟩ := (Arr.exists_eq_comp_iff h.src.epi hs).mpr hk
  rw [h.src.p.tgt, Arr.tgt_comp, h.tgt.p.tgt] at hg
  exact ⟨g, h.src, h.tgt, h.arr, hg, a, ha, e, r⟩

theorem Span.over (h : Span s t f) : Over s t f (s.act t f) :=
  (actChoice s t f).2 h.exists_over

namespace Over

theorem rel (h : Over s t f g) (r : s.Rel x y) : t.Rel (f x) (g y) := by
  obtain ⟨a, ha, e₁, e₂⟩ := h.sq
  obtain ⟨z, _, rfl, rfl⟩ := r
  exact ⟨a z, ha.apply_mem _, Arr.congr_apply e₁.symm z, Arr.congr_apply e₂.symm z⟩

theorem unique (h : Over s t f g) (h' : Over s t f g') : g = g' := by
  apply h.obj.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := h.src.exists_rel hy
  exact h.tgt.unique (h.rel r) (h'.rel r)

end Over

private theorem span_of_rel (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f) (s.host) (t.host)))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Span s t f := by
  refine ⟨hs, ht, hf, Arr.map_le_iff.mpr ?_, Arr.map_le_iff.mpr ?_⟩
  · intro x hx
    rw [ht.mem_lo, ← map_zero g.run]
    exact h _ _ (hs.mem_lo.mp hx)
  · intro x hx
    obtain ⟨_, r⟩ := hs.mem_hi.mp hx
    exact (h _ _ r).hi

theorem Over.span (h : Over s t f g) : Span s t f :=
  span_of_rel (g := g) h.src h.tgt h.arr fun _ _ => h.rel

theorem Over.act (h : Over s t f g) : s.act t f = g := h.span.over.unique h

theorem Valid.over (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f) (s.host) (t.host)))
    (hg : (Arr.On (g) (s.obj) (t.obj)))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Over s t f g := by
  obtain ⟨g', h'⟩ := (span_of_rel hs ht hf h).exists_over
  suffices g = g' by rwa [this]
  apply hg.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := hs.exists_rel hy
  exact ht.unique (h _ _ r) (h'.rel r)

theorem Valid.over_id (hs : s.Valid) : Over s s s.host.id s.obj.id :=
  hs.over hs ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x y r => by
    rwa [Ob.id_apply (hs.host_mem r), Ob.id_apply (hs.obj_mem r)]

theorem Valid.over_zero (hs : s.Valid) (ht : t.Valid) :
    Over s t (s.host.zero t.host) (s.obj.zero t.obj) :=
  hs.over ht ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ _ => t.rel_zero

theorem Over.comp (h' : Over t u f' g') (h : Over s t f g) : Over s u ((Arr.comp (f') (f))) ((Arr.comp (g') (g))) :=
  h.src.over h'.tgt (h'.arr.comp h.arr) (h'.obj.comp h.obj) fun _ _ r => h'.rel (h.rel r)

theorem Over.neg (h : Over s t f g) : Over s t (-f) (-g) :=
  h.src.over h.tgt h.arr.neg h.obj.neg fun _ _ r => (h.rel r).neg

theorem Over.add (h : Over s t f g) (h' : Over s t f' g') : Over s t (f+f') (g+g') := by
  refine h.src.over h.tgt ⟨h.arr.src,h.arr.tgt⟩ ⟨h.obj.src,h.obj.tgt⟩ fun _ _ r => ?_
  rw [Arr.add_apply (h.arr.par h'.arr), Arr.add_apply (h.obj.par h'.obj)]
  exact (h.rel r).add (h'.rel r)

theorem Over.sub (h : Over s t f g) (h' : Over s t f' g') : Over s t (f-f') (g-g') :=
  h.add h'.neg

theorem over_whole (h : (Arr.On (f) (X) (Y))) : Over X.whole Y.whole f f := by
  refine X.valid_whole.over Y.valid_whole h h fun _ _ r => ?_
  rw [Ob.rel_whole_iff] at *
  exact ⟨by rw [r.1], h.apply_mem _⟩

theorem Valid.over_mid (h : s.Valid) : Over s.mid.whole s s.i s.p := by
  refine s.mid.valid_whole.over h h.i h.p fun _ _ r => ?_
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  exact h.rel _

namespace Over

variable (h : Over s t f g)
include h

theorem map_push (hu : U ≤ s.hi) : g.map (s.push U) = t.push (f.map U) := by
  apply Cut.ext
  intro y
  rw [Arr.mem_map, h.tgt.mem_push]
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, hx, r⟩ := h.src.mem_push.mp hx
    exact ⟨f x, f.mem_map_of_mem hx, h.rel r⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, r⟩
    obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hu hx)
    exact ⟨z, h.src.mem_push.mpr ⟨x, hx, rz⟩, h.tgt.unique (h.rel rz) r⟩

theorem map_eq_push (U : C.Cut) : g.map U = t.push (f.map (s.pull U)) := by
  rw [← h.map_push (s.pull_le_hi _), h.src.push_pull', ← h.obj.src, Arr.map_inf_src]

theorem map_le_iff : g.map U ≤ V ↔ f.map (s.pull U) ≤ t.pull V := by
  rw [h.map_eq_push, h.tgt.push_le_iff ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem im : g.im = t.push (f.map s.hi) := by
  rw [Arr.im, h.map_eq_push, h.obj.src, h.src.pull_full]

theorem pull_map (U : C.Cut) : t.pull (g.map U) = f.map (s.pull U) ⊔ t.lo := by
  rw [h.map_eq_push, h.tgt.pull_push',
    inf_eq_left.mpr ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem pull_im : t.pull g.im = f.map s.hi ⊔ t.lo := by
  rw [h.im, h.tgt.pull_push', inf_eq_left.mpr h.span.hi]

theorem pull_comap (V : C.Cut) :
    s.pull (g.comap V) = f.comap (t.pull V) ⊓ s.hi := by
  apply Cut.ext
  intro x
  rw [h.src.mem_pull, Cut.mem_inf, Arr.mem_comap, h.arr.src]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, r⟩
    exact ⟨⟨h.src.host_mem r, (h.tgt.mem_pull_iff (h.rel r)).mpr hy⟩, r.hi⟩
  · rintro ⟨⟨_, hx⟩, hi⟩
    obtain ⟨y, r⟩ := h.src.mem_hi.mp hi
    have hy : y ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem r
    exact ⟨y, ⟨hy, (h.tgt.mem_pull_iff (h.rel r)).mp hx⟩, r⟩

theorem comap_eq_push (V : C.Cut) : g.comap V = s.push (f.comap (t.pull V)) := by
  have hu : g.comap V ≤ s.obj.full := by rw [← h.obj.src]; exact g.comap_le_full V
  rw [← h.src.push_pull hu, h.pull_comap, h.src.push_inf_hi]

theorem pull_ker : s.pull g.ker = f.comap t.lo ⊓ s.hi := h.pull_comap ⊥

theorem ker : g.ker = s.push (f.comap t.lo) := h.comap_eq_push ⊥

theorem mono_iff : g.Mono ↔ f.comap t.lo ⊓ s.hi ≤ s.lo := by
  have hu : g.ker ≤ s.obj.full := by rw [← h.obj.src]; exact g.ker_le_full
  rw [Arr.Mono, ← le_bot_iff, ← h.src.pull_le_pull_iff hu, h.pull_ker, pull_bot]

theorem epi_iff : g.Epi ↔ t.hi ≤ f.map s.hi ⊔ t.lo := by
  rw [Arr.Epi, le_antisymm_iff, and_iff_right g.im_le_full, h.obj.tgt,
    ← h.tgt.pull_le_pull_iff le_rfl, h.pull_im, h.tgt.pull_full]

theorem zero_iff : g = s.obj.zero t.obj ↔ f.map s.hi ≤ t.lo := by
  rw [Arr.eq_zero_iff_im h.obj, h.im, h.tgt.push_eq_bot_iff h.span.hi]

theorem iso (m : f.Mono) (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    g.Iso := by
  constructor
  · rw [h.mono_iff, ← lo, m.comap_map]
    · exact inf_le_left
    rw [h.arr.src]; exact h.src.lo_le
  · rw [h.epi_iff, hi]
    exact le_sup_left

end Over

theorem Valid.span_id (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo ≤ t.lo) (hi : s.hi ≤ t.hi) : Span s t s.host.id := by
  refine ⟨hs, ht, ⟨rfl,e⟩, ?_, ?_⟩
  · rwa [Ob.map_id, inf_eq_left.mpr hs.lo_le]
  · rwa [Ob.map_id, inf_eq_left.mpr hs.hi_le]

namespace Over

variable (h : Over s t X.id g)
include h

theorem host_src : X = s.host := h.arr.src

theorem host_tgt : X = t.host := h.arr.tgt

theorem lo : s.lo ≤ t.lo := by
  have e := h.span.lo
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.lo_le] at e

theorem hi : s.hi ≤ t.hi := by
  have e := h.span.hi
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le] at e

theorem pull_map_id (U : C.Cut) : t.pull (g.map U) = s.pull U ⊔ t.lo := by
  rw [h.pull_map, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem pull_comap_id (U : C.Cut) : s.pull (g.comap U) = t.pull U ⊓ s.hi := by
  rw [h.pull_comap, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem map_eq_push_id (U : C.Cut) : g.map U = t.push (s.pull U) := by
  rw [h.map_eq_push, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem comap_eq_push_id (U : C.Cut) : g.comap U = s.push (t.pull U) := by
  rw [h.comap_eq_push, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem im_id : g.im = t.push s.hi := by
  rw [h.im, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem ker_id : g.ker = s.push t.lo := h.comap_eq_push_id ⊥

theorem mono_id_iff : g.Mono ↔ t.lo ⊓ s.hi ≤ s.lo := by
  rw [h.mono_iff, h.host_tgt, Ob.comap_id, inf_eq_left.mpr h.tgt.lo_le]

theorem epi_id_iff : g.Epi ↔ t.hi ≤ s.hi ⊔ t.lo := by
  rw [h.epi_iff, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem mono_id (lo : s.lo = t.lo) : g.Mono :=
  h.mono_id_iff.mpr (inf_le_left.trans lo.ge)

theorem epi_id (hi : s.hi = t.hi) : g.Epi :=
  h.epi_id_iff.mpr (hi.ge.trans le_sup_left)

theorem iso_id (lo : s.lo = t.lo) (hi : s.hi = t.hi) : g.Iso :=
  ⟨h.mono_id lo, h.epi_id hi⟩

theorem exact (k : Over t u Y.id g') (mid : s.hi = u.lo) : Exact g g' := by
  refine ⟨h.obj.tgt.trans k.obj.src.symm, ?_⟩
  rw [h.im_id, k.ker_id, mid]

theorem shortExact (k : Over t u Y.id g') (lo : s.lo = t.lo) (mid : s.hi = u.lo)
    (hi : t.hi = u.hi) : ShortExact g g' :=
  ⟨h.exact k mid, h.mono_id lo, k.epi_id hi⟩

theorem id_comp (h' : Over u s f g') : Over u t f ((Arr.comp (g) (g'))) := by
  have e := h.comp h'
  rwa [Arr.id_comp (h'.arr.tgt.trans h.host_src.symm)] at e

end Over

theorem Over.comp_id (h : Over t u f g) (h' : Over s t X.id g') :
    Over s u f ((Arr.comp (g) (g'))) := by
  have e := h.comp h'
  rwa [Arr.comp_id (h.arr.src.trans h'.host_tgt.symm)] at e

theorem Valid.exists_over_iso (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo = t.lo) (hi : s.hi = t.hi) : ∃ g, Over s t s.host.id g ∧ g.Iso := by
  obtain ⟨g, hg⟩ := (hs.span_id ht e lo.le hi.le).exists_over
  exact ⟨g, hg, hg.iso_id lo hi⟩

theorem Valid.over_slice [C.Ab] (hs : s.Valid) :
    ∃ g, Over s (s.host.slice s.lo s.hi) s.host.id g ∧ g.Iso :=
  hs.exists_over_iso (Ob.valid_slice _ _ _) rfl
    (Ob.lo_slice s.lo_le_hi hs.hi_le).symm (Ob.hi_slice hs.hi_le).symm

theorem Span.comp (h' : Span t u f') (h : Span s t f) : Span s u ((Arr.comp (f') (f))) :=
  (h'.over.comp h.over).span

theorem Span.act_comp (h' : Span t u f') (h : Span s t f) :
    s.act u ((Arr.comp (f') (f))) = (Arr.comp (t.act u f') (s.act t f)) :=
  (h'.over.comp h.over).act

theorem Valid.same (h : s.Valid) : Same s s := ⟨h,h,rfl,rfl,rfl⟩

namespace Same

theorem symm (h : Same s t) : Same t s :=
  ⟨h.tgt,h.src,h.host.symm,h.obj.symm,h.rel.symm⟩

theorem trans (h : Same s t) (k : Same t u) : Same s u :=
  ⟨h.src,k.tgt,h.host.trans k.host,h.obj.trans k.obj,h.rel.trans k.rel⟩

theorem pull (h : Same s t) (U : C.Cut) : s.pull U = t.pull U := by
  exact Cut.ext fun x => by rw [h.src.mem_pull, h.tgt.mem_pull, h.rel]

theorem push (h : Same s t) (U : C.Cut) : s.push U = t.push U := by
  exact Cut.ext fun x => by rw [h.src.mem_push, h.tgt.mem_push, h.rel]

theorem lo (h : Same s t) : s.lo = t.lo := h.pull ⊥

theorem hi (h : Same s t) : s.hi = t.hi := by
  rw [← h.src.pull_full, ← h.tgt.pull_full, h.pull, h.obj]

theorem toOver (h : Same s t) : Over s t s.host.id s.obj.id := by
  refine h.src.over h.tgt ⟨rfl,h.host⟩ ⟨rfl,h.obj⟩ fun x y r => ?_
  rwa [Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r), ← h.rel]
end Same

theorem Over.replace_src (h : Over s t f g) (k : Same s u) : Over u t f g := by
  have e := h.comp_id k.symm.toOver
  rwa [Arr.comp_id (h.obj.src.trans k.obj)] at e

theorem Over.replace_tgt (h : Over s t f g) (k : Same t u) : Over s u f g := by
  have e := k.toOver.id_comp h
  rwa [Arr.id_comp h.obj.tgt] at e

theorem Over.same (h : Over s t X.id Y.id) (hi : s.hi = t.hi) : Same s t := by
  have yo : Y = s.obj := h.obj.src
  refine ⟨h.src, h.tgt, h.host_src.symm.trans h.host_tgt,
    h.obj.src.symm.trans h.obj.tgt, ?_⟩
  have fwd {x y} (r : s.Rel x y) : t.Rel x y := by
    have e := h.rel r
    rwa [h.host_src, yo, Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r)] at e
  funext x y
  apply propext
  refine ⟨fwd, fun r => ?_⟩
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hi.ge r.hi)
  exact (h.tgt.unique (fwd rz) r) ▸ rz

theorem Over.inv (h : Over s t f g) (hf : f.Iso) (hg : g.Iso)
    (hi : f.map s.hi = t.hi) : Over t s f.inv g.inv := by
  refine h.tgt.over h.src ⟨by rw [Arr.src_inv, h.arr.tgt], by rw [Arr.tgt_inv, h.arr.src]⟩
    ⟨by rw [Arr.src_inv, h.obj.tgt], by rw [Arr.tgt_inv, h.obj.src]⟩ ?_
  intro x y r
  obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp (hi.ge r.hi)
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp hx
  have hx : x ∈ f.src.full := by rw [h.arr.src]; exact h.src.host_mem rz
  have hz : z ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem rz
  rwa [hf.inv_apply_apply hx, h.tgt.unique r (h.rel rz), hg.inv_apply_apply hz]

theorem Over.inv_id (h : Over s t X.id g) (hg : g.Iso)
    (hi : s.hi = t.hi) : Over t s X.id g.inv := by
  have e : X.id.inv = X.id :=
    X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  rw [← e]
  apply h.inv X.iso_id hg
  rwa [Ob.map_id, h.host_src, inf_eq_left.mpr h.src.hi_le]

end Conjectures.Bsd.SeedC03.Sheet.Slice

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Valid
variable (h : s.Valid) (q : C.Charge)
include h

theorem charge_pull (hu : U ≤ s.obj.full) : q (s.pull U) = q U + q s.lo := by
  rw [pull, lo_eq, q.map_mono_arr h.mono, q.map_mono_arr h.mono, q.comap, h.epi.im,
      h.p.tgt, inf_eq_right.mpr hu]
  · rw [← h.p_src]; exact s.p.ker_le_full
  · rw [← h.p_src]; exact s.p.comap_le_full _

theorem charge_obj : q.obj s.obj = q s.hi - q s.lo := by
  rw [← h.pull_full,h.charge_pull q le_rfl,add_sub_cancel_right,q.full]

theorem charge_mid : q.obj s.mid = q s.hi := by
  rw [hi,q.im,q.arr_mono h.mono,h.i.src]

theorem charge_gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    q.gap (s.pull U) (s.pull V) = q.gap U V := by
  rw [Charge.gap,Charge.gap,← h.pull_inf,h.charge_pull q hu,
    h.charge_pull q (inf_le_left.trans hu), add_sub_add_right_eq_sub]

theorem charge_push (hu : U ≤ s.hi) : q (s.push U) = q.gap U s.lo := by
  rw [q.gap_eq_sup, ← inf_eq_left.mpr hu, ← h.pull_push',
    h.charge_pull q (h.push_le _), add_sub_cancel_right, inf_eq_left.mpr hu]

theorem charge_gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    q.gap (s.push U) V = q.gap U (s.pull V) := by
  rw [← h.charge_gap_pull q (h.push_le _), h.pull_push', inf_eq_left.mpr hu,
    q.gap_eq_sup,q.gap_eq_sup,sup_assoc,sup_eq_right.mpr (s.lo_le_pull _)]

variable [C.Length]

theorem rk_obj : s.obj.rk = len s.hi - len s.lo :=
  h.charge_obj (Length.charge C)

theorem rk_mid : s.mid.rk = len s.hi := h.charge_mid (Length.charge C)

theorem rk_mid_le : s.mid.rk ≤ s.host.rk := h.rk_mid ▸ len_mono h.hi_le

theorem rk_obj_le : s.obj.rk ≤ s.host.rk := by
  rw [h.rk_obj]
  exact (sub_le_self _ s.lo.len_nonneg).trans (len_mono h.hi_le)

theorem len_pull (hu : U ≤ s.obj.full) : len (s.pull U) = len U + len s.lo :=
  h.charge_pull (Length.charge C) hu

theorem gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    gap (s.pull U) (s.pull V) = gap U V :=
  h.charge_gap_pull (Length.charge C) hu V

theorem dist_pull (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    dist (s.pull U) (s.pull V) = dist U V := by
  rw [Cut.dist_eq, Cut.dist_eq, d1,d1,h.gap_pull hu,h.gap_pull hv]

theorem len_push (hu : U ≤ s.hi) : len (s.push U) = gap U s.lo :=
  h.charge_push (Length.charge C) hu

theorem gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    gap (s.push U) V = gap U (s.pull V) :=
  h.charge_gap_push (Length.charge C) hu V

end Valid
variable [C.Length]

theorem gap_pull_le (s : C.Slice) (U V : C.Cut) :
    gap (s.pull U) (s.pull V) ≤ gap U V :=
  (s.i.gap_map_le _ _).trans (s.p.gap_comap_le U V)

theorem dist_pull_le (s : C.Slice) (U V : C.Cut) :
    dist (s.pull U) (s.pull V) ≤ dist U V :=
  (s.i.dist_map_le _ _).trans (s.p.dist_comap_le U V)

theorem lipschitz_pull (s : C.Slice) : LipschitzWith 1 s.pull :=
  .of_dist_le_mul fun x y => by simpa using s.dist_pull_le x y

theorem continuous_pull (s : C.Slice) : Continuous s.pull := s.lipschitz_pull.continuous

theorem gap_push_le (s : C.Slice) (U V : C.Cut) :
    gap (s.push U) (s.push V) ≤ gap U V :=
  (s.p.gap_map_le _ _).trans (s.i.gap_comap_le U V)

theorem dist_push_le (s : C.Slice) (U V : C.Cut) :
    dist (s.push U) (s.push V) ≤ dist U V :=
  (s.p.dist_map_le _ _).trans (s.i.dist_comap_le U V)

theorem lipschitz_push (s : C.Slice) : LipschitzWith 1 s.push :=
  .of_dist_le_mul fun x y => by simpa using s.dist_push_le x y

theorem continuous_push (s : C.Slice) : Continuous s.push := s.lipschitz_push.continuous

theorem Over.len_eq (h : Over s t f g) : len g = gap (f.map s.hi) t.lo := by
  rw [← Arr.len_im,h.im,h.tgt.len_push h.span.hi]

theorem Over.len_id (h : Over s t X.id g) : len g = gap s.hi t.lo := by
  rw [h.len_eq,h.host_src,Ob.map_id,inf_eq_left.mpr h.src.hi_le]

theorem Over.src_sub_len (h : Over s t X.id g) :
    s.obj.rk - len g ≤ gap t.lo s.lo := by
  rw [h.src.rk_obj, ← gap_of_ge s.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

theorem Over.tgt_sub_len (h : Over s t X.id g) :
    t.obj.rk - len g ≤ gap t.hi s.hi := by
  rw [h.tgt.rk_obj, ← gap_of_ge t.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add.mpr (gap_triangle ..)

theorem Valid.rk_sub (hs : s.Valid) (ht : t.Valid) :
    s.obj.rk - t.obj.rk ≤ gap s.hi t.hi + gap t.lo s.lo := by
  rw [hs.rk_obj,ht.rk_obj,sub_sub_sub_comm]
  rw [sub_eq_add_neg,neg_sub]
  exact add_le_add (sub_le_gap _ _) (sub_le_gap _ _)

theorem Valid.dist_rk (hs : s.Valid) (ht : t.Valid) :
    dist s.obj.rk t.obj.rk ≤ dist s.hi t.hi + dist s.lo t.lo := by
  rw [hs.rk_obj,ht.rk_obj]
  rw [Real.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (abs_sub_le_d1 ..) (abs_sub_le_d1 ..))

end Conjectures.Bsd.SeedC03.Sheet.Slice

end
