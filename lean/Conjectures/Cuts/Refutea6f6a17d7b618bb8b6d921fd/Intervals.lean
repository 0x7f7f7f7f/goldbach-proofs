import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Tiles

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Abel.Class -/
noncomputable section FromCatAbelClass

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I : Tile C}
variable {j : C.Map D} [j.PP] {x y : D.El}

namespace Window

open Classical in

def cls (A : Window j I) (x : D.El) : D.El :=
  if h : x ∈ A.hi then (A.valid.mem_hi.mp h).choose else 0

variable (A : Window j I)

lemma rel_cls (hx : x ∈ j.cut I.hi) : A.Rel x (A.cls x) := by
  rw [← A.eq_hi] at hx
  unfold cls
  rw [dite_eq_left hx]
  exact Exists.choose_spec _

lemma of_rel (r : A.Rel x y) : x ∈ j.cut I.hi ∧ A.cls x = y := by
  have h := A.eq_hi ▸ r.hi
  exact ⟨h, A.valid.unique (A.rel_cls h) r⟩

lemma cls_i (x) : A.cls (A.i x) = A.p x :=
  (A.of_rel (A.valid.rel x)).2

lemma surj (hx : x ∈ A.obj.full) : ∃ y ∈ j.cut I.hi, A.cls y = x := by
  obtain ⟨y, r⟩ := A.valid.exists_rel hx
  exact ⟨y, A.of_rel r⟩

lemma mem (hx : x ∈ j.cut I.hi) : A.cls x ∈ A.obj.full :=
  A.valid.obj_mem (A.rel_cls hx)

lemma add (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    A.cls (x + y) = A.cls x + A.cls y :=
  (A.of_rel ((A.rel_cls hx).add (A.rel_cls hy))).2

lemma ker (hx : x ∈ j.cut I.hi) : A.cls x = 0 ↔ x ∈ j.cut I.lo := by
  rw [← A.eq_lo]
  exact (A.valid.mem_lo_iff (A.rel_cls hx)).symm

lemma sub_lo (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    x - y ∈ j.cut I.lo ↔ A.cls x = A.cls y := by
  rw [← A.eq_lo]
  exact A.valid.sub_mem_lo_iff (A.rel_cls hx) (A.rel_cls hy)

lemma mem_pull {U : D.Cut} (hx : x ∈ j.cut I.hi) :
    x ∈ A.pull U ↔ A.cls x ∈ U :=
  A.valid.mem_pull_iff (A.rel_cls hx)

lemma pull_hi (U : D.Cut) : A.pull U ≤ j.cut I.hi :=
  A.eq_hi ▸ A.pull_le_hi U

lemma pull_lo (U : D.Cut) : j.cut I.lo ≤ A.pull U :=
  A.eq_lo ▸ A.lo_le_pull U

lemma full_cls {X : C.Ob} (d : j.Dom X) (hx : x ∈ (j.ob X).full) :
    (full j X d).cls x = x :=
  ((full j X d).of_rel (rel_whole_iff.mpr ⟨rfl, hx⟩)).2

lemma full_pull {X : C.Ob} (d : j.Dom X) {U : D.Cut} (hu : U ≤ (j.ob X).full) :
    (full j X d).pull U = U :=
  (pull_whole (j.ob X) U).trans (inf_eq_left.mpr hu)

def canon [D.Ab] (d : j.Dom I.X) : Window j I where
  toSlice := (j.ob I.X).slice (j.cut I.lo) (j.cut I.hi)
  dom := d
  valid := valid_slice ..
  eq_host := rfl
  eq_hi := hi_slice (j.cut_le_full d I.bound)
  eq_lo := lo_slice (j.cut_mono I.led) (j.cut_le_full d I.bound)

end Window

lemma reflect_eq [j.Reflects] {X : C.Ob} (d : j.Dom X)
    {U V} (hu : U ≤ X.full) (hv : V ≤ X.full) (e : j.cut U = j.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of d hu hv (le_of_eq e))
    (Map.Reflects.le_of d hv hu (le_of_eq e.symm))

lemma has_window (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (X : D.Ob) :
    ∃ I, ∃ A : Window j I, A.obj = X := by
  obtain ⟨Y, d, P, i, p, hi, mi, hp, ep⟩ := j.presents X
  let s : Slice D := {host := j.ob Y, obj := X, mid := P, i := i, p := p}
  have h : s.Valid := ⟨hi, hp, mi, ep⟩
  obtain ⟨U, hu, eu⟩ := Map.CutSurj.cut_surj Y d _ h.hi_le
  obtain ⟨L, hl, el⟩ := Map.CutSurj.cut_surj Y d _ h.lo_le
  have le : L ≤ U :=
    Map.Reflects.le_of d hl hu (by rw [el,eu]; exact s.lo_le_hi)
  exact ⟨⟨Y, U, L, le, hu⟩, ⟨s, d, h, rfl, eu.symm, el.symm⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelClass

/- Cat.Abel.Test -/
noncomputable section FromCatAbelTest

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

structure Test (A : Window j I) (B : Window j J) (f : D.Arr)
    (T : Tile C) (a b : C.Arr) : Prop where
  on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)
  dom : j.Dom T.X
  left : Leg T I a
  right : Leg T J b
  eval {x : D.El} : x ∈ j.cut T.hi →
    f (A.cls (j.arr a x)) = B.cls (j.arr b x)

omit [j.PP] in
lemma arr_comp_on {X Y Z} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a X Y)) (hb : (Conjectures.Bsd.SeedC03.Sheet.Arr.On b Y Z))
    (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    j.arr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b a)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (j.arr b) (j.arr a)) :=
  j.arr_comp (ha.tgt.trans hb.src.symm) (ha.src ▸ dx) (ha.tgt ▸ dy) (hb.tgt ▸ dz)

lemma cut_map_on {X Y} {U : C.Cut} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a X Y))
    (dx : j.Dom X) (dy : j.Dom Y) (hu : U ≤ X.full) :
    j.cut (a.map U) = (j.arr a).map (j.cut U) :=
  j.cut_map (ha.src ▸ dx) (ha.tgt ▸ dy) (ha.src ▸ hu)

lemma Leg.mem (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (hx : x ∈ j.cut T.hi) : j.arr a x ∈ j.cut I.hi :=
  j.cut_mono ha.hi (by
    rw [cut_map_on ha.on dt di T.bound]
    exact mem_map_of_mem _ hx)

lemma Leg.cover (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ j.cut I.hi) :
    ∃ z ∈ j.cut T.hi, j.arr a z = x := by
  rw [← cov, cut_map_on ha.on dt di T.bound] at hx
  exact mem_map.mp hx

lemma Window.cover (A : Window j I) (ha : Leg T I a) (dt : j.Dom T.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ A.obj.full) :
    ∃ z ∈ j.cut T.hi, A.cls (j.arr a z) = x := by
  obtain ⟨y, hy, rfl⟩ := A.surj hx
  obtain ⟨z, hz, rfl⟩ := ha.cover dt A.dom cov hy
  exact ⟨z, hz, rfl⟩

lemma Tile.cover_id (I : Tile C) : I.X.id.map I.hi = I.hi :=
  (map_id _ _).trans (inf_eq_left.mpr I.bound)

namespace Test

lemma in_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr a z ∈ j.cut I.hi :=
  h.left.mem h.dom A.dom hz

lemma out_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr b z ∈ j.cut J.hi :=
  h.right.mem h.dom B.dom hz

lemma unique (h : Test A B f T a b) (k : Test A B g T a b)
    (cov : a.map T.hi = I.hi) : f = g := by
  apply h.on.ext k.on
  intro x hx
  obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
  rw [h.eval hz, k.eval hz]

lemma pre (h : Test A B f T a b) (ds : j.Dom S.X) (hs : Leg S T s) :
    Test A B f S ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a s)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b s)) where
  on := h.on
  dom := ds
  left := h.left.comp hs
  right := h.right.comp hs
  eval hz := by
    rw [arr_comp_on hs.on h.left.on ds h.dom A.dom,
        arr_comp_on hs.on h.right.on ds h.dom B.dom]
    exact h.eval (hs.mem ds h.dom hz)

lemma identity (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    Test A A A.obj.id T a a :=
  ⟨on_self _, dt, ha, ha, fun hz => id_apply (A.mem (ha.mem dt A.dom hz))⟩

lemma id (A : Window j I) : Test A A A.obj.id I I.X.id I.X.id :=
  identity A A.dom (.id _)

lemma comp (k : Test B L g T b c) (h : Test A B f T a b) :
    Test A L ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) T a c :=
  ⟨k.on.comp h.on, h.dom, h.left, k.right, fun hz => by
    rw [comp_apply, h.eval hz, k.eval hz]⟩

lemma add (h : Test A B f T a b) (k : Test A B g T a c) :
    Test A B (f + g) T a (b + c) :=
  ⟨⟨h.on.src, h.on.tgt⟩, h.dom, h.left, h.right.add k.right, fun hz => by
    have hb := h.right.on
    have par := hb.par k.right.on
    rw [add_apply (h.on.par k.on), h.eval hz, k.eval hz,
      j.arr_add par (hb.src ▸ h.dom) (hb.tgt ▸ B.dom), add_apply (j.arr_par par), B.add (h.out_mem hz) (k.out_mem hz)]⟩

lemma full {X Y} (dx : j.Dom X) (dy : j.Dom Y) (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a X Y)) :
    Test (.full j X dx) (.full j Y dy) (j.arr a) (.all X) X.id a :=
  ⟨j.arr_on ha, dx, Leg.id _, (Carries.all ha).toLeg, fun {z} hz => by
    rw [Tile.all_hi, j.cut_full dx] at hz
    rw [j.arr_id dx, id_apply hz, Window.full_cls dx hz,
      Window.full_cls dy ((j.arr_on ha).apply_mem z)]⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelTest

/- Cat.Abel.Core -/
noncomputable section FromCatAbelCore

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

def nullCut (T I : Tile C) (a : C.Arr) : C.Cut :=
  T.hi ⊓ a.comap I.lo

lemma null_hi (T I : Tile C) (a : C.Arr) : nullCut T I a ≤ T.hi :=
  inf_le_left

lemma mem_null (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a T.X I.X)) {u : C.El} :
    u ∈ nullCut T I a ↔ u ∈ T.hi ∧ a u ∈ I.lo := by
  unfold nullCut
  rw [Cut.mem_inf, mem_comap, ha.src]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, T.bound h.1, h.2⟩⟩

lemma Window.mem_null (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    z ∈ j.cut (nullCut T I a) ↔ z ∈ j.cut T.hi ∧ A.cls (j.arr a z) = 0 := by
  have le : a.comap I.lo ≤ T.X.full := ha.on.src ▸ comap_le_full ..
  rw [nullCut, j.cut_inf dt T.bound le,
    j.cut_comap (ha.on.src ▸ dt) (ha.on.tgt ▸ A.dom) (ha.on.tgt ▸ I.low),
    Cut.mem_inf, mem_comap, (j.arr_on ha.on).src]
  apply and_congr_right
  intro hz
  rw [A.ker (ha.mem dt A.dom hz), and_iff_right (j.cut_le_full dt T.bound hz)]

lemma Test.compat [j.Reflects] (h : Test A B f T a b) :
    nullCut T I a ≤ nullCut T J b := by
  apply Map.Reflects.le_of h.dom ((null_hi ..).trans T.bound) ((null_hi ..).trans T.bound)
  intro z hz
  obtain ⟨hz, zero⟩ := (A.mem_null h.dom h.left).mp hz
  exact (B.mem_null h.dom h.right).mpr ⟨hz, by rw [← h.eval hz, zero, map_zero]⟩

def kerCore (T J : Tile C) (a b : C.Arr) : C.Cut :=
  a.map (nullCut T J b)

def imCore (T J : Tile C) (b : C.Arr) : C.Cut :=
  b.map T.hi ⊔ J.lo

lemma Leg.ker_hi (ha : Leg T I a) (J : Tile C) (b : C.Arr) :
    kerCore T J a b ≤ I.hi :=
  (a.map_mono (null_hi ..)).trans ha.hi

lemma Leg.im_hi (hb : Leg T J b) :
    imCore T J b ≤ J.hi :=
  sup_le hb.hi J.led

namespace Test

lemma ker_bound (h : Test A B f T a b) :
    kerCore T J a b ≤ I.X.full :=
  (h.left.ker_hi J b).trans I.bound

lemma im_bound (h : Test A B f T a b) :
    imCore T J b ≤ J.X.full :=
  h.right.im_hi.trans J.bound

lemma pull_ker (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    A.pull f.ker = j.cut (kerCore T J a b) := by
  rw [kerCore, cut_map_on h.left.on h.dom A.dom ((null_hi ..).trans T.bound)]
  have iff (z) (hz : z ∈ j.cut T.hi) :
      j.arr a z ∈ A.pull f.ker ↔ z ∈ j.cut (nullCut T J b) := by
    have ha := h.in_mem hz
    rw [A.mem_pull ha, mem_ker, h.on.src, and_iff_right (A.mem ha),
      h.eval hz, B.mem_null h.dom h.right, and_iff_right hz]
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h.left.cover h.dom A.dom cov (A.pull_hi _ hx)
    exact mem_map_of_mem _ ((iff z hz).mp hx)
  · apply map_le_iff.mpr
    intro z hz
    exact (iff z (j.cut_mono (null_hi ..) hz)).mpr hz

lemma pull_im (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    B.pull f.im = j.cut (imCore T J b) := by
  rw [imCore, j.cut_sup, cut_map_on h.right.on h.dom B.dom T.bound]
  apply le_antisymm
  · intro y hy
    have hy' := B.pull_hi _ hy
    rw [B.mem_pull hy', mem_im, h.on.src] at hy
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
    rw [h.eval hz] at e
    have hsub := (B.sub_lo hy' (h.out_mem hz)).mpr e.symm
    exact Cut.mem_sup.mpr ⟨_, mem_map_of_mem _ hz, _, hsub, add_sub_cancel _ _⟩
  · refine sup_le (map_le_iff.mpr ?_) (B.pull_lo _)
    intro z hz
    rw [B.mem_pull (h.out_mem hz), ← h.eval hz]
    exact apply_mem_im ..

lemma exact_core [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi) (ex : Exact f g) :
    imCore T J b = kerCore S K c d := by
  apply reflect_eq B.dom h.im_bound k.ker_bound
  rw [← h.pull_im cov, ← k.pull_ker cov', ex.eq]

lemma of_exact_core (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi)
    (e : imCore T J b = kerCore S K c d) : Exact f g := by
  refine ⟨h.on.tgt.trans k.on.src.symm, ?_⟩
  apply (B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) (k.on.src ▸ g.ker_le_full)).mp
  rw [h.pull_im cov, k.pull_ker cov', e]

lemma mono_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Mono ↔ kerCore T J a b = I.lo := by
  rw [Mono, ← A.valid.pull_inj (h.on.src ▸ f.ker_le_full) bot_le,
      h.pull_ker cov, Slice.pull_bot, A.eq_lo]
  exact ⟨reflect_eq A.dom h.ker_bound I.low, congrArg _⟩

lemma epi_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Epi ↔ imCore T J b = J.hi := by
  rw [Epi, h.on.tgt, ← B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) le_rfl,
      h.pull_im cov, B.valid.pull_full, B.eq_hi]
  exact ⟨reflect_eq B.dom h.im_bound J.bound, congrArg _⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelCore

/- Cat.Abel.Mul -/
noncomputable section FromCatAbelMul

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

namespace Tile

instance : One (Tile C) := ⟨.all 1⟩

instance : Mul (Tile C) :=
  ⟨fun i j => ⟨i.X * j.X, i.hi * j.hi, i.lo * j.hi ⊔ i.hi * j.lo,
    sup_le (mul_le_mul' i.led le_rfl) (mul_le_mul' le_rfl j.led),
    Cut.mul_le_full i.bound j.bound⟩⟩

omit [C.Rectangle] in lemma one_X : (1 : Tile C).X = 1 := rfl
lemma one_hi : (1 : Tile C).hi = 1 := full_one
omit [C.Rectangle] in lemma one_lo : (1 : Tile C).lo = ⊥ := rfl

variable (I J)

lemma mul_X : (I*J).X = I.X * J.X := rfl
lemma mul_hi : (I*J).hi = I.hi * J.hi := rfl
lemma mul_lo : (I*J).lo = I.lo * J.hi ⊔ I.hi * J.lo := rfl

instance : Monoid (Tile C) where
  one_mul _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_one _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_assoc _ _ _ := by
    apply Tile.ext <;> simp only [mul_X, mul_hi, mul_lo,
      Cut.sup_mul_cut, Cut.mul_sup_cut, mul_assoc, sup_assoc]

lemma all_mul (X Y : C.Ob) : all (X*Y) = all X * all Y := by
  apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, full_mul]

lemma swap_hi : (I.X.swap J.X).map (I*J).hi = (J*I).hi :=
  map_swap_mul I.bound J.bound

lemma swap_lo : (I.X.swap J.X).map (I*J).lo = (J*I).lo := by
  rw [mul_lo, mul_lo, map_sup, map_swap_mul I.low J.bound,
    map_swap_mul I.bound J.low, sup_comm]

end Tile

omit [C.Tensor] [C.Rectangle] in
lemma Leg.src_hi (ha : Leg T I a) : T.hi ≤ a.src.full :=
  ha.on.src ▸ T.bound

lemma Leg.mul (ha : Leg T I a) (hb : Leg S J b) :
    Leg (T*S) (I*J) (a*b) := by
  refine ⟨ha.on.mul hb.on, ?_⟩
  rw [Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi]
  exact mul_le_mul' ha.hi hb.hi

lemma Leg.mul_cover (ha : Leg T I a) (hb : Leg S J b)
    (ca : a.map T.hi = I.hi) (cb : b.map S.hi = J.hi) :
    (a*b).map (T*S).hi = (I*J).hi := by
  rw [Tile.mul_hi, Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi, ca, cb]

lemma Carries.swap (I J : Tile C) : Carries (I*J) (J*I) (I.X.swap J.X) :=
  ⟨⟨swap_on .., le_of_eq (I.swap_hi J)⟩, le_of_eq (I.swap_lo J)⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelMul

/- Cat.Abel.Whisker -/
noncomputable section FromCatAbelWhisker

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

def Clean (K : Tile C) : Prop :=
  K.lo = ⊥ ∨ C.PureRects

private lemma strip {U : C.Cut} (hu : U ≤ I.hi)
    (h : U = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I.hi * K.lo) ≤ U * K.lo := by
  rcases h with rfl | bot | pure
  · exact inf_le_right
  · simp [bot]
  · let := pure
    rw [Cut.mul_inf_mul_cut (hu.trans I.bound) I.bound K.bound K.low,
      inf_eq_left.mpr hu, inf_eq_right.mpr K.led]

private lemma strip_sup {U : C.Cut} (hu : U ≤ I.hi)
    (h : U ⊔ I.lo = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I*K).lo ≤ I.lo * K.hi ⊔ U * K.lo :=
  calc
    _ ≤ ((U ⊔ I.lo) * K.hi) ⊓ (I*K).lo :=
        inf_le_inf (mul_le_mul' le_sup_left le_rfl) le_rfl
    _ = ( ((U ⊔ I.lo) * K.hi) ⊓ (I.hi * K.lo)) ⊔ (I.lo * K.hi) := by
        rw [inf_sup_assoc_of_le _ (mul_le_mul' le_sup_right le_rfl), Tile.mul_lo,
          sup_comm (I.lo * K.hi)]
    _ ≤ ((U ⊔ I.lo) * K.lo) ⊔ (I.lo * K.hi) :=
        sup_le_sup (strip (sup_le hu I.led) h) le_rfl
    _ ≤ _ := by
        rw [Cut.sup_mul_cut]
        exact sup_le (sup_le le_sup_right
          ((mul_le_mul' le_rfl K.led).trans le_sup_left)) le_sup_left

lemma imCore_mul (ha : Leg T I a) (K : Tile C) :
    imCore (T*K) (I*K) (a * K.X.id) =
      imCore T I a * K.hi ⊔ I.hi * K.lo := by
  rw [imCore, Tile.mul_hi, map_mul_id ha.src_hi K.bound,
    Tile.mul_lo, imCore, Cut.sup_mul_cut, sup_assoc]

variable [C.FlatRects]

private lemma null_small (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo =
      (T*K).hi ⊓ (a * K.X.id).comap (I.lo * K.hi ⊔ a.map T.hi * K.lo) := by
  have hm : T.hi * K.lo ≤ T.hi * K.hi := mul_le_mul' le_rfl K.led
  have hs : T.hi * K.lo ≤ (a * K.X.id).src.full := by
    rw [src_mul, src_id]
    exact Cut.mul_le_full ha.src_hi K.low
  rw [← map_mul_id ha.src_hi K.low, comap_sup_map, inf_eq_left.mpr hs,
    Tile.mul_hi, ← inf_sup_assoc_of_le _ hm,
    nullCut, Cut.inf_mul_cut ha.src_hi (a.comap_le_full _) K.bound,
    comap_mul_cut (ha.on.tgt ▸ I.low) K.bound, ← inf_assoc,
    inf_eq_left.mpr (mul_le_mul' ha.src_hi le_rfl)]

lemma null_le_mul (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo ≤ nullCut (T*K) (I*K) (a * K.X.id) := by
  rw [null_small ha]
  exact inf_le_inf le_rfl (comap_mono _ (sup_le_sup le_rfl (mul_le_mul' ha.hi le_rfl)))

lemma null_mul (ha : Leg T I a) (cond : imCore T I a = I.hi ∨ Clean K) :
    nullCut (T*K) (I*K) (a * K.X.id) = nullCut T I a * K.hi ⊔ T.hi * K.lo := by
  apply le_antisymm _ (null_le_mul ha K)
  rw [null_small ha]
  apply le_inf inf_le_left
  have le := (ha.mul (.id K)).src_hi
  rw [← map_le_iff_le_comap (inf_le_left.trans le),
      map_inf_comap, Tile.mul_hi, map_mul_id ha.src_hi K.bound]
  exact strip_sup ha.hi cond

lemma kerCore_mul (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (cond : imCore T J b = J.hi ∨ Clean K) :
    kerCore (T*K) (J*K) (a * K.X.id) (b * K.X.id) =
      kerCore T J a b * K.hi ⊔ I.hi * K.lo := by
  rw [kerCore, null_mul hb cond, map_sup,
      map_mul_id ((null_hi ..).trans ha.src_hi) K.bound,
      map_mul_id ha.src_hi K.low, cov]
  rfl

lemma whisker_compat (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (compat : nullCut T I a ≤ nullCut T J b) (K : Tile C) :
    nullCut (T*K) (I*K) (a * K.X.id) ≤ nullCut (T*K) (J*K) (b * K.X.id) := by
  have epi : imCore T I a = I.hi := by rw [imCore, cov, sup_eq_left.mpr I.led]
  rw [null_mul ha (.inl epi)]
  exact (sup_le_sup (mul_le_mul' compat le_rfl) le_rfl).trans (null_le_mul hb K)

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelWhisker
