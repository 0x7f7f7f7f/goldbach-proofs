import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.ListTensor
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Relabel

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Weave.Interchange -/
noncomputable section FromCatWeaveInterchange

section
namespace Conjectures.Bsd.SeedC03.Sheet

-- M22_Wave proves tensor invertibility privately for its list construction.
section
variable {C : Sheet} [C.Tensor] {f g : C.Arr}

private theorem tagTensorRight (hf : f.Iso) (hg : g.Iso) :
    Arr.comp (f * g) (f.inv * g.inv) = (f * g).tgt.id := by
  rw [← Arr.comp_mul_comp (Arr.tgt_inv f) (Arr.tgt_inv g),
    hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul]

private theorem tagTensorIso (hf : f.Iso) (hg : g.Iso) : (f * g).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := f.inv * g.inv)
    rw [← Arr.comp_mul_comp (Arr.src_inv f).symm (Arr.src_inv g).symm,
      hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]
  · exact Arr.epi_of_right_inv (g := f.inv * g.inv) (tagTensorRight hf hg)

private theorem tagTensorInv (hf : f.Iso) (hg : g.Iso) :
    (f * g).inv = f.inv * g.inv := by
  refine (tagTensorIso hf hg).inv_eq_of_right ?_ (tagTensorRight hf hg)
  simp only [Arr.tgt_mul, Arr.tgt_inv, Arr.src_mul]

end

namespace Ob
open Arr
variable {C : Sheet} [C.Tensor] (a b c d : C.Ob)

theorem interchange_on :
    (Arr.On (interchange a b c d) ((a*b)*(c*d)) ((a*c)*(b*d))) := by
  unfold interchange
  constructor
  · simp only [Arr.src_mul, Ob.src_id, Ob.src_swap, mul_assoc]
  · simp only [Arr.tgt_mul, Ob.tgt_id, Ob.tgt_swap, mul_assoc]

@[simp] theorem src_interchange :
    (interchange a b c d).src = (a*b)*(c*d) :=
  (interchange_on a b c d).src

@[simp] theorem tgt_interchange :
    (interchange a b c d).tgt = (a*c)*(b*d) :=
  (interchange_on a b c d).tgt

@[simp] theorem iso_interchange : (interchange a b c d).Iso := by
  unfold interchange
  exact tagTensorIso (tagTensorIso (Ob.iso_id a) (Ob.iso_swap b c)) (Ob.iso_id d)

@[simp] theorem interchange_interchange :
    (Arr.comp (interchange a b c d) (interchange a c b d)) = ((a*c)*(b*d)).id := by
  unfold interchange
  rw [← Arr.comp_mul_comp (f := a.id * b.swap c) (g := a.id * c.swap b)
        (h := d.id) (k := d.id)
        (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.tgt_swap, Ob.src_id, Ob.src_swap]) rfl,
    Arr.id_comp (Ob.tgt_id d),
    ← Arr.comp_mul_comp (f := a.id) (g := a.id) (h := b.swap c) (k := c.swap b)
        rfl (by rw [Ob.tgt_swap, Ob.src_swap]),
    Arr.id_comp (Ob.tgt_id a), swap_swap b c,
    ← Ob.id_mul a (c * b), ← Ob.id_mul (a * (c * b)) d]
  simp only [mul_assoc]

@[simp] theorem inv_interchange :
    (interchange a b c d).inv = interchange a c b d :=
  (iso_interchange a b c d).inv_eq_of_right
    (by rw [tgt_interchange, src_interchange])
    (by rw [interchange_interchange, tgt_interchange])

@[simp] theorem interchange_one_left :
    interchange a 1 c d = (a*(c*d)).id := by
  rw [interchange, swap_one_left, ← Ob.id_mul a c, ← Ob.id_mul (a * c) d, mul_assoc]

@[simp] theorem interchange_one_right :
    interchange a b 1 d = ((a*b)*d).id := by
  rw [interchange, swap_one_right, ← Ob.id_mul a b, ← Ob.id_mul (a * b) d]

theorem interchange_nat (f g h k : C.Arr) :
    (Arr.comp (interchange f.tgt g.tgt h.tgt k.tgt) (f*g*(h*k))) =
      (Arr.comp (f*h*(g*k)) (interchange f.src g.src h.src k.src)) := by
  unfold interchange
  have ht : (f * (g * h)).tgt = (f.tgt.id * g.tgt.swap h.tgt).src := by
    simp only [Arr.tgt_mul, Arr.src_mul, Ob.src_id, Ob.src_swap]
  have hs : (f.src.id * g.src.swap h.src).tgt = (f * (h * g)).src := by
    simp only [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.tgt_swap]
  rw [← mul_assoc (f * g), mul_assoc f g,
    ← Arr.comp_mul_comp ht (Ob.src_id k.tgt).symm,
    ← Arr.comp_mul_comp (Ob.src_id f.tgt).symm
      ((Arr.tgt_mul g h).trans (Ob.src_swap g.tgt h.tgt).symm),
    Arr.id_comp (f := f) rfl, Arr.id_comp (f := k) rfl,
    swap_nat, ← mul_assoc (f * h), mul_assoc f h]
  symm
  rw [← Arr.comp_mul_comp hs (Ob.tgt_id k.src),
    ← Arr.comp_mul_comp (Ob.tgt_id f.src)
      ((Ob.tgt_swap g.src h.src).trans (Arr.src_mul h g).symm),
    Arr.comp_id (f := f) rfl, Arr.comp_id (f := k) rfl]

theorem interchange_nat_on {a b c d a' b' c' d' : C.Ob} {f g h k : C.Arr}
    (hf : (Arr.On f a a')) (hg : (Arr.On g b b')) (hh : (Arr.On h c c')) (hk : (Arr.On k d d')) :
    (Arr.comp (interchange a' b' c' d') (f*g*(h*k))) =
      (Arr.comp (f*h*(g*k)) (interchange a b c d)) := by
  rw [← hf.tgt, ← hg.tgt, ← hh.tgt, ← hk.tgt, interchange_nat, hf.src, hg.src, hh.src, hk.src]

theorem interchange_swap_rows :
    (Arr.comp (interchange c d a b) ((a*b).swap (c*d))) =
      (Arr.comp (a.swap c * b.swap d) (interchange a b c d)) := by
  have cross (x : C.Ob) : (x.swap c * d.id).tgt = (c.id * x.swap d).src := by
    simp only [Arr.tgt_mul, Arr.src_mul, Ob.tgt_swap, Ob.src_swap, Ob.tgt_id, Ob.src_id,
      mul_assoc]
  have block : (a*b).swap (c*d) =
      (Arr.comp (interchange c a d b) (Arr.comp (a.swap c * b.swap d) (interchange a b c d))) := by
    rw [swap_mul_left, swap_mul_right, swap_mul_right]
    rw [Arr.comp_mul_id (cross a) b, Arr.id_mul_comp a (cross b), Arr.comp_assoc]
    unfold interchange
    rw [mul_assoc a.id (b.swap c), ← Arr.comp_assoc (a.swap c * d.id * b.id)]
    rw [mul_assoc (a.swap c), ← Ob.id_mul d b, ← mul_assoc a.id c.id, ← Ob.id_mul a c]
    have middle := Arr.mul_eq_comp (a.swap c) (b.swap d)
    rw [Ob.tgt_swap, Ob.src_swap] at middle
    rw [← middle]
  rw [block, ← Arr.comp_assoc, interchange_interchange]
  apply Arr.id_comp
  rw [Arr.tgt_comp, Arr.tgt_mul, Ob.tgt_swap, Ob.tgt_swap]

theorem interchange_swap_cols :
    (Arr.comp ((a*c).swap (b*d)) (interchange a b c d)) =
      (Arr.comp (interchange b a d c) (a.swap b * c.swap d)) := by
  refine (iso_interchange b d a c).mono.cancel ?_ ?_ ?_
  · rw [Arr.tgt_comp, Ob.tgt_swap, src_interchange]
  · rw [Arr.tgt_comp, tgt_interchange, src_interchange]
  · have hs : (a.swap b * c.swap d).src = (a * b) * (c * d) := by
      rw [Arr.src_mul, Ob.src_swap, Ob.src_swap]
    have ht : (a.swap b * c.swap d).tgt = (b * a) * (d * c) := by
      rw [Arr.tgt_mul, Ob.tgt_swap, Ob.tgt_swap]
    rw [← Arr.comp_assoc, interchange_swap_rows, Arr.comp_assoc, interchange_interchange,
      Arr.comp_id hs, ← Arr.comp_assoc, interchange_interchange, Arr.id_comp ht]

theorem interchange_three_rows (e f : C.Ob) :
    (Arr.comp (interchange (a*c) (b*d) e f) (interchange a b c d * (e*f).id)) =
    (Arr.comp (interchange a b (c*e) (d*f)) ((a*b).id * interchange c d e f)) := by
  -- The last crossing of b and e is common to both orders.
  let k := interchange (a*c) b e (d*f)
  have l : interchange (a*c) (b*d) e f =
      (Arr.comp k ((a*(c*b)).id * (d.swap e * f.id))) := by
    rw [interchange, swap_mul_left]
    have h : (b.id * d.swap e).tgt = (b.swap e * d.id).src := by
      simp only [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, Ob.tgt_swap, Ob.src_swap,
        mul_assoc]
    rw [Arr.id_mul_comp (a * c) h,
      Arr.comp_mul_id (g := (a * c).id * (b.id * d.swap e))
        (f := (a * c).id * (b.swap e * d.id))
        (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, h]) f]
    unfold k interchange
    simp only [Ob.id_mul, mul_assoc]
  have r : interchange a b (c*e) (d*f) =
      (Arr.comp k ((a.id * b.swap c) * (e*(d*f)).id)) := by
    rw [interchange, swap_mul_right]
    have h : (b.swap c * e.id).tgt = (c.id * b.swap e).src := by
      simp only [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, Ob.tgt_swap, Ob.src_swap,
        mul_assoc]
    rw [Arr.id_mul_comp a h,
      Arr.comp_mul_id (g := a.id * (b.swap c * e.id))
        (f := a.id * (c.id * b.swap e))
        (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, h]) (d * f)]
    unfold k interchange
    simp only [Ob.id_mul, mul_assoc]
  rw [l, r]
  have mid := (Arr.mul_eq_comp' (a.id * b.swap c) (d.swap e * f.id)).symm.trans
    (Arr.mul_eq_comp (a.id * b.swap c) (d.swap e * f.id))
  simpa only [interchange, Arr.comp_assoc, Arr.src_mul, Arr.tgt_mul, Ob.src_swap,
    Ob.tgt_swap, Ob.src_id, Ob.tgt_id, Ob.id_mul, mul_assoc] using congrArg (Arr.comp k) mid

theorem interchange_three_cols (e f : C.Ob) :
    (Arr.comp (interchange a b d e * (c*f).id) (interchange (a*b) c (d*e) f)) =
    (Arr.comp ((a*d).id * interchange b c e f) (interchange a (b*c) d (e*f))) := by
  have h := congrArg Arr.inv (interchange_three_rows a d b e c f)
  have iid (x : C.Ob) : x.id.inv = x.id :=
    (Ob.iso_id x).inv_eq_of_right rfl (Arr.id_comp (Ob.tgt_id x))
  have il := iso_interchange a d b e
  have ir := iso_interchange b e c f
  rw [Arr.inv_comp_eq (iso_interchange (a * b) (d * e) c f)
        (tagTensorIso il (Ob.iso_id (c * f)))
        (by rw [Arr.tgt_mul, tgt_interchange, Ob.tgt_id, src_interchange]),
      Arr.inv_comp_eq (iso_interchange a d (b * c) (e * f))
        (tagTensorIso (Ob.iso_id (a * d)) ir)
        (by rw [Arr.tgt_mul, Ob.tgt_id, tgt_interchange, src_interchange]),
      tagTensorInv il (Ob.iso_id (c * f)), tagTensorInv (Ob.iso_id (a * d)) ir] at h
  simpa only [inv_interchange, iid] using h

section
variable [C.Rectangle]
variable {a b c d : C.Ob} {U V W Z : C.Cut}

theorem map_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).map (U*V*(W*Z)) = U*W*(V*Z) := by
  have hbc : V * W ≤ (b.swap c).src.full := by
    rw [Ob.src_swap]
    exact Cut.mul_le_full hv hw
  have habc : U * (V * W) ≤ (a.id * b.swap c).src.full := by
    rw [Arr.src_mul, Ob.src_id]
    exact Cut.mul_le_full hu hbc
  rw [interchange, ← mul_assoc (U * V), mul_assoc U, Arr.map_mul_id habc hz,
    Arr.map_id_mul hu hbc, Ob.map_swap_mul hv hw]
  simp only [mul_assoc]

theorem comap_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).comap (U*W*(V*Z)) = U*V*(W*Z) := by
  rw [← (iso_interchange a b c d).map_inv, inv_interchange, map_interchange hu hw hv hz]

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

end
end FromCatWeaveInterchange

/- Cat.Tensor.Unzip -/
noncomputable section FromCatTensorUnzip

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut
variable {C : Sheet} [C.Tensor] {ι : Type*}

def unzipWord : List ι → (ι → C.Ob) → (ι → C.Ob) → C.Arr
  | [], _, _ => 1
  | i :: l, X, Y =>
    (Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y)) ((X i * Y i).id * unzipWord l X Y))

def unzipTen (s : Finset ι) (X Y : ι → C.Ob) : C.Arr :=
  unzipWord s.toList X Y

variable (i : ι) (l : List ι) (s : Finset ι) (X Y Z : ι → C.Ob)

@[simp] theorem unzipWord_nil : unzipWord [] X Y = 1 := rfl

theorem unzipWord_cons : unzipWord (i :: l) X Y =
    (Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y)) ((X i * Y i).id * unzipWord l X Y)) :=
  rfl

@[simp] theorem unzipWord_singleton : unzipWord [i] X Y = (X i * Y i).id := by
  simp only [unzipWord_cons, unzipWord_nil, List.ten_nil, interchange_one_right, mul_one]
  exact Arr.comp_id (Ob.src_id (X i * Y i))

@[simp] theorem unzipWord_toList : unzipWord s.toList X Y = unzipTen s X Y := rfl

@[simp] theorem unzipTen_empty : unzipTen ∅ X Y = 1 := by
  rw [unzipTen, Finset.toList_empty, unzipWord_nil]

@[simp] theorem unzipTen_singleton : unzipTen {i} X Y = (X i * Y i).id := by
  rw [unzipTen, Finset.toList_singleton, unzipWord_singleton]

theorem unzipWord_on :
    (Arr.On (unzipWord l X Y) (l.ten (fun i => X i * Y i)) (l.ten X * l.ten Y)) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [unzipWord_nil, Arr.src_one, List.ten_nil]
    · rw [unzipWord_nil, Arr.tgt_one, List.ten_nil, List.ten_nil, one_mul]
  | cons i l ih =>
    refine ⟨?_, ?_⟩
    · rw [unzipWord_cons, Arr.src_comp, Arr.src_mul, Ob.src_id, ih.src, List.ten_cons]
    · rw [unzipWord_cons, Arr.tgt_comp, tgt_interchange, List.ten_cons, List.ten_cons]

@[simp] theorem src_unzipWord :
    (unzipWord l X Y).src = l.ten (fun i => X i * Y i) :=
  (unzipWord_on l X Y).src

@[simp] theorem tgt_unzipWord :
    (unzipWord l X Y).tgt = l.ten X * l.ten Y :=
  (unzipWord_on l X Y).tgt

private theorem unzipWordMid (a b : C.Ob) :
    ((a * b).id * unzipWord l X Y).tgt = (interchange a b (l.ten X) (l.ten Y)).src := by
  rw [Arr.tgt_mul, Ob.tgt_id, tgt_unzipWord, src_interchange]

@[simp] theorem iso_unzipWord : (unzipWord l X Y).Iso := by
  induction l with
  | nil => exact Arr.iso_one
  | cons i l ih =>
    rw [unzipWord_cons]
    exact (iso_interchange (X i) (Y i) (l.ten X) (l.ten Y)).comp
      (tagTensorIso (Ob.iso_id (X i * Y i)) ih) (unzipWordMid l X Y (X i) (Y i))

theorem unzipTen_on :
    (Arr.On (unzipTen s X Y) (s.ten (fun i => X i * Y i)) (s.ten X * s.ten Y)) :=
  unzipWord_on s.toList X Y

@[simp] theorem src_unzipTen :
    (unzipTen s X Y).src = s.ten (fun i => X i * Y i) :=
  (unzipTen_on s X Y).src

@[simp] theorem tgt_unzipTen :
    (unzipTen s X Y).tgt = s.ten X * s.ten Y :=
  (unzipTen_on s X Y).tgt

@[simp] theorem iso_unzipTen : (unzipTen s X Y).Iso :=
  iso_unzipWord s.toList X Y

theorem unzipWord_append (k : List ι) :
    unzipWord (l ++ k) X Y =
      (Arr.comp (interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y))
        (unzipWord l X Y * unzipWord k X Y)) := by
  induction l with
  | nil =>
    simp only [List.nil_append, unzipWord_nil, List.ten_nil, interchange_one_left, one_mul]
    exact (Arr.id_comp (tgt_unzipWord k X Y)).symm
  | cons i l ih =>
    rw [List.cons_append, unzipWord_cons, ih, unzipWord_cons]
    simp only [List.ten_append, List.ten_cons]
    have htail : (unzipWord l X Y * unzipWord k X Y).tgt =
        (interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y)).src := by
      rw [Arr.tgt_mul, tgt_unzipWord, tgt_unzipWord, src_interchange]
    rw [Arr.id_mul_comp (X i * Y i) htail, ← Arr.comp_assoc,
      ← interchange_three_rows, ← mul_assoc, Arr.comp_assoc,
      ← Arr.comp_mul_comp (unzipWordMid l X Y (X i) (Y i))
        ((tgt_unzipWord k X Y).trans (Ob.src_id (k.ten X * k.ten Y)).symm),
      Arr.id_comp (tgt_unzipWord k X Y)]

@[simp] theorem unzipWord_one_right :
    unzipWord l X (fun _ => 1) = (l.ten X).id := by
  induction l with
  | nil => exact (Ob.id_one (C := C)).symm
  | cons i l ih =>
    simp only [unzipWord_cons, ih, List.ten_one, interchange_one_left, mul_one,
      List.ten_cons, ← Ob.id_mul]
    exact Arr.comp_id (Ob.src_id (X i * l.ten X))

@[simp] theorem unzipWord_one_left :
    unzipWord l (fun _ => 1) X = (l.ten X).id := by
  induction l with
  | nil => exact (Ob.id_one (C := C)).symm
  | cons i l ih =>
    simp only [unzipWord_cons, ih, List.ten_one, interchange_one_right, one_mul,
      List.ten_cons, ← Ob.id_mul]
    exact Arr.comp_id (Ob.src_id (X i * l.ten X))

@[simp] theorem unzipTen_one_right :
    unzipTen s X (fun _ => 1) = (s.ten X).id :=
  unzipWord_one_right s.toList X

@[simp] theorem unzipTen_one_left :
    unzipTen s (fun _ => 1) X = (s.ten X).id :=
  unzipWord_one_left s.toList X

theorem unzipWord_swap :
    (Arr.comp ((l.ten X).swap (l.ten Y)) (unzipWord l X Y)) =
      (Arr.comp (unzipWord l Y X) (l.ten (fun i => (X i).swap (Y i)))) := by
  induction l with
  | nil => simp only [List.ten_nil, unzipWord_nil, Ob.swap_one_left, Ob.id_one]
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    have ht : (l.ten (fun j => (X j).swap (Y j))).tgt = (unzipWord l Y X).src := by
      simp only [Arr.tgt_list_ten, Ob.tgt_swap, src_unzipWord]
    rw [← Arr.comp_assoc, interchange_swap_cols, Arr.comp_assoc,
      ← Arr.comp_mul_comp ((Ob.tgt_id (X i * Y i)).trans (Ob.src_swap (X i) (Y i)).symm)
        ((tgt_unzipWord l X Y).trans (Ob.src_swap (l.ten X) (l.ten Y)).symm),
      Arr.comp_id (Ob.src_swap (X i) (Y i)), ih, Arr.comp_assoc,
      ← Arr.comp_mul_comp ((Ob.tgt_swap (X i) (Y i)).trans (Ob.src_id (Y i * X i)).symm) ht,
      Arr.id_comp (Ob.tgt_swap (X i) (Y i))]

theorem unzipTen_swap :
    (Arr.comp ((s.ten X).swap (s.ten Y)) (unzipTen s X Y)) =
      (Arr.comp (unzipTen s Y X) (s.ten (fun i => (X i).swap (Y i)))) :=
  unzipWord_swap s.toList X Y

theorem unzipWord_nat (f g : ι → C.Arr) :
    (Arr.comp (unzipWord l (fun i => (f i).tgt) (fun i => (g i).tgt)) (l.ten (fun i => f i * g i))) =
      (Arr.comp (l.ten f * l.ten g) (unzipWord l (fun i => (f i).src) (fun i => (g i).src))) := by
  induction l with
  | nil => simp only [List.ten_nil, unzipWord_nil, one_mul]
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    have ht : (l.ten (fun j => f j * g j)).tgt =
        (unzipWord l (fun j => (f j).tgt) (fun j => (g j).tgt)).src := by
      simp only [Arr.tgt_list_ten, Arr.tgt_mul, src_unzipWord]
    have hs : (unzipWord l (fun j => (f j).src) (fun j => (g j).src)).tgt =
        (l.ten f * l.ten g).src := by
      rw [tgt_unzipWord, Arr.src_mul, Arr.src_list_ten, Arr.src_list_ten]
    have h := interchange_nat (f i) (g i) (l.ten f) (l.ten g)
    simp only [Arr.src_list_ten, Arr.tgt_list_ten] at h
    rw [Arr.comp_assoc,
      ← Arr.comp_mul_comp
        ((Arr.tgt_mul (f i) (g i)).trans (Ob.src_id ((f i).tgt * (g i).tgt)).symm) ht,
      Arr.id_comp (Arr.tgt_mul (f i) (g i)), ih, ← Arr.comp_assoc, ← h,
      Arr.comp_assoc,
      ← Arr.comp_mul_comp
        ((Ob.tgt_id ((f i).src * (g i).src)).trans (Arr.src_mul (f i) (g i)).symm) hs,
      Arr.comp_id (Arr.src_mul (f i) (g i))]

variable {X Y} in
theorem unzipWord_congr {l : List ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ l, X i = X' i) (hy : ∀ i ∈ l, Y i = Y' i) :
    unzipWord l X Y = unzipWord l X' Y' := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hx hy
    rw [unzipWord_cons, unzipWord_cons, hx.1, hy.1, ih hx.2 hy.2,
      List.ten_congr hx.2, List.ten_congr hy.2]

variable {X Y} in
theorem unzipTen_congr {s : Finset ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ s, X i = X' i) (hy : ∀ i ∈ s, Y i = Y' i) :
    unzipTen s X Y = unzipTen s X' Y' :=
  unzipWord_congr (l := s.toList) (X := X) (Y := Y) (X' := X') (Y' := Y')
    (fun i hi => hx i (Finset.mem_toList.mp hi)) (fun i hi => hy i (Finset.mem_toList.mp hi))

variable {X Y} in
theorem unzipWord_nat_on {l : List ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ l, (Arr.On (f i) (X i) (X' i))) (hg : ∀ i ∈ l, (Arr.On (g i) (Y i) (Y' i))) :
    (Arr.comp (unzipWord l X' Y') (l.ten (fun i => f i * g i))) =
      (Arr.comp (l.ten f * l.ten g) (unzipWord l X Y)) := by
  have h := unzipWord_nat l f g
  rwa [unzipWord_congr (fun i hi => (hf i hi).src) (fun i hi => (hg i hi).src),
      unzipWord_congr (fun i hi => (hf i hi).tgt) (fun i hi => (hg i hi).tgt)] at h

theorem unzipTen_nat (f g : ι → C.Arr) :
    (Arr.comp (unzipTen s (fun i => (f i).tgt) (fun i => (g i).tgt)) (s.ten (fun i => f i * g i))) =
      (Arr.comp (s.ten f * s.ten g) (unzipTen s (fun i => (f i).src) (fun i => (g i).src))) :=
  unzipWord_nat s.toList f g

variable {X Y} in
theorem unzipTen_nat_on {s : Finset ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ s, (Arr.On (f i) (X i) (X' i))) (hg : ∀ i ∈ s, (Arr.On (g i) (Y i) (Y' i))) :
    (Arr.comp (unzipTen s X' Y') (s.ten (fun i => f i * g i))) =
      (Arr.comp (s.ten f * s.ten g) (unzipTen s X Y)) :=
  unzipWord_nat_on (l := s.toList) (f := f) (g := g)
    (fun i hi => hf i (Finset.mem_toList.mp hi)) (fun i hi => hg i (Finset.mem_toList.mp hi))

@[simp] theorem unzipWord_map {κ : Type*} (l : List κ) (f : κ → ι) :
    unzipWord (l.map f) X Y = unzipWord l (fun j => X (f j)) (fun j => Y (f j)) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, unzipWord_cons, unzipWord_cons, ih,
      List.ten_map, List.ten_map]

theorem unzipWord_flatMap {κ : Type*} (l : List κ) (f : κ → List ι) :
    unzipWord (l.flatMap f) X Y =
      (Arr.comp (unzipWord l (fun j => (f j).ten X) (fun j => (f j).ten Y))
        (l.ten (fun j => unzipWord (f j) X Y))) := by
  induction l with
  | nil =>
    change (1 : C.Arr) = Arr.comp 1 1
    exact (Arr.one_comp Arr.tgt_one).symm
  | cons i l ih =>
    have ht : (l.ten (fun j => unzipWord (f j) X Y)).tgt =
        (unzipWord l (fun j => (f j).ten X) (fun j => (f j).ten Y)).src := by
      simp only [Arr.tgt_list_ten, tgt_unzipWord, src_unzipWord]
    rw [List.flatMap_cons, unzipWord_append, ih, unzipWord_cons, List.ten_flatMap,
      List.ten_flatMap, List.ten_cons, Arr.comp_assoc,
      ← Arr.comp_mul_comp
        ((tgt_unzipWord (f i) X Y).trans (Ob.src_id ((f i).ten X * (f i).ten Y)).symm) ht,
      Arr.id_comp (tgt_unzipWord (f i) X Y)]

theorem unzipWord_assoc :
    (Arr.comp (unzipWord l X Y * (l.ten Z).id) (unzipWord l (fun i => X i * Y i) Z)) =
      (Arr.comp ((l.ten X).id * unzipWord l Y Z) (unzipWord l X (fun i => Y i * Z i))) := by
  induction l with
  | nil => simp only [unzipWord_nil, List.ten_nil, Ob.id_one]
  | cons i l ih =>
    simp only [unzipWord_cons, List.ten_cons]
    have h₁ := interchange_nat (X i * Y i).id (Z i).id (unzipWord l X Y) (l.ten Z).id
    have h₂ := interchange_nat (X i).id (Y i * Z i).id (l.ten X).id (unzipWord l Y Z)
    simp only [Ob.src_id, Ob.tgt_id, src_unzipWord, tgt_unzipWord, ← Ob.id_mul] at h₁ h₂
    have leftMid : (unzipWord l (fun j => X j * Y j) Z).tgt =
        (unzipWord l X Y * (l.ten Z).id).src := by
      rw [tgt_unzipWord, Arr.src_mul, src_unzipWord, Ob.src_id]
    have rightMid : (unzipWord l X (fun j => Y j * Z j)).tgt =
        ((l.ten X).id * unzipWord l Y Z).src := by
      rw [tgt_unzipWord, Arr.src_mul, Ob.src_id, src_unzipWord]
    rw [Arr.comp_mul_id (unzipWordMid l X Y (X i) (Y i)) (Z i * l.ten Z),
      Arr.id_mul_comp (X i * l.ten X) (unzipWordMid l Y Z (Y i) (Z i))]
    simp only [Arr.comp_assoc]
    rw [← Arr.comp_assoc ((X i * Y i).id * unzipWord l X Y * (Z i * l.ten Z).id),
      ← h₁, Arr.comp_assoc,
      ← Arr.comp_assoc ((X i * l.ten X).id * ((Y i * Z i).id * unzipWord l Y Z)),
      ← h₂, Arr.comp_assoc]
    rw [← Arr.comp_assoc, interchange_three_cols, Arr.comp_assoc]
    rw [← Arr.id_mul_comp ((X i * Y i) * Z i) leftMid,
      ← Arr.id_mul_comp (X i * (Y i * Z i)) rightMid, ih, mul_assoc (X i) (Y i) (Z i)]

theorem unzipTen_assoc :
    (Arr.comp (unzipTen s X Y * (s.ten Z).id) (unzipTen s (fun i => X i * Y i) Z)) =
      (Arr.comp ((s.ten X).id * unzipTen s Y Z) (unzipTen s X (fun i => Y i * Z i))) :=
  unzipWord_assoc s.toList X Y Z

end Conjectures.Bsd.SeedC03.Sheet.Ob

namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Cut Ob
variable {C : Sheet} [C.Tensor] [C.Rectangle] {ι : Type*}
variable {l : List ι} {s : Finset ι} {X Y : ι → C.Ob} {U V : ι → C.Cut}

theorem Cut.list_ten_le_full (h : ∀ i ∈ l, U i ≤ (X i).full) :
    l.ten U ≤ (l.ten X).full := by
  induction l with
  | nil => exact Cut.one_le_full
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons]
    exact Cut.mul_le_full h.1 (ih h.2)

theorem Cut.ten_le_full (h : ∀ i ∈ s, U i ≤ (X i).full) :
    s.ten U ≤ (s.ten X).full :=
  Cut.list_ten_le_full (l := s.toList) (U := U) (X := X)
    (fun i hi => h i (Finset.mem_toList.mp hi))

namespace Ob

theorem map_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).map (l.ten fun i => U i * V i) = l.ten U * l.ten V := by
  induction l with
  | nil =>
    simp only [unzipWord_nil, List.ten_nil, one_mul]
    rw [← Ob.id_one, Ob.map_id, inf_of_le_left Cut.one_le_full]
  | cons i l ih =>
    rw [List.forall_mem_cons] at hu hv
    have htail : l.ten (fun j => U j * V j) ≤ (unzipWord l X Y).src.full := by
      rw [src_unzipWord]
      exact Cut.list_ten_le_full (fun j hj => Cut.mul_le_full (hu.2 j hj) (hv.2 j hj))
    rw [unzipWord_cons]
    simp only [List.ten_cons]
    rw [Arr.map_comp, Arr.map_id_mul (Cut.mul_le_full hu.1 hv.1) htail,
      ih hu.2 hv.2, map_interchange hu.1 hv.1 (Cut.list_ten_le_full hu.2)
        (Cut.list_ten_le_full hv.2)]

theorem comap_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).comap (l.ten U * l.ten V) = l.ten fun i => U i * V i := by
  rw [← map_unzipWord hu hv]
  apply (iso_unzipWord l X Y).mono.comap_map
  rw [src_unzipWord]
  exact Cut.list_ten_le_full (fun j hj => Cut.mul_le_full (hu j hj) (hv j hj))

theorem map_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).map (s.ten fun i => U i * V i) = s.ten U * s.ten V :=
  map_unzipWord (l := s.toList) (X := X) (Y := Y) (U := U) (V := V)
    (fun i hi => hu i (Finset.mem_toList.mp hi)) (fun i hi => hv i (Finset.mem_toList.mp hi))

theorem comap_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).comap (s.ten U * s.ten V) = s.ten fun i => U i * V i :=
  comap_unzipWord (l := s.toList) (X := X) (Y := Y) (U := U) (V := V)
    (fun i hi => hu i (Finset.mem_toList.mp hi)) (fun i hi => hv i (Finset.mem_toList.mp hi))

end Ob
end Conjectures.Bsd.SeedC03.Sheet

end
end
end FromCatTensorUnzip

/- Cat.Tensor.TagTuple -/
noncomputable section FromCatTensorTagTuple

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

structure TagTuple (D : Sheet) [D.Tensor] where
  supp : Finset ℝ
  col : ℝ → D.Ob
  off {r} : r ∉ supp → col r = 1

namespace TagTuple
variable {D : Sheet} [D.Tensor] (a b : TagTuple D)

theorem ext {x y : TagTuple D} (hs : x.supp = y.supp) (hc : x.col = y.col) : x = y := by
  rcases x with ⟨s, u, hu⟩
  rcases y with ⟨t, v, hv⟩
  change s = t at hs
  change u = v at hc
  subst t
  subst v
  rfl

instance : One (TagTuple D) := ⟨⟨∅, fun _ => 1, fun _ => rfl⟩⟩

instance : Mul (TagTuple D) where
  mul a b := ⟨a.supp ∪ b.supp, fun i => a.col i * b.col i, fun h => by
    obtain ⟨h₁,h₂⟩ := Finset.notMem_union.mp h
    rw [a.off h₁, b.off h₂, one_mul]⟩

@[simp] theorem supp_one : (1 : TagTuple D).supp = ∅ := rfl
@[simp] theorem supp_mul : (a*b).supp = a.supp ∪ b.supp := rfl
@[simp] theorem col_one : (1 : TagTuple D).col = fun _ => 1 := rfl
@[simp] theorem col_mul : (a*b).col = fun i => a.col i * b.col i := rfl

instance : Monoid (TagTuple D) where
  one_mul x := by
    refine TagTuple.ext (Finset.empty_union x.supp) ?_
    funext i
    exact one_mul (x.col i)
  mul_one x := by
    refine TagTuple.ext (Finset.union_empty x.supp) ?_
    funext i
    exact mul_one (x.col i)
  mul_assoc x y z := by
    refine TagTuple.ext (Finset.union_assoc x.supp y.supp z.supp) ?_
    funext i
    exact mul_assoc (x.col i) (y.col i) (z.col i)

def obj : D.Ob := a.supp.sort.ten a.col

def split : D.Arr := unzipWord (a*b).supp.sort a.col b.col

theorem ten_filter (l : List ℝ) {s : Finset ℝ} (ha : a.supp ⊆ s) :
    (l.filter (· ∈ s)).ten a.col = l.ten a.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, ih]
    · simp [h, ih, a.off (mt (@ha i) h)]

theorem unzip_filter (l : List ℝ) {s : Finset ℝ}
    (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    unzipWord (l.filter (· ∈ s)) a.col b.col = unzipWord l a.col b.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, unzipWord_cons, ten_filter a l ha, ten_filter b l hb, ih]
    · have drop : (i :: l).filter (· ∈ s) = l.filter (· ∈ s) := by simp [h]
      simp only [drop, ih, unzipWord_cons, a.off (mt (@ha i) h), b.off (mt (@hb i) h),
        interchange_one_left, one_mul, Ob.id_one]
      exact (Arr.id_comp (tgt_unzipWord l a.col b.col)).symm

theorem sort_sub {s t : Finset ℝ} (h : s ⊆ t) : s.sort = t.sort.filter (· ∈ s) := by
  apply s.sortedLT_sort.pairwise.eq_of_mem_iff (t.sortedLT_sort.pairwise.filter _)
  intro i
  simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hi => ⟨h hi, hi⟩, And.right⟩

theorem obj_eq {s : Finset ℝ} (ha : a.supp ⊆ s) :
    a.obj = s.sort.ten a.col := by
  rw [obj, sort_sub ha]
  exact ten_filter a s.sort (Finset.Subset.refl a.supp)

theorem split_eq {s : Finset ℝ} (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    a.split b = unzipWord s.sort a.col b.col := by
  rw [split, supp_mul, sort_sub (Finset.union_subset ha hb)]
  exact unzip_filter a b _ Finset.subset_union_left Finset.subset_union_right

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := 1
  split := TagTuple.split
  unit_on := by
    simpa only [obj, col_one, List.ten_one] using (Arr.one_on (C := D))
  split_on a b := by
    rw [a.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_left,
      b.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_right]
    exact unzipWord_on (a.supp ∪ b.supp).sort a.col b.col
  unit_iso := Arr.iso_one
  split_iso a b _ _ := by
    unfold TagTuple.split
    exact iso_unzipWord _ a.col b.col
  split_one_mul a _ := by
    simp only [TagTuple.split, one_mul, col_one, unzipWord_one_left, obj]
    exact Arr.id_comp (Ob.tgt_id a.obj)
  split_mul_one a _ := by
    simp only [TagTuple.split, mul_one, col_one, unzipWord_one_right, obj]
    exact Arr.id_comp (Ob.tgt_id a.obj)
  split_assoc a b c _ _ _ := by
    let s := a.supp ∪ b.supp ∪ c.supp
    have ha : a.supp ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hb : b.supp ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have hc : c.supp ⊆ s := Finset.subset_union_right
    rw [a.obj_eq ha, c.obj_eq hc, a.split_eq b ha hb, b.split_eq c hb hc,
        (a*b).split_eq c (Finset.union_subset ha hb) hc,
        a.split_eq (b*c) ha (Finset.union_subset hb hc)]
    exact unzipWord_assoc s.sort a.col b.col c.col

theorem comm (h : ∀ i, (a.col i).Apart (b.col i)) : a*b = b*a :=
  TagTuple.ext (Finset.union_comm a.supp b.supp) (funext fun i => (h i).eq)

theorem swap (h : ∀ i, (a.col i).Apart (b.col i)) :
    (Arr.comp (a.obj.swap b.obj) (a.split b)) = b.split a := by
  have key (l : List ℝ) :
      l.ten (fun i => (a.col i).swap (b.col i)) =
      (l.ten (fun i => b.col i * a.col i)).id := by
    rw [Ob.id_list_ten]
    apply List.ten_congr
    intro i _
    rw [(h i).swap, (h i).eq]
  have ha : a.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_left
  have hb : b.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_right
  rw [a.obj_eq ha, b.obj_eq hb, a.split_eq b ha hb, b.split_eq a hb ha,
    unzipWord_swap, key]
  exact Arr.comp_id (src_unzipWord (a.supp ∪ b.supp).sort b.col a.col)

def single (X : D.Ob) (r : ℝ) : TagTuple D where
  supp := {r}
  col i := if i = r then X else 1
  off h := ite_eq_right (by simpa using h)

theorem obj_single (X : D.Ob) (r : ℝ) : (single X r).obj = X := by
  simp [obj, single]

theorem apart_single (X Y : D.Ob) {r s : ℝ} (h : r ≠ s) (i : ℝ) :
    ((single X r).col i).Apart ((single Y s).col i) := by
  by_cases e : i = r
  · subst i
    simp [single, h]
  · simp [single, e]

def t : TagData (obj (D := D)) splits.split where
  tag a r := single a.obj r
  enter a _ := a.obj.id
  enter_on a r := ⟨Ob.src_id a.obj, (Ob.tgt_id a.obj).trans (obj_single a.obj r).symm⟩
  enter_iso a _ := Ob.iso_id a.obj
  comm a b {r s} h :=
    TagTuple.comm (single a.obj r) (single b.obj s) (apart_single a.obj b.obj h)
  swap a b {r s} h :=
    TagTuple.swap (single a.obj r) (single b.obj s) (apart_single a.obj b.obj h)

end TagTuple

theorem exists_tagged (D : Sheet) [D.Ab] [D.Tensor] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,_⟩ := exists_tagged_of_labels (D := D)
    TagTuple.obj TagTuple.splits TagTuple.t
    (fun X => ⟨TagTuple.single X 0, X.id,
      ⟨(Ob.src_id X).trans (TagTuple.obj_single X 0).symm, Ob.tgt_id X⟩, Ob.iso_id X⟩)
    (TagTuple.single 0 0) (by rw [TagTuple.obj_single, Ob.full_zero])
  exact ⟨C,ca,ct,cg,F,ft,fp,fs,e⟩

end Conjectures.Bsd.SeedC03.Sheet

end
end FromCatTensorTagTuple

/- Cat.Tensor.TagZero -/
noncomputable section FromCatTensorTagZero

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

structure Keep (D : Sheet) where
  obj : D.Ob
  zero : obj.full = ⊥ → obj = 0

namespace Keep
variable {D : Sheet} (X Y : D.Ob) (a : Keep D)

theorem ext {a b : Keep D} (h : a.obj = b.obj) : a = b := by
  rcases a with ⟨x, hx⟩
  rcases b with ⟨y, hy⟩
  change x = y at h
  subst y
  rfl

instance : Zero (Keep D) := ⟨⟨0, fun _ => rfl⟩⟩

open Classical in
def q : Keep D := if h : X.full = ⊥ then 0 else ⟨X, fun e => (h e).elim⟩

theorem q_zero (h : X.full = ⊥) : q X = 0 := dite_eq_left h
theorem q_ne (h : X.full ≠ ⊥) : (q X).obj = X := by rw [q, dite_eq_right h]

theorem q_obj : q a.obj = a := by
  by_cases h : a.obj.full = ⊥
  · rw [q_zero _ h]
    exact Keep.ext (a.zero h).symm
  · exact Keep.ext (q_ne _ h)

open Classical in
def π : D.Arr :=
  if (q X).obj = X then X.id else (q X).obj.zero X

theorem π_id (h : (q X).obj = X) : π X = X.id := ite_eq_left h

theorem π_obj : π a.obj = a.obj.id := π_id _ (by rw [q_obj])

theorem src_π : (π X).src = (q X).obj := by
  unfold π
  split
  · rename_i h
    exact (Ob.src_id X).trans h.symm
  · exact Ob.src_zero _ _

theorem tgt_π : (π X).tgt = X := by
  unfold π
  split
  · exact Ob.tgt_id X
  · exact Ob.tgt_zero _ _

theorem iso_π : (π X).Iso := by
  by_cases h : X.full = ⊥
  · constructor
    · apply le_bot_iff.mp
      refine (π X).ker_le_full.trans ?_
      rw [src_π, q_zero _ h]
      exact (Ob.full_zero (C := D)).le
    · refine le_antisymm (π X).im_le_full ?_
      rw [tgt_π, h]
      exact bot_le
  · rw [π_id _ (q_ne _ h)]
    exact Ob.iso_id X

theorem eq_π {f : D.Arr} (h : X.full = ⊥) (t : f.Par (π X)) : f = π X := by
  apply Arr.ext t.src t.tgt
  intro x
  have hf := f.apply_mem x
  have hg := (π X).apply_mem x
  rw [t.tgt] at hf
  rw [tgt_π, h, Cut.mem_bot] at hf hg
  exact hf.trans hg.symm

variable [D.Tensor]

theorem q_left : q ((q X).obj * Y) = q (X * Y) := by
  by_cases h : X.full = ⊥
  · rw [q_zero _ h, q_zero _ (Ob.full_mul_of_bot_left h Y)]
    exact q_zero _ (Ob.full_mul_of_bot_left (Ob.full_zero (C := D)) Y)
  · rw [q_ne _ h]

theorem q_right : q (X * (q Y).obj) = q (X * Y) := by
  by_cases h : Y.full = ⊥
  · rw [q_zero _ h, q_zero _ (Ob.full_mul_of_bot_right X h)]
    exact q_zero _ (Ob.full_mul_of_bot_right X (Ob.full_zero (C := D)))
  · rw [q_ne _ h]

instance : Monoid (Keep D) where
  one := q 1
  mul a b := q (a.obj * b.obj)
  one_mul a := (q_left 1 a.obj).trans (by rw [one_mul, q_obj])
  mul_one a := (q_right a.obj 1).trans (by rw [mul_one, q_obj])
  mul_assoc a b c := by
    refine (q_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc]
    exact (q_right a.obj (b.obj * c.obj)).symm

theorem q_mul : q (X * Y) = q X * q Y :=
  ((q_left X (q Y).obj).trans (q_right X Y)).symm

theorem π_left : (Arr.comp (π X * Y.id) (π ((q X).obj * Y))) = π (X * Y) := by
  by_cases h : X.full = ⊥
  · refine eq_π (X * Y) (Ob.full_mul_of_bot_left h Y) ⟨?_, ?_⟩
    · rw [Arr.src_comp, src_π, q_left, src_π]
    · rw [Arr.tgt_comp, Arr.tgt_mul, tgt_π, Ob.tgt_id, tgt_π]
  · rw [π_id _ (q_ne _ h), q_ne _ h, ← Ob.id_mul, Arr.id_comp (tgt_π (X * Y))]

theorem π_right : (Arr.comp (X.id * π Y) (π (X * (q Y).obj))) = π (X * Y) := by
  by_cases h : Y.full = ⊥
  · refine eq_π (X * Y) (Ob.full_mul_of_bot_right X h) ⟨?_, ?_⟩
    · rw [Arr.src_comp, src_π, q_right, src_π]
    · rw [Arr.tgt_comp, Arr.tgt_mul, Ob.tgt_id, tgt_π, tgt_π]
  · rw [π_id _ (q_ne _ h), q_ne _ h, ← Ob.id_mul, Arr.id_comp (tgt_π (X * Y))]

theorem π_mul : (Arr.comp (π X * π Y) (π ((q X).obj * (q Y).obj))) = π (X * Y) := by
  have e := Arr.mul_eq_comp (π X) (π Y)
  rw [tgt_π, src_π] at e
  rw [e, Arr.comp_assoc, π_right, π_left]

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := π 1
  split a b := π (a.obj * b.obj)
  unit_on := ⟨src_π _, tgt_π _⟩
  split_on _ _ := ⟨src_π _, tgt_π _⟩
  unit_iso := iso_π _
  split_iso _ _ _ _ := iso_π _
  split_one_mul a _ := (π_left 1 a.obj).trans (by rw [one_mul, π_obj])
  split_mul_one a _ := (π_right a.obj 1).trans (by rw [mul_one, π_obj])
  split_assoc a b c _ _ _ := by
    refine (π_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc]
    exact (π_right a.obj (b.obj * c.obj)).symm

theorem swap (h : X.Apart Y) :
    (Arr.comp ((q X).obj.swap (q Y).obj) (splits.split (q X) (q Y))) =
      splits.split (q Y) (q X) := by
  change (Arr.comp _ (π ((q X).obj * (q Y).obj))) = π ((q Y).obj * (q X).obj)
  have hX : Arr.On (π X) (q X).obj X := ⟨src_π X, tgt_π X⟩
  have hY : Arr.On (π Y) (q Y).obj Y := ⟨src_π Y, tgt_π Y⟩
  have hs := (hY.mul hX).src
  refine (tagTensorIso (iso_π Y) (iso_π X)).mono.cancel ?_ ?_ ?_
  · rw [Arr.tgt_comp, Ob.tgt_swap, hs]
  · rw [tgt_π, hs]
  · rw [← Arr.comp_assoc, ← Ob.swap_nat_on hX hY, Arr.comp_assoc,
      π_mul X Y, π_mul Y X, h.swap, Arr.id_comp (tgt_π (X * Y)), h.eq]

def t [D.Tag] : TagData (obj (D := D)) splits.split where
  tag a r := q (a.obj.tag r)
  enter a r := (Arr.comp ((π (a.obj.tag r)).inv) (a.obj.enter r))
  enter_on a r := by
    refine ⟨?_, ?_⟩
    · rw [Arr.src_comp, Ob.src_enter]
    · rw [Arr.tgt_comp, Arr.tgt_inv, src_π]
  enter_iso a r := by
    refine (iso_π (a.obj.tag r)).inv.comp (Ob.iso_enter a.obj r) ?_
    rw [Ob.tgt_enter, Arr.src_inv, tgt_π]
  comm a b {r s} h := by
    rw [← q_mul, ← q_mul, (Ob.tag_apart a.obj b.obj h).eq]
  swap a b {r s} h :=
    Keep.swap (a.obj.tag r) (b.obj.tag s) (Ob.tag_apart a.obj b.obj h)

end Keep

theorem exists_tagged_strictZero (D : Sheet) [D.Ab] [D.Tensor] [D.Tag] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag) (_ : C.StrictZero)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,h⟩ := exists_tagged_of_labels (D := D)
    Keep.obj Keep.splits Keep.t
    (fun X => ⟨Keep.q X, Keep.π X, ⟨Keep.src_π X, Keep.tgt_π X⟩, Keep.iso_π X⟩)
    (0 : Keep D) (Ob.full_zero (C := D))
  exact ⟨C,ca,ct,cg,h (fun i hi => Keep.ext (i.zero hi)),F,ft,fp,fs,e⟩

end Conjectures.Bsd.SeedC03.Sheet

end
end FromCatTensorTagZero
