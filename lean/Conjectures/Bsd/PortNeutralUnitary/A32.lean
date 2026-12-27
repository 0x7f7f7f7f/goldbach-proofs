import Conjectures.Bsd.PortNeutralUnitary.A31

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C06.Label.MapTensor.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Filter Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Filter MeasureTheory Set
open scoped Topology
variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}
variable {K : Label X.End β} {N : Label Y.End β}
variable {l : F.Link}
namespace Link.MapsLabel
variable {J : Label X.End (α × β)} {J' : Label Y.End (α × β)}

lemma fst (h : l.MapsLabel J J') : l.MapsLabel J.fst J'.fst := h.map measurable_fst

lemma snd (h : l.MapsLabel J J') : l.MapsLabel J.snd J'.snd := h.map measurable_snd
variable [F.PP] [F.LengthPreserving]

lemma pair_right (h : l.MapsLabel J.fst M) (h' : l.MapsLabel J.snd N) :
    l.MapsLabel J (M.pair N) := by
  obtain rfl := h.src; obtain rfl := h.tgt
  have hj := l.mapsLabel_post J
  rw [Label.pair_eq (hj.fst.same h).eq (hj.snd.same h').eq]
  exact hj

lemma of_fst_snd (h : l.MapsLabel J.fst J'.fst) (h' : l.MapsLabel J.snd J'.snd) :
    l.MapsLabel J J' := by
  have := h.pair_right h'
  rwa [Label.pair_eq (J := J') rfl rfl] at this

lemma pair [CompleteSpace X.End] [StandardBorelSpace α] [StandardBorelSpace β]
    (h : l.MapsLabel L M) (h' : l.MapsLabel K N) (hc : L.Commutes K) :
    l.MapsLabel (L.pair K) (M.pair N) :=
  pair_right (by rwa [Label.fst_pair hc]) (by rwa [Label.snd_pair hc])
end Link.MapsLabel

lemma label_pair (F : C.Map D) [F.PP] [F.LengthPreserving]
    [Nonempty α] [Nonempty β] [CompleteSpace X.End] [StandardBorelSpace α] [StandardBorelSpace β]
    (dx : F.Dom X) (hc : L.Commutes K) :
    F.label (L.pair K) = (F.label L).pair (F.label K) :=
  ((F.link_mapsLabel dx _).same ((F.link_mapsLabel dx L).pair (F.link_mapsLabel dx K) hc)).eq
variable [Nonempty α]
variable [C.Tensor] [C.Rectangle] [C.ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
variable {K' : Label X'.End β} {N' : Label Y'.End β}
variable {l' : F.Link}
namespace Link.MapsLabel

lemma tensorRight (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l * l').MapsLabel (L.tensorRight X') (M.tensorRight Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by (focus (rewrite [Label.proj_tensorRight, Label.proj_tensorRight,
    l.arr_mul _ _ _ (L.on_proj _), h.proj, arr_id]; rotate_left; exact Arr.on_iff.mpr ⟨Ob.src_id l'.src, Ob.tgt_id l'.src⟩; try with_reducible rfl))⟩

lemma tensorLeft (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l' * l).MapsLabel (L.tensorLeft X') (M.tensorLeft Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by rw [Label.proj_tensorLeft, Label.proj_tensorLeft,
    l'.arr_mul _ _ _ (by exact Arr.on_iff.mpr ⟨Ob.src_id l'.src, Ob.tgt_id l'.src⟩) (L.on_proj _), h.proj, arr_id]⟩

lemma tensor [F.PP] [F.LengthPreserving] [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    (h : l.MapsLabel L M) (h' : l'.MapsLabel K' N') :
    (l * l').MapsLabel (L.tensor K') (M.tensor N') :=
  (h.tensorRight h'.src h'.tgt).pair (h'.tensorLeft h.src h.tgt) (L.commutes_cylinders K')
end Link.MapsLabel
variable (F) [F.PP] [F.LengthPreserving]

lemma label_tensorRight_split (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorRight X')).Intertwines
      ((F.label L).tensorRight (F.ob X')) (F.split X X') := by
  rw [← F.iso_mul_link dx dx']
  exact ((F.link_mapsLabel dx L).tensorRight (F.src_link dx') (F.tgt_link dx')).iso

lemma label_tensorLeft_split (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorLeft X')).Intertwines
      ((F.label L).tensorLeft (F.ob X')) (F.split X' X) := by
  rw [← F.iso_mul_link dx' dx]
  exact ((F.link_mapsLabel dx L).tensorLeft (F.src_link dx') (F.tgt_link dx')).iso

lemma label_tensor_split [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β] (dx : F.Dom X) (dx' : F.Dom X')
    (L : Label X.End α) (K' : Label X'.End β) :
    (F.label (L.tensor K')).Intertwines ((F.label L).tensor (F.label K')) (F.split X X') := by
  rw [← F.iso_mul_link dx dx']
  exact ((F.link_mapsLabel dx L).tensor (F.link_mapsLabel dx' K')).iso
variable [F.StrictMul]

lemma label_tensorRight (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorRight X')).Same ((F.label L).tensorRight (F.ob X')) := by
  apply (F.link_mapsLabel (F.dom_mul dx dx') _).same
  rw [F.link_mul dx dx']
  exact (F.link_mapsLabel dx L).tensorRight (F.src_link dx') (F.tgt_link dx')

lemma label_tensorLeft (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorLeft X')).Same ((F.label L).tensorLeft (F.ob X')) := by
  apply (F.link_mapsLabel (F.dom_mul dx' dx) _).same
  rw [F.link_mul dx' dx]
  exact (F.link_mapsLabel dx L).tensorLeft (F.src_link dx') (F.tgt_link dx')

lemma label_tensor [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β] (dx : F.Dom X) (dx' : F.Dom X')
    (L : Label X.End α) (K' : Label X'.End β) :
    (F.label (L.tensor K')).Same ((F.label L).tensor (F.label K')) := by
  apply (F.link_mapsLabel (F.dom_mul dx dx') _).same
  rw [F.link_mul dx dx']
  exact (F.link_mapsLabel dx L).tensor (F.link_mapsLabel dx' K')
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C06.Split.Transport.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Link.MapsLabel
open Label
variable {C D : Sheet} [C.Length] [C.Ranked] [D.Length] [D.Ranked]
  {F : C.Map D} {a b c : F.Link} {X Y Z : C.Ob} {X' Y' Z' : D.Ob}
  {G : Type*} [MeasurableSpace G]
section
variable [F.PP] [F.LengthPreserving] [Mul G] [MeasurableMul₂ G]
  {L M N : Label X.End G} {L' M' N' : Label X'.End G}

lemma isProd (hl : a.MapsLabel L L') (hm : a.MapsLabel M M') (hn : a.MapsLabel N N')
    (h : IsProd L M N) : IsProd L' M' N' := by
  obtain rfl := hl.src; obtain rfl := hl.tgt
  have e := a.isometry_mapEnd.continuous
  rw [hl.eq_post, hm.eq_post, hn.eq_post]
  exact h.post e

lemma isProd_iff [CompleteSpace X.End] [StandardBorelSpace G]
    (hl : a.MapsLabel L L') (hm : a.MapsLabel M M') (hn : a.MapsLabel N N') :
    IsProd L' M' N' ↔ IsProd L M N := by
  refine ⟨fun h ↦ ?_, isProd hl hm hn⟩
  obtain rfl := hl.src; obtain rfl := hl.tgt
  have e := a.isometry_mapEnd.continuous
  rw [hl.eq_post, hm.eq_post, hn.eq_post] at h
  exact h.of_post e a.isometry_mapEnd.injective
end
variable [C.Tensor] [C.Rectangle] [C.ProductLength] [D.Tensor] [D.Rectangle] [D.ProductLength]
  [F.Sym]
section
variable {L : Label (X*Y).End G} {L' : Label (X'*Y').End G}
  {M : Label (Y*Z).End G} {M' : Label (Y'*Z').End G}
  {N : Label (X*Z).End G} {N' : Label (X'*Z').End G}
section
variable [Nonempty G]

lemma insertFactor (hn : (a*c).MapsLabel N N')
    (sx : a.src = X) (tx : a.tgt = X') (sy : b.src = Y) (ty : b.tgt = Y')
    (sz : c.src = Z) (tz : c.tgt = Z') :
    (a*b*c).MapsLabel (N.insertFactor Y) (N'.insertFactor Y') := by
  subst X X' Y Y' Z Z'
  refine ⟨rfl, rfl, fun s ↦ ?_⟩
  (focus (rewrite [proj_insertFactor, proj_insertFactor, arr_comp _ (a*c*b), arr_comp _ (a*c*b)]; rotate_left; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul a.src.id (b.src.swap c.src)) (Eq.trans (congrArg (fun x => x * (b.src.swap c.src).src) (Ob.src_id a.src)) (congrArg (fun x => a.src * x) (Ob.src_swap b.src c.src)))) (Eq.symm (Eq.trans (src_mul (a * b) c) (Eq.trans (congrArg (fun x => x * c.src) (src_mul a b)) (mul_assoc a.src b.src c.src)))), Eq.trans (Eq.trans (Arr.tgt_mul a.src.id (b.src.swap c.src)) (Eq.trans (congrArg (fun x => x * (b.src.swap c.src).tgt) (Ob.tgt_id a.src)) (congrArg (fun x => a.src * x) (Ob.tgt_swap b.src c.src)))) (Eq.symm (Eq.trans (src_mul (a * c) b) (Eq.trans (congrArg (fun x => x * b.src) (src_mul a c)) (mul_assoc a.src c.src b.src))))⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (N.proj s) b.src.id) (Eq.trans (Eq.trans (congrArg (fun x => x * b.src.id.src) (src_proj N s)) (congrArg (fun x => a.src * c.src * x) (Ob.src_id b.src))) (mul_assoc a.src c.src b.src))) (Eq.symm (Eq.trans (src_mul (a * c) b) (Eq.trans (congrArg (fun x => x * b.src) (src_mul a c)) (mul_assoc a.src c.src b.src)))), Eq.trans (Eq.trans (Arr.tgt_mul (N.proj s) b.src.id) (Eq.trans (Eq.trans (congrArg (fun x => x * b.src.id.tgt) (tgt_proj N s)) (congrArg (fun x => a.src * c.src * x) (Ob.tgt_id b.src))) (mul_assoc a.src c.src b.src))) (Eq.symm (Eq.trans (src_mul (a * c) b) (Eq.trans (congrArg (fun x => x * b.src) (src_mul a c)) (mul_assoc a.src c.src b.src))))⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (N.proj s * b.src.id) (a.src.id * b.src.swap c.src)) (Eq.trans (Arr.src_mul a.src.id (b.src.swap c.src)) (Eq.trans (congrArg (fun x => x * (b.src.swap c.src).src) (Ob.src_id a.src)) (congrArg (fun x => a.src * x) (Ob.src_swap b.src c.src))))) (Eq.symm (Eq.trans (src_mul (a * b) c) (Eq.trans (congrArg (fun x => x * c.src) (src_mul a b)) (mul_assoc a.src b.src c.src)))), Eq.trans (Eq.trans (Arr.tgt_comp (N.proj s * b.src.id) (a.src.id * b.src.swap c.src)) (Eq.trans (Arr.tgt_mul (N.proj s) b.src.id) (Eq.trans (Eq.trans (congrArg (fun x => x * b.src.id.tgt) (tgt_proj N s)) (congrArg (fun x => a.src * c.src * x) (Ob.tgt_id b.src))) (mul_assoc a.src c.src b.src)))) (Eq.symm (Eq.trans (src_mul (a * c) b) (Eq.trans (congrArg (fun x => x * b.src) (src_mul a c)) (mul_assoc a.src c.src b.src))))⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul a.src.id (c.src.swap b.src)) (Eq.trans (congrArg (fun x => x * (c.src.swap b.src).src) (Ob.src_id a.src)) (congrArg (fun x => a.src * x) (Ob.src_swap c.src b.src)))) (Eq.symm (Eq.trans (src_mul (a * c) b) (Eq.trans (congrArg (fun x => x * b.src) (src_mul a c)) (mul_assoc a.src c.src b.src)))), Eq.trans (Eq.trans (Arr.tgt_mul a.src.id (c.src.swap b.src)) (Eq.trans (congrArg (fun x => x * (c.src.swap b.src).tgt) (Ob.tgt_id a.src)) (congrArg (fun x => a.src * x) (Ob.tgt_swap c.src b.src)))) (Eq.symm (Eq.trans (src_mul (a * b) c) (Eq.trans (congrArg (fun x => x * c.src) (src_mul a b)) (mul_assoc a.src b.src c.src))))⟩; try with_reducible rfl))
  (focus (rewrite [arr_mul (a*c) b (a*c), hn.proj, arr_id, mul_assoc a c, mul_assoc a b,
    arr_mul, arr_mul, arr_swap, arr_swap, arr_id]; rotate_left; exact Arr.on_iff.mpr ⟨Ob.src_id a.src, Ob.tgt_id a.src⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap b.src c.src) (Eq.symm (src_mul b c)), Eq.trans (Ob.tgt_swap b.src c.src) (Eq.symm (src_mul c b))⟩; exact Arr.on_iff.mpr ⟨Ob.src_id a.src, Ob.tgt_id a.src⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap c.src b.src) (Eq.symm (src_mul c b)), Eq.trans (Ob.tgt_swap c.src b.src) (Eq.symm (src_mul b c))⟩; exact Arr.on_iff.mpr ⟨Eq.trans (src_proj N s) (Eq.symm (src_mul a c)), Eq.trans (tgt_proj N s) (Eq.symm (src_mul a c))⟩; exact Arr.on_iff.mpr ⟨Ob.src_id b.src, Ob.tgt_id b.src⟩; try with_reducible rfl))

private lemma via23 (hm : (b*c).MapsLabel M M') (sx : a.src = X) (tx : a.tgt = X') :
    (a*b*c).MapsLabel ((M.tensorLeft X).rehost (X*Y*Z)) ((M'.tensorLeft X').rehost (X'*Y'*Z')) := by
  rw [mul_assoc a]
  exact (hm.tensorLeft sx tx).congr (rehost_same _ (by exact Eq.symm (mul_assoc X Y Z))).symm (rehost_same _ (by exact Eq.symm (mul_assoc X' Y' Z'))).symm
end
variable [F.PP] [F.LengthPreserving] [Group G] [MeasurableMul₂ G]
  (hl : (a*b).MapsLabel L L') (hm : (b*c).MapsLabel M M') (hn : (a*c).MapsLabel N N')
  (sx : a.src = X) (tx : a.tgt = X') (sy : b.src = Y) (ty : b.tgt = Y')
  (sz : c.src = Z) (tz : c.tgt = Z')
include hl hm hn sx tx sy ty sz tz

lemma triangle (h : Triangle L M N) : Triangle L' M' N' :=
  (hl.tensorRight sz tz).isProd (hm.via23 sx tx) (hn.insertFactor sx tx sy ty sz tz) h

lemma triangle_iff [CompleteSpace (X*Y*Z).End] [StandardBorelSpace G] :
    Triangle L' M' N' ↔ Triangle L M N :=
  (hl.tensorRight sz tz).isProd_iff (hm.via23 sx tx) (hn.insertFactor sx tx sy ty sz tz)
end
variable [F.PP] [F.LengthPreserving] [Group G] [MeasurableMul₂ G]
  {L : Label (X*X).End G} {L' : Label (X'*X').End G}
  {U : Label X.End G} {U' : Label X'.End G}
  (hl : (a*a).MapsLabel L L')
include hl

lemma isCocycle (sx : a.src = X) (tx : a.tgt = X') (h : L.IsCocycle) : L'.IsCocycle :=
  hl.triangle hl hl sx tx sx tx sx tx h

lemma isCocycle_iff [CompleteSpace (X*X*X).End] [StandardBorelSpace G]
    (sx : a.src = X) (tx : a.tgt = X') : L'.IsCocycle ↔ L.IsCocycle :=
  hl.triangle_iff hl hl sx tx sx tx sx tx

lemma splits (hu : a.MapsLabel U U') (h : L.Splits U) : L'.Splits U' :=
  (hu.tensorRight hu.src hu.tgt).isProd hl (hu.tensorLeft hu.src hu.tgt) h

lemma splits_iff [CompleteSpace (X*X).End] [StandardBorelSpace G]
    (hu : a.MapsLabel U U') : L'.Splits U' ↔ L.Splits U :=
  (hu.tensorRight hu.src hu.tgt).isProd_iff hl (hu.tensorLeft hu.src hu.tgt)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Link.MapsLabel
end
end

-- Cat.Slice.TensorDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} [C.Tensor]

def mul (s t : C.Slice) : C.Slice :=
  ⟨s.host * t.host, s.mid * t.mid, s.obj * t.obj, s.i * t.i, s.p * t.p⟩

instance : Monoid C.Slice where
  mul := mul
  one := ⟨1, 1, 1, 1, 1⟩
  mul_assoc s t u := by apply Slice.ext <;> exact mul_assoc _ _ _
  one_mul s := by apply Slice.ext <;> exact one_mul _
  mul_one s := by apply Slice.ext <;> exact mul_one _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- Cat.Slice.Tensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable [C.Tensor] {s' t' u' : C.Slice} {f' g' : C.Arr}

@[simp] theorem host_mul (s t : C.Slice) :
    (s * t).host = s.host * t.host := rfl

@[simp] theorem mid_mul (s t : C.Slice) :
    (s * t).mid = s.mid * t.mid := rfl

@[simp] theorem obj_mul (s t : C.Slice) :
    (s * t).obj = s.obj * t.obj := rfl

@[simp] theorem i_mul (s t : C.Slice) :
    (s * t).i = s.i * t.i := rfl

@[simp] theorem p_mul (s t : C.Slice) :
    (s * t).p = s.p * t.p := rfl

@[simp] theorem host_one :
    (1 : C.Slice).host = 1 := rfl

@[simp] theorem mid_one :
    (1 : C.Slice).mid = 1 := rfl

@[simp] theorem obj_one :
    (1 : C.Slice).obj = 1 := rfl

@[simp] theorem i_one :
    (1 : C.Slice).i = 1 := rfl

@[simp] theorem p_one :
    (1 : C.Slice).p = 1 := rfl

theorem whole_mul (X Y : C.Ob) : (X*Y).whole = X.whole*Y.whole :=
  Slice.ext rfl rfl rfl (Ob.id_mul X Y) (Ob.id_mul X Y)

theorem whole_one : (1 : C.Ob).whole = 1 :=
  Slice.ext rfl rfl rfl Ob.id_one Ob.id_one

@[simp] theorem valid_one : (1 : C.Slice).Valid := by rw [← whole_one]; exact Ob.valid_whole 1

theorem Valid.mul_flat [C.RightExact] (hs : s.Valid) (ht : t.Valid)
    (x : s.host.Flat) (y : t.mid.Flat) : (s*t).Valid := by
  refine ⟨hs.i.mul ht.i, hs.p.mul ht.p, ?_, hs.epi.mul ht.epi⟩
  rw [i_mul, Arr.mul_eq_comp', hs.i.tgt, ht.i.src]
  exact (x.mono_id_mul ht.mono).comp (y.mono_mul_id hs.mono) (by exact Eq.trans (Eq.trans (Arr.tgt_mul s.i t.mid.id) (Eq.trans (congrArg (fun x => x * t.mid.id.tgt) (tgt_i hs)) (congrArg (fun x => s.host * x) (Ob.tgt_id t.mid)))) (Eq.symm (Eq.trans (Arr.src_mul s.host.id t.i) (Eq.trans (congrArg (fun x => x * t.i.src) (Ob.src_id s.host)) (congrArg (fun x => s.host * x) (src_i ht))))))

theorem Valid.mul_whole (h : s.Valid) (x : X.Flat) : (s*X.whole).Valid :=
  ⟨h.i.mul X.valid_whole.i, h.p.mul X.valid_whole.p,
    x.mono_mul_id h.mono, x.epi_mul_id h.epi⟩

theorem Valid.whole_mul (h : s.Valid) (x : X.Flat) : (X.whole*s).Valid :=
  ⟨X.valid_whole.i.mul h.i, X.valid_whole.p.mul h.p,
    x.mono_id_mul h.mono, x.epi_id_mul h.epi⟩

theorem Over.mul_of_valid (l : Over s t f g) (r : Over s' t' f' g')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Over (s*s') (t*t') (f*f') (g*g') := by
  obtain ⟨a,ha,ia,pa⟩ := l.sq
  obtain ⟨b,hb,ib,pb⟩ := r.sq
  have := l.arr; have := r.arr; have := l.obj; have := r.obj
  refine ⟨vs,vt,l.arr.mul r.arr,l.obj.mul r.obj,a*b,ha.mul hb,?_,?_⟩
  · (focus (rewrite [i_mul,i_mul,← Arr.comp_mul_comp,ia,ib,Arr.comp_mul_comp]; rotate_left; exact Eq.trans (Arr.on_iff.mp ha).right (Eq.symm (Valid.src_i (over_iff.mp l).left.right)); exact Eq.trans (Arr.on_iff.mp hb).right (Eq.symm (Valid.src_i (over_iff.mp r).left.right)); (expose_names; exact Eq.trans (Valid.tgt_i (over_iff.mp l).left.left) (Eq.symm (Arr.on_iff.mp this_1).left)); (expose_names; exact Eq.trans (Valid.tgt_i (over_iff.mp r).left.left) (Eq.symm (Arr.on_iff.mp this_2).left)); try with_reducible rfl))
  · (focus (rewrite [p_mul,p_mul,← Arr.comp_mul_comp,pa,pb,Arr.comp_mul_comp]; rotate_left; exact Eq.trans (Arr.on_iff.mp ha).right (Eq.symm (Valid.src_p (over_iff.mp l).left.right)); exact Eq.trans (Arr.on_iff.mp hb).right (Eq.symm (Valid.src_p (over_iff.mp r).left.right)); (expose_names; exact Eq.trans (Valid.tgt_p (over_iff.mp l).left.left) (Eq.symm (Arr.on_iff.mp this_3).left)); exact Eq.trans (Valid.tgt_p (over_iff.mp r).left.left) (Eq.symm (Arr.on_iff.mp this).left); try with_reducible rfl))

theorem Valid.over_swap_of_valid (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) (w : (t*s).Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨v,w, by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap s.host t.host) (Eq.symm (host_mul s t)), Eq.trans (Ob.tgt_swap s.host t.host) (Eq.symm (host_mul t s))⟩, by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap s.obj t.obj) (Eq.symm (obj_mul s t)), Eq.trans (Ob.tgt_swap s.obj t.obj) (Eq.symm (obj_mul t s))⟩, s.mid.swap t.mid, by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap s.mid t.mid) (Eq.symm (mid_mul s t)), Eq.trans (Ob.tgt_swap s.mid t.mid) (Eq.symm (mid_mul t s))⟩, Ob.swap_nat_on hs.i ht.i,
    Ob.swap_nat_on hs.p ht.p⟩

theorem SubFlat.mul_of_valid (l : SubFlat s t u) (r : SubFlat s' t' u')
    (vs : (s*s').Valid) (vt : (t*t').Valid) (vu : (u*u').Valid) :
    SubFlat (s*s') (t*t') (u*u') := by
  obtain ⟨g, lg, rg⟩ := l.witness
  obtain ⟨k, lk, rk⟩ := r.witness
  have valid : (u.mid.whole*u'.mid.whole).Valid := by rw [← whole_mul]; exact Ob.valid_whole (u.mid * u'.mid)
  apply SubFlat.of_witness (g := g*k) vu <;> rw [mid_mul,whole_mul]
  · exact lg.mul_of_valid lk valid vs
  · exact rg.mul_of_valid rk valid vt

theorem Same.mul_of_valid (l : Same s t) (r : Same s' t')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Same (s*s') (t*t') := by
  have h := l.passesOver.mul_of_valid r.passesOver vs vt
  have k := l.symm.passesOver.mul_of_valid r.symm.passesOver vt vs
  rw [← Ob.id_mul,← Ob.id_mul] at h k
  exact h.same (le_antisymm h.hi k.hi)
section
variable [C.Biexact]

theorem Valid.mul (hs : s.Valid) (ht : t.Valid) : (s*t).Valid :=
  hs.mul_flat ht (by exact Ob.flat s.host) (by exact Ob.flat t.mid)

theorem Over.mul (l : Over s t f g) (r : Over s' t' f' g') :
    Over (s*s') (t*t') (f*f') (g*g') :=
  l.mul_of_valid r (by exact Valid.mul (over_iff.mp l).left.left (over_iff.mp r).left.left) (by exact Valid.mul (over_iff.mp l).left.right (over_iff.mp r).left.right)

theorem Span.mul (l : Span s t f) (r : Span s' t' f') : Span (s*s') (t*t') (f*f') :=
  (l.passesOver.mul r.passesOver).span

theorem Valid.over_swap (hs : s.Valid) (ht : t.Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  hs.over_swap_of_valid ht (by exact mul hs ht) (by exact mul ht hs)

theorem SubFlat.mul (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat (s*s') (t*t') (u*u') :=
  l.mul_of_valid r (l.fst.mul r.fst) (l.snd.mul r.snd) (l.tot.mul r.tot)

theorem Same.mul (l : Same s t) (r : Same s' t') : Same (s*s') (t*t') :=
  l.mul_of_valid r (l.src.mul r.src) (l.tgt.mul r.tgt)

theorem Flatten.over_mul (l : Flatten s t u) (r : Flatten s' t' u') {v : C.Slice}
    (vflat : Flatten (s*s') (t*t') v) :
    Over (u*u') v (u*u').host.id (u*u').obj.id :=
  (l.sub.mul r.sub).over_id vflat
end
section
variable [C.Rectangle]

theorem hi_mul (s t : C.Slice) : (s*t).hi = s.hi*t.hi := Arr.im_mul _ _
namespace Valid
variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem push_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V := by
  (focus (rewrite [push,push,push,p_mul,← Arr.map_mul_cut]; rotate_left; exact le_trans (Arr.comap_le_full s.i U) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ s.p.src.full) (src_i hs)) (congrArg (fun x => s.mid.full ≤ x.full) (src_p hs))) (le_refl s.mid.full)); exact le_trans (Arr.comap_le_full t.i V) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ t.p.src.full) (src_i ht)) (congrArg (fun x => t.mid.full ≤ x.full) (src_p ht))) (le_refl t.mid.full)); try with_reducible rfl))
  congr 1
  apply (v.mono.map_inj (by exact Arr.comap_le_full (s * t).i (U * V)) (by rw [v.i.src]; exact Eq.mpr (congrArg (fun x => s.i.comap U * t.i.comap V ≤ x.full) (mid_mul s t)) (Cut.mul_le_full (le_trans (Arr.comap_le_full s.i U) (Eq.mpr (congrArg (fun x => x.full ≤ s.mid.full) (src_i hs)) (le_refl s.mid.full))) (le_trans (Arr.comap_le_full t.i V) (Eq.mpr (congrArg (fun x => x.full ≤ t.mid.full) (src_i ht)) (le_refl t.mid.full)))))).mp
  have h : U*V ≤ (s*t).hi := by rw [hi_mul]; exact mul_le_mul' hu hv
  (focus (rewrite [Arr.map_comap_of_le h, i_mul, Arr.map_mul_cut,
    Arr.map_comap_of_le hu, Arr.map_comap_of_le hv]; rotate_left; exact Arr.comap_le_full s.i U; exact Arr.comap_le_full t.i V; try with_reducible rfl))

theorem pull_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo := by
  have e := hs.push_mul_of_valid ht v (s.pull_le_hi U) (t.pull_le_hi V)
  rw [hs.push_pull hu, ht.push_pull hv] at e
  have h : s.pull U * t.pull V ≤ (s*t).hi := by
    rw [hi_mul]
    exact mul_le_mul' (s.pull_le_hi _) (t.pull_le_hi _)
  rw [← e,v.pull_push',inf_eq_left.mpr h]

theorem lo_mul [C.Reg] [C.RightExact] :
    (s*t).lo = s.lo * t.hi ⊔ s.hi * t.lo := by
  (focus (rewrite [lo_eq,i_mul,p_mul,hs.epi.ker_mul_rect ht.epi,Arr.map_sup,hs.p_src,ht.p_src,
    Arr.map_mul_cut,Arr.map_mul_cut]; rotate_left; exact le_refl s.i.src.full; exact le_trans (Arr.ker_le_full t.p) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ t.i.src.full) (src_p ht)) (congrArg (fun x => t.mid.full ≤ x.full) (src_i ht))) (le_refl t.mid.full)); exact le_trans (Arr.ker_le_full s.p) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ s.i.src.full) (src_p hs)) (congrArg (fun x => s.mid.full ≤ x.full) (src_i hs))) (le_refl s.mid.full)); exact le_refl t.i.src.full; try with_reducible rfl))
  rfl
variable [C.Biexact]

theorem push_mul (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V :=
  hs.push_mul_of_valid ht (hs.mul ht) hu hv

theorem pull_mul (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo :=
  hs.pull_mul_of_valid ht (hs.mul ht) hu hv

theorem push_mul_any [C.PureRects] (hu : U ≤ s.host.full) (hv : V ≤ t.host.full) :
    (s*t).push (U*V) = s.push U * t.push V := by
  rw [← (hs.mul ht).push_inf_hi,hi_mul,
    Cut.mul_inf_mul_cut hu hs.hi_le hv ht.hi_le,
    hs.push_mul ht inf_le_right inf_le_right, hs.push_inf_hi, ht.push_inf_hi]
end Valid
section
variable [C.Reg] [C.RightExact]

theorem Valid.lo_mul_whole (hs : s.Valid) (X : C.Ob) :
    (s*X.whole).lo = s.lo * X.full := by
  simp [hs.lo_mul X.valid_whole]

theorem Valid.lo_whole_mul (hs : s.Valid) (X : C.Ob) :
    (X.whole*s).lo = X.full * s.lo := by
  simp [X.valid_whole.lo_mul hs]

theorem Valid.pull_mul_whole (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (s*X.whole).pull (U*X.full) = s.pull U * X.full := by
  rw [hs.pull_mul_of_valid (V := X.full) X.valid_whole (hs.mul_whole x) hu le_rfl, Ob.pull_whole,
      inf_idem,hs.lo_mul_whole,sup_eq_left.mpr (mul_le_mul' (s.lo_le_pull _) le_rfl)]

theorem Valid.pull_whole_mul (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (X.whole*s).pull (X.full*U) = X.full * s.pull U := by
  rw [X.valid_whole.pull_mul_of_valid (U := X.full) hs (hs.whole_mul x) le_rfl hu, Ob.pull_whole,
      inf_idem,hs.lo_whole_mul,sup_eq_left.mpr (mul_le_mul' le_rfl (s.lo_le_pull _))]

theorem Flatten.mul_whole (h : Flatten s t u) (x : X.Flat) :
    Flatten (s*X.whole) (t*X.whole) (u*X.whole) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (h.sub.mul_of_valid w.sub (h.fst.mul_whole x) (h.snd.mul_whole x)
    (h.tot.mul_whole x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_mul_whole x,h.hi]
  rw [h.mid]; exact h.snd.hi_le

theorem Flatten.whole_mul (h : Flatten s t u) (x : X.Flat) :
    Flatten (X.whole*s) (X.whole*t) (X.whole*u) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (w.sub.mul_of_valid h.sub (h.fst.whole_mul x) (h.snd.whole_mul x)
    (h.tot.whole_mul x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_whole_mul x,h.hi]
  rw [h.mid]; exact h.snd.hi_le
end
end

theorem Valid.over_plusMul_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (((Sheet.HasPlus.plus s t))*u).Valid) (b : ((Sheet.HasPlus.plus (s*u) (t*u))).Valid) :
    Over (((Sheet.HasPlus.plus s t))*u) ((Sheet.HasPlus.plus (s*u) (t*u)))
      (Ob.plusMul s.host t.host u.host) (Ob.plusMul s.obj t.obj u.obj) ∧
    (Ob.plusMul s.host t.host u.host).map (((Sheet.HasPlus.plus s t))*u).hi = ((Sheet.HasPlus.plus (s*u) (t*u))).hi := by
  have e : (Sheet.Arr.comp (Ob.plusMul s.host t.host u.host) ((((Sheet.HasPlus.plus s t))*u).i)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (s*u) (t*u))).i) (Ob.plusMul s.mid t.mid u.mid)) :=
    Ob.plusMul_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_plusMul s.host t.host u.host) (Eq.symm (Eq.trans (host_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.host) (host_plus s t)))), Eq.trans (Ob.tgt_plusMul s.host t.host u.host) (Eq.symm (Eq.trans (host_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).host) (host_mul s u)) (congrArg (fun x => HasPlus.plus (s.host * u.host) x) (host_mul t u)))))⟩,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_plusMul s.obj t.obj u.obj) (Eq.symm (Eq.trans (obj_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.obj) (obj_plusP s t)))), Eq.trans (Ob.tgt_plusMul s.obj t.obj u.obj) (Eq.symm (Eq.trans (obj_plusP (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).obj) (obj_mul s u)) (congrArg (fun x => HasPlus.plus (s.obj * u.obj) x) (obj_mul t u)))))⟩,_,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_plusMul s.mid t.mid u.mid) (Eq.symm (Eq.trans (mid_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.mid) (mid_plus s t)))), Eq.trans (Ob.tgt_plusMul s.mid t.mid u.mid) (Eq.symm (Eq.trans (mid_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).mid) (mid_mul s u)) (congrArg (fun x => HasPlus.plus (s.mid * u.mid) x) (mid_mul t u)))))⟩,e,Ob.plusMul_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by exact Arr.Iso.epi (Ob.iso_plusMul s.mid t.mid u.mid)) (by exact Eq.trans (Ob.tgt_plusMul s.mid t.mid u.mid) (Eq.symm (Eq.trans (src_i b) (Eq.trans (mid_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).mid) (mid_mul s u)) (congrArg (fun x => HasPlus.plus (s.mid * u.mid) x) (mid_mul t u)))))))]
    rfl

theorem Valid.over_mulPlus_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (u*((Sheet.HasPlus.plus s t))).Valid) (b : ((Sheet.HasPlus.plus (u*s) (u*t))).Valid) :
    Over (u*((Sheet.HasPlus.plus s t))) ((Sheet.HasPlus.plus (u*s) (u*t)))
      (Ob.mulPlus u.host s.host t.host) (Ob.mulPlus u.obj s.obj t.obj) ∧
    (Ob.mulPlus u.host s.host t.host).map (u*((Sheet.HasPlus.plus s t))).hi = ((Sheet.HasPlus.plus (u*s) (u*t))).hi := by
  have e : (Sheet.Arr.comp (Ob.mulPlus u.host s.host t.host) ((u*((Sheet.HasPlus.plus s t))).i)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (u*s) (u*t))).i) (Ob.mulPlus u.mid s.mid t.mid)) :=
    Ob.mulPlus_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_mulPlus u.host s.host t.host) (Eq.symm (Eq.trans (host_mul u (HasPlus.plus s t)) (congrArg (fun x => u.host * x) (host_plus s t)))), Eq.trans (Ob.tgt_mulPlus u.host s.host t.host) (Eq.symm (Eq.trans (host_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (u * t).host) (host_mul u s)) (congrArg (fun x => HasPlus.plus (u.host * s.host) x) (host_mul u t)))))⟩,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_mulPlus u.obj s.obj t.obj) (Eq.symm (Eq.trans (obj_mul u (HasPlus.plus s t)) (congrArg (fun x => u.obj * x) (obj_plusP s t)))), Eq.trans (Ob.tgt_mulPlus u.obj s.obj t.obj) (Eq.symm (Eq.trans (obj_plusP (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (u * t).obj) (obj_mul u s)) (congrArg (fun x => HasPlus.plus (u.obj * s.obj) x) (obj_mul u t)))))⟩,_,by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_mulPlus u.mid s.mid t.mid) (Eq.symm (Eq.trans (mid_mul u (HasPlus.plus s t)) (congrArg (fun x => u.mid * x) (mid_plus s t)))), Eq.trans (Ob.tgt_mulPlus u.mid s.mid t.mid) (Eq.symm (Eq.trans (mid_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (u * t).mid) (mid_mul u s)) (congrArg (fun x => HasPlus.plus (u.mid * s.mid) x) (mid_mul u t)))))⟩,e,Ob.mulPlus_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by exact Arr.Iso.epi (Ob.iso_mulPlus u.mid s.mid t.mid)) (by exact Eq.trans (Ob.tgt_mulPlus u.mid s.mid t.mid) (Eq.symm (Eq.trans (src_i b) (Eq.trans (mid_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (u * t).mid) (mid_mul u s)) (congrArg (fun x => HasPlus.plus (u.mid * s.mid) x) (mid_mul u t)))))))]
    rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- C06.Split.Integral.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Sheet Ob Arr Coh
namespace IntegralOn
variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {L : Label X.End α} {M : Label Y.End α} {f : W.G.Arr}

lemma of_measurable (h : ∀ s, MeasurableSet s → W.Integral A A (L.proj s)) :
    L.IntegralOn A where
  proj s := by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [proj_nonmeas _ hs, ← proj_empty L]
      exact h _ .empty

lemma const (ha : W.Bundle A) (hx : X = W.η.ob A) (x : α) :
    (Label.const X.End x).IntegralOn A := by
  subst X
  refine of_measurable fun s hs ↦ ?_
  rw [proj_const _ hs]
  split
  · exact W.integral_id ha
  · exact W.integral_zero ha ha

lemma map (h : L.IntegralOn A) {g : α → β} (hg : Measurable g) :
    (L.map g).IntegralOn A :=
  of_measurable fun s hs ↦ by rw [proj_map _ hg hs]; exact h.proj _

lemma reg (h : L.IntegralOn A) (s : Set α) : W.Reg A (L.cut s) := by
  have e := (h.proj s).reg_map h.bundle.reg_full
  rw [← (h.proj s).on.src] at e
  exact e

lemma transport (h : L.IntegralOn A) (hf : W.Isom A B f) (e : L.Intertwines M f) :
    M.IntegralOn B where
  proj s := by
    rw [e.proj_eq hf.iso]
    exact hf.toIntegral.comp ((h.proj s).comp hf.inv.toIntegral)
section
variable [W.Strict] [Nonempty α]

lemma tensorLeft (h : L.IntegralOn A) (hb : W.Bundle B) :
    (L.tensorLeft (W.η.ob B)).IntegralOn (B*A) where
  proj s := by rw [proj_tensorLeft]; exact (W.integral_id hb).mul (h.proj s)

lemma tensorRight (h : L.IntegralOn A) (hb : W.Bundle B) :
    (L.tensorRight (W.η.ob B)).IntegralOn (A*B) where
  proj s := by rw [proj_tensorRight]; exact (h.proj s).mul (W.integral_id hb)

lemma insertFactor {N : Label (W.η.ob A * W.η.ob D).End α} (h : N.IntegralOn (A*D))
    (ha : W.Bundle A) (hb : W.Bundle B) (hd : W.Bundle D) :
    (N.insertFactor (W.η.ob B)).IntegralOn (A*B*D) := by
  refine (h.tensorRight hb).transport ?_ (N.into_insert_right _)
  rw [mul_assoc, mul_assoc]
  exact (W.isom_id ha).mul (W.isom_swap hd hb)
end
variable {i p : W.C.Arr}

lemma of_mono (h : L.IntegralOn A) (hi : (Sheet.Arr.On i B A)) (m : i.Mono)
    (hs : W.Saturated A i.im) (e : M.Intertwines L (W.η.arr i)) : M.IntegralOn B where
  proj s := by
    have ey : Y = W.η.ob B := e.on.src.symm.trans (by exact Eq.trans (W.η.src_arr i) (congrArg (fun x => W.η.5 x) (on_iff.mp hi).left))
    apply (W.integral_cancel_mono h.bundle hi m hs (by exact Eq.trans (tgt_proj M s) ey)).mp
    rw [e.commP]
    exact (h.proj s).comp (W.integral_eta (h.bundle.of_mono hi m) h.bundle hi)

lemma of_epi (h : L.IntegralOn A) (hp : (Sheet.Arr.On p A B)) (j : p.Epi)
    (hb : W.Bundle B) (e : L.Intertwines M (W.η.arr p)) : M.IntegralOn B where
  proj s := by
    have ey : Y = W.η.ob B := e.on.tgt.symm.trans (by exact Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).right))
    apply (W.integral_cancel_epi h.bundle hb hp j (by exact Eq.trans (src_proj M s) ey)).mp
    rw [← e.commP]
    exact (W.integral_eta h.bundle hb hp).comp (h.proj s)
end IntegralOn
variable {C : Sheet} [C.Length] [C.Ranked] {α : Type*} [MeasurableSpace α]
section
variable {s : C.Slice} {X Y : C.Ob} {L : Label X.End α} {M : Label Y.End α}

def OnSlice (s : C.Slice) (L : Label X.End α) (M : Label Y.End α) : Prop :=
  ∃ K : Label s.mid.End α, K.Intertwines L s.i ∧ K.Intertwines M s.p

lemma onSlice_whole (L : Label X.End α) : OnSlice X.whole L L :=
  ⟨L, L.intertwines_id, L.intertwines_id⟩

lemma exists_onSlice (v : s.Valid) (hx : s.host = X) (hy : s.obj = Y)
    (hl : L.Stable s.lo) (hh : L.Stable s.hi) :
    ∃ M : Label Y.End α, OnSlice s L M := by
  subst X Y
  obtain ⟨K, i⟩ := L.exists_pull v.i v.mono hh
  have g := i.comap_stable hl
  rw [v.comap_lo] at g
  obtain ⟨M, p⟩ := K.exists_push v.p v.epi g
  exact ⟨M, K, i, p⟩
namespace OnSlice
variable (h : OnSlice s L M)
include h

lemma stable_lo : L.Stable s.lo :=
  let ⟨_, i, p⟩ := h
  i.map_stable p.stable_ker

lemma stable_hi : L.Stable s.hi :=
  let ⟨_, i, _⟩ := h
  i.stable_im

lemma pull_cut (E : Set α) : s.pull (M.cut E) = s.lo ⊔ s.hi ⊓ L.cut E := by
  obtain ⟨_, i, p⟩ := h
  rw [Slice.pull, p.comap_cut, map_sup, i.map_cut, s.hi_eq, s.lo_eq, sup_comm]
end OnSlice
end
section
variable {W : Coh} {s : W.C.Slice} {X Y : W.G.Ob} {L : Label X.End α} {M : Label Y.End α}

lemma IntegralOn.slice (h : L.IntegralOn s.host) (v : W.Sat s)
    (e : OnSlice (W.η.slice s) L M) : M.IntegralOn s.obj := by
  obtain ⟨K, i, p⟩ := e
  exact (h.of_mono v.valid.i v.valid.mono v.hi i).of_epi v.valid.p v.valid.epi v.obj p
end

lemma Triangle.slice [C.Tensor] [C.Biexact] [C.Rectangle] [C.ProductLength]
    [Group α] [MeasurableMul₂ α] {a b c : C.Slice}
    {L : Label (a.host * b.host).End α} {M : Label (b.host * c.host).End α}
    {N : Label (a.host * c.host).End α}
    {L' : Label (a.obj * b.obj).End α} {M' : Label (b.obj * c.obj).End α}
    {N' : Label (a.obj * c.obj).End α}
    (va : a.Valid) (vb : b.Valid) (vc : c.Valid)
    (hl : OnSlice (a*b) L L') (hm : OnSlice (b*c) M M') (hn : OnSlice (a*c) N N')
    (h : Triangle L M N) : Triangle L' M' N' := by
  obtain ⟨_, il, pl⟩ := hl
  obtain ⟨_, im, pm⟩ := hm
  obtain ⟨_, j, q⟩ := hn
  exact (h.of_mono va.i vb.i vc.i il im j ((va.mono.mul vb.mono).mul vc.mono)).of_epi
    va.p vb.p vc.p pl pm q ((va.epi.mul vb.epi).mul vc.epi)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
end
end

-- C06.Split.LabelCuts.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Sheet Sheet.Ob Sheet.Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR Set MeasureTheory
noncomputable section
variable {C : Sheet} [C.Length] {X : C.Ob} {α : Type*} [MeasurableSpace α]

structure CutData (X : C.Ob) (ν : Measure α) (u : Set α → C.Cut) : Prop where
  top : u univ = X.full
  union {s t} : MeasurableSet s → MeasurableSet t → u (s ∪ t) = u s ⊔ u t
  size {s} : MeasurableSet s → len (u s) = ν.real s
namespace CutData
variable {ν : Measure α} {u : Set α → C.Cut} {s t : Set α} (h : CutData X ν u)
include h

private def e (_h : CutData X ν u) (s : Set α) : X.End :=
  ⟨X.project (u s) (u sᶜ), by exact on_iff.mpr ⟨src_project X (u s) (u sᶜ), tgt_project X (u s) (u sᶜ)⟩⟩

private lemma mono (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    u s ≤ u t :=
  le_sup_left.trans_eq ((h.union hs ht).symm.trans (congrArg u (union_eq_self_of_subset_left hst)))

private lemma sup_compl (hs : MeasurableSet s) : u s ⊔ u sᶜ = X.full := by
  rw [← h.union hs hs.compl, union_compl_self, h.top]
variable [C.Ranked] [IsFiniteMeasure ν]

private lemma disjoint (hs : MeasurableSet s) : Disjoint (u s) (u sᶜ) := by
  have v := len_val (u s) (u sᶜ)
  rw [← h.union hs hs.compl, h.size (hs.union hs.compl), h.size hs, h.size hs.compl] at v
  unfold Measure.real at v
  rw [measure_union disjoint_compl_right hs.compl,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at v
  exact disjoint_iff.mpr (Cut.len_eq_zero.mp (add_eq_right.mp v))

private lemma proj (hs : MeasurableSet s) : (h.e s).arr.ProjOn X (u s) :=
  projOn_project (h.disjoint hs) (h.sup_compl hs)

private lemma ker (hs : MeasurableSet s) : (h.e s).arr.ker = u sᶜ :=
  ker_project (h.disjoint hs) (h.sup_compl hs)

private lemma kills (hs : MeasurableSet s) {x : C.El} (hx : x ∈ u sᶜ) :
    (h.e s).arr x = 0 := (mem_ker.mp ((h.ker hs).symm ▸ hx)).2

private lemma univ_e : h.e univ = 1 :=
  Hom.ext ((h.e _).on.ext (1 : X.End).on fun _ hx =>
    ((h.proj .univ).fix (h.top.symm ▸ hx)).trans (id_apply hx).symm)

private lemma compl_e (hs : MeasurableSet s) : h.e sᶜ = 1 - h.e s := by
  have hr := project_im_ker (h.proj hs).rest
  rw [(h.proj hs).im_rest, (h.proj hs).ker_rest, h.ker hs, (h.proj hs).im] at hr
  apply Hom.ext
  change X.project (u sᶜ) (u sᶜᶜ) = X.id - _
  rw [compl_compl, hr, rest, (h.e _).on.src]

private lemma inter_e (hs : MeasurableSet s) (ht : MeasurableSet t) :
    h.e (s ∩ t) = h.e s * h.e t := by
  have hst := hs.inter ht
  have ht' : u t = u (s ∩ t) ⊔ u (sᶜ ∩ t) := by
    rw [← h.union hst (hs.compl.inter ht), ← union_inter_distrib_right,
      union_compl_self, univ_inter]
  apply Hom.ext
  refine (h.e _).on.ext (h.e s * h.e t).on ?_
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Cut.mem_sup.mp ((h.sup_compl ht).symm ▸ hx)
  change _ = ((Sheet.Arr.comp ((h.e s).arr) ((h.e t).arr))) _
  rw [comp_apply, map_add, map_add, (h.proj ht).fix ha, h.kills ht hb, add_zero,
    h.kills hst (h.mono ht.compl hst.compl (compl_subset_compl.mpr inter_subset_right) hb), add_zero]

  rw [ht'] at ha
  obtain ⟨a, ha₂, c, hc, rfl⟩ := Cut.mem_sup.mp ha
  have hc' : c ∈ u sᶜ := h.mono (hs.compl.inter ht) hs.compl inter_subset_left hc
  rw [map_add, map_add, (h.proj hst).fix ha₂, (h.proj hs).fix (h.mono hst hs inter_subset_left ha₂),
    h.kills hs hc', h.kills hst
      (h.mono hs.compl hst.compl (compl_subset_compl.mpr inter_subset_left) hc')]

private lemma size_e (hs : MeasurableSet s) : ν s = ENNReal.ofReal (rr (h.e s)) := by
  rw [Hom.rr_eq]
  change _ = ENNReal.ofReal (len (h.e s).arr.im)
  rw [(h.proj hs).im, h.size hs, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

def label (h : CutData X ν u) : Label X.End α :=
  ofEvent h.e ν h.univ_e h.compl_e h.inter_e h.size_e

lemma cut_label (hs : MeasurableSet s) : h.label.cut s = u s := by
  rw [cut, Label.proj, label, event_ofEvent hs]
  exact (h.proj hs).im

lemma law_label : h.label.law = ν := by
  rw [label]; rfl
end CutData
open Filter MeasurableSpace
open scoped Topology
variable [C.Ranked] (L : Label X.End α)

theorem cut_induction {G : Set (Set α)} (hG : generateFrom G = ‹MeasurableSpace α›)
    (P : C.Cut → Prop) (closed : IsClosed {u | P u})
    (join : ∀ ⦃u v⦄, P u → P v → P (u ⊔ v))
    (meet : ∀ ⦃u v⦄, P u → P v → P (u ⊓ v))
    (bot : P ⊥) (top : P X.full)
    (basic : ∀ s ∈ G, P (L.cut s) ∧ P (L.cut sᶜ)) (s) : P (L.cut s) := by
  by_cases hs : MeasurableSet s
  swap
  · rwa [L.cut_nonmeas hs]
  rw [← hG] at hs
  suffices P (L.cut s) ∧ P (L.cut sᶜ) from this.1
  induction hs with
  | basic t ht => exact basic t ht
  | empty => simpa using And.intro bot top
  | compl _ _ ih => rw [compl_compl]; exact ih.symm
  | iUnion s hs ih =>
    have hs (n) : MeasurableSet (s n) := by rw [← hG]; exact hs n
    have ha (n : ℕ) : MeasurableSet (accumulate s n) :=
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hs _
    have pair (n) : P (L.cut (accumulate s n)) ∧ P (L.cut (accumulate s n)ᶜ) := by
      induction n with
      | zero =>
        rw [accumulate_zero_nat]
        exact ih _
      | succ n hn =>
        rw [accumulate_succ, compl_union, L.cut_union (ha _) (hs _),
          L.cut_inter (ha _).compl (hs _).compl]
        exact ⟨join hn.1 (ih _).1, meet hn.2 (ih _).2⟩
    rw [← iUnion_accumulate, compl_iUnion]
    have c := continuous_im.comp (Hom.continuous_arr (X := X) (Y := X))
    constructor
    · exact closed.mem_of_tendsto
        ((c.tendsto _).comp (L.tendsto_event_iUnion ha (monotone_accumulate)))
        (.of_forall fun n => (pair n).1)
    · exact closed.mem_of_tendsto
        ((c.tendsto _).comp (L.tendsto_event_iInter (fun n => (ha n).compl)
          (fun _ _ h => compl_le_compl (monotone_accumulate h))))
        (.of_forall fun n => (pair n).2)

theorem cut_induction_prod {β : Type*} [MeasurableSpace β] (J : Label X.End (α × β))
    (P : C.Cut → Prop) (closed : IsClosed {u | P u})
    (join : ∀ ⦃u v⦄, P u → P v → P (u ⊔ v))
    (meet : ∀ ⦃u v⦄, P u → P v → P (u ⊓ v))
    (left : ∀ s, P (J.fst.cut s)) (right : ∀ t, P (J.snd.cut t)) :
    ∀ s, P (J.cut s) := by
  refine J.cut_induction gen_prod P closed join meet (by simpa using left ∅)
    (by simpa using left univ) ?_
  rintro _ (⟨s, hs, rfl⟩|⟨t, ht, rfl⟩)
  · rw [← preimage_compl, ← J.cut_fst hs, ← J.cut_fst hs.compl]
    exact ⟨left _, left _⟩
  · rw [← preimage_compl, ← J.cut_snd ht, ← J.cut_snd ht.compl]
    exact ⟨right _, right _⟩
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
end

-- C06.Split.Neutral.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Coh Label Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {α : Type*} [MeasurableSpace α]
namespace Sheet.Map.Link
variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
  {F : C.Map D} [F.PP] [F.LengthPreserving]

lemma liftLabel_of_cut (l : F.Link) {X : C.Ob} {Y : D.Ob} (hx : l.src = X) (hy : l.tgt = Y)
    {L : Label Y.End α} (h : ∀ s, ∃ u ≤ X.full, l.cut u = L.cut s) :
    ∃ K : Label X.End α, l.MapsLabel K L := by
  subst X Y
  have := F.reflects_of_length
  choose u hu he using h
  have d : CutData l.src L.law u := {
    top := (l.cut_inj (hu _) le_rfl).mp (by rw [he, cut_univ, cut_full])
    union := fun hs ht ↦
      (l.cut_inj (hu _) (sup_le (hu _) (hu _))).mp (by rw [cut_sup, he, he, he, cut_union _ hs ht])
    size := fun hs ↦ by rw [← l.len_cut (hu _), he, Label.len_cut, Label.len_proj _ hs] }
  have p := l.mapsLabel_post d.label
  have e : d.label.post l.mapEnd = L := ext_cut fun _ hs ↦ by rw [← p.cut, d.cut_label hs, he]
  exact ⟨_, e ▸ p⟩
end Sheet.Map.Link
variable {W : Coh} {A : W.C.Ob} {X : W.G.Ob} {L : Label X.End α} {P : W.N.Ob}

lemma Label.IntegralOn.clear (h : L.IntegralOn A) (ha : W.Neutral A) (s : Set α) :
    W.Clear A (L.cut s) :=
  (h.proj s).clear_im ha ha

lemma Sheet.Map.Link.MapsLabel.integralOn_νη {K : Label P.End α}
    (h : (W.νη.link P).MapsLabel K L) : L.IntegralOn P.widen where
  proj s := by
    rw [← h.proj, Map.link_arr _ (K.on_proj _) (W.νη.dom_all _) (W.νη.dom_all _), νη_arr]
    exact W.integral_eta (W.bundle_widen _) (W.bundle_widen _)
      ⟨congrArg Ob.widen (K.src_proj _), congrArg Ob.widen (K.tgt_proj _)⟩

lemma Coh.liftLabel_νη_of_clear (hx : X = W.νη.ob P)
    (h : ∀ s, W.Clear P.widen (L.cut s)) :
    ∃ K : Label P.End α, (W.νη.link P).MapsLabel K L := by
  subst X
  have d := W.νη.dom_all P
  refine (W.νη.link P).liftLabel_of_cut (W.νη.src_link d) (W.νη.tgt_link d) fun s ↦ ?_
  obtain ⟨u, hu, e⟩ := (W.clear_iff_νη P _).mp (h s)
  exact ⟨u, hu, (W.νη.link_cut d hu).trans e⟩

lemma Label.IntegralOn.liftLabel_νη (h : L.IntegralOn P.widen) :
    ∃ K : Label P.End α, (W.νη.link P).MapsLabel K L :=
  liftLabel_νη_of_clear h.obj (h.clear (W.neutral_widen _))

lemma Label.IntegralOn.of_clear (hx : X = W.η.ob A)
    (h : ∀ s, W.Clear A (L.cut s)) : L.IntegralOn A := by
  obtain ⟨_, k⟩ := liftLabel_νη_of_clear (P := A.narrow (h ∅).neutral) hx h
  exact k.integralOn_νη

lemma Label.IntegralOn.of_clear_measurable (hx : X = W.η.ob A)
    (h : ∀ s, MeasurableSet s → W.Clear A (L.cut s)) : L.IntegralOn A := by
  refine of_clear hx fun s ↦ ?_
  by_cases hs : MeasurableSet s
  · exact h s hs
  · rw [L.cut_nonmeas hs, ← L.cut_empty]
    exact h ∅ .empty

lemma Label.IntegralOn.of_clear_generator [W.Metric] (ha : W.Neutral A) (hx : X = W.η.ob A)
    {g : Set (Set α)} (hg : MeasurableSpace.generateFrom g = ‹MeasurableSpace α›)
    (h : ∀ s ∈ g, W.Clear A (L.cut s) ∧ W.Clear A (L.cut sᶜ)) : L.IntegralOn A :=
  of_clear hx (L.cut_induction hg (W.Clear A) (W.isClosed_clear A)
    (fun _ _ => Clear.sup) (fun _ _ => Clear.inf) ha.clear_bot (hx.symm ▸ ha.clear_full) h)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C06.Split.Game.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet MeasureTheory TopologicalSpace
open scoped NNReal
variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G}

def Duel.region (d : Duel o) (x x' y y' : W.G.Cut) (E : Set G) : SLaw :=
  cellLaw (d.l.B * d.r.B)
    ((x * y' ⊔ x' * y) ⊓ d.V.cut E)
    (x' * y' ⊓ d.V.cut E)
variable [Group G] [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]

structure Root.Play (o : Root W G) : Prop where
  regular : o.game.Regular
  pad {d : Duel o} {P Q} : d.Valid → W.Bundle P → W.Bundle Q →
    (d.pad P Q).Valid ∧ o.game.law (d.pad P Q) =
      (W.r P * W.r Q).toNNReal • o.game.law d
  region {p} {d : Duel o} {x x' y y'} {E : Set G} :
    o.game.MaxLaw p → d.Valid → o.game.Matches p d →
    d.l.Inv x → d.l.Inv x' → x ≤ x' → d.r.Inv y → d.r.Inv y' → y ≤ y' →
    MeasurableSet E →
    d.region x x' y y' E =
      p E • (cellLaw d.l.B x x' * cellLaw d.r.B y y')

class GameTheory : Prop where
  play {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (h : o.Valid) : o.Play
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Close.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Coh Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory TopologicalSpace
open scoped Topology
variable {W : Coh}

private lemma shift [W.Here] (t : ℝ) : ∃ P, W.Semi P t ∧ W.r P = 1 := by
  let v := W.place none
  have b (s) := (v.isLine s).bundle
  have r (s) : W.r (v.line s) = 1 := by rw [← W.rk_eta, (v.isLine _).eta, Ob.rk_one]
  have d (s) : W.d (v.line s) = s := by simp [v, Place.d_line]
  have n : W.Neutral (v.line t * v.line (-t)) := by
    rw [← v.add, add_neg_cancel, v.zero]
    exact W.neutral_one
  refine ⟨v.line t, ⟨b _, by rw [d, r, mul_one], fun hx => ?_⟩, r t⟩
  have h := n.semi.le (hx.mul (b _).reg_full)
  rw [hx.deg_mul_full (b _), d, r] at h
  linarith

private lemma shiftScale [W.Here] [W.Scaled] {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∃ P, W.Semi P t ∧ W.r P = r := by
  obtain ⟨P, s, a⟩ := shift (W := W) t
  obtain ⟨Q, _, _, n, -, b, -⟩ := Scaled.exists_scale (W := W) r hr
  exact ⟨P*Q, add_zero t ▸ s.mul n.semi, by rw [W.r_mul, a, one_mul, b]⟩

private structure Thin (σ : SLaw) (δ : ℝ) : Prop where
  mass : σ.mass = 1
  lower : σ.Lower 0
  upper : σ.Upper δ

private lemma thin [W.Here] [W.Scaled] {A : W.C.Ob} (ha : W.Bundle A) (pa : 0 < W.r A)
    {δ : ℝ} (h : Narrow (W.slope A) δ) :
    ∃ P, W.Bundle P ∧ Thin (W.slope (P*A)) δ := by
  obtain ⟨t, l, u⟩ := h
  obtain ⟨P, s, e⟩ := shiftScale (W := W) (inv_pos.mpr pa) (-t)
  refine ⟨P, s.bundle, ?_, ?_, ?_⟩
  · rw [(s.bundle.mul ha).slope_mass, W.r_mul, e, inv_mul_cancel₀ pa.ne']
  · rw [W.slope_mul s.bundle ha, ← neg_add_cancel t]
    exact s.lower.mul l
  · rw [W.slope_mul s.bundle ha, ← neg_add_cancel_left t δ]
    exact s.upper.mul u

private lemma tendsto_thin {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {σ : ℕ → SLaw} (h : ∀ n, Thin (σ n) (δ n)) : Tendsto σ atTop (𝓝 1) := by
  refine SLaw.tendsto_dirac ((tendsto_const_nhds (x := 1)).congr fun n => (h n).mass.symm) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun n => (σ n).dev_nonneg 0) fun n => ?_
  have u := (h n).upper.moment
  rw [(h n).mass] at u
  linarith only [u, (h n).lower.put, (σ n).call_add_put 0, (σ n).put_eq 0]
variable [W.Here] [W.Scaled]
  {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
  {o : Root W G}

private lemma base (r : o.Play) (lim : Compactness W) (ho : o.Valid) : ∃ d : Duel o, d.Base := by
  have mass {d : Duel o} (h : d.Valid) : o.game.mass d = W.r d.l.B * W.r d.r.B :=
    (r.regular.mass h).trans (congrArg₂ _ h.left.bundle.slope_mass h.right.bundle.slope_mass)
  refine Exists.imp (fun d ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩)
    (r.regular.exists_max ⟨o.initial, ho.initial, ?_⟩ ?_)
  · rw [mass ho.initial]
    exact mul_pos ho.pos ho.pos
  intro δ _ hδ w hw mw l r'
  have get (n) : ∃ d : Duel o, d.Valid ∧ Thin (o.game.left d) (δ n) ∧
      Thin (o.game.right d) (δ n) ∧ o.game.prob d = o.game.prob (w n) := by
    have h : (w n).Valid := hw n
    have m := mw n
    rw [mass h] at m
    obtain ⟨P, p, a⟩ := thin h.left.bundle (pos_of_mul_pos_left m (W.r_nonneg _)) (l n)
    obtain ⟨Q, q, b⟩ := thin h.right.bundle (pos_of_mul_pos_right m (W.r_nonneg _)) (r' n)
    obtain ⟨g, e⟩ := r.pad h p q
    refine ⟨_, g, a, b, ((o.game.matches_prob _).smul _ e).prob ?_⟩
    rw [r.regular.mass g]
    exact mul_pos (a.mass.symm ▸ zero_lt_one) (b.mass.symm ▸ zero_lt_one)
  choose d v a b e using get
  obtain ⟨x, y, lx, rx, f, z, sm, t⟩ := lim.duel d v (tendsto_thin hδ a) (tendsto_thin hδ b)
  exact ⟨x, y, lx, rx, f, z, sm, t.congr e⟩

theorem baseTheory [CompactTheory] [GameTheory] : BaseTheory where
  base h := base (GameTheory.play h) (CompactTheory.compact _) h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Cut Arr Coh Label Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh}
namespace Retention
variable [W.Metric]
    {P B : W.C.Ob} {R : Retention B}

lemma Good.rank (h : R.Good) : W.r B = 1 := by
  rw [← h.anchor.slope_mass, h.slope, SLaw.mass_one]

lemma Good.neutral (h : R.Good) : W.Neutral B := by
  rw [Neutral, h.anchor.semi_iff, h.slope]
  simp [SLaw.lower_iff, SLaw.upper_iff]

lemma Back.label {f} (k : R.Back P f) (h : R.Good) {X Y : W.G.Ob} {α : Type}
    [MeasurableSpace α] (L : Label X.End α) (hx : X = gen P * gen B) (hy : Y = gen P)
    (keep : ∀ E, R.Keep P (L.cut E)) :
    ∃ M : Label Y.End α, ∀ E, MeasurableSet E → M.cut E = f (L.cut E) := by
  subst X Y
  have d : CutData (gen P) L.law (fun E => f (L.cut E)) := {
    top := by
      apply eq_of_len (k.reg (keep _)).le
      rw [k.length (keep _), cut_univ, full_mul, Cut.len_mul le_rfl le_rfl]
      change _ ≤ _ * W.r B
      rw [h.rank, mul_one]
    union := fun h1 h2 => by rw [cut_union _ h1 h2, k.sup (keep _) (keep _)]
    size := fun hE => by rw [k.length (keep _), len_cut, len_proj _ hE] }
  exact ⟨d.label, fun _ hE => d.cut_label hE⟩

lemma Good.closed_clear (h : R.Good) (hp : W.Bundle P) :
    IsClosed {x | R.Keep P x ∧ W.Clear (P*B) x} := by
  have g := ((h.closed hp).preimage (continuous_id.prodMk (continuous_const (y := (0:ℝ))))).inter
    (W.isClosed_clear (P*B))
  refine Eq.mp (congrArg IsClosed ?_) g
  ext x
  exact ⟨fun r => ⟨r.1.1, r.2⟩, fun r => ⟨⟨r.1, r.2.eq.ge⟩, r.2⟩⟩
end Retention
variable [W.Strict] [W.Metric] [W.TensorCompat]

lemma solved_of_kept (ret : ReturnsRetained W) {G : Type} [MeasurableSpace G] [Group G]
    [MeasurableMul₂ G] [MeasurableInv G] {o : Root W G} {s : Shore o}
    (hs : s.Valid) (hk : s.Kept) : o.Solved := by
  obtain ⟨R, h, u⟩ := hk
  have a := hs.root.neutral
  have aa := a.mul a
  have z := hs.root.integral
  obtain ⟨f, g, hf, hg, old, cyl, left⟩ := ret R h a.bundle a.bundle o.Z.cut z.reg
  obtain ⟨M, e⟩ := hf.label h s.U rfl rfl u
  have hm : M.IntegralOn o.A := by
    refine .of_clear_measurable rfl fun E hE => ?_
    rw [e E hE]
    exact ⟨hf.reg (u E), a, (hf.deg (u E)).trans
      (hs.integral.clear (a.mul h.neutral) E).eq⟩
  refine ⟨M.inv, hm.map measurable_inv, ?_⟩
  suffices p : IsProd o.Z (M.tensorLeft (gen o.A)) (M.tensorRight (gen o.A)) by
    unfold Splits Label.inv
    rw [← map_tensorLeft _ _ measurable_inv, ← map_tensorRight _ _ measurable_inv]
    exact p.inv_right.inv_left
  obtain ⟨J, jl, jr, jm⟩ := hs.triangle
  have jr' := (Same.of_eq jr).trans (rehost_same _ (by exact Eq.symm (mul_assoc (gen o.A) (gen o.A) (gen s.B))))
  have m : ∀ E, R.Keep (o.A*o.A) (J.cut E) ∧ W.Clear (o.A*o.A*s.B) (J.cut E) := by
    refine J.cut_induction_prod _ (h.closed_clear aa.bundle)
      (fun _ _ i j => ⟨h.sup i.1 j.1, i.2.sup j.2⟩)
      (fun _ _ i j => ⟨h.inf i.1 j.1, i.2.inf j.2⟩) ?_ ?_
    · intro E
      rw [jl]
      refine ⟨?_, (z.tensorRight h.anchor).clear (aa.mul h.neutral) E⟩
      rw [cut_tensorRight]
      exact h.old (z.reg E)
    · intro E
      rw [jr'.cut_eq]
      constructor
      · rw [cut_tensorLeft]
        exact h.left a.bundle (u E)
      · rw [mul_assoc o.A]
        exact (hs.integral.tensorLeft a.bundle).clear (a.mul (a.mul h.neutral)) E
  obtain ⟨K, k⟩ := hg.label h J (by exact Eq.trans (mul_assoc (gen o.A) (gen o.A) (gen s.B)) (Eq.symm (Eq.trans (congrArg (fun x => x * gen s.B) (Map.ob_mul W.η (Map.dom_all W.η o.A) (Map.dom_all W.η o.A))) (mul_assoc (W.η.ob o.A) (W.η.ob o.A) (gen s.B))))) (gen_mul _ _).symm (fun E => (m E).1)
  refine ⟨K, ext_cut fun E hE => ?_, ext_cut fun E hE => ?_, ext_cut fun E hE => ?_⟩
  · rw [cut_fst _ hE, k _ (measurable_fst hE), ← cut_fst _ hE, jl, cut_tensorRight, old]
  · rw [cut_snd _ hE, k _ (measurable_snd hE), ← cut_snd _ hE, jr'.cut_eq, cut_tensorLeft,
      cut_tensorLeft, left rfl _ (u E), e E hE]
  · rw [cut_map _ measurable_mul hE, k _ (measurable_mul hE), ← cut_map _ measurable_mul hE,
      jm, cut_insertFactor, ← cyl_eq (s.U.cut_le_full _), cut_tensorRight, e E hE]
    exact cyl _ (u E)

theorem backTheory : BackTheory where
  split ret _ _ _ _ _ _ _ _ _ _ := solved_of_kept ret

theorem genTheory [BackTheory] [CompactTheory] [BaseTheory] [KeepTheory]
    [RetentionTheory] : GenTheory where
  splitGen W _ _ _ _ _ :=
    have ret : ReturnsRetained W := RetentionTheory.returnsRetained W
    { descent := DescProof.quantDesc (CompactTheory.compact W).desc
        (DescProof.exactDesc ret KeepTheory.copy)
      split := fun ho => by
        obtain ⟨d, h⟩ := BaseTheory.base ho
        exact BackTheory.split ret h.left (KeepTheory.events h) }
open TopologicalSpace

lemma SplitGen.splits (genesis : SplitGen W)
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {X : W.N.Ob} (hx : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U, L.Splits U := by
  have d := W.νη.dom_all X
  let o : Root W G := ⟨X.widen, (W.νη.label L).rehost _⟩
  have h : (W.νη.link (X*X)).MapsLabel L o.Z :=
    (W.νη.link_mapsLabel (W.νη.dom_mul d d) L).congr (.refl _) (rehost_same _
      (W.νη.ob_mul d d)).symm
  have i := h.integralOn_νη
  rw [W.νη.link_mul d d] at h
  have r : 0 < W.r o.A := (W.r_widen X).symm ▸ hx
  obtain ⟨M, e, p⟩ := genesis.split (o := o) ⟨W.neutral_widen X, r, i,
    h.isCocycle (W.νη.src_link d) (W.νη.tgt_link d) hL⟩
  obtain ⟨U, k⟩ := e.liftLabel_νη (P := X)
  let := metrizableSpaceMetric G
  have : PolishSpace G := inferInstance
  exact ⟨U, (h.splits_iff k).mp p⟩

lemma SplitGen.splitting (h : SplitGen W) : Splitting W.N where
  splits := h.splits
  descent {X A u} hu := by
    obtain ⟨z, hz, q⟩ := h.descent.descend (W.neutral_widen X) (W.neutral_widen A) (W.clear_νη hu)
    obtain ⟨v, hv, rfl⟩ := (W.clear_iff_νη X z).mp hz
    refine ⟨v, hv, ?_⟩
    have c : W.νη.cut u ≤ (gen X.widen * gen A.widen).full :=
      (W.clear_νη hu).split_le_mul
    rw [cost, gcyl, cyl_eq c] at q
    (focus (rewrite [← W.νη.dist_cut _ hu, ← W.r_widen,
      ← W.νη.dist_cut _ (mul_le_full hu (le_refl A.full)), W.νη.cut_mapT,
      W.νη.cut_mul, W.νη.cut_mul, W.νη.cut_fullT, W.νη.arr_mulT, W.νη.arr_swapT, W.νη.arr_idT]; rotate_left; exact Eq.mpr (congrArg (fun x => u * A.full ≤ x.full) (Eq.trans (src_mul X.id (A.swap A)) (Eq.trans (congrArg (fun x => x * (A.swap A).src) (src_id X)) (congrArg (fun x => X * x) (src_swap A A))))) (wt_mul_rotation (mul_le_full hu (le_refl A.full))); exact le_trans (map_le_full (X.id * A.swap A) (u * A.full)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (X * A * A).full) (Eq.trans (tgt_mul X.id (A.swap A)) (Eq.trans (congrArg (fun x => x * (A.swap A).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swap A A))))) (congrArg (fun x => (X * (A * A)).full ≤ x.full) (mul_assoc X A A))) (le_refl (X * (A * A)).full)); exact Map.dom_mul (νη W) (Map.dom_mul (νη W) (Map.dom_all (νη W) X) (Map.dom_all (νη W) A)) (Map.dom_all (νη W) A); exact mul_le_full hv (le_refl A.full); exact Map.dom_mul (νη W) (Map.dom_all (νη W) X) (Map.dom_all (νη W) A); try with_reducible rfl))
    exact q

theorem splittingTheory [GenTheory] : SplittingTheory where
  splitting W _ _ _ _ _ := (GenTheory.splitGen W).splitting
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Hub.Sat.ReturnTheory.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
universe u

class ReturnTheory : Prop where
  returns {ι : Type u} [Small.{0} ι] [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Core] [W.Monster] [V.Core]
    (L : Limit U (fun _ => W) V) (D : L.Const) :
    Returns D.toStrong
  complete (W : Coh) [W.Core] [W.Monster] : W.FormComplete ∧ W.TorComplete

lemma Monster.torComplete [ReturnTheory.{0}]
    (W : Coh) [W.Core] [W.Monster] : W.TorComplete :=
  (ReturnTheory.complete.{0} W).2

lemma Monster.formComplete [ReturnTheory.{0}]
    (W : Coh) [W.Core] [W.Monster] : W.FormComplete :=
  (ReturnTheory.complete.{0} W).1
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

instance PortAuxPortNeutralUnitary.trimEquiv {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core]
    {F : W.Strong V} [h : F.Trim] : F.c.IsEquiv := h.equiv

-- Hub.Trim.API.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Sheet Filter Topology
section
variable {C D : Sheet} (P : C.Map D) [P.Total] [P.PP]

def CoversCuts (P : C.Map D) [P.PP] (A : C.Ob) : Prop :=
  ∀ ⦃W⦄, W ≤ (P.ob A).full → ∃ U, U ≤ A.full ∧ P.cut U = W

lemma coversCuts_mono {A B : C.Ob} {i : C.Arr}
    (o : (Sheet.Arr.On i A B)) (m : i.Mono) (b : P.CoversCuts B) : P.CoversCuts A := by
  intro W w
  obtain ⟨U,u,e⟩ := b (W := (P.arr i).map W) (by exact le_trans (Arr.map_le_full (P.arr i) W) (Eq.mpr (congrArg (fun x => x.full ≤ (P.ob B).full) (Eq.trans (P.tgt_arr i) (congrArg (fun x => P.5 x) (Arr.on_iff.mp o).right))) (le_refl (P.5 B).full)))
  refine ⟨i.comap U, by exact le_trans (Arr.comap_le_full i U) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp o).left) (le_refl A.full)), ?_⟩
  (focus (rewrite [P.cut_comapT, e, (P.mono_arrT m).comap_map]; rotate_left; exact le_trans w (Eq.mpr (congrArg (fun x => (P.ob A).full ≤ x.full) (Eq.trans (P.src_arr i) (congrArg (fun x => P.5 x) (Arr.on_iff.mp o).left))) (le_refl (P.ob A).full)); exact le_trans u (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp o).right) (le_refl B.full)); try with_reducible rfl))

lemma coversCuts_epi {A B : C.Ob} {i : C.Arr}
    (o : (Sheet.Arr.On i A B)) (m : i.Epi) (a : P.CoversCuts A) : P.CoversCuts B := by
  intro W w
  obtain ⟨U,u,e⟩ := a (W := (P.arr i).comap W) (by exact le_trans (Arr.comap_le_full (P.arr i) W) (Eq.mpr (congrArg (fun x => x.full ≤ (P.ob A).full) (Eq.trans (P.src_arr i) (congrArg (fun x => P.5 x) (Arr.on_iff.mp o).left))) (le_refl (P.5 A).full)))
  refine ⟨i.map U, by exact le_trans (Arr.map_le_full i U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp o).right) (le_refl B.full)), ?_⟩
  (focus (rewrite [P.cut_mapT, e, (P.epi_arrT m).map_comap]; rotate_left; exact le_trans w (Eq.mpr (congrArg (fun x => (P.ob B).full ≤ x.full) (Eq.trans (P.tgt_arr i) (congrArg (fun x => P.5 x) (Arr.on_iff.mp o).right))) (le_refl (P.ob B).full)); exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp o).left) (le_refl A.full)); try with_reducible rfl))

lemma coversCuts_cell [C.Ab] {A : C.Ob}
    (a : P.CoversCuts A) (l h) : P.CoversCuts (A.cell l h) :=
  P.coversCuts_epi (i := A.cls l h) (by exact Arr.on_iff.mpr ⟨Ob.src_cls A l h, Ob.tgt_cls A l h⟩) (by exact Ob.epi_cls A l h)
    (P.coversCuts_mono (A.incl_on h) (by exact Ob.mono_incl A h) a)
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Strong
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
open Sheet Filter Topology
variable {Z W V : Coh}
section
variable [Z.Strict] [W.Strict] [V.Strict]

lemma CompEq.eq {G : Strong W V} {F : Strong Z W} {H : Strong Z V}
    (h : G.CompEq F H) : G.comp F = H :=
  ext h.c_arr h.g_arr

lemma compEq (G : Strong W V) (F : Strong Z W) : G.CompEq F (G.comp F) := by
  constructor <;> intro <;> rfl

lemma compEq_iff {G : Strong W V} {F : Strong Z W} {H : Strong Z V} :
    G.CompEq F H ↔ G.comp F = H :=
  ⟨CompEq.eq, fun h => h ▸ compEq ..⟩
end
variable [Z.Core] [W.Core] [V.Core] [Z.Dense] [Z.Trimmed] [W.Dense] [W.Trimmed]

instance trim_id (W : Coh) [W.Core] [W.Dense] [W.Trimmed] : (id W).Trim where
  equiv := inferInstanceAs W.C.idMap.IsEquiv
  surj := fun A => ⟨A,rfl⟩
  liftCut _ h := ⟨_,h.le,rfl⟩
  liftIso h i := ⟨_,h,i,rfl⟩

instance trim_comp (G : Strong W V) (F : Strong Z W) [F.Trim] [G.Trim] :
    (G.comp F).Trim where
  equiv := inferInstanceAs (G.c.comp F.c).IsEquiv
  surj := (Trim.surj (F := G)).comp (Trim.surj (F := F))
  liftCut a x := by
    obtain ⟨Y, y, rfl⟩ := Trim.liftCut (F := G) (F.bundle a) x
    obtain ⟨U, u, rfl⟩ := Trim.liftCut (F := F) a (Dense.visible ⟨F.bundle a, y⟩)
    exact ⟨_, u, rfl⟩
  liftIso h i := by
    obtain ⟨g, hg, ig, rfl⟩ := Trim.liftIso (F := G) ((h).trans (G.comp_g_ob F _)) i
    obtain ⟨p, hp, ip, rfl⟩ := Trim.liftIso (F := F) hg ig
    exact ⟨_, hp, ip, rfl⟩
variable (F : Strong W V) [F.Trim]
include F

lemma liftBundle {B} (b : V.Bundle B) :
    ∃ A, W.Bundle A ∧ F.c.ob A = B := by
  obtain ⟨A, rfl⟩ := Trim.surj (F := F) B
  exact ⟨_, F.bundle_iff.mp b, rfl⟩

lemma trim_torComplete_iff : V.TorComplete ↔ W.TorComplete := by
  constructor
  · intro tv
    refine ⟨fun {A} tor => ⟨tor.strict, fun a h hh => ?_⟩⟩
    have tc := TorComplete.completeOn (F.tor tor)
    obtain ⟨x, hx, l⟩ :=
      tc.complete (F.c.cut ∘ a) (fun n => F.c.cut_le_fullT (h n)) (by
        simpa only [Function.comp_apply, F.charge_d1 (h _) (h _)] using hh)
    obtain ⟨y, hy, rfl⟩ := F.c.cut_surjT hx
    exact ⟨_, hy, by simpa only [Function.comp_apply, F.charge_d1 (h _) hy] using l⟩
  · intro tw
    constructor
    intro B
    obtain ⟨A, rfl⟩ := Trim.surj (F := F) B
    intro tor
    refine ⟨tor.strict, fun b h hh => ?_⟩
    choose a ha e using fun n => F.c.cut_surjT (h n)
    obtain ⟨x,hx,l⟩ :=
      (TorComplete.completeOn (F.tor_iff.mp tor)).complete a ha (by
        simpa only [← F.charge_d1 (ha _) (ha _), e])
    exact ⟨_, F.c.cut_le_fullT hx, by simpa only [← e, F.charge_d1 (ha _) hx]⟩

lemma liftReg {A X} (h : V.Reg (F.c.ob A) X) :
    ∃ U, W.Reg A U ∧ F.g.cut U = X := by
  obtain ⟨T, t, rfl⟩ := h.lift
  obtain ⟨S, s, rfl⟩ := F.c.cut_surjT t
  exact ⟨_, (F.bundle_iff.mp h.bundle).reg_of_eq s rfl, (F.eta_cut S).symm⟩

private lemma trim_neutral {A} : V.Neutral (F.c.ob A) ↔ W.Neutral A := by
  constructor
  · intro h
    refine ⟨F.bundle_iff.mp h.bundle, by rw [← F.d, h.eq, zero_mul], fun {X} x => ?_⟩
    rw [← F.deg x, zero_mul]
    exact h.le (F.reg x)
  · intro h
    refine ⟨F.bundle h.bundle, by rw [F.d, h.eq, zero_mul], fun {X} x => ?_⟩
    obtain ⟨U,u,rfl⟩ := F.liftReg x
    rw [F.deg u, zero_mul]
    exact h.le u

lemma trim_scaled_iff : V.Scaled ↔ W.Scaled := by
  constructor
  · intro hv
    constructor
    intro t ht
    obtain ⟨A',B',f,a,b,r,o,i⟩ := Scaled.exists_scale (W := V) t ht
    obtain ⟨A,rfl⟩ := Trim.surj (F := F) A'
    obtain ⟨B,rfl⟩ := Trim.surj (F := F) B'
    (focus (rewrite [← F.c.ob_mul, ← F.c.ob_one] at o; rotate_left; exact Map.dom_all F.c A; exact Map.dom_all F.c B; try with_reducible rfl))
    obtain ⟨g,p,rfl⟩ := F.c.arr_surjT o
    exact ⟨_, _, _, F.trim_neutral.mp a, F.trim_neutral.mp b,
      by rwa [← F.r], p, (F.c.iso_arr_iffT _).mp i⟩
  · intro hw
    constructor
    intro t ht
    obtain ⟨A,B,f,a,b,r,o,i⟩ := Scaled.exists_scale (W := W) t ht
    refine ⟨_, _, F.c.arr f, F.trim_neutral.mpr a, F.trim_neutral.mpr b, (F.r A).trans r, ?_,
      F.c.iso_arrT i⟩
    (focus (rewrite [← F.c.ob_mul, ← F.c.ob_one]; rotate_left; exact Map.dom_all F.c A; exact Map.dom_all F.c B; try with_reducible rfl))
    exact F.c.arr_on o
section
variable [V.Dense]

lemma trim_coversCuts {A} (a : W.Bundle A) : F.g.CoversCuts (W.η.ob A) := by
  intro X x
  rw [← F.eta_ob] at x
  exact Trim.liftCut a (Dense.visible ⟨F.bundle a, x⟩)

instance trim_embeds : F.g.Embeds where
  cut_surj X _ := by
    obtain ⟨A,l,h,f,a,_,o,i⟩ := Trimmed.interval X
    exact fun _ u =>
      F.g.coversCuts_epi o i.epi (F.g.coversCuts_cell (F.trim_coversCuts a.bundle) l h) u
variable [V.Trimmed]

lemma trim_surj_g : Function.Surjective F.g.ob := by
  intro X
  obtain ⟨B,l,h,f,b,lh,o,i⟩ := Trimmed.interval X
  obtain ⟨A,a,rfl⟩ := F.liftBundle b.bundle
  have bh := b.le
  rw [F.eta_ob] at bh o
  obtain ⟨l',bl',rfl⟩ := F.g.cut_surjT (lh.trans bh)
  obtain ⟨h',bh',rfl⟩ := F.g.cut_surjT bh
  rw [← F.g.ob_cellT bl' bh'] at o
  obtain ⟨g,_,_,rfl⟩ := Trim.liftIso o.src i
  exact ⟨_, (F.g.tgt_arr g).symm.trans o.tgt⟩

instance trim_equiv_g : F.g.IsEquiv where
  ess_surj X := by
    obtain ⟨A,rfl⟩ := F.trim_surj_g X
    exact ⟨F.g.link A, by exact Map.tgt_link F.g (Map.dom_all F.g A)⟩
end

lemma trim_liftIntegral {A B f} (h : V.Integral (F.c.ob A) (F.c.ob B) f) :
    ∃ g, W.Integral A B g ∧ F.g.arr g = f := by
  obtain ⟨p,o,rfl⟩ := h.lift
  obtain ⟨q,t,rfl⟩ := F.c.arr_surjT o
  exact ⟨_, W.integral_eta (F.bundle_iff.mp h.left) (F.bundle_iff.mp h.right) t,
    (F.eta_arr q).symm⟩

lemma trim_below_iff {A B} (e : W.η.ob A = W.η.ob B) :
    V.Below (F.c.ob A) (F.c.ob B) ↔ W.Below A B := by
  refine ⟨fun h => ⟨?_⟩, F.below⟩
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  rw [F.eta_ob, ← F.g.arr_idT] at q
  have o := t.on
  rwa [(F.g.arr_injT (by exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.on_iff.mp o).left e) (Eq.symm (Eq.trans (Ob.src_id (W.η.ob A)) e)), Eq.trans (Arr.on_iff.mp o).right (Eq.symm (Eq.trans (Ob.tgt_id (W.η.ob A)) e))⟩)).mp q] at t

lemma trim_bundle_inj {A B} (e : W.η.ob A = W.η.ob B) (a : W.Bundle A)
    (h : F.c.ob A = F.c.ob B) : A = B :=
  Below.antisymm ((F.trim_below_iff e).mp (by rw [← h]; exact (F.bundle a).below))
    ((F.trim_below_iff e.symm).mp (by rw [← h]; exact (F.bundle a).below))

lemma trim_liftBelow {A B} (h : V.Below B (F.c.ob A)) :
    ∃ C, W.Below C A ∧ F.c.ob C = B := by
  obtain ⟨B,b,rfl⟩ := F.liftBundle h.left
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  have i : g.Iso := (F.g.iso_arr_iffT g).mp (by rw [q]; exact Ob.iso_id _)
  have p := W.transport_isom b t.on.src i
  refine ⟨_,p.below t,?_⟩
  rw [F.ob_transport b t.on.src i, q, V.transport_id h.left]

lemma trim_liftAbove {A B} (h : V.Below (F.c.ob A) B) :
    ∃ C, W.Below A C ∧ F.c.ob C = B := by
  obtain ⟨B,b,rfl⟩ := F.liftBundle h.right
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  have i : g.Iso := (F.g.iso_arr_iffT g).mp (by rw [q]; exact Ob.iso_id _)
  have e : g.inv.src = W.η.ob B := by rw [Arr.src_inv,t.on.tgt]
  have p := (W.transport_isom b e i.inv).inv
  rw [i.inv_inv] at p
  refine ⟨_, t.below p, ?_⟩
  have pt := F.isom p
  rw [q,h.eta] at pt
  exact pt.src_unique (V.isom_id h.right)

lemma trim_formComplete [V.FormComplete] : W.FormComplete where
  inc f c inc d := by
    have e (n) : W.η.ob (f n) = W.η.ob (f 0) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← (inc n).eta, ih]
    obtain ⟨B,l,b⟩ := FormComplete.inc (F.c.ob ∘ f) c (fun n => F.below (inc n))
      (by simpa only [Function.comp_def, F.d])
    obtain ⟨A,a,rfl⟩ := F.trim_liftAbove (l 0)
    exact ⟨_, fun n => (F.trim_below_iff ((e n).trans a.eta)).mp (l n), (F.d A).symm.trans b⟩
  dec f c dec d := by
    have e (n) : W.η.ob (f n) = W.η.ob (f 0) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [(dec n).eta, ih]
    obtain ⟨B,l,b⟩ := FormComplete.dec (F.c.ob ∘ f) c (fun n => F.below (dec n))
      (by simpa only [Function.comp_def, F.d])
    obtain ⟨A,a,rfl⟩ := F.trim_liftBelow (l 0)
    exact ⟨_, fun n => (F.trim_below_iff (a.eta.trans (e n).symm)).mp (l n), (F.d A).symm.trans b⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
end
end
end

-- C06.Split.Round.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Round
open Sheet MeasureTheory Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W V : Coh}

def Desc (P A : W.C.Ob) (x : W.G.Cut) (ℓ c : ℝ) : Prop :=
  ∃ B y, Spectator B ∧ W.Clear (P*B) y ∧ len y = ℓ ∧ cost P A x B y = c
variable [W.Core] [V.Core] (F : Strong W V)

private lemma spec {B : W.C.Ob} : Spectator (F.c.ob B) ↔ Spectator B :=
  ⟨fun h ↦ ⟨F.neutral_iff.mp h.neutral, (F.r B).symm.trans h.rank⟩,
   fun h ↦ ⟨F.neutral h.neutral, (F.r B).trans h.rank⟩⟩
variable {P A : W.C.Ob} {x : W.G.Cut}

private lemma clear (hx : W.Clear (P*A) x) :
    V.Clear (F.c.ob P * F.c.ob A) (F.g.cut x) := by
  rw [← F.c.ob_mulT]; exact F.clear hx

private lemma cost_eq {B : W.C.Ob} {y : W.G.Cut}
    (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) :
    cost (F.c.ob P) (F.c.ob A) (F.g.cut x) (F.c.ob B) (F.g.cut y) = cost P A x B y := by
  have := hx.split_le_mul
  have := hy.split_le_mul
  unfold cost gcyl
  (focus (rewrite [← F.g.dist_cut (X := gen P * gen A * gen B) (U := x * _) _]; rotate_left; (expose_names; exact Cut.mul_le_full this_1 (le_refl (gen B).full)); exact cyl_le_full (gen B) (gen P) (gen A) y; exact Map.dom_mul F.g (Map.dom_mul F.g (Map.dom_all F.g (gen P)) (Map.dom_all F.g (gen A))) (Map.dom_all F.g (gen B)); try with_reducible rfl))
  unfold cyl gen
  (focus (rewrite [F.g.cut_mul, F.g.cut_fullT, F.g.cut_mapT, F.g.cut_mul, F.g.cut_fullT, F.g.arr_mulT,
    F.g.arr_swapT, F.g.arr_idT, F.eta_ob, F.eta_ob, F.eta_ob]; rotate_left; exact Eq.mpr (congrArg (fun x => (W.η.ob A).full * y ≤ x.full) (Eq.trans (Arr.src_mul ((W.η.ob A).swap (W.η.ob P)) (W.η.ob B).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (W.η.ob B).id.src) (Ob.src_swap (W.η.ob A) (W.η.ob P))) (congrArg (fun x => W.η.ob A * W.η.ob P * x) (Ob.src_id (W.η.ob B)))) (mul_assoc (W.η.ob A) (W.η.ob P) (W.η.ob B))))) (Cut.mul_le_full (le_refl (W.η.ob A).full) this); try with_reducible rfl))
variable {ℓ c : ℝ}

private lemma Desc.push (hx : W.Clear (P*A) x) (h : Desc P A x ℓ c) :
    Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c := by
  obtain ⟨B, y, b, hy, rfl, rfl⟩ := h
  exact ⟨_, _, (spec F).mpr b, clear F hy, F.len_cut hy.le, cost_eq F hx hy⟩

private lemma Desc.lift [W.Dense] [W.Trimmed] [F.Trim] (hx : W.Clear (P*A) x)
    (h : Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c) : Desc P A x ℓ c := by
  obtain ⟨B', y', b, hy, rfl, rfl⟩ := h
  obtain ⟨B, rfl⟩ := Strong.Trim.surj (F := F) B'
  rw [← F.c.ob_mulT] at hy
  obtain ⟨y, r, rfl⟩ := F.liftReg hy.reg
  have k : W.Clear (P*B) y := ⟨r, F.neutral_of hy.neutral, (F.deg r).symm.trans hy.eq⟩
  exact ⟨_, _, (spec F).mp b, k, (F.len_cut r.le).symm, (cost_eq F hx k).symm⟩

lemma desc (ret : Returns F) (hx : W.Clear (P*A) x)
    (h : Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c) : Desc P A x ℓ c := by
  obtain ⟨T, _, _, _, r, a, b, c⟩ := ret
    ((W.near_c_ob P).and ((W.near_c_ob A).and (W.near_g_cut x)))
  have k := clear r.up hx
  rw [← r.out.c_ob, ← r.out.c_ob, ← r.out.g_cut] at h
  simpa only [r.roundtrip_eq.c_ob, r.roundtrip_eq.g_cut, a, b, c] using
    (h.lift r.via k).push r.back k
variable {G : Type} [MeasurableSpace G]
section
variable {X : W.G.Ob} {Y : V.G.Ob}

private lemma pushLabel (e : F.g.ob X = Y) {L : Label X.End G} (h : L.IntegralOn A) :
    ∃ L' : Label Y.End G, L'.IntegralOn (F.c.ob A) ∧ ∀ s, F.g.arr (L.proj s) = L'.proj s := by
  subst Y
  have t := (F.g.isometry_mapEnd (F.g.dom_all X)).continuous
  refine ⟨L.post _, ⟨fun s ↦ ?_⟩, fun s ↦ congrArg Ob.Hom.arr (L.event_post t s).symm⟩
  rw [Label.proj, L.event_post t s]
  exact F.integral (h.proj s)

private lemma liftLabel [W.Dense] [W.Trimmed] [F.Trim]
    (a : gen A = X) (e : F.g.ob X = Y) {L' : Label Y.End G} (h : L'.IntegralOn (F.c.ob A)) :
    ∃ L : Label X.End G, L.IntegralOn A ∧ ∀ s, F.g.arr (L.proj s) = L'.proj s := by
  subst Y X
  choose f i p using fun s ↦ F.trim_liftIntegral (h.proj s)
  have t := F.g.isometry_mapEnd (F.g.dom_all (gen A))
  obtain ⟨L, rfl⟩ := L'.exists_post t fun s ↦ ⟨⟨_, (i s).on⟩, Ob.Hom.ext (p s)⟩
  have r (s) := congrArg Ob.Hom.arr (L.event_post t.continuous s).symm
  refine ⟨L, ⟨fun s ↦ ?_⟩, r⟩
  rw [(F.g.arr_injT ((L.on_proj s).par (i s).on)).mp ((r s).trans (p s).symm)]
  exact i s
end
section
variable {B C : W.C.Ob} {A' B' C' : V.C.Ob}
  {L : Label (gen A * gen B).End G} {L' : Label (gen A' * gen B').End G}

structure Edge
    (L : Label (gen A * gen B).End G) (L' : Label (gen A' * gen B').End G) : Prop where
  left : F.c.ob A = A'
  right : F.c.ob B = B'
  proj (s) : F.g.arr (L.proj s) = L'.proj s

private lemma gen_pair (a : F.c.ob A = A') (b : F.c.ob B = B') :
    F.g.ob (gen A * gen B) = gen A' * gen B' := by
  unfold gen
  rw [F.g.ob_mulT, ← F.eta_ob, ← F.eta_ob, a, b]

private lemma push (a : F.c.ob A = A') (b : F.c.ob B = B') (h : L.IntegralOn (A*B)) :
    ∃ L' : Label (gen A' * gen B').End G, L'.IntegralOn (A'*B') ∧ Edge F L L' := by
  obtain ⟨L', i, p⟩ := pushLabel F (gen_pair F a b) h
  rw [F.c.ob_mulT, a, b] at i
  exact ⟨L', i, a, b, p⟩

private lemma liftEdge [W.Dense] [W.Trimmed] [F.Trim]
    (a : F.c.ob A = A') (b : F.c.ob B = B') (h : L'.IntegralOn (A'*B')) :
    ∃ L : Label (gen A * gen B).End G, L.IntegralOn (A*B) ∧ Edge F L L' := by
  have i : L'.IntegralOn (F.c.ob (A*B)) := by rwa [F.c.ob_mulT, a, b]
  obtain ⟨L, j, p⟩ := liftLabel F (gen_mul A B) (gen_pair F a b) i
  exact ⟨L, j, a, b, p⟩

private lemma tgt (a : F.c.ob A = A') : (F.g.link (gen A)).tgt = gen A' :=
  (F.g.tgt_link (by exact Map.dom_all F.g (gen A))).trans ((F.eta_ob A).symm.trans (congrArg gen a))
variable {F}

private lemma Edge.maps (e : Edge F L L') :
    (F.g.link (gen A) * F.g.link (gen B)).MapsLabel L L' := by
  rw [← F.g.link_mulT]
  have d := F.g.dom_all (gen A * gen B)
  exact ⟨F.g.src_link d, (F.g.tgt_link d).trans (gen_pair F e.left e.right),
    fun s ↦ (F.g.link_arr (L.on_proj s) d d).trans (e.proj s)⟩

private lemma Edge.tri [Group G] [MeasurableMul₂ G] [StandardBorelSpace G]
    {M : Label (gen B * gen C).End G} {M' : Label (gen B' * gen C').End G}
    {N : Label (gen A * gen C).End G} {N' : Label (gen A' * gen C').End G}
    (e : Edge F L L') (m : Edge F M M') (n : Edge F N N') :
    L'.Triangle M' N' ↔ L.Triangle M N :=
  e.maps.triangle_iff m.maps n.maps (F.g.src_link (by exact Map.dom_all F.g (gen A))) (tgt F e.left)
    (F.g.src_link (by exact Map.dom_all F.g (gen B))) (tgt F e.right) (F.g.src_link (by exact Map.dom_all F.g (gen C))) (tgt F m.right)
end
variable [Group G]

def Success (o : Root W G) (μ : ProbabilityMeasure G) : Prop :=
  ∃ d : Duel o, d.Valid ∧ W.slope d.l.B = 1 ∧ W.slope d.r.B = 1 ∧ o.game.prob d = μ
variable {o : Root W G} {p : Root V G}

private lemma prob_eq {F : Strong W V} {d : Duel o} {d' : Duel p} (e : Edge F d.V d'.V) :
    p.game.prob d' = o.game.prob d :=
  congrArg FiniteMeasure.normalize (Subtype.ext e.maps.law)
variable [MeasurableMul₂ G] [StandardBorelSpace G]

private lemma pushRoot (h : o.Valid) : ∃ p : Root V G, p.Valid ∧ Edge F o.Z p.Z := by
  obtain ⟨Z, i, e⟩ := push F rfl rfl h.integral
  exact ⟨⟨_, Z⟩, ⟨F.neutral h.neutral, (F.r _).symm ▸ h.pos, i,
    (e.tri e e).mpr h.cocycle⟩, e⟩
variable {F} {μ : ProbabilityMeasure G}

private lemma pushShore (e : Edge F o.Z p.Z) (hp : p.Valid)
    {s : Shore o} (h : s.Valid) (u : W.slope s.B = 1) :
    ∃ t : Shore p, t.Valid ∧ V.slope t.B = 1 ∧ Edge F s.U t.U := by
  obtain ⟨U, i, a⟩ := push F e.left rfl h.integral
  exact ⟨⟨_, U⟩, ⟨hp, F.bundle h.bundle, i, (e.tri a a).mpr h.triangle⟩,
    (F.slope h.bundle).trans u, a⟩

private lemma pushSuccess (e : Edge F o.Z p.Z) (hp : p.Valid) (h : Success o μ) :
    Success p μ := by
  obtain ⟨d, h, l, r, rfl⟩ := h
  obtain ⟨s, a, l', g⟩ := pushShore e hp h.left l
  obtain ⟨t, b, r', k⟩ := pushShore e hp h.right r
  obtain ⟨Z, i, f⟩ := push F g.right k.right h.integral
  exact ⟨⟨s, t, Z⟩, ⟨a, b, i, (g.tri f k).mpr h.triangle⟩, l', r', prob_eq f⟩
section
variable [W.Dense] [W.Trimmed] [F.Trim]

private lemma liftShore (e : Edge F o.Z p.Z) (ho : o.Valid)
    {t : Shore p} (h : t.Valid) (u : V.slope t.B = 1) :
    ∃ s : Shore o, s.Valid ∧ W.slope s.B = 1 ∧ Edge F s.U t.U := by
  obtain ⟨B, b, r⟩ := F.liftBundle h.bundle
  obtain ⟨U, i, a⟩ := liftEdge F e.left r h.integral
  exact ⟨⟨_, U⟩, ⟨ho, b, i, (e.tri a a).mp h.triangle⟩,
    (F.slope b).symm.trans (r.symm ▸ u), a⟩

private lemma liftSuccess (e : Edge F o.Z p.Z) (ho : o.Valid) (h : Success p μ) :
    Success o μ := by
  obtain ⟨d, h, l, r, rfl⟩ := h
  obtain ⟨s, a, l', g⟩ := liftShore e ho h.left l
  obtain ⟨t, b, r', k⟩ := liftShore e ho h.right r
  obtain ⟨Z, i, f⟩ := liftEdge F g.right k.right h.integral
  exact ⟨⟨s, t, Z⟩, ⟨a, b, i, (g.tri f k).mp h.triangle⟩, l', r', (prob_eq f).symm⟩
end

lemma duel (ret : Returns F) (ho : o.Valid) :
    ∃ p : Root V G, p.Valid ∧ Edge F o.Z p.Z ∧ ∀ μ, Success p μ → Success o μ := by
  obtain ⟨T, _, _, _, r, a, b⟩ := ret
    ((W.near_c_ob o.A).and (W.near_forall (fun s ↦ W.near_g_arr (o.Z.proj s))))
  obtain ⟨q, hq, e⟩ := pushRoot r.up ho
  obtain ⟨p, hp, g⟩ := pushRoot r.via hq
  have m : F.c.ob o.A = p.A := by rw [← r.out.c_ob, e.left, g.left]
  have n : r.back.c.ob q.A = o.A := by rw [← e.left, r.roundtrip_eq.c_ob, a]
  have k : Edge r.back q.Z o.Z := ⟨n, n, fun s ↦ by rw [← e.proj, r.roundtrip_eq.g_arr, b]⟩
  exact ⟨p, hp, ⟨m, m, fun s ↦ by rw [← r.out.g_arr, e.proj, g.proj]⟩,
    fun _ h ↦ pushSuccess k ho (liftSuccess g hq h)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Round
end
end

-- WeakLimit.Defs.lean
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}

structure ContinuitySet (μ : Measure α) (s : Set α) : Prop where
  measurableSet : MeasurableSet s
  null : μ (frontier s) = 0

structure WeakLimit (l : Filter ι) (μ : ι → Measure α) (ν : Measure α) : Prop where
  finite : IsFiniteMeasure ν
  apply {s} : ContinuitySet ν s → Tendsto (fun i ↦ μ i s) l (𝓝 (ν s))
namespace ContinuitySet
variable {μ : Measure α} {s t : Set α}

lemma univ : ContinuitySet μ univ := ⟨.univ, by simp⟩

lemma empty : ContinuitySet μ ∅ := ⟨.empty, by simp⟩

lemma compl (h : ContinuitySet μ s) : ContinuitySet μ sᶜ :=
  ⟨h.measurableSet.compl, by rw [frontier_compl, h.null]⟩

lemma inter (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s ∩ t) :=
  ⟨hs.measurableSet.inter ht.measurableSet, measure_mono_null
    ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hs.null ht.null)⟩

lemma union (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s ∪ t) := by simpa only [compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

lemma sdiff (hs : ContinuitySet μ s) (ht : ContinuitySet μ t) :
    ContinuitySet μ (s \ t) := hs.inter ht.compl

lemma mono {ν : Measure α} (h : ContinuitySet μ s) (hle : ν ≤ μ) :
    ContinuitySet ν s :=
  ⟨h.measurableSet, nonpos_iff_eq_zero.mp ((hle _).trans_eq h.null)⟩

lemma add {ν : Measure α} (h : ContinuitySet μ s) (h' : ContinuitySet ν s) :
    ContinuitySet (μ + ν) s :=
  ⟨h.measurableSet, by rw [Measure.add_apply, h.null, h'.null, add_zero]⟩

lemma left {ν : Measure α} (h : ContinuitySet (μ + ν) s) : ContinuitySet μ s :=
  h.mono (le_add_of_nonneg_right bot_le)

lemma right {ν : Measure α} (h : ContinuitySet (μ + ν) s) : ContinuitySet ν s :=
  h.mono (le_add_of_nonneg_left bot_le)
end ContinuitySet
namespace WeakLimit
variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}

lemma const (l : Filter ι) (ν : Measure α) [IsFiniteMeasure ν] :
    WeakLimit l (fun _ ↦ ν) ν := ⟨inferInstance, fun _ ↦ tendsto_const_nhds⟩

lemma congr {μ' : ι → Measure α} (h : WeakLimit l μ ν) (he : μ =ᶠ[l] μ') :
    WeakLimit l μ' ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).congr' (he.mono fun _ e ↦ by rw [e])⟩

lemma monotone {l' : Filter ι} (h : WeakLimit l μ ν) (hle : l' ≤ l) :
    WeakLimit l' μ ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).mono_left hle⟩

lemma comp {κ : Type*} {k : Filter κ} {f : κ → ι} (h : WeakLimit l μ ν)
    (hf : Tendsto f k l) : WeakLimit k (μ ∘ f) ν :=
  ⟨h.finite, fun hs ↦ (h.apply hs).comp hf⟩

lemma eventually_finite (h : WeakLimit l μ ν) : ∀ᶠ i in l, IsFiniteMeasure (μ i) := by
  have := h.finite
  exact ((h.apply .univ).eventually_lt_const (measure_lt_top _ _)).mono fun _ h ↦ ⟨h⟩

lemma real (h : WeakLimit l μ ν) {s} (hs : ContinuitySet ν s) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) := by
  have := h.finite
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h.apply hs)

lemma of_real [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ s, ContinuitySet ν s → Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s))) :
    WeakLimit l μ ν := by
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.tendsto_ofReal (h _ hs)

lemma add {μ' : ι → Measure α} {ν' : Measure α}
    (h : WeakLimit l μ ν) (h' : WeakLimit l μ' ν') :
    WeakLimit l (fun i ↦ μ i + μ' i) (ν + ν') := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simp only [Measure.add_apply]
  exact (h.apply hs.left).add (h'.apply hs.right)
end WeakLimit
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C06.Label.LimDefs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Filter Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
open Filter MeasureTheory Set
open scoped Topology ENNReal
open Sheet.UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}

structure Lim (l : F.UPLink) (L : ∀ i, Label (X i).End α) (M : Label Y.End α) : Prop where
  src : ∀ᶠ i in U, l.src i = X i
  tgt : l.tgt = Y
  proj {s} : ContinuitySet M.law s → l.Arr l (fun i ↦ (L i).proj s) (M.proj s)

def label [Nonempty α] (l : F.UPLink) (L : ∀ i, Label (X i).End α) :
    Label l.tgt.End α :=
  .pick (l.Lim L) (fun _ ↦ inferInstance)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
