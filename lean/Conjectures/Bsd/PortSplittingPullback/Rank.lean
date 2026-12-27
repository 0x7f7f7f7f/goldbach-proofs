import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.ArrMetricLabel
import Conjectures.Bsd.ClosureC07PrslotTheory.SheetOps
import Conjectures.Bsd.ClosureExportRadcomC06Ext10

-- Adapted from OpenAI math, 25d68c071b48, RADCOM C06/Label/Tensor and
-- C08/Split/Subgroup (Apache-2.0). Use the supplied joint label.
noncomputable section
namespace PullbackTensor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.RadcomMegaC07C08
open MeasureTheory Set
open scoped Classical ENNReal

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {X : C.Ob}

theorem rrend (e : X.End) : rr e = len e.arr := by
  have p := e.par 0
  change dist e.arr.graph (0 : X.End).arr.graph / 2 + (if e.arr.Par (0 : X.End).arr then 0 else 1) = _
  rw [if_pos p, add_zero, Arr.dist_graph p, ← Ob.Hom.arr_sub, sub_zero]
  ring

theorem rrt {e f : X.End} {g : (X * X).End} (h : g.arr = e.arr * f.arr) :
    rr g = rr e * rr f := by
  rw [rrend, rrend, rrend, h, ← Arr.len_im, ← Arr.len_im, ← Arr.len_im,
    Conjectures.Bsd.ClosureC07PrslotTheoryAux.im_mul]
  exact ProductLength.len_mul e.arr.im_le_full f.arr.im_le_full

def rmap (X : C.Ob) : X.End →+* (X * X).End where
  toFun e := ⟨e.arr * X.id, ⟨by rw [Tensor.src_mul,e.on.src,Ob.src_id],by rw [Tensor.tgt_mul,e.on.tgt,Ob.tgt_id]⟩⟩
  map_zero' := Ob.Hom.ext (Conjectures.Bsd.ClosureC07PrslotTheoryAux.zero_mul_arr X X X.id)
  map_one' := Ob.Hom.ext (Tensor.id_mul X X).symm
  map_mul' e f := Ob.Hom.ext (Conjectures.Bsd.ClosureC07PrslotTheoryAux.comp_mul_id (f.on.tgt.trans e.on.src.symm) X)
  map_add' e f := Ob.Hom.ext (Tensor.add_mul (e.par f) X.id)

def lmap (X : C.Ob) : X.End →+* (X * X).End where
  toFun e := ⟨X.id * e.arr, ⟨by rw [Tensor.src_mul,e.on.src,Ob.src_id],by rw [Tensor.tgt_mul,e.on.tgt,Ob.tgt_id]⟩⟩
  map_zero' := Ob.Hom.ext (Conjectures.Bsd.ClosureC07PrslotTheoryAux.mul_zero_arr X.id X X)
  map_one' := Ob.Hom.ext (Tensor.id_mul X X).symm
  map_mul' e f := Ob.Hom.ext (Conjectures.Bsd.ClosureC07PrslotTheoryAux.id_mul_comp X (f.on.tgt.trans e.on.src.symm))
  map_add' e f := Ob.Hom.ext (Conjectures.Bsd.ClosureC07PrslotTheoryAux.mul_add_arr X.id (e.par f))

variable {K : Type} [MeasurableSpace K] [Nonempty K]

theorem lift (U : Label X.End K) (F : X.End →+* (X * X).End)
    (h : ∀ e, rr (F e) = rr (1 : X.End) * rr e) :
    ∃ J : Label (X * X).End K, ∀ s, J.event s = F (U.event s) := by
  refine ⟨{
    event := fun s => F (U.event s)
    law := ENNReal.ofReal (rr (1 : X.End)) • U.law
    event_univ := by rw [U.event_univ, map_one]
    event_compl := fun hs => by rw [U.event_compl hs, map_sub, map_one]
    event_inter := fun hs ht => by rw [U.event_inter hs ht, map_mul]
    event_nonmeas := fun hs => by rw [U.event_nonmeas hs, map_zero]
    law_apply := fun hs => by rw [Measure.smul_apply, smul_eq_mul, U.law_apply hs, h,
      ENNReal.ofReal_mul (rr_nonneg _)]
  },fun _ => rfl⟩

theorem er (U : Label X.End K) (s : Set K) :
    (U.tensorRight X).event s = rmap X (U.event s) := by
  obtain ⟨J,hJ⟩ := lift U (rmap X) (fun e => by
    rw [mul_comm]; exact rrt (e := e) (f := (1 : X.End)) rfl)
  have h : ∃ J : Label (X * X).End K, ∀ t, J.proj t = U.proj t * X.id :=
    ⟨J,fun t => congrArg Ob.Hom.arr (hJ t)⟩
  unfold Label.tensorRight Label.pick
  rw [dif_pos h]
  exact Ob.Hom.ext (h.choose_spec s)

theorem el (U : Label X.End K) (s : Set K) :
    (U.tensorLeft X).event s = lmap X (U.event s) := by
  obtain ⟨J,hJ⟩ := lift U (lmap X) (fun e => rrt (e := (1 : X.End)) (f := e) rfl)
  have h : ∃ J : Label (X * X).End K, ∀ t, J.proj t = X.id * U.proj t :=
    ⟨J,fun t => congrArg Ob.Hom.arr (hJ t)⟩
  unfold Label.tensorLeft Label.pick
  rw [dif_pos h]
  exact Ob.Hom.ext (h.choose_spec s)

theorem rrlr (e f : X.End) : rr (rmap X e * lmap X f) = rr e * rr f := by
  apply rrt
  change (e.arr * X.id).comp (X.id * f.arr) = e.arr * f.arr
  simpa only [e.on.src, f.on.tgt] using (Conjectures.Bsd.ClosureC07PrslotTheoryAux.mul_eq_comp e.arr f.arr).symm
end PullbackTensor
