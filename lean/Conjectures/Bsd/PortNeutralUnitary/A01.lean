import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C08_Split_Sync

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
namespace PortAuxPortNeutralUnitary.Base
alias one_mul := one_mul
alias mul_one := mul_one
alias mul_assoc := mul_assoc
alias sub_eq_zero := sub_eq_zero
alias sup_le_iff := sup_le_iff
alias map_add := map_add
alias map_sub := map_sub
abbrev SetDense {X : Type*} [TopologicalSpace X] (s : Set X) : Prop := Dense s
end PortAuxPortNeutralUnitary.Base

namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
noncomputable section
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.UP.Defs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
variable (C : ι → Sheet) [∀ i, (C i).Length]

def UP.model : UP.Model U C := (Conjectures.Bsd.RadcomMegaC07C08.UPP.exists_model U C).some

abbrev UP : Sheet := Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U C
namespace UP

def data : Data U C (UP U C) := (model U C).data
variable {C}

def ob (X : ∀ i, (C i).Ob) : (UP U C).Ob := (data U C).ob X

def cut (A : ∀ i, (C i).Cut) : (UP U C).Cut := (data U C).cut A

def arr (f : ∀ i, (C i).Arr) : (UP U C).Arr := (data U C).arr f
end UP
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Cut

@[simp] theorem mem_sg : x ∈ U.sg ↔ x ∈ U := Iff.rfl
alias extPort := Conjectures.Bsd.SeedC03.Sheet.Cut.ext
@[simp] alias zero_memPort := Conjectures.Bsd.SeedC03.Sheet.Cut.zero_mem
@[simp] alias neg_mem_iffPort := Conjectures.Bsd.SeedC03.Sheet.Cut.neg_mem_iff
@[simp] alias mem_botPort := Conjectures.Bsd.SeedC03.Sheet.Cut.mem_bot
@[simp] alias mem_infPort := Conjectures.Bsd.SeedC03.Sheet.Cut.mem_inf
end Cut
namespace Arr
@[simp] alias on_iffPort := Conjectures.Bsd.SeedC03.Sheet.Arr.on_iff
@[simp] alias par_iffPort := Conjectures.Bsd.SeedC03.Sheet.Arr.par_iff
alias extPort := Conjectures.Bsd.SeedC03.Sheet.Arr.ext
end Arr
namespace Ob
@[simp] alias full_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.full_zero
@[simp] alias src_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_id
@[simp] alias tgt_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_id
@[simp] alias src_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_zero
@[simp] alias tgt_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_zero
@[simp] alias zero_applyPort := Conjectures.Bsd.SeedC03.Sheet.Ob.zero_apply
end Ob
namespace Arr
@[simp] alias src_compPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_comp
@[simp] alias tgt_compPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_comp
@[simp] alias comp_applyPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comp_apply
@[simp] alias apply_idPort := Conjectures.Bsd.SeedC03.Sheet.Arr.apply_id
@[simp] alias id_apply_applyPort := Conjectures.Bsd.SeedC03.Sheet.Arr.id_apply_apply
@[simp] alias comp_idPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comp_id
@[simp] alias id_compPort := Conjectures.Bsd.SeedC03.Sheet.Arr.id_comp
@[simp] alias comp_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comp_zero
@[simp] alias zero_compPort := Conjectures.Bsd.SeedC03.Sheet.Arr.zero_comp
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Arr.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
open Cut
@[simp] alias src_negPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_neg
@[simp] alias tgt_negPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_neg
@[simp] alias src_addPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_add
@[simp] alias tgt_addPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_add
@[simp] alias src_subPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_sub
@[simp] alias tgt_subPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_sub
@[simp] alias neg_applyPort := Conjectures.Bsd.SeedC03.Sheet.Arr.neg_apply
@[simp] alias add_applyPort := Conjectures.Bsd.SeedC03.Sheet.Arr.add_apply
@[simp] alias sub_applyPort := Conjectures.Bsd.SeedC03.Sheet.Arr.sub_apply
@[simp] alias neg_compPort := Conjectures.Bsd.SeedC03.Sheet.Arr.neg_comp
@[simp] alias comp_negPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comp_neg

theorem mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map]
  refine ⟨?_, by rintro ⟨x,_,hu,e⟩; exact ⟨x,hu,e⟩⟩
  rintro ⟨x,hu,rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl _⟩
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Cut.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {x y z : C.El}
namespace Cut
@[simp] alias support_botPort := Conjectures.Bsd.SeedC03.Sheet.Cut.support_bot
@[simp] alias support_supPort := Conjectures.Bsd.SeedC03.Sheet.Cut.support_sup
section
variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)
@[simp] alias extend_botPort := Conjectures.Bsd.SeedC03.Sheet.Cut.extend_bot
variable (h : ∀ X, f X ⊥ = ⊥)
include h
end
end Cut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Image.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
open Cut
@[simp] alias map_botPort := Conjectures.Bsd.SeedC03.Sheet.Arr.map_bot
@[simp] alias comap_botPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comap_bot
@[simp] alias map_fullPort := Conjectures.Bsd.SeedC03.Sheet.Arr.map_full
@[simp] alias comap_fullPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comap_full
@[simp] alias map_kerPort := Conjectures.Bsd.SeedC03.Sheet.Arr.map_ker
@[simp] alias comap_imPort := Conjectures.Bsd.SeedC03.Sheet.Arr.comap_im
end Arr
namespace Ob
open Cut Arr
@[simp] alias ker_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.ker_id
@[simp] alias im_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.im_id
@[simp] alias map_zero_arrPort := Conjectures.Bsd.SeedC03.Sheet.Ob.map_zero_arr
@[simp] alias comap_zero_arrPort := Conjectures.Bsd.SeedC03.Sheet.Ob.comap_zero_arr
@[simp] alias ker_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.ker_zero
@[simp] alias im_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.im_zero
end Ob
namespace Arr
open Cut
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.Basic.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
section Fits

theorem Fits.of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem Fits.congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  hx.of_le (h.mono fun _ he => le_of_eq (congrArg _ he.symm))

theorem Fits.of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

theorem FitsArr.of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (Arr.On (f i) (X i) (Y i))) :
    FitsArr U f :=
  ⟨hx.congr (h.mono fun _ hf => hf.src.symm), hy.congr (h.mono fun _ hf => hf.tgt.symm)⟩

theorem FitsArr.of_par (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := .of_on hf.src hf.tgt h

theorem FitsArr.congr (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    FitsArr U g := hf.of_par (h.mono fun _ he => he ▸ .refl _)

theorem FitsCut.congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

theorem fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

theorem Fits.id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

theorem Fits.zero (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

theorem Fits.full (hx : Fits U X) : FitsCut U (fun i => (X i).full) :=
  .full hx

theorem Fits.cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    FitsCut U A := hx.full.mono h

theorem FitsArr.comp (hg : FitsArr U g) (hf : FitsArr U f) :
    FitsArr U (fun i => (Arr.comp (g i) (f i))) := ⟨hf.src, hg.tgt⟩

theorem FitsArr.neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsCut.bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_zero.cut (.of_forall fun _ => bot_le)

theorem FitsCut.inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)

theorem FitsCut.inf_right (ha : FitsCut U A) : FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (.of_forall fun _ => inf_le_left)

theorem FitsArr.map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  hf.tgt.cut (.of_forall fun _ => Arr.map_le_full ..)

theorem FitsArr.comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  hf.src.cut (.of_forall fun _ => Arr.comap_le_full ..)

theorem FitsArr.ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) :=
  hf.comap (A := fun _ => ⊥)

theorem FitsArr.im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) :=
  hf.map (A := fun i => (f i).src.full)
end Fits
variable [Small.{1} ι] [UPTheory]

theorem ob_congr : (∀ᶠ i in (U : Filter ι), X i = Y i) → ob U X = ob U Y :=
  (data U C).ob_congr

theorem cut_congr : (∀ᶠ i in (U : Filter ι), A i = B i) → cut U A = cut U B :=
  (data U C).cut_congr

theorem arr_congr : (∀ᶠ i in (U : Filter ι), f i = g i) → arr U f = arr U g :=
  (data U C).arr_congr

theorem ob_reflect : Fits U X → Fits U Y → ob U X = ob U Y →
    ∀ᶠ i in (U : Filter ι), X i = Y i :=
  (data U C).ob_reflect

theorem ob_lift (X : (UP U C).Ob) : ∃ Y, Fits U Y ∧ ob U Y = X :=
  (data U C).ob_lift X

theorem cut_lift (A : (UP U C).Cut) : ∃ B, FitsCut U B ∧ cut U B = A :=
  (data U C).cut_lift A

theorem cut_len : FitsCut U A → Tendsto (fun i => len (A i)) U (𝓝 (len (cut U A))) :=
  (data U C).cut_len

variable (U C) in
@[simp]
theorem cut_bot : cut (C := C) U (fun _ => ⊥) = ⊥ :=
  (data U C).cut_bot

theorem cut_inf : FitsCut U A → FitsCut U B →
    cut U (fun i => A i ⊓ B i) = cut U A ⊓ cut U B :=
  (data U C).cut_inf

theorem cut_sup : FitsCut U A → FitsCut U B →
    cut U (fun i => A i ⊔ B i) = cut U A ⊔ cut U B :=
  (data U C).cut_sup

theorem cut_full : Fits U X → cut U (fun i => (X i).full) = (ob U X).full :=
  (data U C).cut_full

variable (U) in
@[simp]
theorem src_arr (f : ∀ i, (C i).Arr) : (arr U f).src = ob U (fun i => (f i).src) :=
  (data U C).src_arr f

variable (U) in
@[simp]
theorem tgt_arr (f : ∀ i, (C i).Arr) : (arr U f).tgt = ob U (fun i => (f i).tgt) :=
  (data U C).tgt_arr f

variable (U C) in
@[simp]
theorem ob_zero : ob (C := C) U (fun _ => 0) = 0 :=
  (data U C).ob_zero

theorem arr_id : Fits U X → arr U (fun i => (X i).id) = (ob U X).id :=
  (data U C).arr_id

theorem arr_fst : Fits U X → Fits U Y →
    arr U (fun i => (X i).fst (Y i)) = (ob U X).fst (ob U Y) :=
  (data U C).arr_fst

theorem arr_snd : Fits U X → Fits U Y →
    arr U (fun i => (X i).snd (Y i)) = (ob U X).snd (ob U Y) :=
  (data U C).arr_snd

theorem arr_comp : FitsArr U g → FitsArr U f →
    arr U (fun i => (Arr.comp (g i) (f i))) = (Arr.comp (arr U g) (arr U f)) :=
  (data U C).arr_comp

theorem arr_add : FitsArr U f → FitsArr U g →
    arr U (fun i => f i + g i) = arr U f + arr U g :=
  (data U C).arr_add

theorem cut_map : FitsArr U f → FitsCut U A →
    cut U (fun i => (f i).map (A i)) = (arr U f).map (cut U A) :=
  (data U C).cut_map

theorem cut_comap : FitsArr U f → FitsCut U A →
    cut U (fun i => (f i).comap (A i)) = (arr U f).comap (cut U A) :=
  (data U C).cut_comap

theorem ob_eq (hx : Fits U X) (hy : Fits U Y) :
    ob U X = ob U Y ↔ ∀ᶠ i in (U : Filter ι), X i = Y i :=
  ⟨ob_reflect hx hy, ob_congr⟩

theorem arr_src (h : ∀ᶠ i in (U : Filter ι), (f i).src = X i) :
    (arr U f).src = ob U X :=
  (src_arr ..).trans (ob_congr h)

theorem arr_tgt (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = X i) :
    (arr U f).tgt = ob U X :=
  (tgt_arr ..).trans (ob_congr h)

theorem arr_on (h : ∀ᶠ i in (U : Filter ι), (Arr.On (f i) (X i) (Y i))) :
    (Arr.On (arr U f) (ob U X) (ob U Y)) :=
  ⟨arr_src (h.mono fun _ hi => hi.src), arr_tgt (h.mono fun _ hi => hi.tgt)⟩

theorem arr_on_iff (hf : FitsArr U f) (hx : Fits U X) (hy : Fits U Y) :
    ((Arr.On (arr U f) (ob U X) (ob U Y))) ↔ ∀ᶠ i in (U : Filter ι), (Arr.On (f i) (X i) (Y i)) := by
  rw [Arr.on_iff, src_arr, tgt_arr, ob_eq hf.src hx, ob_eq hf.tgt hy]
  simp only [Arr.on_iff, eventually_and]

theorem arr_par_iff (hf : FitsArr U f) (hg : FitsArr U g) :
    (arr U f).Par (arr U g) ↔ ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
  unfold Arr.Par
  rw [src_arr, tgt_arr]
  exact arr_on_iff hf hg.src hg.tgt

theorem arr_par (h : ∀ᶠ i in (U : Filter ι), (f i).Par (g i)) :
    (arr U f).Par (arr U g) := by
  rw [Arr.Par, src_arr, tgt_arr]
  exact arr_on h

theorem cut_mono (hb : FitsCut U B) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    cut U A ≤ cut U B := by
  rw [← inf_eq_left, ← cut_inf (hb.mono h) hb]
  exact cut_congr (h.mono fun _ => inf_eq_left.mpr)

theorem cut_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    cut U A ≤ (ob U X).full := by rw [← cut_full hx]; exact cut_mono hx.full h

theorem cut_lift_le (hb : FitsCut U B) {a} (ha : a ≤ cut U B) :
    ∃ A, (∀ i, A i ≤ B i) ∧ cut U A = a := by
  obtain ⟨A, h, rfl⟩ := cut_lift a
  exact ⟨_, fun _ => inf_le_right, (cut_inf h hb).trans (inf_eq_left.mpr ha)⟩

theorem cut_lift_on (hx : Fits U X) {a} (ha : a ≤ (ob U X).full) :
    ∃ A, (∀ i, A i ≤ (X i).full) ∧ cut U A = a :=
  cut_lift_le hx.full ((cut_full hx).symm ▸ ha)

theorem cut_im (hf : FitsArr U f) :
    cut U (fun i => (f i).im) = (arr U f).im := by
  unfold Arr.im
  rw [cut_map hf hf.src.full, cut_full hf.src, src_arr]

theorem cut_ker (hf : FitsArr U f) :
    cut U (fun i => (f i).ker) = (arr U f).ker := by
  unfold Arr.ker
  rw [cut_comap hf .bot, cut_bot]

theorem arr_mono (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (arr U f).Mono := by
  rw [Arr.Mono, ← cut_ker hf, ← cut_bot U C]
  exact cut_congr h

theorem arr_epi (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (arr U f).Epi := by
  rw [Arr.Epi, ← cut_im hf, tgt_arr, ← cut_full hf.tgt]
  exact cut_congr h

theorem arr_iso (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Iso) :
    (arr U f).Iso :=
  ⟨arr_mono hf (h.mono fun _ => And.left), arr_epi hf (h.mono fun _ => And.right)⟩

theorem arr_exact (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), Exact (f i) (g i)) :
    Exact (arr U f) (arr U g) := by
  constructor
  · rw [tgt_arr, src_arr]
    exact ob_congr (h.mono fun _ => Exact.mid)
  · rw [← cut_im hf, ← cut_ker hg]
    exact cut_congr (h.mono fun _ => Exact.eq)

theorem arr_shortExact (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) :
    ShortExact (arr U f) (arr U g) where
  toExact := arr_exact hf hg (h.mono fun _ => ShortExact.toExact)
  mono := arr_mono hf (h.mono fun _ => ShortExact.mono)
  epi := arr_epi hg (h.mono fun _ => ShortExact.epi)

theorem ob_plus (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => (HasPlus.plus (X i) (Y i))) = (HasPlus.plus (ob U X) (ob U Y)) := by
  have h := congrArg Arr.src (arr_fst hx hy)
  rw [src_arr] at h
  exact h

theorem ob_rk (hx : Fits U X) :
    Tendsto (fun i => (X i).rk) U (𝓝 (ob U X).rk) := by
  unfold Ob.rk
  rw [← cut_full hx]
  exact cut_len hx.full

theorem arr_len (hf : FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (arr U f))) := by
  rw [← Arr.len_im, ← cut_im hf]
  exact cut_len hf.im
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.Plus.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}
namespace Ob

@[simp] theorem src_fstP (X Y : C.Ob) : (X.fst Y).src = (HasPlus.plus X Y) := rfl
@[simp] alias tgt_fstPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_fst

@[simp] theorem src_sndP (X Y : C.Ob) : (X.snd Y).src = (HasPlus.plus X Y) := rfl
@[simp] alias tgt_sndPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_snd
@[simp] alias src_inlPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_inl

@[simp] theorem tgt_inlP (X Y : C.Ob) : (X.inl Y).tgt = (HasPlus.plus X Y) := rfl
@[simp] alias src_inrPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_inr

@[simp] theorem tgt_inrP (X Y : C.Ob) : (X.inr Y).tgt = (HasPlus.plus X Y) := rfl
variable (X Y)

theorem fst_memP (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem _

theorem snd_memP (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem _

@[simp] theorem zip_memP (x y : C.El) : X.zip Y x y ∈ ((HasPlus.plus X Y)).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem _) ((X.inr Y).apply_mem _)
@[simp] alias fst_zipPort := Conjectures.Bsd.SeedC03.Sheet.Ob.fst_zip
@[simp] alias snd_zipPort := Conjectures.Bsd.SeedC03.Sheet.Ob.snd_zip

@[simp] theorem zip_fst_sndP (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = ((HasPlus.plus X Y)).id z := C.pair_fst_snd _ _ _
@[simp] alias zip_zero_rightPort := Conjectures.Bsd.SeedC03.Sheet.Ob.zip_zero_right
@[simp] alias zip_zero_leftPort := Conjectures.Bsd.SeedC03.Sheet.Ob.zip_zero_left

@[simp] theorem id_zipP (x y : C.El) : ((HasPlus.plus X Y)).id (X.zip Y x y) = X.zip Y x y :=
  id_apply (zip_memP ..)
@[simp] alias zip_id_leftPort := Conjectures.Bsd.SeedC03.Sheet.Ob.zip_id_left
@[simp] alias zip_id_rightPort := Conjectures.Bsd.SeedC03.Sheet.Ob.zip_id_right

theorem zip_sub (x x' y y' : C.El) :
    X.zip Y (x-x') (y-y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, zip_add, zip_neg]
@[simp] alias fst_inl_applyPort := Conjectures.Bsd.SeedC03.Sheet.Ob.fst_inl_apply
@[simp] alias fst_inlPort := Conjectures.Bsd.SeedC03.Sheet.Ob.fst_inl
@[simp] alias fst_inr_applyPort := Conjectures.Bsd.SeedC03.Sheet.Ob.fst_inr_apply
@[simp] alias fst_inrPort := Conjectures.Bsd.SeedC03.Sheet.Ob.fst_inr
@[simp] alias snd_inl_applyPort := Conjectures.Bsd.SeedC03.Sheet.Ob.snd_inl_apply
@[simp] alias snd_inlPort := Conjectures.Bsd.SeedC03.Sheet.Ob.snd_inl
@[simp] alias snd_inr_applyPort := Conjectures.Bsd.SeedC03.Sheet.Ob.snd_inr_apply
@[simp] alias snd_inrPort := Conjectures.Bsd.SeedC03.Sheet.Ob.snd_inr
variable {X Y}

theorem unzipP (hz : z ∈ ((HasPlus.plus X Y)).full) : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_sndP, id_apply hz]

theorem exists_zip (hz : z ∈ ((HasPlus.plus X Y)).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, fst_memP .., _, snd_memP .., unzipP hz⟩

theorem plus_ext (hx : x ∈ ((HasPlus.plus X Y)).full) (hy : y ∈ ((HasPlus.plus X Y)).full)
    (h : X.fst Y x = X.fst Y y) (k : X.snd Y x = X.snd Y y) : x = y :=
  (unzipP hx).symm.trans ((congrArg₂ _ h k).trans (unzipP hy))

theorem zip_eq_iff (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [fst_zip, id_apply hx, id_apply hx'] using congrArg (X.fst Y).run h
    · simpa only [snd_zip, id_apply hy, id_apply hy'] using congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl
end Ob
namespace Arr
@[simp] alias src_pairPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_pair

@[simp] theorem tgt_pairP (f g : C.Arr) : (f.pair g).tgt = (HasPlus.plus f.tgt g.tgt) := rfl

@[simp] theorem src_copairP (f g : C.Arr) : (f.copair g).src = (HasPlus.plus f.src g.src) := rfl

@[simp] theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl

@[simp] theorem src_plusP (f g : C.Arr) : ((HasPlus.plus f g)).src = (HasPlus.plus f.src g.src) := rfl

@[simp] theorem tgt_plusP (f g : C.Arr) : ((HasPlus.plus f g)).tgt = (HasPlus.plus f.tgt g.tgt) := rfl

theorem On.pair (hf : (Arr.On f X Y)) (hg : (Arr.On g X Z)) :
    (Arr.On (f.pair g) X ((HasPlus.plus Y Z))) := ⟨hf.src, by rw [tgt_pairP, hf.tgt, hg.tgt]⟩

theorem On.copair (hf : (Arr.On f X Z)) (hg : (Arr.On g Y Z)) :
    (Arr.On (f.copair g) ((HasPlus.plus X Y)) Z) := ⟨by simp [hf.src, hg.src], hf.tgt⟩

theorem On.plus {W : C.Ob} (hf : (Arr.On f X Z)) (hg : (Arr.On g Y W)) :
    (Arr.On ((HasPlus.plus f g)) ((HasPlus.plus X Y)) ((HasPlus.plus Z W))) := by simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem On.pair_apply (hf : (Arr.On f X Y)) (hg : (Arr.On g X Z)) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply h.symm]

@[simp] theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem plus_applyP (f g : C.Arr) (z : C.El) :
    ((HasPlus.plus f g)) z = f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  pair_apply (f := (Arr.comp f (f.src.fst g.src))) (g := (Arr.comp g (f.src.snd g.src))) rfl _

@[simp] theorem plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    ((HasPlus.plus f g)) (X.zip Y x y) = f.tgt.zip g.tgt (f x) (g y) := by
  rw [plus_applyP, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem On.plus_zip {W : C.Ob} (hf : (Arr.On f X Z)) (hg : (Arr.On g Y W)) (x y : C.El) :
    ((HasPlus.plus f g)) (X.zip Y x y) = Z.zip W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [pair_apply']

@[simp] theorem fst_comp_pairP (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (X.fst Y) (f.pair g)) = f :=
  Arr.ext rfl hf.symm (fst_comp_pair_apply hf hg)

@[simp] theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (f.copair g) (X.inl Y)) = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

@[simp] theorem fst_plus_applyP (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (((HasPlus.plus f g)) x) = f (f.src.fst g.src x) := by
  subst X Y
  simp [plus_applyP]

@[simp] theorem fst_plusP (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (X.fst Y) (((HasPlus.plus f g)))) = (Arr.comp f (f.src.fst g.src)) :=
  Arr.ext rfl hf.symm (fst_plus_applyP hf hg)

@[simp] theorem plus_inl_applyP (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((HasPlus.plus f g)) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  subst X Y
  simp [plus_applyP]

@[simp] theorem plus_inlP (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (((HasPlus.plus f g))) (X.inl Y)) = (Arr.comp (f.tgt.inl g.tgt) f) :=
  Arr.ext hf.symm rfl (plus_inl_applyP hf hg)

@[simp] theorem snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) :
    X.snd Y (f.pair g x) = g x := by
  subst X Y
  simp [pair_apply h]

@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) :
    (Arr.comp (X.snd Y) (f.pair g)) = g :=
  Arr.ext h hg.symm (snd_comp_pair_apply hf hg h)

@[simp] theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (Arr.comp (f.copair g) (X.inr Y)) = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

@[simp] theorem snd_plus_applyP (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y (((HasPlus.plus f g)) x) = g (f.src.snd g.src x) := by
  subst X Y
  simp [plus_applyP]

@[simp] theorem snd_plusP (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (X.snd Y) (((HasPlus.plus f g)))) = (Arr.comp g (f.src.snd g.src)) :=
  Arr.ext rfl hg.symm (snd_plus_applyP hf hg)

@[simp] theorem plus_inr_applyP (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((HasPlus.plus f g)) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  subst X Y
  simp [plus_applyP]

@[simp] theorem plus_inrP (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (((HasPlus.plus f g))) (X.inr Y)) = (Arr.comp (f.tgt.inr g.tgt) g) :=
  Arr.ext hg.symm rfl (plus_inr_applyP hf hg)

@[simp] theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = ((HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [pair_apply, tgt_fst, tgt_snd, zip_fst_sndP]
  rfl

@[simp] theorem copair_inl_inr (X Y : C.Ob) : (X.inl Y).copair (X.inr Y) = ((HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [copair_apply]
  · exact zip_fst_sndP ..
  · rfl

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    (Arr.comp (X.inl Y) (X.fst Y)) + (Arr.comp (X.inr Y) (X.snd Y)) = ((HasPlus.plus X Y)).id :=
  pair_fst_snd_id X Y

@[simp] theorem id_plus_id (X Y : C.Ob) : (HasPlus.plus X.id Y.id) = ((HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  simp [plus_applyP] <;> exact fun _ => rfl

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    (Arr.comp (f.pair g) a) = ((Arr.comp f a)).pair ((Arr.comp g a)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply h, pair_apply] <;> rfl

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    (Arr.comp a (f.copair g)) = ((Arr.comp a f)).copair ((Arr.comp a g)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply h, copair_apply, map_add] <;> rfl

@[simp] theorem plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (((HasPlus.plus f g))) (a.pair b)) = ((Arr.comp f a)).pair ((Arr.comp g b)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply', pair_apply', plus_zip ha.symm hb.symm]
  rfl

@[simp] theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (f.copair g) (((HasPlus.plus a b)))) = ((Arr.comp f a)).copair ((Arr.comp g b)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', copair_apply',
    fst_plus_applyP ha hb, snd_plus_applyP ha hb]
  rfl

@[simp] theorem plus_comp_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (((HasPlus.plus f g))) (((HasPlus.plus a b)))) = (HasPlus.plus (((Arr.comp f a))) (((Arr.comp g b)))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, plus_applyP ((Arr.comp f a)), plus_applyP a, plus_zip ha.symm hb.symm]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (f.copair g) (a.pair b)) = (Arr.comp f a) + (Arr.comp g b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', pair_apply', ha, hb, fst_zip, snd_zip,
    apply_id rfl, apply_id rfl]
  rfl

@[simp] theorem pair_eta (h : f.tgt = (HasPlus.plus X Y)) :
    ((Arr.comp (X.fst Y) f)).pair ((Arr.comp (X.snd Y) f)) = f := by
  rw [← pair_comp, pair_fst_snd_id, id_comp h]
  rfl

@[simp] theorem copair_eta (h : f.src = (HasPlus.plus X Y)) :
    ((Arr.comp f (X.inl Y))).copair ((Arr.comp f (X.inr Y))) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id h]
  rfl

theorem tgt_plus_ext (hf : f.tgt = (HasPlus.plus X Y)) (hg : g.tgt = (HasPlus.plus X Y))
    (h : (Arr.comp (X.fst Y) f) = (Arr.comp (X.fst Y) g)) (k : (Arr.comp (X.snd Y) f) = (Arr.comp (X.snd Y) g)) : f = g :=
  (pair_eta hf).symm.trans ((congrArg₂ _ h k).trans (pair_eta hg))

theorem src_plus_ext (hf : f.src = (HasPlus.plus X Y)) (hg : g.src = (HasPlus.plus X Y))
    (h : (Arr.comp f (X.inl Y)) = (Arr.comp g (X.inl Y))) (k : (Arr.comp f (X.inr Y)) = (Arr.comp g (X.inr Y))) : f = g :=
  (copair_eta hf).symm.trans ((congrArg₂ _ h k).trans (copair_eta hg))

theorem plus_eq_pair (f g : C.Arr) :
    (HasPlus.plus f g) = ((Arr.comp f (f.src.fst g.src))).pair ((Arr.comp g (f.src.snd g.src))) := rfl

theorem plus_eq_copair (f g : C.Arr) :
    (HasPlus.plus f g) = ((Arr.comp (f.tgt.inl g.tgt) f)).copair ((Arr.comp (f.tgt.inr g.tgt) g)) := rfl

theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = (Arr.comp (f.tgt.inl Y) f) := by
  refine Arr.ext rfl rfl ?_
  simp [pair_apply']

theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = (Arr.comp (Y.inr f.tgt) f) := by
  refine Arr.ext h.symm rfl ?_
  simp [pair_apply', h]

theorem copair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.copair (X.zero Y) = (Arr.comp f (f.src.fst X)) := by
  refine Arr.ext rfl rfl ?_
  simp [copair_apply']

theorem copair_zero_left (X : C.Ob) (h : f.tgt = Y) :
    (X.zero Y).copair f = (Arr.comp f (X.snd f.src)) := by
  refine Arr.ext rfl h.symm ?_
  simp [copair_apply', h]

@[simp] theorem pair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).pair (Z.zero W) = X.zero ((HasPlus.plus Y W)) := by simp [pair_zero_right]

@[simp] theorem copair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).copair (Z.zero W) = ((HasPlus.plus X Z)).zero Y := by simp [copair_zero_right]

@[simp] theorem zero_plus_zero (X Y Z W : C.Ob) :
    (HasPlus.plus (X.zero Y) (Z.zero W)) = ((HasPlus.plus X Z)).zero ((HasPlus.plus Y W)) := by simp [plus_eq_pair]
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Graph.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

theorem Cut.le_of_zip (hu : U ≤ ((HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip (hu : U ≤ ((HasPlus.plus X Y)).full) (hv : V ≤ ((HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)
namespace Arr

theorem On.mem_graph_apply (hf : (Arr.On f X Y)) (x : C.El) : X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x
end Arr
namespace Ob

theorem exists_arr (X Y : C.Ob) (hu : U ≤ ((HasPlus.plus X Y)).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, ((Arr.On f X Y)) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : (Arr.On f X Y) := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ ((HasPlus.plus X Y)).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

theorem IsGraph.exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzipP (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_memP X Y z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem hzip' hzip
  rw [← zip_sub, sub_self, zip_zero_left] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (snd_memP X Y z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at this

theorem IsGraph.exists_arr (h : X.IsGraph Y U) : ∃ f, ((Arr.On f X Y)) ∧ f.graph = U :=
  Ob.exists_arr X Y h.le_full fun _ hx => h.exists_unique hx
end Ob
namespace Arr

theorem On.isGraph (hf : (Arr.On f X Y)) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_memP X Y z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply x, by rw [fst_zip, id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact hz.symm

theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := f.on_self.isGraph
end Arr

theorem Ob.isGraph_iff : X.IsGraph Y U ↔ ∃ f, ((Arr.On f X Y)) ∧ f.graph = U := by
  refine ⟨IsGraph.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph
namespace Ob
open scoped Classical in
def ofGraph (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph (X Y : C.Ob) (U : C.Cut) : (Arr.On (X.ofGraph Y U) X Y) := by
  unfold ofGraph
  split
  · rename_i h; exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).src = X :=
  (on_ofGraph ..).src

@[simp] theorem tgt_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).tgt = Y :=
  (on_ofGraph ..).tgt

theorem graph_ofGraph (h : X.IsGraph Y U) : (X.ofGraph Y U).graph = U := by
  rw [ofGraph, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

@[simp] theorem ofGraph_graph (hf : (Arr.On f X Y)) : X.ofGraph Y f.graph = f :=
  (graph_inj ((on_ofGraph ..).par hf)).mp (graph_ofGraph hf.isGraph)

theorem ofGraph_apply (h : X.IsGraph Y U) (hy : y ∈ Y.full) :
    X.ofGraph Y U x = y ↔ X.zip Y x y ∈ U := by
  rw [← (on_ofGraph X Y U).zip_mem_graph hy, graph_ofGraph h]
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Cancel.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Exact
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
open Cut
end Arr
namespace Ob
@[simp] alias mono_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.mono_id
@[simp] alias epi_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.epi_id
@[simp] alias iso_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.iso_id
end Ob
namespace Arr
end Arr
namespace Exact
open Arr

theorem comp (p : Exact f g) : (Arr.comp g f) = f.src.zero g.tgt :=
  (comp_eq_zero_iff p.mid).mpr p.eq.le

theorem apply_apply (p : Exact f g) (x : C.El) : g (f x) = 0 :=
  congr_apply p.comp x

theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  mem_im.mp (p.eq.symm ▸ mem_ker.mpr ⟨hy,h⟩)

theorem of_el (mid : f.tgt = g.src)
    (zero : ∀ x ∈ f.src.full, g (f x) = 0)
    (lift : ∀ y ∈ g.src.full, g y = 0 → ∃ x ∈ f.src.full, f x = y) :
    Exact f g := by
  refine ⟨mid, Cut.ext fun y => ?_⟩
  rw [mem_im,mem_ker]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨mid ▸ f.apply_mem _, zero _ hx⟩,
         fun h => lift _ h.1 h.2⟩

theorem pre (p : Exact f g) (epi : h.Epi) (mid : h.tgt = f.src) : Exact ((Arr.comp f h)) g :=
  ⟨p.mid, (epi.im_comp mid).trans p.eq⟩

theorem post (p : Exact f g) (mono : h.Mono) (mid : g.tgt = h.src) : Exact f ((Arr.comp h g)) :=
  ⟨p.mid, p.eq.trans (mono.ker_comp mid).symm⟩
end Exact
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Box.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}
namespace Ob
variable (X Y)

@[simp] theorem box_bot_botP : X.box Y ⊥ ⊥ = ⊥ := by simp [box]

@[simp] theorem box_full_fullP : X.box Y X.full Y.full = ((HasPlus.plus X Y)).full := by simp [box_eq]

theorem box_inf_full_left (U V : C.Cut) :
    X.box Y (U ⊓ X.full) V = X.box Y U V := by
  erw [box, box, map_inf_src (X.inl Y)]

theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inl_box (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_inl, snd_inl,
    comap_id, comap_zero_arr, inf_eq_left.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inlP : (X.inl Y).Mono := mono_of_left_inv (fst_inl ..)

@[simp] theorem epi_fstP : (X.fst Y).Epi := epi_of_right_inv (fst_inl ..)

@[simp] theorem ker_inl : (X.inl Y).ker = ⊥ := mono_inlP X Y

@[simp] theorem im_fst : (X.fst Y).im = X.full := epi_fstP X Y

theorem box_inf_full_right (U V : C.Cut) :
    X.box Y U (V ⊓ Y.full) = X.box Y U V := by
  erw [box, box, map_inf_src (X.inr Y)]

theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inr_box (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, snd_inr, fst_inr,
    comap_id, comap_zero_arr, inf_eq_right.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inrP : (X.inr Y).Mono := mono_of_left_inv (snd_inr ..)

@[simp] theorem epi_sndP : (X.snd Y).Epi := epi_of_right_inv (snd_inr ..)

@[simp] theorem ker_inr : (X.inr Y).ker = ⊥ := mono_inrP X Y

@[simp] theorem im_snd : (X.snd Y).im = Y.full := epi_sndP X Y

theorem shortExact_inl_sndP : ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (im_inl ..).trans (ker_snd ..).symm
  mono := mono_inlP ..
  epi := epi_sndP ..

theorem shortExact_inr_fstP : ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (im_inr ..).trans (ker_fst ..).symm
  mono := mono_inrP ..
  epi := epi_fstP ..
variable {X Y}

theorem le_box_iff {W : C.Cut} (hw : W ≤ ((HasPlus.plus X Y)).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq, le_inf_iff, map_le_iff_le_comap, map_le_iff_le_comap] <;> exact hw

theorem box_le_iff {W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ W ↔ U ≤ (X.inl Y).comap W ∧ V ≤ (X.inr Y).comap W := by
  rw [box, sup_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
  · exact hv
  · exact hu

theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]
end Ob
namespace Arr

theorem comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y) (h : f.src = g.src)
    (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_comp_pairP, snd_comp_pair]
  all_goals first | assumption | rfl

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [box, map_sup, ← map_comp, ← map_comp, copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  rw [im, src_copairP, ← box_full_fullP, map_copair_box rfl rfl h]
  rfl

theorem map_plus_boxP (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    ((HasPlus.plus f g)).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [box, map_sup, ← map_comp, ← map_comp, plus_inlP hf hg, plus_inrP hf hg,
    map_comp, map_comp, box]

theorem comap_plus_boxP (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    ((HasPlus.plus f g)).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_plusP, snd_plusP,
    comap_comp, comap_comp, box_eq] <;> rfl

theorem On.map_plus_boxP {W : C.Ob} (hf : (Arr.On f X Z)) (hg : (Arr.On g Y W)) (U V : C.Cut) :
    ((HasPlus.plus f g)).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [Arr.map_plus_boxP hf.src hg.src, hf.tgt, hg.tgt]

theorem On.comap_plus_boxP {W : C.Ob} (hf : (Arr.On f X Z)) (hg : (Arr.On g Y W)) (U V : C.Cut) :
    ((HasPlus.plus f g)).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [Arr.comap_plus_boxP hf.tgt hg.tgt, hf.src, hg.src]

theorem im_plusP (f g : C.Arr) : ((HasPlus.plus f g)).im = f.tgt.box g.tgt f.im g.im := by
  rw [im, src_plusP, ← box_full_fullP, map_plus_boxP rfl rfl]
  rfl

theorem ker_plusP (f g : C.Arr) : ((HasPlus.plus f g)).ker = f.src.box g.src f.ker g.ker := by
  rw [ker, ← box_bot_botP f.tgt g.tgt, comap_plus_boxP rfl rfl]
  rfl

@[simp] theorem mono_plus : ((HasPlus.plus f g)).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Mono, ker_plusP, ← box_bot_botP f.src g.src,
    box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] theorem epi_plus : ((HasPlus.plus f g)).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Epi, im_plusP, tgt_plusP, ← box_full_fullP,
    box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

@[simp] theorem iso_plus : ((HasPlus.plus f g)).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : ((HasPlus.plus f g)).Mono := mono_plus.mpr ⟨hf, hg⟩

theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : ((HasPlus.plus f g)).Epi := epi_plus.mpr ⟨hf, hg⟩

theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : ((HasPlus.plus f g)).Iso := iso_plus.mpr ⟨hf, hg⟩

theorem Epi.copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inl g.src) (by simpa)

theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inr g.src) (by rwa [copair_inr rfl rfl h])
end Arr

theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact ((HasPlus.plus f g)) ((HasPlus.plus a b)) where
  mid := by rw [tgt_plusP, src_plusP, p.mid, q.mid]
  eq := by rw [im_plusP, ker_plusP, p.eq, q.eq, p.mid, q.mid]

theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact ((HasPlus.plus f g)) ((HasPlus.plus a b)) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩
namespace Arr

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← im_comp, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← im_comp, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · simpa using m.comp (mono_inlP f.src g.src) rfl
    · simpa only [copair_inr rfl rfl h] using m.comp (mono_inrP f.src g.src) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf, disjoint_iff.mp (disjoint_im_inl_inr ..), Arr.map_bot]
  · rintro ⟨mf, mg, hd⟩
    apply mono_iff.mpr
    intro z hz he
    rw [src_copairP] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    rw [copair_zip rfl rfl h] at he
    have hxy : f x ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im x, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem _ (g.apply_mem_im y)
    rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
    rw [hxy, zero_add] at he
    rw [mono_iff.mp mf hx hxy, mono_iff.mp mg hy he, zip_zero_zero]

theorem epi_pair (h : f.src = g.src) :
    (f.pair g).Epi ↔ f.Epi ∧ g.Epi ∧ f.ker ⊔ g.ker = f.src.full := by
  constructor
  · intro e
    have hl : f.ker = (f.pair g).comap (f.tgt.fst g.tgt).ker := by
      rw [← ker_comp, fst_comp_pairP] <;> rfl
    have hr : g.ker = (f.pair g).comap (f.tgt.snd g.tgt).ker := by
      rw [← ker_comp, snd_comp_pair rfl rfl h]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa using (epi_fstP f.tgt g.tgt).comp e rfl
    · simpa only [snd_comp_pair rfl rfl h] using (epi_sndP f.tgt g.tgt).comp e rfl
    · rw [hl, hr, ← e.comap_sup, ker_fst, ker_snd, ← box_sup, bot_sup_eq, sup_bot_eq,
        box_full_fullP, comap_full, src_pair]
      rfl
  · rintro ⟨ef, eg, he⟩
    apply epi_iff.mpr
    intro z hz
    rw [tgt_pairP] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    obtain ⟨s, hs, rfl⟩ := ef.surj hx
    obtain ⟨t, ht, rfl⟩ := eg.surj hy
    have : s - t ∈ f.ker ⊔ g.ker := he.symm ▸ Cut.sub_mem _ hs (h.symm ▸ ht)
    obtain ⟨u, hu, v, hv, hst⟩ := Cut.mem_sup.mp this
    obtain ⟨hu, hfu⟩ := mem_ker.mp hu
    obtain ⟨_, hgv⟩ := mem_ker.mp hv
    have heq : s - u = v + t := by
      rw [sub_eq_iff_eq_add, add_comm _ u, ← add_assoc, hst, sub_add_cancel]
    refine ⟨s-u, Cut.sub_mem _ hs hu, ?_⟩
    rw [pair_apply h, map_sub, hfu, sub_zero, heq, map_add, hgv, zero_add]

theorem map_graph_le_iff (ha : (Arr.On a f.src g.src)) (hb : (Arr.On b f.tgt g.tgt)) :
    ((HasPlus.plus a b)).map f.graph ≤ g.graph ↔ (Arr.comp b f) = (Arr.comp g a) := by
  constructor
  · intro h
    refine Arr.ext ha.src.symm hb.tgt fun x => ?_
    have hxy := h (mem_map_of_mem ((HasPlus.plus a b)) (f.mem_graph_apply x))
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _)] at hxy
    exact hxy.symm
  · intro h
    rw [map_le_iff]
    intro z hz
    obtain ⟨x, _, y, hy, rfl⟩ := exists_zip (f.graph_le_full hz)
    rw [zip_mem_graph hy] at hz
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _), ← hz]
    exact congr_apply h.symm x

theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map (f.graph ⊓ (f.src.fst f.tgt).comap U) := by
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pairP, comap_id,
    map_inf_src] <;> rfl

theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pairP, map_id,
    inf_eq_left.mpr (comap_le_full ..)] <;> rfl

theorem im_via_graph (f : C.Arr) : f.im = (f.src.snd f.tgt).map f.graph := by
  rw [graph, ← im_comp, snd_comp_pair] <;> rfl

theorem ker_via_graph (f : C.Arr) : f.ker = (f.src.inl f.tgt).comap f.graph := by
  refine Cut.ext fun x => ?_
  rw [mem_ker, mem_comap, src_inl, ← zip_zero_right, zip_mem_graph (Cut.zero_mem _)]

theorem graph_eq_ker (f : C.Arr) : f.graph = (f.copair (-f.tgt.id)).ker := by
  refine Cut.ext fun z => ?_
  rw [mem_graph, mem_ker, copair_apply]
  · simp [← sub_eq_add_neg, sub_eq_zero] <;> exact fun _ => Iff.rfl
  · rfl
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Sub.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
@[simp] alias src_intoPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_into
@[simp] alias tgt_intoPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_into
@[simp] alias src_outOfPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_outOf
@[simp] alias tgt_outOfPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_outOf
@[simp] alias src_invPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_inv
@[simp] alias tgt_invPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_inv
@[simp] alias src_subMapPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_subMap
@[simp] alias tgt_subMapPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_subMap
@[simp] alias src_quotMapPort := Conjectures.Bsd.SeedC03.Sheet.Arr.src_quotMap
@[simp] alias tgt_quotMapPort := Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_quotMap
end Arr
namespace Ob
open Arr Cut
section Reg
variable [C.Reg]
@[simp] alias src_inclPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_incl
@[simp] alias tgt_inclPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_incl
@[simp] alias mono_inclPort := Conjectures.Bsd.SeedC03.Sheet.Ob.mono_incl
@[simp] alias incl_infPort := Conjectures.Bsd.SeedC03.Sheet.Ob.incl_inf
@[simp] alias sub_infPort := Conjectures.Bsd.SeedC03.Sheet.Ob.sub_inf
@[simp] alias iso_incl_fullPort := Conjectures.Bsd.SeedC03.Sheet.Ob.iso_incl_full
end Reg
section Coker
variable [C.Coker]
@[simp] alias src_projPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_proj
@[simp] alias tgt_projPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_proj
@[simp] alias epi_projPort := Conjectures.Bsd.SeedC03.Sheet.Ob.epi_proj
@[simp] alias proj_infPort := Conjectures.Bsd.SeedC03.Sheet.Ob.proj_inf
@[simp] alias quot_infPort := Conjectures.Bsd.SeedC03.Sheet.Ob.quot_inf

theorem proj_eq_zeroP (hx : x ∈ X.full) :
    X.proj U x = 0 ↔ x ∈ U := by
  have h := (mem_ker (f := X.proj U) (x := x))
  rw [ker_proj_inf, src_proj, mem_inf, and_iff_left hx, and_iff_right hx] at h
  exact h.symm

theorem proj_apply_eq_zeroP (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  rw [← Arr.apply_id (f := X.proj U) (src_proj ..)]
  exact (proj_eq_zeroP (X.id_mem x)).mpr (id_mem_of_mem X hx)

@[simp] theorem map_proj_selfP (X : C.Ob) (U : C.Cut) : (X.proj U).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ hx => mem_bot.mpr (proj_apply_eq_zeroP _ hx))
@[simp] alias iso_proj_botPort := Conjectures.Bsd.SeedC03.Sheet.Ob.iso_proj_bot
end Coker
section
variable [C.Ab]
@[simp] alias proj_comp_inclPort := Conjectures.Bsd.SeedC03.Sheet.Ob.proj_comp_incl
@[simp] alias src_clsPort := Conjectures.Bsd.SeedC03.Sheet.Ob.src_cls
@[simp] alias tgt_clsPort := Conjectures.Bsd.SeedC03.Sheet.Ob.tgt_cls
@[simp] alias epi_clsPort := Conjectures.Bsd.SeedC03.Sheet.Ob.epi_cls
end
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Length.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Charge
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}
namespace Charge
variable (q : C.Charge)
open Arr
@[simp] alias obj_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Charge.obj_zero
@[simp] alias arr_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Charge.arr_zero
@[simp] alias arr_idPort := Conjectures.Bsd.SeedC03.Sheet.Charge.arr_id

@[simp] theorem obj_plusP (X Y : C.Ob) : q.obj ((HasPlus.plus X Y)) = q.obj X + q.obj Y :=
  q.shortExact (X.shortExact_inl_sndP Y)

@[simp] theorem arr_plusP (f g : C.Arr) : q.arr ((HasPlus.plus f g)) = q.arr f + q.arr g := by
  rw [arr, im_plusP, q.box _ _ _ _ f.im_le_full g.im_le_full, q.im, q.im]
@[simp] alias graphPort := Conjectures.Bsd.SeedC03.Sheet.Charge.graph
end Charge
variable [C.Length]
@[simp] alias Ob.rk_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.rk_zero
@[simp] alias Ob.len_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Ob.len_zero
@[simp] alias Ob.len_idPort := Conjectures.Bsd.SeedC03.Sheet.Ob.len_id

@[simp] theorem Ob.rk_plusP (X Y : C.Ob) : Ob.rk ((HasPlus.plus X Y)) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plusP X Y

@[simp] theorem Arr.len_plusP (f g : C.Arr) : len ((HasPlus.plus f g)) = len f + len g :=
  (Length.charge C).arr_plusP f g
@[simp] alias Arr.len_graphPort := Conjectures.Bsd.SeedC03.Sheet.Arr.len_graph
namespace Arr
end Arr
variable [C.Ranked]
namespace Arr
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.Algebra.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

theorem Fits.of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    Fits U (fun i => (f i).src) :=
  ht.of_le (h.mono fun _ => Arr.Mono.rk_le)

theorem Fits.of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    Fits U (fun i => (f i).tgt) :=
  hs.of_le (h.mono fun _ => Arr.Epi.rk_le)

theorem Fits.plus (hx : Fits U X) (hy : Fits U Y) :
    Fits U (fun i => (HasPlus.plus (X i) (Y i))) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x+y, (hx.and hy).mono fun i h => ?_⟩
  rw [Ob.rk_plusP]
  exact add_le_add h.1 h.2

theorem Fits.fst (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨hx.plus hy, hx⟩

theorem Fits.snd (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨hx.plus hy, hy⟩

theorem Fits.inl (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, hx.plus hy⟩

theorem Fits.inr (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, hx.plus hy⟩

theorem FitsArr.plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (HasPlus.plus (f i) (g i))) :=
  ⟨hf.src.plus hg.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) :=
  ⟨hf.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) :=
  ⟨hf.src.plus hg.src, hf.tgt⟩

theorem FitsArr.graph (hf : FitsArr U f) :
    FitsCut U (fun i => (f i).graph) :=
  (hf.src.id.pair hf).im

theorem Fits.box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  ((hx.inl hy).map (A := A)).sup ((hx.inr hy).map (A := B))

theorem FitsArr.inv (hf : FitsArr U f) :
    FitsArr U (fun i => (f i).inv) :=
  .of_on hf.tgt hf.src (.of_forall fun _ => ⟨Arr.src_inv _, Arr.tgt_inv _⟩)

theorem Fits.incl [∀ i, (C i).Reg] (hx : Fits U X) :
    FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) := by simpa only [Ob.tgt_incl]
  exact ⟨ht.of_mono (.of_forall fun _ => Ob.mono_incl ..), ht⟩

theorem Fits.sub [∀ i, (C i).Reg] (hx : Fits U X) :
    Fits U (fun i => (X i).sub (A i)) :=
  (hx.incl (A := A)).src

theorem Fits.proj [∀ i, (C i).Coker] (hx : Fits U X) :
    FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) := by simpa only [Ob.src_proj]
  exact ⟨hs, hs.of_epi (.of_forall fun _ => Ob.epi_proj ..)⟩

theorem Fits.quot [∀ i, (C i).Coker] (hx : Fits U X) :
    Fits U (fun i => (X i).quot (A i)) :=
  (hx.proj (A := A)).tgt
variable [Small.{1} ι] [UPTheory]

omit [UPTheory] in
private theorem zero_aux {D : Sheet} {x y : D.Ob} {g : D.Arr}
    (hg : (Arr.On g x y)) (h : g + g = g) : g = x.zero y := by
  apply Arr.ext hg.src hg.tgt
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply (.refl _)] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem arr_zero (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).zero (Y i)) = (ob U X).zero (ob U Y) := by
  refine zero_aux (arr_on (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add (hx.zero hy) (hx.zero hy)]
  exact arr_congr (.of_forall fun _ => Arr.add_zero_arr ..)

omit [UPTheory] in
private theorem neg_aux {D : Sheet} {a b : D.Arr}
    (hp : a.Par b) (h : a + b = a.src.zero a.tgt) :
    b = -a := by
  refine Arr.ext hp.src.symm hp.tgt.symm ?_
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply hp] at e
  exact add_left_cancel (e.trans (add_neg_cancel _).symm)

theorem arr_neg (hf : FitsArr U f) :
    arr U (fun i => -f i) = -arr U f := by
  refine neg_aux (arr_par (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add hf hf.neg, src_arr, tgt_arr, ← arr_zero hf.src hf.tgt]
  exact arr_congr (.of_forall fun _ => Arr.add_neg_arr _)

theorem arr_sub (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i - g i) = arr U f - arr U g :=
  (arr_add hf hg.neg).trans (by rw [arr_neg hg]; rfl)

theorem arr_inl (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inl (Y i)) = (ob U X).inl (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inl, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inl hy), ← arr_id hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inl ..)
  · rw [Ob.snd_inl, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inl hy), ← arr_zero hx hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inl ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_inr (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inr (Y i)) = (ob U X).inr (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inr, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inr hy), ← arr_zero hy hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inr ..)
  · rw [Ob.snd_inr, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inr hy), ← arr_id hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inr ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_pair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).pair (g i)) = (arr U f).pair (arr U g) := by
  unfold Arr.pair
  have hl := hf.tgt.inl hg.tgt
  have hr := hf.tgt.inr hg.tgt
  rw [arr_add (hl.comp hf) (hr.comp hg), arr_comp hl hf, arr_comp hr hg,
    arr_inl hf.tgt hg.tgt, arr_inr hf.tgt hg.tgt, tgt_arr, tgt_arr]

theorem arr_copair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).copair (g i)) = (arr U f).copair (arr U g) := by
  unfold Arr.copair
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_add (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem arr_plusP (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (HasPlus.plus (f i) (g i))) = (HasPlus.plus (arr U f) (arr U g)) := by
  simp only [Arr.plus_eq_pair]
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_pair (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem cut_graph (hf : FitsArr U f) :
    cut U (fun i => (f i).graph) = (arr U f).graph := by
  unfold Arr.graph
  rw [cut_im (hf.src.id.pair hf), arr_pair hf.src.id hf, arr_id hf.src, src_arr]

theorem cut_box (hx : Fits U X) (hy : Fits U Y) (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U (fun i => (X i).box (Y i) (A i) (B i)) =
    (ob U X).box (ob U Y) (cut U A) (cut U B) := by
  unfold Ob.box
  have hl := hx.inl hy
  have hr := hx.inr hy
  rw [cut_sup (hl.map (A := A)) (hr.map (A := B)), cut_map hl ha, cut_map hr hb,
    arr_inl hx hy, arr_inr hx hy]
section Reg
variable [∀ i, (C i).Reg]

theorem im_arr_incl (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).incl (A i))).im = cut U A := by
  rw [← cut_im hx.incl]
  exact cut_congr (h.mono fun _ => Ob.im_incl)

theorem exists_incl (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.tgt = x ∧ f.Mono ∧ f.im = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_tgt (.of_forall fun _ => Ob.tgt_incl ..),
    arr_mono hx.incl (.of_forall fun _ => Ob.mono_incl ..),
    im_arr_incl hx (.of_forall h)⟩

instance : (UP U C).Reg where
  incl x a h := (exists_incl x a h).choose
  incl_tgt x a h := (exists_incl x a h).choose_spec.1
  incl_mono x a h := (exists_incl x a h).choose_spec.2.1
  incl_im x a h := (exists_incl x a h).choose_spec.2.2
end Reg
section Coker
variable [∀ i, (C i).Coker]

theorem ker_arr_proj (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).proj (A i))).ker = cut U A := by
  rw [← cut_ker hx.proj]
  exact cut_congr (h.mono fun _ => Ob.ker_proj)

theorem exists_proj (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.src = x ∧ f.Epi ∧ f.ker = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_src (.of_forall fun _ => Ob.src_proj ..),
    arr_epi hx.proj (.of_forall fun _ => Ob.epi_proj ..),
    ker_arr_proj hx (.of_forall h)⟩

instance : (UP U C).Coker where
  proj x a h := (exists_proj x a h).choose
  proj_src x a h := (exists_proj x a h).choose_spec.1
  proj_epi x a h := (exists_proj x a h).choose_spec.2.1
  proj_ker x a h := (exists_proj x a h).choose_spec.2.2
end Coker

instance [∀ i, (C i).Ab] : (UP U C).Ab where
  toReg := inferInstance
  toCoker := inferInstance
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.PreFun.lean
section
section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} (U : Ultrafilter ι)
variable (C : ι → Sheet) [∀ i, (C i).Length] (D : Sheet)

structure PreFun where
  ob : (∀ i, (C i).Ob) → D.Ob
  arr : (∀ i, (C i).Arr) → D.Arr
  ob_congr {X Y} : Fits U X → (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y
  arr_congr {f g} : FitsArr U f → (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g
  arr_on {f} : FitsArr U f →
    (Arr.On (arr f) (ob (fun i => (f i).src)) (ob (fun i => (f i).tgt)))
  arr_id {X} : Fits U X → arr (fun i => (X i).id) = (ob X).id
  arr_add {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), (f i).Par (g i)) →
    arr (fun i => f i + g i) = arr f + arr g
  arr_comp {g f} : FitsArr U g → FitsArr U f →
    (∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) →
    arr (fun i => (Arr.comp (g i) (f i))) = (Arr.comp (arr g) (arr f))
variable {C D}

structure Denom (f : ∀ i, (C i).Arr) : Prop where
  fits : FitsArr U f
  ker : Tendsto (fun i => len (f i).ker) U (𝓝 0)
  coker : Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0)
namespace PreFun
variable {U} (p : PreFun U C D)

class Inverts : Prop where
  iso {f} : Denom U f → (p.arr f).Iso

class MidExact : Prop where
  mid {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), Exact (f i) (g i)) → Exact (p.arr f) (p.arr g)

class Short : Prop where
  short {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) → ShortExact (p.arr f) (p.arr g)

class LengthPreserving [D.Length] : Prop where
  tendsto_rk {X} : Fits U X → Tendsto (fun i => (X i).rk) U (𝓝 (p.ob X).rk)
variable [∀ i, (C i).Tensor] [D.Tensor]

class Sym where
  unit : D.Arr
  split : (∀ i, (C i).Ob) → (∀ i, (C i).Ob) → D.Arr
  unit_on : (Arr.On unit (p.ob (fun _ => 1)) 1)
  split_on {X Y} : Fits U X → Fits U Y →
    (Arr.On (split X Y) (p.ob (fun i => X i * Y i)) (p.ob X * p.ob Y))
  unit_iso : unit.Iso
  split_iso {X Y} : Fits U X → Fits U Y → (split X Y).Iso
  split_one_mul {X} : Fits U X →
    (Arr.comp (unit * (p.ob X).id) (split (fun _ => 1) X)) = (p.ob X).id
  split_mul_one {X} : Fits U X →
    (Arr.comp ((p.ob X).id * unit) (split X (fun _ => 1))) = (p.ob X).id
  split_assoc {X Y Z} : Fits U X → Fits U Y → Fits U Z →
    (Arr.comp (split X Y * (p.ob Z).id) (split (fun i => X i * Y i) Z)) =
      (Arr.comp ((p.ob X).id * split Y Z) (split X (fun i => Y i * Z i)))
  natural {f g} : FitsArr U f → FitsArr U g →
    (Arr.comp (p.arr f * p.arr g) (split (fun i => (f i).src) (fun i => (g i).src))) =
      (Arr.comp (split (fun i => (f i).tgt) (fun i => (g i).tgt)) (p.arr (fun i => f i * g i)))
  swap {X Y} : Fits U X → Fits U Y →
    (Arr.comp ((p.ob X).swap (p.ob Y)) (split X Y)) =
      (Arr.comp (split Y X) (p.arr (fun i => (X i).swap (Y i))))

def unit [p.Sym] : D.Arr := Sym.unit (p := p)

def split [p.Sym] (X Y : ∀ i, (C i).Ob) : D.Arr := Sym.split (p := p) X Y
end PreFun
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end

-- Cat.Factor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
open Cut Ob
section
variable {i : C.Arr}

theorem comp_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (Arr.comp i (f.into i)) = f := by
  apply pick_spec (P := fun g => (Arr.comp i g) = f)
  let R := (f.copair (-i)).ker
  have mem {x y} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    simp [R,mem_ker,t, ← sub_eq_add_neg,sub_eq_zero]
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y,hy,e⟩ := mem_im.mp (h (f.apply_mem_im x))
    exact ⟨y,⟨hy,mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g,hg,he⟩ := f.src.exists_arr i.src (U := R)
    (by simpa [R] using ker_le_full (f.copair (-i))) (fun x _ => total x)
  have eq : (Arr.comp i g) = f := by
    refine ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g,⟨hg,eq⟩,fun _ h => m.cancel h.1.tgt hg.tgt (h.2.trans eq.symm)⟩

theorem apply_into_apply (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) (x : C.El) :
    i (f.into i x) = f x := congr_apply (comp_into m t h) x

theorem into_eq (m : i.Mono) (mid : g.tgt = i.src) (e : (Arr.comp i g) = f) : f.into i = g := by
  subst f
  exact m.cancel (tgt_into ..) mid (comp_into m rfl (im_comp_le_im ..))

theorem exists_comp_eq_iff (m : i.Mono) (t : f.tgt = i.tgt) :
    (∃ g, ((Arr.On g f.src i.src)) ∧ (Arr.comp i g) = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact im_comp_le_im ..
  · intro h; exact ⟨_,by simp,comp_into m t h⟩
end
section
variable {p : C.Arr}

theorem outOf_comp (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (Arr.comp (f.outOf p) p) = f := by
  apply pick_spec (P := fun g => (Arr.comp g p) = f)
  let R := (p.pair f).im
  have mem (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ R := by
    simpa only [pair_apply s.symm] using (p.pair f).apply_mem_im x
  have total (y : C.El) (hy : y ∈ p.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ R := by
    obtain ⟨x,hx,rfl⟩ := e.surj hy
    refine ⟨f x, ⟨f.apply_mem x,mem x⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨x',hx',eq⟩ := mem_im.mp hz'
    rw [pair_apply s.symm, zip_eq_iff (p.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ p.ker :=
      mem_ker.mpr ⟨Cut.sub_mem _ hx' hx, by rw [map_sub,eq.1,sub_self]⟩
    simpa only [map_sub,eq.2,sub_eq_zero] using (mem_ker.mp (h hk)).2
  obtain ⟨g,hg,he⟩ := p.tgt.exists_arr f.tgt (U := R)
    (im_le_full (p.pair f)) total
  have eq : (Arr.comp g p) = f :=
    ext s.symm hg.tgt fun x =>
      (hg.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨g,⟨hg,eq⟩,fun _ h => e.cancel h.1.src.symm hg.src.symm (h.2.trans eq.symm)⟩

theorem outOf_apply_apply (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) (x : C.El) :
    f.outOf p (p x) = f x := congr_apply (outOf_comp e s h) x

theorem outOf_eq (e : p.Epi) (mid : p.tgt = g.src) (he : (Arr.comp g p) = f) : f.outOf p = g := by
  subst f
  exact e.cancel (src_outOf ..).symm mid (outOf_comp e rfl (ker_le_ker_comp ..))

theorem exists_eq_comp_iff (e : p.Epi) (s : f.src = p.src) :
    (∃ g, ((Arr.On g p.tgt f.tgt)) ∧ (Arr.comp g p) = f) ↔ p.ker ≤ f.ker := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact ker_le_ker_comp ..
  · intro h; exact ⟨_,by simp,outOf_comp e s h⟩
end

theorem Iso.comp_inv (i : f.Iso) : (Arr.comp f f.inv) = f.tgt.id :=
  comp_into i.mono rfl (by rw [i.epi.im,im_id])

theorem Iso.inv_comp (i : f.Iso) : (Arr.comp f.inv f) = f.src.id := by
  apply i.mono.cancel (by simp) (by simp)
  rw [← comp_assoc,i.comp_inv]
  simp

theorem Iso.inv (i : f.Iso) : f.inv.Iso := by
  refine ⟨mono_of_left_inv (g := f) ?_, epi_of_right_inv (g := f) ?_⟩
  · rw [i.comp_inv,src_inv]
  · rw [i.inv_comp,tgt_inv]

theorem Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : (Arr.comp f g) = f.tgt.id) : f.inv = g := into_eq i.mono mid e

theorem Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : (Arr.comp g f) = f.src.id) : f.inv = g :=
  i.epi.cancel (by simp) mid (i.inv_comp.trans e.symm)

theorem Iso.inv_inv (i : f.Iso) : f.inv.inv = f :=
  i.inv.inv_eq_of_right (by simp) (by rw [i.inv_comp,tgt_inv])

theorem Iso.inv_comp_apply (i : f.Iso) (x : C.El) : f.inv (f x) = f.src.id x :=
  congr_apply i.inv_comp x

theorem Iso.comp_inv_apply (i : f.Iso) (y : C.El) : f (f.inv y) = f.tgt.id y :=
  congr_apply i.comp_inv y

theorem Iso.inv_apply_apply (i : f.Iso) (hx : x ∈ f.src.full) : f.inv (f x) = x :=
  (i.inv_comp_apply x).trans (Ob.id_apply hx)

theorem Iso.apply_inv_apply (i : f.Iso) (hy : y ∈ f.tgt.full) : f (f.inv y) = y :=
  (i.comp_inv_apply y).trans (Ob.id_apply hy)

theorem inv_comp_eq (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    ((Arr.comp g f)).inv = (Arr.comp f.inv g.inv) := by
  apply (ig.comp i mid).inv_eq_of_right (by simp)
  rw [comp_assoc,← comp_assoc f,i.comp_inv,mid,id_comp (tgt_inv _),ig.comp_inv]
  rfl

theorem Iso.map_inv (i : f.Iso) (V : C.Cut) : f.inv.map V = f.comap V := by
  have hu : f.inv.map V ≤ f.src.full := by rw [← tgt_inv f]; exact map_le_full ..
  apply (i.mono.map_inj hu (comap_le_full ..)).mp
  rw [← map_comp,i.comp_inv,map_id,map_comap,i.epi.im,inf_comm]

theorem Iso.comap_inv (i : f.Iso) (U : C.Cut) : f.inv.comap U = f.map U := by
  rw [← i.inv.map_inv,i.inv_inv]
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.SubMap.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}
namespace Arr
open Ob

theorem comp_map_le (hf : f.map U ≤ V) (hg : g.map V ≤ W) : ((Arr.comp g f)).map U ≤ W := by
  rw [map_comp]; exact (g.map_mono hf).trans hg
section
variable [C.Reg]

theorem im_comp_incl (s : f.src = X) (U : C.Cut) : ((Arr.comp f (X.incl U))).im = f.map U := by
  rw [im_comp,im_incl_inf,← s,map_inf_src]

theorem incl_subMap (h : f.map U ≤ V) :
    (Arr.comp (f.tgt.incl V) (f.subMap U V)) = (Arr.comp f (f.src.incl U)) :=
  comp_into (mono_incl ..) (by simp)
    (by rw [im_comp_incl rfl,le_im_incl_iff]; exact ⟨h,map_le_full ..⟩)

theorem On.subMap (hf : (Arr.On f X Y)) (U V : C.Cut) :
    (Arr.On (f.subMap U V) (X.sub U) (Y.sub V)) := by simp [hf.src,hf.tgt]

theorem On.incl_subMap (hf : (Arr.On f X Y)) (h : f.map U ≤ V) :
    (Arr.comp (Y.incl V) (f.subMap U V)) = (Arr.comp f (X.incl U)) := by
  rw [← hf.src,← hf.tgt]
  exact Arr.incl_subMap h

theorem incl_subMap_apply (h : f.map U ≤ V) (x : C.El) :
    f.tgt.incl V (f.subMap U V x) = f (f.src.incl U x) :=
  congr_apply (incl_subMap h) x

theorem subMap_eq (t : g.tgt = f.tgt.sub V)
    (sq : (Arr.comp (f.tgt.incl V) g) = (Arr.comp f (f.src.incl U))) :
    f.subMap U V = g :=
  into_eq (mono_incl ..) t sq

theorem map_le_of_incl_square
    (sq : (Arr.comp (Y.incl V) g) = (Arr.comp f (f.src.incl U))) : f.map U ≤ V := by
  rw [← im_comp_incl rfl, ← sq]
  exact (im_comp_le_im ..).trans ((im_incl_inf ..).le.trans inf_le_left)

theorem subMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    ((Arr.comp g f)).subMap U W = (Arr.comp (g.subMap V W) (f.subMap U V)) := by
  apply subMap_eq (by simp)
  rw [tgt_comp,src_comp,← comp_assoc,incl_subMap hg,
      comp_assoc,← mid,incl_subMap hf,comp_assoc]

@[simp] theorem subMap_id (X : C.Ob) (U : C.Cut) : X.id.subMap U U = (X.sub U).id := by
  apply subMap_eq (by simp); simp

theorem ker_subMap (h : f.map U ≤ V) :
    (f.subMap U V).ker = (f.src.incl U).comap f.ker := by
  rw [← (mono_incl f.tgt V).ker_comp (by simp),incl_subMap h,ker_comp (by simp)]

theorem im_subMap (h : f.map U ≤ V) :
    (f.subMap U V).im = (f.tgt.incl V).comap (f.map U) := by
  rw [← im_comp_incl rfl,← incl_subMap h,im_comp]
  apply Eq.symm
  apply (mono_incl ..).comap_map
  simpa using im_le_full (f.subMap U V)

theorem Mono.subMap (m : f.Mono) (h : f.map U ≤ V) : (f.subMap U V).Mono := by
  unfold Mono
  rw [ker_subMap h, m.ker, comap_bot, (mono_incl ..).ker]

theorem epi_subMap (h : f.map U = V) : (f.subMap U V).Epi := by
  unfold Epi; rw [im_subMap h.le]
  have he : f.map U = (f.tgt.incl V).im :=
    h.trans (im_incl (h.ge.trans (map_le_full ..))).symm
  rw [he,comap_im,src_incl,tgt_subMap]

theorem Iso.subMap (i : f.Iso) (h : f.map U = V) : (f.subMap U V).Iso :=
  ⟨i.mono.subMap h.le, epi_subMap h⟩
end
section
variable [C.Coker]

theorem ker_proj_comp (t : f.tgt = Y) (V : C.Cut) :
    ((Arr.comp (Y.proj V) f)).ker = f.comap V := by
  rw [ker_comp (by simp [t]),ker_proj_inf, ← t, comap_inf_tgt]

theorem quotMap_proj (h : f.map U ≤ V) :
    (Arr.comp (f.quotMap U V) (f.src.proj U)) = (Arr.comp (f.tgt.proj V) f) :=
  outOf_comp (epi_proj ..) (by simp)
    (by rw [ker_proj_comp rfl,ker_proj_inf]; exact map_le_iff_inf_le_comap.mp h)

theorem On.quotMap (hf : (Arr.On f X Y)) (U V : C.Cut) :
    (Arr.On (f.quotMap U V) (X.quot U) (Y.quot V)) := by simp [hf.src,hf.tgt]

theorem On.quotMap_proj (hf : (Arr.On f X Y)) (h : f.map U ≤ V) :
    (Arr.comp (f.quotMap U V) (X.proj U)) = (Arr.comp (Y.proj V) f) := by
  rw [← hf.src,← hf.tgt]; exact Arr.quotMap_proj h

theorem quotMap_proj_apply (h : f.map U ≤ V) (x : C.El) :
    f.quotMap U V (f.src.proj U x) = f.tgt.proj V (f x) :=
  congr_apply (quotMap_proj h) x

theorem quotMap_eq (s : g.src = f.src.quot U)
    (sq : (Arr.comp g (f.src.proj U)) = (Arr.comp (f.tgt.proj V) f)) :
    f.quotMap U V = g :=
  outOf_eq (epi_proj ..) s.symm sq

theorem map_le_of_proj_square
    (sq : (Arr.comp g (f.src.proj U)) = (Arr.comp (f.tgt.proj V) f)) : f.map U ≤ V := by
  rw [map_le_iff_inf_le_comap, ← ker_proj_comp rfl, ← sq, ← ker_proj_inf]
  exact ker_le_ker_comp ..

theorem quotMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    ((Arr.comp g f)).quotMap U W = (Arr.comp (g.quotMap V W) (f.quotMap U V)) := by
  apply quotMap_eq (by simp)
  rw [tgt_comp,src_comp, comp_assoc,quotMap_proj hf,mid,
      ← comp_assoc,quotMap_proj hg,comp_assoc]

@[simp] theorem quotMap_id (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by
  apply quotMap_eq (by simp); simp

theorem im_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).im = (f.tgt.proj V).map f.im := by
  rw [← (epi_proj f.src U).im_comp (by simp),quotMap_proj h,im_comp]

theorem ker_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
  rw [← ker_proj_comp rfl,← quotMap_proj h,ker_comp (by simp)]
  apply Eq.symm
  apply (epi_proj ..).map_comap
  simpa using ker_le_full (f.quotMap U V)

theorem Epi.quotMap (e : f.Epi) (h : f.map U ≤ V) : (f.quotMap U V).Epi := by
  apply Epi.of_comp (f := f.src.proj U)
  rw [quotMap_proj h]
  exact (epi_proj ..).comp e (by simp)

theorem mono_quotMap (h : f.comap V = U) : (f.quotMap U V).Mono := by
  unfold Mono
  rw [ker_quotMap, h, map_proj_selfP]
  rw [map_le_iff_inf_le_comap, h]; exact inf_le_left

theorem Iso.quotMap_of_comap (i : f.Iso) (h : f.comap V = U) :
    (f.quotMap U V).Iso := by
  refine ⟨mono_quotMap h, i.epi.quotMap ?_⟩
  rw [map_le_iff_inf_le_comap,h]; exact inf_le_left

theorem Iso.quotMap (i : f.Iso) (hu : U ≤ f.src.full) (h : f.map U = V) :
    (f.quotMap U V).Iso :=
  i.quotMap_of_comap (by rw [← h, i.mono.comap_map hu])
end
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Wt.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
namespace Arr

theorem src_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).src = X := (pick_on ..).src

theorem tgt_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).tgt = Y := (pick_on ..).tgt
end Arr
namespace Ob
end Ob
namespace Cut

theorem wt_bot_le (U : C.Cut) : (⊥ : C.Cut) ≤ U := bot_le

theorem wt_mem {U V : C.Cut} {x : C.El} (hx : x ∈ U) (h : U ≤ V) :
    x ∈ V := h hx
end Cut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
