import Conjectures.Bsd.PortNeutralUnitary.A16

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.StrictBuilder.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)

structure StrictData : Prop where
  dom_one : F.Dom 1
  dom_mul {X Y} : F.Dom X → F.Dom Y → F.Dom (X*Y)
  ob_one : F.ob 1 = 1
  arr_mul (f g : C.Arr) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
      F.arr (f*g) = F.arr f * F.arr g
  arr_swap (X Y) : F.Dom X → F.Dom Y →
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)

theorem strictData [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ f g, F.arr (f*g) = F.arr f * F.arr g)
    (swap : ∀ X Y, F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)) : F.StrictData where
  dom_one := Total.all _
  dom_mul _ _ := Total.all _
  ob_one := one
  arr_mul f g _ _ _ _ := mul f g
  arr_swap X Y _ _ := swap X Y
namespace StrictData
variable {F} (h : F.StrictData)
include h

theorem ob_mul {X Y} (x : F.Dom X) (y : F.Dom Y) :
    F.ob (X*Y) = F.ob X * F.ob Y := by
  simpa only [src_arr, src_swap] using congrArg Arr.src (h.arr_swap X Y x y)

def split (F : C.Map D) (X Y : C.Ob) : D.Arr :=
  (Sheet.Arr.comp ((F.ob X * F.ob Y).id) ((F.ob (X*Y)).id))

theorem split_eq {X Y} (x : F.Dom X) (y : F.Dom Y) :
    split F X Y = (F.ob X * F.ob Y).id := by
  rw [split, h.ob_mul x y, comp_id (src_id _)]

theorem split_one_left (X) (x : F.Dom X) :
    (Sheet.Arr.comp (1 * (F.ob X).id) (split F 1 X)) = (F.ob X).id := by
  rw [h.split_eq h.dom_one x, h.ob_one, one_mul, one_mul, comp_id (src_id _)]

theorem split_one_right (X) (x : F.Dom X) :
    (Sheet.Arr.comp ((F.ob X).id * 1) (split F X 1)) = (F.ob X).id := by
  rw [h.split_eq x h.dom_one, h.ob_one, mul_one, mul_one, comp_id (src_id _)]

theorem assoc (X Y Z) (x : F.Dom X) (y : F.Dom Y) (z : F.Dom Z) :
    (Sheet.Arr.comp (split F X Y * (F.ob Z).id) (split F (X*Y) Z)) =
      (Sheet.Arr.comp ((F.ob X).id * split F Y Z) (split F X (Y*Z))) := by
  rw [h.split_eq x y, h.split_eq y z, h.split_eq (h.dom_mul x y) z,
    h.split_eq x (h.dom_mul y z), h.ob_mul x y, h.ob_mul y z,
    ← id_mul, ← id_mul, mul_assoc]

theorem natural (f g : C.Arr) (fx : F.Dom f.src) (fy : F.Dom f.tgt)
    (gx : F.Dom g.src) (gy : F.Dom g.tgt) :
    (Sheet.Arr.comp (F.arr f * F.arr g) (split F f.src g.src)) = (Sheet.Arr.comp (split F f.tgt g.tgt) (F.arr (f*g))) := by
  rw [h.split_eq fx gx, h.split_eq fy gy, h.arr_mul _ _ fx fy gx gy,
    comp_id (by rw [src_mul, src_arr, src_arr]), id_comp (by rw [tgt_mul, tgt_arr, tgt_arr])]

theorem swap (X Y) (x : F.Dom X) (y : F.Dom Y) :
    (Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (split F X Y)) = (Sheet.Arr.comp (split F Y X) (F.arr (X.swap Y))) := by
  rw [h.split_eq x y, h.split_eq y x, h.arr_swap _ _ x y,
    comp_id (src_swap ..), id_comp (tgt_swap ..)]

theorem unit_prop : ((Sheet.Arr.On ((1:D.Arr)) (F.ob 1) 1)) ∧ (1:D.Arr).Iso := by
  rw [h.ob_one]
  exact ⟨one_on, iso_one⟩

theorem split_iso (X Y) (x : F.Dom X) (y : F.Dom Y) : (split F X Y).Iso := by
  rw [h.split_eq x y]
  exact iso_id _

abbrev sym (h : F.StrictData) : F.Sym where
  dom_one := h.dom_one
  dom_mul := h.dom_mul
  unit := 1
  split := split F
  unit_on := h.unit_prop.1
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := h.unit_prop.2
  split_iso := h.split_iso
  split_one_mul := h.split_one_left
  split_mul_one := h.split_one_right
  split_assoc := h.assoc
  natural := h.natural
  swap := h.swap

theorem strictMul : let := h.sym; F.StrictMul :=
  let := h.sym
  ⟨rfl, fun _ _ => h.split_eq⟩
end StrictData
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.Diag.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} (U : Ultrafilter ι) {C : Sheet} [C.Length]

theorem Fits.const (X : C.Ob) :
    Fits U (C := fun _ => C) (fun _ => X) :=
  ⟨_, .of_forall fun _ => le_rfl⟩

theorem FitsArr.const (f : C.Arr) :
    FitsArr U (C := fun _ => C) (fun _ => f) :=
  ⟨.const .., .const ..⟩

theorem FitsCut.const (A : C.Cut) :
    FitsCut U (C := fun _ => C) (fun _ => A) := by
  induction A using Cut.induction_sup with
  | single X A h => exact (Fits.const U X).cut (.of_forall fun _ => h)
  | sup A B ha hb => exact ha.sup hb
variable [Small.{1} ι] [UPTheory]
variable (C)

def diag : C.Map (UP U (fun _ => C)) where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := ob U (fun _ => X)
  arr f := arr U (fun _ => f)
  src_arr _ := src_arr ..
  tgt_arr _ := tgt_arr ..
  arr_id' X _ := arr_id (Fits.const U X)
  arr_add' f g _ _ _ := arr_add (FitsArr.const U f) (FitsArr.const U g)
  arr_comp' g f _ _ _ _ := arr_comp (FitsArr.const U g) (FitsArr.const U f)

instance : (diag U C).Total := ⟨fun _ => trivial⟩

instance : (diag U C).PP where
  cut A := cut U (fun _ => A)
  bot := cut_bot ..
  sup A B := cut_sup (FitsCut.const U A) (FitsCut.const U B)
  full X _ := cut_full (Fits.const U X)
  inf A B {_} _ _ _ := cut_inf (FitsCut.const U A) (FitsCut.const U B)
  map f A _ _ _ := cut_map (FitsArr.const U f) (FitsCut.const U A)
  comap f A _ _ _ := cut_comap (FitsArr.const U f) (FitsCut.const U A)
variable {C}

theorem diag_ob (X : C.Ob) : (diag U C).ob X = ob U (fun _ => X) := rfl

theorem diag_arr (f : C.Arr) : (diag U C).arr f = arr U (fun _ => f) := rfl

theorem diag_cut (A : C.Cut) : (diag U C).cut A = cut U (fun _ => A) := rfl

theorem len_diag_cut (A : C.Cut) :
    len ((diag U C).cut A) = len A :=
  tendsto_nhds_unique (cut_len (FitsCut.const U A)) tendsto_const_nhds

theorem injective_diag_ob : Function.Injective (diag U C).ob := by
  intro X Y h
  obtain ⟨_, e⟩ := (ob_reflect (Fits.const U X) (Fits.const U Y) h).exists
  exact e

instance : (diag U C).LengthPreserving where
  len_cut _ _ := len_diag_cut ..

instance : (diag U C).StrictAdd where
  zero := ob_zero ..
  fst X Y _ _ := arr_fst (Fits.const U X) (Fits.const U Y)
  snd X Y _ _ := arr_snd (Fits.const U X) (Fits.const U Y)
variable [C.Reg]

instance {K : Type*} [Field K] [C.Linear K] : (diag U C).Linear K where
  sca X _ a := arr_sca (Fits.const U X) a
variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem diag_strictData : (diag U C).StrictData :=
  (diag U C).strictData (ob_one ..)
    (fun f g => arr_mul (FitsArr.const U f) (FitsArr.const U g))
    (fun X Y => arr_swap (Fits.const U X) (Fits.const U Y))

instance : (diag U C).Sym := (diag_strictData U).sym

instance : (diag U C).StrictMul := (diag_strictData U).strictMul

instance [C.Tag] : (diag U C).StrictTag where
  enter X r _ := arr_enter (Fits.const U X) r
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.DescExact.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
open Sheet.Arr
variable {D : Sheet} (p : PreFun U C D)

private theorem lift_epi {k} (hf : FitsArr U f) (hk : FitsArr U k)
    (h : ∀ᶠ i in (U : Filter ι),
      (k i).Mono ∧ (f i).tgt = (k i).tgt ∧ (f i).im = (k i).im) :
    ∃ e, FitsArr U e ∧ (∀ i, (e i).tgt = (k i).src) ∧
      (∀ᶠ i in (U : Filter ι), (e i).Epi) ∧
      ∀ᶠ i in (U : Filter ι), (Sheet.Arr.comp (k i) (e i)) = f i := by
  refine ⟨fun i => (f i).into (k i),
    .of_on hf.src hk.src (.of_forall fun _ => ⟨src_into .., tgt_into ..⟩),
    fun _ => tgt_into .., h.mono ?_, h.mono ?_⟩
  · rintro i ⟨m,t,e⟩; exact epi_into m t e
  · rintro i ⟨m,t,e⟩; exact comp_into m t e.le

private theorem factor [∀ i, (C i).Reg] (hf : FitsArr U f) :
    ∃ k e, FitsArr U k ∧ FitsArr U e ∧
      (∀ i, (k i).Mono) ∧ (∀ i, (e i).tgt = (k i).src) ∧
      (∀ᶠ i in (U : Filter ι), (e i).Epi) ∧
      ∀ᶠ i in (U : Filter ι), (Sheet.Arr.comp (k i) (e i)) = f i := by
  let k i := (f i).tgt.incl (f i).im
  have hk : FitsArr U k := hf.tgt.incl
  have m i : (k i).Mono := Ob.mono_incl ..
  obtain ⟨e, he, h⟩ := lift_epi hf hk (.of_forall fun i =>
    ⟨m i, (Ob.tgt_incl ..).symm, (Ob.im_incl (f i).im_le_full).symm⟩)
  exact ⟨k, e, hk, he, m, h⟩

private theorem kernel_witness [∀ i, (C i).Reg] (hf : FitsArr U f) :
    ∃ k, FitsArr U k ∧ (∀ i, (k i).Mono) ∧ ∀ i, Exact (k i) (f i) :=
  ⟨_, hf.src.incl, fun _ => Ob.mono_incl ..,
    fun i => ⟨Ob.tgt_incl .., Ob.im_incl (f i).ker_le_full⟩⟩

theorem middle (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) :
    (p.arr f).tgt = (p.arr g).src := by
  rw [(p.arr_on hf).tgt, (p.arr_on hg).src]
  exact p.ob_congr hf.tgt h

theorem arr_zero (hx : Fits U X) (hy : Fits U Y) :
    p.arr (fun i => (X i).zero (Y i)) = (p.ob X).zero (p.ob Y) := by
  let f i := (X i).zero (Y i)
  have hf : FitsArr U f := hx.zero hy
  have e : p.arr f + p.arr f = p.arr f := by
    rw [← p.arr_add hf hf (.of_forall fun _ => .refl _)]
    exact p.arr_congr hf.add (.of_forall fun _ => add_zero_arr ..)
  refine Arr.ext (p.arr_on hf).src (p.arr_on hf).tgt fun v => ?_
  have ev := congr_apply e v
  rw [Arr.add_apply (.refl _)] at ev
  exact add_left_cancel (ev.trans (add_zero _).symm)
section
variable [∀ i, (C i).Ab] [p.Short]

private theorem epi_of_short (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) : (p.arr f).Epi := by
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  exact (Short.short hk hf (h.mono fun i hi => ⟨ex i, mk i, hi⟩)).epi

private theorem mono_of_short (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) : (p.arr f).Mono := by
  let q i := (f i).tgt.proj (f i).im
  have hq : FitsArr U q := hf.tgt.proj
  exact (Short.short hf hq (h.mono fun i hi =>
    ⟨⟨(Ob.src_proj ..).symm, (Ob.ker_proj (f i).im_le_full).symm⟩, hi, Ob.epi_proj ..⟩)).mono

omit [∀ i, (C i).Ab] [p.Short] in
private theorem exact_pair {a b c d : D.Arr} (h : Exact ((Sheet.Arr.comp b a)) ((Sheet.Arr.comp d c)))
    (hab : a.tgt = b.src) (hcd : c.tgt = d.src) (ea : a.Epi) (md : d.Mono) :
    Exact b c :=
  ⟨h.mid, by rw [← ea.im_comp hab, ← md.ker_comp hcd, h.eq]⟩

instance : p.MidExact where
  mid {f g} hf hg h := by
    obtain ⟨b, a, hb, ha, mb, hab, ea, ef⟩ := factor hf
    obtain ⟨d, c, hd, hc, md, hcd, ec, eg⟩ := factor hg
    have ex : ShortExact (p.arr b) (p.arr c) := by
      apply Short.short hb hc
      filter_upwards [h, ea, ec, ef, eg] with i hi ea' ec' ef' eg'
      rw [← ef', ← eg'] at hi
      exact ⟨exact_pair hi (hab i) (hcd i) ea' (md i), mb i, ec'⟩
    rw [← p.arr_congr (hb.comp ha) ef, ← p.arr_congr (hd.comp hc) eg,
      p.arr_comp hb ha (.of_forall hab), p.arr_comp hd hc (.of_forall hcd)]
    exact (ex.toExact.pre (p.epi_of_short ha ea) (p.middle ha hb (.of_forall hab))).post
      (p.mono_of_short hd (.of_forall md)) (p.middle hc hd (.of_forall hcd))
end
variable [p.MidExact]

theorem arr_epi (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (p.arr f).Epi := by
  have e := (MidExact.mid (p := p) hf (hf.tgt.zero hf.tgt)
    (h.mono fun _ hi => ⟨rfl, hi.trans (Ob.ker_zero ..).symm⟩)).eq
  rw [p.arr_zero hf.tgt hf.tgt, Ob.ker_zero, ← (p.arr_on hf).tgt] at e
  exact e

theorem arr_mono (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (p.arr f).Mono := by
  have e := (MidExact.mid (p := p) (hf.src.zero hf.src) hf
    (h.mono fun _ hi => ⟨rfl, (Ob.im_zero ..).trans (Eq.symm hi)⟩)).eq.symm
  rw [p.arr_zero hf.src hf.src, Ob.im_zero] at e
  exact e
variable [∀ i, (C i).Reg]
section
variable [D.Length] [p.LengthPreserving]

theorem tendsto_ker (hf : FitsArr U f) :
    Tendsto (fun i => len (f i).ker) U (𝓝 (len (p.arr f).ker)) := by
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  have m := p.arr_mono hk (.of_forall mk)
  rw [← (MidExact.mid hk hf (.of_forall ex)).eq, Arr.len_im, m.len_eq, (p.arr_on hk).src]
  refine (LengthPreserving.tendsto_rk hk.src).congr fun i => ?_
  rw [← (ex i).eq, Arr.len_im, (mk i).len_eq]

theorem tendsto_len (hf : FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (p.arr f))) := by
  rw [eq_sub_of_add_eq (p.arr f).len_add_ker, (p.arr_on hf).src]
  exact ((LengthPreserving.tendsto_rk hf.src).sub (p.tendsto_ker hf)).congr fun _ =>
    (eq_sub_of_add_eq (Arr.len_add_ker _)).symm

instance [D.Ranked] : p.Inverts where
  iso {f} h := by
    have ht : Tendsto (fun i => (f i).tgt.rk) U (𝓝 (p.arr f).tgt.rk) := by
      rw [(p.arr_on h.fits).tgt]
      exact LengthPreserving.tendsto_rk h.fits.tgt
    rw [Arr.Iso, Arr.Mono, ← Cut.len_eq_zero, Arr.epi_iff_len]
    exact ⟨tendsto_nhds_unique (p.tendsto_ker h.fits) h.ker,
      (sub_eq_zero.mp (tendsto_nhds_unique (ht.sub (p.tendsto_len h.fits)) h.coker)).symm⟩
end
variable [Small.{1} ι] [UPTheory]
variable [p.Inverts]

private theorem epi_base (hf : FitsArr U f) (e : (UP.arr U f).Epi) :
    (p.arr f).Epi := by
  obtain ⟨b, a, hb, ha, mb, hab, ea, ef⟩ := factor hf
  rw [← UP.arr_congr ef, UP.arr_comp hb ha] at e
  have hi := denom_of_iso hb ⟨UP.arr_mono hb (.of_forall mb), e.of_comp⟩
  rw [← p.arr_congr (hb.comp ha) ef, p.arr_comp hb ha (.of_forall hab)]
  exact (Inverts.iso hi).epi.comp (p.arr_epi ha ea) (p.middle ha hb (.of_forall hab))

theorem desc_epi {a : (UP U C).Arr} (h : a.Epi) :
    (p.desc.arr a).Epi := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  have e := h.comp hs.iso.epi ms
  rw [es] at e
  suffices ((Sheet.Arr.comp (p.desc.arr a) (p.desc.arr (UP.arr U s)))).Epi from this.of_comp
  rw [← Map.arr_comp _ ms (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..),
    es, p.desc_arr hf]
  exact p.epi_base hf e

omit [UPTheory] in
private theorem exact_shift {E : Sheet} {a b c : E.Arr} (h : Exact a ((Sheet.Arr.comp b c)))
    (m : c.tgt = b.src) (e : c.Epi) :
    Exact ((Sheet.Arr.comp c a)) b := by
  refine ⟨m, ?_⟩
  rw [im_comp, h.eq, ker_comp m]
  exact e.map_comap (m.symm ▸ b.ker_le_full)

private theorem desc_kernel (a : (UP U C).Arr) :
    ∃ b : (UP U C).Arr, b.Mono ∧ Exact b a ∧ Exact (p.desc.arr b) (p.desc.arr a) := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  have e := UP.arr_exact hk hf (.of_forall ex)
  rw [← es] at e
  refine ⟨_, hs.iso.mono.comp (UP.arr_mono hk (.of_forall mk)) e.mid,
    exact_shift e ms hs.iso.epi, ?_⟩
  rw [Map.arr_comp _ (show (UP.arr U k).tgt = (UP.arr U s).src from e.mid)
    (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..)]
  apply exact_shift
  · rw [← Map.arr_comp _ ms (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..),
      es, p.desc_arr hf, p.desc_arr hk]
    exact MidExact.mid hk hf (.of_forall ex)
  · rw [Map.tgt_arr, Map.src_arr, ms]
  · exact p.desc_epi hs.iso.epi

theorem desc_midExact : p.desc.MidExact where
  mid {a b} h _ _ _ := by
    obtain ⟨k, mk, ex, ex'⟩ := p.desc_kernel b
    have t := h.mid.trans ex.mid.symm
    have im := h.eq.trans ex.eq.symm
    rw [← comp_into mk t im.le, Map.arr_comp _ (tgt_into ..)
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..)]
    exact ex'.pre (p.desc_epi (epi_into mk t im)) (by rw [Map.tgt_arr, Map.src_arr, tgt_into])
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
end
end
end

-- Cat.Maps.Exact.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D : Sheet} (F : C.Map D)

theorem midExact_of_kernel
    (epi : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → f.Epi → (F.arr f).Epi)
    (kernel : ∀ g : C.Arr, F.Dom g.src → F.Dom g.tgt →
      ∃ i : C.Arr, F.Dom i.src ∧ i.Mono ∧ Exact i g ∧ Exact (F.arr i) (F.arr g)) :
    F.MidExact where
  mid {f g} h d e k := by
    obtain ⟨i, s, m, p, q⟩ := kernel g (h.mid ▸ e) k
    have t := p.mid.trans h.mid.symm
    have u : f.im = i.im := h.eq.trans p.eq.symm
    have z := epi (f.into i) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s) (epi_into m t.symm u)
    (focus (rewrite [← comp_into m t.symm u.le, arr_comp]; rotate_left; exact tgt_into f i; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s; exact Eq.mpr (congrArg (fun x => F.1 x) t) e; try with_reducible rfl))
    exact q.pre z (by exact Eq.trans (Eq.trans (F.tgt_arr (f.into i)) (congrArg (fun x => F.5 x) (tgt_into f i))) (Eq.symm (F.src_arr i)))

theorem epi_arr_of_exactOn [C.Reg] [F.ClosedSub] [F.ExactOn] {f : C.Arr}
    (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Epi := by
  have p : ShortExact (f.src.incl f.ker) f :=
    ⟨⟨by exact tgt_incl f.src f.ker, im_incl (by exact ker_le_full f)⟩, by exact mono_incl f.src f.ker, h⟩
  exact (F.shortExact_arr p (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f.src f.ker)) (dom_sub F d f.ker)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl f.src f.ker)) d) e).epi

theorem mono_arr_of_exactOn [C.Coker] [F.ClosedQuot] [F.ExactOn] {f : C.Arr}
    (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Mono := by
  have p : ShortExact f (f.tgt.proj f.im) :=
    ⟨⟨by exact Eq.symm (src_proj f.tgt f.im), (ker_proj (by exact im_le_full f)).symm⟩, h, by exact epi_proj f.tgt f.im⟩
  exact (F.shortExact_arr p d e (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj f.tgt f.im)) (dom_quot F e f.im))).mono

theorem midExact_of_exactOn [C.Ab] [F.ClosedSub] [F.ClosedQuot] [F.ExactOn] :
    F.MidExact := by
  apply F.midExact_of_kernel (fun _ d e h => F.epi_arr_of_exactOn h d e)
  intro g d e
  let p := g.src.proj g.ker
  have r : g.ker = p.ker := (ker_proj (by exact ker_le_full g)).symm
  have q := F.shortExact_arr (g.src.shortExact g.ker) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl g.src g.ker) (congrArg (fun x => g.src.sub x) r))) (dom_sub F d p.ker)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl g.src g.ker)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r))) (dom_quot F d p.ker))
  unfold p at r
  have m := F.mono_arr_of_exactOn (mono_outOf (by exact epi_proj g.src g.ker) (by exact Eq.symm (src_proj g.src g.ker)) r) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_outOf g (g.src.proj g.ker)) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r)))) (dom_quot F d (g.src.proj g.ker).ker)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (g.src.proj g.ker))) e)
  have k := q.toExact.post m (by exact Eq.trans (Eq.trans (F.tgt_arr (g.src.proj g.ker)) (congrArg (fun x => F.5 x) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r)))) (Eq.symm (Eq.trans (F.src_arr (g.outOf (g.src.proj g.ker))) (congrArg (fun x => F.5 x) (Eq.trans (src_outOf g (g.src.proj g.ker)) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r)))))))
  (focus (rewrite [← arr_comp, outOf_comp (by exact epi_proj g.src g.ker) (by exact Eq.symm (src_proj g.src g.ker)) r.ge] at k; rotate_left; exact Eq.trans (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r)) (Eq.symm (Eq.trans (src_outOf g (g.src.proj g.ker)) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r)))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj g.src g.ker)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj g.src g.ker) (congrArg (fun x => g.src.quot x) r))) (dom_quot F d (g.src.proj g.ker).ker); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (g.src.proj g.ker))) e; try with_reducible rfl))
  exact ⟨_, by exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl g.src g.ker) (congrArg (fun x => g.src.sub x) r))) (dom_sub F d (g.src.proj g.ker).ker), by exact mono_incl g.src g.ker, ⟨by exact tgt_incl g.src g.ker, im_incl (by exact ker_le_full g)⟩, k⟩

private theorem comap_im_formula {f g : C.Arr} (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext
  intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, e⟩ := mem_im.mp h
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨by simp, ?_⟩, by simp [id_apply hx]⟩
    simp [t, e]
  · rintro ⟨z, hz, rfl⟩
    have k := (mem_ker.mp hz).2
    rw [copair_apply t] at k
    refine ⟨fst_memP .., ?_⟩
    rw [eq_neg_of_add_eq_zero_left k]
    exact Cut.neg_mem _ (g.apply_mem_im _)
variable [C.Reg]
namespace Canonical

def act (X : C.Ob) (U : C.Cut) : D.Cut := (F.arr (X.incl U)).im
variable [F.MidExact] [F.ClosedSub]
variable {X : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem image (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) :
    act F X f.im = (F.arr f).im := by
  have h : f.im = (X.incl f.im).im := (im_incl (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) t) (le_refl X.full)))).symm
  have k := F.epi_arr (epi_into (by exact mono_incl X f.im) (by exact Eq.trans t (Eq.symm (tgt_incl X f.im))) h) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (X.incl f.im))) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (X.incl f.im)) (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h)))) (dom_sub F e (X.incl f.im).im))
  (focus (rewrite [act, ← k.im_comp, ← F.arr_comp, comp_into (by exact mono_incl X f.im) (by exact Eq.trans t (Eq.symm (tgt_incl X f.im))) h.le]; rotate_left; exact Eq.trans (Eq.trans (tgt_into f (X.incl f.im)) (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h))) (Eq.symm (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (X.incl f.im))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (X.incl f.im)) (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h)))) (dom_sub F e (X.incl f.im).im); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X f.im)) e; exact Eq.trans (Eq.trans (F.tgt_arr (f.into (X.incl f.im))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_into f (X.incl f.im)) (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h))))) (Eq.symm (Eq.trans (F.src_arr (X.incl f.im)) (congrArg (fun x => F.5 x) (Eq.trans (src_incl X f.im) (congrArg (fun x => X.sub x) h))))); try with_reducible rfl))

theorem kernel (d : F.Dom f.src) (e : F.Dom f.tgt) (t : f.src = X) :
    act F X f.ker = (F.arr f).ker := by
  subst X
  have p : Exact (f.src.incl f.ker) f := ⟨by exact tgt_incl f.src f.ker, im_incl (by exact ker_le_full f)⟩
  exact (F.exact_arr p (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f.src f.ker)) (dom_sub F d f.ker)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl f.src f.ker)) d) e).eq

theorem map (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) (U : C.Cut) :
    act F X (f.map U) = (F.arr f).map (act F f.src U) := by
  (focus (rewrite [← im_comp_incl (X := f.src), image, arr_comp, im_comp, act]; rotate_left; exact tgt_incl f.src U; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f.src U)) (dom_sub F d U); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl f.src U)) d; exact Eq.mpr (congrArg (fun x => F.1 x) t) e; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_comp f (f.src.incl U)) (src_incl f.src U))) (dom_sub F d U); exact e; exact Eq.trans (tgt_comp f (f.src.incl U)) t; exact Eq.refl f.src; try with_reducible rfl))

theorem comap_im (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (t : g.tgt = f.tgt) :
    act F f.src (f.comap g.im) = (F.arr f).comap (F.arr g).im := by
  (focus (rewrite [comap_im_formula, map, kernel, ← copair_addator, ker_comp, ← fst_addator,
    map_comp, Epi.map_comap, comap_im_formula, src_arr, src_arr]; rotate_left; exact Eq.trans (F.tgt_arr f) (Eq.symm (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) t))); exact Iso.epi (iso_addator F d k); exact le_trans (ker_le_full ((F.arr f).copair (F.arr g))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (addator F f.src g.src).tgt.full) (Eq.trans (src_copairP (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (F.arr g).src) (F.src_arr f)) (congrArg (fun x => HasPlus.plus (F.ob f.src) x) (F.src_arr g))))) (congrArg (fun x => (HasPlus.plus (F.ob f.src) (F.ob g.src)).full ≤ x.full) (tgt_addator F f.src g.src))) (le_refl (HasPlus.plus (F.ob f.src) (F.ob g.src)).full)); exact Eq.trans (tgt_addator F f.src g.src) (Eq.symm (Eq.trans (src_copairP (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (F.arr g).src) (F.src_arr f)) (congrArg (fun x => HasPlus.plus (F.ob f.src) x) (F.src_arr g))))); exact Eq.symm t; exact d; exact k; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_copairP f g)) (F.dom_plus d k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_copair f g)) e; exact Eq.trans (src_copairP f g) (Eq.symm (src_fstP f.src g.src)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_fstP f.src g.src)) (F.dom_plus d k); exact d; exact tgt_fst f.src g.src; exact Eq.symm t; try with_reducible rfl))

theorem inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊓ V) = act F X U ⊓ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← map_comap, map, comap_im, map_comap, image, image]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V); exact d; exact tgt_incl X V; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact d; exact tgt_incl X U; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V); exact Eq.trans (tgt_incl X V) (Eq.symm (tgt_incl X U)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact d; exact tgt_incl X U; try with_reducible rfl))

theorem sup (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊔ V) = act F X U ⊔ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← im_copair, image, ← copair_addator,
    Epi.im_comp, im_copair, image, image]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V); exact d; exact tgt_incl X V; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact d; exact tgt_incl X U; exact Eq.trans (Eq.trans (F.tgt_arr (X.incl U)) (congrArg (fun x => F.5 x) (tgt_incl X U))) (Eq.symm (Eq.trans (F.tgt_arr (X.incl V)) (congrArg (fun x => F.5 x) (tgt_incl X V)))); exact Iso.epi (iso_addator F (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U)) (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); exact Eq.trans (Eq.trans (tgt_addator F (X.incl U).src (X.incl V).src) (Eq.trans (congrArg (fun x => HasPlus.plus (F.5 x) (F.ob (X.incl V).src)) (src_incl X U)) (congrArg (fun x => HasPlus.plus (F.5 (X.sub U)) (F.5 x)) (src_incl X V)))) (Eq.symm (Eq.trans (src_copairP (F.arr (X.incl U)) (F.arr (X.incl V))) (Eq.trans (congrArg (fun x => HasPlus.plus x (F.arr (X.incl V)).src) (Eq.trans (F.src_arr (X.incl U)) (congrArg (fun x => F.5 x) (src_incl X U)))) (congrArg (fun x => HasPlus.plus (F.5 (X.sub U)) x) (Eq.trans (F.src_arr (X.incl V)) (congrArg (fun x => F.5 x) (src_incl X V))))))); exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_copairP (X.incl U) (X.incl V)) (Eq.trans (congrArg (fun x => HasPlus.plus x (X.incl V).src) (src_incl X U)) (congrArg (fun x => HasPlus.plus (X.sub U) x) (src_incl X V))))) (F.dom_plus (dom_sub F d U) (dom_sub F d V)); exact d; exact Eq.trans (tgt_copair (X.incl U) (X.incl V)) (tgt_incl X U); exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)); try with_reducible rfl))

def data : F.PPData where
  cut := act F
  bot {X} _ := by (focus (rewrite [← im_zero X X, image, arr_zero, im_zero]; rotate_left; (expose_names; exact h); (expose_names; exact h); (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_zero X X)) h); (expose_names; exact h); exact tgt_zero X X; try with_reducible rfl))
  full {X} _ := by (focus (rewrite [← im_id X, image, arr_id, im_id]; rotate_left; (expose_names; exact h); (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) h); (expose_names; exact h); exact tgt_id X; try with_reducible rfl))
  inf := inf F
  sup := sup F
  map d e _ := map F d e rfl _
  comap _ _ u := by (focus (rewrite [← im_incl u, comap_im, image]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f_1.tgt U_1)) (dom_sub F h_1 U_1)); (expose_names; exact h_1); (expose_names; exact tgt_incl f_1.tgt U_1); (expose_names; exact h); (expose_names; exact h_1); (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f_1.tgt U_1)) (dom_sub F h_1 U_1)); (expose_names; exact tgt_incl f_1.tgt U_1); try with_reducible rfl))
end Canonical

abbrev canonicalPP [F.MidExact] [F.ClosedSub] : F.PP :=
  (Canonical.data F).pp

theorem cut_eq_im [F.PP] {X : C.Ob} {U} (d : F.Dom X) (e : F.Dom (X.sub U))
    (u : U ≤ X.full) :
    F.cut U = (F.arr (X.incl U)).im := by (focus (rewrite [← cut_im, im_incl]; rotate_left; exact u; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.DescPP.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]
variable {D : Sheet} (p : PreFun U C D) [p.Inverts] [p.MidExact]

instance descPP : p.desc.PP :=
  let := p.desc_midExact
  p.desc.canonicalPP

theorem desc_cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    p.desc.cut (UP.cut U A) = (p.arr (fun i => (X i).incl (A i))).im := by
  rw [← im_arr_incl hx h, p.desc.cut_im (Map.dom_all ..) (Map.dom_all ..),
    p.desc_arr hx.incl]

instance [D.Length] [p.LengthPreserving] : p.desc.LengthPreserving := by
  apply Map.LengthPreserving.of_rk
  intro x _
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  rw [p.desc_ob hx]
  exact tendsto_nhds_unique (LengthPreserving.tendsto_rk hx) (ob_rk hx)

instance [D.Length] [p.LengthPreserving] : p.desc.Reflects :=
  p.desc.reflects_of_length
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
end
end
end

-- Cat.UP.FitsCut.lean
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
open Classical in
theorem FitsCut.cover (ha : FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (Finset.mem_singleton.mp (Cut.support_singleton le_rfl h)).symm
  | sup _ _ ih ik =>
    obtain ⟨S,s,c⟩ := ih
    obtain ⟨T,t,d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨X,hx,rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X,hx,rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S,s,c⟩ := ih
    refine ⟨S,s,?_⟩
    filter_upwards [c,h] with i c h x hx
    exact c x (Cut.support_mono h hx)

theorem FitsCut.induction_sup
    {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (hx.cut h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B),
      p A ha → p B hb → p _ (ha.sup hb)) (ha : FitsCut U A) :
    p A ha := by
  classical
  obtain ⟨S,s,c⟩ := ha.cover
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨.bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h,pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := (hX.full.inf_left (A := A))
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h,pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i
    unfold err
    split
    · simp [*]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : (A i).support ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      simpa only [part, Finset.sup_image, Function.comp_def] using
        Cut.sup_inf_full_of_subset h'
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fits_zero.cut e), sup _ _ h (fits_zero.cut e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.Map.lean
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
variable {D : ι → Sheet} [∀ i, (D i).Length] (F : ∀ i, (C i).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP]
variable (U)

class Uniform : Prop where
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in (U : Filter ι),
    ∀ (X : (C i).Ob) (A B : (C i).Cut), A ≤ B → B ≤ X.full →
      len ((F i).cut B) - len ((F i).cut A) ≤ M * (len B - len A)
variable {U F}

omit [∀ i, (F i).Total] in
theorem Uniform.of_scaling (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ (X : (C i).Ob) (A : (C i).Cut), A ≤ X.full →
      len ((F i).cut A) = c * len A) :
    Uniform U F := by
  refine ⟨⟨max c 0, le_max_right .., ?_⟩⟩
  filter_upwards [h] with i hi X A B hAB hB
  rw [hi X B hB, hi X A (hAB.trans hB), ← mul_sub]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr (len_mono hAB))

theorem Uniform.of_scaling_rk [∀ i, (C i).Reg] (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ X, ((F i).ob X).rk = c * X.rk) :
    Uniform U F := by
  apply of_scaling c
  filter_upwards [h] with i hi X A hA
  rw [← Ob.im_incl hA, Map.cut_imT, Arr.len_im, Arr.len_im,
    ((F i).mono_arrT (Ob.mono_incl ..)).len_eq, (Ob.mono_incl ..).len_eq, Map.src_arr, hi]

instance [∀ i, (F i).LengthPreserving] : Uniform U F :=
  Uniform.of_scaling 1 (.of_forall fun i _ _ h => by
    rw [one_mul]; exact (F i).len_cut (Map.dom_all ..) h)
variable (F)

theorem fits_ob_iff [∀ i, (F i).LengthPreserving] : Fits U (fun i => (F i).ob (X i)) ↔ Fits U X := by
  unfold Fits
  simp only [Map.rk_ob _ (Map.dom_all ..)]
variable [Uniform U F]

theorem Fits.ob (hx : Fits U X) : Fits U (fun i => (F i).ob (X i)) := by
  obtain ⟨M,hM,h⟩ := Uniform.bound (U := U) (F := F)
  obtain ⟨r,k⟩ := hx
  refine ⟨M*r, ?_⟩
  filter_upwards [h,k] with i hi ki
  have t := hi (X i) _ _ bot_le le_rfl
  rw [Map.cut_fullT, Map.cut_bot, Cut.len_bot, Cut.len_bot, sub_zero, sub_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_left ki hM)

theorem FitsArr.arr (hf : FitsArr U f) : FitsArr U (fun i => (F i).arr (f i)) :=
  .of_on (hf.src.ob F) (hf.tgt.ob F)
    (.of_forall fun _ => ⟨Map.src_arr .., Map.tgt_arr ..⟩)

theorem FitsCut.cut (ha : FitsCut U A) : FitsCut U (fun i => (F i).cut (A i)) := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h => exact (hx.ob F).cut (h.mono fun i => (F i).cut_le_fullT)
  | sup _ _ _ _ h k =>
    simp only [Map.cut_sup]
    exact h.sup k
variable [Small.{1} ι] [UPTheory]
variable (U)

def mapPre : PreFun U C (UP U D) where
  ob X := ob U (fun i => (F i).ob (X i))
  arr f := arr U (fun i => (F i).arr (f i))
  ob_congr _ h := ob_congr (h.mono fun _ => congrArg _)
  arr_congr _ h := arr_congr (h.mono fun _ => congrArg _)
  arr_on _ := arr_on (.of_forall fun _ => ⟨Map.src_arr .., Map.tgt_arr ..⟩)
  arr_id hx := by
    simp only [Map.arr_idT]
    exact arr_id (hx.ob F)
  arr_add hf hg h := by
    rw [← arr_add (hf.arr F) (hg.arr F)]
    exact arr_congr (h.mono fun i => (F i).arr_addT)
  arr_comp hg hf h := by
    rw [← arr_comp (hg.arr F) (hf.arr F)]
    exact arr_congr (h.mono fun i => (F i).arr_compT)

instance [∀ i, (F i).LengthPreserving] : (mapPre U F).LengthPreserving where
  tendsto_rk hx := (ob_rk (hx.ob F)).congr fun _ => Map.rk_ob _ (Map.dom_all ..)

instance : (mapPre U F).MidExact where
  mid hf hg h := arr_exact (hf.arr F) (hg.arr F) (h.mono fun i => (F i).exact_arrT)

instance : (mapPre U F).Inverts where
  iso {f} d := by
    obtain ⟨M,_,h⟩ := Uniform.bound (U := U) (F := F)
    refine Denom.iso ⟨d.fits.arr F, ?_, ?_⟩
    · have z := d.ker.const_mul M
      rw [mul_zero] at z
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
        (.of_forall fun _ => Cut.len_nonneg _) ?_
      filter_upwards [h] with i hi
      have t := hi _ _ _ bot_le (f i).ker_le_full
      rwa [Map.cut_kerT, Map.cut_bot, Cut.len_bot, Cut.len_bot, sub_zero, sub_zero] at t
    · have z := d.coker.const_mul M
      rw [mul_zero] at z
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
        (.of_forall fun _ => sub_nonneg.mpr (Arr.len_le_tgt _)) ?_
      filter_upwards [h] with i hi
      have t := hi _ _ _ (f i).im_le_full le_rfl
      rwa [Map.cut_imT, Map.cut_fullT, ← Map.tgt_arr] at t
variable [∀ i, (C i).Reg]

def map : (UP U C).Map (UP U D) := (mapPre U F).desc

instance : (map U F).Total := by unfold map; infer_instance

instance : (map U F).PP := (mapPre U F).descPP

instance [∀ i, (F i).LengthPreserving] : (map U F).LengthPreserving := by unfold map; infer_instance

instance [∀ i, (F i).LengthPreserving] : (map U F).Reflects := (map U F).reflects_of_length
variable {U}

theorem map_ob (hx : Fits U X) :
    (map U F).ob (ob U X) = ob U (fun i => (F i).ob (X i)) :=
  (mapPre U F).desc_ob hx

theorem map_arr (hf : FitsArr U f) :
    (map U F).arr (arr U f) = arr U (fun i => (F i).arr (f i)) :=
  (mapPre U F).desc_arr hf

theorem map_cut (ha : FitsCut U A) :
    (map U F).cut (cut U A) = cut U (fun i => (F i).cut (A i)) := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ a b h k =>
    simp only [Map.cut_sup]
    rw [cut_sup a b, Map.cut_sup, h, k, cut_sup (a.cut F) (b.cut F)]
  | single X A hx h =>
    rw [← im_arr_incl hx h, Map.cut_imT, map_arr F hx.incl, ← cut_im (hx.incl.arr F)]
    exact cut_congr (h.mono fun i hi => by rw [← Map.cut_imT, Ob.im_incl hi])

theorem len_map_cut_of_scaling (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ (X : (C i).Ob) (A : (C i).Cut), A ≤ X.full →
      len ((F i).cut A) = c * len A) {x : (UP U C).Ob} {a} (ha : a ≤ x.full) :
    len ((map U F).cut a) = c * len a := by
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  obtain ⟨A,hA,rfl⟩ := cut_lift_on hx ha
  have t := hx.cut (.of_forall hA)
  rw [map_cut F t]
  exact tendsto_nhds_unique (cut_len (t.cut F))
    (((cut_len t).const_mul c).congr' (h.mono fun i hi => (hi _ _ (hA i)).symm))

instance [∀ i, (F i).StrictAdd] : (map U F).StrictAdd where
  zero := by
    rw [← ob_zero (C := C) (U := U), map_ob F fits_zero]
    simp only [Map.ob_zero, ob_zero]
  fst x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_fst hx hy, map_arr F (hx.fst hy), map_ob F hx, map_ob F hy]
    simp only [Map.arr_fstT]
    exact arr_fst (hx.ob F) (hy.ob F)
  snd x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_snd hx hy, map_arr F (hx.snd hy), map_ob F hx, map_ob F hy]
    simp only [Map.arr_sndT]
    exact arr_snd (hx.ob F) (hy.ob F)

theorem injective_map_ob (h : ∀ᶠ i in (U : Filter ι), Function.Injective (F i).ob) :
    Function.Injective (map U F).ob := by
  intro x y e
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  obtain ⟨Y,hy,rfl⟩ := ob_lift y
  rw [map_ob F hx, map_ob F hy] at e
  apply ob_congr
  filter_upwards [h, ob_reflect (hx.ob F) (hy.ob F) e] with i hi he using hi he

theorem surjective_map_ob [∀ i, (F i).LengthPreserving] (h : ∀ i, Function.Surjective (F i).ob) :
    Function.Surjective (map U F).ob := by
  intro y
  obtain ⟨Y,hy,rfl⟩ := ob_lift y
  choose X e using fun i => h i (Y i)
  have hx := (fits_ob_iff F (X := X) (U := U)).mp (by simp only [e]; exact hy)
  exact ⟨ob U X, (map_ob F hx).trans (ob_congr (.of_forall e))⟩

instance [∀ i, (F i).CutSurj] : (map U F).CutSurj where
  cut_surj x _ b h := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [map_ob F hx] at h
    obtain ⟨B,hB,rfl⟩ := cut_lift_on (hx.ob F) h
    choose A a e using fun i => Map.CutSurj.cut_surj _ ((F i).dom_all _) _ (hB i)
    refine ⟨cut U A, ?_, (map_cut F (hx.cut (.of_forall a))).trans (cut_congr (.of_forall e))⟩
    rw [← cut_full hx]
    exact cut_mono hx.full (.of_forall a)
variable [∀ i, (F i).LengthPreserving]
section
variable {F} (l : ∀ i, (F i).Link)

omit [Small.{1} ι] [UPTheory] [∀ i, (C i).Reg] [∀ i, (F i).Total] [Uniform U F] in
theorem fits_link_iff :
    Fits U (fun i => (l i).tgt) ↔ Fits U (fun i => (l i).src) := by
  simp only [Fits, Map.Link.rk_tgt]

omit [Small.{1} ι] [UPTheory] [∀ i, (C i).Reg] in
theorem fits_iso (h : Fits U (fun i => (l i).src)) :
    FitsArr U (fun i => (l i).iso) :=
  .of_on (h.ob F) ((fits_link_iff l).mpr h) (.of_forall fun i => (l i).iso_on)

def mapLink (h : Fits U (fun i => (l i).src)) : (map U F).Link where
  src := ob U (fun i => (l i).src)
  tgt := ob U (fun i => (l i).tgt)
  iso := arr U (fun i => (l i).iso)
  dom := Map.dom_all ..
  iso_on := by rw [map_ob F h]; exact arr_on (.of_forall fun i => (l i).iso_on)
  isIso := arr_iso (fits_iso l h) (.of_forall fun i => (l i).isIso)
end

instance [∀ i, (F i).EssSurj] : (map U F).EssSurj where
  ess_surj y := by
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    choose l e using fun i => Map.EssSurj.ess_surj (F := F i) (Y i)
    exact ⟨mapLink l ((fits_link_iff l).mp (by simp only [e]; exact hy)),
      ob_congr (.of_forall e)⟩

instance [∀ i, (F i).Embeds] : (map U F).Embeds where

instance [∀ i, (F i).IsEquiv] : (map U F).IsEquiv where
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.DescSym.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable {D : Sheet} [D.Tensor] (p : PreFun U C D) [p.Sym]
open Arr

theorem split_congr {X' Y'} (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), X i = X' i)
    (k : ∀ᶠ i in (U : Filter ι), Y i = Y' i) :
    p.split X Y = p.split X' Y' := by
  let f i := (Sheet.Arr.comp ((X' i).id) ((X i).id))
  let g i := (Sheet.Arr.comp ((Y' i).id) ((Y i).id))
  have hx' := hx.congr h
  have hy' := hy.congr k
  have hf : FitsArr U f := hx'.id.comp hx.id
  have hg : FitsArr U g := hy'.id.comp hy.id
  have e : (Sheet.Arr.comp (p.arr f * p.arr g) (p.split X Y)) =
      (Sheet.Arr.comp (p.split X' Y') (p.arr (fun i => f i * g i))) :=
    Sym.natural hf hg
  have ef : p.arr f = (p.ob X).id := by
    rw [← p.arr_id hx]
    exact p.arr_congr hf (h.mono fun i hi => by simp [f, hi])
  have eg : p.arr g = (p.ob Y).id := by
    rw [← p.arr_id hy]
    exact p.arr_congr hg (k.mono fun i hi => by simp [g, hi])
  have em : p.arr (fun i => f i * g i) = (p.ob (fun i => X' i * Y' i)).id := by
    rw [← p.arr_id (hx'.mul hy')]
    apply p.arr_congr (hf.mul hg)
    filter_upwards [h, k] with i h k
    simp [f, g, h, k, Ob.id_mul]
  have hs : (p.split X Y).tgt = p.ob X * p.ob Y := (Sym.split_on hx hy).tgt
  have hs' : (p.split X' Y').src = p.ob (fun i => X' i * Y' i) := (Sym.split_on hx' hy').src
  rwa [ef, eg, ← Ob.id_mul, em, id_comp hs, comp_id hs'] at e
variable [Small.{1} ι] [UPTheory]

private def sp (x y : (UP U C).Ob) : D.Arr := p.split (rep x) (rep y)

private theorem sp_ob (hx : Fits U X) (hy : Fits U Y) :
    p.sp (UP.ob U X) (UP.ob U Y) = p.split X Y :=
  p.split_congr (fits_rep _) (fits_rep _) (rep_ob hx) (rep_ob hy)
variable [∀ i, (C i).Reg] [p.Inverts]

private theorem sp_on (x y : (UP U C).Ob) :
    (Sheet.Arr.On (p.sp x y) (p.desc.ob (x * y)) (p.desc.ob x * p.desc.ob y)) := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [p.sp_ob hx hy, ← ob_mul hx hy, p.desc_ob (hx.mul hy), p.desc_ob hx, p.desc_ob hy]
  exact Sym.split_on hx hy

private theorem natural (a b : (UP U C).Arr) :
    (Sheet.Arr.comp (p.desc.arr a * p.desc.arr b) (p.sp a.src b.src)) =
      (Sheet.Arr.comp (p.sp a.tgt b.tgt) (p.desc.arr (a*b))) := by
  let P (a b : (UP U C).Arr) := (Sheet.Arr.comp (p.desc.arr a * p.desc.arr b) (p.sp a.src b.src)) =
    (Sheet.Arr.comp (p.sp a.tgt b.tgt) (p.desc.arr (a*b)))
  have base {f g} (hf : FitsArr U f) (hg : FitsArr U g) : P (UP.arr U f) (UP.arr U g) := by
    unfold P
    rw [p.desc_arr hf, p.desc_arr hg, ← arr_mul hf hg, p.desc_arr (hf.mul hg),
      src_arr, src_arr, tgt_arr, tgt_arr, p.sp_ob hf.src hg.src, p.sp_ob hf.tgt hg.tgt]
    exact Sym.natural hf hg
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have h := base hs.fits ht.fits
  unfold P at h
  rw [ms, mt] at h
  apply (p.desc.iso_arr (hs.iso.mul ht.iso) (by exact Map.dom_all p.desc (UP.arr U s * UP.arr U t).src)).epi.cancel
  · rw [src_comp, (p.sp_on ..).src]
    exact Eq.trans (p.desc.tgt_arr (UP.arr U s * UP.arr U t)) (congrArg (fun x => p.desc.5 x) (Eq.trans (tgt_mul (UP.arr U s) (UP.arr U t)) (Eq.trans (congrArg (fun x => x * (UP.arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt))))
  · exact Eq.trans (Eq.trans (p.desc.tgt_arr (UP.arr U s * UP.arr U t)) (congrArg (fun x => p.desc.5 x) (Eq.trans (tgt_mul (UP.arr U s) (UP.arr U t)) (Eq.trans (congrArg (fun x => x * (UP.arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt))))) (Eq.symm (Eq.trans (src_comp (p.sp a.tgt b.tgt) (p.desc.arr (a * b))) (Eq.trans (p.desc.src_arr (a * b)) (congrArg (fun x => p.desc.5 x) (src_mul a b)))))
  (focus (rewrite [comp_assoc, ← h, ← comp_assoc, ← comp_mul_comp, ← Map.arr_comp, ← Map.arr_comp,
    comp_assoc (p.sp _ _), ← Map.arr_comp, ← comp_mul_comp]; rotate_left; exact ms; exact mt; exact Eq.trans (Eq.trans (tgt_mul (UP.arr U s) (UP.arr U t)) (Eq.trans (congrArg (fun x => x * (UP.arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt))) (Eq.symm (src_mul a b)); exact Map.dom_all p.desc (UP.arr U s * UP.arr U t).src; exact Map.dom_all p.desc (UP.arr U s * UP.arr U t).tgt; exact Map.dom_all p.desc (a * b).tgt; exact mt; exact Map.dom_all p.desc (UP.arr U t).src; exact Map.dom_all p.desc (UP.arr U t).tgt; exact Map.dom_all p.desc b.tgt; exact ms; exact Map.dom_all p.desc (UP.arr U s).src; exact Map.dom_all p.desc (UP.arr U s).tgt; exact Map.dom_all p.desc a.tgt; exact Eq.trans (Eq.trans (p.desc.tgt_arr (UP.arr U s)) (congrArg (fun x => p.desc.5 x) ms)) (Eq.symm (p.desc.src_arr a)); exact Eq.trans (Eq.trans (p.desc.tgt_arr (UP.arr U t)) (congrArg (fun x => p.desc.5 x) mt)) (Eq.symm (p.desc.src_arr b)); try with_reducible rfl))
  change P ((Sheet.Arr.comp a (UP.arr U s))) ((Sheet.Arr.comp b (UP.arr U t)))
  rw [es, et]
  exact base hf hg

instance descSym : p.desc.Sym where
  dom_one := Map.dom_all ..
  dom_mul _ _ := Map.dom_all ..
  unit := p.unit
  split := p.sp
  unit_on := by
    rw [← ob_one U C, p.desc_ob fits_one]
    exact Sym.unit_on
  split_on := p.sp_on
  unit_iso := Sym.unit_iso
  split_iso x y _ _ := Sym.split_iso (fits_rep x) (fits_rep y)
  split_one_mul x _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← ob_one U C, p.sp_ob fits_one hx, p.desc_ob hx]
    exact Sym.split_one_mul hx
  split_mul_one x _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← ob_one U C, p.sp_ob hx fits_one, p.desc_ob hx]
    exact Sym.split_mul_one hx
  split_assoc x y z _ _ _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    obtain ⟨Z, hz, rfl⟩ := ob_lift z
    rw [p.desc_ob hx, p.desc_ob hz, ← ob_mul hx hy, ← ob_mul hy hz, p.sp_ob hx hy,
      p.sp_ob hy hz, p.sp_ob (hx.mul hy) hz, p.sp_ob hx (hy.mul hz)]
    exact Sym.split_assoc hx hy hz
  natural a b _ _ _ _ := p.natural a b
  swap x y _ _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    rw [p.desc_ob hx, p.desc_ob hy, p.sp_ob hx hy, p.sp_ob hy hx,
      ← arr_swap hx hy, p.desc_arr (hx.swap hy)]
    exact Sym.swap hx hy

theorem desc_unit : p.desc.unit = p.unit := by rfl

theorem desc_split (hx : Fits U X) (hy : Fits U Y) :
    p.desc.split (UP.ob U X) (UP.ob U Y) = p.split X Y :=
  p.sp_ob hx hy
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.PreFun
end
end
end

-- Cat.UP.MapTensor.lean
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
variable {D : ι → Sheet} [∀ i, (D i).Length] (F : ∀ i, (C i).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [Uniform U F]
section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg] [∀ i, (D i).Reg]
variable {K : Type*} [Field K] [∀ i, (C i).Linear K] [∀ i, (D i).Linear K]

instance [∀ i, (F i).Linear K] : (map U F).Linear K where
  sca x _ a := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_sca hx, map_arr F (hx.sca a), map_ob F hx, ← arr_sca (hx.ob F)]
    exact arr_congr (.of_forall fun _ => Map.Linear.sca _ (Map.dom_all ..) a)
end
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (D i).Tensor] [∀ i, (D i).Rectangle] [∀ i, (D i).ProductLength]
section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg] [∀ i, (D i).Reg]
variable [∀ i, (C i).Tag] [∀ i, (D i).Tag]

instance [∀ i, (F i).StrictTag] : (map U F).StrictTag where
  enter x r _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_enter hx, map_arr F (hx.enter r), map_ob F hx, ← arr_enter (hx.ob F)]
    exact arr_congr (.of_forall fun _ => Map.StrictTag.enter _ r (Map.dom_all ..))
end
variable [∀ i, (F i).Sym]

theorem fits_unit : FitsArr U (fun i => (F i).unit) :=
  .of_on (fits_one.ob F) fits_one (.of_forall fun _ => Map.unit_on _)

theorem fits_split (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (F i).split (X i) (Y i)) :=
  .of_on ((hx.mul hy).ob F) ((hx.ob F).mul (hy.ob F)) (.of_forall fun _ => Map.split_on ..)
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (D i).Reg]

instance : (mapPre U F).Sym where
  unit := arr U (fun i => (F i).unit)
  split X Y := arr U (fun i => (F i).split (X i) (Y i))
  unit_on := by
    rw [← ob_one (C := D) (U := U)]
    exact arr_on (.of_forall fun _ => Map.unit_on _)
  split_on hx hy := by
    simp only [mapPre]
    rw [← ob_mul (hx.ob F) (hy.ob F)]
    exact arr_on (.of_forall fun _ => Map.split_on ..)
  unit_iso := arr_iso (fits_unit F) (.of_forall fun _ => Map.iso_unit _)
  split_iso hx hy := arr_iso (fits_split F hx hy)
    (.of_forall fun _ => Map.iso_split _ (Map.dom_all ..) (Map.dom_all ..))
  split_one_mul hx := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_mul (fits_unit F) (hx.ob F).id,
      ← arr_comp ((fits_unit F).mul (hx.ob F).id) (fits_split F fits_one hx)]
    exact arr_congr (.of_forall fun _ => Map.split_one_mul _ (Map.dom_all ..))
  split_mul_one hx := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_mul (hx.ob F).id (fits_unit F),
      ← arr_comp ((hx.ob F).id.mul (fits_unit F)) (fits_split F hx fits_one)]
    exact arr_congr (.of_forall fun _ => Map.split_mul_one _ (Map.dom_all ..))
  split_assoc hx hy hz := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_id (hz.ob F),
      ← arr_mul (fits_split F hx hy) (hz.ob F).id,
      ← arr_mul (hx.ob F).id (fits_split F hy hz),
      ← arr_comp ((fits_split F hx hy).mul (hz.ob F).id) (fits_split F (hx.mul hy) hz),
      ← arr_comp ((hx.ob F).id.mul (fits_split F hy hz)) (fits_split F hx (hy.mul hz))]
    exact arr_congr (.of_forall fun _ => Map.split_assoc _
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..))
  natural hf hg := by
    simp only [mapPre]
    rw [← arr_mul (hf.arr F) (hg.arr F),
      ← arr_comp ((hf.arr F).mul (hg.arr F)) (fits_split F hf.src hg.src),
      ← arr_comp (fits_split F hf.tgt hg.tgt) ((hf.mul hg).arr F)]
    exact arr_congr (.of_forall fun _ => Map.split_nat _
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..))
  swap hx hy := by
    simp only [mapPre]
    rw [← arr_swap (hx.ob F) (hy.ob F),
      ← arr_comp ((hx.ob F).swap (hy.ob F)) (fits_split F hx hy),
      ← arr_comp (fits_split F hy hx) ((hx.swap hy).arr F)]
    exact arr_congr (.of_forall fun _ => Map.split_swap _ (Map.dom_all ..) (Map.dom_all ..))
variable [∀ i, (C i).Reg]

instance : (map U F).Sym := (mapPre U F).descSym

theorem map_unit : (map U F).unit = arr U (fun i => (F i).unit) :=
  (mapPre U F).desc_unit

theorem map_split (hx : Fits U X) (hy : Fits U Y) :
    (map U F).split (ob U X) (ob U Y) = arr U (fun i => (F i).split (X i) (Y i)) :=
  (mapPre U F).desc_split hx hy

instance [∀ i, (F i).StrictMul] : (map U F).StrictMul where
  unit_one := by
    rw [map_unit]
    simp only [Map.StrictMul.unit_one]
    exact arr_one ..
  split_id x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [map_split F hx hy, map_ob F hx, map_ob F hy, ← ob_mul (hx.ob F) (hy.ob F),
      ← arr_id ((hx.ob F).mul (hy.ob F))]
    exact arr_congr (.of_forall fun _ => Map.StrictMul.split_id _ _ (Map.dom_all ..) (Map.dom_all ..))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.PreStrict.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Sheet.Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable (G : D.Map E) (F : C.Map D)
variable [F.Sym] [F.StrictMul] [G.Sym]

theorem comp_unit_strict :
    (G.comp F).unit = G.unit := by
  (focus (rewrite [comp_unit,unit_eq_one F,← id_one,arr_id,comp_id]; rotate_left; exact src_unit G; exact dom_one G; try with_reducible rfl))

theorem comp_split_strict {X Y} (hx : (G.comp F).Dom X) (hy : (G.comp F).Dom Y) :
    (G.comp F).split X Y = G.split (F.ob X) (F.ob Y) := by
  (focus (rewrite [comp_split,F.split_id,arr_id,comp_id]; rotate_left; exact src_split G (F.ob X) (F.ob Y); exact dom_mul G ((comp_dom G F X).mp hx).right ((comp_dom G F Y).mp hy).right; exact ((comp_dom G F X).mp hx).left; exact ((comp_dom G F Y).mp hy).left; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.Constant.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {Z : Sheet} [Z.Length] [Z.Reg]
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} (G : (UP U C).Map D)
variable (F : ∀ i, Z.Map (C i)) [∀ i, (F i).Total] [∀ i, (F i).PP] [Uniform U F]

abbrev constant : Z.Map D := G.comp ((map U F).comp (diag U Z))

theorem constant_ob (X : Z.Ob) :
    (constant G F).ob X = G.ob (ob U (fun i => (F i).ob X)) := by
  rw [constant, Map.comp_ob, Map.comp_ob, diag_ob, map_ob F (.const ..)]

theorem constant_arr (f : Z.Arr) :
    (constant G F).arr f = G.arr (arr U (fun i => (F i).arr f)) := by
  rw [constant, Map.comp_arr, Map.comp_arr, diag_arr, map_arr F (.const ..)]

theorem constant_cut [G.PP] (A : Z.Cut) :
    (constant G F).cut A = G.cut (cut U (fun i => (F i).cut A)) := by
  rw [Map.comp_cut, Map.comp_cut, diag_cut, map_cut F (.const ..)]
variable {G F} (l m : (constant G F).Link)

def constantLink : G.UPLink where
  src i := (F i).ob l.src
  tgt := l.tgt
  fits := (Fits.const U l.src).ob F
  dom := by rw [← map_ob F (.const U l.src)]; exact l.dom.2
  iso := l.iso
  iso_on := by rw [← constant_ob G F]; exact l.iso_on
  isIso := l.isIso

@[simp] theorem src_constantLink : (constantLink l).src = fun i => (F i).ob l.src := rfl

@[simp] theorem tgt_constantLink : (constantLink l).tgt = l.tgt := rfl

@[simp] theorem iso_constantLink : (constantLink l).iso = l.iso := rfl

theorem constantLink_arr {f} (hf : (Sheet.Arr.On f l.src m.src)) :
    (constantLink l).Arr (constantLink m) (fun i => (F i).arr f) (l.arr m f) := by
  refine ⟨.of_forall fun i => (F i).arr_on hf, ?_⟩
  rw [Map.UPLink.arr, ← constant_arr G F]
  rfl

theorem constantLink_cut [G.PP] {A} (ha : A ≤ l.src.full) :
    (constantLink l).Cut (fun i => (F i).cut A) (l.cut A) := by
  have t := (constantLink l).cut_self (.of_forall fun i => (F i).cut_le_fullT ha)
  apply Map.UPLink.cut_of _ t.host
  rw [Map.Link.cut_eq _ t.up_le, ← constant_cut G F]
  exact (l.cut_eq ha).symm
section
variable [∀ i, (F i).StrictAdd]

theorem constantLink_zero : constantLink (0 : (constant G F).Link) = 0 :=
  Map.UPLink.eq_zero (funext fun i => (F i).ob_zero) rfl

theorem constantLink_plus :
    constantLink ((Sheet.HasPlus.plus l m)) = (constantLink l).plus (constantLink m) := by
  apply Map.UPLink.eq_plus (funext fun i => (F i).ob_plusT l.src m.src)
  · have t := constantLink_arr ((Sheet.HasPlus.plus l m)) l (f := l.src.fst m.src) (by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_fstP l.src m.src) (Eq.symm (Map.Link.src_plusP l m)), Ob.tgt_fst l.src m.src⟩)
    rw [Map.Link.arr_fst] at t
    exact t.congr (.of_forall fun i => (F i).arr_fstT ..)
  · have t := constantLink_arr ((Sheet.HasPlus.plus l m)) m (f := l.src.snd m.src) (by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_sndP l.src m.src) (Eq.symm (Map.Link.src_plusP l m)), Ob.tgt_snd l.src m.src⟩)
    rw [Map.Link.arr_snd] at t
    exact t.congr (.of_forall fun i => (F i).arr_sndT ..)
end
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [Z.Tensor] [Z.Rectangle] [Z.ProductLength]
variable [D.Tensor] [G.Sym] [∀ i, (F i).Sym] [∀ i, (F i).StrictMul]

theorem constantLink_one : constantLink (1 : (constant G F).Link) = 1 := by
  apply Map.UPLink.ext (funext fun i => (F i).ob_one)
  rw [iso_constantLink, Map.Link.iso_one, Map.comp_unit_strict]
  exact (Map.Link.iso_one G).symm

theorem constantLink_mul :
    constantLink (l * m) = constantLink l * constantLink m := by
  apply Map.UPLink.ext (funext fun i => (F i).ob_mul
    ((F i).dom_all l.src) ((F i).dom_all m.src))
  rw [iso_constantLink, Map.Link.iso_mul, Map.comp_split_strict _ _ l.dom m.dom,
    Map.comp_ob, Map.comp_ob, diag_ob, diag_ob, map_ob F (.const ..), map_ob F (.const ..)]
  exact (Map.Link.iso_mul (constantLink l).toLink (constantLink m).toLink).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- C03.Clear.Defs.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
variable {W : Coh} {A : W.C.Ob} {X : W.G.Cut}

lemma Clear.reg (h : W.Clear A X) : W.Reg A X := h.toReg

lemma Neutral.clear_iff (h : W.Neutral A) : W.Clear A X ↔ W.Reg A X ∧ W.deg A X = 0 :=
  ⟨fun x => ⟨x.reg, x.eq⟩, fun x => ⟨x.1, h, x.2⟩⟩

lemma Reg.clear_of_nonneg (hx : W.Reg A X) (h : W.Neutral A)
    (h' : 0 ≤ W.deg A X) : W.Clear A X :=
  ⟨hx, h, le_antisymm (h.le hx) h'⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Maps.TotalReflection.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_injT [F.Faithful] (p : f.Par g) : F.arr f = F.arr g ↔ f = g :=
  F.arr_inj p (F.dom_all _) (F.dom_all _)

theorem arr_surjT [F.Full] {g : D.Arr} (t : (Sheet.Arr.On g (F.ob X) (F.ob Y))) :
    ∃ f, ((Sheet.Arr.On f X Y)) ∧ F.arr f = g :=
  F.arr_surj (F.dom_all _) (F.dom_all _) t

theorem arr_liftArrT [F.Full] {g} (t : (Sheet.Arr.On g (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr (F.dom_all _) (F.dom_all _) t

theorem liftArr_arrT [F.Faithful] (s : (Sheet.Arr.On f X Y)) : F.liftArr X Y (F.arr f) = f :=
  F.liftArr_arr (F.dom_all _) (F.dom_all _) s
variable [F.PP]

theorem cut_liftCutT [F.CutSurj] {W} (w : W ≤ (F.ob X).full) : F.cut (F.liftCut X W) = W :=
  F.cut_liftCut (F.dom_all _) w

theorem liftCut_cutT [F.Reflects] (u : U ≤ X.full) : F.liftCut X (F.cut U) = U :=
  F.liftCut_cut (F.dom_all _) u
section
variable [F.CutSurj]

theorem cut_surjT {W : D.Cut} (w : W ≤ (F.ob X).full) : ∃ U, U ≤ X.full ∧ F.cut U = W :=
  F.cut_surj (F.dom_all _) w
end
variable [F.Reflects]

theorem cut_le_cutT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U ≤ F.cut V ↔ U ≤ V :=
  F.cut_le_cut (F.dom_all _) u v

theorem cut_injT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U = F.cut V ↔ U = V :=
  F.cut_inj (F.dom_all _) u v

theorem mono_arr_iffT (f : C.Arr) : (F.arr f).Mono ↔ f.Mono :=
  F.mono_arr_iff (F.dom_all _) (F.dom_all _)

theorem epi_arr_iffT (f : C.Arr) : (F.arr f).Epi ↔ f.Epi :=
  F.epi_arr_iff (F.dom_all _) (F.dom_all _)

theorem iso_arr_iffT (f : C.Arr) : (F.arr f).Iso ↔ f.Iso :=
  F.iso_arr_iff (F.dom_all _) (F.dom_all _)

theorem exact_arr_iffT (m : f.tgt = g.src) : Exact (F.arr f) (F.arr g) ↔ Exact f g :=
  F.exact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arr_iffT (m : f.tgt = g.src) : ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  F.shortExact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C03.Coh.Map.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map

theorem reflects_of_full {C D : Sheet} [C.Ab] (F : C.Map D) [F.Total] [F.PP]
    (h : ∀ X, (F.ob X).full = ⊥ → X.full = ⊥) : F.Reflects := by
  have reflect {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) (e : F.cut U = ⊥) : U = ⊥ := by
    rw [← Ob.full_sub_eq_bot u]
    apply h
    have m := F.mono_arrT (X.mono_incl U)
    have eq := m.src_full_eq_bot
    rw [F.src_arr, Ob.src_incl, ← F.cut_imT, Ob.im_incl u] at eq
    exact eq.mpr e
  constructor
  intro X _ U V u v le
  have eq : (X.proj V).map U = ⊥ := by
    apply reflect ((X.proj V).map_le_full U)
    (focus (rewrite [F.cut_mapT]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Ob.src_proj X V)) (le_refl X.full)); try with_reducible rfl))
    apply le_bot_iff.mp
    apply le_trans ((F.arr (X.proj V)).map_mono le)
    (focus (rewrite [← F.cut_mapT, Ob.map_proj_selfP, F.cut_bot]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Ob.src_proj X V)) (le_refl X.full)); try with_reducible rfl))
  rwa [Arr.map_eq_bot_iff (by exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Ob.src_proj X V)) (le_refl X.full))), Ob.ker_proj v] at eq
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
variable {W V : Coh} (c : W.C.Map V.C) [c.Total] [c.PP]
variable (r : ∀ A, V.r (c.ob A) = W.r A) (d : ∀ A, V.d (c.ob A) = W.d A)
include r d

theorem reflects : c.Reflects := by
  apply c.reflects_of_full
  intro A e
  have t : W.Tor A := by
    rw [Tor, ← r, ← Tor, V.tor_iff, ← V.η.cut_fullT, e, V.η.cut_bot]
  apply t.full_eq_bot
  rw [← d, Coh.d, e, V.charge.zero]

theorem bundle_of_ob {A} (h : V.Bundle (c.ob A)) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U u e
  rw [← Ob.full_sub_eq_bot u]
  have t := (W.tor_sub u).mpr e
  apply t.full_eq_bot
  have b := h.of_mono (c.arr_on (A.incl_on U)) (c.mono_arrT (A.mono_incl U))
  have t' : V.Tor (c.ob (A.sub U)) := (r _).trans t.r_eq
  rw [← d, Coh.d, b.full_eq_bot t', V.charge.zero]
end
namespace Map
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
variable {A B : W.C.Ob} {U D : W.C.Cut} {f : W.C.Arr} {X Y : W.G.Cut}

theorem r (A) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r, F.eta_ob, F.rk]
  rfl

instance length_preserving : F.g.LengthPreserving :=
  .of_rk fun X _ => F.rk X

instance reflects_g : F.g.Reflects :=
  F.g.reflects_of_length

instance reflects_c : F.c.Reflects :=
  reflects F.c F.r F.d

theorem preserves : F.c.Preserves W.charge V.charge :=
  Sheet.Map.Preserves.of_obj fun A _ => F.d A

theorem charge (u : U ≤ A.full) : V.charge (F.c.cut U) = W.charge U :=
  F.preserves (by exact Map.dom_all F.c A) u

theorem charge_gap (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.gap (F.c.cut U) (F.c.cut D) = W.charge.gap U D :=
  F.preserves.gap (by exact Map.dom_all F.c A) u v

theorem charge_d1 (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.d1 (F.c.cut U) (F.c.cut D) = W.charge.d1 U D :=
  congrArg₂ (· + ·) (F.charge_gap u v) (F.charge_gap v u)

theorem len_cut {A : W.G.Ob} (x : X ≤ A.full) : len (F.g.cut X) = len X :=
  F.g.len_cut (by exact Map.dom_all F.g A) x

theorem gap_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    gap (F.g.cut X) (F.g.cut Y) = gap X Y :=
  F.g.gap_cut (by exact Map.dom_all F.g A) x y

theorem dist_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    dist (F.g.cut X) (F.g.cut Y) = dist X Y :=
  F.g.dist_cut (by exact Map.dom_all F.g A) x y

theorem eta_cut (U) : V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  induction U using Cut.induction_sup with
  | single A U u =>
    rw [← Ob.im_incl u, F.c.cut_imT, V.η.cut_imT, F.eta_arr, W.η.cut_imT, F.g.cut_imT]
  | sup U D ih ik =>
    rw [F.c.cut_sup, V.η.cut_sup, ih, ik, W.η.cut_sup, F.g.cut_sup]

theorem tor_iff : V.Tor (F.c.ob A) ↔ W.Tor A := by
  rw [Tor, Tor, F.r]

theorem tor (t : W.Tor A) : V.Tor (F.c.ob A) := F.tor_iff.mpr t

theorem bundle_iff : V.Bundle (F.c.ob A) ↔ W.Bundle A :=
  ⟨bundle_of_ob F.c F.r F.d, F.bundle⟩

theorem saturated_iff (u : U ≤ A.full) :
    V.Saturated (F.c.ob A) (F.c.cut U) ↔ W.Saturated A U := by
  constructor
  · intro h
    refine ⟨u, ?_⟩
    rw [← F.bundle_iff, F.c.ob_quotT u]
    exact h.bundle
  · intro h
    refine ⟨F.c.cut_le_fullT u, ?_⟩
    rw [← F.c.ob_quotT u, F.bundle_iff]
    exact h.bundle

theorem saturated (h : W.Saturated A U) :
    V.Saturated (F.c.ob A) (F.c.cut U) := (F.saturated_iff h.le).mpr h

theorem host (h : W.Host A X) : V.Host (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.bundle h.bundle, ?_⟩
  rw [F.eta_ob]
  exact F.g.cut_le_fullT h.le

theorem reg (h : W.Reg A X) : V.Reg (F.c.ob A) (F.g.cut X) :=
  (F.bundle h.bundle).reg_of_eq (F.c.cut_le_fullT h.sat_le)
    ((F.eta_cut _).trans (congrArg _ h.eta_sat))

theorem cut_sat (h : W.Reg A X) :
    F.c.cut (W.sat A X) = V.sat (F.c.ob A) (F.g.cut X) :=
  ((F.saturated h.saturated).sat_eq (by rw [F.eta_cut, h.eta_sat])).symm

theorem cut_sat_bot (A) : F.c.cut (W.sat A ⊥) = V.sat (F.c.ob A) ⊥ :=
  ((F.saturated (W.saturated_sat_bot A)).sat_eq
    (by rw [F.eta_cut, W.eta_sat_bot, F.g.cut_bot])).symm

theorem deg (h : W.Reg A X) : V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  rw [Coh.deg, ← F.cut_sat h, F.charge h.sat_le, W.charge_sat]

theorem ob_pre (h : W.Reg A X) : F.c.ob (W.pre A X) = V.pre (F.c.ob A) (F.g.cut X) := by
  rw [pre, pre, F.c.ob_subT h.sat_le, F.cut_sat h]

theorem ob_post (h : W.Reg A X) : F.c.ob (W.post A X) = V.post (F.c.ob A) (F.g.cut X) := by
  rw [post, post, F.c.ob_quotT h.sat_le, F.cut_sat h]

theorem arr_inc (h : W.Reg A X) : F.c.arr (W.inc A X) = V.inc (F.c.ob A) (F.g.cut X) := by
  rw [inc, inc, F.c.arr_inclT h.sat_le, F.cut_sat h]

theorem arr_proj (h : W.Reg A X) : F.c.arr (W.proj A X) = V.proj (F.c.ob A) (F.g.cut X) := by
  rw [proj, proj, F.c.arr_projT h.sat_le, F.cut_sat h]

theorem arr_preMap (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.preMap f X Y) = V.preMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  (focus (rewrite [preMap, preMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_subMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem arr_postMap (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.postMap f X Y) = V.postMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  (focus (rewrite [postMap, postMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_quotMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem visible (h : W.Visible A X) : V.Visible (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.host h.toHost, ?_⟩
  have cont := (F.g.lipschitzOn_cut (F.g.dom_all (W.η.ob A))).continuousOn
  let s := {Y | W.Reg A Y}
  have c : ContinuousWithinAt F.g.cut s X :=
    (cont X h.le).mono (fun _ (u : W.Reg A _) => u.le)
  exact c.mem_closure h.mem_closure (fun _ u => F.reg u)
variable {p : W.G.Arr}

theorem eta_arr_lift (h : W.Integral A B p) :
    V.η.arr (F.c.arr (W.lift A B p)) = F.g.arr p := by
  rw [F.eta_arr, h.eta_lift]

theorem integral (h : W.Integral A B p) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.integral (F.bundle h.left) (F.bundle h.right) (by exact Arr.on_iff.mpr ⟨Eq.trans (F.c.src_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (src_lift W A B p)), Eq.trans (F.c.tgt_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (tgt_lift W A B p))⟩) (F.eta_arr_lift h)

theorem arr_lift (h : W.Integral A B p) :
    F.c.arr (W.lift A B p) = V.lift (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  (V.lift_eq (F.bundle h.left) (F.bundle h.right) (by exact Arr.on_iff.mpr ⟨Eq.trans (F.c.src_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (src_lift W A B p)), Eq.trans (F.c.tgt_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (tgt_lift W A B p))⟩) (F.eta_arr_lift h)).symm

theorem isom (h : W.Isom A B p) :
    V.Isom (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.isom (F.bundle h.left) (by exact Arr.on_iff.mpr ⟨Eq.trans (F.c.src_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (src_lift W A B p)), Eq.trans (F.c.tgt_arr (W.lift A B p)) (congrArg (fun x => F.c.5 x) (tgt_lift W A B p))⟩) (F.c.iso_arrT h.iso_lift)
    (F.eta_arr_lift h.toIntegral)

theorem below (h : W.Below A B) : V.Below (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.integral h.toIntegral

theorem arr_incl (h : W.Below A B) :
    F.c.arr (W.incl A B) = V.incl (F.c.ob A) (F.c.ob B) := by
  rw [Coh.incl, Coh.incl, F.arr_lift h.toIntegral, F.g.arr_idT, F.eta_ob]

theorem ob_transport (a : W.Bundle A) (s : p.src = W.η.ob A) (i : p.Iso) :
    F.c.ob (W.transport A p) = V.transport (F.c.ob A) (F.g.arr p) :=
  (F.isom (W.transport_isom a s i)).transport_eq.symm

theorem eta_on (h : (Sheet.Arr.On p (W.η.ob A) (W.η.ob B))) :
    (Sheet.Arr.On (F.g.arr p) (V.η.ob (F.c.ob A)) (V.η.ob (F.c.ob B))) := by
  rw [F.eta_ob, F.eta_ob]
  exact F.g.arr_on h

theorem rational (h : W.Rational A B p) :
    V.Rational (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  refine ⟨F.bundle h.left, F.bundle h.right, F.eta_on h.on, ?_⟩
  rw [← F.c.ob_plusT, ← F.g.cut_graphT]
  exact F.reg h.graph

theorem pole (h : W.Rational A B p) :
    V.pole (F.c.ob A) (F.c.ob B) (F.g.arr p) = W.pole A B p := by
  rw [Coh.pole, Coh.pole, F.d, ← F.c.ob_plusT, ← F.g.cut_graphT, F.deg h.graph]

theorem ob_domain (h : W.Rational A B p) :
    F.c.ob (W.domain A B p) = V.domain (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  have s := h.graph.sat_le
  (focus (rewrite [domain, domain, F.c.ob_subT, F.c.cut_mapT,
    F.cut_sat h.graph, F.c.arr_fstT, F.c.ob_plusT, F.g.cut_graphT]; rotate_left; exact le_trans s (Eq.mpr (congrArg (fun x => (HasPlus.plus A B).full ≤ x.full) (Ob.src_fstP A B)) (le_refl (HasPlus.plus A B).full)); exact le_trans (Arr.map_le_full (A.fst B) (W.sat (HasPlus.plus A B) p.graph)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Ob.tgt_fst A B)) (le_refl A.full)); try with_reducible rfl))

theorem comm (h : W.Comm A B) : V.Comm (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.rational h.toRational

theorem formGap (h : W.Comm A B) :
    V.formGap (F.c.ob A) (F.c.ob B) = W.formGap A B := by
  rw [Coh.formGap, Coh.formGap, F.eta_ob, ← F.g.arr_idT, F.pole h.toRational]

theorem ob_band (h : W.Below A B) :
    F.c.ob (W.band A B) = V.band (F.c.ob A) (F.c.ob B) := by
  (focus (rewrite [band, band, F.c.ob_quotT, F.c.cut_imT, F.arr_incl h]; rotate_left; exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)); try with_reducible rfl))

theorem arr_bandProj (h : W.Below A B) :
    F.c.arr (W.bandProj A B) = V.bandProj (F.c.ob A) (F.c.ob B) := by
  (focus (rewrite [bandProj, bandProj, F.c.arr_projT, F.c.cut_imT, F.arr_incl h]; rotate_left; exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)); try with_reducible rfl))
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Pressure.Strong.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Strong
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V)
  {A : W.C.Ob} {X : W.G.Cut}

theorem P (hA : W.Bundle A)
    {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}
    (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) (t : ℝ) :
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t := by
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.P_reindex_equiv _ (p.map F.g.cut) t e, ← Deg.P_reindex_equiv _ p t e]
  exact F.P_fin hA (p.reindex e) t (hp.reindex _) (fun i => hle _)

theorem pinCost (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full)
    {t s : ℝ} (h : 0 ≤ t + s) :
    (V.D (F.c.ob A)).pinCost (F.g.cut X) t s = (W.D A).pinCost X t s := by
  have : F.g.ClosedSub := ⟨fun _ _ ↦ Map.Total.all _⟩
  have : F.g.LengthPreserving := .of_rk fun _ _ ↦ F.rk _
  rw [Deg.pinCost, Deg.pinCost, F.g.len_cut (Map.Total.all _) hx,
    ← F.P hA (p := .single (t + s) X) (fun _ => h) (fun _ => hx)]
  rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
end
end

-- C03.Strong.Neutral.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Map
open Conjectures.Bsd.SeedC03.Coh.Strong
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W V : Coh} [W.Strict] [V.Strict] {A : W.C.Ob} {s : ℝ}
namespace Map
variable (F : W.Map V)

lemma semi_of (h : V.Semi (F.c.ob A) s) : W.Semi A s where
  bundle := F.bundle_iff.mp h.bundle
  eq := by rw [← F.d, h.eq, F.r]
  le hx := by rw [← F.deg hx, ← F.len_cut hx.le]; exact h.le (F.reg hx)

lemma neutral_of (h : V.Neutral (F.c.ob A)) : W.Neutral A := F.semi_of h
end Map
namespace Strong
variable (F : W.Strong V)

lemma H (h : W.Bundle A) : (V.D (F.c.ob A)).H = (W.D A).H := by
  funext t
  simpa only [Pens.map_empty, Deg.P_empty, neg_neg] using
    F.P h Pens.empty_nonneg (fun i => i.elim) (-t)

lemma slope (h : W.Bundle A) : V.slope (F.c.ob A) = W.slope A :=
  Deg.slope_eq_of_H (F.H h)
variable [V.Metric]

lemma semi (h : W.Semi A s) : V.Semi (F.c.ob A) s where
  bundle := F.bundle h.bundle
  eq := by rw [F.d, F.r]; exact h.eq
  le {X} hx := by
    rw [← sub_nonpos]
    refine ((F.bundle h.bundle).good.score_le_H s hx).trans ?_
    rw [F.H h.bundle]
    unfold Deg.H
    refine csSup_le ?_ ?_
    · exact Set.Nonempty.image _ ⟨_, h.bundle.reg_bot⟩
    · rintro _ ⟨Y, hy, rfl⟩
      exact sub_nonpos.mpr (h.le hy)

lemma semi_iff : V.Semi (F.c.ob A) s ↔ W.Semi A s := ⟨F.semi_of, F.semi⟩

lemma neutral (h : W.Neutral A) : V.Neutral (F.c.ob A) := F.semi h

lemma neutral_iff : V.Neutral (F.c.ob A) ↔ W.Neutral A := F.semi_iff

lemma clear {X} (h : W.Clear A X) : V.Clear (F.c.ob A) (F.g.cut X) where
  toReg := F.reg h.reg
  neutral := F.neutral h.neutral
  eq := (F.deg h.reg).trans h.eq
end Strong
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C04.Lift.RankCone.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {ι : Type*}

structure RankCone (l : Filter ι)
    (L : ι → Type*) [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
    (M : Type*) [RankLat M]
    (r : ι → ℝ := fun _ => 1) where
  lim : (∀ i, L i) → M
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len (x) : Tendsto (fun i => r i * len (x i)) l (𝓝 (len (lim x)))
  lim_bot : lim (fun _ => ⊥) = ⊥
  lim_top : lim (fun _ => ⊤) = ⊤
  lim_inf (x y) : lim (fun i => x i ⊓ y i) = lim x ⊓ lim y
  lim_sup (x y) : lim (fun i => x i ⊔ y i) = lim x ⊔ lim y
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C04.Lift.ValCone.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {ι : Type*}
variable {L : ι → Type*} {M : Type*}
section
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)]
variable [ValLat M] [OrderBot M]

structure ValCone (l : Filter ι) (s : ∀ i, L i) (t : M)
    (R : (∀ i, L i) → M → Prop) (r : ι → ℝ := fun _ => 1) : Prop where
  bot : R ⊥ ⊥
  top : R s t
  src {xs x} : R xs x → ∀ᶠ i in l, xs i ≤ s i
  tgt {xs x} : R xs x → x ≤ t
  sup {xs x ys y} : R xs x → R ys y → R (xs ⊔ ys) (x ⊔ y)
  inf {xs x ys y} : R xs x → R ys y → R (xs ⊓ ys) (x ⊓ y)
  exists_rep {xs} : (∀ᶠ i in l, xs i ≤ s i) → ∃ x, R xs x
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len {xs x} : R xs x → Tendsto (fun i => r i * len (xs i)) l (𝓝 (len x))
end
namespace RankCone
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M]
variable {l : Filter ι} {r : ι → ℝ}
variable (c : RankCone l L M r)

def Rep (xs : ∀ i, L i) (x : M) : Prop := c.lim xs = x

theorem valCone : ValCone l ⊤ ⊤ c.Rep r where
  bot := c.lim_bot
  top := c.lim_top
  src _ := .of_forall fun _ => le_top
  tgt _ := le_top
  sup := by rintro xs _ ys _ rfl rfl; exact c.lim_sup xs ys
  inf := by rintro xs _ ys _ rfl rfl; exact c.lim_inf xs ys
  exists_rep _ := ⟨_, rfl⟩
  nonneg := c.nonneg
  tendsto_len := by rintro xs _ rfl; exact c.tendsto_len xs
end RankCone
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end
