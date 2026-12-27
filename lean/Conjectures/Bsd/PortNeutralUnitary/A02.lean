import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_Cat_FreeUl
import Conjectures.Bsd.PortNeutralUnitary.A01

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.UP.Localization.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP

structure ExtensionData (C D : Sheet) where
  Good : C.Arr → Prop
  id (x) : Good (Ob.id x)
  add {f g} : Good f → Good g → f.Par g → Good (f + g)
  comp {g f} : Good g → Good f → f.tgt = g.src → Good ((Arr.comp g f))
  clear (f : C.Arr) :
    ∃ s, Good s ∧ s.Iso ∧ s.tgt = f.src ∧ Good ((Arr.comp f s))
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr {f} : Good f → (arr f).src = ob f.src
  tgt_arr {f} : Good f → (arr f).tgt = ob f.tgt
  arr_id (x) : arr (Ob.id x) = (ob x).id
  arr_add {f g} : Good f → Good g → f.Par g → arr (f + g) = arr f + arr g
  arr_comp {g f} : Good g → Good f → f.tgt = g.src → arr ((Arr.comp g f)) = (Arr.comp (arr g) (arr f))
  arr_iso {f} : Good f → f.Iso → (arr f).Iso
namespace ExtensionData
open Sheet.Arr
variable {C D : Sheet} (p : ExtensionData C D) {f g : C.Arr}

theorem exists_send (f : C.Arr) :
    ∃ b : D.Arr, ((Arr.On b (p.ob f.src) (p.ob f.tgt))) ∧
      ∀ r, p.Good r → p.Good ((Arr.comp f r)) → r.tgt = f.src →
        (Arr.comp b (p.arr r)) = p.arr ((Arr.comp f r)) := by
  obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
  let b := (Arr.comp (p.arr ((Arr.comp f s))) ((p.arr s).inv))
  have hb : (Arr.On b (p.ob f.src) (p.ob f.tgt)) := by unfold b; exact on_iff.mpr ⟨Eq.trans (src_comp (p.arr (f.comp s)) (p.arr s).inv) (Eq.trans (src_inv (p.arr s)) (Eq.trans (p.tgt_arr hs) (congrArg (fun x => p.6 x) ms))), Eq.trans (tgt_comp (p.arr (f.comp s)) (p.arr s).inv) (Eq.trans (p.tgt_arr hfs) (congrArg (fun x => p.6 x) (tgt_comp f s)))⟩
  have he : (Arr.comp b (p.arr s)) = p.arr ((Arr.comp f s)) := by
    unfold b
    (focus (rewrite [comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (p.src_arr hfs) (congrArg (fun x => p.6 x) (src_comp f s))) (Eq.symm (p.src_arr hs)); exact p.arr_iso hs his; try with_reducible rfl))
  refine ⟨b, hb, ?_⟩
  intro r hr hfr mr
  obtain ⟨u, hu, hiu, mu, hru⟩ := p.clear ((Arr.comp s.inv r))
  change u.tgt = r.src at mu
  let v := (Arr.comp (((Arr.comp s.inv r))) u)
  have hv : p.Good v := hru
  have tv : v.tgt = s.src := tgt_inv s
  have e : (Arr.comp r u) = (Arr.comp s v) := by
    unfold v
    (focus (rewrite [← comp_assoc, ← comp_assoc, his.comp_inv, id_comp]; rotate_left; exact Eq.trans mr (Eq.symm ms); try with_reducible rfl))
  apply (p.arr_iso hu hiu).epi.cancel
  · exact Eq.trans (Eq.trans (p.tgt_arr hu) (congrArg (fun x => p.6 x) mu)) (Eq.symm (Eq.trans (src_comp b (p.arr r)) (p.src_arr hr)))
  · exact Eq.trans (Eq.trans (p.tgt_arr hu) (congrArg (fun x => p.6 x) mu)) (Eq.symm (Eq.trans (p.src_arr hfr) (congrArg (fun x => p.6 x) (src_comp f r))))
  (focus (rewrite [comp_assoc, ← arr_comp, ← arr_comp, comp_assoc f, e, p.arr_comp hs,
    ← comp_assoc, he, ← comp_assoc f, ← arr_comp]; rotate_left; exact hfs; exact hv; exact Eq.trans (Eq.trans (tgt_comp (s.inv.comp r) u) (Eq.trans (tgt_comp s.inv r) (tgt_inv s))) (Eq.symm (src_comp f s)); exact hv; exact Eq.trans (tgt_comp (s.inv.comp r) u) (Eq.trans (tgt_comp s.inv r) (tgt_inv s)); exact hfr; exact hu; exact Eq.trans mu (Eq.symm (src_comp f r)); exact hr; exact hu; exact mu; try with_reducible rfl))

def send (f : C.Arr) : D.Arr := (p.exists_send f).choose

theorem src_send (f : C.Arr) : (p.send f).src = p.ob f.src :=
  (p.exists_send f).choose_spec.1.src

theorem tgt_send (f : C.Arr) : (p.send f).tgt = p.ob f.tgt :=
  (p.exists_send f).choose_spec.1.tgt

theorem send_comp_arr {r} (hr : p.Good r) (hfr : p.Good ((Arr.comp f r)))
    (mr : r.tgt = f.src) :
    (Arr.comp (p.send f) (p.arr r)) = p.arr ((Arr.comp f r)) :=
  (p.exists_send f).choose_spec.2 _ hr hfr mr

theorem send_of (h : p.Good f) : p.send f = p.arr f := by
  have e := p.send_comp_arr (p.id f.src) (p.comp h (p.id _) rfl) rfl
  (focus (rewrite [p.arr_id, comp_id, comp_id] at e; rotate_left; exact Eq.refl f.src; exact src_send p f; try with_reducible rfl))
  exact e

theorem clear_two (f g : C.Arr) :
    ∃ s, p.Good s ∧ s.Iso ∧ s.tgt = f.src ∧ p.Good ((Arr.comp f s)) ∧ p.Good ((Arr.comp g s)) := by
  obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
  obtain ⟨t, ht, hit, mt, hgst⟩ := p.clear ((Arr.comp g s))
  change t.tgt = s.src at mt
  exact ⟨(Arr.comp s t), p.comp hs ht mt, by exact Iso.comp his hit mt, ms, (show p.Good ((Arr.comp (((Arr.comp f s))) t)) from p.comp hfs ht mt), hgst⟩

theorem send_comp (h : f.tgt = g.src) :
    p.send ((Arr.comp g f)) = (Arr.comp (p.send g) (p.send f)) := by
  obtain ⟨s, hs, his, ms, hfs, hgfs⟩ := p.clear_two f ((Arr.comp g f))
  apply (p.arr_iso hs his).epi.cancel
  · exact Eq.trans (Eq.trans (p.tgt_arr hs) (congrArg (fun x => p.6 x) ms)) (Eq.symm (Eq.trans (src_send p (g.comp f)) (congrArg (fun x => p.6 x) (src_comp g f))))
  · exact Eq.trans (Eq.trans (p.tgt_arr hs) (congrArg (fun x => p.6 x) ms)) (Eq.symm (Eq.trans (src_comp (p.send g) (p.send f)) (src_send p f)))
  (focus (rewrite [comp_assoc, send_comp_arr, send_comp_arr]; rotate_left; exact hs; exact hfs; exact ms; exact hs; exact hgfs; exact Eq.trans ms (Eq.symm (src_comp g f)); try with_reducible rfl))
  exact (p.send_comp_arr (f := g) hfs (by exact hgfs) (by exact h)).symm

theorem send_add (h : f.Par g) :
    p.send (f + g) = p.send f + p.send g := by
  obtain ⟨s, hs, his, ms, hfs, hgs⟩ := p.clear_two f g
  have hfg : p.Good ((Arr.comp ((f + g)) s)) := by
    rw [add_comp h]
    exact p.add hfs hgs (by exact par_iff.mpr ⟨Eq.trans (src_comp f s) (Eq.symm (src_comp g s)), Eq.trans (Eq.trans (tgt_comp f s) (par_iff.mp h).right) (Eq.symm (tgt_comp g s))⟩)
  apply (p.arr_iso hs his).epi.cancel
  · exact Eq.trans (Eq.trans (p.tgt_arr hs) (congrArg (fun x => p.6 x) (Eq.trans ms (par_iff.mp h).left))) (Eq.symm (Eq.trans (src_send p (f + g)) (congrArg (fun x => p.6 x) (Eq.trans (src_add f g) (par_iff.mp h).left))))
  · exact Eq.trans (Eq.trans (p.tgt_arr hs) (congrArg (fun x => p.6 x) (Eq.trans ms (par_iff.mp h).left))) (Eq.symm (Eq.trans (src_add (p.send f) (p.send g)) (Eq.trans (src_send p f) (congrArg (fun x => p.6 x) (par_iff.mp h).left))))
  (focus (rewrite [add_comp, send_comp_arr, send_comp_arr, send_comp_arr, add_comp h, arr_add]; rotate_left; exact hfs; exact hgs; exact par_iff.mpr ⟨Eq.trans (src_comp f s) (Eq.symm (src_comp g s)), Eq.trans (Eq.trans (tgt_comp f s) (par_iff.mp h).right) (Eq.symm (tgt_comp g s))⟩; exact hs; exact hgs; exact Eq.trans ms (par_iff.mp h).left; exact hs; exact hfs; exact Eq.trans (Eq.trans ms (par_iff.mp h).left) (Eq.symm (par_iff.mp h).left); exact hs; exact hfg; exact Eq.trans (Eq.trans ms (par_iff.mp h).left) (Eq.symm (Eq.trans (src_add f g) (par_iff.mp h).left)); exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_send p f) (congrArg (fun x => p.6 x) (par_iff.mp h).left)) (Eq.symm (src_send p g)), Eq.trans (Eq.trans (tgt_send p f) (congrArg (fun x => p.6 x) (par_iff.mp h).right)) (Eq.symm (tgt_send p g))⟩; try with_reducible rfl))

theorem extend :
    ∃ F : C.Map D, F.Total ∧ F.ob = p.ob ∧ ∀ f, p.Good f → F.arr f = p.arr f := by
  let F : C.Map D :=
    { Dom := fun _ => True
      dom_zero := trivial
      dom_plus := by intros; trivial
      dom_iso := by intros; trivial
      ob := p.ob
      arr := p.send
      src_arr := p.src_send
      tgt_arr := p.tgt_send
      arr_id' := fun x _ => (p.send_of (p.id x)).trans (p.arr_id x)
      arr_add' := fun _ _ h _ _ => p.send_add h
      arr_comp' := fun _ _ h _ _ _ => p.send_comp h }
  exact ⟨F, ⟨fun _ => trivial⟩, rfl, fun _ => p.send_of⟩
end ExtensionData
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end

-- Cat.UP.Desc.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.Arr

theorem tendsto_ker (hf : FitsArr U f) :
    Tendsto (fun i => len (f i).ker) U (𝓝 (len (arr U f).ker)) := by
  rw [← cut_ker hf]
  exact cut_len hf.ker

theorem tendsto_coker (hf : FitsArr U f) :
    Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((arr U f).tgt.rk - len (arr U f))) := by
  rw [tgt_arr]
  exact (ob_rk hf.tgt).sub (arr_len hf)

theorem arr_mono_iff (hf : FitsArr U f) :
    (arr U f).Mono ↔ Tendsto (fun i => len (f i).ker) U (𝓝 0) := by
  rw [Arr.Mono, ← Cut.len_eq_zero]
  exact ⟨fun e => e ▸ tendsto_ker hf, tendsto_nhds_unique (tendsto_ker hf)⟩

theorem arr_epi_iff (hf : FitsArr U f) :
    (arr U f).Epi ↔ Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0) := by
  rw [epi_iff_len, eq_comm, ← sub_eq_zero]
  exact ⟨fun e => e ▸ tendsto_coker hf, tendsto_nhds_unique (tendsto_coker hf)⟩

theorem Denom.iso (h : Denom U f) : (arr U f).Iso :=
  ⟨(arr_mono_iff h.fits).mpr h.ker, (arr_epi_iff h.fits).mpr h.coker⟩

theorem denom_of_iso (hf : FitsArr U f) (hi : (arr U f).Iso) : Denom U f :=
  ⟨hf, (arr_mono_iff hf).mp hi.1, (arr_epi_iff hf).mp hi.2⟩

theorem arr_iso_iff (hf : FitsArr U f) : (arr U f).Iso ↔ Denom U f :=
  ⟨denom_of_iso hf, Denom.iso⟩
variable [∀ i, (C i).Reg]

omit [UPTheory] in
private theorem fraction_aux {D : Sheet} [D.Length] [D.Ranked]
    {a b : D.Arr} {x y} (ha : (Arr.On a x y)) (hm : b.Mono) (he : b.im = a.graph) :
    ((Arr.comp (x.fst y) b)).Iso ∧ (Arr.comp a ((Arr.comp (x.fst y) b))) = (Arr.comp (x.snd y) b) := by
  constructor
  · apply Epi.iso_of_le
    · rw [epi_iff]
      intro v hv
      change v ∈ x.full at hv
      obtain ⟨z, hz, e⟩ := mem_im.mp (he.symm ▸ ha.mem_graph_apply v)
      exact ⟨z, hz, by rw [comp_apply, e, Ob.fst_zip, Ob.id_apply hv]⟩
    · change b.src.rk ≤ x.rk
      rw [← hm.len_eq, ← Arr.len_im, he, Arr.len_graph, ha.src]
  · refine Arr.ext rfl ha.tgt fun v => ?_
    exact (ha.mem_graph.mp (he ▸ b.apply_mem_im v)).2

theorem exists_fraction (a : (UP U C).Arr) :
    ∃ s f, Denom U s ∧ FitsArr U f ∧ (arr U s).tgt = a.src ∧ (Arr.comp a (arr U s)) = arr U f := by
  obtain ⟨X, hx, ex⟩ := ob_lift a.src
  obtain ⟨Y, hy, ey⟩ := ob_lift a.tgt
  have ha : (Arr.On a (ob U X) (ob U Y)) := ⟨ex.symm, ey.symm⟩
  let Z := fun i => (HasPlus.plus (X i) (Y i))
  have hz : Fits U Z := hx.plus hy
  obtain ⟨A, hA, eA⟩ := cut_lift_on hz (a := a.graph)
    (by unfold Z; rw [ob_plus hx hy]; exact ha.graph_le_full)
  let b := fun i => (Z i).incl (A i)
  have hb : FitsArr U b := hz.incl
  have hm := arr_mono hb (.of_forall fun _ => Ob.mono_incl ..)
  obtain ⟨hi, he⟩ := fraction_aux ha hm
    ((im_arr_incl hz (.of_forall hA)).trans eA)
  refine ⟨_, _, denom_of_iso ((hx.fst hy).comp hb) ?_,
    (hx.snd hy).comp hb, ?_, ?_⟩
  · rw [arr_comp (hx.fst hy) hb, arr_fst hx hy]
    exact hi
  · rw [tgt_arr]
    exact ex
  · rw [arr_comp (hx.fst hy) hb, arr_comp (hx.snd hy) hb,
      arr_fst hx hy, arr_snd hx hy]
    exact he

omit [UPTheory] in
private theorem equalizer_aux {D : Sheet} [D.Reg] {a b : D.Arr} (h : a.Par b) :
    (Arr.comp a ((a-b).src.incl (a-b).ker)) = (Arr.comp b ((a-b).src.incl (a-b).ker)) := by
  refine Arr.ext rfl h.tgt fun v => ?_
  have e := (mem_ker.mp (Ob.incl_apply_mem (a-b).src (a-b).ker v)).2
  rw [Arr.sub_apply h, sub_eq_zero] at e
  exact e

theorem exists_equalizer (hf : FitsArr U f) (hg : FitsArr U g)
    (h : arr U f = arr U g) :
    ∃ s, Denom U s ∧ ∀ᶠ i in (U : Filter ι),
      (s i).tgt = (f i).src ∧ (Arr.comp (f i) (s i)) = (Arr.comp (g i) (s i)) := by
  let d := fun i => f i - g i
  have hd : FitsArr U d := hf.sub
  have e : (arr U d).ker = (arr U d).src.full := by
    unfold d
    rw [arr_sub hf hg, h]
    change (_ + -arr U g).ker = (arr U g).src.full
    rw [Arr.add_neg_arr, Ob.ker_zero]
  let s := fun i => (d i).src.incl (d i).ker
  have hs : FitsArr U s := hd.src.incl
  refine ⟨s, denom_of_iso hs ⟨arr_mono hs (.of_forall fun _ => Ob.mono_incl ..), ?_⟩, ?_⟩
  · have e' : (arr U s).tgt = (arr U d).src := by
      rw [src_arr]
      exact arr_tgt (.of_forall fun _ => Ob.tgt_incl ..)
    rw [Arr.Epi, e', ← e, ← cut_ker hd]
    exact im_arr_incl hd.src (.of_forall fun _ => Arr.ker_le_full _)
  · exact ((arr_par_iff hf hg).mp (h ▸ .refl _)).mono fun i hi =>
      ⟨Ob.tgt_incl (d i).src _, equalizer_aux hi⟩
section
omit [∀ i, (C i).Reg]

def rep (x : (UP U C).Ob) : ∀ i, (C i).Ob := (ob_lift x).choose

theorem fits_rep (x : (UP U C).Ob) : Fits U (rep x) :=
  (ob_lift x).choose_spec.1

@[simp] theorem ob_rep (x : (UP U C).Ob) : ob U (rep x) = x :=
  (ob_lift x).choose_spec.2

theorem rep_ob (hx : Fits U X) :
    ∀ᶠ i in (U : Filter ι), rep (ob U X) i = X i :=
  ob_reflect (fits_rep _) hx (ob_rep _)
end
namespace PreFun
variable {D : Sheet} (p : PreFun U C D) [p.Inverts]

theorem arr_eq_of_eq (hf : FitsArr U f) (hg : FitsArr U g) (e : UP.arr U f = UP.arr U g) :
    p.arr f = p.arr g := by
  obtain ⟨s, hs, h⟩ := exists_equalizer hf hg e
  have hi : (p.arr s).Iso := Inverts.iso hs
  have mf := h.mono fun _ hi => hi.1
  have mg := (mf.and ((arr_par_iff hf hg).mp (e ▸ .refl _))).mono fun _ ⟨hh, hp⟩ =>
    hh.trans hp.src
  apply hi.2.cancel
  · rw [(p.arr_on hs.fits).tgt, (p.arr_on hf).src]
    exact p.ob_congr hs.fits.tgt mf
  · rw [(p.arr_on hs.fits).tgt, (p.arr_on hg).src]
    exact p.ob_congr hs.fits.tgt mg
  · rw [← p.arr_comp hf hs.fits mf, ← p.arr_comp hg hs.fits mg]
    exact p.arr_congr (hf.comp hs.fits) (h.mono fun _ hi => hi.2)

private theorem exists_desc :
    ∃ F : (UP U C).Map D, F.Total ∧
      (∀ X, Fits U X → F.ob (UP.ob U X) = p.ob X) ∧
      ∀ f, FitsArr U f → F.arr (UP.arr U f) = p.arr f := by
  let q := fun x : (UP U C).Ob => p.ob (rep x)
  have hq X (hx : Fits U X) : q (UP.ob U X) = p.ob X :=
    p.ob_congr (fits_rep _) (rep_ob hx)
  let Good := fun a : (UP U C).Arr => ∃ f, FitsArr U f ∧ UP.arr U f = a
  have ex (a : (UP U C).Arr) : ∃ b,
      ∀ f, FitsArr U f → UP.arr U f = a → b = p.arr f := by
    by_cases h : Good a
    · obtain ⟨g, hg, rfl⟩ := h
      exact ⟨p.arr g, fun _ hf e => p.arr_eq_of_eq hg hf e.symm⟩
    exact ⟨(0 : D.Ob).id, fun f hf e => (h ⟨f, hf, e⟩).elim⟩
  let r a := (ex a).choose
  have hr f (hf : FitsArr U f) : r (UP.arr U f) = p.arr f :=
    (ex _).choose_spec f hf rfl
  let R : ExtensionData (UP U C) D := {
    Good := Good
    id x := by
      obtain ⟨X, hx, rfl⟩ := ob_lift x
      exact ⟨_, hx.id, UP.arr_id hx⟩
    add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ -
      exact ⟨_, hf.add, UP.arr_add hf hg⟩
    comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ -
      exact ⟨_, hg.comp hf, UP.arr_comp hg hf⟩
    clear a := by
      obtain ⟨s, f, hs, hf, em, e⟩ := exists_fraction a
      exact ⟨_, ⟨_, hs.fits, rfl⟩, hs.iso, em, ⟨_, hf, e.symm⟩⟩
    ob := q
    arr := r
    src_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, src_arr, hq _ hf.src]
      exact (p.arr_on hf).src
    tgt_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, tgt_arr, hq _ hf.tgt]
      exact (p.arr_on hf).tgt
    arr_id x := by
      obtain ⟨X, hx, rfl⟩ := ob_lift x
      rw [← UP.arr_id hx, hr _ hx.id, hq _ hx]
      exact p.arr_id hx
    arr_add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hp
      rw [hr _ hf, hr _ hg, ← UP.arr_add hf hg, hr _ hf.add]
      exact p.arr_add hf hg ((arr_par_iff hf hg).mp hp)
    arr_comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
      rw [tgt_arr, src_arr] at e
      rw [hr _ hf, hr _ hg, ← UP.arr_comp hg hf, hr _ (hg.comp hf)]
      exact p.arr_comp hg hf (ob_reflect hf.tgt hg.src e)
    arr_iso := by
      rintro _ ⟨f, hf, rfl⟩ hi
      rw [hr _ hf]
      exact Inverts.iso (denom_of_iso hf hi) }
  obtain ⟨F, ht, ho, ha⟩ := R.extend
  exact ⟨F, ht, fun X hx => (congrFun ho _).trans (hq X hx),
    fun f hf => (ha _ ⟨f, hf, rfl⟩).trans (hr f hf)⟩

def desc : (UP U C).Map D := p.exists_desc.choose

instance : p.desc.Total := p.exists_desc.choose_spec.1

theorem desc_ob (hx : Fits U X) : p.desc.ob (UP.ob U X) = p.ob X :=
  p.exists_desc.choose_spec.2.1 _ hx

theorem desc_arr (hf : FitsArr U f) : p.desc.arr (UP.arr U f) = p.arr f :=
  p.exists_desc.choose_spec.2.2 _ hf
end PreFun
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.Maps.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C D E : Sheet}
namespace Map
variable (F : C.Map D)
variable {X Y : C.Ob} {f g : C.Arr}

@[simp] alias src_arrPort := Conjectures.Bsd.SeedC03.Sheet.Map.src_arr

@[simp] alias tgt_arrPort := Conjectures.Bsd.SeedC03.Sheet.Map.tgt_arr

@[simp] alias dom_zeroPort := Conjectures.Bsd.SeedC03.Sheet.Map.dom_zero

@[simp] theorem dom_all [F.Total] (X) : F.Dom X := Total.all X

theorem arr_on (h : (Arr.On f X Y)) : (Arr.On (F.arr f) (F.ob X) (F.ob Y)) := by
  simp [h.src, h.tgt]

theorem arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) := by
  simp [h.src, h.tgt]

theorem arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X d

theorem arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr ((Arr.comp g f)) = (Arr.comp (F.arr g) (F.arr f)) := F.arr_comp' g f m d e k

theorem arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have h := congr_apply (F.arr_add (Par.refl (X.zero Y)) d e) x
  rw [add_zero_arr, add_apply (Par.refl _)] at h
  simpa using h.symm

theorem arr_neg (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr (-f) = -F.arr f := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have p : f.Par (-f) := by simp
  have h := congr_apply (F.arr_add p d e) x
  rw [add_neg_arr, arr_zero F d e, zero_apply, add_apply (F.arr_par p)] at h
  rw [neg_apply]
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem arr_sub (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f - g) = F.arr f - F.arr g := by
  change F.arr (f + -g) = F.arr f + -F.arr g
  rw [F.arr_add (by simp [p.src, p.tgt]) d e,
      F.arr_neg (p.src ▸ d) (p.tgt ▸ e)]

theorem dom_iso_iff (i : f.Iso) : F.Dom f.src ↔ F.Dom f.tgt :=
  ⟨F.dom_iso i, by simpa using F.dom_iso i.inv⟩

theorem iso_arr (i : f.Iso) (d : F.Dom f.src) : (F.arr f).Iso := by
  have e := F.dom_iso i d
  refine ⟨mono_of_left_inv (g := F.arr f.inv) ?_, epi_of_right_inv (g := F.arr f.inv) ?_⟩
  · rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]
  · rw [← arr_comp, i.comp_inv, arr_id F e, tgt_arr] <;> simp [d, e]

theorem arr_inv (i : f.Iso) (d : F.Dom f.src) :
    F.arr f.inv = (F.arr f).inv := by
  have e := F.dom_iso i d
  refine ((F.iso_arr i d).inv_eq_of_left (by simp) ?_).symm
  rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]

theorem full_ob_zero : (F.ob 0).full = ⊥ := by
  have h : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
    refine Arr.ext rfl rfl (fun x => ?_)
    simpa using (0 : C.Ob).id_mem x
  have k := congrArg F.arr h
  rw [arr_id F F.dom_zero, arr_zero F F.dom_zero F.dom_zero] at k
  apply le_bot_iff.mp
  intro x hx
  rw [← id_apply hx, k]
  simp

theorem zero_iso : ((F.ob 0).zero 0).Iso := by
  constructor
  · rw [mono_iff]; simp [full_ob_zero]
  · rw [epi_iff]; simp [full_ob_zero]

def addator (X Y : C.Ob) : D.Arr :=
  (F.arr (X.fst Y)).pair (F.arr (X.snd Y))

@[simp] theorem src_addator (X Y) : (F.addator X Y).src = F.ob ((HasPlus.plus X Y)) := by
  simp [addator]

@[simp] theorem tgt_addator (X Y) : (F.addator X Y).tgt = (HasPlus.plus (F.ob X) (F.ob Y)) := by
  simp [addator] <;> rfl

@[simp] theorem fst_addator (X Y) :
    (Arr.comp ((F.ob X).fst (F.ob Y)) (F.addator X Y)) = F.arr (X.fst Y) := by simp [addator]

@[simp] theorem snd_addator (X Y) :
    (Arr.comp ((F.ob X).snd (F.ob Y)) (F.addator X Y)) = F.arr (X.snd Y) := by simp [addator]

theorem addator_inl (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y) (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inl, arr_id, fst_inl] <;>
      simp [d, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inl, arr_zero, snd_inl] <;>
      simp [d, e, F.dom_plus d e]

theorem addator_inr (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y) (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inr, arr_zero, fst_inr] <;>
      simp [d, e, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inr, arr_id, snd_inr] <;>
      simp [e, F.dom_plus d e]

theorem iso_addator (d : F.Dom X) (e : F.Dom Y) : (F.addator X Y).Iso := by
  let g := (F.arr (X.inl Y)).copair (F.arr (X.inr Y))
  refine ⟨mono_of_left_inv (g := g) ?_, epi_of_right_inv (g := g) ?_⟩
  · rw [src_addator]
    unfold g addator
    rw [copair_pair, ← arr_comp, ← arr_comp, ← arr_add, inl_fst_add_inr_snd, arr_id] <;>
      simp [d, e, F.dom_plus d e]
  · rw [tgt_addator]
    unfold g
    rw [comp_copair _ (by simp), addator_inl F d e, addator_inr F d e, copair_inl_inr]
section StrictAdd
variable [F.StrictAdd]

theorem ob_zero : F.ob 0 = 0 := StrictAdd.zero

theorem arr_fst (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) := StrictAdd.fst X Y d e

theorem arr_snd (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) := StrictAdd.snd X Y d e

theorem addator_eq_id (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y = ((HasPlus.plus (F.ob X) (F.ob Y))).id := by
  rw [addator, arr_fst F d e, arr_snd F d e, pair_fst_snd_id]

theorem ob_plus (d : F.Dom X) (e : F.Dom Y) :
    F.ob ((HasPlus.plus X Y)) = (HasPlus.plus (F.ob X) (F.ob Y)) := by
  simpa using congrArg Arr.src (F.arr_fst d e)

theorem arr_inl (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inl d e

theorem arr_inr (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inr d e
end StrictAdd
end Map

class AdditiveDomain (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P ((HasPlus.plus X Y))
  iso {f : C.Arr} : f.Iso → P f.src → P f.tgt

instance (F : C.Map D) : AdditiveDomain F.Dom :=
  ⟨F.dom_zero, F.dom_plus, F.dom_iso⟩

instance : AdditiveDomain (C := C) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩
namespace Map
section
variable (P : C.Ob → Prop) [AdditiveDomain P]

def inclusion : C.Map C where
  Dom := P
  dom_zero := AdditiveDomain.zero
  dom_plus := AdditiveDomain.plus
  dom_iso := AdditiveDomain.iso
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

@[simp] theorem inclusion_dom (X) : (inclusion P).Dom X ↔ P X := Iff.rfl

@[simp] theorem inclusion_ob (X) : (inclusion P).ob X = X := rfl

@[simp] theorem inclusion_arr (f) : (inclusion P).arr f = f := rfl

instance : (inclusion P).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl
end

abbrev incl (F : C.Map D) : C.Map C := inclusion F.Dom
end Map

abbrev idMap (C : Sheet) : C.Map C := Map.inclusion (fun _ => True)

instance : C.idMap.Total := ⟨fun _ => trivial⟩
namespace Map
variable (G : D.Map E) (F : C.Map D)

def comp : C.Map E where
  Dom X := F.Dom X ∧ G.Dom (F.ob X)
  dom_zero := by
    refine ⟨F.dom_zero, ?_⟩
    simpa using (G.dom_iso_iff F.zero_iso).mpr G.dom_zero
  dom_plus d e := by
    refine ⟨F.dom_plus d.1 e.1, ?_⟩
    have h := G.dom_iso_iff (F.iso_addator d.1 e.1)
    rw [src_addator, tgt_addator] at h
    exact h.mpr (G.dom_plus d.2 e.2)
  dom_iso i d := by
    refine ⟨F.dom_iso i d.1, ?_⟩
    have h := G.dom_iso (F.iso_arr i d.1)
    rw [src_arr, tgt_arr] at h
    exact h d.2
  ob X := G.ob (F.ob X)
  arr f := G.arr (F.arr f)
  src_arr _ := by simp
  tgt_arr _ := by simp
  arr_id' _ d := by rw [F.arr_id d.1, G.arr_id d.2]
  arr_add' _ _ p d e := by
    rw [F.arr_add p d.1 e.1, G.arr_add (F.arr_par p)] <;> simp [d.2, e.2]
  arr_comp' _ _ m d e k := by
    rw [F.arr_comp m d.1 e.1 k.1, G.arr_comp (by simp [m])] <;>
      simp [d.2, e.2, k.2]

@[simp] theorem comp_dom (X) : (G.comp F).Dom X ↔ F.Dom X ∧ G.Dom (F.ob X) := Iff.rfl

@[simp] theorem comp_ob (X) : (G.comp F).ob X = G.ob (F.ob X) := rfl

@[simp] theorem comp_arr (f) : (G.comp F).arr f = G.arr (F.arr f) := rfl

theorem comp_addator {X Y} (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (G.comp F).addator X Y =
      (Arr.comp (G.addator (F.ob X) (F.ob Y)) (G.arr (F.addator X Y))) := by
  refine tgt_plus_ext (tgt_addator ..) (by simp) ?_ ?_
  · rw [fst_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [fst_addator, ← arr_comp, fst_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, d.2]
  · rw [snd_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [snd_addator, ← arr_comp, snd_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, e.2]

instance [F.Total] [G.Total] : (G.comp F).Total := ⟨by simp⟩

instance [F.StrictAdd] [G.StrictAdd] : (G.comp F).StrictAdd where
  zero := by simp [ob_zero]
  fst _ _ d e := by
    rw [comp_arr, F.arr_fst d.1 e.1, G.arr_fst d.2 e.2]
    rfl
  snd _ _ d e := by
    rw [comp_arr, F.arr_snd d.1 e.1, G.arr_snd d.2 e.2]
    rfl
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.Natural.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]

theorem arr_induction {P : (UP U C).Arr → Prop} (a : (UP U C).Arr)
    (base : ∀ f, FitsArr U f → P (arr U f))
    (step : ∀ a s : (UP U C).Arr, s.Iso → s.tgt = a.src → P s → P ((Arr.comp a s)) → P a) :
    P a := by
  obtain ⟨s, f, hs, hf, m, e⟩ := exists_fraction a
  exact step _ _ hs.iso m (base _ hs.fits) (e.symm ▸ base _ hf)
variable {D : Sheet} (F G : (UP U C).Map D) [F.Total] [G.Total]
open Arr

theorem natural_extend
    (η : (UP U C).Ob → D.Arr) (h : ∀ x, (Arr.On (η x) (F.ob x) (G.ob x)))
    (base : ∀ f, FitsArr U f →
      (Arr.comp (G.arr (arr U f)) (η (arr U f).src)) = (Arr.comp (η (arr U f).tgt) (F.arr (arr U f))))
    (a : (UP U C).Arr) :
    (Arr.comp (G.arr a) (η a.src)) = (Arr.comp (η a.tgt) (F.arr a)) := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    apply (F.iso_arr i (by exact Map.dom_all F s.src)).epi.cancel
    · exact Eq.trans (Eq.trans (F.tgt_arr s) (congrArg (fun x => F.5 x) m)) (Eq.symm (Eq.trans (src_comp (G.arr a) (η a.src)) ((fun x => (on_iff.mp (h x)).left) a.src)))
    · exact Eq.trans (Eq.trans (F.tgt_arr s) (congrArg (fun x => F.5 x) m)) (Eq.symm (Eq.trans (src_comp (η a.tgt) (F.arr a)) (F.src_arr a)))
    rw [m] at hs
    (focus (rewrite [comp_assoc, ← hs, ← comp_assoc, ← G.arr_comp, comp_assoc _ (F.arr a),
      ← F.arr_comp]; rotate_left; exact m; exact Map.dom_all F s.src; exact Map.dom_all F s.tgt; exact Map.dom_all F a.tgt; exact m; exact Map.dom_all G s.src; exact Map.dom_all G s.tgt; exact Map.dom_all G a.tgt; try with_reducible rfl))
    exact has

theorem arr_ext
    (h : ∀ x, F.ob x = G.ob x)
    (base : ∀ f, FitsArr U f → F.arr (arr U f) = G.arr (arr U f))
    (a : (UP U C).Arr) :
    F.arr a = G.arr a := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    apply (F.iso_arr i (by exact Map.dom_all F s.src)).epi.cancel
    · exact Eq.trans (Eq.trans (F.tgt_arr s) (Eq.trans (h s.tgt) (congrArg (fun x => G.5 x) m))) (Eq.symm (Eq.trans (F.src_arr a) (h a.src)))
    · exact Eq.trans (Eq.trans (F.tgt_arr s) (Eq.trans (h s.tgt) (congrArg (fun x => G.5 x) m))) (Eq.symm (G.src_arr a))
    (focus (rewrite [← F.arr_comp, hs, ← G.arr_comp]; rotate_left; exact m; exact Map.dom_all G s.src; exact Map.dom_all G s.tgt; exact Map.dom_all G a.tgt; exact m; exact Map.dom_all F s.src; exact Map.dom_all F s.tgt; exact Map.dom_all F a.tgt; try with_reducible rfl))
    exact has
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.Tensor.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} [C.Tensor]
variable {X X' Y Y' Z : C.Ob} {f g h k : C.Arr}

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one

theorem Ob.id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id := Tensor.id_mul ..
namespace Arr

@[simp] theorem src_one : (1 : C.Arr).src = 1 := by rw [← id_one, src_id]

@[simp] theorem tgt_one : (1 : C.Arr).tgt = 1 := by rw [← id_one, tgt_id]

theorem one_on : (Arr.On ((1 : C.Arr)) 1 1) := ⟨src_one, tgt_one⟩

@[simp] theorem iso_one : (1 : C.Arr).Iso := by rw [← id_one]; exact iso_id _

@[simp] theorem epi_one : (1 : C.Arr).Epi := iso_one.epi

@[simp] theorem mono_one : (1 : C.Arr).Mono := iso_one.mono

@[simp] theorem src_mul (f g : C.Arr) : (f*g).src = f.src * g.src := Tensor.src_mul ..

@[simp] theorem tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

theorem On.mul (hf : (Arr.On f X X')) (hg : (Arr.On g Y Y')) :
    (Arr.On (f * g) (X*Y) (X'*Y')) := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

theorem Par.mul (hf : f.Par h) (hg : g.Par k) : (f*g).Par (h*k) := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

@[simp] theorem comp_one (e : f.src = 1) : (Arr.comp f 1) = f := by
  rw [← id_one, comp_id e]

@[simp] theorem one_comp (e : f.tgt = 1) : (Arr.comp 1 f) = f := by
  rw [← id_one, id_comp e]

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    ((Arr.comp f g)) * ((Arr.comp h k)) = (Arr.comp (f * h) (g * k)) :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    ((Arr.comp f g)) * X.id = (Arr.comp (f * X.id) (g * X.id)) := by
  rw [← comp_mul_comp e rfl, comp_id (src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * ((Arr.comp f g)) = (Arr.comp (X.id * f) (X.id * g)) := by
  rw [← comp_mul_comp rfl e, comp_id (src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = (Arr.comp (f * g.tgt.id) (f.src.id * g)) := by
  rw [← comp_mul_comp rfl rfl, comp_id rfl, id_comp rfl]

theorem mul_eq_comp' (f g : C.Arr) :
    f * g = (Arr.comp (f.tgt.id * g) (f * g.src.id)) := by
  rw [← comp_mul_comp rfl rfl, id_comp rfl, comp_id rfl]
end Arr
namespace Ob

theorem swap_on (X Y : C.Ob) : (Arr.On (X.swap Y) (X*Y) (Y*X)) :=
  Tensor.braid_on ..

@[simp] theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X*Y := (swap_on ..).src

@[simp] theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y*X := (swap_on ..).tgt

@[simp] theorem swap_swap (X Y : C.Ob) : (Arr.comp (X.swap Y) (Y.swap X)) = (Y*X).id :=
  Tensor.braid_braid ..

@[simp] theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, src_swap])

@[simp] theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, tgt_swap])

@[simp] theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso := ⟨mono_swap .., epi_swap ..⟩

theorem swap_nat (f g : C.Arr) :
    (Arr.comp (f.tgt.swap g.tgt) (f * g)) = (Arr.comp (g * f) (f.src.swap g.src)) :=
  Tensor.braid_nat ..

theorem swap_nat_on (hf : (Arr.On f X X')) (hg : (Arr.On g Y Y')) :
    (Arr.comp (X'.swap Y') (f * g)) = (Arr.comp (g * f) (X.swap Y)) := by
  rw [← hf.tgt, ← hg.tgt, swap_nat, hf.src, hg.src]

theorem swap_nat_of_tgt (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (X.swap Y) (f * g)) = (Arr.comp (g * f) (f.src.swap g.src)) := by
  rw [← hf, ← hg, swap_nat]

theorem swap_nat_of_src (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (f.tgt.swap g.tgt) (f * g)) = (Arr.comp (g * f) (X.swap Y)) := by
  rw [swap_nat, hf, hg]

theorem swap_conj (f g : C.Arr) :
    (Arr.comp (f.tgt.swap g.tgt) ((Arr.comp (f * g) (g.src.swap f.src)))) = g * f := by
  rw [← comp_assoc, swap_nat, comp_assoc, swap_swap, comp_id (src_mul ..)]

theorem swap_mul_left (X Y Z : C.Ob) :
    (X*Y).swap Z = (Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z)) :=
  Tensor.braid_mul ..

theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y*Z) = (Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id)) := by
  apply (epi_swap (Y*Z) X).cancel (by simp) (by simp [mul_assoc])
  rw [swap_swap, swap_mul_left, comp_assoc,
      ← comp_assoc (X.swap Y * Z.id), ← comp_mul_id, swap_swap, ← id_mul,
      id_comp, ← id_mul_comp, swap_swap, ← id_mul, mul_assoc]
  all_goals simp [mul_assoc]

@[simp] theorem swap_one_left (X : C.Ob) :
    (1 : C.Ob).swap X = X.id := by
  apply (epi_swap 1 X).cancel (by simp) (by simp)
  rw [id_comp (by simp)]
  simpa only [one_mul,id_one,mul_one] using (swap_mul_left 1 1 X).symm

@[simp] theorem swap_one_right (X : C.Ob) :
    X.swap 1 = X.id := by
  simpa only [swap_one_left,comp_id (show (X.swap 1).src = X from by simp),one_mul]
    using swap_swap X 1

theorem swap_braid (X Y Z : C.Ob) :
    (Arr.comp (Y.swap Z * X.id) ((Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id)))) =
      (Arr.comp (Z.id * X.swap Y) ((Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z)))) := by
  rw [← comp_assoc, ← swap_mul_left, swap_nat_of_tgt (by simp) (by simp)]
  rw [src_swap, src_id, swap_mul_left]

theorem Apart.swap (p : X.Apart Y) : X.swap Y = (X*Y).id := p

theorem Apart.eq (p : X.Apart Y) : X*Y = Y*X := by
  simpa using congrArg Arr.tgt p.swap.symm

theorem Apart.commute (p : X.Apart Y) : Commute X Y := p.eq

theorem Apart.symm (p : X.Apart Y) : Y.Apart X := by
  have h := swap_swap X Y
  rwa [p.swap, id_comp (tgt_swap ..)] at h

theorem apart_comm : X.Apart Y ↔ Y.Apart X := ⟨Apart.symm,Apart.symm⟩

@[simp] theorem one_apart (X : C.Ob) : (1 : C.Ob).Apart X := by simp [Apart]

@[simp] theorem apart_one (X : C.Ob) : X.Apart 1 := by simp [Apart]

theorem Apart.mul_left (p : X.Apart Z) (q : Y.Apart Z) : (X*Y).Apart Z := by
  unfold Apart
  rw [swap_mul_left, p.swap, q.swap, ← id_mul, ← id_mul,
      mul_assoc, ← q.eq, id_comp (tgt_id _), mul_assoc]

theorem Apart.mul_right (p : X.Apart Y) (q : X.Apart Z) : X.Apart (Y*Z) :=
  (p.symm.mul_left q.symm).symm

def Central (X : C.Ob) : Prop := ∀ Y, X.Apart Y

@[simp] theorem central_one : (1 : C.Ob).Central := one_apart

theorem Central.mul (p : X.Central) (q : Y.Central) : (X*Y).Central :=
  fun Z => (p Z).mul_left (q Z)
end Ob
namespace Arr

theorem commute_of_apart (s : f.src.Apart g.src) (t : f.tgt.Apart g.tgt) :
    Commute f g := by
  have h := swap_nat f g
  rwa [s.swap,t.swap,id_comp (tgt_mul ..),s.eq,comp_id (src_mul ..)] at h

theorem add_mul_arr (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h := Tensor.add_mul p h

theorem mul_add_arr (h : C.Arr) (p : f.Par g) :
    h * (f + g) = h * f + h * g := by
  apply (mono_swap h.tgt f.tgt).cancel (by simp) (by simp)
  rw [comp_add _ ((Par.refl h).mul p), swap_nat h f,
      swap_nat_of_tgt (f := h) rfl p.symm.tgt,
      swap_nat_of_tgt (g := f+g) rfl (tgt_add ..), add_mul_arr p, add_comp (p.mul (Par.refl h)), src_add, p.src]

@[simp] theorem zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X*f.src).zero (Y*f.tgt) := by
  have e := add_mul_arr (Par.refl (X.zero Y)) f
  rw [add_zero_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e x
  rw [add_apply (Par.refl _)] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

@[simp] theorem mul_zero_arr (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src*X).zero (f.tgt*Y) := by
  rw [← swap_conj, zero_mul_arr]
  simp

@[simp] theorem neg_mul_arr (f g : C.Arr) :
    -f * g = -(f * g) := by
  have p : f.Par (-f) := ⟨rfl,rfl⟩
  have e := add_mul_arr p g
  rw [add_neg_arr, zero_mul_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e.symm x
  rw [add_apply (p.mul (Par.refl g)), zero_apply] at h
  exact add_left_cancel (h.trans (add_neg_cancel _).symm)

@[simp] theorem mul_neg_arr (f g : C.Arr) :
    f * -g = -(f * g) := by
  rw [← swap_conj, neg_mul_arr, neg_comp, comp_neg, src_neg, tgt_neg, swap_conj]

theorem sub_mul_arr (p : f.Par g) (h : C.Arr) :
    (f - g) * h = f * h - g * h := by
  change (f + -g) * h = f * h + -(g * h)
  rw [add_mul_arr (show f.Par (-g) from p), neg_mul_arr]

theorem mul_sub_arr (h : C.Arr) (p : f.Par g) :
    h * (f - g) = h * f - h * g := by
  change h * (f + -g) = h * f + -(h * g)
  rw [mul_add_arr _ (show f.Par (-g) from p), mul_neg_arr]
end Arr
namespace Ob

theorem full_mul_of_bot_left (h : X.full = ⊥) (Y : C.Ob) :
    (X*Y).full = ⊥ := by
  have hx : X.id = X.zero X := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hx, zero_mul_arr, im_zero]

theorem full_mul_of_bot_right (X : C.Ob) (h : Y.full = ⊥) :
    (X*Y).full = ⊥ := by
  have hy : Y.id = Y.zero Y := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hy, mul_zero_arr, im_zero]

@[simp] theorem full_zero_mul (Y : C.Ob) : (0*Y).full = ⊥ :=
  full_mul_of_bot_left full_zero _

@[simp] theorem full_mul_zero (X : C.Ob) : (X*0).full = ⊥ :=
  full_mul_of_bot_right _ full_zero
section
variable [C.Ab] [C.StrictZero]

instance : MonoidWithZero C.Ob where
  zero_mul Y := StrictZero.eq_zero _ (full_zero_mul Y)
  mul_zero X := StrictZero.eq_zero _ (full_mul_zero X)

@[simp] theorem zero_apart (X : C.Ob) : (0 : C.Ob).Apart X := by
  unfold Apart
  refine On.ext (swap_on ..) (by simp) ?_
  intro x hx
  simp at hx
  subst x
  simp

@[simp] theorem apart_zero (X : C.Ob) : X.Apart 0 := (zero_apart X).symm

@[simp] theorem central_zero : (0 : C.Ob).Central := zero_apart
end
section
variable [C.Tag]

theorem enter_on (X : C.Ob) (r : ℝ) : (Arr.On (X.enter r) X (X.tag r)) :=
  Tag.enter_on ..

@[simp] theorem src_enter (X : C.Ob) (r : ℝ) : (X.enter r).src = X :=
  (enter_on ..).src

@[simp] theorem tgt_enter (X : C.Ob) (r : ℝ) : (X.enter r).tgt = X.tag r :=
  (enter_on ..).tgt

@[simp] theorem iso_enter (X : C.Ob) (r : ℝ) : (X.enter r).Iso := Tag.enter_iso ..

@[simp] theorem epi_enter (X : C.Ob) (r : ℝ) : (X.enter r).Epi := (iso_enter ..).epi

@[simp] theorem mono_enter (X : C.Ob) (r : ℝ) : (X.enter r).Mono := (iso_enter ..).mono

theorem tag_apart (X Y : C.Ob) {r s : ℝ} (h : r ≠ s) :
    (X.tag r).Apart (Y.tag s) := Tag.apart X Y h
end
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Tensor.Rectangle.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {f g : C.Arr} {U V W : C.Cut}

theorem Ob.full_one : (1 : C.Ob).full = 1 := Rectangle.full_one

theorem Ob.full_mul (X Y : C.Ob) : (X*Y).full = X.full * Y.full :=
  Rectangle.full_mul ..
namespace Cut

@[simp] theorem bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ := Rectangle.bot_mul _

@[simp] theorem mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ := Rectangle.mul_bot _

theorem sup_mul_cut (U V W : C.Cut) :
    (U ⊔ V) * W = U * W ⊔ V * W := Rectangle.sup_mul ..

theorem mul_sup_cut (U V W : C.Cut) :
    U * (V ⊔ W) = U * V ⊔ U * W := Rectangle.mul_sup ..

instance : MulLeftMono C.Cut :=
  ⟨fun U _ _ h => sup_eq_right.mp ((mul_sup_cut U _ _).symm.trans
    (congrArg (U * ·) (sup_of_le_right h)))⟩

instance : MulRightMono C.Cut :=
  ⟨fun W _ _ h => sup_eq_right.mp ((sup_mul_cut _ _ W).symm.trans
    (congrArg (· * W) (sup_of_le_right h)))⟩

theorem mul_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) : U*V ≤ (X*Y).full :=
  (mul_le_mul' hu hv).trans (full_mul ..).ge

theorem one_le_full : (1 : C.Cut) ≤ (1 : C.Ob).full := full_one.ge

theorem finset_sup_mul {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (V : C.Cut) :
    s.sup U * V = s.sup fun i => U i * V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, sup_mul_cut, ih, Finset.sup_insert]

theorem mul_finset_sup {ι : Type*} (U : C.Cut) (s : Finset ι) (V : ι → C.Cut) :
    U * s.sup V = s.sup fun i => U * V i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, mul_sup_cut, ih, Finset.sup_insert]
end Cut
namespace Arr

theorem map_mul_cut (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U*V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem map_mul_id (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U*V) = f.map U * V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hv]

theorem map_id_mul (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    (X.id * g).map (U*V) = U * g.map V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hu]

theorem mul_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.comap U * g.comap V ≤ (f*g).comap (U*V) := by
  rw [← map_le_iff_le_comap, map_mul_cut (comap_le_full ..) (comap_le_full ..),
      map_comap, map_comap]
  · exact mul_le_mul' inf_le_right inf_le_right
  rw [src_mul]
  exact mul_le_full (comap_le_full ..) (comap_le_full ..)

theorem im_mul (f g : C.Arr) : (f*g).im = f.im * g.im := by
  rw [im, src_mul, full_mul]
  exact map_mul_cut le_rfl le_rfl

theorem Epi.mul_of_rectangle (hf : f.Epi) (hg : g.Epi) : (f*g).Epi := by
  rw [Epi, im_mul, hf.im, hg.im, tgt_mul, full_mul]
end Arr
namespace Ob

omit [C.Rectangle] in
theorem comap_swap (X Y : C.Ob) (U : C.Cut) :
    (X.swap Y).comap U = (Y.swap X).map U := by
  apply ((mono_swap X Y).map_inj (comap_le_full ..)
    ((map_le_full ..).trans (by simp))).mp
  rw [map_comap, ← map_comp, swap_swap, map_id, (epi_swap ..).im, tgt_swap, inf_comm]

theorem map_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (U*V) = V*U :=
  Rectangle.map_swap hu hv

theorem comap_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (V*U) = U*V := by
  rw [comap_swap, map_swap_mul hv hu]

theorem Apart.commute_cut (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Commute U V := by
  have h := map_swap_mul hu hv
  rwa [p.swap, map_id, inf_of_le_left (mul_le_full hu hv)] at h
end Ob
namespace Arr

omit [C.Rectangle] in
theorem swap_map_comap_mul (f g : C.Arr) (U : C.Cut) :
    (f.src.swap g.src).map ((f*g).comap U) =
      (g*f).comap ((f.tgt.swap g.tgt).map U) := by
  rw [← comap_swap, ← comap_swap, ← comap_comp (by simp), ← comap_comp (by simp),
      swap_nat]

omit [C.Rectangle] in
theorem swap_map_ker_mul (f g : C.Arr) :
    (f.src.swap g.src).map (f*g).ker = (g*f).ker := by
  rw [ker, swap_map_comap_mul, map_bot, comap_bot]
end Arr
section
variable [C.FlatRects]

theorem Cut.inf_mul_cut (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V)*W = U*W ⊓ V*W :=
  FlatRects.inf_mul hu hv hw

theorem Cut.mul_inf_cut (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    U*(V ⊓ W) = U*V ⊓ U*W := by
  rw [← map_swap_mul (inf_le_left.trans hv) hu, inf_mul_cut hv hw hu,
      (mono_swap ..).map_inf, map_swap_mul hv hu, map_swap_mul hw hu]
namespace Arr

theorem comap_mul_cut (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U*V) :=
  FlatRects.comap_mul hu hv

theorem mul_comap_cut (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    U * g.comap V = U * g.src.full ⊓ (X.id * g).comap (U*V) := by
  rw [← map_swap_mul (comap_le_full ..) hu, comap_mul_cut hv hu,
      (mono_swap ..).map_inf, map_swap_mul le_rfl hu]
  have h := swap_map_comap_mul g X.id (V*U)
  rw [src_id, tgt_id, map_swap_mul hv hu] at h
  rw [h]

theorem comap_mul_id (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [comap_mul_cut hu le_rfl, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem comap_id_mul (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [mul_comap_cut le_rfl hv, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem ker_mul_id (f : C.Arr) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  rw [ker, ker, ← comap_mul_id bot_le, bot_mul_cut]

theorem ker_id_mul (X : C.Ob) (g : C.Arr) :
    (X.id * g).ker = X.full * g.ker := by
  rw [ker, ker, ← comap_id_mul _ bot_le, mul_bot_cut]
end Arr

theorem biexact_of_flatRects : C.Biexact where
  flat Y _ _ h :=
    ⟨by rw [tgt_mul, src_mul, tgt_id, src_id, h.mid],
     by rw [im_mul, im_id, h.eq, ker_mul_id]⟩
end
section
variable [C.PureRects]

theorem Cut.exchange (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * Y.full ⊓ X.full * V = U*V :=
  PureRects.exchange hu hv

theorem Cut.mul_inf_mul_cut {U' V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ U'*V' = (U ⊓ U') * (V ⊓ V') := by
  rw [← exchange hu hv, ← exchange hu' hv',
      ← exchange (inf_le_left.trans hu) (inf_le_left.trans hv),
      inf_mul_cut hu hu' le_rfl, mul_inf_cut le_rfl hv hv', inf_inf_inf_comm]

theorem Arr.comap_mul_mul (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) = (f*g).ker ⊔ f.comap U * g.comap V := by
  have h : (f*g).map ((f*g).comap (U*V)) =
      (f*g).map (f.comap U * g.comap V) := by
    rw [map_mul_cut (comap_le_full ..) (comap_le_full ..),
        map_comap, map_comap, map_comap, im_mul,
        mul_inf_mul_cut (im_le_full _) hu (im_le_full _) hv]
  have hh : f.comap U * g.comap V ≤ (f*g).src.full := by
    rw [src_mul]; exact mul_le_full (comap_le_full ..) (comap_le_full ..)
  simpa only [comap_map_of_le (ker_le_comap ..) (comap_le_full ..), comap_map,
      inf_of_le_left hh] using congrArg (f*g).comap h
end

theorem inf'_of_local_inf {α β ι : Type*} [SemilatticeInf α] [SemilatticeInf β]
    {T : α} (F : α → β) (h : ∀ x y, x ≤ T → y ≤ T → F (x ⊓ y) = F x ⊓ F y)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α} (hf : ∀ i ∈ s, f i ≤ T) :
    F (s.inf' hs f) = s.inf' hs (fun i => F (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.inf'_singleton, Finset.inf'_singleton]
  | cons i s _ hs ih =>
    have hf' (j) (hj : j ∈ s) := hf j (Finset.mem_cons.mpr (.inr hj))
    rw [Finset.inf'_cons hs, h _ _ (hf i (by simp)), ih hf', Finset.inf'_cons hs]
    obtain ⟨j,hj⟩ := hs
    exact (Finset.inf'_le f hj).trans (hf' j hj)
namespace Cut
variable [C.FlatRects] {ι : Type*} {s : Finset ι}

theorem finset_inf'_mul {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    s.inf' hs U * V = s.inf' hs (fun i => U i * V) :=
  inf'_of_local_inf (· * V) (fun _ _ h k => inf_mul_cut h k hv) hs hu

theorem mul_finset_inf' {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    U * s.inf' hs V = s.inf' hs (fun i => U * V i) :=
  inf'_of_local_inf (U * ·) (fun _ _ h k => mul_inf_cut hu h k) hs hv
end Cut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.Tensor.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
open Arr
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

private theorem rank_one {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] :
    (1 : D.Ob).rk = 1 := by
  rw [Ob.rk, Ob.full_one, ProductLength.len_one]

private theorem rank_prod {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
  unfold Ob.rk
  rw [Ob.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

theorem fits_one : Fits U (C := C) (fun _ => 1) :=
  ⟨1, .of_forall fun _ => rank_one.le⟩

theorem Fits.mul (hx : Fits U X) (hy : Fits U Y) : Fits U (fun i => X i * Y i) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x*y, (hx.and hy).mono fun i h => ?_⟩
  rw [rank_prod]
  exact mul_le_mul h.1 h.2 (Ob.rk_nonneg _) ((Ob.rk_nonneg _).trans h.1)

theorem FitsArr.one : FitsArr U (C := C) (fun _ => 1) :=
  .of_on fits_one fits_one (.of_forall fun _ => Arr.one_on)

theorem FitsArr.mul (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => f i * g i) :=
  .of_on (hf.src.mul hg.src) (hf.tgt.mul hg.tgt)
    (.of_forall fun _ => ⟨Arr.src_mul .., Arr.tgt_mul ..⟩)

theorem Fits.swap (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).swap (Y i)) :=
  .of_on (hx.mul hy) (hy.mul hx) (.of_forall fun _ => Ob.swap_on ..)
namespace Put
variable [Small.{1} ι] [UPTheory]
variable {x y z : (UP U C).Ob}
variable {a b : (UP U C).Arr}

local instance : One (UP U C).Ob := ⟨ob U (fun _ => 1)⟩

local instance : Mul (UP U C).Ob :=
  ⟨fun x y => ob U (fun i => rep x i * rep y i)⟩

theorem unit : ob U (C := C) (fun _ => 1) = 1 := rfl

theorem prod (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => X i * Y i) = ob U X * ob U Y :=
  (ob_congr ((rep_ob hx).and (rep_ob hy) |>.mono fun _ h => congrArg₂ _ h.1 h.2)).symm

local instance : Monoid (UP U C).Ob where
  one_mul x := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← unit, ← prod fits_one hx]
    exact ob_congr (.of_forall fun _ => one_mul _)
  mul_one x := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← unit, ← prod hx fits_one]
    exact ob_congr (.of_forall fun _ => mul_one _)
  mul_assoc x y z := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    obtain ⟨Z, hz, rfl⟩ := ob_lift z
    rw [← prod hx hy, ← prod hy hz, ← prod (hx.mul hy) hz, ← prod hx (hy.mul hz)]
    exact ob_congr (.of_forall fun _ => mul_assoc ..)

theorem arr_prod_on (hf : FitsArr U f) (hg : FitsArr U g) :
    (Arr.On (arr U (fun i => f i * g i)) ((arr U f).src * (arr U g).src) ((arr U f).tgt * (arr U g).tgt)) := by
  rw [src_arr, src_arr, tgt_arr, tgt_arr, ← prod hf.src hg.src, ← prod hf.tgt hg.tgt]
  exact arr_on (.of_forall fun _ => ⟨Arr.src_mul .., Arr.tgt_mul ..⟩)

theorem prod_rank (x y : (UP U C).Ob) : (x*y).rk = x.rk*y.rk := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← prod hx hy]
  refine tendsto_nhds_unique (ob_rk (hx.mul hy)) ?_
  exact ((ob_rk hx).mul (ob_rk hy)).congr (fun _ => (rank_prod ..).symm)

theorem arr_prod_len (hf : FitsArr U f) (hg : FitsArr U g) :
    len (arr U (fun i => f i * g i)) = len (arr U f) * len (arr U g) := by
  refine tendsto_nhds_unique (arr_len (hf.mul hg)) (((arr_len hf).mul (arr_len hg)).congr ?_)
  intro i
  symm
  change len (f i * g i).im = len (f i).im * len (g i).im
  rw [Arr.im_mul]
  exact ProductLength.len_mul (Arr.im_le_full _) (Arr.im_le_full _)

theorem arr_prod_iso (hf : FitsArr U f) (hg : FitsArr U g)
    (hi : (arr U f).Iso) (hj : (arr U g).Iso) :
    (arr U (fun i => f i * g i)).Iso := by
  rw [Arr.Iso, mono_iff_len, epi_iff_len, (arr_prod_on hf hg).src, (arr_prod_on hf hg).tgt,
    prod_rank, prod_rank, arr_prod_len hf hg]
  exact ⟨congrArg₂ _ hi.1.len_eq hj.1.len_eq, congrArg₂ _ hi.2.len_eq hj.2.len_eq⟩

def preR (x : (UP U C).Ob) : PreFun U C (UP U C) where
  ob X := ob U X * x
  arr f := arr U (fun i => f i * (rep x i).id)
  ob_congr _ he := by rw [UP.ob_congr he]
  arr_congr _ he := by
    apply UP.arr_congr
    exact he.mono fun i hi => by rw [hi]
  arr_on hf := by
    have t := arr_prod_on hf (fits_rep x).id
    rw [UP.arr_id (fits_rep x), ob_rep, src_arr, tgt_arr] at t
    exact t
  arr_id {X} hx := by
    simp only [← Ob.id_mul]
    rw [UP.arr_id (hx.mul (fits_rep x)), prod hx (fits_rep x), ob_rep]
  arr_add hf hg hp := by
    rw [← UP.arr_add (hf.mul (fits_rep x).id) (hg.mul (fits_rep x).id)]
    exact UP.arr_congr (hp.mono fun _ hi => add_mul_arr hi _)
  arr_comp hg hf hm := by
    rw [← UP.arr_comp (hg.mul (fits_rep x).id) (hf.mul (fits_rep x).id)]
    exact UP.arr_congr (hm.mono fun _ hi => comp_mul_id hi _)

local instance (x : (UP U C).Ob) : (preR x).Inverts where
  iso h := by
    have e : (arr U (fun i => (rep x i).id)).Iso := by
      rw [arr_id (fits_rep x)]
      exact Ob.iso_id _
    exact arr_prod_iso h.fits (fits_rep x).id h.iso e

def preL (x : (UP U C).Ob) : PreFun U C (UP U C) where
  ob X := x * ob U X
  arr f := arr U (fun i => (rep x i).id * f i)
  ob_congr _ he := by rw [UP.ob_congr he]
  arr_congr _ he := by
    apply UP.arr_congr
    exact he.mono fun i hi => by rw [hi]
  arr_on hf := by
    have t := arr_prod_on (fits_rep x).id hf
    rw [UP.arr_id (fits_rep x), ob_rep, src_arr, tgt_arr] at t
    exact t
  arr_id {X} hx := by
    simp only [← Ob.id_mul]
    rw [UP.arr_id ((fits_rep x).mul hx), prod (fits_rep x) hx, ob_rep]
  arr_add hf hg hp := by
    rw [← UP.arr_add ((fits_rep x).id.mul hf) ((fits_rep x).id.mul hg)]
    exact UP.arr_congr (hp.mono fun _ hi => mul_add_arr _ hi)
  arr_comp hg hf hm := by
    rw [← UP.arr_comp ((fits_rep x).id.mul hg) ((fits_rep x).id.mul hf)]
    exact UP.arr_congr (hm.mono fun _ hi => id_mul_comp _ hi)

local instance (x : (UP U C).Ob) : (preL x).Inverts where
  iso h := by
    have e : (arr U (fun i => (rep x i).id)).Iso := by
      rw [arr_id (fits_rep x)]
      exact Ob.iso_id _
    exact arr_prod_iso (fits_rep x).id h.fits e h.iso
variable [∀ i, (C i).Reg]

abbrev R (x : (UP U C).Ob) := (preR x).desc

theorem R_ob (x y : (UP U C).Ob) : (R x).ob y = y * x := by
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  exact (preR x).desc_ob hy

theorem R_arr (hx : Fits U X) (hf : FitsArr U f) :
    (R (ob U X)).arr (arr U f) = arr U (fun i => f i * (X i).id) := by
  refine ((preR (ob U X)).desc_arr hf).trans ?_
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

abbrev L (x : (UP U C).Ob) := (preL x).desc

theorem L_ob (x y : (UP U C).Ob) : (L x).ob y = x * y := by
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  exact (preL x).desc_ob hy

theorem L_arr (hx : Fits U X) (hf : FitsArr U f) :
    (L (ob U X)).arr (arr U f) = arr U (fun i => (X i).id * f i) := by
  refine ((preL (ob U X)).desc_arr hf).trans ?_
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

local instance : Mul (UP U C).Arr :=
  ⟨fun a b => (Arr.comp ((R b.tgt).arr a) ((L a.src).arr b))⟩

theorem formula (a b : (UP U C).Arr) :
    a * b = (Arr.comp ((R b.tgt).arr a) ((L a.src).arr b)) := rfl

theorem arr_prod (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i * g i) = arr U f * arr U g := by
  rw [formula, src_arr, tgt_arr, R_arr hg.tgt hf, L_arr hf.src hg,
    ← arr_comp (hf.mul hg.tgt.id) (hf.src.id.mul hg)]
  exact arr_congr (.of_forall fun _ => Arr.mul_eq_comp ..)

theorem interchange (a b : (UP U C).Arr) :
    (Arr.comp ((R b.tgt).arr a) ((L a.src).arr b)) =
      (Arr.comp ((L a.tgt).arr b) ((R b.src).arr a)) := by
  refine natural_extend (R b.src) (R b.tgt) (fun x => (L x).arr b)
    (fun _ => by exact on_iff.mpr ⟨Eq.trans (Eq.trans ((L _).src_arr b) (L_ob _ b.src)) (Eq.symm (R_ob b.src _)), Eq.trans (Eq.trans ((L _).tgt_arr b) (L_ob _ b.tgt)) (Eq.symm (R_ob b.tgt _))⟩) ?_ a
  intro f hf
  symm
  refine natural_extend (L (arr U f).src) (L (arr U f).tgt)
    (fun y => (R y).arr (arr U f)) (fun _ => by exact on_iff.mpr ⟨Eq.trans (Eq.trans ((R _).src_arr (arr U f)) (R_ob _ (arr U f).src)) (Eq.symm (L_ob (arr U f).src _)), Eq.trans (Eq.trans ((R _).tgt_arr (arr U f)) (R_ob _ (arr U f).tgt)) (Eq.symm (L_ob (arr U f).tgt _))⟩) ?_ b
  intro g hg
  rw [← formula, ← arr_prod hf hg, src_arr, tgt_arr, R_arr hg.src hf, L_arr hf.tgt hg,
    ← arr_comp (hf.tgt.id.mul hg) (hf.mul hg.src.id)]
  exact arr_congr (.of_forall fun _ => (Arr.mul_eq_comp' ..).symm)

theorem src_prod (a b : (UP U C).Arr) :
    (a * b).src = a.src * b.src := by rw [formula]; exact Eq.trans (src_comp ((R b.tgt).arr a) ((L a.src).arr b)) (Eq.trans ((L a.src).src_arr b) (L_ob a.src b.src))

theorem tgt_prod (a b : (UP U C).Arr) :
    (a * b).tgt = a.tgt * b.tgt := by rw [formula]; exact Eq.trans (tgt_comp ((R b.tgt).arr a) ((L a.src).arr b)) (Eq.trans ((R b.tgt).tgt_arr a) (R_ob b.tgt a.tgt))

theorem iso_prod (ha : a.Iso) (hb : b.Iso) :
    (a * b).Iso := by rw [formula]; exact Iso.comp (Map.iso_arr (R b.tgt) ha (Map.dom_all (R b.tgt) a.src)) (Map.iso_arr (L a.src) hb (Map.dom_all (L a.src) b.src)) (Eq.trans (Eq.trans ((L a.src).tgt_arr b) (L_ob a.src b.tgt)) (Eq.symm (Eq.trans ((R b.tgt).src_arr a) (R_ob b.tgt a.src))))

theorem prod_comp {c d : (UP U C).Arr} (h : a.tgt = c.src) (k : b.tgt = d.src) :
    (Arr.comp (c * d) (a * b)) = ((Arr.comp c a)) * ((Arr.comp d b)) := by
  (focus (rewrite [formula, formula, formula, src_comp, tgt_comp, Map.arr_comp, Map.arr_comp]; rotate_left; exact k; exact Map.dom_all (L a.src) b.src; exact Map.dom_all (L a.src) b.tgt; exact Map.dom_all (L a.src) d.tgt; exact h; exact Map.dom_all (R d.tgt) a.src; exact Map.dom_all (R d.tgt) a.tgt; exact Map.dom_all (R d.tgt) c.tgt; try with_reducible rfl))
  rw [← h, k, comp_assoc, ← comp_assoc ((L _).arr d), ← interchange]
  rfl

theorem prod_add (h : a.Par b) (c : (UP U C).Arr) :
    (a + b)*c = a*c + b*c := by
  (focus (rewrite [formula, formula, formula, src_add, Map.arr_add]; rotate_left; exact par_iff.mpr ⟨(par_iff.mp h).left, (par_iff.mp h).right⟩; exact Map.dom_all (R c.tgt) a.src; exact Map.dom_all (R c.tgt) a.tgt; try with_reducible rfl))
  rw [Arr.add_comp ((R _).arr_par h), h.src]

theorem prod_id (x y : (UP U C).Ob) :
    (x*y).id = x.id * y.id := by
  (focus (rewrite [formula, Ob.src_id, Ob.tgt_id, Map.arr_id, Map.arr_id, R_ob, L_ob, comp_id]; rotate_left; exact Ob.src_id (x * y); exact Map.dom_all (L x) y; exact Map.dom_all (R y) x; try with_reducible rfl))

theorem prod_assoc (a b c : (UP U C).Arr) :
    a*b*c = a*(b*c) := by
  have base {f g h : ∀ i, (C i).Arr}
      (hf : FitsArr U f) (hg : FitsArr U g) (hh : FitsArr U h) :
      arr U f * arr U g * arr U h = arr U f * (arr U g * arr U h) := by
    rw [← arr_prod hf hg, ← arr_prod hg hh, ← arr_prod (hf.mul hg) hh,
      ← arr_prod hf (hg.mul hh)]
    exact arr_congr (.of_forall fun _ => mul_assoc ..)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  obtain ⟨u, h, hu, hh, mu, eu⟩ := exists_fraction c
  apply (iso_prod (iso_prod hs.iso ht.iso) hu.iso).epi.cancel
  · exact Eq.trans (Eq.trans (tgt_prod (arr U s * arr U t) (arr U u)) (Eq.trans (congrArg (fun x => x * (arr U u).tgt) (Eq.trans (tgt_prod (arr U s) (arr U t)) (Eq.trans (congrArg (fun x => x * (arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt)))) (congrArg (fun x => a.src * b.src * x) mu))) (Eq.symm (Eq.trans (src_prod (a * b) c) (congrArg (fun x => x * c.src) (src_prod a b))))
  · rw [base hs.fits ht.fits hu.fits]
    exact Eq.trans (Eq.trans (tgt_prod (arr U s) (arr U t * arr U u)) (Eq.trans (congrArg (fun x => x * (arr U t * arr U u).tgt) ms) (congrArg (fun x => a.src * x) (Eq.trans (tgt_prod (arr U t) (arr U u)) (Eq.trans (congrArg (fun x => x * (arr U u).tgt) mt) (congrArg (fun x => b.src * x) mu)))))) (Eq.symm (Eq.trans (src_prod a (b * c)) (congrArg (fun x => a.src * x) (src_prod b c))))
  (focus (rewrite [prod_comp, prod_comp, base hs.fits ht.fits hu.fits, prod_comp, prod_comp, es, et, eu]; rotate_left; exact mt; exact mu; exact ms; exact Eq.trans (Eq.trans (tgt_prod (arr U t) (arr U u)) (Eq.trans (congrArg (fun x => x * (arr U u).tgt) mt) (congrArg (fun x => b.src * x) mu))) (Eq.symm (src_prod b c)); exact ms; exact mt; exact Eq.trans (Eq.trans (tgt_prod (arr U s) (arr U t)) (Eq.trans (congrArg (fun x => x * (arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt))) (Eq.symm (src_prod a b)); exact mu; try with_reducible rfl))
  exact base hf hg hh

local instance : One (UP U C).Arr := ⟨(1 : (UP U C).Ob).id⟩

theorem one_id : (1 : (UP U C).Arr) = (1 : (UP U C).Ob).id := rfl

theorem arr_unit : arr U (C := C) (fun _ => 1) = 1 := by
  rw [one_id, ← unit, ← arr_id fits_one]
  exact arr_congr (.of_forall fun _ => Ob.id_one.symm)

theorem unit_comp : (Arr.comp ((1 : (UP U C).Arr)) 1) = 1 :=
  Arr.comp_id (f := (1 : (UP U C).Ob).id) rfl

theorem prod_unit (a : (UP U C).Arr) : a * 1 = a := by
  induction a using arr_induction with
  | base f hf =>
    rw [← arr_unit, ← arr_prod hf .one]
    exact arr_congr (.of_forall fun _ => mul_one _)
  | step a s i m hs has =>
    apply i.epi.cancel
    · rw [src_prod, one_id, Ob.src_id, mul_one]
      exact m
    · exact m
    calc
      _ = (Arr.comp (a * 1) (s * 1)) := by rw [hs]
      _ = (Arr.comp a s) := by rw [prod_comp, unit_comp, has] <;> first | exact m | rfl

theorem unit_prod (a : (UP U C).Arr) : 1 * a = a := by
  induction a using arr_induction with
  | base f hf =>
    rw [← arr_unit, ← arr_prod .one hf]
    exact arr_congr (.of_forall fun _ => one_mul _)
  | step a s i m hs has =>
    apply i.epi.cancel
    · rw [src_prod, one_id, Ob.src_id, one_mul]
      exact m
    · exact m
    calc
      _ = (Arr.comp (1 * a) (1 * s)) := by rw [hs]
      _ = (Arr.comp a s) := by rw [prod_comp, unit_comp, has] <;> first | exact m | rfl

local instance : Monoid (UP U C).Arr where
  mul_assoc := prod_assoc
  one_mul := unit_prod
  mul_one := prod_unit

def braid (x y : (UP U C).Ob) : (UP U C).Arr :=
  arr U (fun i => (rep x i).swap (rep y i))

theorem arr_braid (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).swap (Y i)) = braid (ob U X) (ob U Y) :=
  (arr_congr (((rep_ob hx).and (rep_ob hy)).mono fun _ h => congrArg₂ Ob.swap h.1 h.2)).symm

theorem braid_on (x y : (UP U C).Ob) : (Arr.On (braid x y) (x*y) (y*x)) := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← arr_braid hx hy, ← prod hx hy, ← prod hy hx]
  exact arr_on (.of_forall fun _ => Ob.swap_on ..)

theorem braid_braid (x y : (UP U C).Ob) :
    (Arr.comp (braid x y) (braid y x)) = (y*x).id := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [← arr_braid hx hy, ← arr_braid hy hx, ← prod hy hx,
    ← arr_comp (hx.swap hy) (hy.swap hx), ← arr_id (hy.mul hx)]
  exact arr_congr (.of_forall fun _ => Tensor.braid_braid ..)

theorem braid_prod (x y z : (UP U C).Ob) :
    braid (x*y) z = (Arr.comp (braid x z * y.id) (x.id * braid y z)) := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  obtain ⟨Z, hz, rfl⟩ := ob_lift z
  rw [← prod hx hy, ← arr_braid (hx.mul hy) hz, ← arr_braid hx hz,
    ← arr_braid hy hz, ← arr_id hx, ← arr_id hy,
    ← arr_prod (hx.swap hz) hy.id, ← arr_prod hx.id (hy.swap hz),
    ← arr_comp ((hx.swap hz).mul hy.id) (hx.id.mul (hy.swap hz))]
  exact arr_congr (.of_forall fun _ => Tensor.braid_mul ..)

theorem braid_nat (a b : (UP U C).Arr) :
    (Arr.comp (braid a.tgt b.tgt) (a*b)) = (Arr.comp (b*a) (braid a.src b.src)) := by
  let P (a b : (UP U C).Arr) :=
    (Arr.comp (braid a.tgt b.tgt) (a*b)) = (Arr.comp (b*a) (braid a.src b.src))
  have base {f g} (hf : FitsArr U f) (hg : FitsArr U g) : P (arr U f) (arr U g) := by
    unfold P
    rw [tgt_arr, tgt_arr, src_arr, src_arr, ← arr_braid hf.tgt hg.tgt, ← arr_braid hf.src hg.src,
      ← arr_prod hf hg, ← arr_prod hg hf,
      ← arr_comp (hf.tgt.swap hg.tgt) (hf.mul hg), ← arr_comp (hg.mul hf) (hf.src.swap hg.src)]
    exact arr_congr (.of_forall fun _ => Tensor.braid_nat ..)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have hst := base hs.fits ht.fits
  unfold P at hst
  rw [ms, mt] at hst
  apply (iso_prod hs.iso ht.iso).epi.cancel
  · exact Eq.trans (Eq.trans (tgt_prod (arr U s) (arr U t)) (Eq.trans (congrArg (fun x => x * (arr U t).tgt) ms) (congrArg (fun x => a.src * x) mt))) (Eq.symm (Eq.trans (src_comp (braid a.tgt b.tgt) (a * b)) (src_prod a b)))
  · rw [src_comp, (braid_on ..).src, tgt_prod, ms, mt]
  (focus (rewrite [comp_assoc, prod_comp, comp_assoc, hst, ← comp_assoc (b*a), prod_comp]; rotate_left; exact mt; exact ms; exact ms; exact mt; try with_reducible rfl))
  change P ((Arr.comp a (arr U s))) ((Arr.comp b (arr U t)))
  rw [es, et]
  exact base hf hg

abbrev tensor : (UP U C).Tensor where
  braid := braid
  src_mul := src_prod
  tgt_mul := tgt_prod
  id_one := one_id.symm
  id_mul := prod_id
  comp_mul_comp h k := (prod_comp h k).symm
  addMul := prod_add
  braid_on := braid_on
  braid_braid := braid_braid
  braid_nat := braid_nat
  braid_mul := braid_prod
end Put
section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]

instance instTensor : (UP U C).Tensor := Put.tensor

variable (U C) in
@[simp] theorem ob_one : ob U (C := C) (fun _ => 1) = 1 := Put.unit

variable (U C) in
@[simp] theorem arr_one : arr U (C := C) (fun _ => 1) = 1 := Put.arr_unit

theorem ob_mul (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => X i * Y i) = ob U X * ob U Y :=
  Put.prod hx hy

theorem arr_mul (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i * g i) = arr U f * arr U g :=
  Put.arr_prod hf hg

theorem arr_swap (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).swap (Y i)) = (ob U X).swap (ob U Y) :=
  Put.arr_braid hx hy

theorem ob_apart (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (X i).Apart (Y i)) :
    (ob U X).Apart (ob U Y) := by
  rw [Ob.Apart, ← arr_swap hx hy, ← ob_mul hx hy, ← arr_id (hx.mul hy)]
  exact arr_congr h

theorem tensor_unit_rank : (1 : (UP U C).Ob).rk = 1 := by
  rw [← ob_one]
  refine tendsto_nhds_unique (ob_rk fits_one) ?_
  exact tendsto_const_nhds.congr fun _ => rank_one.symm

theorem tensor_length (a b : (UP U C).Arr) :
    len (a*b) = len a * len b := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have h : (arr U s * arr U t).tgt = (a*b).src := by rw [src_mul, tgt_mul, ms, mt]
  have e : (arr U s * arr U t).Epi := (Put.iso_prod hs.iso ht.iso).epi
  rw [← e.len_comp h, ← hs.iso.epi.len_comp ms, ← ht.iso.epi.len_comp mt,
    ← comp_mul_comp ms mt, es, et, ← arr_mul hf hg]
  exact Put.arr_prod_len hf hg
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
