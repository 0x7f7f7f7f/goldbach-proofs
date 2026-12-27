import Conjectures.Bsd.PortNeutralUnitary.A53

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C09.Chart.Tight.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Arr.On
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet} {f g : G.Arr}
namespace Sheet.Arr.On
variable {X Y Z : G.Ob}

theorem graph_comp_map (hg : (Sheet.Arr.On g Y Z)) (hf : (Sheet.Arr.On f X Y)) :
    ((Sheet.Arr.comp g f)).graph = ((Sheet.HasPlus.plus X.id g)).map f.graph := by
  (focus (rewrite [graph, graph, ← im_comp, plus_pair, id_comp, src_comp]; rotate_left; exact Eq.trans (tgt_id f.src) (on_iff.mp hf).left; exact Eq.trans (Eq.trans (tgt_id f.src) (on_iff.mp hf).left) (Eq.symm (src_id X)); exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).left); try with_reducible rfl))

theorem graph_comp_comap (hg : (Sheet.Arr.On g Y Z)) (hf : (Sheet.Arr.On f X Y)) :
    ((Sheet.Arr.comp g f)).graph = ((Sheet.HasPlus.plus f Z.id)).comap g.graph := by
  have on : (Sheet.Arr.On ((Sheet.Arr.comp g f)) X Z) := by exact on_iff.mpr ⟨Eq.trans (src_comp g f) (on_iff.mp hf).left, Eq.trans (tgt_comp g f) (on_iff.mp hg).right⟩
  refine Cut.ext_zip on.graph_le_full (by exact le_trans (comap_le_full (HasPlus.plus f Z.id) g.graph) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus X Z).full) (Eq.trans (src_plusP f Z.id) (Eq.trans (congrArg (fun x => HasPlus.plus x Z.id.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (src_id Z))))) (le_refl (HasPlus.plus X Z).full))) ?_
  intro x hx y hy
  have hi : (Sheet.Arr.On Z.id Z Z) := by exact on_iff.mpr ⟨src_id Z, tgt_id Z⟩
  rw [on.zip_mem_graph hy, comp_apply, mem_comap, and_iff_right (by exact Cut.wt_mem (zip_memP X Z x y) (Eq.mpr (congrArg (fun x => (HasPlus.plus X Z).full ≤ x.full) (Eq.trans (src_plusP f Z.id) (Eq.trans (congrArg (fun x => HasPlus.plus x Z.id.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (src_id Z))))) (le_refl (HasPlus.plus X Z).full))), hf.plus_zip hi,
    id_apply hy, hg.zip_mem_graph hy]
end Sheet.Arr.On
namespace Chart
variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F}
section Post

theorem Rational.rational_post (hg : c.Rational B C g) (hc : c.Law)
    (m : g.Mono) (tgt : f.tgt = S.η B) :
    c.Rational A C ((Sheet.Arr.comp g f)) ↔ c.Rational A B f := by
  refine ⟨fun h => ?_, hg.comp hc⟩
  have on : (Sheet.Arr.On f (S.η A) (S.η B)) := ⟨h.on.src, tgt⟩
  refine ⟨h.ok_src, hg.ok_src, on, ?_⟩
  have hr := (hc.integral_id h.ok_src).toRational.plus hc hg
  rw [← hr.reg_map_mono hc ((iso_id _).mono.plus m)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← hg.on.graph_comp_map on]
  exact h.reg
namespace Tight
variable (hg : c.Tight B C g) (hc : c.Law) (m : g.Mono)
include hg hc m

theorem pole_post_eq (hf : c.Rational A B f) :
    c.pole A C ((Sheet.Arr.comp g f)) = c.pole A B f := by
  have hr := (hc.isom_id hf.ok_src).toTight.plus hc hg
  rw [pole, hg.on.graph_comp_map hf.on, hr.deg_map_mono hc ((iso_id _).mono.plus m) hf.reg]
  rfl

theorem integral_post (tgt : f.tgt = S.η B) :
    c.Integral A C ((Sheet.Arr.comp g f)) ↔ c.Integral A B f := by
  refine ⟨fun h => ?_, hg.toIntegral.comp hc⟩
  have hf := (hg.rational_post hc m tgt).mp h.toRational
  exact ⟨hf, (hg.pole_post_eq hc m hf).symm.trans h.pole_eq⟩

private theorem ker_im_post (hf : c.Rational A B f) :
    c.deg A ((Sheet.Arr.comp g f)).ker + c.deg C ((Sheet.Arr.comp g f)).im = c.deg A f.ker + c.deg B f.im := by
  have := hg.on
  have := hf.on
  (focus (rewrite [ker_comp, m.ker, im_comp, hg.deg_map_mono hc m (hf.im hc)]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp this).right (Eq.symm (on_iff.mp this_1).left)); try with_reducible rfl))
  rfl

theorem comp_mono (hf : c.Tight A B f) :
    c.Tight A C ((Sheet.Arr.comp g f)) :=
  ⟨hg.toIntegral.comp hc hf.toIntegral, (hg.ker_im_post hc m hf.toRational).trans hf.deg_ker_im⟩

theorem tight_post (tgt : f.tgt = S.η B) :
    c.Tight A C ((Sheet.Arr.comp g f)) ↔ c.Tight A B f := by
  refine ⟨fun h => ?_, hg.comp_mono hc m⟩
  have hf := (hg.integral_post hc m tgt).mp h.toIntegral
  exact ⟨hf, (hg.ker_im_post hc m hf.toRational).symm.trans h.deg_ker_im⟩
end Tight
end Post
section Pre

theorem Rational.rational_pre (hf : c.Rational A B f) (hc : c.Law)
    (e : f.Epi) (src : g.src = S.η B) :
    c.Rational A C ((Sheet.Arr.comp g f)) ↔ c.Rational B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf⟩
  have on : (Sheet.Arr.On g (S.η B) (S.η C)) := ⟨src, h.on.tgt⟩
  refine ⟨hf.ok_tgt, h.ok_tgt, on, ?_⟩
  have hr := hf.plus hc (hc.integral_id h.ok_tgt).toRational
  rw [← hr.reg_comap_epi hc (e.plus (iso_id _).epi)
    (by rw [S.eta_plus]; exact on.graph_le_full), ← on.graph_comp_comap hf.on]
  exact h.reg
namespace Tight
variable (hf : c.Tight A B f) (hc : c.Law) (e : f.Epi)
include hf hc e

theorem pole_pre_eq (hg : c.Rational B C g) :
    c.pole A C ((Sheet.Arr.comp g f)) = c.pole B C g := by
  have hr := hf.plus hc (hc.isom_id hg.ok_tgt).toTight
  have ep := e.plus (iso_id (S.η C)).epi
  rw [pole, pole, hg.on.graph_comp_comap hf.on, hr.deg_comap_epi hc ep hg.reg,
    hr.deg_ker_epi ep, hc.d_plus hf.ok_src hg.ok_tgt, hc.d_plus hf.ok_tgt hg.ok_tgt]
  abel

theorem integral_pre (src : g.src = S.η B) :
    c.Integral A C ((Sheet.Arr.comp g f)) ↔ c.Integral B C g := by
  refine ⟨fun h => ?_, fun hg => hg.comp hc hf.toIntegral⟩
  have hg := (hf.rational_pre hc e src).mp h.toRational
  exact ⟨hg, (hf.pole_pre_eq hc e hg).symm.trans h.pole_eq⟩

private theorem ker_im_pre (hg : c.Rational B C g) :
    c.deg A ((Sheet.Arr.comp g f)).ker + c.deg C ((Sheet.Arr.comp g f)).im = c.d A ↔
      c.deg B g.ker + c.deg C g.im = c.d B := by
  have := hg.on
  have := hf.on
  (focus (rewrite [ker_comp, hf.deg_comap_epi hc e (hg.ker hc), hf.deg_ker_epi e, im_comp, e.im, map_full]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp this_1).left (Eq.symm (on_iff.mp this).right)); (expose_names; exact Eq.trans (on_iff.mp this).right (Eq.symm (on_iff.mp this_1).left)); try with_reducible rfl))
  constructor <;> intro h <;> linear_combination h

theorem tight_pre (src : g.src = S.η B) :
    c.Tight A C ((Sheet.Arr.comp g f)) ↔ c.Tight B C g := by
  constructor
  · intro h
    have hg := (hf.integral_pre hc e src).mp h.toIntegral
    exact ⟨hg, (hf.ker_im_pre hc e hg.toRational).mp h.deg_ker_im⟩
  · intro hg
    exact ⟨hg.toIntegral.comp hc hf.toIntegral,
      (hf.ker_im_pre hc e hg.toRational).mpr hg.deg_ker_im⟩
end Tight

theorem Tight.comp_epi (hg : c.Tight B C g) (hc : c.Law) (hf : c.Tight A B f)
    (e : f.Epi) :
    c.Tight A C ((Sheet.Arr.comp g f)) :=
  (hf.tight_pre hc e hg.on.src).mpr hg
end Pre
section Equivalence
variable {X Y : G.Ob}

theorem Isom.symm (e : c.Isom A B X.id) (hc : c.Law) :
    c.Isom B A X.id := by
  have h : X.id.inv = X.id := X.iso_id.inv_eq_of_left rfl (comp_id rfl)
  exact h ▸ e.inv hc

theorem Rational.change_tgt (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Rational A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toRational.comp hc hf

theorem Rational.change_src (hf : c.Rational A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Rational C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toRational

theorem Integral.change_tgt (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Integral A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.toIntegral.comp hc hf

theorem Integral.change_src (hf : c.Integral A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Integral C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc).toIntegral

theorem Tight.change_tgt (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Tight A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp_mono hc e.iso.mono hf

theorem Tight.change_src (hf : c.Tight A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Tight C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp_epi hc (e.symm hc).toTight (iso_id _).epi

theorem Isom.change_tgt (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom B C X.id) :
    c.Isom A C f := by
  have eq : X = S.η B := e.on.src
  exact id_comp (hf.on.tgt.trans eq.symm) ▸ e.comp hc hf

theorem Isom.change_src (hf : c.Isom A B f) (hc : c.Law)
    (e : c.Isom A C X.id) :
    c.Isom C B f := by
  have eq : X = S.η A := e.on.src
  refine comp_id (hf.on.src.trans eq.symm) ▸ ?_
  exact hf.comp hc (e.symm hc)

theorem Tight.isom_src (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight C B f)
    (m : f.Mono) (x : f.src = X) :
    c.Isom A C X.id := by
  refine ⟨(hf'.tight_post hc m (show X = _ from x.symm.trans hf'.on.src)).mp ?_, iso_id X⟩
  rw [comp_id x]
  exact hf

theorem Tight.isom_tgt (hf : c.Tight A B f) (hc : c.Law) (hf' : c.Tight A C f)
    (e : f.Epi) (x : f.tgt = X) :
    c.Isom B C X.id := by
  refine ⟨(hf.tight_pre hc e (show X = _ from x.symm.trans hf.on.tgt)).mp ?_, iso_id X⟩
  rw [id_comp x]
  exact hf'
end Equivalence
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C09.Chart.Slice.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet Sheet.Arr Sheet.Ob
variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B C D : S.F}
  {s t u : G.Slice} {f g : G.Arr} {X : G.Cut}
namespace Sliced
variable (hs : c.Sliced A s B)
include hs

theorem host : s.host = S.η A :=
  let ⟨_, hi, _⟩ := hs.tight
  hs.valid.i.tgt.symm.trans hi.on.tgt

theorem obj : s.obj = S.η B :=
  let ⟨_, _, hp⟩ := hs.tight
  hs.valid.p.tgt.symm.trans hp.on.tgt

theorem ok_src : S.Ok A :=
  let ⟨_, hi, _⟩ := hs.tight
  hi.ok_tgt

theorem ok_tgt : S.Ok B :=
  let ⟨_, _, hp⟩ := hs.tight
  hp.ok_tgt
variable (hc : c.Law)
include hc

theorem hi : c.Reg A s.hi :=
  let ⟨_, hi, _⟩ := hs.tight
  hi.im hc

theorem pull (hx : c.Reg B X) : c.Reg A (s.pull X) :=
  let ⟨_, hi, hp⟩ := hs.tight
  hi.map hc (hp.comap hc hx)

theorem push (hx : c.Reg A X) : c.Reg B (s.push X) :=
  let ⟨_, hi, hp⟩ := hs.tight
  hp.map hc (hi.comap hc hx)

theorem lo : c.Reg A s.lo :=
  hs.pull hc (hc.bot hs.ok_tgt)

theorem ok : c.SliceOK A s :=
  ⟨hs.valid, hs.host, hs.lo hc, hs.hi hc⟩

theorem pull_iff (le : X ≤ s.obj.full) :
    c.Reg A (s.pull X) ↔ c.Reg B X :=
  ⟨fun h => hs.valid.push_pull le ▸ hs.push hc h, hs.pull hc⟩

theorem push_iff (lo : s.lo ≤ X) (hi : X ≤ s.hi) :
    c.Reg B (s.push X) ↔ c.Reg A X :=
  ⟨fun h => hs.valid.pull_push lo hi ▸ hs.pull hc h, hs.push hc⟩

theorem deg_pull (hx : c.Reg B X) :
    c.deg A (s.pull X) = c.deg A s.lo + c.deg B X := by
  obtain ⟨_, hi, hp⟩ := hs.tight
  rw [Slice.pull, s.lo_eq, hi.deg_map_mono hc hs.valid.mono (hp.comap hc hx),
    hi.deg_map_mono hc hs.valid.mono (hp.ker hc)]
  exact hp.deg_comap_epi hc hs.valid.epi hx

theorem deg (hx : c.Reg B X) :
    c.deg B X = c.deg A (s.pull X) - c.deg A s.lo := by
  rw [hs.deg_pull hc hx, add_sub_cancel_left]

theorem deg_push (hx : c.Reg A X) (lo : s.lo ≤ X) (hi : X ≤ s.hi) :
    c.deg B (s.push X) = c.deg A X - c.deg A s.lo := by
  rw [hs.deg hc (hs.push hc hx), hs.valid.pull_push lo hi]

theorem d_eq :
    c.d B = c.deg A s.hi - c.deg A s.lo := by
  rw [d, hs.deg hc (hc.full hs.ok_tgt), ← hs.obj, hs.valid.pull_full]

theorem sliced : (c.D A).Sliced s (c.D B) where
  valid := hs.valid
  lo := hs.lo hc
  hi := hs.hi hc
  reg X := ⟨fun h => ⟨by rw [hs.obj]; exact hc.le h, hs.pull hc h⟩,
    fun h => (hs.pull_iff hc h.1).mp h.2⟩
  deg := hs.deg hc

theorem change_tgt {Z : G.Ob} (e : c.Isom B D Z.id) :
    c.Sliced A s D :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid, _, hi, hp.change_tgt hc e⟩

theorem change_src {Z : G.Ob} (e : c.Isom A C Z.id) :
    c.Sliced C s B :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid, _, hi.change_tgt hc e, hp⟩

theorem plus (ht : c.Sliced C t D) :
    c.Sliced (S.plus A C) ((Sheet.HasPlus.plus s t)) (S.plus B D) :=
  let ⟨_, hi, hp⟩ := hs.tight
  let ⟨_, hi', hp'⟩ := ht.tight
  ⟨hs.valid.plus ht.valid, _, hi.plus hc hi', hp.plus hc hp'⟩

theorem tight_p {M : S.F} (hi : c.Tight M A s.i) :
    c.Tight M B s.p := by
  obtain ⟨_, hi', hp'⟩ := hs.tight
  exact hp'.change_src hc (hi'.isom_src hc hi hs.valid.mono rfl)
section
variable (ht : c.Sliced C t D)
include ht

private theorem over_aux (w : s.Over t f g) (hf : c.Rational A C f) :
    c.Rational B D g ∧ c.pole B D g ≤ c.pole A C f := by
  obtain ⟨M, hi, hp⟩ := hs.tight
  obtain ⟨N, hj, hq⟩ := ht.tight
  obtain ⟨k, on, wi, wp⟩ := w.sq
  have hk : c.Rational M N k := by
    have tgt := on.tgt.trans (ht.valid.i.src.symm.trans hj.on.src)
    rw [← hj.rational_post hc ht.valid.mono tgt, ← wi]
    exact hf.comp hc hi.toRational
  have hg : c.Rational B D g := by
    rw [← hp.rational_pre hc hs.valid.epi (w.obj.src.trans hs.obj), wp]
    exact hq.toRational.comp hc hk
  refine ⟨hg, ?_⟩
  rw [← hp.pole_pre_eq hc hs.valid.epi hg, wp]
  apply (hk.pole_post hc hq.toIntegral).trans
  rw [← hj.pole_post_eq hc ht.valid.mono hk, ← wi]
  exact hf.pole_pre hc hi.toIntegral

theorem rational (w : s.Over t f g) (hf : c.Rational A C f) :
    c.Rational B D g :=
  (hs.over_aux hc ht w hf).1

theorem pole_le (w : s.Over t f g) (hf : c.Rational A C f) :
    c.pole B D g ≤ c.pole A C f :=
  (hs.over_aux hc ht w hf).2

theorem integral (w : s.Over t f g) (hf : c.Integral A C f) :
    c.Integral B D g :=
  let ⟨r,le⟩ := hs.over_aux hc ht w hf.toRational
  r.integral_of_nonpos hc (le.trans_eq hf.pole_eq)

theorem tight_iff (w : s.Over t f g) (hf : c.Integral A C f) :
    c.Tight B D g ↔
      c.deg A s.hi + c.deg C t.lo =
        c.deg A (s.hi ⊓ f.comap t.lo) + c.deg C (f.map s.hi ⊔ t.lo) := by
  have hg := hs.integral hc ht w hf
  rw [show c.Tight B D g ↔ _ from ⟨Tight.deg_ker_im, (⟨hg, ·⟩)⟩,
    hs.deg hc (hg.ker hc), ht.deg hc (hg.im hc), hs.d_eq hc,
    w.pull_ker, w.pull_im, inf_comm]
  constructor <;> intro h <;> linear_combination -h

theorem tight_of_le (w : s.Over t f g) (hf : c.Tight A C f)
    (ker : f.ker ≤ s.hi) (lo : t.lo ≤ f.map s.hi) :
    c.Tight B D g := by
  have le : f.comap t.lo ≤ s.hi := (f.comap_mono lo).trans_eq
    (comap_map_of_le ker (w.arr.src.symm ▸ hs.valid.hi_le))
  rw [hs.tight_iff hc ht w hf.toIntegral, sup_eq_left.mpr lo, inf_eq_right.mpr le,
    hf.deg_map hc (hs.hi hc) ker, hf.deg_comap hc (ht.lo hc) (lo.trans (map_le_im ..))]
  abel

theorem isom (w : s.Over t f g) (hf : c.Isom A C f)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    c.Isom B D g :=
  ⟨hs.tight_of_le hc ht w hf.toTight (by rw [hf.iso.mono.ker]; exact bot_le)
    (by rw [hi]; exact t.lo_le_hi), w.iso hf.iso.mono lo hi⟩
end
section
variable (ht : c.Sliced A t D) {Z : G.Ob}
include ht

theorem integral_id (w : s.Over t Z.id g) : c.Integral B D g := by
  apply hs.integral hc ht w
  rw [w.host_src, hs.host]
  exact hc.integral_id hs.ok_src

theorem tight_id (w : s.Over t Z.id g) (le : t.lo ≤ s.hi) :
    c.Tight B D g := by
  apply hs.tight_of_le hc ht w
  · rw [w.host_src, hs.host]
    exact (hc.isom_id hs.ok_src).toTight
  · rw [ker_id]; exact bot_le
  · rwa [map_id, w.host_src, inf_eq_left.mpr hs.valid.hi_le]

theorem isom_id (w : s.Over t Z.id g) (lo : s.lo = t.lo) (hi : s.hi = t.hi) :
    c.Isom B D g :=
  ⟨hs.tight_id hc ht w (lo ▸ s.lo_le_hi), w.iso_id lo hi⟩

theorem isom_same (e : s.Same t) :
    c.Isom B D s.obj.id :=
  hs.isom_id hc ht e.passesOver e.lo e.hi
end

theorem unique (ht : c.Sliced A s D) :
    c.Isom B D s.obj.id :=
  hs.isom_same hc ht hs.valid.same
end Sliced
namespace Law
variable (hc : c.Law)
include hc

theorem sliced_whole (oa : S.Ok A) :
    c.Sliced A (S.η A).whole A :=
  ⟨valid_whole _, A, (hc.isom_id oa).toTight, (hc.isom_id oa).toTight⟩

theorem sliced_iff (v : s.Valid) {M} (hi : c.Tight M A s.i) :
    c.Sliced A s B ↔ c.Tight M B s.p :=
  ⟨fun hs => hs.tight_p hc hi, fun hp => ⟨v, M, hi, hp⟩⟩

theorem sliced (v : s.Valid) {M} (hi : c.Tight M A s.i)
    (hp : c.Integral M B s.p) (d : c.d B = c.deg A s.hi - c.deg A s.lo) :
    c.Sliced A s B := by
  rw [hc.sliced_iff v hi]
  apply hp.tight_epi hc v.epi
  rw [d, s.hi_eq, hi.deg_im_mono hc v.mono,
    s.lo_eq, hi.deg_map_mono hc v.mono (hp.ker hc), add_sub_cancel]
end Law
namespace Full
variable [G.Ab] {q : S.Shapes} (hf : c.Full q) (hc : c.Law)
include hf hc

theorem domain (m : f.Mono) (t : f.tgt = S.η A) (r : c.Reg A f.im) :
    c.Tight (q.domain A f) A f := by
  let j := (S.η A).incl f.im
  have mj : j.Mono := mono_incl ..
  have e : j.im = f.im := im_incl (hc.le r)
  have tj : j.tgt = f.tgt := (tgt_incl ..).trans t.symm
  have iso := iso_into mj m tj e
  have tj' := hf.incl r
  have mv := hf.move (f := j.into f) tj'.ok_src ((src_into ..).trans tj'.on.src) iso
  unfold Shell.Shapes.domain
  rw [← mv.tight_pre hc iso.epi ((tgt_into ..).symm.trans mv.on.tgt),
    comp_into m tj e.le]
  exact tj'

theorem range (ep : f.Epi) (src : f.src = S.η A) (r : c.Reg A f.ker) :
    c.Tight A (q.range A f) f := by
  let p := (S.η A).proj f.ker
  have ej : p.Epi := epi_proj ..
  have e : p.ker = f.ker := ker_proj (hc.le r)
  have sep : f.src = p.src := src.trans (src_proj ..).symm
  have iso := iso_outOf ep ej sep e.symm
  have tj := hf.proj r
  have mv := hf.move (f := f.outOf p) tj.ok_tgt ((src_outOf ..).trans tj.on.tgt) iso
  unfold Shell.Shapes.range
  have h := mv.toTight.comp_epi hc tj ej
  rwa [outOf_comp ej sep e.le] at h

theorem slice_i (hs : c.SliceOK A s) :
    c.Tight (q.domain A s.i) A s.i :=
  hf.domain hc hs.valid.mono (hs.valid.i.tgt.trans hs.host) hs.hi

theorem slice_p (hs : c.SliceOK A s) :
    c.Tight (q.domain A s.i) (q.slice A s) s.p := by
  have ti := hf.slice_i hc hs
  unfold Shell.Shapes.slice
  rw [id_comp hs.valid.p.tgt]
  exact hf.range hc hs.valid.epi (hs.valid.p_src.trans ti.on.src)
    (hs.valid.comap_lo ▸ ti.comap hc hs.lo)

theorem slice (hs : c.SliceOK A s) :
    c.Sliced A s (q.slice A s) :=
  ⟨hs.valid, _, hf.slice_i hc hs, hf.slice_p hc hs⟩

theorem sub (hx : c.Reg A X) :
    c.Sliced A ((S.η A).subSlice X) (q.sub A X) := by
  have h := hf.incl hx
  refine ⟨valid_subSlice .., _, h, ?_⟩
  rw [p_subSlice, ← src_incl, h.on.src]
  exact (hc.isom_id h.ok_src).toTight

theorem quot (hx : c.Reg A X) :
    c.Sliced A ((S.η A).quotSlice X) (q.quot A X) :=
  ⟨valid_quotSlice .., _, (hc.isom_id (hc.ok hx)).toTight, hf.proj hx⟩
end Full

theorem Law.sliceOK [G.Ab] (hc : c.Law) {Y : G.Cut}
    (hx : c.Reg A X) (hy : c.Reg A Y) (le : X ≤ Y) :
    c.SliceOK A ((S.η A).slice X Y) where
  valid := valid_slice ..
  host := rfl
  lo := by rw [lo_slice le (hc.le hy)]; exact hx
  hi := by rw [hi_slice (hc.le hy)]; exact hy
namespace Sliced
variable (hs : c.Sliced A s B) (hc : c.Law)
include hs hc

theorem ok_flatten_iff (w : s.Flatten t u) :
    c.SliceOK A u ↔ c.SliceOK B t := by
  have lo : c.Reg A u.lo ↔ c.Reg B t.lo := by
    rw [w.lo, hs.pull_iff hc (w.mid.symm ▸ w.snd.lo_le)]
  have hi : c.Reg A u.hi ↔ c.Reg B t.hi := by
    rw [w.hi, hs.pull_iff hc (w.mid.symm ▸ w.snd.hi_le)]
  exact ⟨fun h => ⟨w.snd, w.mid.symm.trans hs.obj, lo.mp h.lo, hi.mp h.hi⟩,
    fun h => ⟨w.tot, w.host.trans hs.host, lo.mpr h.lo, hi.mpr h.hi⟩⟩

theorem flatten_p (ht : c.Sliced B t C) (w : s.Flatten t u) {M}
    (hi : c.Tight M A u.i) : c.Tight M C u.p := by
  have m : c.Sliced M u.mid.whole M := by
    rw [← w.tot.i.src, hi.on.src]
    exact hc.sliced_whole hi.ok_src
  obtain ⟨g, wg, wp⟩ := w.sub.witness
  have hp := m.integral hc ht wp (m.integral hc hs wg hi.toIntegral)
  refine (hc.sliced w.tot hi hp ?_).tight_p hc hi
  rw [ht.d_eq hc, w.hi, w.lo, hs.deg_pull hc (ht.hi hc), hs.deg_pull hc (ht.lo hc)]
  abel
variable [G.Ab] {q : S.Shapes} (hf : c.Full q)
include hf

theorem flatten (ht : c.Sliced B t C) (w : s.Flatten t u) :
    c.Sliced A u C := by
  have hi := hf.slice_i hc ((hs.ok_flatten_iff hc w).mpr (ht.ok hc))
  exact ⟨w.tot, _, hi, hs.flatten_p hc ht w hi⟩

theorem flatten_iff (w : s.Flatten t u) :
    c.Sliced A u C ↔ c.Sliced B t C := by
  refine ⟨fun hu => ?_, fun ht => hs.flatten hc hf ht w⟩
  have ht := hf.slice hc ((hs.ok_flatten_iff hc w).mp (hu.ok hc))
  exact ht.change_tgt hc ((hs.flatten hc hf ht w).unique hc hu)

theorem thenDo (ht : c.Sliced B t C) :
    c.Sliced A (s.thenDo t) C :=
  hs.flatten hc hf ht (hs.valid.flatten ht.valid (hs.obj.trans ht.host.symm))

theorem same (e : s.Same t) :
    c.Sliced A t B := by
  have ok : c.SliceOK A t :=
    ⟨e.tgt, e.host.symm.trans hs.host, e.lo ▸ hs.lo hc, e.hi ▸ hs.hi hc⟩
  have ht := hf.slice hc ok
  exact ht.change_tgt hc (ht.isom_same hc hs e.symm)

theorem isom_slice :
    c.Isom (q.slice A s) B s.obj.id :=
  (hf.slice hc (hs.ok hc)).unique hc hs
end Sliced
namespace Sliced
variable (hs : c.Sliced A s B) (hc : c.Law)
include hs hc

theorem postHost (h : c.Tight A C f) (m : f.Mono) :
    c.Sliced C (s.postHost f) B :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid.postHost (h.on.src.trans hs.host.symm) m, _, h.comp_mono hc m hi, hp⟩

theorem postObj (h : c.Tight B D f) (e : f.Epi) :
    c.Sliced A (s.postObj f) D :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid.postObj (h.on.src.trans hs.obj.symm) e, _, hi, h.comp_epi hc hp hs.valid.epi⟩

theorem transfer [G.Ab] {q : S.Shapes} (full : c.Full q)
    (w : s.Over t f g) (hf : c.Isom A C f)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    c.Sliced C t D ↔ c.Isom B D g := by
  refine ⟨fun ht => hs.isom hc ht w hf lo hi, fun e => ?_⟩
  have ht := full.slice hc
    (show c.SliceOK C t from ⟨w.tgt, w.arr.tgt.symm.trans hf.on.tgt,
      lo ▸ hf.map hc (hs.lo hc), hi ▸ hf.map hc (hs.hi hc)⟩)
  have eg := hs.isom hc ht w hf lo hi
  exact ht.change_tgt hc (eg.isom_tgt hc e.toTight e.iso.epi rfl)
end Sliced
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end
end

-- C09.Chart.StackMaps.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet
variable {C : Sheet} {S : Shell C} {d : Chart S ℝ} {A B : S.F}
section Sum
variable {ι : Type*} {s : Finset ι} {f : ι → C.Arr}
    (hd : d.Law) (a : S.Ok A) (b : S.Ok B)
include hd a b

theorem Law.rational_sum (h : ∀ i ∈ s, d.Rational A B (f i)) :
    d.Rational A B ((S.η A).sum (S.η B) s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Ob.sum_empty]
    exact (hd.integral_zero a b).toRational
  | @insert i s hi ih =>
    have h0 := h i (Finset.mem_insert_self ..)
    rw [Ob.sum_insert hi h0.on]
    exact h0.add hd (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Law.pole_sum (h : ∀ i ∈ s, d.Rational A B (f i)) :
    d.pole A B ((S.η A).sum (S.η B) s f) ≤ ∑ i ∈ s, d.pole A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Ob.sum_empty, (hd.integral_zero a b).pole_eq, Finset.sum_empty]
  | @insert i s hi ih =>
    have h0 := h i (Finset.mem_insert_self ..)
    have h1 : ∀ j ∈ s, d.Rational A B (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Ob.sum_insert hi h0.on, Finset.sum_insert hi]
    exact (h0.pole_add hd (hd.rational_sum a b h1)).trans (add_le_add le_rfl (ih h1))

theorem Law.integral_sum (h : ∀ i ∈ s, d.Integral A B (f i)) :
    d.Integral A B ((S.η A).sum (S.η B) s f) := by
  have h' := fun i hi => (h i hi).toRational
  apply (hd.rational_sum a b h').integral_of_nonpos hd
  exact (hd.pole_sum a b h').trans (Finset.sum_eq_zero (fun i hi => (h i hi).pole_eq)).le

theorem Law.rational_sumAll [Finite ι] (h : ∀ i, d.Rational A B (f i)) :
    d.Rational A B ((S.η A).sumAll (S.η B) f) :=
  hd.rational_sum a b (fun i _ => h i)

theorem Law.pole_sumAll [Fintype ι] (h : ∀ i, d.Rational A B (f i)) :
    d.pole A B ((S.η A).sumAll (S.η B) f) ≤ ∑ i, d.pole A B (f i) := by
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) inferInstance]
  exact hd.pole_sum a b (fun i _ => h i)

theorem Law.integral_sumAll [Finite ι] (h : ∀ i, d.Integral A B (f i)) :
    d.Integral A B ((S.η A).sumAll (S.η B) f) :=
  hd.integral_sum a b (fun i _ => h i)
end Sum
namespace Stable
variable {ι κ : Type*} [Finite ι] [Finite κ]
    {s : C.Stack ι} {t : C.Stack κ}
    {a : ι → S.F} {b : κ → S.F}
    (hs : d.Stable s a A) (hd : d.Law) (ht : d.Stable t b B)
include hs

theorem ok_part (i : ι) : S.Ok (a i) := (hs.inc i).ok_src

theorem part (i : ι) : s.part i = S.η (a i) := by simpa using (hs.inc i).on.src

theorem reindex (e : κ ≃ ι) : d.Stable (s.reindex e) (fun i => a (e i)) A where
  ok := hs.ok
  total := hs.total
  inc i := hs.inc (e i)
  pr i := hs.pr (e i)
include hd

theorem tight_inc (i : ι) : d.Tight (a i) A (s.inc i) :=
  (hs.inc i).tight_section hd (hs.pr i) (by rw [s.pr_inc, hs.part])

theorem tight_pr (i : ι) : d.Tight A (a i) (s.pr i) :=
  (hs.pr i).tight_retraction hd (hs.inc i) (by rw [s.pr_inc, hs.part])

theorem rational_lift (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational B (a i) (f i)) : d.Rational B A (s.lift (S.η B) f) := by
  rw [Stack.lift, hs.total]
  exact hd.rational_sumAll hB hs.ok fun i => (hs.inc i).toRational.comp hd (hf i)

theorem rational_desc (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational (a i) B (f i)) : d.Rational A B (s.desc (S.η B) f) := by
  rw [Stack.desc, hs.total]
  exact hd.rational_sumAll hs.ok hB fun i => (hf i).comp hd (hs.pr i).toRational

theorem rational_iff_pr (hB : S.Ok B) {f : C.Arr} (hf : (Sheet.Arr.On f (S.η B) (S.η A))) :
    d.Rational B A f ↔ ∀ i, d.Rational B (a i) ((Sheet.Arr.comp (s.pr i) f)) :=
  ⟨fun h i => (hs.pr i).toRational.comp hd h, fun h =>
    s.lift_pr_comp (hs.total ▸ hf) ▸ hs.rational_lift hd hB h⟩

theorem rational_iff_inc (hB : S.Ok B) {f : C.Arr} (hf : (Sheet.Arr.On f (S.η A) (S.η B))) :
    d.Rational A B f ↔ ∀ i, d.Rational (a i) B ((Sheet.Arr.comp f (s.inc i))) :=
  ⟨fun h i => h.comp hd (hs.inc i).toRational, fun h =>
    s.desc_comp_inc (hs.total ▸ hf) ▸ hs.rational_desc hd hB h⟩

theorem integral_lift (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral B (a i) (f i)) : d.Integral B A (s.lift (S.η B) f) := by
  rw [Stack.lift, hs.total]
  exact hd.integral_sumAll hB hs.ok fun i => (hs.inc i).comp hd (hf i)

theorem integral_desc (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral (a i) B (f i)) : d.Integral A B (s.desc (S.η B) f) := by
  rw [Stack.desc, hs.total]
  exact hd.integral_sumAll hs.ok hB fun i => (hf i).comp hd (hs.pr i)

theorem integral_iff_pr (hB : S.Ok B) {f : C.Arr} (hf : (Sheet.Arr.On f (S.η B) (S.η A))) :
    d.Integral B A f ↔ ∀ i, d.Integral B (a i) ((Sheet.Arr.comp (s.pr i) f)) :=
  ⟨fun h i => (hs.pr i).comp hd h, fun h =>
    s.lift_pr_comp (hs.total ▸ hf) ▸ hs.integral_lift hd hB h⟩

theorem integral_iff_inc (hB : S.Ok B) {f : C.Arr} (hf : (Sheet.Arr.On f (S.η A) (S.η B))) :
    d.Integral A B f ↔ ∀ i, d.Integral (a i) B ((Sheet.Arr.comp f (s.inc i))) :=
  ⟨fun h i => h.comp hd (hs.inc i), fun h =>
    s.desc_comp_inc (hs.total ▸ hf) ▸ hs.integral_desc hd hB h⟩
section
include ht

theorem rational_mat {f : κ → ι → C.Arr}
    (hf : ∀ j i, d.Rational (a i) (b j) (f j i)) : d.Rational A B (s.mat t f) := by
  rw [Stack.mat_eq_lift, hs.total]
  apply ht.rational_lift hd hs.ok
  intro j
  rw [ht.part]
  exact hs.rational_desc hd (ht.ok_part j) (hf j)

theorem rational_iff_entries {f : C.Arr} (hf : (Sheet.Arr.On f (S.η A) (S.η B))) :
    d.Rational A B f ↔ ∀ j i, d.Rational (a i) (b j) ((Sheet.Arr.comp (t.pr j) ((Sheet.Arr.comp f (s.inc i))))) := by
  rw [hs.rational_iff_inc hd ht.ok hf, forall_comm (α := κ)]
  exact forall_congr' fun i => ht.rational_iff_pr hd (hs.ok_part i) (hf.comp (hs.inc i).on)

theorem integral_mat {f : κ → ι → C.Arr}
    (hf : ∀ j i, d.Integral (a i) (b j) (f j i)) : d.Integral A B (s.mat t f) := by
  rw [Stack.mat_eq_lift, hs.total]
  apply ht.integral_lift hd hs.ok
  intro j
  rw [ht.part]
  exact hs.integral_desc hd (ht.ok_part j) (hf j)

theorem integral_iff_entries {f : C.Arr} (hf : (Sheet.Arr.On f (S.η A) (S.η B))) :
    d.Integral A B f ↔ ∀ j i, d.Integral (a i) (b j) ((Sheet.Arr.comp (t.pr j) ((Sheet.Arr.comp f (s.inc i))))) := by
  rw [hs.integral_iff_inc hd ht.ok hf, forall_comm (α := κ)]
  exact forall_congr' fun i => ht.integral_iff_pr hd (hs.ok_part i) (hf.comp (hs.inc i).on)
end
section
variable {t : C.Stack ι} {b : ι → S.F}

theorem rational_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational (a i) (b i) (f i)) : d.Rational A B (s.diag t f) := by
  rw [Stack.diag_eq_lift, hs.total]
  exact ht'.rational_lift hd hs.ok fun i => (hf i).comp hd (hs.pr i).toRational

theorem integral_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral (a i) (b i) (f i)) : d.Integral A B (s.diag t f) := by
  rw [Stack.diag_eq_lift, hs.total]
  exact ht'.integral_lift hd hs.ok fun i => (hf i).comp hd (hs.pr i)

theorem isom_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Isom (a i) (b i) (f i)) : d.Isom A B (s.diag t f) := by
  apply (hs.integral_diag hd ht' (fun i => (hf i).toIntegral)).isom hd
  · exact (s.iso_diag_iff t (fun i => by rw [hs.part, ht'.part]; exact (hf i).on)).mpr
      (fun i => (hf i).iso)
  · apply (ht'.integral_diag hd hs (fun i => ((hf i).inv hd).toIntegral)).d_le hd
    exact (t.iso_diag_iff s (fun i => by rw [ht'.part, hs.part]; exact ((hf i).inv hd).on)).mpr
      (fun i => ((hf i).inv hd).iso)

theorem isom_compare (ht' : d.Stable t a B) :
    d.Isom A B (s.compare t) := by
  unfold Stack.compare
  exact hs.isom_diag hd ht' (fun i => by rw [hs.part]; exact hd.isom_id (hs.ok_part i))
end
end Stable
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end
end

-- Cat.Stack.EchelonDefs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}

def Arr.pinch (p : C.Arr) (U : C.Cut) : C.Cut :=
  U ⊓ p.ker ⊔ p.map U
namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)

def proj (i : ι) : C.Arr :=
  (Sheet.Arr.comp (s.inc i) (s.pr i))

def echelon (U : C.Cut) : C.Cut :=
  let := Fintype.ofFinite ι
  Finset.univ.toList.foldl (fun V i => (s.proj i).pinch V) U
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Stack.Split.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Stack
open Arr
variable [Finite ι] {s t : C.Stack ι} {U V : C.Cut}

def Split (s : C.Stack ι) (U : C.Cut) : Prop :=
  s.box (fun i => (s.pr i).map U) = U

theorem Split.box_eq (h : s.Split U) : s.box (fun i => (s.pr i).map U) = U := h

theorem Split.le_full (h : s.Split U) : U ≤ s.total.full := by
  rw [← h.box_eq]
  exact s.box_le_full _

theorem split_box (s : C.Stack ι) (W : ι → C.Cut) : s.Split (s.box W) := by
  rw [Split]
  simp only [map_pr_box', box_inf_full]

theorem split_iff_box : s.Split U ↔ ∃ W, s.box W = U :=
  ⟨fun h => ⟨_, h.box_eq⟩, by rintro ⟨_, rfl⟩; apply split_box⟩

theorem Split.comap_inc (h : s.Split U) (i : ι) :
    (s.inc i).comap U = (s.pr i).map U := by
  obtain ⟨_, rfl⟩ := split_iff_box.mp h
  rw [comap_inc_box', map_pr_box']

theorem Split.box_comap (h : s.Split U) : s.box (fun i => (s.inc i).comap U) = U := by
  simp only [h.comap_inc]
  exact h.box_eq

theorem Split.project (h : s.Split U) (i : ι) : ((Sheet.Arr.comp (s.inc i) (s.pr i))).map U ≤ U := by
  rw [map_comp]
  exact s.box_le_iff.mp h.box_eq.le i

theorem split_iff_project (h : U ≤ s.total.full) :
    s.Split U ↔ ∀ i, ((Sheet.Arr.comp (s.inc i) (s.pr i))).map U ≤ U := by
  simp only [map_comp]
  rw [Split, le_antisymm_iff, box_le_iff, le_box_iff s h]
  simp only [le_refl, implies_true, and_true]

theorem split_full (s : C.Stack ι) : s.Split s.total.full := split_iff_box.mpr ⟨_, s.box_full⟩

theorem split_bot (s : C.Stack ι) : s.Split ⊥ := split_iff_box.mpr ⟨_, s.box_bot⟩

theorem Split.inf (hu : s.Split U) (hv : s.Split V) : s.Split (U ⊓ V) := by
  rw [← hu.box_eq, ← hv.box_eq, ← box_inf]
  apply split_box

theorem Split.sup (hu : s.Split U) (hv : s.Split V) : s.Split (U ⊔ V) := by
  rw [← hu.box_eq, ← hv.box_eq, ← box_sup]
  apply split_box

theorem Split.le_iff (hv : s.Split V) (hu : U ≤ s.total.full) :
    U ≤ V ↔ ∀ i, (s.pr i).map U ≤ (s.pr i).map V := by
  rw [← s.le_box_iff hu, hv.box_eq]

theorem Split.eq_iff (hu : s.Split U) (hv : s.Split V) :
    U = V ↔ ∀ i, (s.pr i).map U = (s.pr i).map V :=
  ⟨by rintro rfl; intro; rfl, fun h => by rw [← hu.box_eq, ← hv.box_eq]; simp only [h]⟩

theorem Split.map_diag (hu : s.Split U) (t : C.Stack ι)
    {f : ι → C.Arr} (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    t.Split ((s.diag t f).map U) := by
  rw [← hu.box_eq, map_diag_box s t hf]
  apply split_box

theorem Split.comap_diag (ht : t.Split U) (s : C.Stack ι)
    {f : ι → C.Arr} (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    s.Split ((s.diag t f).comap U) := by
  rw [← ht.box_eq, comap_diag_box s t hf]
  apply split_box

theorem split_reindex_iff [Finite κ] (e : κ ≃ ι) :
    (s.reindex e).Split U ↔ s.Split U := by
  simp only [Split, reindex_pr]
  rw [reindex_box s e (fun i => (s.pr i).map U)]

theorem split_map_inc (s : C.Stack ι) (i : ι) (U : C.Cut) :
    s.Split ((s.inc i).map U) := split_iff_box.mpr ⟨_, s.box_single i U⟩

theorem split_im_inc (s : C.Stack ι) (i : ι) : s.Split (s.inc i).im :=
  s.split_map_inc i _
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Echelon.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}
namespace Arr

theorem pinch_mono (p : C.Arr) : Monotone p.pinch := fun _ _ h =>
  sup_le_sup (inf_le_inf_right _ h) (p.map_mono h)
namespace Proj
variable {p : C.Arr} (hp : p.Proj X)
include hp

theorem pinch_le_full (U : C.Cut) : p.pinch U ≤ X.full :=
  sup_le (inf_le_right.trans (by rw [← hp.src]; apply ker_le_full))
    (by rw [← hp.tgt]; apply map_le_full)

theorem pinch_eq (hu : U ≤ X.full) (h : p.map U ≤ U) : p.pinch U = U := by
  rw [pinch, hp.map_eq_inf h, sup_comm]
  exact (hp.stable_iff hu).mp h

theorem map_pinch (U : C.Cut) : p.map (p.pinch U) = p.map U := by
  rw [pinch, map_sup, hp.map_of_le (map_le_im ..)]
  apply sup_eq_right.mpr
  exact (map_mono _ inf_le_left)

theorem map_pinch_le (U : C.Cut) : p.map (p.pinch U) ≤ p.pinch U :=
  hp.map_pinch U ▸ le_sup_right

theorem pinch_disjoint (U : C.Cut) : Disjoint (U ⊓ p.ker) (p.map U) :=
  hp.disjoint.symm.mono inf_le_right (p.map_le_im U)

theorem charge_pinch (q : C.Charge) (hu : U ≤ X.full) : q (p.pinch U) = q U := by
  rw [pinch, q.sup (hp.pinch_disjoint _), q.map_eq_gap (by rwa [hp.src]),
    Charge.gap, add_sub_cancel]

theorem len_pinch [C.Length] (hu : U ≤ X.full) : len (p.pinch U) = len U :=
  hp.charge_pinch (Length.charge C) hu

theorem pinch_preserves {q f : C.Arr} {Y : C.Ob} (hq : q.Proj Y)
    (hf : (Sheet.Arr.On f X Y)) (hn : (Sheet.Arr.comp f p) = (Sheet.Arr.comp q f)) (h : f.map U ≤ V) :
    f.map (p.pinch U) ≤ q.pinch V := by
  rw [pinch, pinch, map_sup, ← map_comp, hn, map_comp]
  refine sup_le_sup ?_ (q.map_mono h)
  exact le_inf ((map_mono _ inf_le_left).trans h)
    ((map_mono _ inf_le_right).trans ((hp.intertwine_iff hq hf).mp hn).2)
end Proj
end Arr
open Arr
namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)

@[simp] theorem src_proj (i : ι) : (s.proj i).src = s.total := s.src_pr i

@[simp] theorem tgt_proj (i : ι) : (s.proj i).tgt = s.total := s.tgt_inc i

theorem proj_proj (i : ι) : (s.proj i).Proj s.total := by
  refine ⟨by exact on_iff.mpr ⟨src_proj s i, tgt_proj s i⟩, ?_⟩
  (focus (rewrite [proj, comp_assoc, ← comp_assoc (s.pr i), s.pr_inc, id_comp]; rotate_left; exact tgt_pr s i; try with_reducible rfl))

theorem proj_proj_ne {i j : ι} (h : i ≠ j) :
    (Sheet.Arr.comp (s.proj i) (s.proj j)) = s.total.zero s.total := by
  rw [proj, proj, comp_assoc, ← comp_assoc (s.pr i), s.pr_inc_ne h, zero_comp, comp_zero,
    s.src_pr, s.tgt_inc]

theorem proj_comm (i j : ι) : (Sheet.Arr.comp (s.proj i) (s.proj j)) = (Sheet.Arr.comp (s.proj j) (s.proj i)) := by
  by_cases h : i = j
  · rw [h]
  · rw [s.proj_proj_ne h, s.proj_proj_ne (Ne.symm h)]

theorem echelon_induction (P : C.Cut → Prop) (hu : P U)
    (step : ∀ i V, P V → P ((s.proj i).pinch V)) : P (s.echelon U) :=
  List.foldlRecOn (motive := P) _ _ hu fun V hv i _ => step i V hv

theorem echelon_rel {D : Sheet} (t : D.Stack ι) (R : C.Cut → D.Cut → Prop)
    {U : C.Cut} {V : D.Cut} (h : R U V)
    (step : ∀ i u v, R u v → R ((s.proj i).pinch u) ((t.proj i).pinch v)) :
    R (s.echelon U) (t.echelon V) :=
  List.foldl_rel (r := R) h fun i _ => step i

theorem echelon_le_full (hu : U ≤ s.total.full) : s.echelon U ≤ s.total.full :=
  s.echelon_induction (· ≤ _) hu fun i _ _ => (s.proj_proj i).pinch_le_full _

theorem echelon_mono : Monotone s.echelon := fun _ _ h =>
  s.echelon_rel s (· ≤ ·) h fun i _ _ a => (s.proj i).pinch_mono a

theorem Split.echelon_eq {s : C.Stack ι} (hu : s.Split U) : s.echelon U = U := by
  refine s.echelon_induction (· = U) rfl ?_
  rintro i _ rfl
  exact (s.proj_proj i).pinch_eq hu.le_full (hu.project i)

theorem split_echelon (hu : U ≤ s.total.full) : s.Split (s.echelon U) := by
  refine (split_iff_project (s.echelon_le_full hu)).mpr fun i => ?_
  let := Fintype.ofFinite ι
  obtain ⟨l, r, e⟩ := List.append_of_mem
    (show i ∈ Finset.univ.toList by simp)
  simp only [echelon, e, List.foldl_append, List.foldl_cons]
  refine List.foldlRecOn (motive := fun V => (s.proj i).map V ≤ V) _ _
    ((s.proj_proj i).map_pinch_le _) ?_
  intro V hv j _
  exact (s.proj_proj j).pinch_preserves (s.proj_proj j) (s.proj_proj i).toOn
    (s.proj_comm i j) hv

theorem charge_echelon (q : C.Charge) (hu : U ≤ s.total.full) : q (s.echelon U) = q U :=
  (s.echelon_induction (fun V => V ≤ s.total.full ∧ q V = q U) ⟨hu, rfl⟩
    (fun i V h => ⟨(s.proj_proj i).pinch_le_full V,
      ((s.proj_proj i).charge_pinch q h.1).trans h.2⟩)).2

theorem len_echelon [C.Length] (hu : U ≤ s.total.full) : len (s.echelon U) = len U :=
  s.charge_echelon (Length.charge C) hu

theorem gap_echelon [C.Length] (hu : U ≤ s.total.full) (V : C.Cut) :
    gap (s.echelon U) (s.echelon V) ≤ gap U V := by
  rw [gap, gap, s.len_echelon hu, ← s.len_echelon (inf_le_left.trans hu : U ⊓ V ≤ _)]
  exact sub_le_sub_left (len_mono (le_inf
    (s.echelon_mono inf_le_left) (s.echelon_mono inf_le_right))) _

theorem d1_echelon [C.Length] (hu : U ≤ s.total.full) (hv : V ≤ s.total.full) :
    d1 (s.echelon U) (s.echelon V) ≤ d1 U V := add_le_add (s.gap_echelon hu _) (s.gap_echelon hv _)

theorem dist_echelon [C.Length] (hu : U ≤ s.total.full) (hv : V ≤ s.total.full) :
    dist (s.echelon U) (s.echelon V) ≤ dist U V := s.d1_echelon hu hv

theorem echelon_preserves (t : C.Stack ι) {f : C.Arr} (hf : (Sheet.Arr.On f s.total t.total))
    (hn : ∀ i, (Sheet.Arr.comp f (s.proj i)) = (Sheet.Arr.comp (t.proj i) f)) (h : f.map U ≤ V) :
    f.map (s.echelon U) ≤ t.echelon V :=
  s.echelon_rel t (fun u v => f.map u ≤ v) h fun i _ _ =>
    (s.proj_proj i).pinch_preserves (t.proj_proj i) hf (hn i)
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Stack.Sigma.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack
variable [Finite ι]
section
variable {J : ι → Type*} [∀ i, Finite (J i)]
  (s : C.Stack ι) (t : ∀ i, C.Stack (J i))

def sigma (h : ∀ i, s.part i = (t i).total) : C.Stack (Σ i, J i) :=
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (J i)
  ofElem (fun p => (t p.1).part p.2) s.total
    (fun p => (Sheet.Arr.comp (s.inc p.1) ((t p.1).inc p.2)))
    (fun p => (Sheet.Arr.comp ((t p.1).pr p.2) (s.pr p.1)))
    (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.inc x.fst) ((t x.fst).inc x.snd)) (src_inc (t x.fst) x.snd), Eq.trans (tgt_comp (s.inc x.fst) ((t x.fst).inc x.snd)) (tgt_inc s x.fst)⟩)) (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp ((t x.fst).pr x.snd) (s.pr x.fst)) (src_pr s x.fst), Eq.trans (tgt_comp ((t x.fst).pr x.snd) (s.pr x.fst)) (tgt_pr (t x.fst) x.snd)⟩))
    (by
      rintro ⟨i,j⟩ ⟨k,l⟩ x
      simp only [comp_apply]
      by_cases e : i = k
      · subst k
        rw [pr_inc_same, h, apply_id ((t i).src_pr j), pr_inc_apply]
        simp
      · rw [pr_inc_apply_ne _ e, map_zero, ite_eq_right]
        exact fun h => e (congrArg Sigma.fst h))
    (fun x => by
      rw [Fintype.sum_sigma, ← s.sum_inc_pr_apply]
      simp only [comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum, sum_inc_pr_apply, ← h, apply_id (s.src_inc i)])
variable (h : ∀ i, s.part i = (t i).total)

@[simp] theorem sigma_total : (s.sigma t h).total = s.total := rfl

@[simp] theorem sigma_part (p : Σ i, J i) :
    (s.sigma t h).part p = (t p.1).part p.2 := rfl

@[simp] theorem sigma_inc (p : Σ i, J i) :
    (s.sigma t h).inc p = (Sheet.Arr.comp (s.inc p.1) ((t p.1).inc p.2)) := rfl

@[simp] theorem sigma_pr (p : Σ i, J i) :
    (s.sigma t h).pr p = (Sheet.Arr.comp ((t p.1).pr p.2) (s.pr p.1)) := rfl

theorem sigma_pack (x : (Σ i, J i) → C.El) :
    (s.sigma t h).pack x = s.pack fun i => (t i).pack fun j => x ⟨i,j⟩ := by
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (J i)
  simp only [pack_eq, Fintype.sum_sigma, sigma_inc, comp_apply, map_sum]

theorem sigma_box (U : (Σ i, J i) → C.Cut) :
    (s.sigma t h).box U = s.box fun i => (t i).box fun j => U ⟨i,j⟩ :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, map_box_le_iff, sigma_inc, Sigma.forall]

theorem sigma_lift (X : C.Ob) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).lift X f = s.lift X fun i => (t i).lift X fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp [lift_apply', sigma_pack]

theorem sigma_desc (Y : C.Ob) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).desc Y f = s.desc Y fun i => (t i).desc Y fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let (i : ι) := Fintype.ofFinite (J i)
    simp [desc_apply', Fintype.sum_sigma]

theorem sigma_diag (s' : C.Stack ι) (t' : ∀ i, C.Stack (J i))
    (h' : ∀ i, s'.part i = (t' i).total) (f : (Σ i, J i) → C.Arr) :
    (s.sigma t h).diag (s'.sigma t' h') f =
      s.diag s' fun i => (t i).diag (t' i) fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp only [diag_apply, sigma_pack, sigma_pr, comp_apply]

theorem sigma_ext {s' : C.Stack ι} (h' : ∀ i, s'.part i = (t i).total)
    (eq : s.sigma t h = s'.sigma t h') : s = s' := by
  have ht : s.total = s'.total := by simpa using congrArg Stack.total eq
  refine s.ext_inc s' (by rw [funext h, funext h']) ht (funext fun i => ?_)
  refine (t i).inc_ext (X := s.total) (by exact on_iff.mpr ⟨Eq.trans (src_inc s i) (h i), Eq.trans (Eq.trans (tgt_inc s i) ht) (Eq.symm ht)⟩) (by exact on_iff.mpr ⟨Eq.trans (src_inc s' i) (h' i), Eq.trans (tgt_inc s' i) (Eq.symm ht)⟩) fun j => ?_
  simpa only [sigma_inc] using congrArg (fun r => r.inc ⟨i,j⟩) eq
end
section
variable [Finite κ] (s : C.Stack ι) (t : ι → C.Stack κ)

def prod (h : ∀ i, s.part i = (t i).total) : C.Stack (ι × κ) :=
  (s.sigma (J := fun _ => κ) t h).reindex (Equiv.sigmaEquivProd _ _).symm
variable (h : ∀ i, s.part i = (t i).total)

@[simp] theorem prod_total : (s.prod t h).total = s.total := rfl

@[simp] theorem prod_part (p : ι × κ) :
    (s.prod t h).part p = (t p.1).part p.2 := rfl

@[simp] theorem prod_inc (p : ι × κ) :
    (s.prod t h).inc p = (Sheet.Arr.comp (s.inc p.1) ((t p.1).inc p.2)) := rfl

@[simp] theorem prod_pr (p : ι × κ) :
    (s.prod t h).pr p = (Sheet.Arr.comp ((t p.1).pr p.2) (s.pr p.1)) := rfl

theorem prod_pack (x : (ι × κ) → C.El) :
    (s.prod t h).pack x = s.pack fun i => (t i).pack fun j => x ⟨i,j⟩ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [pack_eq, Fintype.sum_prod_type, prod_inc, comp_apply, map_sum]

theorem prod_box (U : (ι × κ) → C.Cut) :
    (s.prod t h).box U = s.box fun i => (t i).box fun j => U ⟨i,j⟩ :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, map_box_le_iff, prod_inc, Prod.forall]

theorem prod_lift (X : C.Ob) (f : (ι × κ) → C.Arr) :
    (s.prod t h).lift X f = s.lift X fun i => (t i).lift X fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp [lift_apply', prod_pack]

theorem prod_desc (Y : C.Ob) (f : (ι × κ) → C.Arr) :
    (s.prod t h).desc Y f = s.desc Y fun i => (t i).desc Y fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp [desc_apply', Fintype.sum_prod_type]

theorem prod_diag (s' : C.Stack ι) (t' : ι → C.Stack κ)
    (h' : ∀ i, s'.part i = (t' i).total) (f : (ι × κ) → C.Arr) :
    (s.prod t h).diag (s'.prod t' h') f =
      s.diag s' fun i => (t i).diag (t' i) fun j => f ⟨i,j⟩ :=
  Arr.ext rfl rfl fun x => by simp only [diag_apply, prod_pack, prod_pr, comp_apply]

theorem prod_ext {s' : C.Stack ι} (h' : ∀ i, s'.part i = (t i).total)
    (eq : s.prod t h = s'.prod t h') : s = s' := by
  have ht : s.total = s'.total := by simpa using congrArg Stack.total eq
  refine s.ext_inc s' (by rw [funext h, funext h']) ht (funext fun i => ?_)
  refine (t i).inc_ext (X := s.total) (by exact on_iff.mpr ⟨Eq.trans (src_inc s i) (h i), Eq.trans (Eq.trans (tgt_inc s i) ht) (Eq.symm ht)⟩) (by exact on_iff.mpr ⟨Eq.trans (src_inc s' i) (h' i), Eq.trans (tgt_inc s' i) (Eq.symm ht)⟩) fun j => ?_
  simpa only [prod_inc] using congrArg (fun r => r.inc ⟨i,j⟩) eq
end
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Grid.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack
variable [Finite ι]
section
variable {J : ι → Type*} [∀ i, Finite (J i)]
  (r : C.Stack (Σ i, J i)) (t : ∀ i, C.Stack (J i))

def groupSigma (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j) : C.Stack ι :=
  let s := stack (fun i => (t i).total)
  let b := s.sigma t (fun _ => rfl)
  s.push r.total (b.compare r) (b.compare_on r) (b.iso_compare r
    (funext fun p => (h p.1 p.2).symm))
variable (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j)

@[simp] theorem groupSigma_total : (r.groupSigma t h).total = r.total := rfl

@[simp] theorem groupSigma_part (i : ι) : (r.groupSigma t h).part i = (t i).total := rfl

theorem groupSigma_inc_inc (i : ι) (j : J i) :
    (Sheet.Arr.comp ((r.groupSigma t h).inc i) ((t i).inc j)) = r.inc ⟨i,j⟩ := by
  erw [groupSigma, push_inc, comp_assoc]
  let b := (stack (fun i => (t i).total)).sigma t (fun _ => rfl)
  exact b.compare_inc r (funext fun p => (h p.1 p.2).symm) ⟨i,j⟩

theorem sigma_groupSigma :
    (r.groupSigma t h).sigma t (fun _ => rfl) = r :=
  ext_inc _ _ (funext fun p => (h p.1 p.2).symm) rfl
    (funext fun p => r.groupSigma_inc_inc t h p.1 p.2)

theorem groupSigma_pr_pr (i : ι) (j : J i) :
    (Sheet.Arr.comp ((t i).pr j) ((r.groupSigma t h).pr i)) = r.pr ⟨i,j⟩ := by
  exact congrArg (fun s => s.pr ⟨i,j⟩) (r.sigma_groupSigma t h)

theorem groupSigma_inc (i : ι) :
    (r.groupSigma t h).inc i = (t i).desc r.total fun j => r.inc ⟨i,j⟩ := by
  rw [← funext (r.groupSigma_inc_inc t h i), desc_comp_inc]
  exact (r.groupSigma t h).inc_on i

theorem groupSigma_pr (i : ι) :
    (r.groupSigma t h).pr i = (t i).lift r.total fun j => r.pr ⟨i,j⟩ := by
  rw [← funext (r.groupSigma_pr_pr t h i), lift_pr_comp]
  exact (r.groupSigma t h).pr_on i

theorem groupSigma_box (U : (Σ i, J i) → C.Cut) :
    ((r.groupSigma t h).box fun i => (t i).box fun j => U ⟨i,j⟩) = r.box U := by
  simpa only [sigma_groupSigma] using ((r.groupSigma t h).sigma_box t (fun _ => rfl) U).symm

theorem groupSigma_sigma (s : C.Stack ι) (hs : ∀ i, s.part i = (t i).total) :
    (s.sigma t hs).groupSigma t (fun _ _ => rfl) = s :=
  sigma_ext _ t (fun _ => rfl) hs (sigma_groupSigma ..)
end
section
variable [Finite κ]
  (r : C.Stack (ι × κ)) (t : ι → C.Stack κ)

def groupProd (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j) : C.Stack ι :=
  let s := stack (fun i => (t i).total)
  let b := s.prod t (fun _ => rfl)
  s.push r.total (b.compare r) (b.compare_on r) (b.iso_compare r
    (funext fun p => (h p.1 p.2).symm))
variable (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j)

@[simp] theorem groupProd_total : (r.groupProd t h).total = r.total := rfl

@[simp] theorem groupProd_part (i : ι) : (r.groupProd t h).part i = (t i).total := rfl

theorem groupProd_inc_inc (i : ι) (j : κ) :
    (Sheet.Arr.comp ((r.groupProd t h).inc i) ((t i).inc j)) = r.inc ⟨i,j⟩ := by
  erw [groupProd, push_inc, comp_assoc]
  let b := (stack (fun i => (t i).total)).prod t (fun _ => rfl)
  exact b.compare_inc r (funext fun p => (h p.1 p.2).symm) ⟨i,j⟩

theorem prod_groupProd :
    (r.groupProd t h).prod t (fun _ => rfl) = r :=
  ext_inc _ _ (funext fun p => (h p.1 p.2).symm) rfl
    (funext fun p => r.groupProd_inc_inc t h p.1 p.2)

theorem groupProd_pr_pr (i : ι) (j : κ) :
    (Sheet.Arr.comp ((t i).pr j) ((r.groupProd t h).pr i)) = r.pr ⟨i,j⟩ := by
  exact congrArg (fun s => s.pr ⟨i,j⟩) (r.prod_groupProd t h)

theorem groupProd_inc (i : ι) :
    (r.groupProd t h).inc i = (t i).desc r.total fun j => r.inc ⟨i,j⟩ := by
  rw [← funext (r.groupProd_inc_inc t h i), desc_comp_inc]
  exact (r.groupProd t h).inc_on i

theorem groupProd_pr (i : ι) :
    (r.groupProd t h).pr i = (t i).lift r.total fun j => r.pr ⟨i,j⟩ := by
  rw [← funext (r.groupProd_pr_pr t h i), lift_pr_comp]
  exact (r.groupProd t h).pr_on i

theorem groupProd_box (U : (ι × κ) → C.Cut) :
    ((r.groupProd t h).box fun i => (t i).box fun j => U ⟨i,j⟩) = r.box U := by
  simpa only [prod_groupProd] using ((r.groupProd t h).prod_box t (fun _ => rfl) U).symm

theorem groupProd_prod (s : C.Stack ι) (hs : ∀ i, s.part i = (t i).total) :
    (s.prod t hs).groupProd t (fun _ _ => rfl) = s :=
  prod_ext _ t (fun _ => rfl) hs (prod_groupProd ..)
end
section
variable [Finite κ]

def transp (s : C.Stack ι) (r : ι → C.Stack κ) (c : κ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total)
    (h : ∀ i j, (r i).part j = (c j).part i) : C.Stack κ :=
  ((s.prod r hr).reindex (Equiv.prodComm _ _)).groupProd c fun j i => h i j
variable (s : C.Stack ι) (r : ι → C.Stack κ) (c : κ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total)
    (h : ∀ i j, (r i).part j = (c j).part i)

@[simp] theorem transp_total : (s.transp r c hr h).total = s.total := rfl

@[simp] theorem transp_part (j : κ) : (s.transp r c hr h).part j = (c j).total := rfl

theorem prod_transp :
    (s.transp r c hr h).prod c (fun _ => rfl) =
      (s.prod r hr).reindex (Equiv.prodComm _ _) := by
  unfold transp
  erw [prod_groupProd]

theorem transp_inc_inc (i : ι) (j : κ) :
    (Sheet.Arr.comp ((s.transp r c hr h).inc j) ((c j).inc i)) = (Sheet.Arr.comp (s.inc i) ((r i).inc j)) := by
  erw [transp, groupProd_inc_inc]; rfl

theorem transp_pr_pr (i : ι) (j : κ) :
    (Sheet.Arr.comp ((c j).pr i) ((s.transp r c hr h).pr j)) = (Sheet.Arr.comp ((r i).pr j) (s.pr i)) := by
  erw [transp, groupProd_pr_pr]; rfl

theorem pr_inc_transp (i : ι) (j : κ) :
    (Sheet.Arr.comp (s.pr i) ((s.transp r c hr h).inc j)) = (Sheet.Arr.comp ((r i).inc j) ((c j).pr i)) := by
  refine (c j).inc_ext (X := s.part i) (by exact on_iff.mpr ⟨Eq.trans (src_comp (s.pr i) ((transp s r c hr h).inc j)) (Eq.trans (src_inc (transp s r c hr h) j) (transp_part s r c hr h j)), Eq.trans (Eq.trans (tgt_comp (s.pr i) ((transp s r c hr h).inc j)) (Eq.trans (tgt_pr s i) (hr i))) (Eq.symm (hr i))⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((r i).inc j) ((c j).pr i)) (src_pr (c j) i), Eq.trans (Eq.trans (tgt_comp ((r i).inc j) ((c j).pr i)) (tgt_inc (r i) j)) (Eq.symm (hr i))⟩) fun k => ?_
  rw [comp_assoc, transp_inc_inc, ← comp_assoc, comp_assoc ((r i).inc j)]
  by_cases e : i = k
  · subst k; (focus (rewrite [pr_inc, id_comp, pr_inc, comp_id]; rotate_left; exact Eq.trans (src_inc (r i) j) (h i j); exact Eq.trans (tgt_inc (r i) j) (Eq.symm (hr i)); try with_reducible rfl))
  · rw [pr_inc_ne _ e, pr_inc_ne _ e, zero_comp, comp_zero, src_inc, tgt_inc, hr i, h k j]

theorem transp_pr_inc (i : ι) (j : κ) :
    (Sheet.Arr.comp ((s.transp r c hr h).pr j) (s.inc i)) = (Sheet.Arr.comp ((c j).inc i) ((r i).pr j)) := by
  refine (r i).inc_ext (X := (c j).total) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((transp s r c hr h).pr j) (s.inc i)) (Eq.trans (src_inc s i) (hr i)), Eq.trans (tgt_comp ((transp s r c hr h).pr j) (s.inc i)) (Eq.trans (tgt_pr (transp s r c hr h) j) (transp_part s r c hr h j))⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((c j).inc i) ((r i).pr j)) (src_pr (r i) j), Eq.trans (tgt_comp ((c j).inc i) ((r i).pr j)) (tgt_inc (c j) i)⟩) fun k => ?_
  rw [comp_assoc, ← transp_inc_inc s r c hr h, ← comp_assoc, comp_assoc ((c j).inc i)]
  by_cases e : j = k
  · subst k; (focus (rewrite [pr_inc, id_comp, pr_inc, comp_id]; rotate_left; exact Eq.trans (src_inc (c j) i) (Eq.symm (h i j)); exact Eq.trans (tgt_inc (c j) i) (Eq.symm (transp_part s r c hr h j)); try with_reducible rfl))
  · rw [pr_inc_ne _ e, pr_inc_ne _ e, zero_comp, comp_zero, src_inc, tgt_inc,
      transp_part, h i k]

theorem transp_transp :
    (s.transp r c hr h).transp c r (fun _ => rfl) (fun j i => (h i j).symm) = s := by
  refine prod_ext _ r (fun _ => rfl) hr ?_
  erw [prod_transp, prod_transp]; rfl

theorem transp_box (U : ι → κ → C.Cut) :
    ((s.transp r c hr h).box fun j => (c j).box fun i => U i j) =
      s.box fun i => (r i).box fun j => U i j := by
  have q := (s.prod r hr).reindex_box (Equiv.prodComm _ _) (fun p => U p.1 p.2)
  erw [← prod_transp s r c hr h, prod_box, prod_box] at q
  exact q

theorem transp_pack (x : ι → κ → C.El) :
    ((s.transp r c hr h).pack fun j => (c j).pack fun i => x i j) =
      s.pack fun i => (r i).pack fun j => x i j := by
  have q := (s.prod r hr).reindex_pack (Equiv.prodComm _ _) (fun p => x p.1 p.2)
  erw [← prod_transp s r c hr h, prod_pack, prod_pack] at q
  exact q

theorem transp_diag
    (s' : C.Stack ι) (r' : ι → C.Stack κ) (c' : κ → C.Stack ι)
    (hr' : ∀ i, s'.part i = (r' i).total)
    (h' : ∀ i j, (r' i).part j = (c' j).part i)
    (f : ι → κ → C.Arr) :
    ((s.transp r c hr h).diag (s'.transp r' c' hr' h')
      fun j => (c j).diag (c' j) fun i => f i j) =
    s.diag s' fun i => (r i).diag (r' i) fun j => f i j := by
  have q := (s.prod r hr).reindex_diag (s'.prod r' hr') (Equiv.prodComm _ _)
    (fun p => f p.1 p.2)
  erw [← prod_transp s r c hr h, ← prod_transp s' r' c' hr' h', prod_diag, prod_diag] at q
  exact q
end
section
variable (s t : C.Stack ι)

def pointPlus : C.Stack ι where
  part i := (Sheet.HasPlus.plus (s.part i) (t.part i))
  total := (Sheet.HasPlus.plus s.total t.total)
  inc i := (Sheet.HasPlus.plus (s.inc i) (t.inc i))
  pr i := (Sheet.HasPlus.plus (s.pr i) (t.pr i))
  inc_on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_plusP (s.inc x) (t.inc x)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (t.inc x).src) (src_inc s x)) (congrArg (fun x_1 => HasPlus.plus (s.part x) x_1) (src_inc t x))), Eq.trans (tgt_plusP (s.inc x) (t.inc x)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (t.inc x).tgt) (tgt_inc s x)) (congrArg (fun x => HasPlus.plus s.total x) (tgt_inc t x)))⟩)
  pr_on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_plusP (s.pr x) (t.pr x)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (t.pr x).src) (src_pr s x)) (congrArg (fun x => HasPlus.plus s.total x) (src_pr t x))), Eq.trans (tgt_plusP (s.pr x) (t.pr x)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (t.pr x).tgt) (tgt_pr s x)) (congrArg (fun x_1 => HasPlus.plus (s.part x) x_1) (tgt_pr t x)))⟩)
  pr_inc i := by (focus (rewrite [plus_comp_plus, pr_inc, pr_inc, id_plus_id]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_pr s i)); exact Eq.trans (tgt_inc t i) (Eq.symm (src_pr t i)); try with_reducible rfl))
  pr_inc_ne h := by (focus (rewrite [plus_comp_plus, pr_inc_ne _ h, pr_inc_ne _ h, zero_plus_zero]; rotate_left; (expose_names; exact Eq.trans (tgt_inc s j) (Eq.symm (src_pr s i))); (expose_names; exact Eq.trans (tgt_inc t j) (Eq.symm (src_pr t i))); try with_reducible rfl))
  sum_inc_pr := by
    let := Fintype.ofFinite ι
    refine Arr.ext rfl rfl fun x => ?_
    apply Ob.plus_ext (X := s.total) (Y := t.total) (by exact wt_mem (apply_mem ((HasPlus.plus s.total t.total).sumAll (HasPlus.plus s.total t.total) fun i => (HasPlus.plus (s.inc i) (t.inc i)).comp (HasPlus.plus (s.pr i) (t.pr i))) x) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus s.total t.total).full) (tgt_sumAll (HasPlus.plus s.total t.total) (HasPlus.plus s.total t.total) fun i => (HasPlus.plus (s.inc i) (t.inc i)).comp (HasPlus.plus (s.pr i) (t.pr i)))) (le_refl (HasPlus.plus s.total t.total).full))) (by exact wt_mem (apply_mem (HasPlus.plus s.total t.total).id x) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus s.total t.total).full) (tgt_id (HasPlus.plus s.total t.total))) (le_refl (HasPlus.plus s.total t.total).full)))
    · rw [sumAll_apply, map_sum]
      · simp [sum_inc_pr_apply]
        exact (Arr.apply_id (f := s.total.fst t.total) rfl x).symm
      exact fun i => by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus (s.inc i) (t.inc i)) (HasPlus.plus (s.pr i) (t.pr i))) (Eq.trans (src_plusP (s.pr i) (t.pr i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.pr i).src) (src_pr s i)) (congrArg (fun x => HasPlus.plus s.total x) (src_pr t i)))), Eq.trans (tgt_comp (HasPlus.plus (s.inc i) (t.inc i)) (HasPlus.plus (s.pr i) (t.pr i))) (Eq.trans (tgt_plusP (s.inc i) (t.inc i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.inc i).tgt) (tgt_inc s i)) (congrArg (fun x => HasPlus.plus s.total x) (tgt_inc t i))))⟩
    · rw [sumAll_apply, map_sum]
      · simp [sum_inc_pr_apply]
        exact (Arr.apply_id (f := s.total.snd t.total) rfl x).symm
      exact fun i => by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus (s.inc i) (t.inc i)) (HasPlus.plus (s.pr i) (t.pr i))) (Eq.trans (src_plusP (s.pr i) (t.pr i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.pr i).src) (src_pr s i)) (congrArg (fun x => HasPlus.plus s.total x) (src_pr t i)))), Eq.trans (tgt_comp (HasPlus.plus (s.inc i) (t.inc i)) (HasPlus.plus (s.pr i) (t.pr i))) (Eq.trans (tgt_plusP (s.inc i) (t.inc i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.inc i).tgt) (tgt_inc s i)) (congrArg (fun x => HasPlus.plus s.total x) (tgt_inc t i))))⟩

@[simp] theorem pointPlus_total : (s.pointPlus t).total = (Sheet.HasPlus.plus s.total t.total) := rfl

@[simp] theorem pointPlus_part (i : ι) :
    (s.pointPlus t).part i = (Sheet.HasPlus.plus (s.part i) (t.part i)) := rfl

@[simp] theorem pointPlus_inc (i : ι) :
    (s.pointPlus t).inc i = (Sheet.HasPlus.plus (s.inc i) (t.inc i)) := rfl

@[simp] theorem pointPlus_pr (i : ι) :
    (s.pointPlus t).pr i = (Sheet.HasPlus.plus (s.pr i) (t.pr i)) := rfl

theorem pointPlus_box (U V : ι → C.Cut) :
    ((s.pointPlus t).box fun i => (s.part i).box (t.part i) (U i) (V i)) =
      s.total.box t.total (s.box U) (t.box V) := by
  apply Sheet.Cut.ext; intro x
  simp only [Stack.mem_box, Ob.mem_box, pointPlus_total, pointPlus_pr]
  have h (i : ι) : ((Sheet.HasPlus.plus (s.pr i) (t.pr i))) x ∈ ((Sheet.HasPlus.plus (s.part i) (t.part i))).full := by exact wt_mem (apply_mem (HasPlus.plus (s.pr i) (t.pr i)) x) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus (s.part i) (t.part i)).full) (Eq.trans (tgt_plusP (s.pr i) (t.pr i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.pr i).tgt) (tgt_pr s i)) (congrArg (fun x => HasPlus.plus (s.part i) x) (tgt_pr t i))))) (le_refl (HasPlus.plus (s.part i) (t.part i)).full))
  have h₁ : s.total.fst t.total x ∈ s.total.full := by exact wt_mem (apply_mem (s.total.fst t.total) x) (Eq.mpr (congrArg (fun x => x.full ≤ s.total.full) (tgt_fst s.total t.total)) (le_refl s.total.full))
  have h₂ : s.total.snd t.total x ∈ t.total.full := by exact wt_mem (apply_mem (s.total.snd t.total) x) (Eq.mpr (congrArg (fun x => x.full ≤ t.total.full) (tgt_snd s.total t.total)) (le_refl t.total.full))
  have h₀ (i : ι) : ((Sheet.HasPlus.plus (s.pr i) (t.pr i))) x ∈ ((s.part i).plus (t.part i)).full := h i
  simp [h₀, h₁, h₂, forall_and]
  intro _ _
  rfl

theorem pointPlus_pack (x y : ι → C.El) :
    ((s.pointPlus t).pack fun i => (s.part i).zip (t.part i) (x i) (y i)) =
      s.total.zip t.total (s.pack x) (t.pack y) := by
  refine (s.pointPlus t).el_ext (pack_mem ..) (by exact wt_mem (zip_memP s.total t.total (pack s x) (pack t y)) (Eq.mpr (congrArg (fun x => (HasPlus.plus s.total t.total).full ≤ x.full) (pointPlus_total s t)) (le_refl (HasPlus.plus s.total t.total).full))) fun i => ?_
  rw [pr_pack]
  simp

theorem pointPlus_diag (s' t' : C.Stack ι) {f g : ι → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (s'.part i)))
    (hg : ∀ i, (Sheet.Arr.On (g i) (t.part i) (t'.part i))) :
    ((s.pointPlus t).diag (s'.pointPlus t') fun i => (Sheet.HasPlus.plus (f i) (g i))) =
      (Sheet.HasPlus.plus (s.diag s' f) (t.diag t' g)) := by
  refine (s.pointPlus t).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP (s.diag s' f) (t.diag t' g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.diag t' g).src) (src_diag s s' f)) (congrArg (fun x => HasPlus.plus s.total x) (src_diag t t' g)))) (Eq.symm (pointPlus_total s t)), Eq.trans (Eq.trans (tgt_plusP (s.diag s' f) (t.diag t' g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t.diag t' g).tgt) (tgt_diag s s' f)) (congrArg (fun x => HasPlus.plus s'.total x) (tgt_diag t t' g)))) (Eq.symm (pointPlus_total s' t'))⟩) fun i => ?_
  rw [diag_inc]
  · (focus (rewrite [pointPlus_inc, pointPlus_inc, plus_comp_plus, plus_comp_plus, diag_inc s s' hf, diag_inc t t' hg]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_diag s s' f)); exact Eq.trans (tgt_inc t i) (Eq.symm (src_diag t t' g)); exact Eq.trans ((fun i => (on_iff.mp (hf i)).right) i) (Eq.symm (src_inc s' i)); exact Eq.trans ((fun i => (on_iff.mp (hg i)).right) i) (Eq.symm (src_inc t' i)); try with_reducible rfl))
  exact fun i => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).src) ((fun i => (on_iff.mp (hf i)).left) i)) (congrArg (fun x => HasPlus.plus (s.part i) x) ((fun i => (on_iff.mp (hg i)).left) i)))) (Eq.symm (pointPlus_part s t i)), Eq.trans (Eq.trans (tgt_plusP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).tgt) ((fun i => (on_iff.mp (hf i)).right) i)) (congrArg (fun x => HasPlus.plus (s'.part i) x) ((fun i => (on_iff.mp (hg i)).right) i)))) (Eq.symm (pointPlus_part s' t' i))⟩
end
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C09.Chart.Stack.lean
section
section
noncomputable section
section
open Sheet Sheet.Arr Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
variable {G : Sheet} {ι : Type*} [Finite ι] {f : ι → G.Arr}
theorem PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Stack.graph_diag (s t : G.Stack ι)
    (on : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).graph = (s.pointPlus t).box (fun i => (f i).graph) := by
  let g i := (f i).src.id.pair (f i)
  have hg i : (Sheet.Arr.On (g i) (s.part i) ((s.pointPlus t).part i)) := by
    have := on i
    dsimp [g]
    exact on_iff.mpr ⟨Eq.trans (src_pair (f i).src.id (f i)) (Eq.trans (src_id (f i).src) (on_iff.mp this).left), Eq.trans (tgt_pairP (f i).src.id (f i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (f i).tgt) (Eq.trans (tgt_id (f i).src) (on_iff.mp this).left)) (congrArg (fun x => HasPlus.plus (s.part i) x) (on_iff.mp this).right))⟩
  have e : s.total.id.pair (s.diag t f) = s.diag (s.pointPlus t) g := by
    refine s.inc_ext (by exact on_iff.mpr ⟨Eq.trans (src_pair s.total.id (s.diag t f)) (src_id s.total), Eq.trans (Eq.trans (tgt_pairP s.total.id (s.diag t f)) (Eq.trans (congrArg (fun x => HasPlus.plus x (s.diag t f).tgt) (tgt_id s.total)) (congrArg (fun x => HasPlus.plus s.total x) (Stack.tgt_diag s t f)))) (Eq.symm (Stack.pointPlus_total s t))⟩) (s.diag_on ..) fun i => ?_
    have := on i
    (focus (rewrite [s.diag_inc _ hg, pair_comp, id_comp, s.diag_inc _ on, s.pointPlus_inc]; rotate_left; exact Stack.tgt_inc s i; exact Eq.trans (src_id s.total) (Eq.symm (Stack.src_diag s t f)); try with_reducible rfl))
    dsimp [g]
    (focus (rewrite [plus_pair, comp_id]; rotate_left; exact Eq.trans (Stack.src_inc s i) (Eq.symm (on_iff.mp this).left); exact Eq.trans (Eq.trans (tgt_id (f i).src) (on_iff.mp this).left) (Eq.symm (Stack.src_inc s i)); exact Eq.trans (on_iff.mp this).right (Eq.symm (Stack.src_inc t i)); try with_reducible rfl))
  rw [graph, s.src_diag, e, s.im_diag _ hg]
  rfl
end
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet Sheet.Arr Sheet.Ob
variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B : S.F}
  {ι : Type*} {X Y : G.Cut}
namespace Law
variable (hc : c.Law)
include hc

theorem finset_sup (oa : S.Ok A) {s : Finset ι} {U : ι → G.Cut}
    (h : ∀ i ∈ s, c.Reg A (U i)) :
    c.Reg A (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact hc.bot oa
  | @insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact hc.sup (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem add_le_sup (hx : c.Reg A X) (hy : c.Reg A Y) (d : Disjoint X Y) :
    c.deg A X + c.deg A Y ≤ c.deg A (X ⊔ Y) := by
  have h := hc.supermod hx hy
  rwa [d.eq_bot, hc.deg_bot (hc.ok hx), zero_add] at h
end Law
namespace Integral
variable {p : G.Arr} (hp : c.Integral A A p) (hc : c.Law)
include hp hc

theorem pinch (hx : c.Reg A X) : c.Reg A (p.pinch X) :=
  hc.sup (hc.inf hx (hp.ker hc)) (hp.map hc hx)
variable (e : p.Proj (S.η A))
include e

theorem deg_sup (hx : c.Reg A X) (hy : c.Reg A Y)
    (lx : X ≤ p.im) (ly : Y ≤ p.ker) :
    c.deg A (X ⊔ Y) = c.deg A X + c.deg A Y := by
  apply le_antisymm _ (hc.add_le_sup hx hy (e.disjoint.mono lx ly))
  rw [sup_comm, add_comm]
  have h := hp.deg_map hc (hc.sup hy hx)
  have z : p.map Y = ⊥ := le_bot_iff.mp ((p.map_mono ly).trans_eq p.map_ker)
  rwa [sup_inf_assoc_of_le X ly, (e.disjoint.mono_left lx).eq_bot, sup_bot_eq,
    Arr.map_sup, e.map_of_le lx, z, bot_sup_eq] at h

theorem deg_pinch (hx : c.Reg A X) :
    c.deg A (p.pinch X) = c.deg A (X ⊓ p.ker) + c.deg A (p.map X) := by
  rw [add_comm, ← hp.deg_sup hc e (hp.map hc hx) (hc.inf hx (hp.ker hc))
    (map_le_im ..) inf_le_right, Arr.pinch, sup_comm]

theorem le_pinch (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (p.pinch X) := by
  rw [hp.deg_pinch hc e hx]
  exact hp.deg_map hc hx

theorem tight_proj : c.Tight A A p := by
  refine ⟨hp, ?_⟩
  rw [add_comm, ← hp.deg_sup hc e (hp.im hc) (hp.ker hc) le_rfl le_rfl, e.sup]
  rfl
end Integral

theorem Law.deg_finset_sup (hc : c.Law) (oa : S.Ok A) {s : Finset ι} {U : ι → G.Cut}
    (h : ∀ i ∈ s, c.Reg A (U i))
    (proj : ∀ i ∈ s, ∃ p : G.Arr, c.Integral A A p ∧ p.Proj (S.η A) ∧ U i ≤ p.im ∧
      ∀ j ∈ s, i ≠ j → U j ≤ p.ker) :
    c.deg A (s.sup U) = ∑ i ∈ s, c.deg A (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, hc.deg_bot oa, Finset.sum_empty]
  | @insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    have r j (hj : j ∈ s) := h j (sub hj)
    obtain ⟨p,hp,e,li,l⟩ := proj i hm
    have le : s.sup U ≤ p.ker := Finset.sup_le fun j hj =>
      l j (sub hj) (fun he => hi (he.symm ▸ hj))
    rw [Finset.sup_insert, hp.deg_sup hc e (h i hm) (hc.finset_sup oa r) li le, ih r,
      Finset.sum_insert hi]
    intro j hj
    obtain ⟨p,hp,e,lj,l⟩ := proj j (sub hj)
    exact ⟨p,hp,e,lj,fun k hk => l k (sub hk)⟩
namespace Stable
section
variable [Finite ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem box {U : ι → G.Cut} (h : ∀ i, c.Reg (a i) (U i)) :
    c.Reg A (s.box U) := by
  let := Fintype.ofFinite ι
  rw [s.box_eq]
  exact hc.finset_sup hs.ok fun i _ => (hs.inc i).map hc (h i)

theorem reg_box_iff {U : ι → G.Cut} (le : ∀ i, U i ≤ (s.part i).full) :
    c.Reg A (s.box U) ↔ ∀ i, c.Reg (a i) (U i) :=
  ⟨fun h i => s.map_pr_box le i ▸ (hs.pr i).map hc h, hs.box hc⟩

theorem proj (i : ι) : c.Integral A A (s.proj i) :=
  (hs.inc i).comp hc (hs.pr i)

theorem echelon (hx : c.Reg A X) : c.Reg A (s.echelon X) :=
  s.echelon_induction _ hx fun i _ h => (hs.proj hc i).pinch hc h

theorem le_echelon (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (s.echelon X) :=
  (s.echelon_induction (fun W => c.Reg A W ∧ c.deg A X ≤ c.deg A W) ⟨hx, le_rfl⟩
    (fun i _ h => ⟨(hs.proj hc i).pinch hc h.1, h.2.trans
      ((hs.proj hc i).le_pinch hc (hs.total ▸ s.proj_proj i) h.1)⟩)).2
end
section
variable [Fintype ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem deg_box {U : ι → G.Cut} (h : ∀ i, c.Reg (a i) (U i)) :
    c.deg A (s.box U) = ∑ i, c.deg (a i) (U i) := by
  rw [s.box_eq, hc.deg_finset_sup hs.ok (fun i _ => (hs.inc i).map hc (h i))]
  · exact Finset.sum_congr rfl fun i _ =>
      (hs.tight_inc hc i).deg_map_mono hc (s.mono_inc i) (h i)
  · have le i : (s.inc i).map (U i) ≤ (s.proj i).im := by
      rw [Stack.proj, im_comp, (s.epi_pr i).im, map_full (by simp)]
      exact map_le_im ..
    intro i _
    refine ⟨_, hs.proj hc i, hs.total ▸ s.proj_proj i, le i, fun j _ ne => (le j).trans ?_⟩
    rw [← comp_eq_zero_iff (by simp), s.proj_proj_ne ne, s.src_proj, s.tgt_proj]

theorem d_eq : c.d A = ∑ i, c.d (a i) := by
  rw [d, ← hs.total, ← s.box_full, show s.part = _ from funext hs.part]
  exact hs.deg_box hc fun i => hc.full (hs.ok_part i)
end
section
variable [Finite ι] {s t : G.Stack ι} {a b : ι → S.F} {f : ι → G.Arr}
  (hs : c.Stable s a A) (hc : c.Law) (ht : c.Stable t b B)
include hs hc ht

theorem pointPlus :
    c.Stable (s.pointPlus t) (fun i => S.plus (a i) (b i)) (S.plus A B) where
  ok := S.ok_plus hs.ok ht.ok
  total := by rw [Stack.pointPlus_total, hs.total, ht.total, S.eta_plus]
  inc i := (hs.inc i).plus hc (ht.inc i)
  pr i := (hs.pr i).plus hc (ht.pr i)

theorem integral_diag_iff (on : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    c.Integral A B (s.diag t f) ↔ ∀ i, c.Integral (a i) (b i) (f i) := by
  refine ⟨fun h i => ?_, hs.integral_diag hc ht⟩
  have := on i
  have r := (ht.pr i).comp hc (h.comp hc (hs.inc i))
  (focus (rewrite [s.diag_inc _ on, ← comp_assoc, t.pr_inc, id_comp] at r; rotate_left; exact (on_iff.mp this).right; try with_reducible rfl))
  exact r

theorem rational_diag_iff (on : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    c.Rational A B (s.diag t f) ↔ ∀ i, c.Rational (a i) (b i) (f i) := by
  refine ⟨fun h i => ?_, hs.rational_diag hc ht⟩
  have := on i
  have r := (ht.pr i).toRational.comp hc (h.comp hc (hs.inc i).toRational)
  (focus (rewrite [s.diag_inc _ on, ← comp_assoc, t.pr_inc, id_comp] at r; rotate_left; exact (on_iff.mp this).right; try with_reducible rfl))
  exact r

theorem tight_diag (h : ∀ i, c.Tight (a i) (b i) (f i)) :
    c.Tight A B (s.diag t f) := by
  let := Fintype.ofFinite ι
  refine ⟨hs.integral_diag hc ht (fun i => (h i).toIntegral), ?_⟩
  have on i : (Sheet.Arr.On (f i) (s.part i) (t.part i)) := by
    rw [hs.part, ht.part]
    exact (h i).on
  rw [s.ker_diag t on, s.im_diag t on, hs.deg_box hc (fun i => (h i).ker hc),
    ht.deg_box hc (fun i => (h i).im hc), ← Finset.sum_add_distrib, hs.d_eq hc]
  exact Finset.sum_congr rfl fun i _ => (h i).deg_ker_im

theorem tight_diag_iff (on : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    c.Tight A B (s.diag t f) ↔ ∀ i, c.Tight (a i) (b i) (f i) := by
  let := Fintype.ofFinite ι
  refine ⟨fun hf i => ?_, hs.tight_diag hc ht⟩
  have h := (hs.integral_diag_iff hc ht on).mp hf.toIntegral
  have e := hf.deg_ker_im.symm
  rw [s.ker_diag t on, s.im_diag t on, hs.deg_box hc (fun i => (h i).ker hc),
    ht.deg_box hc (fun i => (h i).im hc), ← Finset.sum_add_distrib, hs.d_eq hc,
    Finset.sum_eq_sum_iff_of_le (fun i _ => (h i).deg_ker_im_ge hc)] at e
  exact ⟨h i, (e i (Finset.mem_univ i)).symm⟩
end

theorem pole_diag [Fintype ι] {s t : G.Stack ι} {a b : ι → S.F} {f : ι → G.Arr}
    (hs : c.Stable s a A) (hc : c.Law) (ht : c.Stable t b B)
    (h : ∀ i, c.Rational (a i) (b i) (f i)) :
    c.pole A B (s.diag t f) = ∑ i, c.pole (a i) (b i) (f i) := by
  have on i : (Sheet.Arr.On (f i) (s.part i) (t.part i)) := by
    rw [hs.part, ht.part]
    exact (h i).on
  rw [pole, s.graph_diag t on, hs.d_eq hc,
    (hs.pointPlus hc ht).deg_box hc (fun i => (h i).reg), ← Finset.sum_sub_distrib]
  rfl
end Stable

theorem Law.stable_unique (hc : c.Law) (oa : S.Ok A) [Unique ι] :
    c.Stable (Stack.unique ι (S.η A)) (fun _ => A) A where
  ok := oa
  total := rfl
  inc _ := hc.integral_id oa
  pr _ := hc.integral_id oa

theorem Law.stable_pair (hc : c.Law) (oa : S.Ok A) (ob : S.Ok B) :
    c.Stable (Stack.pair (S.η A) (S.η B)) (fun i => cond i B A) (S.plus A B) where
  ok := S.ok_plus oa ob
  total := (S.eta_plus A B).symm
  inc
    | false => hc.integral_inl oa ob
    | true => hc.integral_inr oa ob
  pr
    | false => hc.integral_fst oa ob
    | true => hc.integral_snd oa ob

theorem Rational.pole_plus {A' B' : S.F} {f g} (hf : c.Rational A B f)
    (hc : c.Law) (hg : c.Rational A' B' g) :
    c.pole (S.plus A A') (S.plus B B') ((Sheet.HasPlus.plus f g)) = c.pole A B f + c.pole A' B' g := by
  have e := (hc.stable_pair hf.ok_src hg.ok_src).pole_diag hc
    (hc.stable_pair hf.ok_tgt hg.ok_tgt) (f := fun i => cond i g f)
    (by rintro (_|_); exact hf; exact hg)
  rw [Stack.pair_diag, Fintype.sum_bool, add_comm] at e
  · exact e
  · rintro (_|_)
    · exact hf.on
    · exact hg.on
namespace Stable
variable [Finite ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem plus {κ : Type*} [Finite κ] {t : G.Stack κ} {b : κ → S.F}
    (ht : c.Stable t b B) :
    c.Stable (s.plus t) (Sum.elim a b) (S.plus A B) where
  ok := S.ok_plus hs.ok ht.ok
  total := by rw [Stack.plus_total, hs.total, ht.total, S.eta_plus]; rfl
  inc := by
    rw [Stack.plus_inc, hs.total, ht.total]
    rintro (i|j)
    · exact (hc.integral_inl hs.ok ht.ok).comp hc (hs.inc i)
    · exact (hc.integral_inr hs.ok ht.ok).comp hc (ht.inc j)
  pr := by
    rw [Stack.plus_pr, hs.total, ht.total]
    rintro (i|j)
    · exact (hs.pr i).comp hc (hc.integral_fst hs.ok ht.ok)
    · exact (ht.pr j).comp hc (hc.integral_snd hs.ok ht.ok)

theorem sigma {κ : ι → Type*} [∀ i, Finite (κ i)] {t : ∀ i, G.Stack (κ i)}
    {b : ∀ i, κ i → S.F} (ht : ∀ i, c.Stable (t i) (b i) (a i)) {h} :
    c.Stable (s.sigma t h) (fun p => b p.1 p.2) A where
  ok := hs.ok
  total := hs.total
  inc p := (hs.inc p.1).comp hc ((ht p.1).inc p.2)
  pr p := ((ht p.1).pr p.2).comp hc (hs.pr p.1)

theorem prod {κ : Type*} [Finite κ] {t : ι → G.Stack κ}
    {b : ι → κ → S.F} (ht : ∀ i, c.Stable (t i) (b i) (a i)) {h} :
    c.Stable (s.prod t h) (fun p => b p.1 p.2) A where
  ok := hs.ok
  total := hs.total
  inc p := (hs.inc p.1).comp hc ((ht p.1).inc p.2)
  pr p := ((ht p.1).pr p.2).comp hc (hs.pr p.1)

theorem change_total {Z : G.Ob} (e : c.Isom A B Z.id) :
    c.Stable s a B where
  ok := e.ok_tgt
  total := hs.total.trans (e.on.src.symm.trans e.on.tgt)
  inc i := (hs.inc i).change_tgt hc e
  pr i := (hs.pr i).change_src hc e

theorem change_parts {b : ι → S.F} {Z : ι → G.Ob}
    (e : ∀ i, c.Isom (a i) (b i) (Z i).id) :
    c.Stable s b A where
  ok := hs.ok
  total := hs.total
  inc i := (hs.inc i).change_src hc (e i)
  pr i := (hs.pr i).change_tgt hc (e i)

theorem isom_total (ht : c.Stable s a B) :
    c.Isom A B s.total.id :=
  s.compare_self ▸ hs.isom_compare hc ht

theorem of_compare {t : G.Stack ι} (h : s.part = t.part)
    (e : c.Isom A B (s.compare t)) :
    c.Stable t a B where
  ok := e.ok_tgt
  total := by simpa using e.on.tgt
  inc i := s.compare_inc t h i ▸ e.toIntegral.comp hc (hs.inc i)
  pr i := by
    rw [← e.integral_pre hc e.iso.epi
      (by simpa using e.on.tgt), s.pr_compare t h]
    exact hs.pr i
end Stable
namespace Full
variable [G.Ab]
universe u

private theorem build {ι : Type u} [Fintype ι] (q : S.Shapes) (O : S.F) :
    ∀ (a : ι → S.F),
      ∃ (s : G.Stack ι) (A : S.F),
        ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O → (∀ i, S.Ok (a i)) →
          c.Stable s a A := by
  refine Fintype.induction_empty_option (P := fun ι _ =>
    ∀ (a : ι → S.F),
      ∃ (s : G.Stack ι) (A : S.F),
        ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O → (∀ i, S.Ok (a i)) →
          c.Stable s a A) ?_ ?_ ?_ ι
  · intro α β _ e ih a
    have : Finite α := Finite.of_equiv _ e.symm
    obtain ⟨s,A,hs⟩ := ih (fun i => a (e i))
    refine ⟨s.reindex e.symm, A, fun c hc hf oo oa => ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      (hs c hc hf oo (fun i => oa _)).reindex e.symm
  · intro a
    let s : G.Stack PEmpty.{u+1} := (Stack.zero G).reindex (Equiv.equivOfIsEmpty _ _)
    let f := ((S.η O).sub ⊥).zero 0
    refine ⟨s, q.move (q.sub O ⊥) f, fun c hc hf oo _ => ?_⟩
    have iso : f.Iso :=
      ⟨(ker_zero ..).trans ((full_sub_eq_bot bot_le).mpr rfl),
        (im_zero ..).trans full_zero.symm⟩
    have h := hf.incl (hc.bot oo)
    have e := hf.move (f := f) h.ok_src ((src_incl ..).symm.trans h.on.src : f.src = _) iso
    exact ⟨e.ok_tgt, e.on.tgt, fun i => i.elim, fun i => i.elim⟩
  · intro α _ ih a
    obtain ⟨s,A,hs⟩ := ih (fun i => a (some i))
    let B := a none
    let e : Option α ≃ α ⊕ Unit := Equiv.optionEquivSumPUnit α
    refine ⟨(s.plus (Stack.unique Unit (S.η B))).reindex e, S.plus A B,
      fun c hc hf oo oa => ?_⟩
    have h := ((hs c hc hf oo (fun i => oa _)).plus hc
      (hc.stable_unique (ι := Unit) (oa none))).reindex e
    exact (show (fun i => Sum.elim (fun j => a (some j)) (fun _ => a none) (e i)) = a
      from funext fun i => by cases i <;> rfl) ▸ h
variable [Finite ι] {q : S.Shapes} {O : S.F}

private theorem exists_spec (q : S.Shapes) (O : S.F) (s : G.Stack ι) (a : ι → S.F) :
    ∃ A, q.TotalSpec O s a A := by
  let := Fintype.ofFinite ι
  obtain ⟨t,B,h⟩ := build q O a
  refine ⟨q.move B (t.compare s), fun c hc hf oo oa eq => ?_⟩
  have ht := h c hc hf oo oa
  have same : t.part = s.part := funext fun i => (ht.part i).trans (eq i).symm
  exact ht.of_compare hc same
    (hf.move ht.ok (by simpa using ht.total) (t.iso_compare s same))

theorem total (hf : c.Full q) (hc : c.Law) (oo : S.Ok O) {s : G.Stack ι} {a : ι → S.F}
    (oa : ∀ i, S.Ok (a i)) (eq : ∀ i, s.part i = S.η (a i)) :
    c.Stable s a (q.total O s a) := by
  have h := (q.totalChoice O s a).2 (exists_spec q O s a) c hc hf oo oa eq
  exact h.change_total hc (hf.move h.ok (f := s.total.id) h.total (iso_id _))

theorem amp (hf : c.Full q) (hc : c.Law) (oa : S.Ok A) {s : G.Stack ι}
    (eq : ∀ i, s.part i = S.η A) :
    c.Stable s (fun _ => A) (q.amp A s) :=
  hf.total hc oa (fun _ => oa) eq
end Full
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end
end
