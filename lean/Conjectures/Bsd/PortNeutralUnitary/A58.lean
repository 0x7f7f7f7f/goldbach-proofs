import Conjectures.Bsd.PortNeutralUnitary.A57

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C09.Chart.FreeLaw.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet}

structure Over3 (s t : G.Slice) (f g : G.Arr) : Prop where
  arr : (Sheet.Arr.On f s.host t.host)
  obj : (Sheet.Arr.On g s.obj t.obj)
  iso : g.Iso
  sq : ∃ h : G.Arr, ((Sheet.Arr.On h s.mid t.mid)) ∧ h.Iso ∧
    (Sheet.Arr.comp f s.i) = (Sheet.Arr.comp t.i h) ∧ (Sheet.Arr.comp g s.p) = (Sheet.Arr.comp t.p h)
namespace Over3
variable {s t : G.Slice} {f g : G.Arr}

lemma passesOver (k : Over3 s t f g) (hs : s.Valid) (ht : t.Valid) :
    s.Over t f g := by
  obtain ⟨h,nh,_,a,b⟩ := k.sq
  exact ⟨hs,ht,k.arr,k.obj,h,nh,a,b⟩

lemma pull (k : Over3 s t f g) (hs : s.Valid) (ht : t.Valid)
    {X} (hx : X ≤ s.obj.full) : t.pull (g.map X) = f.map (s.pull X) := by
  obtain ⟨h,nh,ih,a,b⟩ := k.sq
  have ng := k.obj
  have sp := hs.p
  have tp := ht.p
  have p : h.comap (t.p.comap (g.map X)) = s.p.comap X := by
    (focus (rewrite [← comap_comp, ← b, comap_comp, k.iso.mono.comap_map (by rwa [ng.src])]; rotate_left; exact Eq.trans (Slice.Valid.tgt_p hs) (Eq.symm (on_iff.mp ng).left); exact Eq.trans (on_iff.mp nh).right (Eq.symm (Slice.Valid.src_p ht)); try with_reducible rfl))
  rw [Slice.pull,Slice.pull, ← map_comp,a,map_comp, ← p,ih.epi.map_comap]
  exact le_trans (comap_le_full t.p (g.map X)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ h.tgt.full) (Slice.Valid.src_p ht)) (congrArg (fun x => t.mid.full ≤ x.full) (on_iff.mp nh).right)) (le_refl t.mid.full))

lemma ident (hs : s.Valid) : Over3 s s s.host.id s.obj.id := by
  refine ⟨by exact on_iff.mpr ⟨src_id s.host, tgt_id s.host⟩, by exact on_iff.mpr ⟨src_id s.obj, tgt_id s.obj⟩, by exact iso_id s.obj, s.mid.id, by exact on_iff.mpr ⟨src_id s.mid, tgt_id s.mid⟩, by exact iso_id s.mid, ?_, ?_⟩
  · rw [id_comp hs.i.tgt, comp_id hs.i.src]
  · rw [id_comp hs.p.tgt, comp_id hs.p.src]

lemma swap (hs : s.Valid) (ht : t.Valid) :
    Over3 ((Sheet.HasPlus.plus s t)) ((Sheet.HasPlus.plus t s)) (s.host.plusSwap t.host) (s.obj.plusSwap t.obj) :=
  ⟨by exact on_iff.mpr ⟨Eq.trans (src_plusSwap s.host t.host) (Eq.symm (Slice.host_plus s t)), Eq.trans (tgt_plusSwap s.host t.host) (Eq.symm (Slice.host_plus t s))⟩, by exact on_iff.mpr ⟨Eq.trans (src_plusSwap s.obj t.obj) (Eq.symm (Slice.obj_plusP s t)), Eq.trans (tgt_plusSwap s.obj t.obj) (Eq.symm (Slice.obj_plusP t s))⟩, by exact iso_plusSwap s.obj t.obj, s.mid.plusSwap t.mid, by exact on_iff.mpr ⟨Eq.trans (src_plusSwap s.mid t.mid) (Eq.symm (Slice.mid_plus s t)), Eq.trans (tgt_plusSwap s.mid t.mid) (Eq.symm (Slice.mid_plus t s))⟩, by exact iso_plusSwap s.mid t.mid,
    hs.i.plusSwap_nat ht.i, hs.p.plusSwap_nat ht.p⟩

lemma assoc {u : G.Slice} (hs : s.Valid) (ht : t.Valid) (hu : u.Valid) :
    Over3 ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus s t))) u)) ((Sheet.HasPlus.plus s ((Sheet.HasPlus.plus t u))))
      (s.host.plusAssoc t.host u.host) (s.obj.plusAssoc t.obj u.obj) :=
  ⟨by exact on_iff.mpr ⟨Eq.trans (src_plusAssoc s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_plus (HasPlus.plus s t) u) (congrArg (fun x => HasPlus.plus x u.host) (Slice.host_plus s t)))), Eq.trans (tgt_plusAssoc s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_plus s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.host x) (Slice.host_plus t u))))⟩, by exact on_iff.mpr ⟨Eq.trans (src_plusAssoc s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_plusP (HasPlus.plus s t) u) (congrArg (fun x => HasPlus.plus x u.obj) (Slice.obj_plusP s t)))), Eq.trans (tgt_plusAssoc s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_plusP s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.obj x) (Slice.obj_plusP t u))))⟩, by exact iso_plusAssoc s.obj t.obj u.obj, s.mid.plusAssoc t.mid u.mid, by exact on_iff.mpr ⟨Eq.trans (src_plusAssoc s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_plus (HasPlus.plus s t) u) (congrArg (fun x => HasPlus.plus x u.mid) (Slice.mid_plus s t)))), Eq.trans (tgt_plusAssoc s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_plus s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.mid x) (Slice.mid_plus t u))))⟩, by exact iso_plusAssoc s.mid t.mid u.mid,
    hs.i.plusAssoc_nat ht.i hu.i, hs.p.plusAssoc_nat ht.p hu.p⟩

lemma shear (k : s.Over t f g) :
    Over3 ((Sheet.HasPlus.plus s t)) ((Sheet.HasPlus.plus s t)) f.shear g.shear := by
  obtain ⟨hs,ht,nf,ng,h,nh,a,b⟩ := k
  have si := hs.i
  have ti := ht.i
  have sp := hs.p
  have tp := ht.p
  refine ⟨by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp nf).left) (congrArg (fun x => HasPlus.plus s.host x) (on_iff.mp nf).right))) (Eq.symm (Slice.host_plus s t)), Eq.trans (Eq.trans (tgt_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp nf).left) (congrArg (fun x => HasPlus.plus s.host x) (on_iff.mp nf).right))) (Eq.symm (Slice.host_plus s t))⟩, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_shear g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp ng).left) (congrArg (fun x => HasPlus.plus s.obj x) (on_iff.mp ng).right))) (Eq.symm (Slice.obj_plusP s t)), Eq.trans (Eq.trans (tgt_shear g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp ng).left) (congrArg (fun x => HasPlus.plus s.obj x) (on_iff.mp ng).right))) (Eq.symm (Slice.obj_plusP s t))⟩, iso_shear _, h.shear, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_shear h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.tgt) (on_iff.mp nh).left) (congrArg (fun x => HasPlus.plus s.mid x) (on_iff.mp nh).right))) (Eq.symm (Slice.mid_plus s t)), Eq.trans (Eq.trans (tgt_shear h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.tgt) (on_iff.mp nh).left) (congrArg (fun x => HasPlus.plus s.mid x) (on_iff.mp nh).right))) (Eq.symm (Slice.mid_plus s t))⟩, iso_shear _, ?_, ?_⟩
  · exact (shear_square (by exact on_iff.mpr ⟨Eq.trans (Slice.Valid.src_i hs) (Eq.symm (on_iff.mp nh).left), Eq.trans (Slice.Valid.tgt_i hs) (Eq.symm (on_iff.mp nf).left)⟩) (by exact on_iff.mpr ⟨Eq.trans (Slice.Valid.src_i ht) (Eq.symm (on_iff.mp nh).right), Eq.trans (Slice.Valid.tgt_i ht) (Eq.symm (on_iff.mp nf).right)⟩) a.symm).symm
  · exact (shear_square (by exact on_iff.mpr ⟨Eq.trans (Slice.Valid.src_p hs) (Eq.symm (on_iff.mp nh).left), Eq.trans (Slice.Valid.tgt_p hs) (Eq.symm (on_iff.mp ng).left)⟩) (by exact on_iff.mpr ⟨Eq.trans (Slice.Valid.src_p ht) (Eq.symm (on_iff.mp nh).right), Eq.trans (Slice.Valid.tgt_p ht) (Eq.symm (on_iff.mp ng).right)⟩) b.symm).symm

lemma swap23 {u : G.Slice} (hs : s.Valid) (ht : t.Valid) (hu : u.Valid) :
    Over3 ((Sheet.HasPlus.plus s ((Sheet.HasPlus.plus t u)))) ((Sheet.HasPlus.plus s ((Sheet.HasPlus.plus u t))))
      ((Sheet.HasPlus.plus s.host.id (t.host.plusSwap u.host))) ((Sheet.HasPlus.plus s.obj.id (t.obj.plusSwap u.obj))) := by
  refine ⟨by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP s.host.id (plusSwap t.host u.host)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.host u.host).src) (src_id s.host)) (congrArg (fun x => HasPlus.plus s.host x) (src_plusSwap t.host u.host)))) (Eq.symm (Eq.trans (Slice.host_plus s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.host x) (Slice.host_plus t u)))), Eq.trans (Eq.trans (tgt_plusP s.host.id (plusSwap t.host u.host)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.host u.host).tgt) (tgt_id s.host)) (congrArg (fun x => HasPlus.plus s.host x) (tgt_plusSwap t.host u.host)))) (Eq.symm (Eq.trans (Slice.host_plus s (HasPlus.plus u t)) (congrArg (fun x => HasPlus.plus s.host x) (Slice.host_plus u t))))⟩, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP s.obj.id (plusSwap t.obj u.obj)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.obj u.obj).src) (src_id s.obj)) (congrArg (fun x => HasPlus.plus s.obj x) (src_plusSwap t.obj u.obj)))) (Eq.symm (Eq.trans (Slice.obj_plusP s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.obj x) (Slice.obj_plusP t u)))), Eq.trans (Eq.trans (tgt_plusP s.obj.id (plusSwap t.obj u.obj)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.obj u.obj).tgt) (tgt_id s.obj)) (congrArg (fun x => HasPlus.plus s.obj x) (tgt_plusSwap t.obj u.obj)))) (Eq.symm (Eq.trans (Slice.obj_plusP s (HasPlus.plus u t)) (congrArg (fun x => HasPlus.plus s.obj x) (Slice.obj_plusP u t))))⟩, by exact Iso.plus (iso_id s.obj) (iso_plusSwap t.obj u.obj), (Sheet.HasPlus.plus s.mid.id (t.mid.plusSwap u.mid)), by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_plusP s.mid.id (plusSwap t.mid u.mid)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.mid u.mid).src) (src_id s.mid)) (congrArg (fun x => HasPlus.plus s.mid x) (src_plusSwap t.mid u.mid)))) (Eq.symm (Eq.trans (Slice.mid_plus s (HasPlus.plus t u)) (congrArg (fun x => HasPlus.plus s.mid x) (Slice.mid_plus t u)))), Eq.trans (Eq.trans (tgt_plusP s.mid.id (plusSwap t.mid u.mid)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap t.mid u.mid).tgt) (tgt_id s.mid)) (congrArg (fun x => HasPlus.plus s.mid x) (tgt_plusSwap t.mid u.mid)))) (Eq.symm (Eq.trans (Slice.mid_plus s (HasPlus.plus u t)) (congrArg (fun x => HasPlus.plus s.mid x) (Slice.mid_plus u t))))⟩, by exact Iso.plus (iso_id s.mid) (iso_plusSwap t.mid u.mid), ?_, ?_⟩
  · have si := hs.i
    have ti := ht.i
    have ui := hu.i
    simp only [Slice.i_plus]
    (focus (rewrite [plus_comp_plus, plus_comp_plus, id_comp, comp_id, ti.plusSwap_nat ui]; rotate_left; exact Slice.Valid.src_i hs; exact Slice.Valid.tgt_i hs; exact Eq.trans (tgt_id s.mid) (Eq.symm (Slice.Valid.src_i hs)); exact Eq.trans (tgt_plusSwap t.mid u.mid) (Eq.symm (Eq.trans (src_plusP u.i t.i) (Eq.trans (congrArg (fun x => HasPlus.plus x t.i.src) (Slice.Valid.src_i hu)) (congrArg (fun x => HasPlus.plus u.mid x) (Slice.Valid.src_i ht))))); exact Eq.trans (Slice.Valid.tgt_i hs) (Eq.symm (src_id s.host)); exact Eq.trans (Eq.trans (tgt_plusP t.i u.i) (Eq.trans (congrArg (fun x => HasPlus.plus x u.i.tgt) (Slice.Valid.tgt_i ht)) (congrArg (fun x => HasPlus.plus t.host x) (Slice.Valid.tgt_i hu)))) (Eq.symm (src_plusSwap t.host u.host)); try with_reducible rfl))
  · have sp := hs.p
    have tp := ht.p
    have up := hu.p
    simp only [Slice.p_plus]
    (focus (rewrite [plus_comp_plus, plus_comp_plus, id_comp, comp_id, tp.plusSwap_nat up]; rotate_left; exact Slice.Valid.src_p hs; exact Slice.Valid.tgt_p hs; exact Eq.trans (tgt_id s.mid) (Eq.symm (Slice.Valid.src_p hs)); exact Eq.trans (tgt_plusSwap t.mid u.mid) (Eq.symm (Eq.trans (src_plusP u.p t.p) (Eq.trans (congrArg (fun x => HasPlus.plus x t.p.src) (Slice.Valid.src_p hu)) (congrArg (fun x => HasPlus.plus u.mid x) (Slice.Valid.src_p ht))))); exact Eq.trans (Slice.Valid.tgt_p hs) (Eq.symm (src_id s.obj)); exact Eq.trans (Eq.trans (tgt_plusP t.p u.p) (Eq.trans (congrArg (fun x => HasPlus.plus x u.p.tgt) (Slice.Valid.tgt_p ht)) (congrArg (fun x => HasPlus.plus t.obj x) (Slice.Valid.tgt_p hu)))) (Eq.symm (src_plusSwap t.obj u.obj)); try with_reducible rfl))
end Over3
variable {S : Shell G} {c : Chart S ℝ} {A B C : S.Free} {X Y : G.Cut}
    {f g : G.Arr}

abbrev OK (c : Chart S ℝ) (A : S.Free) :=
  c.SliceOK A.base A.slice

lemma OK.frame (a : OK c A) : (S.free c.Reg).Ok A :=
  .mk a.valid a.host a.lo a.hi
variable (hc : c.Law)
include hc

lemma OK.base (a : OK c A) : S.Ok A.base :=
  hc.ok a.lo

lemma OK.plus (a : OK c A) (b : OK c B) : OK c (A.plus B) where
  valid := a.valid.plus b.valid
  host := by
    change (Sheet.HasPlus.plus A.slice.host B.slice.host) = S.η (S.plus _ _)
    rw [S.eta_plus, a.host, b.host]
  lo := by
    change c.Reg _ ((Sheet.HasPlus.plus A.slice B.slice)).lo
    rw [a.valid.lo_plus b.valid, a.host, b.host]
    exact hc.box a.lo b.lo
  hi := by
    change c.Reg _ ((Sheet.HasPlus.plus A.slice B.slice)).hi
    rw [a.valid.hi_plus b.valid, a.host, b.host]
    exact hc.box a.hi b.hi

lemma ok (a : (S.free c.Reg).Ok A) : OK c A := by
  induction a with
  | mk v e l u => exact ⟨v,e,l,u⟩
  | plus _ _ ih jh => exact ih.plus hc jh

omit hc in
lemma OK.le (a : OK c A) (X) : A.slice.pull X ≤ (S.η A.base).full := by
  rw [←a.host]
  exact a.valid.pull_le X

omit hc in
lemma OK.full (a : OK c A) : c.free.Reg A A.obj.full :=
  ⟨a.frame, le_rfl, by rw [Shell.Free.obj,a.valid.pull_full]; exact a.hi⟩

omit hc in
lemma OK.d (a : OK c A) :
    c.free.d A = c.deg A.base A.slice.hi - c.deg A.base A.slice.lo := by
  rw [Chart.d,free_deg, Shell.free_eta,Shell.Free.obj,a.valid.pull_full]

lemma OK.law (a : OK c A) : (c.free.D A).Law where
  sup hx hy := ⟨a.frame, sup_le hx.2.1 hy.2.1, by
    rw [a.valid.pull_sup]
    exact hc.sup hx.2.2 hy.2.2⟩
  inf hx hy := ⟨a.frame, le_trans inf_le_left hx.2.1, by
    rw [a.valid.pull_inf]
    exact hc.inf hx.2.2 hy.2.2⟩
  bot := ⟨a.frame, bot_le, a.lo⟩
  deg_bot := sub_self _
  supermod {X Y} hx hy := by
    change c.free.deg A X + c.free.deg A Y ≤
      c.free.deg A (X ⊓ Y) + c.free.deg A (X ⊔ Y)
    simp only [free_deg,a.valid.pull_inf,a.valid.pull_sup]
    rw [sub_add_sub_comm, sub_add_sub_comm]
    exact sub_le_sub_right (hc.supermod hx.2.2 hy.2.2) _

omit hc in
lemma OK.iff (a : OK c A) (hx : X ≤ A.obj.full) :
    c.free.Reg A X ↔ c.Reg A.base (A.slice.pull X) :=
  ⟨fun h => h.2.2, fun h => ⟨a.frame,hx,h⟩⟩

lemma OK.box (a : OK c A) (b : OK c B) (hx : X ≤ A.obj.full) (hy : Y ≤ B.obj.full) :
    c.free.Reg (A.plus B) (A.obj.box B.obj X Y) ↔
      c.free.Reg A X ∧ c.free.Reg B Y := by
  rw [a.iff hx, b.iff hy, (a.plus hc b).iff (box_le_full ..)]
  simp only [Shell.Free.plus]
  rw [a.valid.pull_box b.valid, a.host, b.host]
  exact hc.reg_box_iff (a.base hc) (b.base hc) (a.le X) (b.le Y)

lemma deg_box (hx : c.free.Reg A X) (hy : c.free.Reg B Y) :
    c.free.deg (A.plus B) (A.obj.box B.obj X Y) = c.free.deg A X + c.free.deg B Y := by
  have a := ok hc hx.1
  have b := ok hc hy.1
  simp only [free_deg,Shell.Free.plus,Shell.Free.obj]
  rw [a.valid.pull_box b.valid, a.valid.lo_plus b.valid, a.host, b.host,
    hc.deg_box hx.2.2 hy.2.2, hc.deg_box a.lo b.lo, sub_add_sub_comm]

omit hc in
lemma descend (a : OK c A) (b : OK c B) (k : Over3 A.slice B.slice f g)
    (hf : c.Match A.base B.base f) :
    c.free.Match A B g := by
  refine ⟨a.frame,b.frame,k.obj,k.iso, ?_, ?_⟩
  · intro X hx
    have := k.obj
    have h : g.map X ≤ B.slice.obj.full := by exact le_trans (map_le_full g X) (Eq.mpr (congrArg (fun x => x.full ≤ B.slice.obj.full) (on_iff.mp this).right) (le_refl B.slice.obj.full))
    rw [a.iff hx, b.iff h, k.pull a.valid b.valid hx]
    exact hf.iff (a.le X)
  · intro X hx
    have e : B.slice.lo = f.map A.slice.lo := by
      simpa using k.pull a.valid b.valid bot_le
    rw [free_deg, free_deg,k.pull a.valid b.valid hx.2.1,e,hf.eq hx.2.2,hf.eq a.lo]

lemma integral (a : OK c A) (b : OK c B) (k : A.slice.Over B.slice f g)
    (hf : c.Integral A.base B.base f) : c.free.Integral A B g := by
  have p := a.plus hc b
  have m := descend p p (Over3.shear k) ((hf.shear hc).toMatch hc)
  have u := (a.box hc b le_rfl bot_le).mpr ⟨a.full,(b.law hc).bot⟩
  have on : (Sheet.Arr.On g A.obj B.obj) := k.obj
  have v := (m.iff u.2.1).mp u
  have δ := m.eq u
  rw [on.map_shear] at v δ
  refine ⟨⟨a.frame,b.frame,on,v⟩, ?_⟩
  rw [pole,Shell.free_plus,δ,deg_box hc a.full (b.law hc).bot]
  have : c.free.deg B ⊥ = 0 := (b.law hc).deg_bot
  rw [this,add_zero,Chart.d,Shell.free_eta,sub_self]

theorem law : c.free.Law where
  ok hx := hx.1
  le hx := hx.2.1
  full a := (ok hc a).full
  law a := (ok hc a).law hc
  reg_box_iff a b hx hy := (ok hc a).box hc (ok hc b) hx hy
  deg_box := deg_box hc
  match_swap ha hb := by
    have a := ok hc ha
    have b := ok hc hb
    refine descend (a.plus hc b) (b.plus hc a) (.swap a.valid b.valid) ?_
    rw [a.host,b.host]
    exact hc.match_swap (a.base hc) (b.base hc)
  match_assoc ha hb hd := by
    have a := ok hc ha
    have b := ok hc hb
    have d := ok hc hd
    refine descend ((a.plus hc b).plus hc d) (a.plus hc (b.plus hc d))
      (.assoc a.valid b.valid d.valid) ?_
    rw [a.host,b.host,d.host]
    exact hc.match_assoc (a.base hc) (b.base hc) (d.base hc)
  match_swap23 ha hb hd := by
    have a := ok hc ha
    have b := ok hc hb
    have d := ok hc hd
    refine descend (a.plus hc (b.plus hc d)) (a.plus hc (d.plus hc b))
      (.swap23 a.valid b.valid d.valid) ?_
    rw [a.host,b.host,d.host]
    exact hc.match_swap23 (a.base hc) (b.base hc) (d.base hc)
  integral_id ha := by
    have a := ok hc ha
    refine integral hc a a a.valid.over_id ?_
    rw [a.host]
    exact hc.integral_id (a.base hc)

lemma isom (a : OK c A) (b : OK c B) (k : Over3 A.slice B.slice f g)
    (hf : c.Isom A.base B.base f) : c.free.Isom A B g := by
  have m := descend a b k (hf.toMatch hc)
  exact (integral hc a b (k.passesOver a.valid b.valid) hf.toIntegral).isom
    (law hc) m.iso (m.d_eq (law hc)).le

lemma embed {D : S.F} (d : S.Ok D) : OK c (S.embed D) where
  valid := valid_whole _
  host := rfl
  lo := by simp only [Shell.embed,lo_whole]; exact hc.bot d
  hi := by simp only [Shell.embed,hi_whole]; exact hc.full d

lemma embed_same (D : S.F) : (c.free.D (S.embed D)).Same (c.D D) where
  iff X := by
    change c.free.Reg (S.embed D) X ↔ c.Reg D X
    rw [free_reg,Shell.obj_embed]
    constructor
    · rintro ⟨-,hx,h⟩
      simpa only [Shell.embed,pull_whole,inf_eq_left.mpr hx] using h
    · intro h
      have hx := hc.le h
      exact ⟨(embed hc (hc.ok h)).frame,hx,by
        simpa only [Shell.embed,pull_whole,inf_eq_left.mpr hx]⟩
  eq {X} h := by
    change c.free.deg (S.embed D) X = c.deg D X
    have hx : X ≤ (S.η D).full := h.2.1
    have d : S.Ok D := (ok hc h.1).base hc
    simp only [free_deg,Shell.embed,pull_whole,inf_eq_left.mpr hx,lo_whole,hc.deg_bot d,sub_zero]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
end

-- C09.Chart.FreeFull.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet} {S : Shell G} {c : Chart S ℝ}
    {A B : S.Free} {s : G.Slice} {X : G.Cut}
variable (hc : c.Law)
include hc

lemma OK.tight (a : OK c A) (b : OK c B) (e : A.base = B.base)
    {f : G.Arr} {Z : G.Ob} (k : A.slice.Over B.slice Z.id f)
    (le : B.slice.lo ≤ A.slice.hi) : c.free.Tight A B f := by
  have u : A.slice.pull f.ker = B.slice.lo := by
    rw [k.pull_ker,k.host_tgt,comap_id,inf_eq_left.mpr b.valid.lo_le,inf_eq_left.mpr le]
  have v : B.slice.pull f.im = A.slice.hi := by
    rw [k.pull_im,k.host_src,map_id,inf_eq_left.mpr a.valid.hi_le,sup_eq_left.mpr le]
  refine ⟨integral hc a b k ?_,?_⟩
  · rw [e,k.host_tgt,b.host]
    exact hc.integral_id (b.base hc)
  · rw [free_deg, free_deg, a.d,u,v,e]
    abel

def lower (f : G.Arr) (Y Z : G.Ob) : G.Slice :=
  ⟨Z,Y,Y,f,Y.id⟩

omit hc in
lemma lower_spec {f : G.Arr} {Y Z} (n : (Sheet.Arr.On f Y Z)) (m : f.Mono) :
    (lower f Y Z).Over Z.whole Z.id f ∧ (lower f Y Z).lo = ⊥ := by
  constructor
  · exact ⟨⟨n,show (Sheet.Arr.On Y.id Y Y) by exact on_iff.mpr ⟨src_id Y, tgt_id Y⟩,m,show Y.id.Epi by exact Iso.epi (iso_id Y)⟩,valid_whole _,
      show (Sheet.Arr.On Z.id Z Z) by exact on_iff.mpr ⟨src_id Z, tgt_id Z⟩,n,f,n,rfl,(comp_id n.src).trans (id_comp n.tgt).symm⟩
  · change f.map (Y.id.comap ⊥) = ⊥
    rw [comap_id,bot_inf_eq,map_bot]

def upper (f : G.Arr) (Y Z : G.Ob) : G.Slice :=
  ⟨Y,Y,Z,Y.id,f⟩

omit hc in
lemma upper_spec {f : G.Arr} {Y Z} (n : (Sheet.Arr.On f Y Z)) (m : f.Epi) :
    Y.whole.Over (upper f Y Z) Y.id f ∧
      (upper f Y Z).lo = f.ker ∧ (upper f Y Z).hi = Y.full := by
  have i : (Sheet.Arr.On Y.id Y Y) := by exact on_iff.mpr ⟨src_id Y, tgt_id Y⟩
  refine ⟨⟨valid_whole _,⟨i,n,show Y.id.Mono by exact Iso.mono (iso_id Y),m⟩,i,n,Y.id,i,rfl,rfl⟩,?_,?_⟩
  · change Y.id.map f.ker = f.ker
    rw [map_id,inf_eq_left.mpr (by exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (on_iff.mp n).left) (le_refl Y.full)))]
  · exact im_id _
section
variable [G.Ab]

lemma lower_tight {f : G.Arr} {Y} (n : (Sheet.Arr.On f Y A.obj)) (m : f.Mono)
    (r : c.free.Reg A f.im) :
    c.free.Tight ⟨A.base, A.slice.thenDo (lower f Y A.obj)⟩ A f := by
  obtain ⟨k,l⟩ := lower_spec n m
  have a := ok hc r.1
  have t := a.valid.flatten k.src rfl
  have b : OK c ⟨A.base, A.slice.thenDo (lower f Y A.obj)⟩ := by
    refine ⟨t.tot, t.host.trans a.host, ?_, ?_⟩
    · dsimp only
      rw [t.lo,l]
      exact a.lo
    · dsimp only
      rw [t.hi]
      exact r.2.2
  exact b.tight hc a rfl (t.passesOver a.valid.flatten_whole a.valid.over_id k)
    (t.lo_le.trans (Slice.lo_le_hi _))

lemma upper_tight {f : G.Arr} {Y} (n : (Sheet.Arr.On f A.obj Y)) (m : f.Epi)
    (r : c.free.Reg A f.ker) :
    c.free.Tight A ⟨A.base, A.slice.thenDo (upper f A.obj Y)⟩ f := by
  obtain ⟨k,l,u⟩ := upper_spec n m
  have a := ok hc r.1
  have t := a.valid.flatten k.tgt rfl
  have b : OK c ⟨A.base, A.slice.thenDo (upper f A.obj Y)⟩ := by
    refine ⟨t.tot,t.host.trans a.host,?_,?_⟩
    · dsimp only
      rw [t.lo,l]
      exact r.2.2
    · dsimp only
      rw [t.hi,u,Shell.Free.obj,a.valid.pull_full]
      exact a.hi
  exact a.tight hc b rfl (a.valid.flatten_whole.passesOver t a.valid.over_id k)
    ((Slice.lo_le_hi _).trans t.hi_le)

theorem full : c.free.Full (S.freeShapes c.Reg) where
  incl {A X} hx :=
    lower_tight hc (f := A.obj.incl X) (Y := A.obj.sub X) (by exact on_iff.mpr ⟨src_incl (Shell.Free.obj A) X, tgt_incl (Shell.Free.obj A) X⟩) (by exact mono_incl (Shell.Free.obj A) X)
      (by rw [im_incl hx.2.1]; exact hx)
  proj {A X} hx :=
    upper_tight hc (f := A.obj.proj X) (Y := A.obj.quot X) (by exact on_iff.mpr ⟨src_proj (Shell.Free.obj A) X, tgt_proj (Shell.Free.obj A) X⟩) (by exact epi_proj (Shell.Free.obj A) X)
      (by rw [ker_proj hx.2.1]; exact hx)
  move {A f} a n i :=
    ⟨upper_tight hc ⟨n,rfl⟩ i.epi (by rw [i.mono.ker]; exact (law hc).bot a),i⟩
end

theorem sliced (h : (S.free c.Reg).Ok A) :
    c.free.Sliced (S.embed A.base) A.slice A := by
  have a := ok hc h
  have e := embed hc (a.base hc)
  obtain ⟨k,l⟩ := lower_spec a.valid.i a.valid.mono
  let B : S.Free := ⟨A.base, lower A.slice.i A.slice.mid A.slice.host⟩
  have b : OK c B := ⟨k.src,a.host,show c.Reg A.base (lower ..).lo from
    l.symm ▸ hc.bot (a.base hc),a.hi⟩
  have w : (S.embed A.base).slice = A.slice.host.whole := by rw [a.host]; rfl
  refine ⟨a.valid,B,b.tight hc e rfl (Z := A.slice.host) (by rw [w]; exact k)
    (by rw [w,lo_whole]; exact bot_le), b.tight hc a rfl (Z := A.slice.host) ?_
      (Slice.lo_le_hi _)⟩
  have id : (Sheet.Arr.On A.slice.mid.id A.slice.mid A.slice.mid) := by exact on_iff.mpr ⟨src_id A.slice.mid, tgt_id A.slice.mid⟩
  exact ⟨k.src,a.valid,⟨rfl,rfl⟩,a.valid.p,_,id,
    (id_comp a.valid.i.tgt).trans (comp_id a.valid.i.src).symm,rfl⟩

theorem closed [G.Length] [G.Ranked] (g : c.Closed) : c.free.Closed := by
  intro A h
  have a := ok hc h
  have g' := g (a.base hc)
  let δ := c.deg A.base A.slice.lo
  refine ⟨(law hc).law h,?_,?_,A.obj.full,fun X hx => hx.2.1⟩
  · let f (p : G.Cut × ℝ) := (A.slice.pull p.1,p.2 + δ)
    have fc : Continuous f :=
      (A.slice.continuous_pull.comp continuous_fst).prodMk
        (continuous_snd.add continuous_const)
    have le : IsClosed {p : G.Cut × ℝ | p.1 ≤ A.obj.full} :=
      isClosed_le continuous_fst continuous_const
    refine Eq.mp (congrArg IsClosed (Set.ext ?_)) (le.inter (g'.closed.preimage fc))
    intro p
    exact ⟨fun ⟨u,x,r⟩ => ⟨⟨h,u,x⟩,le_sub_iff_add_le.mpr r⟩,
      fun ⟨⟨_,u,x⟩,r⟩ => ⟨u,x,le_sub_iff_add_le.mp r⟩⟩
  · obtain ⟨K,b⟩ := g'.bdd
    exact ⟨K - δ,fun X hx => sub_le_sub_right (b hx.2.2) _⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
end

-- C09.Chart.FreeBox.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

lemma sandwich {L : Type*} [Lattice L] [IsModularLattice L] [OrderBot L]
    {d : Deg L ℝ} (h : d.Law)
    {x y z i} (hx : d.Reg x) (hy : d.Reg y) (hz : d.Reg z)
    (meet : x ⊓ y = i) (lower : i ≤ z) (upper : z ≤ x)
    (eqn : d.deg i + d.deg (x ⊔ y) = d.deg x + d.deg y) :
    d.deg (z ⊔ y) = d.deg z + d.deg y - d.deg i := by
  subst i
  apply le_antisymm
  · have m : x ⊓ (z ⊔ y) = z := by
      rw [sup_comm, ← inf_sup_assoc_of_le _ upper,sup_eq_right.mpr lower]
    have e := h.supermod hx (h.sup hz hy)
    rw [m, ← sup_assoc,sup_eq_left.mpr upper] at e
    linear_combination e + eqn
  · have e := h.supermod hz hy
    have m : z ⊓ y = x ⊓ y :=
      le_antisymm (inf_le_inf_right _ upper) (le_inf lower inf_le_right)
    rw [m] at e
    linear_combination e
variable {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Biexact]
    {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
    {P : S.Box T R} (hc : c.Law) (hd : d.Law) (he : e.Law)
    (h : c.Boxed d e P) {A : S.Free} {B : T.Free}

include he h in
lemma OK.mul (a : OK c A) (b : OK d B) : OK e (P.freeBox A B) :=
  h.sliceOK he a b
section
variable {A₀ : S.F} {B₀ : T.F} {x x₀ y y₁ z : G.Cut}

include hc hd he h

lemma step (rx₀ : c.Reg A₀ x₀) (ry₁ : d.Reg B₀ y₁)
    (rx : c.Reg A₀ x) (ry : d.Reg B₀ y)
    (rz : e.Reg (P.box A₀ B₀) z)
    (lx : x₀ ≤ x) (ly : y ≤ y₁)
    (lo : x₀ * y ≤ z) (hi : z ≤ x₀ * y₁) :
    (e.deg (P.box A₀ B₀)) (z ⊔ x * y) = (e.deg (P.box A₀ B₀)) z + (e.deg (P.box A₀ B₀)) (x * y) - (e.deg (P.box A₀ B₀)) (x₀ * y) :=
  sandwich (he.law (he.ok rz)) (h.reg_mul rx₀ ry₁) (h.reg_mul rx ry) rz
    (by rw [Cut.mul_inf_mul_cut (hc.le rx₀) (hc.le rx) (hd.le ry₁) (hd.le ry),
         inf_eq_left.mpr lx,inf_eq_right.mpr ly]) lo hi
    (h.strips rx₀ rx lx ry ry₁ ly)

lemma increment {x₁ y₀}
    (rx₀ : c.Reg A₀ x₀) (ry₁ : d.Reg B₀ y₁)
    (rx : c.Reg A₀ x) (ry : d.Reg B₀ y)
    (rx₁ : c.Reg A₀ x₁) (ry₀ : d.Reg B₀ y₀)
    (rz : e.Reg (P.box A₀ B₀) z)
    (lx : x₀ ≤ x) (ly : y ≤ y₁)
    (lo : x₀ * y ≤ z) (hi : z ≤ x₀ * y₁)
    (ux : x ≤ x₁) (uy : y₀ ≤ y) :
    (e.deg (P.box A₀ B₀)) (z ⊔ x * y ⊔ x₁ * y₀) - (e.deg (P.box A₀ B₀)) (z ⊔ x₁ * y₀) =
      (c.deg A₀ x - c.deg A₀ x₀) * (len y - len y₀) +
      (len x - len x₀) * (d.deg B₀ y - d.deg B₀ y₀) := by
  rw [step hc hd he h rx ry₁ rx₁ ry₀ (he.sup rz (h.reg_mul rx ry)) ux (uy.trans ly)
        ((mul_le_mul' le_rfl uy).trans le_sup_right)
        (sup_le (hi.trans (mul_le_mul' lx le_rfl)) (mul_le_mul' le_rfl ly)),
    step hc hd he h rx₀ ry₁ rx₁ ry₀ rz (lx.trans ux) (uy.trans ly)
      ((mul_le_mul' le_rfl uy).trans lo) hi,
    step hc hd he h rx₀ ry₁ rx ry rz lx ly lo hi,
    h.deg_mul rx ry,h.deg_mul rx₀ ry,h.deg_mul rx ry₀,h.deg_mul rx₀ ry₀]
  ring
end
include hc hd he h

theorem freeOK : P.FreeOK c.Reg d.Reg e.Reg :=
  fun a b => ((ok hc a).mul he h (ok hd b)).frame

lemma reg_mul {X Y} (x : c.free.Reg A X) (y : d.free.Reg B Y) :
    e.free.Reg (P.freeBox A B) (X * Y) := by
  have a := ok hc x.1
  have b := ok hd y.1
  have p := a.mul he h b
  refine ⟨p.frame,Cut.mul_le_full x.2.1 y.2.1,?_⟩
  simp only [Shell.Box.freeBox]
  rw [a.valid.pull_mul b.valid x.2.1 y.2.1]
  exact he.sup (h.reg_mul x.2.2 y.2.2) p.lo

lemma gain {X X' Y Y'} (x' : c.free.Reg A X') (x : c.free.Reg A X) (lx : X' ≤ X)
    (y' : d.free.Reg B Y') (y : d.free.Reg B Y) (ly : Y' ≤ Y) :
    (e.free.deg (P.freeBox A B)) (X' * Y ⊔ X * Y') - (e.free.deg (P.freeBox A B)) (X' * Y) =
      (c.free.deg A X - c.free.deg A X') * len Y' +
      (len X - len X') * d.free.deg B Y' := by
  have a := ok hc x.1
  have b := ok hd y.1
  have hz := he.sup (h.reg_mul x'.2.2 y.2.2) (h.reg_mul a.lo b.hi)
  have g := increment hc hd he h x'.2.2 b.hi x.2.2 y'.2.2 a.hi b.lo hz
    (A.slice.pull_mono lx) (B.slice.pull_le_hi _)
    ((mul_le_mul' le_rfl (B.slice.pull_mono ly)).trans le_sup_left)
    (sup_le (mul_le_mul' le_rfl (B.slice.pull_le_hi _))
      (mul_le_mul' (A.slice.lo_le_pull _) le_rfl))
    (A.slice.pull_le_hi _) (B.slice.lo_le_pull _)
  have ac (p q r s : G.Cut) :
      p ⊔ (r ⊔ s) ⊔ (q ⊔ (r ⊔ s)) = p ⊔ r ⊔ q ⊔ s := by
    rw [sup_sup_sup_comm,sup_idem]
    ac_rfl
  simp only [free_deg,Shell.Box.freeBox]
  rw [sub_sub_sub_cancel_right,(a.valid.mul b.valid).pull_sup,
    a.valid.pull_mul b.valid x'.2.1 y.2.1,
    a.valid.pull_mul b.valid x.2.1 y'.2.1,
    a.valid.lo_mul b.valid,ac,←sup_assoc _ (A.slice.lo * _),g,
    a.valid.len_pull x'.2.1,a.valid.len_pull x.2.1,b.valid.len_pull y'.2.1, add_sub_cancel_right,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

lemma deg_mul {X Y} (x : c.free.Reg A X) (y : d.free.Reg B Y) :
    (e.free.deg (P.freeBox A B)) (X * Y) = c.free.deg A X * len Y + len X * d.free.deg B Y := by
  simpa [(law he).deg_bot (freeOK hc hd he h x.1 y.1), (law hc).deg_bot x.1] using
    gain hc hd he h ((law hc).bot x.1) x bot_le y y le_rfl

lemma strips {X X' Y Y'} (x' : c.free.Reg A X') (x : c.free.Reg A X) (lx : X' ≤ X)
    (y' : d.free.Reg B Y') (y : d.free.Reg B Y) (ly : Y' ≤ Y) :
    (e.free.deg (P.freeBox A B)) (X' * Y') + (e.free.deg (P.freeBox A B)) (X' * Y ⊔ X * Y') = (e.free.deg (P.freeBox A B)) (X' * Y) + (e.free.deg (P.freeBox A B)) (X * Y') := by
  have g := gain hc hd he h x' x lx y' y' le_rfl
  rw [sup_eq_right.mpr (mul_le_mul' lx le_rfl)] at g
  have m := gain hc hd he h x' x lx y' y ly
  rw [add_comm]
  exact (sub_eq_sub_iff_add_eq_add.mp (m.trans g.symm)).trans (add_comm ..)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
open Sheet Sheet.Arr Sheet.Ob
namespace Over3
variable {G : Sheet} [G.Tensor] {s t u : G.Slice}

lemma plusMul (a : s.Valid) (b : t.Valid) (c : u.Valid) :
    Over3 (((Sheet.HasPlus.plus s t)) * u) ((Sheet.HasPlus.plus (s * u) (t * u)))
      (s.host.plusMul t.host u.host) (s.obj.plusMul t.obj u.obj) :=
  ⟨by exact on_iff.mpr ⟨Eq.trans (src_plusMul s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.host) (Slice.host_plus s t)))), Eq.trans (tgt_plusMul s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).host) (Slice.host_mul s u)) (congrArg (fun x => HasPlus.plus (s.host * u.host) x) (Slice.host_mul t u)))))⟩, by exact on_iff.mpr ⟨Eq.trans (src_plusMul s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.obj) (Slice.obj_plusP s t)))), Eq.trans (tgt_plusMul s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_plusP (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).obj) (Slice.obj_mul s u)) (congrArg (fun x => HasPlus.plus (s.obj * u.obj) x) (Slice.obj_mul t u)))))⟩, by exact iso_plusMul s.obj t.obj u.obj, s.mid.plusMul t.mid u.mid, by exact on_iff.mpr ⟨Eq.trans (src_plusMul s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_mul (HasPlus.plus s t) u) (congrArg (fun x => x * u.mid) (Slice.mid_plus s t)))), Eq.trans (tgt_plusMul s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (t * u).mid) (Slice.mid_mul s u)) (congrArg (fun x => HasPlus.plus (s.mid * u.mid) x) (Slice.mid_mul t u)))))⟩, by exact iso_plusMul s.mid t.mid u.mid,
    plusMul_nat_on a.i b.i c.i, plusMul_nat_on a.p b.p c.p⟩

lemma mulPlus (a : s.Valid) (b : t.Valid) (c : u.Valid) :
    Over3 (s * ((Sheet.HasPlus.plus t u))) ((Sheet.HasPlus.plus (s * t) (s * u)))
      (s.host.mulPlus t.host u.host) (s.obj.mulPlus t.obj u.obj) :=
  ⟨by exact on_iff.mpr ⟨Eq.trans (src_mulPlus s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_mul s (HasPlus.plus t u)) (congrArg (fun x => s.host * x) (Slice.host_plus t u)))), Eq.trans (tgt_mulPlus s.host t.host u.host) (Eq.symm (Eq.trans (Slice.host_plus (s * t) (s * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (s * u).host) (Slice.host_mul s t)) (congrArg (fun x => HasPlus.plus (s.host * t.host) x) (Slice.host_mul s u)))))⟩, by exact on_iff.mpr ⟨Eq.trans (src_mulPlus s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_mul s (HasPlus.plus t u)) (congrArg (fun x => s.obj * x) (Slice.obj_plusP t u)))), Eq.trans (tgt_mulPlus s.obj t.obj u.obj) (Eq.symm (Eq.trans (Slice.obj_plusP (s * t) (s * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (s * u).obj) (Slice.obj_mul s t)) (congrArg (fun x => HasPlus.plus (s.obj * t.obj) x) (Slice.obj_mul s u)))))⟩, by exact iso_mulPlus s.obj t.obj u.obj, s.mid.mulPlus t.mid u.mid, by exact on_iff.mpr ⟨Eq.trans (src_mulPlus s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_mul s (HasPlus.plus t u)) (congrArg (fun x => s.mid * x) (Slice.mid_plus t u)))), Eq.trans (tgt_mulPlus s.mid t.mid u.mid) (Eq.symm (Eq.trans (Slice.mid_plus (s * t) (s * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (s * u).mid) (Slice.mid_mul s t)) (congrArg (fun x => HasPlus.plus (s.mid * t.mid) x) (Slice.mid_mul s u)))))⟩, by exact iso_mulPlus s.mid t.mid u.mid,
    mulPlus_nat_on b.i c.i a.i, mulPlus_nat_on b.p c.p a.p⟩

lemma braid (a : s.Valid) (b : t.Valid) :
    Over3 (s * t) (t * s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨by exact on_iff.mpr ⟨Eq.trans (src_swap s.host t.host) (Eq.symm (Slice.host_mul s t)), Eq.trans (tgt_swap s.host t.host) (Eq.symm (Slice.host_mul t s))⟩, by exact on_iff.mpr ⟨Eq.trans (src_swap s.obj t.obj) (Eq.symm (Slice.obj_mul s t)), Eq.trans (tgt_swap s.obj t.obj) (Eq.symm (Slice.obj_mul t s))⟩, by exact iso_swap s.obj t.obj, s.mid.swap t.mid, by exact on_iff.mpr ⟨Eq.trans (src_swap s.mid t.mid) (Eq.symm (Slice.mid_mul s t)), Eq.trans (tgt_swap s.mid t.mid) (Eq.symm (Slice.mid_mul t s))⟩, by exact iso_swap s.mid t.mid,
    swap_nat_on a.i b.i, swap_nat_on a.p b.p⟩
end Over3
variable {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Biexact]
    {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
    (hc : c.Law) (hd : d.Law) (he : e.Law)

include hc hd he in
theorem boxed {P : S.Box T R} (h : c.Boxed d e P) (k) :
    c.free.Boxed d.free e.free (P.free k) where
  reg_mul := reg_mul hc hd he h
  deg_mul := deg_mul hc hd he h
  strips := strips hc hd he h
  plusMul ha ha' hb := by
    have a := ok hc ha
    have a' := ok hc ha'
    have b := ok hd hb
    refine descend ((a.plus hc a').mul he h b)
      ((a.mul he h b).plus he (a'.mul he h b))
      (.plusMul a.valid a'.valid b.valid) ?_
    rw [a.host,a'.host,b.host]
    exact h.plusMul (a.base hc) (a'.base hc) (b.base hd)
  mulPlus ha hb hb' := by
    have a := ok hc ha
    have b := ok hd hb
    have b' := ok hd hb'
    refine descend (a.mul he h (b.plus hd b'))
      ((a.mul he h b).plus he (a.mul he h b'))
      (.mulPlus a.valid b.valid b'.valid) ?_
    rw [a.host,b.host,b'.host]
    exact h.mulPlus (a.base hc) (b.base hd) (b'.base hd)

include hc in
theorem monoidal {P : S.Box S S} {I} (m : c.Monoidal P I) (k) :
    c.free.Monoidal (P.free k) (S.embed I) where
  toBoxed := boxed hc hc hc m.toBoxed k
  ok := (embed hc m.ok).frame
  eta := m.eta
  left {A} ha := by
    have a := ok hc ha
    refine isom hc ((embed hc m.ok).mul hc m.toBoxed a) a ?_ (m.left (a.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox,Shell.embed,m.eta,Slice.whole_one,one_mul]
    rw [←a.host]
    exact .ident a.valid
  right {A} ha := by
    have a := ok hc ha
    refine isom hc (a.mul hc m.toBoxed (embed hc m.ok)) a ?_ (m.right (a.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox,Shell.embed,m.eta,Slice.whole_one,mul_one]
    rw [←a.host]
    exact .ident a.valid
  swap ha hb := by
    have a := ok hc ha
    have b := ok hc hb
    refine isom hc (a.mul hc m.toBoxed b) (b.mul hc m.toBoxed a)
        (.braid a.valid b.valid) ?_
    rw [a.host,b.host]
    exact m.swap (a.base hc) (b.base hc)
  assoc ha hb hz := by
    have a := ok hc ha
    have b := ok hc hb
    have z := ok hc hz
    have l := (a.mul hc m.toBoxed b).mul hc m.toBoxed z
    refine isom hc l (a.mul hc m.toBoxed (b.mul hc m.toBoxed z)) ?_
        (m.assoc (a.base hc) (b.base hc) (z.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox, ← mul_assoc]
    rw [←a.host, ← b.host, ← z.host]
    exact .ident l.valid
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart.FreeProof
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open FreeProof

theorem freeTheory : FreeTheory where
  ok_iff hc _ := ⟨ok hc,OK.frame⟩
  law := law
  full hc := full hc
  sliced := sliced
  embed_ok hc := ⟨fun a => (embed hc a).frame,fun a => (ok hc a).base hc⟩
  embed_same := embed_same
  closed hc g := closed hc g
  freeOK := freeOK
  boxed hc hd he h := boxed hc hd he h
  monoidal hc m := monoidal hc m
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end

-- C03.NeutralScale.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet

instance (W : Coh) [W.Scaled] : W.N.FullScale where
  has_scale r hr := by
    rcases hr.eq_or_lt with h|h
    · exact ⟨0, (by simp [← h])⟩
    obtain ⟨A,-,-,ha,-,e,-⟩ := Scaled.exists_scale (W := W) r h
    refine ⟨A.narrow ha, ?_⟩
    rw [← r_widen, Ob.widen_narrow]
    exact e
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- C08.Split.Reduce.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

def AlignSplitting (C : Sheet) [C.Tensor] [C.Length] [C.Ranked] : Prop :=
  ∀ (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K],
    Bi K → Exchange.Alignable K →
    ∀ {X : C.Ob}, 0 < X.rk → ∀ L : Label (X * X).End K, L.IsCocycle →
      ∃ M : Label X.End K, L.Splits M

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Combine.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet
universe u
variable [UPTheory] [UpgradeTask] [InstallTask.{u}] [ExecuteTask.{u}] [AmplifyTask.{u}]

theorem split_equiv
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [C.FullScale] [C.Sat] [Splitting C] (char : ℚ →+* (1 : C.Ob).End) :
    AlignSplitting D := by
  obtain ⟨tail, epiLift, exactComm⟩ := UpgradeTask.upgrade C char
  intro K _ _ _ _ _ _ bi align X₀ hX L hL
  obtain ⟨X, rfl⟩ := Map.UPLink.tgt_surjective (F := F) X₀
  obtain ⟨S, A, H, hS, hA, hH, T, hT, lim⟩ :=
    InstallTask.install C U D F char epiLift exactComm K bi X hX L hL
  obtain ⟨hLS, descend⟩ := AmplifyTask.amplify C U D F K _ _ hX hS L hL
  apply descend
  have hXS : 0 < (X.tgt * S.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hX hS
  obtain ⟨hLB, descend⟩ := AmplifyTask.amplify C U D F K _ _ hXS hA _ hLS
  apply descend
  have hB : 0 < (X.tgt * S.tgt * A.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hXS hA
  rw [Slot.ampTest, Slot.comp_lab] at lim
  exact ExecuteTask.execute C U D F tail K align (X * S * A) H hB hH _ hLB T hT lim

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
