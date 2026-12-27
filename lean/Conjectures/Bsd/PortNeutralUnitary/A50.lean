import Conjectures.Bsd.PortNeutralUnitary.A49

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Limit.Criterion.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet Sheet.Arr Sheet.Ob Sheet.Cut
variable {G : Sheet} [G.Ab] [G.Tensor] [G.Length]
variable {S : Shell G}

structure Boxes (c : Chart S ℝ) (P : S.Box S S) (q : S.Shapes) : Prop where
  law : c.Law
  full : c.Full q
  d {A B} : S.Ok A → S.Ok B →
    c.d (P.box A B) = c.d A * (S.η B).rk + (S.η A).rk * c.d B
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  incl {A B X} : c.Reg A X → S.Ok B →
    c.Tight (P.box (q.sub A X) B) (P.box A B) ((S.η A).incl X * (S.η B).id)
  proj {A B X} : c.Reg A X → S.Ok B →
    c.Integral (P.box A B) (P.box (q.quot A X) B) ((S.η A).proj X * (S.η B).id)
namespace Boxes
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {c : Chart S ℝ} {P : S.Box S S} {q : S.Shapes} (h : Boxes c P q)
variable {A B : S.F} {X X' Y Y' : G.Cut}
include h

theorem rk (x : c.Reg A X) : (S.η (q.sub A X)).rk = len X :=
  (h.full.incl x).on.src ▸ rk_sub _ _ (h.law.le x)

theorem deg (x : c.Reg A X) : c.d (q.sub A X) = c.deg A X := by
  rw [← (h.full.incl x).deg_im_mono h.law (mono_incl ..), im_incl (h.law.le x)]
variable [G.Rectangle] [G.PureRects]

omit h [G.Length] in
theorem mono : ((S.η A).incl X * (S.η B).id).Mono := by
  rw [Mono, ker_mul_id, (mono_incl ..).ker, bot_mul_cut]

theorem cyl (a : S.Ok A) (y : c.Reg B Y) :
    c.Reg (P.box A B) ((S.η A).full * Y) ∧
      c.deg (P.box A B) ((S.η A).full * Y) = c.d A * len Y + (S.η A).rk * c.deg B Y := by
  have i := h.incl y a
  have s := h.swap (h.law.ok y) a
  have r := i.im h.law
  have mk := And.intro (s.map h.law r)
    ((s.deg_map h.law r).trans (i.deg_im_mono h.law mono))
  rw [im_mul, im_id, im_incl (h.law.le y), map_swap_mul (h.law.le y) le_rfl,
    h.d (h.full.incl y).ok_src a, h.rk y, h.deg y] at mk
  exact mk.imp_right fun e => e.trans (by ring)

theorem rect (x : c.Reg A X) (y : c.Reg B Y) :
    c.Reg (P.box A B) (X * Y) ∧
      c.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c.deg B Y := by
  have j := h.full.incl x
  have i := h.incl x (h.law.ok y)
  obtain ⟨r, e⟩ := h.cyl j.ok_src y
  have mk := And.intro (i.map h.law r) ((i.deg_map_mono h.law mono r).trans e)
  rwa [map_mul_id (by rw [j.on.src]) (h.law.le y), map_full j.on.src,
    im_incl (h.law.le x), h.rk x, h.deg x] at mk

theorem proj_degree (x' : c.Reg A X') (x : c.Reg A X) (hx : X' ≤ X)
    (y : c.Reg B Y) :
    c.deg (P.box (q.quot A X') B) (((S.η A).proj X').map X * Y) =
      c.deg (P.box A B) (X*Y) - c.deg (P.box A B) (X'*Y) := by
  have p := h.full.proj x'
  rw [(h.rect (p.map h.law x) y).2, (h.rect x y).2, (h.rect x' y).2,
    len_map_proj _ _ (h.law.le x') _ (h.law.le x), gap_eq, inf_eq_right.mpr hx,
    p.deg_map h.law x (by rwa [ker_proj (h.law.le x')]), ker_proj (h.law.le x')]
  ring

theorem strips (x' : c.Reg A X') (x : c.Reg A X) (hx : X' ≤ X)
    (y' : c.Reg B Y') (y : c.Reg B Y) (hy : Y' ≤ Y) :
    c.deg (P.box A B) (X' * Y') + c.deg (P.box A B) (X' * Y ⊔ X * Y') =
      c.deg (P.box A B) (X' * Y) + c.deg (P.box A B) (X * Y') := by
  have r := (h.rect x' y).1
  have s := (h.rect x y').1
  have u := h.law.le x
  have u' := h.law.le x'
  have v := h.law.le y
  have v' := h.law.le y'
  apply le_antisymm
  · have i := (h.proj x' (h.law.ok y)).deg_map h.law (h.law.sup r s)
    have t : X ≤ ((S.η A).proj X').src.full := by rwa [src_proj]
    rw [ker_mul_id, ker_proj u', sup_inf_assoc_of_le _ (mul_le_mul' le_rfl v),
      mul_inf_mul_cut u u' v' le_rfl, inf_eq_right.mpr hx, inf_eq_left.mpr v',
      sup_eq_left.mpr (mul_le_mul' le_rfl hy), map_sup, map_mul_id (hx.trans t) v,
      map_mul_id t v', (map_eq_bot_iff (hx.trans t)).mpr (ker_proj u').ge, bot_mul_cut,
      bot_sup_eq, h.proj_degree x' x hx y', ← add_sub_assoc] at i
    exact (le_sub_iff_add_le').mp i
  · have i := h.law.supermod r s
    rwa [mul_inf_mul_cut u' u v v', inf_eq_left.mpr hx, inf_eq_right.mpr hy] at i
end Boxes
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end

-- C03.Limit.BundleProof.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh}
variable [∀ i, (W i).Metric]

theorem Adm.pieces_iff {A : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut} :
    Adm.Pieces U W A X ↔
      (∀ᶠ i in U, (W i).Reg (A i) (X i)) ∧
      SLaw.UI (fun i => ((W i).D (A i)).seg ⊥ (X i)) U ∧
      SLaw.UI (fun i => ((W i).D (A i)).seg (X i) ((W i).η.ob (A i)).full) U := by
  constructor
  · intro h
    exact ⟨h.reg,
      h.pre.ui.congr (h.reg.mono fun _ r => r.slope_pre),
      h.post.ui.congr (h.reg.mono fun _ r => r.slope_post)⟩
  · rintro ⟨e,l,r⟩
    exact ⟨e,
      ⟨e.mono (fun _ h => h.bundle_pre), l.congr (e.mono fun _ h => h.slope_pre.symm)⟩,
      ⟨e.mono (fun _ h => h.bundle_post), r.congr (e.mono fun _ h => h.slope_post.symm)⟩⟩
namespace Ultra
variable [Small.{1} ι] [UPTheory]
variable {V : Coh} [V.Metric] {L : Ultra U W V}
namespace BLink
variable (a b : L.BLink) {f : ∀ i, (W i).C.Arr}

theorem criterion {X Y} :
    a.Recover X Y ↔ a.g.Cut X Y ∧ Adm.Pieces U W a.src X := by
  rw [Adm.pieces_iff]
  exact a.recover_iff_ui

theorem tendsto_degree : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt)) := by
  simpa only [deg_full] using a.recover_full.lim
variable [∀ i, (W i).Strict] [V.Strict]

theorem integral_limit {g} (hf : ∀ᶠ i in U, (Sheet.Arr.On (f i) (a.src i) (b.src i)))
    (h : a.g.Arr b.g (fun i => (W i).η.arr (f i)) g) :
    V.Integral a.tgt b.tgt g := by
  have k := (a.plus b).criterion.mpr ⟨h.graph, a.adm.pieces_graph b.adm hf⟩
  have r : V.Rational a.tgt b.tgt g :=
    ⟨a.bundle_tgt, b.bundle_tgt, by rw [a.eta_tgt,b.eta_tgt]; exact h.on, k.reg⟩
  refine r.pole_zero_iff.mp (sub_eq_zero.mpr (tendsto_nhds_unique a.tendsto_degree (k.lim.congr' ?_)))
  exact (hf.and b.bundle_src).mono fun i hi => (W i).deg_graph hi.1 hi.2

theorem arr_pass (hf : ∀ᶠ i in U, (Sheet.Arr.On (f i) (a.src i) (b.src i))) :
    a.Arr b f (a.arr b f) where
  host := hf
  on := a.arr_on b _
  eta := by
    have h := a.g.arr_self b.g (f := fun i => (W i).η.arr (f i)) (by
      filter_upwards [hf,a.eta_src,b.eta_src] with i hi xa xb
      rw [← xa,← xb]
      exact (W i).η.arr_on hi)
    rw [arr,(a.integral_limit b hf h).eta_lift]
    exact h

theorem tgt_unique (s : a.g = b.g) (e : ∀ᶠ i in U, a.src i = b.src i) : a.tgt = b.tgt := by
  have i := a.integral_limit b (f := fun i => (a.src i).id)
    (e.mono fun _ hi => ⟨rfl,hi⟩)
    ((a.id_eta b s).congr (.of_forall fun i => ((W i).η.arr_idT _).symm))
  have below : V.Below a.tgt b.tgt := ⟨i⟩
  exact below.eq_of_d (tendsto_nhds_unique a.tendsto_degree (b.tendsto_degree.congr'
    (e.mono fun _ hi => congrArg _ hi.symm))).ge
variable {a b}

omit [∀ i, (W i).Strict] [V.Strict] in
theorem short_pass {c : L.BLink} {g f' g'}
    (hf : a.Arr b f f') (hg : b.Arr c g g')
    (ex : ∀ᶠ i in U, ShortExact (f i) (g i)) :
    ShortExact f' g' := by
  refine shortExact_of_deg hf.on hg.on a.bundle_tgt c.bundle_tgt
    (hf.eta.shortExact hg.eta (ex.mono fun i hi => (W i).η.shortExact_arrT hi)) ?_ ?_
  · refine tendsto_nhds_unique b.tendsto_degree
      ((a.tendsto_degree.add c.tendsto_degree).congr' ?_)
    filter_upwards [ex,hf.host,hg.host] with i hi h k
    simpa only [h.src,h.tgt,k.tgt] using ((W i).d_shortExact hi).symm
  · have k := b.criterion.mpr
      ⟨hf.eta.im, a.adm.pieces_shortExact c.adm hf.host hg.host ex⟩
    refine tendsto_nhds_unique (k.lim.congr' ?_) a.tendsto_degree
    filter_upwards [hf.host,hg.host,ex,c.bundle_src] using fun _ => deg_shortExact
end BLink

theorem bundleLaws [∀ i, (W i).Strict] [V.Strict] (L : Ultra U W V) :
    L.BundleLaws where
  d a := a.tendsto_degree
  slope a := a.fullRelax.tendsto_slope
  recover_iff := by
    intros
    rw [BLink.criterion]
    exact ⟨fun ⟨c,p⟩ => ⟨c,p.reg,p.pre,p.post⟩,
      fun ⟨c,r,l,k⟩ => ⟨c,r,l,k⟩⟩
  arr a b := a.arr_pass b
  short := BLink.short_pass
  unique h k := BLink.tgt_unique ⟨_,_,_,h⟩ ⟨_,_,_,k⟩ rfl
end Ultra
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- C03.Limit.BoxProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {G : Sheet} [G.Length] [G.Tensor]
variable (g : (UP U (fun i => (W i).G)).Map G) [g.PP] [g.Sym]
namespace Kit
variable {g} (k : Kit g)
variable {A B C D : k.S.F} {a b c d : ∀ i, (W i).C.Ob} {l m n o : g.UPLink}
open Sheet.Map.UPLink

def Edge (a : ∀ i, (W i).C.Ob) (l : g.UPLink)
    (b : ∀ i, (W i).C.Ob) (m : g.UPLink)
    (fs : ∀ i, (W i).C.Arr) (f : G.Arr) : Prop :=
  (∀ᶠ i in U, (Sheet.Arr.On (fs i) (a i) (b i))) ∧
    l.Arr m (fun i => (W i).η.arr (fs i)) f
variable {fs ps : ∀ i, (W i).C.Arr} {f p : G.Arr}

theorem src (ha : k.L A a l) :
    ∀ᶠ i in U, l.src i = (W i).η.ob (a i) := k.rel.src ha

theorem d_lim (ha : k.L A a l) :
    Tendsto (fun i => (W i).d (a i)) U (𝓝 (k.c.d A)) :=
  (k.rel.tendsto_d ha).congr' (.of_forall fun _ => deg_full ..)

theorem edge_mul (hf : Edge a l b m fs f) (hd : k.L D d o) :
    Edge (a*d) (l*o) (b*d) (m*o) (fun i => fs i * (d i).id) (f * (k.S.η D).id) := by
  rw [← k.rel.tgt hd]
  refine ⟨hf.1.mono fun i hi => ?_, (hf.2.mul (Arr.id o)).congr ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply]
    exact hi.mul (by exact Arr.on_iff.mpr ⟨Ob.src_id (d i), Ob.tgt_id (d i)⟩)
  · filter_upwards [k.src hd] with i hi
    rw [hi, (W i).η.arr_mulT, (W i).η.arr_idT]

theorem recover_iff [G.Ranked] {X xs} (ha : k.L A a l) :
    k.c.Recover (fun i => (W i).chart) A a l xs X ↔
      l.Cut xs X ∧ Adm.Pieces U W a xs := by
  rw [Adm.pieces_iff]
  exact (k.fr ha).recover_iff
variable [ChartTheory]

theorem integral (ha : k.L A a l) (hb : k.L B b m) (hf : Edge a l b m fs f) :
    k.c.Integral A B f := by
  refine k.rel.integral ha hb hf.2 ?_
  filter_upwards [hf.1, (k.adm ha).bundle, (k.adm hb).bundle] with i hi u v
  exact (chart_integral _).mpr ((W i).integral u v hi rfl)
section
variable [G.Ranked]

theorem tight (ha : k.L A a l) (hb : k.L B b m) (hc : k.L C c n)
    (hf : Edge a l b m fs f) (hp : Edge b m c n ps p)
    (ex : ∀ᶠ i in U, ShortExact (fs i) (ps i)) :
    k.c.Tight A B f ∧ k.c.Tight B C p := by
  have s := hf.2.shortExact hp.2 (ex.mono fun i hi => (W i).η.shortExact_arrT hi)
  have h := (k.recover_iff hb).mpr
    ⟨hf.2.im, (k.adm ha).pieces_shortExact (k.adm hc) hf.1 hp.1 ex⟩
  have e : k.c.deg B f.im = k.c.d A := by
    refine tendsto_nhds_unique (h.lim.congr' ?_) (k.d_lim ha)
    filter_upwards [hf.1, hp.1, ex, (k.adm hc).bundle] using fun _ => deg_shortExact
  refine ⟨⟨k.integral ha hb hf, ?_⟩, ⟨k.integral hb hc hp, ?_⟩⟩
  · rw [s.mono.ker, k.rel.law.deg_bot (k.rel.ok ha), zero_add, e]
  · rw [← s.eq, e, s.epi.im, (k.integral hb hc hp).on.tgt]
    refine tendsto_nhds_unique (((k.d_lim ha).add (k.d_lim hc)).congr' ?_) (k.d_lim hb)
    filter_upwards [hf.1, hp.1, ex] with i u v w
    simpa only [u.src, u.tgt, v.tgt] using ((W i).d_shortExact w).symm

def StrongPair (A B C : k.S.F) (f p : G.Arr) : Prop :=
  (k.c.Tight A B f ∧ k.c.Tight B C p) ∧
    ∀ D, k.S.Ok D →
      k.c.Tight (k.P.box A D) (k.P.box B D) (f * (k.S.η D).id) ∧
      k.c.Tight (k.P.box B D) (k.P.box C D) (p * (k.S.η D).id)

theorem strongPair (ha : k.L A a l) (hb : k.L B b m) (hc : k.L C c n)
    (hf : Edge a l b m fs f) (hp : Edge b m c n ps p)
    (ex : ∀ᶠ i in U, ShortExact (fs i) (ps i)) :
    k.StrongPair A B C f p := by
  refine ⟨k.tight ha hb hc hf hp ex, fun D h => ?_⟩
  obtain ⟨_, _, hd⟩ := k.rel.exists_link h
  exact k.tight (k.mul ha hd) (k.mul hb hd) (k.mul hc hd)
    (k.edge_mul hf hd) (k.edge_mul hp hd)
    ((ex.and (k.adm hd).bundle).mono fun _ hi => hi.2.flat.shortExact_mul_id hi.1)

theorem exists_pair [G.Ab] [g.Total] {X} (x : k.c.Reg B X) :
    ∃ A C, k.StrongPair A B C ((k.S.η B).incl X) ((k.S.η B).proj X) := by
  obtain ⟨b, m, hb⟩ := k.rel.exists_link (k.rel.ok_of_reg x)
  obtain ⟨xs, h⟩ := k.rel.upper hb x
  obtain ⟨cut, pc⟩ := (k.recover_iff hb).mp h
  obtain ⟨A, ha⟩ := k.has pc.pre (m.sub xs) (by
    filter_upwards [k.src hb, pc.reg] with i hi r
    simp only [Map.UPLink.src_sub, hi, r.eta_pre])
  obtain ⟨C, hc⟩ := k.has pc.post (m.quot xs) (by
    filter_upwards [k.src hb, pc.reg] with i hi r
    simp only [Map.UPLink.src_quot, hi, r.eta_post])
  rw [← k.rel.tgt hb, ← cut.eq]
  refine ⟨A, C, k.strongPair ha hb hc ?_ ?_
    (.of_forall fun i => (W i).shortExact (b i) (xs i))⟩
  · refine ⟨.of_forall fun i => (W i).inc_on .., (Arr.incl m xs).congr ?_⟩
    filter_upwards [k.src hb, pc.reg] with i hi r
    rw [hi, r.eta_inc]
  · refine ⟨.of_forall fun i => (W i).proj_on .., (Arr.proj m xs).congr ?_⟩
    filter_upwards [k.src hb, pc.reg] with i hi r
    rw [hi, r.eta_proj]
end

omit [ChartTheory] in
theorem by_id (ha : k.L A a l) (hb : k.L B a m)
    (p : l.Arr m (fun i => (l.src i).id) f) :
    k.c.Isom A B f := by
  refine k.rel.isom ha hb p ?_
  filter_upwards [k.src ha, k.rel.laws, k.rel.ev ha] with i hi w h
  rw [hi]
  exact w.isom_id h

omit [ChartTheory] in
theorem exists_move (hA : k.S.Ok A) (s : f.src = k.S.η A) (e : f.Iso) :
    ∃ B, k.c.Isom A B f := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  have o : (Sheet.Arr.On f l.tgt f.tgt) := ⟨s.trans (k.rel.tgt ha).symm, rfl⟩
  obtain ⟨B, hb⟩ := k.has (k.adm ha) (l.post o e) ((k.src ha).mono fun _ hi => hi.symm)
  have h := (Arr.id l).post o e
  (focus (rewrite [Sheet.Arr.comp_id] at h; rotate_left; exact (Arr.on_iff.mp o).left; try with_reducible rfl))
  exact ⟨_, k.by_id ha hb h⟩

theorem swap (hA : k.S.Ok A) (hB : k.S.Ok B) :
    k.c.Isom (k.P.box A B) (k.P.box B A) ((k.S.η A).swap (k.S.η B)) := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  obtain ⟨b, m, hb⟩ := k.rel.exists_link hB
  rw [← k.rel.tgt ha, ← k.rel.tgt hb]
  refine k.rel.isom (k.mul ha hb) (k.mul hb ha) (Arr.swap ..) ?_
  filter_upwards [k.src ha, k.src hb, k.rel.ev ha, k.rel.ev hb] with i u v w z
  rw [u, v]
  exact (chart_monoidal _).swap w z
variable [g.LengthPreserving]

omit [ChartTheory] in
theorem rk_lim (ha : k.L A a l) :
    Tendsto (fun i => (W i).r (a i)) U (𝓝 (k.S.η A).rk) := by
  rw [← k.rel.tgt ha]
  exact l.rk.congr' ((k.src ha).mono fun _ hi => congrArg Ob.rk hi)

omit [ChartTheory] in
theorem d_box (hA : k.S.Ok A) (hB : k.S.Ok B) :
    k.c.d (k.P.box A B) =
      k.c.d A * (k.S.η B).rk + (k.S.η A).rk * k.c.d B := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  obtain ⟨b, m, hb⟩ := k.rel.exists_link hB
  rw [add_comm]
  refine tendsto_nhds_unique ((k.d_lim (k.mul ha hb)).congr' ?_)
    (((k.rk_lim ha).mul (k.d_lim hb)).add ((k.d_lim ha).mul (k.rk_lim hb)))
  exact (k.adm ha).bundle.mono fun i hi => (W i).d_mul hi _
variable [g.Total] [G.Ranked] [G.Ab]

theorem boxes : ∃ q, k.c.Boxes k.P q := by
  have : Nonempty k.S.F := ⟨k.I⟩
  choose! sub quot pair using (fun B X (x : k.c.Reg B X) => k.exists_pair x)
  choose! move hm using (fun A (f : G.Arr) (h : k.S.Ok A) => k.exists_move (f:=f) h)
  exact ⟨⟨sub, quot, move⟩, k.rel.law,
    ⟨fun x => (pair _ _ x).1.1, fun x => (pair _ _ x).1.2, fun a => hm _ _ a⟩, k.d_box, k.swap,
    fun x b => ((pair _ _ x).2 _ b).1,
    fun x b => ((pair _ _ x).2 _ b).2.toIntegral⟩

theorem full : ∃ q, k.c.Full q :=
  k.boxes.imp fun _ h => h.full

theorem monoidal [G.Rectangle] [G.PureRects] : k.c.Monoidal k.P k.I where
  ok := k.rel.ok k.unit
  eta := (k.rel.tgt k.unit).symm
  left hA := by
    obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
    have u := k.mul k.unit ha
    rw [one_mul, one_mul] at u
    rw [← k.rel.tgt ha]
    exact k.by_id u ha (Arr.id l)
  right hA := by
    obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
    have u := k.mul ha k.unit
    rw [mul_one, mul_one] at u
    rw [← k.rel.tgt ha]
    exact k.by_id u ha (Arr.id l)
  assoc a b c := by
    obtain ⟨_, _, ha⟩ := k.rel.exists_link a
    obtain ⟨_, _, hb⟩ := k.rel.exists_link b
    obtain ⟨_, _, hc⟩ := k.rel.exists_link c
    have u := k.mul ha (k.mul hb hc)
    rw [← mul_assoc, ← mul_assoc] at u
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    exact k.by_id (k.mul (k.mul ha hb) hc) u (Arr.id _)
  swap := k.swap
  reg_mul x y := (k.boxes.choose_spec.rect x y).1
  deg_mul x y := (k.boxes.choose_spec.rect x y).2
  strips := k.boxes.choose_spec.strips
  plusMul a b c := by
    obtain ⟨_, l, ha⟩ := k.rel.exists_link a
    obtain ⟨_, m, hb⟩ := k.rel.exists_link b
    obtain ⟨_, n, hc⟩ := k.rel.exists_link c
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    refine k.rel.match_of (k.mul (k.rel.plus ha hb) hc)
      (k.rel.plus (k.mul ha hc) (k.mul hb hc))
      (((Arr.fst l m).mul (Arr.id n)).pair ((Arr.snd l m).mul (Arr.id n))) ?_
    filter_upwards [k.src ha, k.src hb, k.src hc, k.rel.ev ha, k.rel.ev hb, k.rel.ev hc]
      with i u v w x y z
    rw [u, v, w]
    exact (chart_monoidal _).plusMul x y z
  mulPlus a b c := by
    obtain ⟨_, l, ha⟩ := k.rel.exists_link a
    obtain ⟨_, m, hb⟩ := k.rel.exists_link b
    obtain ⟨_, n, hc⟩ := k.rel.exists_link c
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    refine k.rel.match_of (k.mul ha (k.rel.plus hb hc))
      (k.rel.plus (k.mul ha hb) (k.mul ha hc))
      (((Arr.id l).mul (Arr.fst m n)).pair ((Arr.id l).mul (Arr.snd m n))) ?_
    filter_upwards [k.src ha, k.src hb, k.src hc, k.rel.ev ha, k.rel.ev hb, k.rel.ev hc]
      with i u v w x y z
    rw [u, v, w]
    exact (chart_monoidal _).mulPlus x y z
end Kit
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- Cat.Length.Reflect.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
variable [D.Length] [C.Length] [F.LengthPreserving]
include F
section
variable [F.Reflects]

theorem reflect_ranked [D.Ranked] : C.Ranked := by
  apply Ranked.ofFiber
  intro X U V h v
  have u := h.le.trans v
  rw [← F.len_cut (by exact dom_all F X) u, ← F.len_cut (by exact dom_all F X) v]
  exact Ranked.strict (lt_of_le_of_ne (F.cut_mono h.le)
    (fun e => h.ne ((F.cut_inj (by exact dom_all F X) u v).mp e)))
variable [F.CutSurj]

def fiberIsometry (X : C.Ob) : Set.Iic X.full ≃ᵢ Set.Iic (F.ob X).full where
  toFun U := ⟨F.cut U, F.cut_le_full (by exact dom_all F X) U.2⟩
  invFun V := ⟨F.liftCut X V, by rw [Set.mem_Iic]; exact liftCut_le_full F X ↑V⟩
  left_inv U := Subtype.ext (F.liftCut_cut (by exact dom_all F X) U.2)
  right_inv V := Subtype.ext (F.cut_liftCut (by exact dom_all F X) V.2)
  isometry_toFun := Isometry.of_dist_eq fun U V => F.dist_cut (by exact dom_all F X) U.2 V.2

theorem reflect_complete [D.Complete] : C.Complete := by
  have := F.reflect_ranked
  apply Complete.ofFiber
  exact fun X => completeSpace_coe_iff_isComplete.mp
    ((F.fiberIsometry X).completeSpace_iff.mpr (Complete.complete _))
end

theorem reflect_productLength [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [F.Rect] [D.ProductLength] : C.ProductLength where
  len_one := by
    (focus (rewrite [← Link.len_cut (1 : F.Link), Link.cut_one, ProductLength.len_one]; rotate_left; exact le_trans Cut.one_le_full (Eq.mpr (congrArg (fun x => Ob.full 1 ≤ x.full) (Link.src_one F)) (le_refl (Ob.full 1))); try with_reducible rfl))
  len_mul {X Y U V} u v := by
    (focus (rewrite [← Link.len_cut (F.link X * F.link Y), Link.cut_mul, ProductLength.len_mul (X := (F.link X).tgt) (Y := (F.link Y).tgt), Link.len_cut, Link.len_cut]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full)); exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full)); exact Link.cut_le_full (link F X) U; exact Link.cut_le_full (link F Y) V; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full)); exact le_trans v (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full)); exact Eq.mpr (congrArg (fun x => U * V ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full u v); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.Complete.lean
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
variable [Small.{1} ι] [UPTheory]

theorem cut_gap (ha : FitsCut U A) (hb : FitsCut U B) :
    Tendsto (fun i => gap (A i) (B i)) U (𝓝 (gap (cut U A) (cut U B))) := by
  unfold gap
  rw [← cut_inf ha hb]
  exact (cut_len ha).sub (cut_len ha.inf_right)

theorem cut_dist (ha : FitsCut U A) (hb : FitsCut U B) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist (cut U A) (cut U B))) :=
  (cut_gap ha hb).add (cut_gap hb ha)

theorem cut_le_iff (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U A ≤ cut U B ↔ Tendsto (fun i => gap (A i) (B i)) U (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun e => e ▸ cut_gap ha hb, tendsto_nhds_unique (cut_gap ha hb)⟩

theorem cut_eq_iff (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U A = cut U B ↔ Tendsto (fun i => dist (A i) (B i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun e => e ▸ cut_dist ha hb, tendsto_nhds_unique (cut_dist ha hb)⟩
variable [FreeUl U]

theorem diagonal_cut (ha : FitsCut U A) (B : ℕ → ∀ i, (C i).Cut)
    (hb : ∀ n, ∀ᶠ i in (U : Filter ι), B n i ≤ A i)
    (hc : CauchySeq (fun n => cut U (B n)))
    (P : ℕ → ι → Prop) (hp : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧
      (∀ᶠ i in (U : Filter ι), B (d i) i ≤ A i ∧ P (d i) i) ∧
      Tendsto (fun n => cut U (B n)) atTop (𝓝 (cut U (fun i => B (d i) i))) := by
  obtain ⟨r, -, rpos, rlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let q n := cut U (B n)
  have hs n := ha.mono (hb n)
  have hm n : ∀ᶠ i in (U : Filter ι), (B n i ≤ A i ∧ P n i) ∧
      ∀ k ≤ n, dist (B k i) (B n i) < dist (q k) (q n) + r n := by
    refine ((hb n).and (hp n)).and ?_
    exact (eventually_all_finite (Set.finite_le_nat n)).mpr fun k _ =>
      (cut_dist (hs k) (hs n)).eventually_lt_const
        (lt_add_of_pos_right _ (rpos n))
  obtain ⟨d, hd, h⟩ := FreeUl.diagonal hm
  refine ⟨d, hd, h.mono fun _ => And.left, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hs' : FitsCut U (fun i => B (d i) i) := ha.mono (h.mono fun _ hi => hi.1.1)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
  refine ⟨N, fun k hk => lt_of_le_of_lt (le_of_tendsto (cut_dist (hs k) hs') ?_)
    (show ε/3 + ε/3 < ε by linarith only [hε])⟩
  filter_upwards [h, hd.eventually (eventually_ge_atTop k),
    hd.eventually (rlim.eventually_lt_const (show 0 < ε/3 by positivity))] with i hi hi' hr
  exact (hi.2 k hi').le.trans (add_le_add (hN _ hk _ (le_trans hk hi')).le hr.le)

instance : (UP U C).Complete where
  complete a := by
    obtain ⟨A, ha, rfl⟩ := cut_lift a
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro q hq
    choose B hb e using fun n => cut_lift_le ha (q n).property
    have e' : (fun n => cut U (B n)) = fun n => (q n).val := funext e
    have h : CauchySeq (fun n => cut U (B n)) := by
      rw [e']
      exact hq.map uniformContinuous_subtype_val
    obtain ⟨d, _, hd, ht⟩ := diagonal_cut ha B (fun n => .of_forall (hb n)) h
      (fun _ _ => True) (by simp)
    rw [e'] at ht
    exact ⟨⟨_, cut_mono ha (hd.mono fun _ => And.left)⟩, tendsto_subtype_rng.2 ht⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- C03.Limit.RawProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Filter Topology

local instance lp_quasi {C D : Sheet} [C.Ab] [D.Ab] [C.Length] [D.Length]
    (F : C.Map D) [F.Total] [F.PP] [F.IsEquiv] [F.LengthPreserving] :
    F.quasi.LengthPreserving := by
  apply Map.LengthPreserving.of_rk
  intro Y _
  rw [← F.rk_ob (F.dom_all _)]
  have h := (F.isIso_quasiTarget Y (by (expose_names; exact (Map.comp_dom F (Map.quasi F) Y).mpr ⟨(Map.LiftData.dom_lift (Map.quasiData F) Y).mpr ((Map.inclusion_dom (fun x => True) Y).mpr ((Map.inclusion_dom (fun x => True) Y).mp ((Map.LiftData.dom_lift (Map.quasiData F) Y).mp h))), Map.LiftData.dom_lift_ob (Map.quasiData F) Y⟩))).rk_eq
  rw [(F.quasiTarget.on Y).src, (F.quasiTarget.on Y).tgt] at h
  exact h

theorem Sheet.free_rank [FreeReplacement]
    (C : Sheet) [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
    [C.Length] [C.Complete] [C.ProductLength] :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Rectangle) (_ : G.Biexact)
      (_ : G.Tag) (_ : G.StrictZero) (_ : G.FreeShape)
      (_ : G.Length) (_ : G.Complete) (_ : G.ProductLength)
      (g : C.Map G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.IsEquiv),
      g.LengthPreserving := by
  obtain ⟨G, a, t, tg, z, f, F, _, _, _, _⟩ := FreeReplacement.exists_free C
  let r := F.liftRectangle
  have : F.Rect := F.liftRect
  let l := F.pullLength
  have : F.LengthPreserving := F.pullLength_lengthPreserving
  refine ⟨G, a, t, r, F.reflect_biexact, tg, z, f, l, F.reflect_complete,
    F.reflect_productLength, F.quasi, inferInstance, inferInstance, inferInstance,
    inferInstance, lp_quasi F⟩
namespace Coh.Ultra
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Strict]

def Kit.ultra {g : (UP U (fun i => (W i).G)).Map V.G} [g.Total] [g.PP] [g.Sym]
    [g.IsEquiv] [g.LengthPreserving]
    (k : Kit g) (r : Envelope.Realization V k.c k.P k.I) (hr : r.Onto) :
    Ultra U W V where
  g := g
  Pass a l B := ∃ A, k.L A a l ∧ r.send A = B
  passLaw := {
    typed := by
      rintro _ _ _ ⟨_, ha, rfl⟩
      exact ⟨k.adm ha, (k.rel.src ha).mono fun _ e => e.symm, r.bundle (k.rel.ok ha),
        (r.eta (k.rel.ok ha)).trans (k.rel.tgt ha).symm⟩
    exists_pass h l e := by
      obtain ⟨A, ha⟩ := k.has h l e
      exact ⟨_, A, ha, rfl⟩
    exists_src b := by
      obtain ⟨A, hA, h⟩ := hr b
      obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
      exact ⟨a, l, A, ha, h⟩
    relax := by
      rintro _ _ _ ⟨A, ha, rfl⟩
      exact (k.rel.relax ha).congr
        (.of_forall fun _ => ⟨fun _ => .rfl, fun _ => rfl⟩)
        ⟨fun _ => (r.reg (k.rel.ok ha)).symm, fun e => (r.deg e).symm⟩
    pass_zero := by
      obtain ⟨A, ha⟩ := k.has (Adm.zero ..) 0 (.of_forall fun i => (W i).η.ob_zero)
      refine ⟨A, ha, (r.bundle (k.rel.ok ha)).eq_zero (V.tor_iff.mpr ?_)⟩
      rw [r.eta (k.rel.ok ha), ← k.rel.tgt ha]
      simp
    pass_one := ⟨_, k.unit, r.unit⟩
    pass_mul := by
      rintro _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      exact ⟨_, k.mul ha hb, r.box (k.rel.ok ha) (k.rel.ok hb)⟩
    pass_plus := by
      rintro _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      exact ⟨_, k.rel.plus ha hb, r.plus (k.rel.ok ha) (k.rel.ok hb)⟩ }

theorem passesOver [ChartTheory] [Envelope.Available] [FreeUl U]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
    (g : (UP U (fun i => (W i).G)).Map G)
    [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving] :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict) (_ : O.coh.Metric),
      ∃ P, PassLaw U W O.coh g P := by
  obtain ⟨k⟩ := kit g
  obtain ⟨_, q⟩ := k.full
  obtain ⟨O, s, m, r, h⟩ := Envelope.Available.realize_onto k.rel.law k.monoidal q
  exact ⟨O, s, m g.quasi.reflect_complete k.closed, _, (k.ultra r h).passLaw⟩

theorem exists_ultra [FreeReplacement] [ChartTheory] [Envelope.Available]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] :
    ∃ (V : Coh) (_ : V.Strict) (_ : V.Metric) (_ : V.G.FreeShape),
      Nonempty (Ultra U W V) := by
  obtain ⟨G, _, _, _, _, _, _, f, _, _, _, g, _, _, _, _, _⟩ :=
    Sheet.free_rank (UP U (fun i => (W i).G))
  obtain ⟨O, s, m, P, h⟩ := passesOver g
  exact ⟨O.coh, s, m, f, ⟨{g := g, Pass := P, passLaw := h}⟩⟩
end Coh.Ultra
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C04.Lift.FlagCone.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, Conjectures.Bsd.SeedC03.ShaFiniteness.FTh (L i)]
variable {M : Type*} [RankLat M] [Conjectures.Bsd.SeedC03.ShaFiniteness.FTh M]
variable (c : RankCone l L M r)

def level (x : ∀ i, Conjectures.Bsd.SeedC03.ShaFiniteness.F (L i)) (t : ℝ) : M :=
  ⨅ s < t, c.lim fun i => cut (x i) s

def limF (x : ∀ i, Conjectures.Bsd.SeedC03.ShaFiniteness.F (L i)) : Conjectures.Bsd.SeedC03.ShaFiniteness.F M :=
  assemble _ (c.level x)

def Uniform (l : Filter ι) (x : ∀ i, Conjectures.Bsd.SeedC03.ShaFiniteness.F (L i)) : Prop :=
  ∃ a b, ∀ᶠ i in l, InCap a b (x i)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
end
end
end

-- C04.Lift.StrictCut.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

def strictCut {X : Type*} [Flags X] (x : X) (t : ℝ) : Obj X :=
  ⨆ s > t, cut x s
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C04.Lift.RankConeAPI.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}
variable {L : ι → Type*} {M : Type*} {r : ι → ℝ}
section Val
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M]
variable (c : RankCone l L M r) (x y : ∀ i, L i)

theorem tendsto_gap :
    Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 (gap (c.lim x) (c.lim y))) :=
  c.valCone.tendsto_gap rfl rfl

theorem tendsto_d1 :
    Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 (d1 (c.lim x) (c.lim y))) :=
  c.valCone.tendsto_d1 rfl rfl

include c in
theorem tendsto_len_top :
    Tendsto (fun i => r i * len (⊤ : L i)) l (𝓝 (total M)) :=
  c.valCone.tendsto_len c.lim_top

include c in
theorem tendsto_len_bot :
    Tendsto (fun i => r i * len (⊥ : L i)) l (𝓝 0) := by
  rw [← len_bot (L := M)]
  exact c.valCone.tendsto_len c.lim_bot

def hom : BoundedLatticeHom (∀ i, L i) M where
  toFun := c.lim
  map_sup' := c.lim_sup
  map_inf' := c.lim_inf
  map_top' := c.lim_top
  map_bot' := c.lim_bot

theorem monotone : Monotone c.lim := OrderHomClass.monotone c.hom

theorem lim_finset_sup {κ : Type*} (s : Finset κ) (f : κ → ∀ i, L i) :
    c.lim (fun i => s.sup fun j => f j i) = s.sup fun j => c.lim (f j) := by
  simp_rw [← Finset.sup_apply]
  exact map_finset_sup c.hom s f

theorem lim_finset_inf {κ : Type*} (s : Finset κ) (f : κ → ∀ i, L i) :
    c.lim (fun i => s.inf fun j => f j i) = s.inf fun j => c.lim (f j) := by
  simp_rw [← Finset.inf_apply]
  exact map_finset_inf c.hom s f
section
variable [l.NeBot]

theorem le_iff :
    c.lim x ≤ c.lim y ↔ Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 0) :=
  c.valCone.le_iff rfl rfl

theorem eq_iff :
    c.lim x = c.lim y ↔ Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 0) :=
  c.valCone.eq_iff rfl rfl
variable {x y}

theorem mono (h : ∀ᶠ i in l, x i ≤ y i) : c.lim x ≤ c.lim y :=
  c.valCone.le rfl rfl h

theorem congr (h : ∀ᶠ i in l, x i = y i) : c.lim x = c.lim y :=
  c.valCone.eq rfl rfl h
end
section Unit
variable (c : RankCone l L M) (x y : ∀ i, L i)

theorem tendsto_len' :
    Tendsto (fun i => len (x i)) l (𝓝 (len (c.lim x))) := by
  simpa only [one_mul] using c.tendsto_len x

theorem tendsto_d1' :
    Tendsto (fun i => d1 (x i) (y i)) l (𝓝 (d1 (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_d1 x y

theorem tendsto_gap' :
    Tendsto (fun i => gap (x i) (y i)) l (𝓝 (gap (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_gap x y
variable [l.NeBot]

theorem le_iff' :
    c.lim x ≤ c.lim y ↔ Tendsto (fun i => gap (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.le_iff x y

theorem eq_iff' :
    c.lim x = c.lim y ↔ Tendsto (fun i => d1 (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.eq_iff x y
end Unit
section Surjective
variable {x}

theorem exists_le (hs : Function.Surjective c.lim) {y : M} (hy : y ≤ c.lim x) :
    ∃ z, c.lim z = y ∧ z ≤ x := by
  obtain ⟨z, rfl⟩ := hs y
  exact ⟨_, (c.lim_inf z x).trans (inf_eq_left.mpr hy), fun _ => inf_le_right⟩

theorem exists_ge (hs : Function.Surjective c.lim) {y : M} (hy : c.lim x ≤ y) :
    ∃ z, c.lim z = y ∧ x ≤ z := by
  obtain ⟨z, rfl⟩ := hs y
  exact ⟨_, (c.lim_sup x z).trans (sup_eq_right.mpr hy), fun _ => le_sup_left⟩
end Surjective
section Free
variable [FreeUl U] (c : RankCone U L M r)

theorem isClosed_range : IsClosed (Set.range c.lim) :=
  (c.valCone.isComplete dist_eq_d1).isClosed

theorem isClosed_graph {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ x, c.lim x = p.1 ∧ (∀ᶠ i in U, ok i (x i)) ∧
      Tendsto (fun i => obs i (x i)) U (𝓝 p.2)} :=
  c.valCone.isClosed_graph dist_eq_d1 ok obs
end Free
end Val
section Rank
variable [∀ i, RankLat (L i)] [RankLat M]
section
variable (c : RankCone l L M r) (x y : ∀ i, L i)

theorem tendsto_dist :
    Tendsto (fun i => r i * dist (x i) (y i)) l (𝓝 (dist (c.lim x) (c.lim y))) := by
  simp_rw [dist_eq_d1]
  exact c.tendsto_d1 x y

theorem eq_iff_dist [l.NeBot] :
    c.lim x = c.lim y ↔ Tendsto (fun i => r i * dist (x i) (y i)) l (𝓝 0) := by
  simp_rw [dist_eq_d1]
  exact c.eq_iff x y

include c in
theorem tendsto_total : Tendsto (fun i => r i * total (L i)) l (𝓝 (total M)) :=
  c.tendsto_len_top
end
variable (c : RankCone l L M) (x y : ∀ i, L i)

theorem tendsto_dist' :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_dist x y

theorem eq_iff_dist' [l.NeBot] :
    c.lim x = c.lim y ↔ Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.eq_iff_dist x y

include c in
theorem tendsto_total' : Tendsto (fun i => total (L i)) l (𝓝 (total M)) := by
  simpa only [one_mul] using c.tendsto_total
end Rank
section Factor
variable {N : Type*}
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M] [RankLat N]
variable (c : RankCone l L M r) (d : RankCone l L N r)
variable [l.NeBot]

theorem exists_factor (hs : Function.Surjective c.lim) :
    ∃ f : BoundedLatticeHom M N,
      (∀ x, f (c.lim x) = d.lim x) ∧ (∀ x, len (f x) = len x) ∧ Isometry f := by
  choose g hg using id hs
  let f := fun x => d.lim (g x)
  have hf (x) : f (c.lim x) = d.lim x :=
    (d.eq_iff ..).mpr ((c.eq_iff ..).mp (hg _))
  let F : BoundedLatticeHom M N := {
    toFun := f
    map_sup' := by
      intro x y
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      rw [← c.lim_sup, hf, hf, hf, d.lim_sup]
    map_inf' := by
      intro x y
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      rw [← c.lim_inf, hf, hf, hf, d.lim_inf]
    map_top' := by rw [← c.lim_top, hf, d.lim_top]
    map_bot' := by rw [← c.lim_bot, hf, d.lim_bot]
  }
  refine ⟨F, hf, ?_, Isometry.of_dist_eq ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := hs x
    change len (f _) = _
    rw [hf]
    exact tendsto_nhds_unique (d.tendsto_len x) (c.tendsto_len x)
  · intro x y
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    change dist (f _) (f _) = _
    rw [hf, hf, dist_eq_d1, dist_eq_d1]
    exact tendsto_nhds_unique (d.tendsto_d1 x y) (c.tendsto_d1 x y)
end Factor
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
end
end
end

-- C04.Join.FlagCone.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Filter Topology
variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M] (c : RankCone l L M r)
variable {x y : ∀ i, F (L i)} {a b s t : ℝ}

lemma Uniform.congr (hx : Uniform l x) (h : ∀ᶠ i in l, x i = y i) : Uniform l y := by
  obtain ⟨a, b, hx⟩ := hx
  exact ⟨a, b, (hx.and h).mono fun _ hi => hi.2 ▸ hi.1⟩

lemma uniform_anchor (t : ℝ) : Uniform l (fun i => (anchor t : F (L i))) :=
  ⟨_, _, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

lemma uniform_zero : Uniform l (fun i => (0 : F (L i))) := by
  simpa only [anchor_zero] using uniform_anchor (l := l) (L := L) 0

lemma uniform_indic (u : ∀ i, L i) : Uniform l (fun i => indic (u i)) :=
  ⟨0, 1, .of_forall fun _ => inCap_ind _⟩

lemma Uniform.common (hx : Uniform l x) (hy : Uniform l y) :
    ∃ a b, a ≤ b ∧ (∀ᶠ i in l, InCap a b (x i)) ∧ (∀ᶠ i in l, InCap a b (y i)) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  exact ⟨min a d, max a (max b e), le_trans (min_le_left ..) (le_max_left ..),
    h.mono fun _ hi => hi.mono (min_le_left ..) ((le_max_left ..).trans (le_max_right ..)),
    g.mono fun _ hi => hi.mono (min_le_right ..) ((le_max_right ..).trans (le_max_right ..))⟩

lemma Uniform.inf (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => x i ⊓ y i) :=
  let ⟨_,_,_,h,g⟩ := hx.common hy
  ⟨_, _, (h.and g).mono fun _ hi => hi.1.inf hi.2⟩

lemma Uniform.sup (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => x i ⊔ y i) :=
  let ⟨_,_,_,h,g⟩ := hx.common hy
  ⟨_, _, (h.and g).mono fun _ hi => hi.1.sup hi.2⟩

lemma Uniform.shift (hx : Uniform l x) (s : ℝ) :
    Uniform l (fun i => shift (x i) s) :=
  let ⟨_,_,h⟩ := hx
  ⟨_, _, h.mono fun _ hi => hi.shift _⟩

lemma Uniform.dil (hx : Uniform l x) (s : ℝ) :
    Uniform l (fun i => dil s (x i)) := by
  rcases le_total s 0 with h|h
  · simpa only [dil_nonpos h] using (uniform_zero (l := l) (L := L))
  · obtain ⟨_,_,g⟩ := hx
    exact ⟨_, _, g.mono fun _ hi => hi.dil h⟩

lemma Uniform.clip (hx : Uniform l x) (a b : ℝ) :
    Uniform l (fun i => clip (x i) a b) :=
  (hx.inf (uniform_anchor b)).sup (uniform_anchor a)

lemma uniform_clip (x : ∀ i, F (L i)) (h : a ≤ b) :
    Uniform l (fun i => clip (x i) a b) :=
  ⟨a,b,.of_forall fun _ => inCap_clip _ h⟩

lemma Uniform.cadd (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => cadd (x i) (y i)) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a+d,b+e, (h.and g).mono fun _ hi => ⟨?_, ?_⟩⟩
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hi.1.1 hi.2.1
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hi.1.2 hi.2.2

omit [FTh M] in
private lemma level_le (h : s < t) :
    c.level x t ≤ c.lim (fun i => cut (x i) s) := iInf₂_le s h
variable [l.NeBot]

private lemma isFil_level (hx : Uniform l x) : IsFil (c.level x) := by
  obtain ⟨a, b, hx⟩ := hx
  let := FTh.theory M
  have ha : Antitone (c.level x) :=
    fun _ _ h => le_iInf₂ fun _ hs => c.level_le (hs.trans_le h)
  refine isFil_bounded (X := F M) _ ha ?_ a b ?_ ?_
  · intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let f (s : Set.Iio t) := c.lim (fun i => cut (x i) s)
    have he : iInf f = c.level x t := iInf_subtype
    have ht : Tendsto f atTop (𝓝 (c.level x t)) := by
      rw [← he]
      exact tendsto_atTop_iInf fun _ _ h => c.monotone fun i => antitone_cut (x i) h
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (ha hu.2)]
    rw [dist_comm, dist_rank_of_le (show _ ≤ f s from c.level_le s.2)] at hs
    exact (sub_le_sub (len_mono (c.level_le hu.1)) le_rfl).trans_lt hs
  · intro t ht
    apply top_unique
    rw [← c.lim_top]
    exact le_iInf₂ fun _ hs => c.mono (hx.mono fun _ hi =>
      (anchor_le_iff.mp ((anchor_mono (hs.le.trans ht)).trans hi.1)).ge)
  · intro t ht
    obtain ⟨s, hs, hst⟩ := exists_between ht
    apply bot_unique
    rw [← c.lim_bot]
    exact (c.level_le hst).trans (c.mono (hx.mono fun _ hi =>
      (le_anchor_iff.mp hi.2 _ hs).le))

lemma cut_limF (hx : Uniform l x) (t : ℝ) :
    cut (c.limF x) t = ⨅ s < t, c.lim (fun i => cut (x i) s) :=
  congrFun (cut_assemble (X := F M) (c.isFil_level hx)) t

lemma cut_limF_le (hx : Uniform l x) (h : s < t) :
    cut (c.limF x) t ≤ c.lim (fun i => cut (x i) s) := by
  rw [c.cut_limF hx]
  exact c.level_le h

lemma le_cut_limF (hx : Uniform l x) (t : ℝ) :
    c.lim (fun i => cut (x i) t) ≤ cut (c.limF x) t := by
  rw [c.cut_limF hx]
  exact le_iInf₂ fun _ h => c.monotone fun _ => antitone_cut _ h.le

lemma limF_eq (hx : Uniform l x) {z : F M}
    (lower : ∀ t, c.lim (fun i => cut (x i) t) ≤ cut z t)
    (upper : ∀ s t, s < t → cut z t ≤ c.lim (fun i => cut (x i) s)) :
    c.limF x = z := by
  apply cut_ext
  intro t
  apply le_antisymm
  · exact ge_of_tendsto ((cut_left z t).mono Set.Iio_subset_Iic_self)
      (mem_of_superset self_mem_nhdsWithin fun s h => (c.cut_limF_le hx h).trans (lower s))
  · rw [c.cut_limF hx]
    exact le_iInf₂ fun _ h => upper _ _ h

lemma limF_eq_of_cut (hx : Uniform l x) {z : F M}
    (h : ∀ t, c.lim (fun i => cut (x i) t) = cut z t) :
    c.limF x = z :=
  c.limF_eq hx (fun t => (h t).le) (fun _ _ ht => (antitone_cut z ht.le).trans (h _).ge)

lemma limF_mono (hx : Uniform l x) (hy : Uniform l y) (h : ∀ᶠ i in l, x i ≤ y i) :
    c.limF x ≤ c.limF y := by
  apply le_iff_cut.mpr
  intro t
  rw [c.cut_limF hx, c.cut_limF hy]
  exact iInf₂_mono fun _ _ => c.mono (h.mono fun _ hi => cut_mono hi _)

lemma limF_congr (h : ∀ᶠ i in l, x i = y i) : c.limF x = c.limF y := by
  unfold limF
  congr 1
  funext t
  exact iInf_congr fun _ => iInf_congr fun _ => c.congr (h.mono fun _ hi => by rw [hi])

lemma limF_anchor (t : ℝ) :
    c.limF (fun _ => anchor t) = anchor t := by
  apply c.limF_eq_of_cut (uniform_anchor _)
  intro s
  rcases le_or_gt s t with h|h
  · simpa only [cut_anchor, ite_eq_left h] using c.lim_top
  · simpa only [cut_anchor, ite_eq_right h.not_ge] using c.lim_bot

lemma limF_zero : c.limF (fun _ => 0) = 0 := by
  simpa only [anchor_zero] using c.limF_anchor 0

lemma limF_indic (u : ∀ i, L i) :
    c.limF (fun i => indic (u i)) = indic (c.lim u) := by
  apply c.limF_eq_of_cut (uniform_indic _)
  intro t
  simp_rw [indic, cut_ind]
  split
  · exact c.lim_top
  split
  · rfl
  exact c.lim_bot

lemma inCap_limF (h : ∀ᶠ i in l, InCap a b (x i)) : InCap a b (c.limF x) := by
  constructor
  · rw [← c.limF_anchor]
    exact c.limF_mono (uniform_anchor _) ⟨_,_,h⟩ (h.mono fun _ hi => hi.1)
  · rw [← c.limF_anchor]
    exact c.limF_mono ⟨_,_,h⟩ (uniform_anchor _) (h.mono fun _ hi => hi.2)

lemma capped_limF (hx : Uniform l x) : Capped (c.limF x) :=
  let ⟨_,_,h⟩ := hx
  ⟨_,_,c.inCap_limF h⟩

local instance cutTheoryCone {N : Type*} [RankLat N] [FTh N] : CutTheory (F N) :=
  (FTh.theory N).cuts _

lemma limF_sup (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => x i ⊔ y i) = c.limF x ⊔ c.limF y := by
  apply c.limF_eq (hx.sup hy)
  · intro t
    simp_rw [cut_sup, c.lim_sup]
    exact sup_le_sup (c.le_cut_limF hx _) (c.le_cut_limF hy _)
  · intro s t h
    simp_rw [cut_sup, c.lim_sup]
    exact sup_le_sup (c.cut_limF_le hx h) (c.cut_limF_le hy h)

lemma limF_inf (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => x i ⊓ y i) = c.limF x ⊓ c.limF y := by
  apply c.limF_eq (hx.inf hy)
  · intro t
    simp_rw [cut_inf, c.lim_inf]
    exact inf_le_inf (c.le_cut_limF hx _) (c.le_cut_limF hy _)
  · intro s t h
    simp_rw [cut_inf, c.lim_inf]
    exact inf_le_inf (c.cut_limF_le hx h) (c.cut_limF_le hy h)

lemma limF_clip (hx : Uniform l x) (a b : ℝ) :
    c.limF (fun i => clip (x i) a b) = clip (c.limF x) a b := by
  rw [clip, ← c.limF_anchor a, ← c.limF_anchor b, ← c.limF_inf hx (uniform_anchor _),
    ← c.limF_sup (hx.inf (uniform_anchor _)) (uniform_anchor _)]
  rfl

lemma limF_shift (hx : Uniform l x) (u : ℝ) :
    c.limF (fun i => shift (x i) u) = shift (c.limF x) u := by
  apply c.limF_eq (hx.shift u)
  · intro t
    simp_rw [cut_shift]
    exact c.le_cut_limF hx _
  · intro s t h
    simp_rw [cut_shift]
    exact c.cut_limF_le hx (by gcongr)

lemma limF_dil (hx : Uniform l x) (u : ℝ) :
    c.limF (fun i => dil u (x i)) = dil u (c.limF x) := by
  rcases le_or_gt u 0 with h|h
  · simpa only [dil_nonpos h] using c.limF_zero
  apply c.limF_eq (hx.dil u)
  · intro t
    simp_rw [cut_dil h]
    exact c.le_cut_limF hx _
  · intro s t g
    simp_rw [cut_dil h]
    exact c.cut_limF_le hx (by gcongr)

lemma strictCut_limF_le (hx : Uniform l x) (t : ℝ) :
    strictCut (c.limF x) t ≤ c.lim (fun i => strictCut (x i) t) := by
  refine iSup₂_le fun s hs => ?_
  obtain ⟨u, htu, hus⟩ := exists_between hs
  exact (c.cut_limF_le hx hus).trans (c.monotone fun _ => le_iSup₂ (f := fun u _ => cut _ u) u htu)

lemma le_strictCut_limF (hx : Uniform l x) (h : s < t) :
    c.lim (fun i => strictCut (x i) t) ≤ strictCut (c.limF x) s :=
  calc
    _ ≤ c.lim (fun i => cut (x i) t) := c.monotone fun _ =>
      iSup₂_le fun _ hu => antitone_cut _ hu.le
    _ ≤ _ := (c.le_cut_limF hx _).trans (le_iSup₂ (f := fun u _ => cut _ u) t h)

lemma strictCut_limF (hx : Uniform l x) (t : ℝ) :
    strictCut (c.limF x) t = ⨆ s > t, c.lim (fun i => strictCut (x i) s) := by
  refine le_antisymm ?_ (iSup₂_le fun _ h => c.le_strictCut_limF hx h)
  refine iSup₂_le fun s hs => ?_
  obtain ⟨u, htu, hus⟩ := exists_between hs
  calc
    _ ≤ strictCut (c.limF x) u := le_iSup₂ (f := fun v _ => cut _ v) s hus
    _ ≤ _ := (c.strictCut_limF_le hx u).trans
      (le_iSup₂ (f := fun v _ => c.lim (fun i => strictCut (x i) v)) u htu)

lemma cut_limF_eq (hx : Uniform l x) (ht : ContinuousAt (cut (c.limF x)) t) :
    cut (c.limF x) t = c.lim (fun i => cut (x i) t) := by
  refine le_antisymm ?_ (c.le_cut_limF hx t)
  exact le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t)))
    (mem_of_superset self_mem_nhdsWithin fun s h => c.cut_limF_le hx h)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
end
end
end

-- ALE.lean
section
section
open Filter Topology
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
variable {α β : Type*}

def ALE (l : Filter α) (f g : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε
namespace ALE
variable {l : Filter α} {m : Filter β} {f g h k : α → ℝ} {a b : ℝ}

theorem of_eventually (h : ∀ᶠ x in l, f x ≤ g x) : (ALE (l) (f) (g)) :=
  fun _ hε => h.mono fun _ hx => hx.trans (le_add_of_nonneg_right hε.le)

theorem of_forall (h : ∀ x, f x ≤ g x) : (ALE (l) (f) (g)) :=
  of_eventually (.of_forall h)

theorem refl (f : α → ℝ) : (ALE (l) (f) (f)) := of_forall fun _ => le_rfl

theorem rfl : (ALE (l) (f) (f)) := refl _

theorem trans (hfg : (ALE (l) (f) (g))) (hgh : (ALE (l) (g) (h))) : (ALE (l) (f) (h)) := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hgh _ (half_pos hε)] with x hx hx'
  exact hx.trans (by grw [hx', add_assoc, add_halves])

instance : Trans (ALE l) (ALE l) (ALE l) := ⟨trans⟩

instance : Trans (ALE l) (EventuallyLE l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k)⟩

instance : Trans (EventuallyLE l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h).trans k⟩

instance : Trans (EventuallyEq l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h.le).trans k⟩

instance : Trans (ALE l) (EventuallyEq l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k.le)⟩

theorem const (hab : a ≤ b) : (ALE (l) ((fun _ => a)) ((fun _ => b))) :=
  of_forall fun _ => hab

theorem le_const [l.NeBot] (hab : (ALE (l) ((fun _ => a)) ((fun _ => b)))) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => (hab ε hε).exists.choose_spec

theorem filter_mono (hfg : (ALE (l) (f) (g))) {l' : Filter α} (h : l' ≤ l) : (ALE (l') (f) (g)) :=
  fun ε hε => h (hfg ε hε)

theorem comp_tendsto (hfg : (ALE (l) (f) (g))) {v : β → α} (hv : Tendsto v m l) :
    (ALE (m) ((fun x => f (v x))) ((fun x => g (v x)))) :=
  fun ε hε => hv.eventually (hfg ε hε)

theorem of_eps (h : ∀ ε : ℝ, 0 < ε → (ALE (l) (f) ((fun x => g x + ε)))) : (ALE (l) (f) (g)) := by
  intro ε hε
  simpa [add_assoc] using h _ (half_pos hε) _ (half_pos hε)

theorem mono_sub (hfg : (ALE (l) (f) (g)))
    (hle : ∀ᶠ x in l, h x - k x ≤ f x - g x) : (ALE (l) (h) (k)) :=
  fun ε hε => (hle.and (hfg ε hε)).mono fun _ hx =>
    sub_le_iff_le_add'.mp (hx.1.trans (sub_le_iff_le_add'.mpr hx.2))

theorem mono_sub' (hfg : (ALE (l) (f) (g)))
    (hle : ∀ x, h x - k x ≤ f x - g x) : (ALE (l) (h) (k)) :=
  hfg.mono_sub (.of_forall hle)

theorem congr (hfg : (ALE (l) (f) (g))) (hf : f =ᶠ[l] h) (hg : g =ᶠ[l] k) : (ALE (l) (h) (k)) :=
  calc h =ᶠ[l] f := hf.symm
    (ALE (l) (_) (g)) := hfg
    _ =ᶠ[l] k := hg

theorem neg (hfg : (ALE (l) (f) (g))) : (ALE (l) ((fun x => -g x)) ((fun x => -f x))) :=
  hfg.mono_sub' fun _ => le_of_eq (neg_sub_neg _ _)

theorem add (hfg : (ALE (l) (f) (g))) (hhk : (ALE (l) (h) (k))) :
    (ALE (l) ((fun x => f x + h x)) ((fun x => g x + k x))) := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hhk _ (half_pos hε)] with x hx hx'
  grw [hx, hx', add_add_add_comm, add_halves]

theorem sub (hfg : (ALE (l) (f) (g))) (hhk : (ALE (l) (h) (k))) :
    (ALE (l) ((fun x => f x - k x)) ((fun x => g x - h x))) := hfg.add hhk.neg

theorem sum {s : Finset β} {F G : β → α → ℝ} (h : ∀ i ∈ s, (ALE (l) (F i) (G i))) :
    (ALE (l) ((fun x => ∑ i ∈ s, F i x)) ((fun x => ∑ i ∈ s, G i x))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem max (hfg : (ALE (l) (f) (g))) (hhk : (ALE (l) (h) (k))) :
    (ALE (l) ((fun x => max (f x) (h x))) ((fun x => max (g x) (k x)))) :=
  fun ε hε => ((hfg ε hε).and (hhk ε hε)).mono fun _ hx => by
    rw [← max_add_add_right]
    exact max_le_max hx.1 hx.2

theorem min (hfg : (ALE (l) (f) (g))) (hhk : (ALE (l) (h) (k))) :
    (ALE (l) ((fun x => min (f x) (h x))) ((fun x => min (g x) (k x)))) :=
  fun ε hε => ((hfg ε hε).and (hhk ε hε)).mono fun _ hx => by
    rw [← min_add_add_right]
    exact min_le_min hx.1 hx.2

theorem mul_of_bdd (hfg : (ALE (l) (f) (g)))
    (hn : ∀ᶠ x in l, 0 ≤ h x) (hb : IsBoundedUnder (· ≤ ·) l h) :
    (ALE (l) ((fun x => h x * f x)) ((fun x => h x * g x))) := by
  obtain ⟨b, hb⟩ := hb
  change ∀ᶠ x in l, h x ≤ b at hb
  obtain ⟨c, hc⟩ := exists_gt (Max.max b 0)
  obtain ⟨hbc,hc⟩ := max_lt_iff.mp hc
  intro ε hε
  filter_upwards [hfg _ (div_pos hε hc), hn, hb] with x hx hnx hbx
  calc
    _ ≤ h x * (g x + ε/c) := mul_le_mul_of_nonneg_left hx hnx
    _ ≤ h x * g x + c * (ε/c) := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hbx.trans hbc.le) (div_pos hε hc).le)
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

theorem const_mul (hfg : (ALE (l) (f) (g))) (ha : 0 ≤ a) :
    (ALE (l) ((fun x => a * f x)) ((fun x => a * g x))) :=
  hfg.mul_of_bdd (.of_forall fun _ => ha) ⟨a, eventually_map.mpr (.of_forall fun _ => le_rfl)⟩

theorem mul_const (hfg : (ALE (l) (f) (g))) (ha : 0 ≤ a) :
    (ALE (l) ((fun x => f x * a)) ((fun x => g x * a))) := by
  simpa only [mul_comm a] using hfg.const_mul ha

theorem eventually_lt (hfa : (ALE (l) (f) ((fun _ => a)))) (hab : a < b) :
    ∀ᶠ x in l, f x < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  filter_upwards [hfa _ (sub_pos.mpr hac)] with x hx
  exact hx.trans_lt (by simpa using hcb)

theorem eventually_gt (haf : (ALE (l) ((fun _ => a)) (f))) (hba : b < a) :
    ∀ᶠ x in l, b < f x := by
  simpa using haf.neg.eventually_lt (neg_lt_neg hba)

theorem tendsto (haf : (ALE (l) ((fun _ => a)) (f))) (hfa : (ALE (l) (f) ((fun _ => a)))) :
    Tendsto f l (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ => haf.eventually_gt, fun _ => hfa.eventually_lt⟩

end ALE
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
variable {α β : Type*}
variable {l : Filter α} {m : Filter β} {f g h k : α → ℝ} {a b : ℝ}
theorem PortAuxPortNeutralUnitary.Filter.Tendsto.ale (hf : Tendsto f l (𝓝 a)) :
    (ALE (l) (f) ((fun _ => a))) :=
  fun _ hε => hf.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))

theorem PortAuxPortNeutralUnitary.Filter.Tendsto.ge_ale (hf : Tendsto f l (𝓝 a)) :
    (ALE (l) ((fun _ => a)) (f)) := by
  simpa using hf.neg.ale.neg

namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
namespace ALE
theorem of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hab : a ≤ b) :
    (ALE (l) (f) (g)) :=
  hf.ale.trans ((const hab).trans hg.ge_ale)

theorem le [l.NeBot] (hfg : (ALE (l) (f) (g)))
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) : a ≤ b :=
  (hf.ge_ale.trans (hfg.trans hg.ale)).le_const

theorem tendsto_sub (hfg : (ALE (l) (f) (g))) (hgf : (ALE (l) (g) (f))) :
    Tendsto (fun x => f x - g x) l (𝓝 0) :=
  tendsto (hgf.mono_sub' fun _ => by simp) (hfg.mono_sub' fun _ => by simp)

theorem of_tendsto_sub (h : Tendsto (fun x => f x - g x) l (𝓝 0)) :
    (ALE (l) (f) (g)) :=
  h.ale.mono_sub' fun _ => by simp

theorem tendsto_max_zero (hfg : (ALE (l) (f) (g))) :
    Tendsto (fun x => Max.max (f x - g x) 0) l (𝓝 0) :=
  tendsto (of_forall fun x => le_max_right ..) fun ε hε =>
    (hfg ε hε).mono fun _ hx => by
      rw [zero_add]
      exact max_le (sub_le_iff_le_add'.mpr hx) hε.le

theorem of_tendsto_max_zero (h : Tendsto (fun x => Max.max (f x - g x) 0) l (𝓝 0)) :
    (ALE (l) (f) (g)) :=
  h.ale.mono_sub' fun _ => by simp

theorem curry {F G : α × β → ℝ}
    (h : ∀ᶠ x in l, (ALE (m) ((fun y => F (x,y))) ((fun y => G (x,y))))) :
    (ALE (l.curry m) (F) (G)) :=
  fun ε hε => eventually_curry_iff.mpr (h.mono fun _ hx => hx ε hε)

theorem curry_fst (hfg : (ALE (l) (f) (g))) :
    (ALE (l.curry m) ((fun p => f p.1)) ((fun p => g p.1))) :=
  hfg.comp_tendsto (tendsto_fst.mono_left curry_le_prod)

theorem of_curry_fst [m.NeBot] (hfg : (ALE (l.curry m) ((fun p => f p.1)) ((fun p => g p.1)))) :
    (ALE (l) (f) (g)) :=
  fun ε hε => (eventually_curry_iff.mp (hfg ε hε)).mono fun _ hx => hx.exists.choose_spec

theorem const_left_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, (ALE (l) ((fun _ => v i)) (f))) :
    (ALE (l) ((fun _ => a)) (f)) := by
  intro ε hε
  obtain ⟨i, hi, hi'⟩ := (h.and (hv.ge_ale _ (half_pos hε))).exists
  filter_upwards [hi _ (half_pos hε)] with x hx
  exact hi'.trans (by grw [hx, add_assoc, add_halves])

theorem const_right_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, (ALE (l) (f) ((fun _ => v i)))) :
    (ALE (l) (f) ((fun _ => a))) := by
  simpa using (const_left_limit hv.neg (h.mono fun _ hi => hi.neg)).neg

theorem exists_ge_tendsto (hfa : (ALE (l) (f) ((fun _ => a)))) :
    ∃ g, Tendsto g l (𝓝 a) ∧ ∀ x, f x ≤ g x :=
  ⟨fun x => Max.max (f x) a, tendsto
    (of_forall fun _ => le_max_right _ _)
    (by simpa using hfa.max (.refl (fun _ => a))),
    fun _ => le_max_left _ _⟩

theorem exists_le_tendsto (haf : (ALE (l) ((fun _ => a)) (f))) :
    ∃ g, Tendsto g l (𝓝 a) ∧ ∀ x, g x ≤ f x :=
  ⟨fun x => Min.min (f x) a, tendsto
    (by simpa using haf.min (.refl (fun _ => a)))
    (of_forall fun _ => min_le_right _ _), fun _ => min_le_left _ _⟩

theorem map_upper (hfa : (ALE (l) (f) ((fun _ => a)))) {v : ℝ → ℝ}
    (hc : ContinuousAt v a) (hv : Monotone v) :
    (ALE (l) ((fun x => v (f x))) ((fun _ => v a))) := by
  obtain ⟨u, hu, hlu⟩ := hfa.exists_ge_tendsto
  exact (of_forall fun x => hv (hlu x)).trans (hc.tendsto.comp hu).ale

theorem map_lower (haf : (ALE (l) ((fun _ => a)) (f))) {v : ℝ → ℝ}
    (hc : ContinuousAt v a) (hv : Monotone v) :
    (ALE (l) ((fun _ => v a)) ((fun x => v (f x)))) := by
  obtain ⟨u, hu, hlu⟩ := haf.exists_le_tendsto
  exact (hc.tendsto.comp hu).ge_ale.trans (of_forall fun x => hv (hlu x))
end ALE
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter
namespace PortAuxPortNeutralUnitary.Filter
open Filter
variable {α β X : Type*} [TopologicalSpace X]
  {l : Filter α} {m : Filter β} {f : α × β → X} {g : α → X} {x : X}

theorem Tendsto.curry_nhds (hg : Tendsto g l (𝓝 x))
    (hf : ∀ᶠ i in l, Tendsto (fun j => f (i,j)) m (𝓝 (g i))) :
    Tendsto f (l.curry m) (𝓝 x) :=
  fun _ hs => eventually_curry_iff.mpr
    ((hf.and (hg.eventually (eventually_eventually_nhds.mpr hs))).mono fun _ hi => hi.1 hi.2)

theorem Tendsto.of_curry_nhds [RegularSpace X] [m.NeBot]
    (h : Tendsto f (l.curry m) (𝓝 x))
    (hf : ∀ᶠ i in l, Tendsto (fun j => f (i,j)) m (𝓝 (g i))) :
    Tendsto g l (𝓝 x) := by
  intro s hs
  obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have : ∀ᶠ i in l, ∀ᶠ j in m, f (i,j) ∈ t :=
    eventually_curry_iff.mp (h.eventually ht)
  exact (hf.and this).mono fun _ hi => hts (htc.mem_of_tendsto hi.1 hi.2)
end PortAuxPortNeutralUnitary.Filter
end
end

-- C04.Join.FlagConeMetric.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Filter Topology MeasureTheory Set
variable {ι : Type*} {l : Filter ι}
section Integral
open intervalIntegral

private lemma estimate (f g : ℝ → ℝ) (hf : Antitone f) (hg : Antitone g) {a b : ℝ}
    (hab : a ≤ b) :
    ((∫ x in a..b, f x) - ∫ x in a..b, g x) ≤ (b - a) * (f a - g b) := by
  rw [← integral_sub (hf.intervalIntegrable) (hg.intervalIntegrable)]
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hab (hf.intervalIntegrable.sub hg.intervalIntegrable)
    intervalIntegrable_const (fun _ h => sub_le_sub (hf h.1) (hg h.2))

private lemma upper (f g : ι → ℝ → ℝ) (z : ℝ → ℝ)
    (hf : ∀ᶠ i in l, Antitone (f i)) (hg : ∀ᶠ i in l, Antitone (g i))
    (hfz : ∀ t, Tendsto (fun i => f i t) l (𝓝 (z t)))
    (hgz : ∀ t, Tendsto (fun i => g i t) l (𝓝 (z t)))
    {a b : ℝ} (hab : a ≤ b) :
    (ALE (l) ((fun i => ∫ x in a..b, f i x)) ((fun i => ∫ x in a..b, g i x))) := by
  have k (n : ℕ) : (ALE (l) ((fun i => (∫ x in a..b, f i x) - ∫ x in a..b, g i x)) ((fun _ => (1/2)^n * (b - a) * (z a - z b)))) := by
    induction n generalizing a b with
    | zero =>
      rw [pow_zero, one_mul]
      refine ALE.trans (ALE.of_eventually ?_) (((hfz a).sub (hgz b)).const_mul (b - a)).ale
      filter_upwards [hf, hg] with i hi gi
      exact estimate _ _ hi gi hab
    | succ n ih =>
      apply ((ih (show a ≤ (a+b)/2 by linarith)).add (ih (show (a+b)/2 ≤ b by linarith))).congr
      · filter_upwards [hf, hg] with i hi gi
        rw [sub_add_sub_comm, integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
          integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      · exact .of_forall fun _ => by ring
  have t : Tendsto (fun n : ℕ => (1/2)^n * (b - a) * (z a - z b)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const
        (b - a)).mul_const (z a - z b)
  exact (ALE.const_right_limit t (.of_forall k)).mono_sub' fun _ => by rw [sub_zero]

private lemma integral_limit_antitone {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ i in l, Antitone (f i)) (hg : Antitone g)
    (h : ∀ t, Tendsto (fun i => f i t) l (𝓝 (g t))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, g x)) :=
  ALE.tendsto
    (upper (fun _ => g) f g (.of_forall fun _ => hg) hf (fun _ => tendsto_const_nhds) h hab)
    (upper f (fun _ => g) g hf (.of_forall fun _ => hg) h (fun _ => tendsto_const_nhds) hab)

local instance {N : Type*} [RankLat N] [FTh N] : CutTheory (F N) := cutTheoryCone

private lemma layer {N : Type*} [RankLat N] [FTh N] {x : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) :
    len x = (∫ t in a..b, len (cut x t)) + total N * a := by
  rw [← rate_F, ← len_anchor, ← sub_eq_iff_eq_add, integral_of_le hab]
  rw [← gap_of_ge hx.1, ← integral_gap_cut,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp
    rw [cut_anchor, ite_eq_right ht.1.not_ge, gap_of_ge bot_le, len_bot, sub_zero]
  · intro t ht
    apply gap_of_le
    rcases le_or_gt t a with h|h
    · rw [cut_anchor, ite_eq_left h]; exact le_top
    · rw [hx.cut_bot (lt_of_not_ge (fun g => ht ⟨h,g⟩))]
      exact bot_le

private lemma area_formula {N : Type*} [RankLat N] [FTh N] {x y : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 = 2 * ∫ t in 0..(b - a), call x y t + call y x t := by
  let := FTh.theory N
  rw [integral_of_le (sub_nonneg.mpr hab), ← area_bt, area]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have h : b - a < t := lt_of_not_ge fun g => ht.2 ⟨ht.1,g⟩
  rw [call, call, gap_of_le (hy.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hx.shift _).1)),
    gap_of_le (hx.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hy.shift _).1)), add_zero]
end Integral
local instance {N : Type*} [RankLat N] [FTh N] : CutTheory (F N) := cutTheoryCone
variable [l.NeBot] {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M] (c : RankCone l L M r)
variable {x y : ∀ i, F (L i)}

lemma tendsto_len_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * len (x i)) l (𝓝 (len (c.limF x))) := by
  obtain ⟨a,b,hab,he,-⟩ := hx.common hx
  let g (t : ℝ) := len (c.lim (fun i => cut (x i) t))
  have e : (∫ t in a..b, len (cut (c.limF x) t)) = ∫ t in a..b, g t := by
    have h : ∀ᵐ t ∂volume, ContinuousAt (cut (c.limF x)) t :=
      ae_iff.mpr ((countable_cut _).measure_zero _)
    exact intervalIntegral.integral_congr_ae (h.mono fun _ ht _ => congrArg _ (c.cut_limF_eq hx ht))
  rw [layer hab (c.inCap_limF he), e]
  have ht : Tendsto (fun i => ∫ t in a..b, r i * len (cut (x i) t)) l (𝓝 (∫ t in a..b, g t)) :=
    integral_limit_antitone (f := fun i t => r i * len (cut (x i) t)) (g := g)
      (c.nonneg.mono fun _ hi _ _ h => mul_le_mul_of_nonneg_left (len_mono (antitone_cut _ h)) hi)
      (fun _ _ h => len_mono (c.monotone fun _ => antitone_cut _ h))
      (fun _ => c.tendsto_len _) hab
  apply (ht.add (c.tendsto_total.mul_const a)).congr'
  filter_upwards [he] with i hi
  rw [intervalIntegral.integral_const_mul, layer hab hi, mul_add, mul_assoc]

lemma tendsto_gap_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 (gap (c.limF x) (c.limF y))) := by
  simp_rw [gap_eq, mul_sub]
  rw [← c.limF_inf hx hy]
  exact (c.tendsto_len_limF hx).sub (c.tendsto_len_limF (hx.inf hy))

lemma tendsto_call_limF (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => r i * call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simp_rw [call]
  rw [← c.limF_shift hx]
  exact c.tendsto_gap_limF hy (hx.shift _)

lemma tendsto_d1_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 (d1 (c.limF x) (c.limF y))) := by
  simp_rw [d1, mul_add]
  exact (c.tendsto_gap_limF hx hy).add (c.tendsto_gap_limF hy hx)

lemma tendsto_dist_sq_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * dist (x i) (y i)^2) l (𝓝 (dist (c.limF x) (c.limF y)^2)) := by
  obtain ⟨a,b,hab,h,g⟩ := hx.common hy
  have ht := integral_limit_antitone
    (f := fun i t => r i * (call (x i) (y i) t + call (y i) (x i) t))
    (g := fun t => call (c.limF x) (c.limF y) t + call (c.limF y) (c.limF x) t)
    (c.nonneg.mono fun _ hi => ((antitone_call ..).add (antitone_call ..)).const_mul hi)
    ((antitone_call ..).add (antitone_call ..))
    (fun t => ((c.tendsto_call_limF hx hy t).add (c.tendsto_call_limF hy hx t)).congr fun _ =>
      (mul_add ..).symm)
    (sub_nonneg.mpr hab)
  rw [area_formula hab (c.inCap_limF h) (c.inCap_limF g)]
  apply (ht.const_mul 2).congr'
  filter_upwards [h,g] with i hi gi
  rw [intervalIntegral.integral_const_mul, area_formula hab hi gi, mul_left_comm]

lemma tendsto_size_sq_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_sq_limF hx uniform_zero

lemma tendsto_dist_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => Real.sqrt (r i) * dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq dist_nonneg]
    using (c.tendsto_dist_sq_limF hx hy).sqrt

lemma tendsto_size_limF (hx : Uniform l x) :
    Tendsto (fun i => Real.sqrt (r i) * size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_limF hx uniform_zero

lemma tendsto_pair_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simp_rw [pair]
  refine ((((c.tendsto_size_sq_limF hx).add (c.tendsto_size_sq_limF hy)).sub
    (c.tendsto_dist_sq_limF hx hy)).div_const 2).congr fun i => ?_
  ring
open scoped unitInterval

omit [l.NeBot] in
lemma Uniform.chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    Uniform l (fun i => chord (x i) (y i) t) := by
  simp_rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

lemma limF_chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    c.limF (fun i => chord (x i) (y i) t) = chord (c.limF x) (c.limF y) t := by
  apply eq_chord
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hx)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_left, mul_left_comm]
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hy)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_right, mul_left_comm]

lemma limF_cadd (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => cadd (x i) (y i)) = cadd (c.limF x) (c.limF y) := by
  simp_rw [cadd_eq]
  rw [c.limF_dil (hx.chord hy _), c.limF_chord hx hy]

lemma limF_le_iff (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x ≤ c.limF y ↔ Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ c.tendsto_gap_limF hx hy, tendsto_nhds_unique (c.tendsto_gap_limF hx hy)⟩

lemma limF_eq_iff (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x = c.limF y ↔ Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun h => h ▸ c.tendsto_d1_limF hx hy, tendsto_nhds_unique (c.tendsto_d1_limF hx hy)⟩
section Unit
variable (c : RankCone l L M)

lemma tendsto_len_limF' (hx : Uniform l x) :
    Tendsto (fun i => len (x i)) l (𝓝 (len (c.limF x))) := by
  simpa only [one_mul] using c.tendsto_len_limF hx

lemma tendsto_gap_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => gap (x i) (y i)) l (𝓝 (gap (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_gap_limF hx hy

lemma tendsto_call_limF' (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simpa only [one_mul] using c.tendsto_call_limF hx hy t

lemma tendsto_d1_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => d1 (x i) (y i)) l (𝓝 (d1 (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_d1_limF hx hy

lemma tendsto_dist_sq_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => dist (x i) (y i)^2) l (𝓝 (dist (c.limF x) (c.limF y)^2)) := by
  simpa only [one_mul] using c.tendsto_dist_sq_limF hx hy

lemma tendsto_size_sq_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [one_mul] using c.tendsto_size_sq_limF hx

lemma tendsto_dist_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_dist_limF hx hy

lemma tendsto_size_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_size_limF hx

lemma tendsto_pair_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_pair_limF hx hy

lemma limF_le_iff' (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x ≤ c.limF y ↔ Tendsto (fun i => gap (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.limF_le_iff hx hy

lemma limF_eq_iff' (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x = c.limF y ↔ Tendsto (fun i => d1 (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.limF_eq_iff hx hy
end Unit
section Lifting
variable {a b : ℝ}

private abbrev Cap (a b : ℝ) (x : ∀ i, F (L i)) : Prop := ∀ i, InCap a b (x i)

omit [l.NeBot] in
private lemma unif (h : Cap a b x) : Uniform l x :=
  ⟨a,b,.of_forall h⟩

private lemma interpolate (x y : ℕ → ∀ i, F (L i))
    (hx : ∀ n, Cap a b (x n)) (hy : ∀ n, Cap a b (y n))
    (h : ∀ n m, c.limF (x n) ≤ c.limF (y m)) :
    ∃ z, Cap a b z ∧ (∀ n, c.limF (x n) ≤ c.limF z) ∧ (∀ m, c.limF z ≤ c.limF (y m)) := by
  have lo (n k : ℕ) : ∃ f, Cap a b f ∧ c.limF f = c.limF (x n) ∧
      f ≤ x n ∧ ∀ m < k, f ≤ y m := by
    induction k with
    | zero => exact ⟨_,hx n,rfl,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨f,u,e,t,w⟩ := ih
      refine ⟨f ⊓ y k, fun i => (u i).inf (hy k i), ?_, inf_le_left.trans t, ?_⟩
      · exact (c.limF_inf (unif u) (unif (hy k))).trans (by rw [e, inf_eq_left.mpr (h ..)])
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with g|rfl
        · exact inf_le_left.trans (w m g)
        · exact inf_le_right
  choose f u e t w using fun n => lo n n
  have hi (m k : ℕ) : ∃ g, Cap a b g ∧ c.limF g = c.limF (y m) ∧
      ∀ n, n < k ∨ m < n → f n ≤ g := by
    induction k with
    | zero => exact ⟨_,hy m,rfl,fun n hn => w n m (by omega)⟩
    | succ k ih =>
      obtain ⟨g,v,d,p⟩ := ih
      refine ⟨x k ⊔ g, fun i => (hx k i).sup (v i), ?_, ?_⟩
      · exact (c.limF_sup (unif (hx k)) (unif v)).trans (by rw [d, sup_eq_right.mpr (h ..)])
      · intro n hn
        rcases eq_or_ne n k with rfl|g
        · exact (t _).trans le_sup_left
        · exact (p n (by omega)).trans le_sup_right
  let := fun i => WBT.cond (F (L i))
  let z i := ⨆ n, f n i
  have hle n i : f n i ≤ z i := le_ciSup (f := fun n => f n i)
    ⟨anchor b, forall_mem_range.mpr fun n => (u n i).2⟩ n
  have hz : Cap a b z := fun i => ⟨(u 0 i).1.trans (hle ..), ciSup_le fun n => (u n i).2⟩
  refine ⟨z,hz,fun n => (e n).ge.trans
    (c.limF_mono (unif (u n)) (unif hz) (.of_forall (hle n))), fun m => ?_⟩
  obtain ⟨g,v,d,p⟩ := hi m (m+1)
  rw [← d]
  exact c.limF_mono (unif hz) (unif v) (.of_forall fun i => ciSup_le fun n => p n (by omega) i)

private def step {N : Type*} [RankLat N] [FTh N] (a b : ℝ) (u : N) : F N :=
  shift (dil (b-a) (indic u)) a

private lemma cut_step {N : Type*} [RankLat N] [FTh N] (u : N) (t : ℝ) :
    cut (step a b u) t = if t ≤ a then ⊤ else if t ≤ b then u else ⊥ := by
  rw [step, cut_shift, cut_dil_ind]
  simp only [sub_nonpos, sub_le_sub_iff_right]

omit [l.NeBot] in
private lemma step_cap (hab : a ≤ b) (u : ∀ i, L i) :
    Cap a b (fun i => step a b (u i)) := fun _ =>
  ⟨anchor_le_iff.mpr (by rw [cut_step, ite_eq_left le_rfl]), le_anchor_iff.mpr fun _ h => by
    rw [cut_step, ite_eq_right (hab.trans_lt h).not_ge, ite_eq_right h.not_ge]⟩

private lemma limF_step (u : ∀ i, L i) (a b : ℝ) :
    c.limF (fun i => step a b (u i)) = step a b (c.lim u) := by
  unfold step
  rw [c.limF_shift ((uniform_indic u).dil _), c.limF_dil (uniform_indic u), c.limF_indic]

lemma exists_limF (surj : Function.Surjective c.lim) (hab : a ≤ b)
    {z : F M} (hz : InCap a b z) :
    ∃ x, (∀ i, InCap a b (x i)) ∧ c.limF x = z := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  let r n := max a (min (f n : ℝ) b)
  have l n : a ≤ r n := le_max_left ..
  have g n : r n ≤ b := max_le hab (min_le_right ..)
  choose u hu using fun n => surj (cut z (r n))
  let x n i := step a (r n) (u n i)
  let y n i := step (r n) b (u n i)
  have lo n : c.limF (x n) ≤ z := by
    rw [limF_step, hu]
    apply le_iff_cut.mpr
    intro t
    rw [cut_step]
    split
    · exact (hz.cut_top (by assumption)).ge
    · split
      · exact antitone_cut z (by assumption)
      · exact bot_le
  have hi n : z ≤ c.limF (y n) := by
    rw [limF_step, hu]
    apply le_iff_cut.mpr
    intro t
    rw [cut_step]
    split
    · exact le_top
    · split
      · exact antitone_cut z (le_of_not_ge (by assumption))
      · exact (hz.cut_bot (lt_of_not_ge (by assumption))).le
  obtain ⟨w,p,hx,hy⟩ := c.interpolate (a := a) (b := b) x y
    (fun n i => (step_cap (l n) _ i).mono le_rfl (g n))
    (fun n i => (step_cap (g n) _ i).mono (l n) le_rfl) (fun n m => (lo n).trans (hi m))
  refine ⟨w,p, cut_ext fun t => ?_⟩
  have hw := c.inCap_limF (.of_forall p)
  rcases le_or_gt t a with h|ha
  · rw [hw.cut_top h, hz.cut_top h]
  rcases lt_or_ge b t with h|hb
  · rw [hw.cut_bot h, hz.cut_bot h]
  have dense s (hs : s < t) : ∃ n, max s a < r n ∧ r n < t := by
    obtain ⟨q, h, ht⟩ := exists_rat_btwn (max_lt hs ha)
    obtain ⟨n,rfl⟩ := hf q
    have e : r n = f n := by
      dsimp [r]
      rw [min_eq_left (ht.le.trans hb), max_eq_right (max_lt_iff.mp h).2.le]
    exact ⟨n, e.symm ▸ h, e.symm ▸ ht⟩
  apply le_antisymm
  · apply ge_of_tendsto ((cut_left z t).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨n,e,d⟩ := dense _ hs
    refine (cut_mono (hy n) _).trans ?_
    rw [limF_step, hu, cut_step, ite_eq_right d.not_ge, ite_eq_left hb]
    exact antitone_cut z (max_lt_iff.mp e).1.le
  · apply ge_of_tendsto ((cut_left (c.limF w) t).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨n,e,d⟩ := dense _ hs
    refine le_trans ?_ ((cut_mono (hx n) (r n)).trans (antitone_cut _ (max_lt_iff.mp e).1.le))
    rw [limF_step, hu, cut_step, ite_eq_right (max_lt_iff.mp e).2.not_ge, ite_eq_left le_rfl]
    exact antitone_cut z d.le
end Lifting
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankCone
end
end
end

-- C03.Limit.TiltProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology Conjectures.Bsd.SeedC03.ShaFiniteness
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Metric] {V : Coh} [V.Metric]
variable {L : Ultra U W V} (l m : L.g.UPLink)

structure FlagPass (xs : ∀ i, (l.src i).Flag) (x : l.tgt.Flag) : Prop where
  unif : RankCone.Uniform U xs
  eq : l.rankCone.limF xs = x
namespace FlagPass
variable {l m}
variable {xs : ∀ i, (l.src i).Flag} {x : l.tgt.Flag}
variable {ys : ∀ i, (m.src i).Flag} {y : m.tgt.Flag}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem exists_pass (l : L.g.UPLink) {x : l.tgt.Flag} (hx : Capped x) :
    ∃ xs, FlagPass l xs x := by
  obtain ⟨a, b, u, v⟩ := hx
  obtain ⟨xs, h, e⟩ := l.rankCone.exists_limF l.rankCone_surjective
    (le_max_left a b) (z := x) ⟨u, v.trans (anchor_mono (le_max_right ..))⟩
  exact ⟨xs, ⟨_, _, .of_forall h⟩, e⟩

theorem via
    {fs : ∀ i, (W i).G.Cut → (W i).G.Cut} {f : V.G.Cut → V.G.Cut}
    {Fs : ∀ i, (l.src i).Flag → (m.src i).Flag} {F : l.tgt.Flag → m.tgt.Flag}
    {rs : ι → ℝ} {r : ℝ}
    (h : FlagPass l xs x)
    (vs : ∀ i, Via (rs i) (fs i) (Fs i)) (v : Via r f F)
    (hf : ∀ {xs x}, l.Cut xs x → m.Cut (fun i => fs i (xs i)) (f x)) :
    FlagPass m (fun i => Fs i (xs i)) (F x) := by
  let ll (t) := l.rankCone.lim (fun i => cut (xs i) t)
  let ml (t) := m.rankCone.lim (fun i => cut (Fs i (xs i)) t)
  have eq (t) : (ml t).val = f (ll t).val :=
    (m.cut_rankCone _).unique ((hf (l.cut_rankCone _)).congr
      (.of_forall fun i => ((vs i).cut (xs i) t).symm))
  obtain ⟨a, b, u⟩ := h.unif
  have unif : RankCone.Uniform U (fun i => Fs i (xs i)) :=
    ⟨a, b, u.mono fun i => (vs i).inCap⟩
  refine ⟨unif, m.rankCone.limF_eq unif (fun t => ?_) (fun s t st => ?_)⟩
  · change (ml t).val ≤ (F x).atCut t
    rw [eq, v.cut, ← h.eq]
    exact v.mono_f (l.rankCone.le_cut_limF h.unif t) (cut (l.rankCone.limF xs) t).2
  · change (F x).atCut t ≤ (ml s).val
    rw [eq, v.cut, ← h.eq]
    exact v.mono_f (l.rankCone.cut_limF_le h.unif st) (ll s).2

theorem cadd {ys : ∀ i, (l.src i).Flag} {y : l.tgt.Flag}
    (h : FlagPass l xs x) (k : FlagPass l ys y) :
    FlagPass l (fun i => cadd (xs i) (ys i)) (cadd x y) :=
  ⟨h.unif.cadd k.unif, (l.rankCone.limF_cadd h.unif k.unif).trans (by rw [h.eq, k.eq])⟩

theorem tensor (h : FlagPass l xs x) (k : FlagPass m ys y) :
    FlagPass (l*m) (fun i => (l.src i).tensorFlag (m.src i) (xs i) (ys i))
      (l.tgt.tensorFlag m.tgt x y) :=
  cadd (h.via (fun _ => (Ob.via_lFlag ..).toVia) (Ob.via_lFlag ..).toVia
    (fun t => t.mul (.full m)))
    (k.via (fun _ => (Ob.via_rFlag ..).toVia) (Ob.via_rFlag ..).toVia
      (fun t => (Map.UPLink.Cut.full l).mul t))

theorem size_lim (h : FlagPass l xs x) :
    Tendsto (fun i => size (xs i)) U (𝓝 (size x)) := by
  rw [← h.eq]
  exact l.rankCone.tendsto_size_limF' h.unif

theorem tendstoPair {ys : ∀ i, (l.src i).Flag} {y : l.tgt.Flag}
    (h : FlagPass l xs x) (k : FlagPass l ys y) :
    Tendsto (fun i => pair (xs i) (ys i)) U (𝓝 (pair x y)) := by
  rw [← h.eq, ← k.eq]
  exact l.rankCone.tendsto_pair_limF' h.unif k.unif

theorem indic {cs c} (h : l.Cut cs c) :
    FlagPass l (fun i => indic ((l.src i).full.bound (cs i))) (indic (l.tgt.full.bound c)) := by
  refine ⟨RankCone.uniform_indic _, (l.rankCone.limF_indic _).trans ?_⟩
  exact congrArg _ (Subtype.ext ((l.cut_rankCone _).unique (h.inf (.full l))))
end FlagPass
namespace BLink
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem tendsto_tilt (a : L.BLink) {κ : Type*} [Fintype κ]
    {xs : ∀ i, κ → (a.g.src i).Flag} {x : κ → a.g.tgt.Flag}
    (h : ∀ j, FlagPass a.g (fun i => xs i j) (x j)) :
    Tendsto (fun i => (((W i).D (a.src i)).tilt (xs i)).slope) U
      (𝓝 (((V.D a.tgt).tilt x).slope)) := by
  refine (a.fullRelax.plus_full
    (f := fun i X => ∑ j, pair (xs i j) (indic ((a.g.src i).full.bound X)))
    (F := fun X => ∑ j, pair (x j) (indic (a.g.tgt.full.bound X)))
    ?_ ?_ ?_ ?_).tendsto_slope
  · have p : Tendsto (fun i => ∑ j, size (xs i j) * √(a.g.src i).rk) U
        (𝓝 (∑ j, size (x j) * √a.g.tgt.rk)) :=
      tendsto_finsetSum _ fun j _ => (h j).size_lim.mul a.g.rk.sqrt
    refine ⟨_, (p.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi _ _ =>
      le_trans (Finset.sum_le_sum fun j _ => ?_) hi.le⟩
    exact (pair_le ..).trans
      (mul_le_mul_of_nonneg_left (size_indic_le _) (size_nonneg _))
  · exact fun e => tendsto_finsetSum _ fun j _ => (h j).tendstoPair (.indic e)
  · filter_upwards [a.bundle_src, a.eta_src] with i b e
    rw [e]
    exact (b.fullOn' e).tilt (xs i)
  · rw [a.eta_tgt]
    exact (a.bundle_tgt.fullOn' a.eta_tgt).tilt x
end BLink

theorem tiltCompat [∀ i, (W i).TiltCompat] [V.Strict] (L : Ultra U W V) :
    V.TiltCompat := by
  apply TiltCompat.of_simple
  intro A B hA hB n
  obtain ⟨a, rfl⟩ := L.surj_tgt hA
  obtain ⟨b, rfl⟩ := L.surj_tgt hB
  rw [a.eta_tgt, b.eta_tgt]
  intro x y hx hy
  choose xs px using fun j => FlagPass.exists_pass a.g (hx j).capped
  choose ys py using fun j => FlagPass.exists_pass b.g (hy j).capped
  refine tendsto_nhds_unique
    (((a*b).tendsto_tilt (fun j => (px j).tensor (py j))).congr' ?_)
    ((a.tendsto_tilt px).mul (b.tendsto_tilt py))
  filter_upwards [a.bundle_src, b.bundle_src, a.eta_src, b.eta_src] with i u v e f
  exact TiltCompat.mul' u v e f _ _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- C03.Limit.Assembly.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh}

abbrev Ultra.core (L : Ultra U W V) [V.Strict] [V.Metric] [V.G.FreeShape] : V.Core where
  free := inferInstance
  toTiltCompat := L.tiltCompat
namespace Limit
variable [FreeUl U] [V.Core]
variable (hFraction : Ultra.FractionTheory.{u})
variable (hCut : Ultra.CutTheory.{u})
variable (hArrow : Ultra.ArrowTheory.{u})
variable (hPlace : Ultra.PlaceTheory.{u})
variable (hForm : Ultra.FormTheory.{u})
include hFraction hCut hArrow hPlace hForm

theorem complete (L : Ultra U W V) : Complete L := by
  have := L.bundleLaws
  have := hFraction L
  have := hCut L
  have := hArrow L
  have := hPlace L
  have := hForm L
  exact { formComplete := this, torComplete := V.torComplete }

omit [UPTheory] in
theorem theory [Envelope.Available] [FreeReplacement] [ChartTheory] :
    Theory.{u} where
  complete := complete hFraction hCut hArrow hPlace hForm
  exists_over U _ W _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ := by
    obtain ⟨O, _, _, P, h⟩ := Ultra.passesOver g
    exact ⟨O, Ultra.core {g := g, Pass := P, passLaw := h}, P, h⟩
  exists_limit U _ W _ := by
    obtain ⟨V, _, _, _, ⟨L⟩⟩ := Ultra.exists_ultra U W
    have := L.core
    exact ⟨V, this, ⟨{complete hFraction hCut hArrow hPlace hForm L with toUltra := L}⟩⟩
end Limit
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
