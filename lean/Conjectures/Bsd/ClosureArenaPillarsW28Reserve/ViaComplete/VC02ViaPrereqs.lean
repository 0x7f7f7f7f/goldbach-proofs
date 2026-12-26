import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC01WcPortal
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B19Final
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS02W7bViaComplete
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore

section V04bWcPortal

/-!
Milestone 1 (BlockViaComplete): Bundle/Portal.{Maps,Modify,Kit,Create} (WCPortal.create).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/Portal/Maps.lean` -/

/-!
# Transfer of arrows through relaxation
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable [R.Sound] [∀ i, (W i).Sound]
variable {p : P.Pass A a c h} {q : P.Pass B b d k}
variable {f : A.obj.Arrow B.obj}


omit [R.Sound] in
private theorem pass_grade (p : P.Pass A a c h) (q : P.Pass B b d k)
    {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (hf : ∀ᶠ i in s.filter, (A i).Fee (B i) (f i) (g i)) (u w) :
    a.deg u + b.deg w ≤
      a.deg (u ⊓ (c.map d f).comap w) + b.deg ((c.map d f).map u ⊔ w) + ↑v := by
  refine le_trans ?_ (BundleFam.relax_grade c d p.fits q.fits p.relax q.relax
    f _ rfl (a := 0) u w ?_)
  · simp
  · exact fun _ _ _ _ => ⟨_, _, s.reads_zero, hg, hf.mono fun i hi => by
      rw [WithBot.coe_zero, add_zero]
      exact hi.grade _ _⟩

theorem Pair.fee (r : p.Pair q)
    {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (hf : ∀ᶠ i in s.filter, (A i).Fee (B i) (f i) (g i)) :
    a.Fee b (c.map d f) v := by
  have e := pass_grade p (show P.Pass (A.prod B) (a.prod b) _ _ from r)
    (f := fun i => (A i).obj.id.prod (f i)) hg (hf.mono fun i hi => by
      have hh := Bundle.Fee.prod ((A i).integral_id) hi
      rw [zero_add] at hh
      exact hh) ⊤ ⊥
  have hmp : (c.map (c.prod d) fun i => (A i).obj.id.prod (f i)) =
      (c.map c fun i => (A i).obj.id).prod (c.map d f) :=
    c.map_prod c d (fun i => (A i).obj.id) f
  have hmid : (c.map c fun i => (A i).obj.id) = a.obj.id := c.map_id
  have heq : (c.map (c.prod d) fun i => (A i).obj.id.prod (f i)) = a.obj.id.prod (c.map d f) :=
    hmp.trans (congrArg (fun u => u.prod (c.map d f)) hmid)
  let g0 : Obj.Hom a.obj (a.obj.prod b.obj) := a.obj.id.prod (c.map d f)
  have h1 : (c.map (c.prod d) fun i => (A i).obj.id.prod (f i)).comap ⊥ = g0.comap ⊥ :=
    congrArg (fun g : Obj.Hom a.obj (a.obj.prod b.obj) => g.comap ⊥) heq
  have h2 : (c.map (c.prod d) fun i => (A i).obj.id.prod (f i)).map ⊤ = g0.map ⊤ :=
    congrArg (fun g : Obj.Hom a.obj (a.obj.prod b.obj) => g.map ⊤) heq
  have e : a.deg ⊤ + (a.prod b).deg ⊥ ≤
      a.deg (⊤ ⊓ g0.comap ⊥) + (a.prod b).deg (g0.map ⊤ ⊔ ⊥) + ↑v :=
    le_trans e (le_of_eq (congrArg (· + (↑v : WithBot ℝ))
      (congrArg₂ (· + ·)
        (congrArg (fun u => a.deg (⊤ ⊓ u)) h1)
        (congrArg (fun u => (a.prod b).deg (u ⊔ ⊥)) h2))))
  have e : a.deg ⊤ + (a.prod b).deg ⊥ ≤
      a.deg g0.ker + (a.prod b).deg g0.range + ↑v := by
    refine e.trans_eq ?_
    have hti : (⊤ : a.obj.Cut) ⊓ g0.comap ⊥ = g0.comap ⊥ := top_inf_eq _
    have hsb : (g0.map ⊤ : (a.prod b).obj.Cut) ⊔ ⊥ = g0.map ⊤ := sup_bot_eq _
    exact congrArg (· + (↑v : WithBot ℝ))
      (congrArg₂ (· + ·) (congrArg a.deg hti) (congrArg (a.prod b).deg hsb))
  have inj : Function.Injective g0 := fun _ _ h => congrArg Prod.fst h
  have hker : g0.ker = ⊥ := Obj.Hom.ker_eq_bot.mpr inj
  have eq : g0.range = (c.map d f).graph := by
    apply Cut.ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, rfl⟩ := Obj.Hom.mem_range.mp hp
      exact Obj.Hom.graph_mem (c.map d f) x
    · intro hp
      have hpx : (c.map d f) p.1 = p.2 := Obj.Hom.mem_graph.mp hp
      refine Obj.Hom.mem_range.mpr ⟨p.1, ?_⟩
      exact Prod.ext rfl hpx
  have e2 : a.deg ⊤ + (a.prod b).deg ⊥ ≤
      a.deg ⊥ + (a.prod b).deg (c.map d f).graph + ↑v :=
    le_trans e (le_of_eq (congrArg (· + (↑v : WithBot ℝ))
      (congrArg₂ (· + ·) (congrArg a.deg hker) (congrArg (a.prod b).deg eq))))
  rw [(a.prod b).deg_bot, a.deg_bot, add_zero, zero_add] at e2
  exact e2

theorem Pair.integral (r : p.Pair q)
    (hf : ∀ᶠ i in s.filter, (A i).Integral (B i) (f i)) :
    a.Integral b (c.map d f) :=
  r.fee s.reads_zero hf

omit [∀ i, (W i).Sound] in
theorem Pair.sync (r : p.Pair q) {v : V}
    {g : (A.loc v).Arrow (B.loc v)} {g'}
    (hg : (h v).Maps (k v) g g')
    (hf : ∀ᶠ i in s.filter, (A i).Sync (B i) (f i) v (g i)) :
    a.Sync b (c.map d f) v g' := by
  apply Bundle.sync_of_ge
  have htr : ((h v).prod (k v)).sub (fun i => ((A i).prod (B i)).red v (f i).graph) =
      (a.prod b).red v ((c.prod d).cut fun i => (f i).graph) := r.track v (fun i => (f i).graph)
  rw [← c.cut_graph d, ← htr]
  have he := ((h v).maps_id.prod hg).carries
    (U := fun _ => ⊤)
    (V := fun i => ((A i).prod (B i)).red v (f i).graph)
    (hf.mono fun _ hi x _ => (hi x _).mpr rfl)
  rw [StagePortal.Swing.TLink.sub_top] at he
  rintro ⟨x,y⟩ hxy
  have : g' x = y := (Tower.Hom.mem_graph _).mp hxy
  subst y
  exact he (x := x) trivial

end PortalFrame.Pass


/-! ## Ported from `Bundle/Portal/Modify.lean` -/

/-!
# Compatibility of degree relaxation with modifications

Finitely many places, using matched lattices in the tower links (so the
changes are on bounded windows). Degree changes on any lift tend, in
the score sense, to the exact degree change downstairs. Thus the
certificate of relaxation persists, including with unchanged bias.
-/




open Stage WC
open Tower

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

abbrev BundleFam.modify (A : BundleFam W) (L : ∀ i, (A i).Bases)
    (hf : ∀ i, ∀ᶠ v in cofinite, L i v = (A i).base v) : BundleFam W :=
  fun i => (A i).modify (L i) (hf i)


namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable {p : P.Pass A a c h} {q : P.Pass B b d k}

/-- Data for modification. -/
structure Alter (p : P.Pass A a c h) where
  upper : ∀ i, (A i).Bases
  lower : a.Bases
  join (v) : (h v).Join (fun i => upper i v) (lower v)
  fin : ∀ᶠ v in cofinite, ∀ i, upper i v = (A i).base v

namespace Alter
variable (z : p.Alter)

theorem upper_fin (i) : ∀ᶠ v in cofinite, z.upper i v = (A i).base v :=
  z.fin.mono fun _ hv => hv i

theorem lower_fin : ∀ᶠ v in cofinite, z.lower v = a.base v :=
  z.fin.mono fun v hv => (z.join v).eq (p.join v) (.of_forall hv)

abbrev Upper := A.modify z.upper z.upper_fin
abbrev Lower := a.modify z.lower z.lower_fin

def prod (y : q.Alter) (r : p.Pair q) : r.Alter where
  upper i v := (z.upper i v).prod (y.upper i v)
  lower v := (z.lower v).prod (y.lower v)
  join v := (z.join v).prod (y.join v)
  fin := (z.fin.and y.fin).mono fun _ hv i => congrArg₂ Lat.prod (hv.1 i) (hv.2 i)

private def support : Finset V := (mem_cofinite.mp z.fin).toFinset

private theorem off {v} (hv : v ∉ z.support) : ∀ i, z.upper i v = (A i).base v :=
  not_not.mp fun hn => hv ((mem_cofinite.mp z.fin).mem_toFinset.mpr hn)

private def delta (i) (X : (A i).obj.Cut) :=
  ∑ v ∈ z.support, wt v * ((A i).red v X).idx (z.upper i v) ((A i).base v)

private def loss (i) :=
  ∑ v ∈ z.support, wt v * gap (z.upper i v) ((A i).base v)

private theorem delta_le (i X) : z.delta i X ≤ z.loss i :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Sub.idx_le_gap ..) (R.pos v).le

private theorem loss_bound : s.Bound z.loss := by
  apply ScoreScale.Bound.sum
  intro v _
  exact (((z.join v).reads_gap (p.join v)).bound.congr fun i =>
    by rw [(W i).unit, one_mul]).const_mul (wt v)

private def change (X : a.obj.Cut) :=
  ∑ v ∈ z.support, wt v * (a.red v X).idx (z.lower v) (a.base v)

private theorem reads (X : A.obj.Cuts) :
    s.Reads (fun i => z.delta i (X i)) (z.change (c.cut X)) := by
  apply ScoreScale.Reads.sum
  intro v _
  have hr := (z.join v).reads_sub_idx (p.join v) (fun i => (A i).red v (X i))
  rw [p.track, R.unit, one_mul] at hr
  exact (hr.congr fun i => by rw [(W i).unit, one_mul]).const_mul (wt v)

private theorem lower_deg (X) :
    z.Lower.deg X = a.deg X + ↑(z.change X) :=
  a.deg_modify_sum_vc01 z.lower z.lower_fin z.support
    (fun v hv => (z.join v).eq (p.join v) (.of_forall (z.off hv))) X

private theorem upper_deg (i X) :
    (z.Upper i).deg X = (A i).deg X + ↑(z.delta i X) :=
  (A i).deg_modify_sum_vc01 (z.upper i) (z.upper_fin i) z.support (fun _ hv => z.off hv i) X

variable [∀ i, (W i).Sound]

theorem fits : s.FitsBundle z.Upper where
  vol := p.fits.vol
  mass := (p.fits.mass.add (z.reads (fun _ => ⊤)).bound).congr fun i => by
    have e := (z.upper_deg i ⊤).symm
    have h1 : (A i).deg ⊤ = ↑(A i).mass := (A i).deg_top
    have h2 : (z.Upper i).deg ⊤ = ↑(z.Upper i).mass := (z.Upper i).deg_top
    have e' : (↑(A i).mass : WithBot ℝ) + ↑(z.delta i ⊤) = ↑(z.Upper i).mass := by
      calc (↑(A i).mass : WithBot ℝ) + ↑(z.delta i ⊤)
          = (A i).deg ⊤ + ↑(z.delta i ⊤) := congrArg (· + ↑(z.delta i ⊤)) h1.symm
        _ = (z.Upper i).deg ⊤ := e
        _ = ↑(z.Upper i).mass := h2
    rw [← WithBot.coe_add] at e'
    exact WithBot.coe_eq_coe.mp e'
  upper := by
    obtain ⟨g,hg,hu⟩ := p.fits.upper
    refine ⟨_,hg.add z.loss_bound,hu.mono fun i hi X => ?_⟩
    rw [z.upper_deg, WithBot.coe_add]
    exact add_le_add (hi X) (WithBot.coe_le_coe.mpr (z.delta_le i X))

omit [∀ i, (W i).Sound] in
theorem recover :
    Relax (z.Upper.Cap c) z.Lower.deg p.bias := by
  constructor
  · rintro _ t ⟨X,rfl,h⟩
    have cap : A.Cap c (c.cut X) (t - z.change (c.cut X)) := by
      refine ⟨X,rfl,BundleFam.scores_of_deg (h.2.sub (z.reads X)) ?_⟩
      filter_upwards [h.1] with i hi
      rw [sub_eq_add_neg, WithBot.coe_add, ← hi.price, z.upper_deg, add_assoc,
        ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]
    have hld : z.Lower.deg (c.cut X) = a.deg (c.cut X) + ↑(z.change (c.cut X)) :=
      z.lower_deg (c.cut X)
    refine le_trans ?_ (hld.symm ▸ add_le_add (p.relax.lower cap) le_rfl)
    rw [← WithBot.coe_add]; exact WithBot.coe_le_coe.mpr (by linarith)
  · intro y t e
    have hld : z.Lower.deg y = a.deg y + ↑(z.change y) :=
      z.lower_deg y
    have e1 : a.deg y + ↑(z.change y) = ↑t := hld.symm.trans e
    have e' : a.deg y = ↑(t - z.change y) := by
      calc a.deg y = a.deg y + 0 := (add_zero _).symm
        _ = a.deg y + ↑(z.change y + -z.change y) := by simp
        _ = a.deg y + (↑(z.change y) + ↑(-z.change y)) := by rw [WithBot.coe_add]
        _ = (a.deg y + ↑(z.change y)) + ↑(-z.change y) := (add_assoc _ _ _).symm
        _ = ↑t + ↑(-z.change y) := by rw [e1]
        _ = ↑(t - z.change y) := by rw [← WithBot.coe_add, sub_eq_add_neg]
    obtain ⟨X,rfl,h⟩ := p.relax.attain e'
    refine ⟨X,rfl,?_⟩
    rw [show t+p.bias = t-z.change (c.cut X)+p.bias+z.change (c.cut X) by ring]
    refine BundleFam.scores_of_deg (h.2.add (z.reads X)) ?_
    filter_upwards [h.1] with i hi
    exact (z.upper_deg i (X i)).trans (by rw [WithBot.coe_add, hi.price])

end Alter

variable [∀ i, (W i).Sound]

def modify (p : P.Pass A a c h) (z : p.Alter) : P.Pass z.Upper z.Lower c h where
  fits := z.fits
  join := z.join
  track := p.track
  bias := p.bias
  relax := z.recover

def Pair.modify (r : p.Pair q) (x : p.Alter) (y : q.Alter) :
    (p.modify x).Pair (q.modify y) :=
  Pass.modify r (x.prod y r)

end PortalFrame.Pass


/-! ## Ported from `Bundle/Portal/Kit.lean` -/

/-!
# The generating kit for the horizontal limit

On each label we maximize degree over lifts, and normalize on the zero cut.
Two-cut rebate for the designated arrows transfers by cancellation
(`BundleFam.relax_grade`) and by reading defects on windows.
-/




open Stage WC
open StagePortal Tower

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

variable {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}

namespace PortalFrame

variable {P : PortalFrame s W C M}

/-- Generating label. -/
structure Ticket (P : PortalFrame s W C M) (F : Contour C M) where
  A : BundleFam W
  c : P.cold.Link A.obj F.obj
  h : ∀ v, (P.swing v).TLink (A.loc v) (F.loc v)
  ready : P.Ready A F c h

namespace Ticket

variable {F G : Contour C M} (l : P.Ticket F) (m : P.Ticket G)

def Arrow (f : Stage.Obj.Hom (F.obj) (G.obj)) (g : ∀ v, Tower.Hom (F.loc v) (G.loc v)) : Prop :=
  ∃ a : l.A.obj.Arrow m.A.obj, ∃ b : ∀ v, (l.A.loc v).Arrow (m.A.loc v),
    l.c.map m.c a = f ∧
    (∀ v, (l.h v).Maps (m.h v) (b v) (g v)) ∧
    (∀ i, (l.A i).Integral (m.A i) (a i)) ∧
    (∀ i v, (l.A i).Spec (m.A i) (a i) v (b v i))

def d := Relax.deg (l.A.Cap l.c)

section
variable [∀ i, (W i).Sound] [C.Full] [∀ v, (H v).Full]

def prod : Ink P.Ticket (Stage.Obj.prod (F.obj) (G.obj)) (fun v => Tower.prod (F.loc v) (G.loc v))
    (fun v => (F.base v).prod (G.base v)) :=
  let e := contour (l.ready.fits.prod m.ready.fits)
    (l.c.prod m.c) (fun v => (l.h v).prod (m.h v))
    (fun v => (l.ready.join v).prod (m.ready.join v))
  ⟨e.choose, e.choose_spec.choose,
    l.A.prod m.A, l.c.prod m.c, (fun v => (l.h v).prod (m.h v)),
    e.choose_spec.choose_spec⟩

end

private def bar (v) (t) : (P.hot v).Link (fun i => (l.A i).bar v t) (F.bar v t) :=
  (l.h v).window (l.ready.join v) ((l.ready.join v).down t)

private theorem trace (v t X) :
    (l.bar v t).cut (fun i => (l.A i).trace v t (X i)) = F.trace v t (l.c.cut X) := by
  unfold Contour.trace
  rw [← l.ready.track]
  exact (l.h v).window_cut_sub ..

private theorem defect {v a b g}
    (maps : (l.h v).Maps (m.h v) b g) (hg : g.Sends (F.base v) (G.base v))
    (spec : ∀ i, (l.A i).Spec (m.A i) (a i) v (b i)) (X Y t) :
    s.Reads (fun i => (spec i).defect (X i) (Y i) t)
      (F.defect G (l.c.map m.c a) hg (l.c.cut X) (m.c.cut Y) t) := by
  have bar : (l.bar v t).map (m.bar v t) (fun i => (spec i).bar t) =
      F.barMap G hg t :=
    maps.win (l.ready.join v) ((l.ready.join v).down t)
      (m.ready.join v) ((m.ready.join v).down t)
      (fun i => (spec i).sends) (fun i => (spec i).sends.down t)
  unfold Bundle.Spec.defect Contour.defect
  apply ScoreScale.Reads.sub
  · rw [← l.c.cut_map m.c, ← m.c.cut_sup, ← m.trace]
    exact (m.bar v t).reads_len _
  · rw [← bar, ← l.trace, ← m.trace, ← (l.bar v t).cut_map (m.bar v t),
      ← (m.bar v t).cut_sup]
    exact (m.bar v t).reads_len _

variable {l m} {f : Stage.Obj.Hom (F.obj) (G.obj)} {g : ∀ v, Tower.Hom (F.loc v) (G.loc v)}

private theorem sends (h : l.Arrow m f g) (v) : (g v).Sends (F.base v) (G.base v) := by
  obtain ⟨a,b,_,maps,_,spec⟩ := h
  exact (maps v).sends (l.ready.join v) (m.ready.join v)
    (.of_forall fun i => (spec i v).sends)

variable [∀ i, (W i).Sound]

private theorem carries [∀ v, (H v).Full]
    (h : l.Arrow m f g) (v) {X Y} (hle : f.map X ≤ Y) :
    (g v).Carries (F.red v X) (G.red v Y) := by
  obtain ⟨a,b,rfl,maps,_,spec⟩ := h
  obtain ⟨X,rfl⟩ := l.c.cut_surj X
  have he : (g v).Carries (F.red v (l.c.cut X))
      (G.red v ((l.c.map m.c a).map (l.c.cut X))) := by
    rw [← l.c.cut_map m.c, ← l.ready.track, ← m.ready.track]
    exact (maps v).carries (.of_forall fun i => (spec i v).sync.carries le_rfl)
  exact fun _ hx => G.red_mono v hle (he hx)

variable [C.Full]

omit [∀ i, (W i).Sound] in
theorem relax (l : P.Ticket F) (hs : s.Free) :
    Relax (l.A.Cap l.c) l.d (Relax.bias (l.A.Cap l.c)) :=
  Relax.relax_deg (BundleFam.closed_cap l.c hs) (BundleFam.cap_bdd l.c l.ready.fits)

private theorem rebate (hs : s.Free)
    (h : l.Arrow m f g) (X Y) (t : Finset V) (w : V → ℝ) :
    l.d X + m.d Y + ↑(∑ v ∈ t, wt v * F.defect G f (sends h v) X Y (w v)) ≤
      l.d (X ⊓ f.comap Y) + m.d (f.map X ⊔ Y) := by
  obtain ⟨a,b,rfl,maps,int,spec⟩ := h
  refine le_trans (BundleFam.relax_grade l.c m.c l.ready.fits m.ready.fits
    (l.relax hs) (m.relax hs) a _ rfl (b := 0) X Y ?_) (by simp)
  rintro X Y rfl rfl
  refine ⟨fun i => ∑ v ∈ t, wt v * (spec i v).defect (X i) (Y i) (w v), _, ?_, s.reads_zero, ?_⟩
  · exact ScoreScale.Reads.sum fun v _ =>
      (defect l m (maps v) _ (fun i => spec i v) X Y _).const_mul _
  · refine .of_forall fun i => ?_
    exact Bundle.Fee.rebate (int i) _ _ _ _ fun v _ => ⟨_,_,spec i v,le_rfl⟩

end Ticket

variable [∀ i, (W i).Sound] [C.Full] [C.Bounded]
variable [∀ v, (H v).Full] [∀ v, (H v).Bounded]

variable (P)

def kit (pos : ∀ v, 0 < wt v) : Kit wt where
  pos := pos
  C := C
  H := H
  motion := M
  unit := P.unit
  cFull := inferInstance
  cBounded := inferInstance
  hFull := inferInstance
  hBounded := inferInstance
  Label := P.Ticket
  d := Ticket.d
  prod l m := Ticket.prod l m
  Arrow := Ticket.Arrow

theorem kit_law (pos) (hs : s.Free) (has : ∃ A : BundleFam W, s.FitsBundle A) :
    (P.kit pos).Law where
  has :=
    let ⟨A,ha⟩ := has
    let ⟨_,_,_,e⟩ := P.has ha
    ⟨_, ⟨Ticket.mk A _ _ e⟩⟩
  rank_red l := l.ready.rank_red
  red_bot l := l.ready.red_bot
  red_top l := l.ready.red_top
  d_bot l := Relax.deg_bot (BundleFam.cap_bot l.c)
  good_top l :=
    let ⟨_,h⟩ := BundleFam.cap_top l.c l.ready.fits
    ((WithBot.bot_lt_coe _).trans_le ((l.relax hs).lower h)).ne'
  bdd l :=
    let ⟨_,h⟩ := BundleFam.cap_bdd l.c l.ready.fits
    ⟨_, fun X => (l.relax hs).bound (h X)⟩
  usc l := (l.relax hs).usc (BundleFam.closed_cap l.c hs)
    (BundleFam.cap_bdd l.c l.ready.fits)
  sends := Ticket.sends
  carries := Ticket.carries
  rebate := Ticket.rebate hs
  id l := ⟨_,_,l.c.map_id, fun v => (l.h v).maps_id,
    fun _ => Bundle.integral_id _, fun _ => Bundle.spec_id _⟩
  zero l m := ⟨_,_,l.c.map_zero m.c, fun v => (l.h v).maps_zero (m.h v),
    fun _ => Bundle.integral_zero .., fun _ => Bundle.spec_zero _ _⟩
  fst l m := ⟨_,_,l.c.map_fst m.c, fun v => (l.h v).maps_fst (m.h v),
    fun _ => Bundle.integral_fst .., fun _ => Bundle.spec_fst _ _⟩
  snd l m := ⟨_,_,l.c.map_snd m.c, fun v => (l.h v).maps_snd (m.h v),
    fun _ => Bundle.integral_snd .., fun _ => Bundle.spec_snd _ _⟩
  inl l m := ⟨_,_,l.c.map_inl m.c, fun v => (l.h v).maps_inl (m.h v),
    fun _ => Bundle.integral_inl .., fun _ => Bundle.spec_inl _ _⟩
  inr l m := ⟨_,_,l.c.map_inr m.c, fun v => (l.h v).maps_inr (m.h v),
    fun _ => Bundle.integral_inr .., fun _ => Bundle.spec_inr _ _⟩
  comp {F G H l m n _ _ _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_comp m.c n.c _ _, fun v => (maps v).comp (maps' v),
      fun i => (int i).comp (int' i), fun i v => (spec i v).comp (spec' i v)⟩
  add {F G l m _ _ _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_add m.c _ _, fun v => (maps v).add (maps' v),
      fun i => (int i).add (int' i), fun i v => (spec i v).add (spec' i v)⟩
  neg {F G l m _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩
    exact ⟨_,_,l.c.map_neg m.c _, fun v => (maps v).neg,
      fun i => (int i).neg, fun i v => (spec i v).neg⟩

end PortalFrame


/-! ## Ported from `Bundle/Portal/Create.lean` -/

/-!
# Existence of relaxation
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

private theorem of_frame (hs : s.Free)
    [∀ i, (W i).Sound]
    {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}
    [C.Full] [C.Bounded] [∀ v, (H v).Full] [∀ v, (H v).Bounded]
    (P : PortalFrame s W C M)
    (pos : ∀ v, 0 < wt v)
    (has : ∃ A : BundleFam W, s.FitsBundle A) :
    ∃ R : WC wt, R.Sound ∧ Nonempty (WCPortal s W R) := by
  let K := P.kit pos
  have : K.Law := P.kit_law pos hs has
  let pass {F} (l : P.Ticket F) : P.Pass l.A (K.bundle l) l.c l.h :=
    { l.ready with
      bias := Relax.bias (l.A.Cap l.c)
      relax := by rw [funext (K.deg_bundle l)]; exact l.relax hs }
  have pair {F G} (l : P.Ticket F) (m : P.Ticket G) : (pass l).Pair (pass m) :=
    let n := (l.prod m).label
    { fits := n.ready.fits
      join := n.ready.join
      track v X := (n.ready.track v X).trans (K.red_prod_bundle l m _ _).symm
      bias := Relax.bias (n.A.Cap n.c)
      relax := by rw [funext (K.deg_prod_bundle l m)]; exact n.relax hs }
  exact ⟨K.build, K.sound, ⟨{
    frame := P
    coat e := K.coat ⟨_,_,_,e⟩
    pass e := pass ⟨_,_,_,e⟩
    pair e f := pair _ _
  }⟩⟩

theorem WCPortal.create [StagePortalTheory]
    (s : ScoreScale I) (hs : s.Free) (W : I → WC wt)
    [∀ i, (W i).Sound]
    (pos : ∀ v, 0 < wt v)
    (has : ∃ A : BundleFam W, s.FitsBundle A) :
    ∃ R : WC wt, R.Sound ∧ Nonempty (WCPortal s W R) := by
  obtain ⟨C,hbc,_,hfc,⟨cold⟩⟩ := StagePortalTheory.create s (fun i => (W i).C)
  have := hfc hs
  choose H hot M hb _ hf unit swing using
    fun v => StagePortalTheory.motion s (fun i => (W i).motion v) 1 one_pos
  have hfull (v) := hf v hs
  let P : PortalFrame s W C M := ⟨cold,hot,fun v => (swing v).some,unit⟩
  exact of_frame hs P pos has


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V04bWcPortal

section V05aOpClear

/-!
Milestone 1 helper (V05aOpClear):
- `diffLog_eq_zero_of_unram`, `cofinite_finPlace`
- `inv_bdd_finite` (direct Mathlib proof via `Algebra.norm ℤ` + ultrametric leading term)
- `qExponent_hasSt` (direct pure-germ proof from `Fits.large`)

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsAccessProof

open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1

/-! ## 1. Ultrametric norm of integers on `PadicComplex p` and unramified `diffLog` -/

private theorem norm_int_le_one_pc (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : PadicComplex p)‖ ≤ 1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  | pred n ih =>
    push_cast
    rw [sub_eq_add_neg]
    have hih : ‖(-(n : PadicComplex p))‖ ≤ 1 := by simpa using ih
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hih (by simp))

private theorem norm_le_one_of_isIntegral_int_pc {p : ℕ} [Fact p.Prime] {x : PadicComplex p}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hmon, hroot⟩ := hx
  have hroot' : Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) x P = 0 := by
    have hhom : algebraMap ℤ (PadicComplex p) = Int.castRingHom (PadicComplex p) :=
      RingHom.ext fun _ => by simp
    rwa [← hhom]
  have hd : 0 < P.natDegree := by
    by_contra h0
    have hdeg : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [this] at hroot'
  have hlead : Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) x P =
      x ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
      map_one, one_mul, add_comm]
    simp only [Int.coe_castRingHom]
  have hsum_eq : x ^ P.natDegree =
      -(∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i) := by
    have h0 : x ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i = 0 := by
      rwa [← hlead]
    exact eq_neg_of_add_eq_zero_left h0
  have hsum_le : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i‖ ≤
      ‖x‖ ^ (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    have hidx : i ≤ P.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff i : PadicComplex p)‖ * ‖x‖ ^ i
        ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right (norm_int_le_one_pc p _) (by positivity)
      _ = ‖x‖ ^ i := one_mul _
      _ ≤ ‖x‖ ^ (P.natDegree - 1) := pow_le_pow_right₀ hlt.le hidx
  have hsum_lt : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i‖ <
      ‖x ^ P.natDegree‖ := by
    refine lt_of_le_of_lt hsum_le ?_
    rw [norm_pow]
    exact pow_lt_pow_right₀ hlt (Nat.sub_lt hd Nat.one_pos)
  rw [hsum_eq, norm_neg] at hsum_lt
  exact lt_irrefl _ hsum_lt

private theorem pc_norm_p_eq (p : ℕ) [Fact p.Prime] :
    ‖(p : PadicComplex p)‖ = (p : ℝ)⁻¹ := by
  have h1 : ‖(algebraMap ℚ_[p] (PadicComplex p) (p : ℚ_[p]))‖ = ‖(p : ℚ_[p])‖ := by
    rw [norm_algebraMap, norm_one, mul_one]
  rw [map_natCast] at h1
  exact h1.trans Padic.norm_p

private theorem norm_int_eq_one_of_not_dvd_pc (p : ℕ) [hp : Fact p.Prime] {z : ℤ}
    (hnd : ¬ (p : ℤ) ∣ z) : ‖(z : PadicComplex p)‖ = 1 := by
  have hle : ‖(z : PadicComplex p)‖ ≤ 1 := norm_int_le_one_pc p z
  have hcop : IsCoprime (p : ℤ) z :=
    (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hnd
  obtain ⟨u, v, huv⟩ := hcop
  have hp_lt : ‖(p : PadicComplex p)‖ < 1 := by
    rw [pc_norm_p_eq p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  by_contra hne
  have hlt : ‖(z : PadicComplex p)‖ < 1 := lt_of_le_of_ne hle hne
  have h1 : (1 : ℝ) = ‖(u : PadicComplex p) * (p : PadicComplex p) +
      (v : PadicComplex p) * (z : PadicComplex p)‖ := by
    have hcast : ((u * (p : ℤ) + v * z : ℤ) : PadicComplex p) = 1 := by rw [huv]; simp
    have hnorm := congrArg (fun t : PadicComplex p => ‖t‖) hcast
    rw [norm_one] at hnorm
    push_cast at hnorm
    exact hnorm.symm
  have h2 : ‖(u : PadicComplex p) * (p : PadicComplex p) +
      (v : PadicComplex p) * (z : PadicComplex p)‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖(u : PadicComplex p)‖ * ‖(p : PadicComplex p)‖
          ≤ 1 * ‖(p : PadicComplex p)‖ := mul_le_mul_of_nonneg_right (norm_int_le_one_pc p _) (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
    · rw [norm_mul]
      calc ‖(v : PadicComplex p)‖ * ‖(z : PadicComplex p)‖
          ≤ 1 * ‖(z : PadicComplex p)‖ := mul_le_mul_of_nonneg_right (norm_int_le_one_pc p _) (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
  exact not_lt_of_ge h1.le h2

private theorem norm_int_lower_pc (p : ℕ) [hp : Fact p.Prime] {N : ℤ} (hN_ne : N ≠ 0) :
    |(N : ℝ)|⁻¹ ≤ ‖(N : PadicComplex p)‖ := by
  let k : ℕ := multiplicity p N.natAbs
  have hdvd_nat : p ^ k ∣ N.natAbs := pow_multiplicity_dvd p N.natAbs
  have hdvd : (p : ℤ) ^ k ∣ N := by
    have h := Int.natCast_dvd_natCast.mpr hdvd_nat
    simpa [Int.dvd_natAbs] using h
  obtain ⟨m, hm⟩ := hdvd
  have hnd : ¬ (p : ℤ) ∣ m := by
    intro ⟨t, ht⟩
    have hdvd' : p ^ (k + 1) ∣ N.natAbs := by
      have hN_eq : N = (p : ℤ) ^ (k + 1) * t := by rw [hm, ht, pow_succ]; ring
      have h := congrArg Int.natAbs hN_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
      exact ⟨t.natAbs, h⟩
    have hne_fin : FiniteMultiplicity p N.natAbs :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN_ne)⟩
    have hle : k + 1 ≤ multiplicity p N.natAbs := hne_fin.le_multiplicity_of_pow_dvd hdvd'
    omega
  have hm_norm : ‖(m : PadicComplex p)‖ = 1 := norm_int_eq_one_of_not_dvd_pc p hnd
  have hp_norm : ‖(p : PadicComplex p)‖ = (p : ℝ)⁻¹ := pc_norm_p_eq p
  have hN_norm : ‖(N : PadicComplex p)‖ = ((p : ℝ) ^ k)⁻¹ := by
    rw [hm]; push_cast; rw [norm_mul, norm_pow, hp_norm, hm_norm, mul_one, inv_pow]
  rw [hN_norm]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
  have hp_le : (p : ℝ) ^ k ≤ |(N : ℝ)| := by
    have hpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN_ne
    have hcast : ((p ^ k : ℕ) : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hpos hdvd_nat
    simpa [Int.cast_abs] using hcast
  exact inv_anti₀ hp_pos hp_le

theorem diffLog_eq_zero_of_unram (K : Type) [Field K] [NumberField K]
    {p : Nat.Primes} (hp : Unram K p) : diffLog K p = 0 := by
  unfold diffLog
  have hnorm : ‖(NumberField.discr K : Cp p)‖ = 1 := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact norm_int_eq_one_of_not_dvd_pc p.val hp
  simp [hnorm]

theorem cofinite_finPlace {K : Type} [Field K] [NumberField K]
    {P : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K → Prop} :
    (∀ᶠ u in cofinite, P u) ↔ ∀ᶠ p : Nat.Primes in cofinite, ∀ v : VPlace K p, P ⟨p, v⟩ := by
  constructor
  · intro h
    have hfin : {u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K | ¬ P u}.Finite := h
    exact (hfin.image Sigma.fst).subset fun p hp => by
      have hp' : ¬ ∀ v : VPlace K p, P ⟨p, v⟩ := hp
      push Not at hp'
      obtain ⟨v, hv⟩ := hp'
      exact ⟨⟨p, v⟩, hv, rfl⟩
  · intro h
    have hfin : {p : Nat.Primes | ¬ ∀ v : VPlace K p, P ⟨p, v⟩}.Finite := h
    have hsub : {u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K | ¬ P u} ⊆
        ⋃ p ∈ {p : Nat.Primes | ¬ ∀ v : VPlace K p, P ⟨p, v⟩},
          (fun v : VPlace K p => (⟨p, v⟩ : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace K)) '' Set.univ := by
      rintro ⟨p, v⟩ hp
      refine Set.mem_iUnion₂.mpr ⟨p, ?_, v, Set.mem_univ v, rfl⟩
      exact fun hall => hp (hall v)
    refine (hfin.biUnion fun p _ => ?_).subset hsub
    let : Finite (VPlace K p) := Finite.of_surjective VPlace.mk (fun v => by
      induction v using Quotient.ind with
      | _ e => exact ⟨e, rfl⟩)
    rw [Set.image_univ]
    exact Set.finite_range _

/-! ## 2. Pure Mathlib `inv_bdd_finite` (no `Divisor` needed) -/

private theorem exists_mul_eq_norm_int {K : Type} [Field K] [NumberField K]
    (xO : NumberField.RingOfIntegers K) :
    ∃ yO : NumberField.RingOfIntegers K,
      xO * yO = (Algebra.norm ℤ xO : NumberField.RingOfIntegers K) := by
  let b := Module.Free.chooseBasis ℤ (NumberField.RingOfIntegers K)
  let M := Algebra.leftMulMatrix b xO
  have hdet : M.det = Algebra.norm ℤ xO := (Algebra.norm_eq_matrix_det b xO).symm
  let Q : Polynomial ℤ := M.charpoly
  have heval : Polynomial.aeval xO Q = 0 := by
    have h := Matrix.aeval_self_charpoly M
    have hφ : ∀ P : Polynomial ℤ,
        Algebra.leftMulMatrix b (Polynomial.aeval xO P) = Polynomial.aeval M P :=
      fun P => (Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix b) xO P).symm
    exact (Algebra.leftMulMatrix_injective b) (by rw [hφ, h, map_zero])
  obtain ⟨R, hR⟩ := Polynomial.X_dvd_sub_C (p := Q)
  have hQ0 : Q.coeff 0 =
      (-1) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) * M.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom (0 : ℤ)) M.charmatrix.det = _
    rw [RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) M.charmatrix]
    have hev : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix M.charmatrix = -M := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [hev, Matrix.det_neg]
  refine ⟨(-((-1 : ℤ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K))) : ℤ) •
    Polynomial.aeval xO R, ?_⟩
  have hsplit : Q = Polynomial.X * R + Polynomial.C (Q.coeff 0) := eq_add_of_sub_eq hR
  have h0 : xO * Polynomial.aeval xO R + (Q.coeff 0 : NumberField.RingOfIntegers K) = 0 := by
    have := congrArg (Polynomial.aeval xO) hsplit
    rw [heval] at this
    simpa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using this.symm
  have hmul : xO * Polynomial.aeval xO R = -(Q.coeff 0 : NumberField.RingOfIntegers K) :=
    eq_neg_of_add_eq_zero_left h0
  rw [mul_smul_comm, hmul, zsmul_eq_mul, hQ0, hdet]
  push_cast
  have hsq : ((-1 : NumberField.RingOfIntegers K) ^
      Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc -((-1 : NumberField.RingOfIntegers K) ^ _) *
        (-((-1 : NumberField.RingOfIntegers K) ^ _ * (Algebra.norm ℤ xO : NumberField.RingOfIntegers K)))
      = ((-1 : NumberField.RingOfIntegers K) ^ _) ^ 2 * (Algebra.norm ℤ xO : NumberField.RingOfIntegers K) := by ring
    _ = (Algebra.norm ℤ xO : NumberField.RingOfIntegers K) := by rw [hsq, one_mul]

private theorem isIntegral_map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨P, hmon, hroot⟩ := hx
  refine ⟨P, hmon, ?_⟩
  have h := congrArg f hroot
  rw [map_zero] at h
  have hcomp : f.comp (algebraMap ℤ R) = algebraMap ℤ S := RingHom.ext_int _ _
  have hev : Polynomial.eval₂ (f.comp (algebraMap ℤ R)) (f x) P =
      f (Polynomial.eval₂ (algebraMap ℤ R) x P) :=
    (Polynomial.hom_eval₂ P (algebraMap ℤ R) f x).symm
  rw [hcomp] at hev
  exact hev.trans h

private theorem norm_int_abs_le_exp {K : Type} [Field K] [NumberField K]
    {x : K} {c : ℝ} (ha : ∀ v : Arch K, ‖v x‖ ≤ Real.exp c) :
    |(Algebra.norm ℚ x : ℝ)| ≤ Real.exp ((Module.finrank ℚ K : ℝ) * c) := by
  have hprod : ‖(Algebra.norm ℚ x : ℂ)‖ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
    have h : (Algebra.norm ℚ x : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
      simpa using Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [h, norm_prod]
  have h1 : ‖(Algebra.norm ℚ x : ℂ)‖ = |(Algebra.norm ℚ x : ℝ)| := by
    rw [show (Algebra.norm ℚ x : ℂ) = ((Algebra.norm ℚ x : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs]
  have hprod_le : ∀ (s : Finset (K →ₐ[ℚ] ℂ)), ∏ σ ∈ s, ‖σ x‖ ≤ Real.exp c ^ s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons σ s _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, pow_succ']
      exact mul_le_mul (ha σ.toRingHom) ih
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg c)
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = Module.finrank ℚ K := by
    rw [show Fintype.card (K →ₐ[ℚ] ℂ) = Fintype.card (K →+* ℂ) from
      Fintype.card_congr {
        toFun := fun σ => σ.toRingHom
        invFun := fun σ => { σ with commutes' := fun q => by simp }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }, NumberField.Embeddings.card]
  rw [← h1, hprod]
  refine (hprod_le Finset.univ).trans_eq ?_
  change Real.exp c ^ Fintype.card (K →ₐ[ℚ] ℂ) = _
  rw [hcard, Real.exp_nat_mul]

private theorem ringOfIntegers_norm_ne_zero {K : Type} [Field K] [NumberField K]
    {xO : NumberField.RingOfIntegers K} (hxO_ne : xO ≠ 0) :
    Algebra.norm ℤ xO ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr hxO_ne

private theorem ringOfIntegers_norm_cast {K : Type} [Field K] [NumberField K]
    (xO : NumberField.RingOfIntegers K) :
    ((Algebra.norm ℤ xO : ℤ) : ℚ) = Algebra.norm ℚ (xO : K) :=
  (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) xO (Rₘ := ℚ) (Sₘ := K)).symm

private theorem inv_bdd_finite_aux {K : Type} [Field K] [NumberField K]
    {x : K} {c : ℝ} (xO : NumberField.RingOfIntegers K) (hxO : (xO : K) = x)
    (hxO_ne : xO ≠ 0) (N : ℤ) (hN : N = Algebra.norm ℤ xO)
    (ha : ∀ v : Arch K, ‖v x‖ ≤ Real.exp c)
    (p : ℕ) [Fact p.Prime] (v : K →+* PadicComplex p) :
    ‖v x⁻¹‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * c) := by
  have hN_ne : N ≠ 0 := by rw [hN]; exact ringOfIntegers_norm_ne_zero hxO_ne
  have hNq : (N : ℚ) = Algebra.norm ℚ x := by
    rw [hN, ← hxO]; exact ringOfIntegers_norm_cast xO
  have hN_abs : |(N : ℝ)| ≤ Real.exp ((Module.finrank ℚ K : ℝ) * c) := by
    have := norm_int_abs_le_exp ha
    rwa [← hNq, Rat.cast_intCast] at this
  obtain ⟨yO, hyO⟩ := exists_mul_eq_norm_int xO
  have hyO' : (xO : K) * (yO : K) = ((Algebra.norm ℤ xO : ℤ) : K) := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hyO
    rw [map_mul, map_intCast] at h
    exact h
  have hval : x * (yO : K) = (N : K) := by
    rw [hxO, ← hN] at hyO'
    exact hyO'
  have hinv_eq : x⁻¹ = (N : K)⁻¹ * (yO : K) := by
    have hNK : (N : K) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
    have hmul : x * ((N : K)⁻¹ * (yO : K)) = 1 := by
      rw [mul_left_comm, hval, inv_mul_cancel₀ hNK]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hyi : IsIntegral ℤ (yO : K) := yO.2
  have hy_norm : ‖v (yO : K)‖ ≤ 1 := by
    have hvi : IsIntegral ℤ (v (yO : K)) := by
      obtain ⟨P, hmon, hroot⟩ := hyi
      refine ⟨P, hmon, ?_⟩
      have h := congrArg v hroot
      rw [map_zero] at h
      have hcomp : v.comp (algebraMap ℤ K) = algebraMap ℤ (PadicComplex p) := RingHom.ext_int _ _
      have hev := (Polynomial.hom_eval₂ P (algebraMap ℤ K) v (yO : K)).symm
      rw [hcomp] at hev
      exact hev.trans h
    exact norm_le_one_of_isIntegral_int_pc hvi
  have hN_p_ge : |(N : ℝ)|⁻¹ ≤ ‖v (N : K)‖ := by
    rw [map_intCast v N]
    exact norm_int_lower_pc p hN_ne
  have hN_pos : 0 < |(N : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hN_ne)
  have hinv_le : ‖v (N : K)‖⁻¹ ≤ |(N : ℝ)| := by
    have h := inv_anti₀ (inv_pos.mpr hN_pos) hN_p_ge
    rwa [inv_inv] at h
  calc ‖v x⁻¹‖
      = ‖v (N : K)‖⁻¹ * ‖v (yO : K)‖ := by rw [hinv_eq, map_mul, norm_mul, map_inv₀, norm_inv]
    _ ≤ ‖v (N : K)‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hy_norm (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖v (N : K)‖⁻¹ := mul_one _
    _ ≤ |(N : ℝ)| := hinv_le
    _ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * c) := hN_abs

theorem inv_bdd_finite_pc {K : Type} [Field K] [NumberField K]
    {x : K} {c : ℝ} (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    (ha : ∀ v : Arch K, ‖v x‖ ≤ Real.exp c)
    (p : ℕ) [Fact p.Prime] (v : K →+* PadicComplex p) :
    ‖v x⁻¹‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * c) :=
  inv_bdd_finite_aux ⟨x, hi⟩ rfl (fun h => hx (congrArg Subtype.val h)) _ rfl ha p v

/-! ## 3. Hypernatural `qExponent_hasSt` from `Fits.large` -/

theorem qExponent_hasSt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) :
    HasSt (hintToReal (Op.qExponent n p d) / hnatToReal n) (d / Real.log p.val) := by
  have hex : ∃ f : ℝ →+ Hy ℤ, ∀ r : ℝ,
      HasSt (hintToReal (f r) / hnatToReal n) (r / Real.log p.val) := by
    obtain ⟨j, nv, hnv⟩ := hy_single_germ n
    have hnat_eq : hnatToReal n = germ j (fun i => (nv i : ℝ)) := by
      rw [← hnv, hnatToReal, hyMap_germ]
    have hstd_one : std (1 : ℝ) = (1 : Hy ℝ) := rfl
    have hstd_zero : std (0 : ℝ) = (0 : Hy ℝ) := rfl
    have hstd_pow (m : ℕ) : std ((2 : ℝ) ^ m) = (2 : Hy ℝ) ^ m := by
      induction m with
      | zero => simpa using hstd_one
      | succ k ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
    have hgt : ∀ m : ℕ, ∀ᶠ i in base j, (2 : ℝ) ^ m < (nv i : ℝ) := by
      intro m
      by_contra hc
      apply hn
      refine ⟨m, ?_⟩
      have hev : ∀ᶠ i in base j, (nv i : ℝ) ≤ (2 : ℝ) ^ m := by
        rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun i =>
          le_or_gt (nv i : ℝ) ((2 : ℝ) ^ m)) with h | h
        · exact h
        · exact absurd h hc
      have h1 : hnatToReal n ≤ std ((2 : ℝ) ^ m) := by
        rw [hnat_eq, ← germ_const j ((2 : ℝ) ^ m)]
        exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hev
      have h0 : (0 : Hy ℝ) ≤ hnatToReal n := by
        rw [hnat_eq, ← hstd_zero, ← germ_const j (0 : ℝ)]
        exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun i =>
          Nat.cast_nonneg (nv i))
      have hstd : (max (2 : Hy ℝ) |2| ^ m) * |(1 : Hy ℝ)| = std ((2 : ℝ) ^ m) := by
        norm_num
        exact (hstd_pow m).symm
      rw [abs_of_nonneg h0, hstd]
      exact h1
    let fk (i : Sample) : ℕ := sSup {m : ℕ | (m.factorial : ℝ) ^ 2 ≤ (nv i : ℝ)}
    have hfk_bdd (i : Sample) : BddAbove {m : ℕ | (m.factorial : ℝ) ^ 2 ≤ (nv i : ℝ)} := by
      refine ⟨nv i, fun m hm => ?_⟩
      have h1 : (m : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial m
      have h2 : (m : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ (m.factorial : ℝ) by exact_mod_cast Nat.factorial_pos m]
      exact_mod_cast h2.trans hm
    have hfk_mem : ∀ᶠ k in base j, ((fk k).factorial : ℝ) ^ 2 ≤ (nv k : ℝ) :=
      (hgt 0).mono fun k hk => by
        have h1 : (1 : ℝ) ≤ (nv k : ℝ) := by
          have : (1 : ℝ) < (nv k : ℝ) := by simpa using hk
          exact this.le
        have hne : {m : ℕ | (m.factorial : ℝ) ^ 2 ≤ (nv k : ℝ)}.Nonempty :=
          ⟨0, by simpa using h1⟩
        exact Nat.sSup_mem hne (hfk_bdd k)
    have hfk_ge (m : ℕ) : ∀ᶠ i in base j, m ≤ fk i := by
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
        (inv_pos.mpr (by positivity : (0 : ℝ) < (m.factorial : ℝ) ^ 2 + 1))
        (by norm_num : (2⁻¹ : ℝ) < 1)
      have h2 : (m.factorial : ℝ) ^ 2 < (2 : ℝ) ^ M := by
        rw [inv_pow] at hM
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
        have hinv := inv_strictAnti₀ hpos hM
        rw [inv_inv, inv_inv] at hinv
        linarith
      exact (hgt M).mono fun i hi => le_csSup (hfk_bdd i) (h2.le.trans hi.le)
    have mk_approx (a : ℝ) :
        ∃ y : Hy ℝ, HasSt (y / hnatToReal n) a ∧
          ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = q • y := by
      let zi (i : Sample) : ℤ := ⌊a * (nv i : ℝ) / ((fk i).factorial : ℝ)⌋
      let y : Hy ℝ := germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ))
      refine ⟨y, ?_, ?_⟩
      · rintro ⟨m, hm⟩
        have hev : ∀ᶠ i in base j,
            (2 : ℝ) ^ m * |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a| < 1 := by
          filter_upwards [hfk_mem, hgt (2 * (m + 1))] with i hfi hni
          have hfpos : (0 : ℝ) < ((fk i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hnpos : (0 : ℝ) < (nv i : ℝ) := lt_of_lt_of_le (by positivity) hni.le
          have hfl : |(zi i : ℝ) * ((fk i).factorial : ℝ) - a * (nv i : ℝ)| ≤
              ((fk i).factorial : ℝ) := by
            have h1 := (le_div_iff₀ hfpos).mp (Int.floor_le (a * (nv i : ℝ) / ((fk i).factorial : ℝ)))
            have h2 := (div_lt_iff₀ hfpos).mp (Int.lt_floor_add_one (a * (nv i : ℝ) / ((fk i).factorial : ℝ)))
            rw [abs_le]; constructor <;> linarith
          have hdiv : |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a| ≤
              ((fk i).factorial : ℝ) / (nv i : ℝ) := by
            rw [show (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a =
              ((zi i : ℝ) * ((fk i).factorial : ℝ) - a * (nv i : ℝ)) / (nv i : ℝ) by field_simp,
              abs_div, abs_of_pos hnpos]
            exact div_le_div_of_nonneg_right hfl hnpos.le
          have hf_le : ((fk i).factorial : ℝ) ≤ Real.sqrt (nv i : ℝ) :=
            (Real.le_sqrt hfpos.le hnpos.le).mpr hfi
          have hsq : ((fk i).factorial : ℝ) / (nv i : ℝ) ≤ (Real.sqrt (nv i : ℝ))⁻¹ := by
            calc ((fk i).factorial : ℝ) / (nv i : ℝ)
                ≤ Real.sqrt (nv i : ℝ) / (nv i : ℝ) := div_le_div_of_nonneg_right hf_le hnpos.le
              _ = (Real.sqrt (nv i : ℝ))⁻¹ := by
                  have hsr : Real.sqrt (nv i : ℝ) * Real.sqrt (nv i : ℝ) = (nv i : ℝ) :=
                    Real.mul_self_sqrt hnpos.le
                  field_simp [(Real.sqrt_pos.mpr hnpos).ne']
                  linarith [hsr]
          have hsqrt : (2 : ℝ) ^ (m + 1) ≤ Real.sqrt (nv i : ℝ) := by
            rw [Real.le_sqrt (by positivity) hnpos.le]
            have : ((2 : ℝ) ^ (m + 1)) ^ 2 = (2 : ℝ) ^ (2 * (m + 1)) := by
              rw [← pow_mul, mul_comm]
            linarith
          have h1 : (2 : ℝ) ^ (m + 1) * |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a| ≤ 1 := by
            calc (2 : ℝ) ^ (m + 1) * |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a|
                ≤ (2 : ℝ) ^ (m + 1) * (Real.sqrt (nv i : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_left (hdiv.trans hsq) (by positivity)
              _ ≤ Real.sqrt (nv i : ℝ) * (Real.sqrt (nv i : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_right hsqrt (by positivity)
              _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hnpos).ne'
          rw [pow_succ] at h1; linarith
        have hlt : max (2 : Hy ℝ) |2| ^ m * |y / hnatToReal n - EmbedStd.up a| < |(1 : Hy ℝ)| := by
          have hlhs : max (2 : Hy ℝ) |2| ^ m * |y / hnatToReal n - EmbedStd.up a| =
              germ j (fun i => (2 : ℝ) ^ m * |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a|) := by
            have hnorm : max (2 : Hy ℝ) |2| ^ m = germ j (fun _ => (2 : ℝ) ^ m) := by
              norm_num; exact (hstd_pow m).symm.trans (germ_const j _).symm
            have hup : (EmbedStd.up a : Hy ℝ) = germ j (fun _ => a) := (germ_const j a).symm
            rw [hnorm, hnat_eq, hup]
            dsimp only [y]
            have hdiv : germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ)) /
                germ j (fun i => (nv i : ℝ)) =
                germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ)) :=
              hyMap₂_germ (· / ·) j _ _
            have hsub : germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ)) -
                germ j (fun _ => a) =
                germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a) :=
              hyMap₂_germ (· - ·) j _ _
            have habs : |germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a)| =
                germ j (fun i => |(zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a|) := by
              rw [abs_eq_max_neg]
              change max (germ j _) (-(germ j _)) = germ j (fun i => max _ (-_))
              have hneg : -(germ j (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a)) =
                  germ j (fun i => -((zi i : ℝ) * ((fk i).factorial : ℝ) / (nv i : ℝ) - a)) :=
                hyMap_germ Neg.neg j _
              rw [hneg]
              exact hyMap₂_germ max j _ _
            rw [hdiv, hsub, habs]
            exact hyMap₂_germ (· * ·) j _ _
          have hrhs : |(1 : Hy ℝ)| = germ j (fun _ => (1 : ℝ)) := by
            norm_num; exact hstd_one.symm.trans (germ_const j (1 : ℝ)).symm
          rw [hlhs, hrhs]
          exact (hyPred₂_iff (fun u v : ℝ => u < v)).mpr hev
        exact not_le_of_gt hlt hm
      · intro q
        have he := hfk_ge q.den
        refine ⟨germ j (fun i => zi i * (((fk i).factorial / q.den : ℕ) : ℤ) * q.num), ?_⟩
        rw [hintToReal, hyMap_germ]
        have hq : q • y = germ j (fun i => (q : ℝ) * ((zi i : ℝ) * ((fk i).factorial : ℝ))) := by
          rw [Rat.smul_def]
          have hqcast : (q : Hy ℝ) = germ j (fun _ => (q : ℝ)) := by
            change std (q : ℝ) = germ j (fun _ => (q : ℝ))
            exact (germ_const j (q : ℝ)).symm
          rw [hqcast]
          exact hyMap₂_germ (fun u v : ℝ => u * v) j (fun _ => (q : ℝ))
            (fun i => (zi i : ℝ) * ((fk i).factorial : ℝ))
        rw [hq]
        exact germ_eq.mpr (he.mono fun i hi => by
          obtain ⟨t, ht⟩ := Nat.dvd_factorial q.den_pos hi
          have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
          dsimp only
          rw [ht, Nat.mul_div_cancel_left t q.den_pos, Rat.cast_def]
          push_cast
          field_simp [hden])
    let b := Module.Free.chooseBasis ℚ ℝ
    choose y hy hq using fun i => mk_approx (b i)
    let f : ℝ →ₗ[ℚ] Hy ℝ := b.constr ℚ y
    have hhint_zero : hintToReal 0 = 0 := by
      rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm,
        hintToReal, hyMap_germ]
      exact (germ_const j (0 : ℝ)).trans hstd_zero
    have hhint_add (z₁ z₂ : Hy ℤ) : hintToReal (z₁ + z₂) = hintToReal z₁ + hintToReal z₂ := by
      obtain ⟨j', a₁, a₂, h₁, h₂⟩ := hy_pair_germ z₁ z₂
      rw [← h₁, ← h₂]
      change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) (germ j' a₁) (germ j' a₂)) =
        hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j' a₁)) (hyMap (fun z : ℤ => (z : ℝ)) (germ j' a₂))
      simp only [hyMap₂_germ, hyMap_germ, Int.cast_add]
    have hhasSt_add {x₁ x₂ : Hy ℝ} {a₁ a₂ : ℝ} (h₁ : HasSt x₁ a₁) (h₂ : HasSt x₂ a₂) :
        HasSt (x₁ + x₂) (a₁ + a₂) := by
      rintro ⟨m, hm⟩
      have he : x₁ + x₂ - EmbedStd.up (a₁ + a₂) = (x₁ - EmbedStd.up a₁) + (x₂ - EmbedStd.up a₂) := by
        rw [show EmbedStd.up (a₁ + a₂) = EmbedStd.up a₁ + EmbedStd.up a₂ from std_add a₁ a₂]; ring
      have h2 : max (2 : Hy ℝ) |2| = 2 := by norm_num
      rw [he, abs_one, h2] at hm
      have htri : |x₁ - EmbedStd.up a₁ + (x₂ - EmbedStd.up a₂)| ≤
          |x₁ - EmbedStd.up a₁| + |x₂ - EmbedStd.up a₂| := abs_add_le _ _
      have hm' : (1 : Hy ℝ) ≤ (2 : Hy ℝ) ^ m * (|x₁ - EmbedStd.up a₁| + |x₂ - EmbedStd.up a₂|) :=
        hm.trans (mul_le_mul_of_nonneg_left htri (by positivity))
      have h2m : (0 : Hy ℝ) ≤ (2 : Hy ℝ) ^ m := by positivity
      rcases le_or_gt |x₁ - EmbedStd.up a₁| |x₂ - EmbedStd.up a₂| with hle | hgt'
      · apply h₂; refine ⟨m + 1, ?_⟩
        rw [abs_one, h2, pow_succ]
        have : (2 : Hy ℝ) ^ m * (|x₁ - EmbedStd.up a₁| + |x₂ - EmbedStd.up a₂|) ≤
            (2 : Hy ℝ) ^ m * 2 * |x₂ - EmbedStd.up a₂| := by nlinarith
        exact hm'.trans this
      · apply h₁; refine ⟨m + 1, ?_⟩
        rw [abs_one, h2, pow_succ]
        have : (2 : Hy ℝ) ^ m * (|x₁ - EmbedStd.up a₁| + |x₂ - EmbedStd.up a₂|) ≤
            (2 : Hy ℝ) ^ m * 2 * |x₁ - EmbedStd.up a₁| := by nlinarith
        exact hm'.trans this
    have hhasSt_smul (q : ℚ) {x : Hy ℝ} {a : ℝ} (hx : HasSt x a) :
        HasSt ((q : Hy ℝ) * x) ((q : ℝ) * a) := by
      rintro ⟨m, hm⟩
      have he : (q : Hy ℝ) * x - EmbedStd.up ((q : ℝ) * a) = (q : Hy ℝ) * (x - EmbedStd.up a) := by
        have hqstd : EmbedStd.up (q : ℝ) = (q : Hy ℝ) := rfl
        rw [show EmbedStd.up ((q : ℝ) * a) = EmbedStd.up (q : ℝ) * EmbedStd.up a from std_mul _ _, hqstd]
        ring
      rw [he, abs_mul] at hm
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (|(q : ℝ)| + 1)⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
      have hqle : |(q : ℝ)| < (2 : ℝ) ^ k := by
        rw [inv_pow] at hk
        have := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹) hk
        rw [inv_inv, inv_inv] at this
        linarith
      have hqle_h : |(q : Hy ℝ)| ≤ (2 : Hy ℝ) ^ k := by
        have h1 : |(q : ℝ)| ≤ (2 : ℝ) ^ k := hqle.le
        have h2 : std |(q : ℝ)| ≤ std ((2 : ℝ) ^ k) := by
          rw [← germ_const j |(q : ℝ)|, ← germ_const j ((2 : ℝ) ^ k)]
          exact (hyPred₂_iff (fun u v : ℝ => u ≤ v)).mpr (Eventually.of_forall fun _ => h1)
        have hstd_abs : std |(q : ℝ)| = |(q : Hy ℝ)| := by
          rw [← germ_const j |(q : ℝ)|, abs_eq_max_neg]
          change germ j (fun _ => max (q : ℝ) (-(q : ℝ))) = max (std (q : ℝ)) (-(std (q : ℝ)))
          rw [← germ_const j (q : ℝ)]
          have hneg : -(germ j (fun _ => (q : ℝ))) = germ j (fun _ => -(q : ℝ)) :=
            hyMap_germ Neg.neg j _
          rw [hneg]
          exact (hyMap₂_germ max j _ _).symm
        rw [hstd_pow, hstd_abs] at h2
        exact h2
      apply hx
      refine ⟨m + k, ?_⟩
      have h2 : max (2 : Hy ℝ) |2| = 2 := by norm_num
      rw [abs_one, h2] at hm ⊢
      rw [pow_add]
      calc (1 : Hy ℝ) ≤ (2 : Hy ℝ) ^ m * (|(q : Hy ℝ)| * |x - EmbedStd.up a|) := hm
        _ ≤ (2 : Hy ℝ) ^ m * ((2 : Hy ℝ) ^ k * |x - EmbedStd.up a|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqle_h (abs_nonneg _)) (by positivity)
        _ = (2 : Hy ℝ) ^ m * (2 : Hy ℝ) ^ k * |x - EmbedStd.up a| := by ring
    have hf (a : ℝ) : HasSt (f a / hnatToReal n) a ∧
        ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = q • f a := by
      have hmem : a ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
      induction hmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [show f (b i) = y i from b.constr_basis ..]
        exact ⟨hy i, hq i⟩
      | zero =>
        rw [map_zero, zero_div]
        refine ⟨?_, fun q => ⟨0, by rw [smul_zero, hhint_zero]⟩⟩
        rintro ⟨m, hm⟩
        have hlt : max (2 : Hy ℝ) |2| ^ m * |(0 : Hy ℝ) - EmbedStd.up 0| < |(1 : Hy ℝ)| := by
          have : (EmbedStd.up (0 : ℝ) : Hy ℝ) = 0 := hstd_zero
          rw [this, sub_self, abs_zero, mul_zero, abs_one]
          exact zero_lt_one
        exact not_le_of_gt hlt hm
      | add x₁ x₂ _ _ h₁ h₂ =>
        rw [map_add, add_div]
        refine ⟨hhasSt_add h₁.1 h₂.1, fun q => ?_⟩
        obtain ⟨z₁, hz₁⟩ := h₁.2 q
        obtain ⟨z₂, hz₂⟩ := h₂.2 q
        exact ⟨z₁ + z₂, by rw [smul_add, ← hz₁, ← hz₂, hhint_add]⟩
      | smul q x _ hx =>
        rw [map_smul]
        refine ⟨?_, fun r => by rw [smul_smul]; exact hx.2 _⟩
        rw [Rat.smul_def, mul_div_assoc]
        exact hhasSt_smul q hx.1
    have hlift (r : ℝ) : ∃ z : Hy ℤ, hintToReal z = f (r / Real.log p.val) := by
      simpa using (hf (r / Real.log p.val)).2 1
    choose zv hzv using hlift
    have hinj : Function.Injective hintToReal := by
      intro a b hab
      obtain ⟨j', av, bv, hav, hbv⟩ := hy_pair_germ a b
      rw [← hav, ← hbv] at hab ⊢
      have h1 : germ j' (fun i => (av i : ℝ)) = germ j' (fun i => (bv i : ℝ)) := by
        simpa [hintToReal, hyMap_germ] using hab
      exact germ_eq.mpr ((germ_eq.mp h1).mono fun i hi => Int.cast_injective hi)
    let g : ℝ →+ Hy ℤ := {
      toFun := zv
      map_zero' := hinj (by rw [hzv, zero_div, map_zero, hhint_zero])
      map_add' := fun r₁ r₂ => hinj (by
        rw [hzv, add_div, map_add, ← hzv, ← hzv, hhint_add])
    }
    exact ⟨g, fun r => by
      change HasSt (hintToReal (zv r) / hnatToReal n) (r / Real.log p.val)
      rw [hzv]
      exact (hf _).1⟩
  exact Classical.epsilon_spec hex d

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05aOpClear

section V05bViaPrereqs

/-!
Milestone 1 helper (V05bViaPrereqs):
- `integral_iff_pay`, `integralAt_iff_pay`, `logHouse_eq_pay`
- `op_rat_exists_divAt` (reusing `V05aOpClear.{inv_bdd_finite_pc, qExponent_hasSt}` + `FR01OpCore`)
- `Tower.Flow.{flow_sends_shift, flow_shift_le, flowStable, flow_idx_shift_one}`
- `Board.{board_hot_one, board_hot_mul}`
- `Plate.{stamp_ram_eq_zero, plate_enf_eq, plate_integral_id, plateFlow, plateRate, plateCapacity}`

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsAccessProof

open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

/-! ## 1. `Op` Payload Characterizations & `op_rat_exists_divAt` -/

section OpPaySec

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S]

private theorem hy_abs_germ (j : ShelfModel.Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  rw [abs_eq_max_neg]
  change max (germ j f) (-(germ j f)) = germ j (fun k => max (f k) (-(f k)))
  have hneg : -(germ j f) = germ j (fun k => -(f k)) := hyMap_germ Neg.neg j f
  rw [hneg]
  exact hyMap₂_germ max j f (fun k => -(f k))

private theorem hy_std_two_pow (j : ShelfModel.Stage) (m : ℕ) :
    max (2 : Hy ℝ) |2| ^ m = germ j (fun _ => (2 : ℝ) ^ m) := by
  have hstd_pow : ∀ t : ℕ, std ((2 : ℝ) ^ t) = (2 : Hy ℝ) ^ t := by
    intro t
    induction t with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ s ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
  norm_num
  exact (hstd_pow m).symm.trans (germ_const j _).symm

private theorem diag_mul_coeff {α : Type} [Fintype α] [DecidableEq α]
    (c : K) (M : Matrix α α (MonoidAlgebra K G)) (i j : α) (g : G) :
    ((Matrix.diagonal (fun _ : α => MonoidAlgebra.single (1 : G) c) * M) i j).coeff g =
      c * (M i j).coeff g := by
  rw [Matrix.diagonal_mul]
  have h1 : MonoidAlgebra.single (1 : G) c = c • (1 : MonoidAlgebra K G) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_smul]
  exact smul_eq_mul c ((M i j).coeff g)

theorem integral_iff_pay {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.Integral ↔ ∀ᶠ k in base r.stage, ∀ i j g, IsIntegral ℤ ((av k i j).coeff g) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  exact ⟨fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, IsIntegral ℤ ((A i j).coeff g))
            pm.choose_spec.choose_spec ha h,
         fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, IsIntegral ℤ ((A i j).coeff g))
            ha pm.choose_spec.choose_spec h⟩

theorem integralAt_iff_pay {p : Nat.Primes} (v : FinEmb K p) {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.IntegralAt v ↔
      letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ᶠ k in base r.stage, ∀ i j g, ‖v ((av k i j).coeff g)‖ ≤ 1 := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  exact ⟨fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1)
            pm.choose_spec.choose_spec ha h,
         fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1)
            ha pm.choose_spec.choose_spec h⟩

theorem logHouse_eq_pay [NumberField K] {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.logHouse = germ r.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((av k i j).coeff g)‖ ≤ Real.exp c}) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  let jt := pm.choose.stage.joint r.stage
  let q1 := Reidx.grow (Stage.le_joint_left pm.choose.stage r.stage)
  let q2 := Reidx.grow (Stage.le_joint_right pm.choose.stage r.stage)
  have h1 := (pay_reidx q1 pm.choose_spec.choose).trans (pm.choose_spec.choose_spec.trans ha.symm)
  have h2 := h1.trans (pay_reidx q2 av).symm
  have heq : ∀ᶠ k in base jt,
      (D.mk _ (pm.choose_spec.choose (q1 k)) : NSA.GermKit.D) = D.mk _ (av (q2 k)) :=
    geq.mp h2
  have hgl : germ pm.choose.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K),
        ‖v ((pm.choose_spec.choose k i j).coeff g)‖ ≤ Real.exp c}) =
      germ jt (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K),
        ‖v ((pm.choose_spec.choose (q1 k) i j).coeff g)‖ ≤ Real.exp c}) :=
    (germ_reidx q1 _).symm
  have hgr : germ r.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((av k i j).coeff g)‖ ≤ Real.exp c}) =
      germ jt (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((av (q2 k) i j).coeff g)‖ ≤ Real.exp c}) :=
    (germ_reidx q2 _).symm
  change germ pm.choose.stage _ = germ r.stage _
  rw [hgl, hgr]
  have hidx_eq : ∀ᶠ k in base jt, pm.choose (q1 k) = r (q2 k) :=
    ((pm.choose.comp q1).eqv.and (r.comp q2).eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  refine germ_eq.mpr ((heq.and hidx_eq).mono fun k ⟨hk, hi⟩ => ?_)
  have haux : ∀ (i j : Sample)
      (a : Matrix ((obj_single_tok S).choose_spec.choose i)
          ((obj_single_tok S).choose_spec.choose i) (MonoidAlgebra K G))
      (b : Matrix ((obj_single_tok S).choose_spec.choose j)
          ((obj_single_tok S).choose_spec.choose j) (MonoidAlgebra K G)),
      i = j →
      (D.mk _ a : NSA.GermKit.D) = D.mk _ b →
      sInf {c : ℝ | 0 ≤ c ∧ ∀ p q g (v : Arch K), ‖v ((a p q).coeff g)‖ ≤ Real.exp c} =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ p q g (v : Arch K), ‖v ((b p q).coeff g)‖ ≤ Real.exp c} := by
    rintro i _ a b rfl hab
    have : a = b := dyn_inj hab
    rw [this]
  exact haux _ _ _ _ hi hk

private theorem much_two_one_ev_gt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    {j : ShelfModel.Stage} {nv : Sample → ℕ} (hnv : germ j nv = n) (m : ℕ) :
    ∀ᶠ k in base j, (2 : ℝ) ^ m < (nv k : ℝ) := by
  by_contra hc
  apply hn
  refine ⟨m, ?_⟩
  have hnat_eq : hnatToReal n = germ j (fun k => (nv k : ℝ)) := by
    rw [← hnv, hnatToReal, hyMap_germ]
  have hev : ∀ᶠ k in base j, (nv k : ℝ) ≤ (2 : ℝ) ^ m := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
      le_or_gt (nv k : ℝ) ((2 : ℝ) ^ m)) with h | h
    · exact h
    · exact absurd h hc
  have h0 : (0 : Hy ℝ) ≤ hnatToReal n := by
    rw [hnat_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr (Eventually.of_forall fun k => Nat.cast_nonneg _)
  rw [abs_of_nonneg h0, abs_one, mul_one, hy_std_two_pow j m, hnat_eq]
  exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hev

private theorem qExponent_ev_gt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ)
    {j : ShelfModel.Stage} {nv : Sample → ℕ} {qv : Sample → ℤ}
    (hnv : germ j nv = n) (hqv : germ j qv = Op.qExponent n p d) :
    ∀ᶠ k in base j, (d - 1 / 2) / Real.log (p.val : ℝ) * (nv k : ℝ) < (qv k : ℝ) := by
  have hlogp_pos : 0 < Real.log (p.val : ℝ) :=
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  by_contra hc
  have hle_ev : ∀ᶠ k in base j,
      (qv k : ℝ) ≤ (d - 1 / 2) / Real.log (p.val : ℝ) * (nv k : ℝ) := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k =>
      le_or_gt (qv k : ℝ) ((d - 1 / 2) / Real.log (p.val : ℝ) * (nv k : ℝ))) with h | h
    · exact h
    · exact absurd h hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * Real.log (p.val : ℝ) < (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (inv_pos.mpr (by linarith [hlogp_pos] : (0 : ℝ) < 2 * Real.log (p.val : ℝ) + 1))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    rw [inv_pow] at hm
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹) hm
    rw [inv_inv, inv_inv] at hinv
    exact ⟨m, by linarith⟩
  apply qExponent_hasSt hn p d
  refine ⟨m, ?_⟩
  have hgap : ∀ᶠ k in base j,
      1 ≤ (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| := by
    filter_upwards [hle_ev, much_two_one_ev_gt hn hnv 0] with k hk hnk
    have hnpos : (0 : ℝ) < (nv k : ℝ) := by
      have : (1 : ℝ) < (nv k : ℝ) := by simpa using hnk
      linarith
    have hdiv : (qv k : ℝ) / (nv k : ℝ) ≤ (d - 1 / 2) / Real.log (p.val : ℝ) :=
      (div_le_iff₀ hnpos).mpr hk
    have hsub : (2 * Real.log (p.val : ℝ))⁻¹ ≤
        d / Real.log (p.val : ℝ) - (qv k : ℝ) / (nv k : ℝ) := by
      have heq : d / Real.log (p.val : ℝ) - (d - 1 / 2) / Real.log (p.val : ℝ) =
          (2 * Real.log (p.val : ℝ))⁻¹ := by
        field_simp [hlogp_pos.ne']; ring
      linarith
    have habs : (2 * Real.log (p.val : ℝ))⁻¹ ≤
        |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| :=
      hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    calc (1 : ℝ) = (2 * Real.log (p.val : ℝ)) * (2 * Real.log (p.val : ℝ))⁻¹ :=
            (mul_inv_cancel₀ (by linarith [hlogp_pos])).symm
      _ ≤ (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)| :=
            mul_le_mul hm.le habs (by positivity) (by positivity)
  have hq_eq : hintToReal (Op.qExponent n p d) = germ j (fun k => (qv k : ℝ)) := by
    rw [← hqv, hintToReal, hyMap_germ]
  have hn_eq : hnatToReal n = germ j (fun k => (nv k : ℝ)) := by
    rw [← hnv, hnatToReal, hyMap_germ]
  rw [abs_one, hy_std_two_pow j m, hq_eq, hn_eq,
    show (EmbedStd.up (d / Real.log (p.val : ℝ)) : Hy ℝ) = germ j (fun _ => d / Real.log (p.val : ℝ)) from
      (germ_const j _).symm,
    show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j _).symm]
  have hdiv : germ j (fun k => (qv k : ℝ)) / germ j (fun k => (nv k : ℝ)) =
      germ j (fun k => (qv k : ℝ) / (nv k : ℝ)) := hyMap₂_germ (· / ·) j _ _
  have hsub : germ j (fun k => (qv k : ℝ) / (nv k : ℝ)) - germ j (fun _ => d / Real.log (p.val : ℝ)) =
      germ j (fun k => (qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)) := hyMap₂_germ (· - ·) j _ _
  rw [hdiv, hsub, hy_abs_germ]
  have hmul := hyMap₂_germ (fun u v : ℝ => u * v) j (fun _ => (2 : ℝ) ^ m)
    (fun k => |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|)
  rw [show (germ j (fun _ => (2 : ℝ) ^ m)) *
      germ j (fun k => |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|) =
      germ j (fun k => (2 : ℝ) ^ m * |(qv k : ℝ) / (nv k : ℝ) - d / Real.log (p.val : ℝ)|) from hmul]
  exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mpr hgap

private theorem norm_le_one_of_isIntegral_int_pc' (p : ℕ) [Fact p.Prime] {x : PadicComplex p}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hmon, hroot⟩ := hx
  have hroot' : Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) x P = 0 := by
    have hhom : algebraMap ℤ (PadicComplex p) = Int.castRingHom (PadicComplex p) :=
      RingHom.ext fun _ => by simp
    rwa [← hhom]
  have hd : 0 < P.natDegree := by
    by_contra h0
    have hdeg : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [this] at hroot'
  have hint_le : ∀ z : ℤ, ‖(z : PadicComplex p)‖ ≤ 1 := fun z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => push_cast; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
    | pred n ih =>
      push_cast; rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using ih) (by simp))
  have hlead : Polynomial.eval₂ (Int.castRingHom (PadicComplex p)) x P =
      x ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
      map_one, one_mul, add_comm]
    simp only [Int.coe_castRingHom]
  have hsum_eq : x ^ P.natDegree =
      -(∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i) :=
    eq_neg_of_add_eq_zero_left (by rwa [← hlead])
  have hsum_le : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i‖ ≤
      ‖x‖ ^ (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff i : PadicComplex p)‖ * ‖x‖ ^ i
        ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right (hint_le _) (by positivity)
      _ = ‖x‖ ^ i := one_mul _
      _ ≤ ‖x‖ ^ (P.natDegree - 1) := pow_le_pow_right₀ hlt.le (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  have hsum_lt : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicComplex p) * x ^ i‖ <
      ‖x ^ P.natDegree‖ := by
    refine lt_of_le_of_lt hsum_le ?_
    rw [norm_pow]
    exact pow_lt_pow_right₀ hlt (Nat.sub_lt hd Nat.one_pos)
  rw [hsum_eq, norm_neg] at hsum_lt
  exact lt_irrefl _ hsum_lt

theorem op_rat_exists_divAt [NumberField K] [Nonempty S] {n : Hy ℕ} (hn : Fits S n)
    {A : Op S K G} (h : Op.Rat n A) (p : Nat.Primes) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ v : FinEmb K p, Op.DivAt n v (-d) A := by
  classical
  obtain ⟨x, hx, hxGood, hxAGood⟩ := h
  obtain ⟨mx, hmx⟩ := hxGood.bound
  let d : ℝ := (Module.finrank ℚ K : ℝ) * (2 : ℝ) ^ mx + 1
  have hd0 : 0 ≤ d := by positivity
  refine ⟨d, hd0, fun v => ?_⟩
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hlogp_pos : 0 < Real.log (p.val : ℝ) :=
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  let s0 : ShelfModel.Stage := (obj_single_tok S).choose
  let α : Sample → Type := (obj_single_tok S).choose_spec.choose
  have hStok : S.token = NSA.GermKit.g s0 α := (obj_single_tok S).choose_spec.choose_spec
  have hF : (FintObj S).token = NSA.GermKit.g s0 (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hStok]; rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g s0 (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hStok]; rfl
  obtain ⟨rf, fv0, hfv0⟩ := exists_pay ((tok_payload hS.idxFin).trans hF)
  obtain ⟨rd, dv0, hdv0⟩ := exists_pay ((tok_payload hS.idxDec).trans hD)
  obtain ⟨rx, dvx, xv0, _, hxv0, hsx0⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨rq, dvq, qsv0, _, hqsv0, hsq0⟩ :=
    op_scalar_pay (S := S) (G := G) (Op.qScalar (K := K) n p d)
  obtain ⟨rxa, xav0, hxav0⟩ := op_exists_pay (Op.scalar (S := S) (G := G) x * A)
  obtain ⟨rqa, qav0, hqav0⟩ := op_exists_pay (Op.qpow (S := S) (G := G) n p d * A)
  obtain ⟨jn, nv, hnv⟩ := hy_single_germ n
  obtain ⟨jq, qv, hqv⟩ := hy_single_germ (Op.qExponent n p d)
  obtain ⟨elem0⟩ := (inferInstance : Nonempty S)
  obtain ⟨re, ev0, _⟩ := exists_pay ((tok_payload elem0).trans hStok)
  let stA := (rf.stage.joint rd.stage).joint (rx.stage.joint rq.stage)
  let stB := (rxa.stage.joint rqa.stage).joint ((jn.joint jq).joint re.stage)
  let st := stA.joint stB
  let qf := Reidx.grow (le_trans (Stage.le_joint_left _ _) (le_trans (Stage.le_joint_left _ _) (Stage.le_joint_left stA stB)))
  let qd := Reidx.grow (le_trans (Stage.le_joint_right _ _) (le_trans (Stage.le_joint_left _ _) (Stage.le_joint_left stA stB)))
  let qx := Reidx.grow (le_trans (Stage.le_joint_left _ _) (le_trans (Stage.le_joint_right _ _) (Stage.le_joint_left stA stB)))
  let qq := Reidx.grow (le_trans (Stage.le_joint_right _ _) (le_trans (Stage.le_joint_right _ _) (Stage.le_joint_left stA stB)))
  let qxa := Reidx.grow (le_trans (Stage.le_joint_left _ _) (le_trans (Stage.le_joint_left _ _) (Stage.le_joint_right stA stB)))
  let qqa := Reidx.grow (le_trans (Stage.le_joint_right _ _) (le_trans (Stage.le_joint_left _ _) (Stage.le_joint_right stA stB)))
  let qn := Reidx.grow (le_trans (Stage.le_joint_left jn jq) (le_trans (Stage.le_joint_left _ _) (le_trans (Stage.le_joint_right _ _) (Stage.le_joint_right stA stB))))
  let qe := Reidx.grow (le_trans (Stage.le_joint_right jn jq) (le_trans (Stage.le_joint_left _ _) (le_trans (Stage.le_joint_right _ _) (Stage.le_joint_right stA stB))))
  let qr := Reidx.grow (le_trans (Stage.le_joint_right _ _) (le_trans (Stage.le_joint_right _ _) (Stage.le_joint_right stA stB)))
  let r : Reidx s0 := rf.comp qf
  have hre_f : pay r.stage (fun k => fv0 (qf k)) = payload hS.idxFin := (pay_reidx qf _).trans hfv0
  have h_eq_d : ∀ᶠ k in base r.stage, rd (qd k) = r k :=
    ((rd.comp qd).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have hx_eq_r : ∀ᶠ k in base r.stage, rx (qx k) = r k :=
    ((rx.comp qx).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have hq_eq_r : ∀ᶠ k in base r.stage, rq (qq k) = r k :=
    ((rq.comp qq).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have hxa_eq_r : ∀ᶠ k in base r.stage, rxa (qxa k) = r k :=
    ((rxa.comp qxa).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have hqa_eq_r : ∀ᶠ k in base r.stage, rqa (qqa k) = r k :=
    ((rqa.comp qqa).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  have he_eq_r : ∀ᶠ k in base r.stage, re (qr k) = r k :=
    ((re.comp qr).eqv.and r.eqv).mono fun _ ⟨e1, e2⟩ => e1.trans e2.symm
  let dv : ∀ k, DecidableEq (α (r k)) := fun k => Classical.decEq (α (r k))
  have hdv_pay : pay r.stage dv = payload hS.idxDec := by
    rw [← hdv0, ← pay_reidx qd dv0]
    refine geq.mpr (h_eq_d.mono fun k hk => ?_)
    have heq_t : ∀ (i j : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j)),
        i = j → (D.mk (DecidableEq (α i)) hi : NSA.GermKit.D) = D.mk (DecidableEq (α j)) hj := by
      rintro i _ hi hj rfl
      rw [Subsingleton.elim hi hj]
    exact heq_t _ _ _ _ hk.symm
  let xv (k : Sample) : K := xv0 (qx k)
  let qsv (k : Sample) : K := qsv0 (qq k)
  let mkDiag (c : Sample → K) (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra K G) :=
    letI := dv k
    Matrix.diagonal (fun _ : α (r k) => MonoidAlgebra.single (1 : G) (c k))
  have hdiag_pay (c0 : Sample → K) (rc : Reidx s0) (qc : Reidx rc.stage)
      (hstage : qc.stage = r.stage)
      (dvc : ∀ k, DecidableEq (α (rc k))) (hc_eq : ∀ᶠ k in base r.stage, rc (qc k) = r k)
      (hs : pay rc.stage (fun k => letI := dvc k;
        Matrix.diagonal (fun _ : α (rc k) => MonoidAlgebra.single (1 : G) (c0 k))) = payload
          (Op.scalar (S := S) (G := G) (germ rc.stage c0))) :
      pay r.stage (mkDiag (fun k => c0 (qc k))) =
        payload (Op.scalar (S := S) (G := G) (germ rc.stage c0)) := by
    rw [← hs, ← pay_reidx qc]
    have hst_eq : r.stage = qc.stage := hstage.symm
    have hEq : pay qc.stage (fun i => letI := dvc (qc i);
        Matrix.diagonal (fun _ : α (rc (qc i)) => MonoidAlgebra.single (1 : G) (c0 (qc i)))) =
      pay r.stage (fun i => letI := dvc (qc i);
        Matrix.diagonal (fun _ : α (rc (qc i)) => MonoidAlgebra.single (1 : G) (c0 (qc i)))) :=
      hst_eq ▸ rfl
    rw [hEq]
    refine geq.mpr (hc_eq.mono fun k hk => ?_)
    have htr : ∀ (i j : Sample) (hi : DecidableEq (α i)) (hj : DecidableEq (α j)) (c : K),
        i = j →
        (D.mk _ (letI := hj; Matrix.diagonal (fun _ : α j => MonoidAlgebra.single (1 : G) c)) :
          NSA.GermKit.D) =
        D.mk _ (letI := hi; Matrix.diagonal (fun _ : α i => MonoidAlgebra.single (1 : G) c)) := by
      rintro i _ hi hj c rfl
      rw [Subsingleton.elim hj hi]
    exact htr _ _ _ _ _ hk
  have hxv_pay : pay r.stage (mkDiag xv) = payload (Op.scalar (S := S) (K := K) (G := G) x) := by
    have := hdiag_pay xv0 rx qx rfl dvx hx_eq_r (by rwa [hxv0])
    rwa [hxv0] at this
  have hqsv_pay : pay r.stage (mkDiag qsv) =
      payload (Op.qpow (S := S) (K := K) (G := G) n p d) := by
    have := hdiag_pay qsv0 rq qq rfl dvq hq_eq_r (by rwa [hqsv0])
    rwa [hqsv0] at this
  let trMat (rm : Reidx s0) (qm : Reidx rm.stage)
      (mv : ∀ k, Matrix (α (rm k)) (α (rm k)) (MonoidAlgebra K G))
      (k : Sample) : Matrix (α (r k)) (α (r k)) (MonoidAlgebra K G) :=
    if hk : rm (qm k) = r k then
      Eq.rec (motive := fun j _ => Matrix (α j) (α j) (MonoidAlgebra K G)) (mv (qm k)) hk
    else 0
  have htr_pay (rm : Reidx s0) (qm : Reidx rm.stage) (hstage : qm.stage = r.stage)
      (mv : ∀ k, Matrix (α (rm k)) (α (rm k)) (MonoidAlgebra K G))
      {M : Op S K G} (hm : pay rm.stage mv = payload M)
      (heq_r : ∀ᶠ k in base r.stage, rm (qm k) = r k) :
      pay r.stage (trMat rm qm mv) = payload M := by
    rw [← hm, ← pay_reidx qm mv]
    have hst_eq : r.stage = qm.stage := hstage.symm
    have hEq : pay qm.stage (fun k => mv (qm k)) = pay r.stage (fun k => mv (qm k)) :=
      hst_eq ▸ rfl
    rw [hEq]
    refine geq.mpr (heq_r.mono fun k hk => ?_)
    have haux : ∀ (i j : Sample) (a : Matrix (α i) (α i) (MonoidAlgebra K G)) (h : i = j),
        (D.mk _ (Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra K G)) a h) :
          NSA.GermKit.D) = D.mk _ a := by
      rintro i _ a rfl; rfl
    have ht : trMat rm qm mv k =
        Eq.rec (motive := fun t _ => Matrix (α t) (α t) (MonoidAlgebra K G)) (mv (qm k)) hk := by
      simp only [trMat, dite_eq_left hk]
    dsimp only
    rw [ht]
    exact haux _ _ _ hk
  let xav := trMat rxa qxa xav0
  let qav := trMat rqa qqa qav0
  have hxav_pay : pay r.stage xav = payload (Op.scalar (S := S) (G := G) x * A) :=
    htr_pay rxa qxa rfl xav0 hxav0 hxa_eq_r
  have hqav_pay : pay r.stage qav = payload (Op.qpow (S := S) (G := G) n p d * A) :=
    htr_pay rqa qqa rfl qav0 hqav0 hqa_eq_r
  have hcomm : Op.scalar (S := S) (G := G) x * (Op.qpow (S := S) (G := G) n p d * A) =
      Op.qpow (S := S) (G := G) n p d * (Op.scalar (S := S) (G := G) x * A) := by
    rw [← mul_assoc, ← mul_assoc, scalar_commute x (Op.qpow n p d)]
  have hcomm_pay : ∀ᶠ k in base r.stage,
      ∀ i j g, xv k * (qav k i j).coeff g = qsv k * (xav k i j).coeff g := by
    have hl := op_mul_pay hre_f hdv_pay hxv_pay hqav_pay
    have hr := op_mul_pay hre_f hdv_pay hqsv_pay hxav_pay
    have hpe := pay_eq.mp (hl.trans ((congrArg payload hcomm).trans hr.symm))
    exact hpe.mono fun k hk i j g => by
      have hij := congrArg (fun M => (M i j).coeff g) hk
      letI : Fintype (α (r.run k)) := fv0 (qf k)
      letI : DecidableEq (α (r.run k)) := dv k
      exact (diag_mul_coeff (xv k) (qav k) i j g).symm.trans
        (hij.trans (diag_mul_coeff (qsv k) (xav k) i j g))
  have hne_ev : ∀ᶠ k in base r.stage, Nonempty (α (r k)) :=
    he_eq_r.mono fun k hk => ⟨hk ▸ ev0 (qr k)⟩
  have hx_ne : ∀ᶠ k in base r.stage, xv k ≠ 0 := by
    by_contra hc
    have hz : ∀ᶠ k in base r.stage, xv k = 0 := by
      rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun k => em (xv k = 0)) with h | h
      · exact h
      · exact absurd h hc
    apply hx
    have hxe : germ r.stage xv = x := (germ_reidx qx xv0).trans hxv0
    rw [← hxe, show (0 : Hy K) = germ r.stage (fun _ => (0 : K)) from (germ_const r.stage 0).symm]
    exact germ_eq.mpr hz
  have hx_int : ∀ᶠ k in base r.stage, IsIntegral ℤ (xv k) := by
    filter_upwards [(integral_iff_pay hxv_pay).mp hxGood.integral, hne_ev] with k hk ⟨i0⟩
    have h1 := hk i0 i0 1
    letI := dv k
    simpa [mkDiag] using h1
  have hx_arch : ∀ᶠ k in base r.stage, ∀ w : Arch K, ‖w (xv k)‖ ≤ Real.exp ((2 : ℝ) ^ mx * (nv (qn k) : ℝ)) := by
    rw [logHouse_eq_pay hxv_pay, hnatToReal, ← hnv, hyMap_germ, ← germ_reidx qn (fun k => (nv k : ℝ)),
      hy_std_two_pow r.stage mx] at hmx
    have hle_ev : ∀ᶠ k in base r.stage,
        |sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (w : Arch K), ‖w ((mkDiag xv k i j).coeff g)‖ ≤ Real.exp c}| ≤
        (2 : ℝ) ^ mx * |(nv (qn k) : ℝ)| := by
      have hm' := hmx
      rw [hy_abs_germ, hy_abs_germ] at hm'
      have hm'' : germ r.stage (fun k =>
          |sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (w : Arch K), ‖w ((mkDiag xv k i j).coeff g)‖ ≤ Real.exp c}|) ≤
          germ r.stage (fun k => (2 : ℝ) ^ mx) * germ r.stage (fun k => |(nv (qn k) : ℝ)|) := hm'
      have hmul := hyMap₂_germ (fun u v : ℝ => u * v) r.stage
        (fun _ => (2 : ℝ) ^ mx) (fun k => |(nv (qn k) : ℝ)|)
      rw [show germ r.stage (fun _ => (2 : ℝ) ^ mx) * germ r.stage (fun k => |(nv (qn k) : ℝ)|) =
          germ r.stage (fun k => (2 : ℝ) ^ mx * |(nv (qn k) : ℝ)|) from hmul] at hm''
      exact (hyPred₂_iff (fun a b : ℝ => a ≤ b)).mp hm''
    filter_upwards [hle_ev, hne_ev] with k hk ⟨i0⟩ w
    let Sset : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ i j g (w : Arch K), ‖w ((mkDiag xv k i j).coeff g)‖ ≤ Real.exp c}
    have hbdd_ne : Sset.Nonempty := by
      obtain ⟨c0, hc0⟩ := Finite.exists_le (fun u : Arch K => ‖u (xv k)‖)
      refine ⟨max c0 0, le_max_right _ _, fun i j g u => ?_⟩
      letI := dv k
      by_cases hij : i = j <;> by_cases hg : g = 1
      · subst hij; subst hg
        simp only [mkDiag, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single_apply, ite_true]
        linarith [hc0 u, le_max_left c0 0, Real.add_one_le_exp (max c0 0)]
      · subst hij
        simp only [mkDiag, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single_apply,
          ite_eq_right (Ne.symm hg), map_zero, norm_zero]
        exact Real.exp_nonneg _
      · simp only [mkDiag, Matrix.diagonal_apply_ne _ hij]
        change ‖u (0 : K)‖ ≤ Real.exp (max c0 0)
        rw [map_zero, norm_zero]; exact Real.exp_nonneg _
      · simp only [mkDiag, Matrix.diagonal_apply_ne _ hij]
        change ‖u (0 : K)‖ ≤ Real.exp (max c0 0)
        rw [map_zero, norm_zero]; exact Real.exp_nonneg _
    have hinf_le : sInf Sset ≤ (2 : ℝ) ^ mx * (nv (qn k) : ℝ) :=
      (le_abs_self _).trans (hk.trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _)]))
    by_contra hlt
    push Not at hlt
    have hpos_w : 0 < ‖w (xv k)‖ := lt_of_lt_of_le (Real.exp_pos _) hlt.le
    have hε : (2 : ℝ) ^ mx * (nv (qn k) : ℝ) < Real.log ‖w (xv k)‖ := by
      have := Real.log_lt_log (Real.exp_pos _) hlt
      rwa [Real.log_exp] at this
    have hlb : Real.log ‖w (xv k)‖ ≤ sInf Sset :=
      le_csInf hbdd_ne fun c hc => by
        have hwc := hc.2 i0 i0 1 w
        letI := dv k
        simp only [mkDiag, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single_apply, ite_true] at hwc
        have := Real.log_le_log hpos_w hwc
        rwa [Real.log_exp] at this
    linarith [hinf_le, hlb, hε]
  have hxa_int : ∀ᶠ k in base r.stage, ∀ i j g, ‖v ((xav k i j).coeff g)‖ ≤ 1 := by
    filter_upwards [(integral_iff_pay hxav_pay).mp hxAGood.integral] with k hk i j g
    exact norm_le_one_of_isIntegral_int_pc' p.val (by
      obtain ⟨P, hmon, hroot⟩ := hk i j g
      refine ⟨P, hmon, ?_⟩
      have h := congrArg v hroot; rw [map_zero] at h
      have hcomp : v.comp (algebraMap ℤ K) = algebraMap ℤ (PadicComplex p.val) := RingHom.ext_int _ _
      have hev := (Polynomial.hom_eval₂ P (algebraMap ℤ K) v ((xav k i j).coeff g)).symm
      rw [hcomp] at hev
      exact hev.trans h)
  have hqsv_eq : ∀ᶠ k in base r.stage, qsv k = ((p.val : ℕ) : K) ^ (qv (qe k)) := by
    have h1 : germ r.stage qsv = Op.qScalar (K := K) n p d := (germ_reidx qq qsv0).trans hqsv0
    have h2 : germ r.stage (fun k => ((p.val : ℕ) : K) ^ (qv (qe k))) = Op.qScalar (K := K) n p d := by
      unfold Op.qScalar
      rw [← hqv, ← germ_const r.stage p.val, ← germ_reidx qe qv]
      exact (hyMap₂_germ (fun (q : ℕ) (t : ℤ) => (q : K) ^ t) r.stage _ _).symm
    exact germ_eq.mp (h1.trans h2.symm)
  have hq_lb : ∀ᶠ k in base r.stage,
      (d - 1 / 2) / Real.log (p.val : ℝ) * (nv (qn k) : ℝ) < (qv (qe k) : ℝ) :=
    qExponent_ev_gt hn.large p d ((germ_reidx qn nv).trans hnv) ((germ_reidx qe qv).trans hqv)
  change Op.IntegralAt v (Op.qpow (S := S) (G := G) n p (-(-d)) * A)
  rw [neg_neg]
  refine (integralAt_iff_pay v hqav_pay).mpr ?_
  filter_upwards [hcomm_pay, hx_ne, hx_int, hx_arch, hxa_int, hqsv_eq, hq_lb,
      much_two_one_ev_gt hn.large ((germ_reidx qn nv).trans hnv) 0] with
    k hck hxn hxi hxa hxaI hqeq hqlb _ i j g
  have hqav_eq : (qav k i j).coeff g = qsv k * (xv k)⁻¹ * (xav k i j).coeff g := by
    have h := hck i j g
    field_simp [hxn] at h ⊢
    linear_combination h
  have hnorm_qsv : ‖v (qsv k)‖ = Real.exp (-(qv (qe k) : ℝ) * Real.log (p.val : ℝ)) := by
    rw [hqeq, map_zpow₀, norm_zpow, map_natCast]
    have hp_norm : ‖(p.val : PadicComplex p.val)‖ = (p.val : ℝ)⁻¹ := by
      have h1 : ‖(algebraMap ℚ_[p.val] (PadicComplex p.val) (p.val : ℚ_[p.val]))‖ =
          ‖(p.val : ℚ_[p.val])‖ := by rw [norm_algebraMap, norm_one, mul_one]
      rw [map_natCast] at h1
      exact h1.trans Padic.norm_p
    rw [hp_norm, inv_zpow, ← zpow_neg, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by exact_mod_cast p.property.pos)]
    congr 1; push_cast; ring
  have hnorm_inv : ‖v (xv k)⁻¹‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * ((2 : ℝ) ^ mx * (nv (qn k) : ℝ))) :=
    inv_bdd_finite_pc hxn hxi hxa p.val v
  have hnpos : 0 ≤ (nv (qn k) : ℝ) := Nat.cast_nonneg _
  have hexp_le : -(qv (qe k) : ℝ) * Real.log (p.val : ℝ) +
      (Module.finrank ℚ K : ℝ) * ((2 : ℝ) ^ mx * (nv (qn k) : ℝ)) ≤ 0 := by
    have h1 : (d - 1 / 2) * (nv (qn k) : ℝ) < (qv (qe k) : ℝ) * Real.log (p.val : ℝ) := by
      have := mul_lt_mul_of_pos_right hqlb hlogp_pos
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hlogp_pos.ne'] at this
    dsimp only [d] at h1
    nlinarith
  rw [hqav_eq, map_mul, map_mul, norm_mul, norm_mul, hnorm_qsv]
  calc Real.exp (-(qv (qe k) : ℝ) * Real.log (p.val : ℝ)) * ‖v (xv k)⁻¹‖ * ‖v ((xav k i j).coeff g)‖
      ≤ Real.exp (-(qv (qe k) : ℝ) * Real.log (p.val : ℝ)) *
          Real.exp ((Module.finrank ℚ K : ℝ) * ((2 : ℝ) ^ mx * (nv (qn k) : ℝ))) * 1 := by
        refine mul_le_mul ?_ (hxaI i j g) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm_inv (Real.exp_nonneg _)
    _ = Real.exp (-(qv (qe k) : ℝ) * Real.log (p.val : ℝ) +
          (Module.finrank ℚ K : ℝ) * ((2 : ℝ) ^ mx * (nv (qn k) : ℝ))) := by
        rw [mul_one, ← Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
    _ = 1 := Real.exp_zero

end OpPaySec

/-! ## 2. `Tower.Flow` Helpers -/

section FlowHelpers
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

variable {H : Conjectures.Bsd.ShaAvImpossibleV1.Stage} {M : H.Motion} {T : Tower M}

theorem flow_sends_shift (F : T.Flow) (x : ℝ) (L : T.Lat) :
    (F.act x).Sends L (F.shift x L) :=
  (F.iso x).sends L

theorem flow_shift_le (F : T.Flow) {x : ℝ} {L K : T.Lat} :
    F.shift x L ≤ K ↔ (F.act x).Sends L K :=
  (F.iso x).lat_le

def flowStable (F : T.Flow) (U : T.Sub) : Prop :=
  ∀ x : ℝ, (F.act x).Carries U U

theorem flow_shift_zero (F : T.Flow) (L : T.Lat) : F.shift 0 L = L := by
  apply Tower.Lat.ext; intro y
  change F.act (-0) y ∈ L ↔ y ∈ L
  rw [neg_zero, F.zero]; rfl

theorem flow_shift_add (F : T.Flow) (x y : ℝ) (L : T.Lat) :
    F.shift (x + y) L = F.shift x (F.shift y L) := by
  apply Tower.Lat.ext; intro z
  change F.act (-(x + y)) z ∈ L ↔ F.act (-y) (F.act (-x) z) ∈ L
  rw [add_comm x y, neg_add, F.add]; rfl

theorem flow_shift_down (F : T.Flow) (x : ℝ) (L : T.Lat) (s : ℝ) :
    F.shift x (L.down s) = (F.shift x L).down s :=
  (F.iso x).lat_down ..

theorem flow_idx_shift_one (F : T.Flow) {U : T.Sub} (h : flowStable F U) (L : T.Lat) :
    U.idx L (F.shift 1 L) = F.response U := by
  have idx_shift_self (x : ℝ) (L₁ L₂ : T.Lat) :
      U.idx (F.shift x L₁) (F.shift x L₂) = U.idx L₁ L₂ := by
    have hs : (F.iso x).sub U = U := (F.iso x).sub_eq (h x) (h (-x))
    simpa only [hs, Tower.Flow.shift] using (F.iso x).idx_sub U L₁ L₂
  have h1 := U.idx_add L 0 (F.shift 1 L)
  have h2 := U.idx_add 0 (F.shift 1 0) (F.shift 1 L)
  have h3 := idx_shift_self 1 0 L
  have h4 := U.idx_comm 0 L
  have hr : F.response U = U.idx 0 (F.shift 1 0) := rfl
  linarith

end FlowHelpers

/-! ## 3. `Board` and `Plate` Helpers -/

section PlateHelpers
open Conjectures.Bsd.ShaAvArenaV2 (Script)

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

theorem stamp_ram_eq_zero (s : Stamp) {q : Nat.Primes} (hu : Unram D.K q) :
    s.ram D q = 0 := by
  letI := D.field; letI := D.numberField
  unfold Stamp.ram
  rw [diffLog_eq_zero_of_unram D.K hu]
  simp

theorem plate_enf_eq (P : Plate D W s) {u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K}
    (hu : Unram D.K u.1) : P.enf u = P.base u := by
  have h0 : s.ram D u.1 = 0 := stamp_ram_eq_zero s hu
  have hle : P.enf u ≤ P.base u := by
    have hr := P.ram u
    rw [h0, Tower.Lat.down_zero] at hr
    exact hr
  exact le_antisymm hle (P.le_enf u)

theorem plate_integral_id (P : Plate D W s) {w w' : ℝ} (h : w ≤ w') :
    (P.can w).Integral (P.can w') P.obj.id := by
  have hf := P.fee_id w w'
  have hm : max (w - w') 0 = 0 := max_eq_right (sub_nonpos.mpr h)
  rw [hm, zero_mul] at hf
  exact hf

theorem board_hot_one (P : Board D W s)
    (h1 : scriptBopRat D 1) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) :
    P.hot u 1 = 1 := by
  apply (P.sync h1 0 0 u).unique
  rw [P.act_one]
  exact ((P.can 0).spec_id u).sync

theorem board_hot_mul (P : Board D W s) {T U : D.Bop}
    (hT : scriptBopRat D T) (hU : scriptBopRat D U) (hTU : scriptBopRat D (T * U))
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) :
    P.hot u (T * U) = P.hot u T * P.hot u U := by
  apply (P.sync hTU 0 0 u).unique
  rw [P.act_mul hT hU]
  exact (P.sync hT 0 0 u).comp (P.sync hU 0 0 u)

theorem plate_flow_exists (P : Plate D W s)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) :
    ∃ F : (P.loc u).Flow, (∀ d, F.act d = P.power u d) ∧
      F.response (P.red u ⊤) = s.rate * AR.len (⊤ : P.obj.Cut) :=
  P.calibrated.eq u

def plateFlow (P : Plate D W s)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) : (P.loc u).Flow :=
  (plate_flow_exists P u).choose

theorem plateFlow_act (P : Plate D W s)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) (d : ℝ) :
    (plateFlow P u).act d = P.power u d :=
  (plate_flow_exists P u).choose_spec.1 d

def plateRate (P : Plate D W s)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) (X : P.obj.Cut) : ℝ :=
  (plateFlow P u).response (P.red u X)

def plateCapacity (P : Plate D W s) : ℝ := s.rate * P.obj.vol

end PlateHelpers

end Conjectures.Bsd.ShaOpsAccessProof

end
end V05bViaPrereqs
