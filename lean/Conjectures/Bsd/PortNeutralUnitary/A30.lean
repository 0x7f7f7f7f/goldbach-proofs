import Conjectures.Bsd.PortNeutralUnitary.A29

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.ArrCont.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Filter Conjectures.Bsd.SeedC03.Sheet.Ob.Hom
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Topology
variable {C : Sheet} [C.Length] {X Y Z : C.Ob} {U V : C.Cut} {f g f' g' : C.Arr}
namespace Arr

lemma dist_eq (p : f.Par g) : dist f g = len (f - g) := by
  rw [dist_eq_graph p, dist_graph p]
  ring

lemma dist_zero (h : (Sheet.Arr.On f X Y)) : dist f (X.zero Y) = len f := by
  have p : f.Par (X.zero Y) := ⟨h.src,h.tgt⟩
  have : f - X.zero Y = f := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p]; simp
  rw [dist_eq p, this]

lemma dist_comp_right_le (p : f.Par f') (g : C.Arr) :
    dist ((Sheet.Arr.comp f g)) ((Sheet.Arr.comp f' g)) ≤ dist f f' := by
  have : (Sheet.Arr.comp ((f - f')) g) = (Sheet.Arr.comp f g) - (Sheet.Arr.comp f' g) := add_comp (show f.Par (-f') from p) g
  rw [dist_eq (show ((Sheet.Arr.comp f g)).Par ((Sheet.Arr.comp f' g)) from ⟨rfl,p.tgt⟩), ← this, dist_eq p]
  apply len_comp_le_left

lemma dist_comp_left_le (f : C.Arr) (q : g.Par g') :
    dist ((Sheet.Arr.comp f g)) ((Sheet.Arr.comp f g')) ≤ dist g g' := by
  have : (Sheet.Arr.comp f ((g - g'))) = (Sheet.Arr.comp f g) - (Sheet.Arr.comp f g') := by
    change (Sheet.Arr.comp f ((g + -g'))) = (Sheet.Arr.comp f g) + -((Sheet.Arr.comp f g'))
    rw [comp_add f (show g.Par (-g') from q), comp_neg]
  rw [dist_eq (show ((Sheet.Arr.comp f g)).Par ((Sheet.Arr.comp f g')) from ⟨q.src,rfl⟩), ← this, dist_eq q]
  apply len_comp_le_right

lemma dist_comp_le (p : f.Par f') (q : g.Par g') :
    dist ((Sheet.Arr.comp f g)) ((Sheet.Arr.comp f' g')) ≤ dist f f' + dist g g' :=
  (dist_triangle _ _ _).trans (add_le_add (dist_comp_right_le p g) (dist_comp_left_le f' q))

lemma dist_add_le (p : f.Par f') (q : g.Par g') :
    dist (f + g) (f' + g') ≤ dist f f' + dist g g' := by
  have p' : (f + g).Par (f' + g') := ⟨p.src,p.tgt⟩
  have aux (a b : C.Arr) (x) : (a + b) x = a x + a.tgt.id (b (a.src.id x)) := rfl
  have : (f + g) - (f' + g') = (f - f') + (g - g') := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p', aux, aux, aux, sub_apply p, sub_apply q, map_sub,
      src_sub, tgt_sub, p.src, p.tgt]
    exact add_sub_add_comm ..
  rw [dist_eq p', this, dist_eq p, dist_eq q]
  apply len_add_le

lemma dist_neg (p : f.Par f') : dist (-f) (-f') = dist f f' := by
  have p' : (-f).Par (-f') := ⟨p.src,p.tgt⟩
  have : -f - -f' = -(f - f') := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p', neg_apply, neg_apply, neg_apply, sub_apply p, neg_sub_neg, neg_sub]
  rw [dist_eq p', this, len_neg, dist_eq p]

lemma dist_sub_le (p : f.Par f') (q : g.Par g') :
    dist (f - g) (f' - g') ≤ dist f f' + dist g g' := by
  rw [← dist_neg q]
  exact dist_add_le p ⟨q.src,q.tgt⟩

private lemma gap_le_dist (p : f.Par g) (h : U ≤ f.src.full)
    (ha : ∀ x ∈ U, f x = g x → x ∈ V) :
    gap U V ≤ dist f g := by
  have h' : U ⊓ (f-g).ker ≤ V := by
    rintro x ⟨hx,hx'⟩
    have := (mem_ker.mp hx').2
    rw [sub_apply p, Base.sub_eq_zero] at this
    exact ha _ hx this
  calc
    _ ≤ gap U (U ⊓ (f-g).ker) := gap_anti_right _ h'
    _ = gap U (f-g).ker := by rw [gap_eq, gap_eq, ← inf_assoc, inf_idem]
    _ ≤ gap (f-g).src.full (f-g).ker := gap_mono_left h _
    _ = _ := by
      rw [gap_eq, inf_of_le_right (ker_le_full _), dist_eq p, Ob.len_full]
      exact sub_eq_iff_eq_add.mpr (f-g).len_add_ker.symm

lemma gap_map_le_dist (p : f.Par g) (U) : gap (f.map U) (g.map U) ≤ dist f g := by
  rw [← f.map_inf_src, f.gap_map inf_le_right]
  refine gap_le_dist p inf_le_right (fun x hx e ↦ mem_comap.mpr ⟨hx.2, ?_⟩)
  rw [e]
  exact g.mem_map_of_mem hx.1

lemma gap_comap_le_dist (p : f.Par g) (U) : gap (f.comap U) (g.comap U) ≤ dist f g := by
  refine gap_le_dist p (comap_le_full ..) ?_
  intro x hx e
  rw [Arr.mem_comap, ← e, ← p.src]
  exact hx

lemma dist_map_le_double (p : f.Par g) (U) :
    dist (f.map U) (g.map U) ≤ 2 * dist f g := by
  rw [two_mul]
  exact add_le_add (gap_map_le_dist p U) ((gap_map_le_dist p.symm U).trans_eq (dist_comm _ _))

lemma dist_map_le_add (p : f.Par g) (U V) :
    dist (f.map U) (g.map V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ _ _).trans (add_le_add (dist_map_le_double p U) (g.dist_map_le U V))

lemma dist_comap_le_double (p : f.Par g) (U) :
    dist (f.comap U) (g.comap U) ≤ 2 * dist f g := by
  rw [two_mul]
  exact add_le_add (gap_comap_le_dist p U) ((gap_comap_le_dist p.symm U).trans_eq (dist_comm _ _))

lemma dist_comap_le_add (p : f.Par g) (U V) :
    dist (f.comap U) (g.comap V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ _ _).trans (add_le_add (dist_comap_le_double p U) (g.dist_comap_le U V))

lemma continuous_of_dist_bound {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {u : α → β} (d : α → α → ℝ) (hc : ∀ x, Continuous (d x)) (hz : ∀ x, d x x = 0)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ d x y) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (h x) ?_)
  simpa only [hz] using (hc x).tendsto x

private lemma cont2 {op : C.Arr → C.Arr → C.Arr}
    (h : ∀ {f f' g g' : C.Arr}, f.Par f' → g.Par g' →
      dist (op f g) (op f' g') ≤ dist f f' + dist g g') :
    Continuous fun p : C.Arr × C.Arr ↦ op p.1 p.2 := by
  refine continuous_of_dist_bound (fun x y ↦ dist y.1 x.1 + dist y.2 x.2)
    (by fun_prop) (by simp) (fun x ↦ ?_)
  filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
    (continuous_snd.tendsto x).eventually (eventually_par _)] with _ hf hg using h hf hg

instance : ContinuousAdd C.Arr := ⟨cont2 dist_add_le⟩

instance : ContinuousSub C.Arr := ⟨cont2 dist_sub_le⟩

instance : ContinuousNeg C.Arr :=
  ⟨continuous_of_dist_bound (fun x y ↦ dist y x) (by fun_prop) (fun x ↦ dist_self _)
    (fun x ↦ (eventually_par x).mono fun _ p ↦ (dist_neg p).le)⟩

lemma continuous_comp :
    Continuous fun x : C.Arr × C.Arr ↦ (Sheet.Arr.comp x.1 x.2) := cont2 dist_comp_le

private lemma contcut {op : C.Arr → C.Cut → C.Cut}
    (h : ∀ {f g : C.Arr}, f.Par g → ∀ U V,
      dist (op f U) (op g V) ≤ 2 * dist f g + dist U V) :
    Continuous fun p : C.Arr × C.Cut ↦ op p.1 p.2 :=
  continuous_of_dist_bound (fun x y ↦ 2 * dist y.1 x.1 + dist y.2 x.2)
    (by fun_prop) (by simp) (fun x ↦ ((continuous_fst.tendsto x).eventually
      (eventually_par _)).mono fun _ p ↦ h p _ _)

lemma continuous_map₂ :
    Continuous fun x : C.Arr × C.Cut ↦ x.1.map x.2 := contcut dist_map_le_add

lemma continuous_comap₂ :
    Continuous fun x : C.Arr × C.Cut ↦ x.1.comap x.2 := contcut dist_comap_le_add

lemma continuous_of_par {α : Type*} [TopologicalSpace α] {u : C.Arr → α}
    (h : ∀ {f g : C.Arr}, f.Par g → u f = u g) : Continuous u :=
  continuous_iff_continuousAt.mpr fun f ↦ tendsto_const_nhds.congr'
    ((eventually_par f).mono fun _ p ↦ (h p).symm)

lemma continuous_ker : Continuous (ker : C.Arr → _) := by
  change Continuous (fun f : C.Arr ↦ f.comap ⊥)
  exact continuous_comap₂.comp (continuous_id.prodMk continuous_const)

lemma continuous_im : Continuous (im : C.Arr → _) := by
  change Continuous (fun f : C.Arr ↦ f.map f.src.full)
  exact continuous_map₂.comp (continuous_id.prodMk
    (continuous_of_par <| fun p ↦ congrArg Ob.full p.src))

instance : ContinuousLen C.Arr := ⟨(continuous_len (L := C.Cut)).comp continuous_im⟩

lemma continuous_src [TopologicalSpace C.Ob] : Continuous (src : C.Arr → _) :=
  continuous_of_par fun p ↦ p.src

lemma continuous_tgt [TopologicalSpace C.Ob] : Continuous (tgt : C.Arr → _) :=
  continuous_of_par fun p ↦ p.tgt

private lemma cont_pairAux {u : C.Arr × C.Arr → C.Arr}
    (h : ∀ x y, x.1.Par y.1 → x.2.Par y.2 → u x = u y) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
    (continuous_snd.tendsto x).eventually (eventually_par _)] with y hf hg using
    (h y x hf hg).symm

lemma continuous_pair :
    Continuous fun x : C.Arr × C.Arr ↦ x.1.pair x.2 :=
  (continuous_comp.comp ((cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.inl hf.tgt hg.tgt).prodMk continuous_fst)).add
  (continuous_comp.comp ((cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.inr hf.tgt hg.tgt).prodMk continuous_snd))

private lemma cont_lr :
    Continuous fun x : C.Arr × C.Arr ↦
      ((Sheet.Arr.comp x.1 (x.1.src.fst x.2.src)), (Sheet.Arr.comp x.2 (x.1.src.snd x.2.src))) :=
  (continuous_comp.comp (continuous_fst.prodMk (cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.fst hf.src hg.src))).prodMk
  (continuous_comp.comp (continuous_snd.prodMk (cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.snd hf.src hg.src)))

lemma continuous_copair :
    Continuous fun x : C.Arr × C.Arr ↦ x.1.copair x.2 :=
  continuous_add.comp cont_lr

lemma continuous_plus :
    Continuous fun x : C.Arr × C.Arr ↦ (Sheet.HasPlus.plus x.1 x.2) :=
  continuous_pair.comp cont_lr

lemma tendsto_iff {ι : Type*} {u : ι → C.Arr} {l : Filter ι} {a : C.Arr} :
    Tendsto u l (𝓝 a) ↔
    (∀ᶠ i in l, (u i).Par a) ∧ Tendsto (fun i ↦ (u i).graph) l (𝓝 a.graph) := by
  refine ⟨fun h ↦ ⟨h.eventually (eventually_par _), (continuous_graph.tendsto _).comp h⟩, ?_⟩
  rintro ⟨h,g⟩
  rw [tendsto_iff_dist_tendsto_zero] at g ⊢
  have ht := g.div_const 2
  rw [zero_div] at ht
  exact ht.congr' (h.mono fun _ p ↦ (dist_eq_graph p).symm)
end Arr

lemma Ob.isClosed_isGraph [C.Ranked] (X Y : C.Ob) :
    IsClosed {U | X.IsGraph Y U} := by
  have h := (isClosed_le continuous_id (continuous_const (y := ((Sheet.HasPlus.plus X Y)).full))).inter
    ((isClosed_eq (X.fst Y).continuous_map (continuous_const (y := X.full))).inter
      (isClosed_eq (X.inr Y).continuous_comap (continuous_const (y := ⊥))))
  convert h using 1
  ext
  exact ⟨fun h ↦ ⟨h.le_full,h.total,h.single⟩, fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩

lemma Ob.isComplete_isGraph [C.Complete] (X Y : C.Ob) :
    IsComplete {U | X.IsGraph Y U} :=
  Cut.isComplete ⟨_, fun _ h ↦ Ob.IsGraph.le_full h⟩ (X.isClosed_isGraph Y)

instance [C.Complete] : CompleteSpace C.Arr where
  complete {l} hl := by
    obtain ⟨hne,h⟩ := Metric.cauchy_iff.mp hl
    obtain ⟨t,ht,ht'⟩ := h 1 zero_lt_one
    obtain ⟨f,hf⟩ := Filter.nonempty_of_mem ht
    have hp : ∀ᶠ g in l, (Sheet.Arr.On g f.src f.tgt) :=
      eventually_of_mem ht fun g hg ↦ Arr.par_of_dist_lt (ht' g hg f hf)
    obtain ⟨U,hU,lim⟩ := Ob.isComplete_isGraph f.src f.tgt _
      (hl.map Arr.lipschitz_graph.uniformContinuous)
      (le_principal_iff.mpr (hp.mono fun _ h ↦ h.isGraph))
    obtain ⟨g,hg,rfl⟩ := Ob.isGraph_iff.mp hU
    exact ⟨g, tendsto_id'.mp (Arr.tendsto_iff.mpr ⟨hp.mono (fun _ h ↦ h.par hg), lim⟩)⟩
namespace Ob.Hom

instance [C.Complete] : CompleteSpace (X.Hom Y) :=
  isometry_arr.isUniformInducing.completeSpace
    isClosedEmbedding_arr.isClosed_range.isComplete

instance : ContinuousAdd (X.Hom Y) where
  continuous_add := isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    ((continuous_arr.comp continuous_fst).add (continuous_arr.comp continuous_snd))

instance : ContinuousNeg (X.Hom Y) where
  continuous_neg := isClosedEmbedding_arr.isInducing.continuous_iff.mpr continuous_arr.neg

instance : IsTopologicalAddGroup (X.Hom Y) where

lemma continuous_comp :
    Continuous fun p : Y.Hom Z × X.Hom Y ↦ p.1.comp p.2 :=
  isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (Arr.continuous_comp.comp
      ((continuous_arr.comp continuous_fst).prodMk (continuous_arr.comp continuous_snd)))

instance : IsTopologicalRing (X.Hom X) where
  continuous_mul := continuous_comp

lemma dist_zero (f : X.Hom Y) : dist f 0 = len f.arr := Arr.dist_zero f.on

lemma dist_eq (f g : X.Hom Y) : dist f g = len (f - g).arr := Arr.dist_eq (f.par g)
end Ob.Hom
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.ProjectorDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
variable {C : Sheet}

structure Proj (p : C.Arr) (X : C.Ob) : Prop extends p.On X X where
  idem : (Sheet.Arr.comp p p) = p

structure ProjOn (p : C.Arr) (X : C.Ob) (U : C.Cut) : Prop extends p.Proj X where
  im : p.im = U

def rest (p : C.Arr) : C.Arr := p.src.id - p

def sign (p : C.Arr) : C.Arr := p.src.id - (p + p)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
end
end
end

-- Cat.Projector.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob
variable {C : Sheet} {p q f : C.Arr} {X Y : C.Ob} {U V : C.Cut} {x : C.El}
namespace Arr

theorem proj_iff : p.Proj X ↔ ((Sheet.Arr.On p X X)) ∧ (Sheet.Arr.comp p p) = p :=
  ⟨fun h => ⟨h.toOn, h.idem⟩, fun h => ⟨h.1, h.2⟩⟩

theorem projOn_iff :
    p.ProjOn X U ↔ (p.src = X ∧ p.tgt = X) ∧ (Sheet.Arr.comp p p) = p ∧ p.im = U :=
  ⟨fun h => ⟨⟨h.src, h.tgt⟩, h.idem, h.im⟩,
   fun h => ⟨⟨⟨h.1.1, h.1.2⟩, h.2.1⟩, h.2.2⟩⟩

@[simp] theorem src_rest (p : C.Arr) : (p.rest).src = p.src := rfl

@[simp] theorem tgt_rest (p : C.Arr) : (p.rest).tgt = p.src := rfl

@[simp] theorem src_sign (p : C.Arr) : (p.sign).src = p.src := rfl

@[simp] theorem tgt_sign (p : C.Arr) : (p.sign).tgt = p.src := rfl

theorem On.rest (hp : (Sheet.Arr.On p X X)) : (Sheet.Arr.On p.rest X X) := by exact on_iff.mpr ⟨Eq.trans (src_rest p) (on_iff.mp hp).left, Eq.trans (tgt_rest p) (on_iff.mp hp).left⟩

theorem On.sign (hp : (Sheet.Arr.On p X X)) : (Sheet.Arr.On p.sign X X) := by exact on_iff.mpr ⟨Eq.trans (src_sign p) (on_iff.mp hp).left, Eq.trans (tgt_sign p) (on_iff.mp hp).left⟩

theorem On.rest_apply (hp : (Sheet.Arr.On p X X)) (x : C.El) :
    p.rest x = X.id x - p x := by (focus (rewrite [Arr.rest, hp.src, sub_apply]; rotate_left; exact par_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (on_iff.mp hp).left), Eq.trans (tgt_id X) (Eq.symm (on_iff.mp hp).right)⟩; try with_reducible rfl))

theorem On.sign_apply (hp : (Sheet.Arr.On p X X)) (x : C.El) :
    p.sign x = X.id x - (p x + p x) := by (focus (rewrite [Arr.sign, hp.src, sub_apply, add_apply]; rotate_left; exact par_iff.mpr ⟨Eq.refl p.src, Eq.refl p.tgt⟩; exact par_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (Eq.trans (src_add p p) (on_iff.mp hp).left)), Eq.trans (tgt_id X) (Eq.symm (Eq.trans (tgt_add p p) (on_iff.mp hp).right))⟩; try with_reducible rfl))

theorem On.add_rest (hp : (Sheet.Arr.On p X X)) : p + p.rest = X.id :=
  Arr.ext (by exact Eq.trans (Eq.trans (src_add p (Arr.rest p)) (on_iff.mp hp).left) (Eq.symm (src_id X))) (by exact Eq.trans (Eq.trans (tgt_add p (Arr.rest p)) (on_iff.mp hp).right) (Eq.symm (tgt_id X))) fun x => by
    (focus (rewrite [add_apply, hp.rest_apply, add_sub_cancel]; rotate_left; exact par_iff.mpr ⟨Eq.trans (on_iff.mp hp).left (Eq.symm (Eq.trans (src_rest p) (on_iff.mp hp).left)), Eq.trans (on_iff.mp hp).right (Eq.symm (Eq.trans (tgt_rest p) (on_iff.mp hp).left))⟩; try with_reducible rfl))

theorem On.rest_rest (hp : (Sheet.Arr.On p X X)) : p.rest.rest = p :=
  Arr.ext (by exact Eq.trans (Eq.trans (src_rest (Arr.rest p)) (Eq.trans (src_rest p) (on_iff.mp hp).left)) (Eq.symm (on_iff.mp hp).left)) (by exact Eq.trans (Eq.trans (tgt_rest (Arr.rest p)) (Eq.trans (src_rest p) (on_iff.mp hp).left)) (Eq.symm (on_iff.mp hp).right)) fun x => by
    rw [hp.rest.rest_apply, hp.rest_apply, sub_sub_cancel]
namespace Proj
variable (hp : p.Proj X)
include hp

theorem on_im : p.ProjOn X p.im := ⟨hp, rfl⟩

theorem apply_apply (x : C.El) : p (p x) = p x :=
  congr_apply hp.idem x

theorem fix (hx : x ∈ p.im) : p x = x := by
  obtain ⟨y, _, rfl⟩ := mem_im.mp hx
  exact hp.apply_apply y

theorem mem_im : x ∈ p.im ↔ p x = x :=
  ⟨hp.fix, fun e => e ▸ p.apply_mem_im x⟩

theorem map_of_le (h : U ≤ p.im) : p.map U = U :=
  le_antisymm
    (map_le_iff.mpr fun _ hx => by rwa [hp.fix (h hx)])
    (fun x hx => mem_map.mpr ⟨x, hx, hp.fix (h hx)⟩)

theorem comp_eq_iff (mid : f.tgt = X) :
    (Sheet.Arr.comp p f) = f ↔ f.im ≤ p.im := by
  constructor
  · intro h
    exact h ▸ im_comp_le_im p f
  · intro h
    exact Arr.ext rfl (by exact Eq.trans (Eq.trans (tgt_comp p f) (on_iff.mp (proj_iff.mp hp).left).right) (Eq.symm mid)) fun x => hp.fix (h (f.apply_mem_im x))

theorem disjoint : Disjoint p.im p.ker := by
  rw [disjoint_iff, ← le_bot_iff]
  intro x hx
  exact (hp.fix hx.1).symm.trans (mem_ker.mp hx.2).2

theorem ker_rest : p.rest.ker = p.im := by
  refine Sheet.Cut.ext fun x => ?_
  rw [mem_ker, src_rest, hp.src, hp.toOn.rest_apply, Base.sub_eq_zero, hp.mem_im]
  constructor
  · rintro ⟨hx, e⟩
    exact e.symm.trans (id_apply hx)
  · intro h
    have hx : x ∈ X.full := h ▸ hp.toOn.apply_mem x
    exact ⟨hx, (id_apply hx).trans h.symm⟩

theorem apply_rest (x : C.El) : p (p.rest x) = 0 := by
  (focus (rewrite [hp.toOn.rest_apply, map_sub, apply_id, hp.apply_apply, sub_self]; rotate_left; exact (on_iff.mp (proj_iff.mp hp).left).left; try with_reducible rfl))

theorem rest : p.rest.Proj X :=
  ⟨hp.toOn.rest, Arr.ext rfl rfl fun x => by
    (focus (rewrite [comp_apply, hp.toOn.rest_apply _, hp.apply_rest, sub_zero, id_apply_apply]; rotate_left; exact Eq.trans (tgt_rest p) (on_iff.mp (proj_iff.mp hp).left).left; try with_reducible rfl))⟩

theorem im_rest : p.rest.im = p.ker := by
  rw [← hp.rest.ker_rest, hp.toOn.rest_rest]

theorem rest_ker : p.rest.ProjOn X p.ker := ⟨hp.rest, hp.im_rest⟩

theorem split (hx : x ∈ X.full) : p x + p.rest x = x := by
  rw [hp.toOn.rest_apply, id_apply hx, add_sub_cancel]

theorem sup : p.im ⊔ p.ker = X.full := by
  refine le_antisymm (by exact sup_le (le_trans (im_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp (proj_iff.mp hp).left).right) (le_refl X.full))) (le_trans (ker_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp (proj_iff.mp hp).left).left) (le_refl X.full)))) ?_
  rw [← hp.im_rest]
  intro x hx
  exact hp.split hx ▸ Cut.add_mem_sup (p.apply_mem_im x) (p.rest.apply_mem_im x)

theorem exact_rest : Exact p p.rest := ⟨by exact Eq.trans (on_iff.mp (proj_iff.mp hp).left).right (Eq.symm (Eq.trans (src_rest p) (on_iff.mp (proj_iff.mp hp).left).left)), hp.ker_rest.symm⟩

theorem rest_exact : Exact p.rest p := ⟨by exact Eq.trans (Eq.trans (tgt_rest p) (on_iff.mp (proj_iff.mp hp).left).left) (Eq.symm (on_iff.mp (proj_iff.mp hp).left).left), hp.im_rest⟩

theorem eq_comp_iff (mid : f.src = X) :
    (Sheet.Arr.comp f p) = f ↔ p.ker ≤ f.ker := by
  constructor
  · intro h
    exact h ▸ ker_le_ker_comp f p
  · intro h
    refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp f p) (on_iff.mp (proj_iff.mp hp).left).left) (Eq.symm mid)) rfl fun x => ?_
    rw [comp_apply]
    have hz := (mem_ker.mp (h (hp.im_rest ▸ p.rest.apply_mem_im x))).2
    (focus (rewrite [hp.toOn.rest_apply, map_sub, apply_id, Base.sub_eq_zero] at hz; rotate_left; exact mid; try with_reducible rfl))
    exact hz.symm

theorem uniq (hq : q.Proj X) (hi : q.im ≤ p.im) (hk : q.ker ≤ p.ker) :
    p = q :=
  ((hq.eq_comp_iff hp.src).mpr hk).symm.trans ((hp.comp_eq_iff hq.tgt).mpr hi)

theorem map_eq_inf (h : p.map U ≤ U) : p.map U = U ⊓ p.im :=
  le_antisymm (le_inf h (map_le_im ..))
    ((hp.map_of_le inf_le_right).ge.trans (map_mono _ inf_le_left))

theorem rest_map_le (h : p.map U ≤ U) : p.rest.map U ≤ U := by
  apply map_le_iff.mpr
  intro x hx
  rw [hp.toOn.rest_apply]
  exact U.sub_mem (X.id_mem_of_mem hx) (h (p.mem_map_of_mem hx))

theorem map_sup_rest (hu : U ≤ X.full) (h : p.map U ≤ U) :
    p.map U ⊔ p.rest.map U = U := by
  refine le_antisymm (sup_le h (hp.rest_map_le h)) ?_
  intro x hx
  exact hp.split (hu hx) ▸ Cut.add_mem_sup (mem_map_of_mem _ hx) (mem_map_of_mem _ hx)

theorem stable_iff (hu : U ≤ X.full) :
    p.map U ≤ U ↔ U ⊓ p.im ⊔ U ⊓ p.ker = U := by
  constructor
  · intro h
    rw [← hp.im_rest, ← hp.map_eq_inf h, ← hp.rest.map_eq_inf (hp.rest_map_le h),
      hp.map_sup_rest hu h]
  · intro h
    conv => lhs; rw [← h]
    rw [map_sup, hp.map_of_le inf_le_right,
      (map_eq_bot_iff (inf_le_right.trans p.ker_le_full)).mpr inf_le_right, sup_bot_eq]
    exact inf_le_left

theorem intertwine_iff (hq : q.Proj Y) (hf : (Sheet.Arr.On f X Y)) :
    (Sheet.Arr.comp f p) = (Sheet.Arr.comp q f) ↔ f.map p.im ≤ q.im ∧ f.map p.ker ≤ q.ker := by
  constructor
  · intro h
    constructor
    · rw [← im_comp, h]; exact im_comp_le_im ..
    · rw [map_le_iff_le_comap (by exact le_trans (ker_le_full p) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ f.src.full) (on_iff.mp (proj_iff.mp hp).left).left) (congrArg (fun x => X.full ≤ x.full) (on_iff.mp hf).left)) (le_refl X.full))), ← ker_comp, ← h]
      · exact ker_le_ker_comp ..
      · exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp (proj_iff.mp hq).left).left)
  · rintro ⟨hi, hk⟩
    rw [← im_comp] at hi
    rw [map_le_iff_le_comap (by exact le_trans (ker_le_full p) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ f.src.full) (on_iff.mp (proj_iff.mp hp).left).left) (congrArg (fun x => X.full ≤ x.full) (on_iff.mp hf).left)) (le_refl X.full))), ← ker_comp (show f.tgt = q.src by exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp (proj_iff.mp hq).left).left))] at hk
    rw [← (hq.comp_eq_iff (by exact Eq.trans (tgt_comp f p) (on_iff.mp hf).right : ((Sheet.Arr.comp f p)).tgt = Y)).mpr hi, ← comp_assoc,
      (hp.eq_comp_iff (by exact Eq.trans (src_comp q f) (on_iff.mp hf).left : ((Sheet.Arr.comp q f)).src = X)).mpr hk]

theorem sign_apply_im (hx : x ∈ p.im) : p.sign x = -x := by
  (focus (rewrite [hp.toOn.sign_apply, id_apply, hp.fix hx]; rotate_left; exact Cut.wt_mem hx (le_trans (im_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp (proj_iff.mp hp).left).right) (le_refl X.full))); try with_reducible rfl))
  abel

theorem sign_apply_ker (hx : x ∈ p.ker) : p.sign x = x := by
  (focus (rewrite [hp.toOn.sign_apply, id_apply, (mem_ker.mp hx).2, add_zero, sub_zero]; rotate_left; exact Cut.wt_mem hx (le_trans (ker_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp (proj_iff.mp hp).left).left) (le_refl X.full))); try with_reducible rfl))

theorem apply_sign (x : C.El) : p (p.sign x) = -(p x) := by
  (focus (rewrite [hp.toOn.sign_apply, map_sub, map_add, apply_id, hp.apply_apply]; rotate_left; exact (on_iff.mp (proj_iff.mp hp).left).left; try with_reducible rfl))
  abel

theorem sign_sign : (Sheet.Arr.comp p.sign p.sign) = X.id :=
  Arr.ext (by exact Eq.trans (Eq.trans (src_comp (sign p) (sign p)) (Eq.trans (src_sign p) (on_iff.mp (proj_iff.mp hp).left).left)) (Eq.symm (src_id X))) (by exact Eq.trans (Eq.trans (tgt_comp (sign p) (sign p)) (Eq.trans (tgt_sign p) (on_iff.mp (proj_iff.mp hp).left).left)) (Eq.symm (tgt_id X))) fun x => by
    (focus (rewrite [comp_apply, hp.toOn.sign_apply, hp.apply_sign, id_apply_apply, hp.toOn.sign_apply]; rotate_left; exact Eq.trans (tgt_sign p) (on_iff.mp (proj_iff.mp hp).left).left; try with_reducible rfl))
    abel

theorem iso_sign : p.sign.Iso := by
  have h := hp.sign_sign
  rw [← hp.src] at h
  exact ⟨mono_of_left_inv h, epi_of_right_inv h⟩

theorem sign_map_le (h : p.map U ≤ U) : p.sign.map U ≤ U := by
  apply map_le_iff.mpr
  intro x hx
  have hx' := h (p.mem_map_of_mem hx)
  rw [hp.toOn.sign_apply]
  exact U.sub_mem (X.id_mem_of_mem hx) (U.add_mem hx' hx')

theorem sign_map_eq (hu : U ≤ X.full) (h : p.map U ≤ U) : p.sign.map U = U := by
  have h' := hp.sign_map_le h
  refine le_antisymm h' ?_
  have hh := p.sign.map_mono h'
  rwa [← map_comp, hp.sign_sign, map_id, inf_eq_left.mpr hu] at hh
end Proj
namespace ProjOn
variable (hp : p.ProjOn X U)
include hp

theorem fix (hx : x ∈ U) : p x = x := hp.toProj.fix (hp.im.symm ▸ hx)

theorem mem (x : C.El) : p x ∈ U := hp.im ▸ p.apply_mem_im x

theorem mem_iff : x ∈ U ↔ p x = x := hp.im ▸ hp.toProj.mem_im

theorem le_full : U ≤ X.full := hp.im ▸ hp.tgt ▸ p.im_le_full

theorem absorb (hq : q.ProjOn X V) (h : V ≤ U) : (Sheet.Arr.comp p q) = q :=
  (hp.toProj.comp_eq_iff hq.tgt).mpr (hq.im.le.trans (h.trans hp.im.ge))

omit hp in
theorem mk_of_el (t : (Sheet.Arr.On p X X))
    (mem : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x = x) : p.ProjOn X U := by
  refine ⟨⟨t, Arr.ext rfl rfl fun x => fix _ (mem x)⟩, le_antisymm ?_ ?_⟩
  · exact map_le_iff.mpr fun x _ => mem x
  · intro x hx; exact fix x hx ▸ p.apply_mem_im x

theorem comp (hq : q.ProjOn X V) (h : p.map V ≤ V) : ((Sheet.Arr.comp p q)).ProjOn X (U ⊓ V) :=
  mk_of_el (by exact on_iff.mpr ⟨Eq.trans (src_comp p q) (projOn_iff.mp hq).left.left, Eq.trans (tgt_comp p q) (projOn_iff.mp hp).left.right⟩)
    (fun x => ⟨hp.mem _, h (mem_map_of_mem _ (hq.mem x))⟩)
    fun x hx => by rw [comp_apply, hq.fix hx.2, hp.fix hx.1]

theorem comp_of_le (hq : q.ProjOn X V) (h : U ≤ V) : ((Sheet.Arr.comp p q)).ProjOn X U := by
  have t : p.map V ≤ V := (p.map_le_im V).trans (hp.im.le.trans h)
  simpa only [inf_eq_left.mpr h] using hp.comp hq t

theorem sdiff (hq : q.ProjOn X V) (h : V ≤ U) (hqp : (Sheet.Arr.comp q p) = q) :
    (p - q).ProjOn X (U ⊓ q.ker) := by
  refine mk_of_el (by exact on_iff.mpr ⟨Eq.trans (src_sub p q) (projOn_iff.mp hp).left.left, Eq.trans (tgt_sub p q) (projOn_iff.mp hp).left.right⟩) ?_ ?_
  · intro x
    (focus (rewrite [sub_apply]; rotate_left; exact par_iff.mpr ⟨Eq.trans (projOn_iff.mp hp).left.left (Eq.symm (projOn_iff.mp hq).left.left), Eq.trans (projOn_iff.mp hp).left.right (Eq.symm (projOn_iff.mp hq).left.right)⟩; try with_reducible rfl))
    have hu := U.sub_mem (hp.mem x) (h (hq.mem x))
    refine ⟨hu, mem_ker.mpr ⟨hq.src.symm ▸ hp.le_full hu, ?_⟩⟩
    rw [map_sub, hq.fix (hq.mem x), ← comp_apply, hqp, sub_self]
  · intro x hx
    (focus (rewrite [sub_apply, hp.fix hx.1, (mem_ker.mp hx.2).2, sub_zero]; rotate_left; exact par_iff.mpr ⟨Eq.trans (projOn_iff.mp hp).left.left (Eq.symm (projOn_iff.mp hq).left.left), Eq.trans (projOn_iff.mp hp).left.right (Eq.symm (projOn_iff.mp hq).left.right)⟩; try with_reducible rfl))

theorem add (hq : q.ProjOn X V) (hpq : V ≤ p.ker) (hqp : U ≤ q.ker) :
    (p + q).ProjOn X (U ⊔ V) := by
  refine mk_of_el (by exact on_iff.mpr ⟨Eq.trans (src_add p q) (projOn_iff.mp hp).left.left, Eq.trans (tgt_add p q) (projOn_iff.mp hp).left.right⟩) ?_ ?_
  · intro x
    (focus (rewrite [add_apply]; rotate_left; exact par_iff.mpr ⟨Eq.trans (projOn_iff.mp hp).left.left (Eq.symm (projOn_iff.mp hq).left.left), Eq.trans (projOn_iff.mp hp).left.right (Eq.symm (projOn_iff.mp hq).left.right)⟩; try with_reducible rfl))
    exact Cut.add_mem_sup (hp.mem x) (hq.mem x)
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Cut.mem_sup.mp hx
    (focus (rewrite [add_apply, map_add, map_add, hp.fix hu, hq.fix hv, (mem_ker.mp (hpq hv)).2,
      (mem_ker.mp (hqp hu)).2, add_zero, zero_add]; rotate_left; exact par_iff.mpr ⟨Eq.trans (projOn_iff.mp hp).left.left (Eq.symm (projOn_iff.mp hq).left.left), Eq.trans (projOn_iff.mp hp).left.right (Eq.symm (projOn_iff.mp hq).left.right)⟩; try with_reducible rfl))

theorem plus (hq : q.ProjOn Y V) :
    ((Sheet.HasPlus.plus p q)).ProjOn ((Sheet.HasPlus.plus X Y)) (X.box Y U V) := by
  refine ⟨⟨by exact on_iff.mpr ⟨Eq.trans (src_plusP p q) (Eq.trans (congrArg (fun x => HasPlus.plus x q.src) (projOn_iff.mp hp).left.left) (congrArg (fun x => HasPlus.plus X x) (projOn_iff.mp hq).left.left)), Eq.trans (tgt_plusP p q) (Eq.trans (congrArg (fun x => HasPlus.plus x q.tgt) (projOn_iff.mp hp).left.right) (congrArg (fun x => HasPlus.plus X x) (projOn_iff.mp hq).left.right))⟩, ?_⟩, ?_⟩
  · (focus (rewrite [plus_comp_plus, hp.idem, hq.idem]; rotate_left; exact Eq.trans (projOn_iff.mp hp).left.right (Eq.symm (projOn_iff.mp hp).left.left); exact Eq.trans (projOn_iff.mp hq).left.right (Eq.symm (projOn_iff.mp hq).left.left); try with_reducible rfl))
  · rw [im_plusP, hp.im, hq.im, hp.tgt, hq.tgt]
end ProjOn

theorem projOn_of_retract {i r : C.Arr} (hi : (Sheet.Arr.On i X Y)) (hr : (Sheet.Arr.On r Y X))
    (h : (Sheet.Arr.comp r i) = X.id) : ((Sheet.Arr.comp i r)).ProjOn Y i.im := by
  refine ⟨⟨by exact on_iff.mpr ⟨Eq.trans (src_comp i r) (on_iff.mp hr).left, Eq.trans (tgt_comp i r) (on_iff.mp hi).right⟩, ?_⟩, ?_⟩
  · (focus (rewrite [comp_assoc, ← comp_assoc r, h, id_comp]; rotate_left; exact (on_iff.mp hr).right; try with_reducible rfl))
  · have e : r.Epi := epi_of_right_inv (hr.tgt ▸ h)
    (focus (rewrite [e.im_comp]; rotate_left; exact Eq.trans (on_iff.mp hr).right (Eq.symm (on_iff.mp hi).left); try with_reducible rfl))
end Arr
namespace Ob

theorem projOn_id (X : C.Ob) : X.id.ProjOn X X.full :=
  ⟨⟨by exact on_iff.mpr ⟨src_id X, tgt_id X⟩, id_comp rfl⟩, im_id X⟩

theorem projOn_zero (X : C.Ob) : (X.zero X).ProjOn X ⊥ :=
  ⟨⟨by exact on_iff.mpr ⟨src_zero X X, tgt_zero X X⟩, zero_comp ..⟩, im_zero X X⟩

def project (X : C.Ob) (U V : C.Cut) : C.Arr :=
  X.ofGraph X ((X.id.pair X.id).map U ⊔ (X.inl X).map V)

@[simp] theorem src_project (X : C.Ob) (U V : C.Cut) : (X.project U V).src = X :=
  src_ofGraph ..

@[simp] theorem tgt_project (X : C.Ob) (U V : C.Cut) : (X.project U V).tgt = X :=
  tgt_ofGraph ..

private theorem project_spec (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ProjOn X U ∧ (X.project U V).ker = V := by
  have hu : U ≤ X.full := hs ▸ le_sup_left
  have hv : V ≤ X.full := hs ▸ le_sup_right
  let W := (X.id.pair X.id).map U ⊔ (X.inl X).map V
  have reduce {x y : C.El} (hx : x ∈ X.full) (hy : y ∈ X.full)
      (h : X.zip X x y ∈ W) : y ∈ U ∧ x - y ∈ V := by
    obtain ⟨_, h₁, _, h₂, e⟩ := Cut.mem_sup.mp h
    obtain ⟨u, hu', rfl⟩ := mem_map.mp h₁
    obtain ⟨v, hv', rfl⟩ := mem_map.mp h₂
    (focus (rewrite [pair_apply, tgt_id, zip_id_left, zip_id_right,
      ← zip_zero_right, ← zip_add, add_zero] at e; rotate_left; exact Eq.refl X.id.src; try with_reducible rfl))
    obtain ⟨rfl, rfl⟩ := (zip_eq_iff (X.full.add_mem (hu hu') (hv hv')) (hu hu') hx hy).mp e
    rw [add_sub_cancel_left]
    exact ⟨hu', hv'⟩
  have hg : X.IsGraph X W := by
    refine ⟨sup_le (by exact le_trans (map_le_full (X.id.pair X.id) U) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus X X).full) (Eq.trans (tgt_pairP X.id X.id) (Eq.trans (congrArg (fun x => HasPlus.plus x X.id.tgt) (tgt_id X)) (congrArg (fun x => HasPlus.plus X x) (tgt_id X))))) (le_refl (HasPlus.plus X X).full))) (by exact le_trans (map_le_full (X.inl X) V) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus X X).full) (tgt_inlP X X)) (le_refl (HasPlus.plus X X).full))), ?_, bot_unique ?_⟩
    · unfold W
      (focus (rewrite [map_sup, ← map_comp, ← map_comp,
        fst_inl, fst_comp_pairP, map_id, map_id, inf_eq_left.mpr hu, inf_eq_left.mpr hv, hs]; rotate_left; exact tgt_id X; exact tgt_id X; try with_reducible rfl))
    · intro y hy
      obtain ⟨hy, hy'⟩ := mem_comap.mp hy
      rw [← zip_zero_left] at hy'
      obtain ⟨u, v⟩ := reduce X.full.zero_mem hy hy'
      rw [zero_sub, Cut.neg_mem_iff] at v
      exact (disjoint_iff.mp hd).le (show y ∈ U ⊓ V from ⟨u, v⟩)
  let p := X.project U V
  have hp : (Sheet.Arr.On p X X) := on_ofGraph ..
  have g : p.graph = W := graph_ofGraph hg
  have red (x : C.El) : p x ∈ U ∧ X.id x - p x ∈ V :=
    reduce (by exact Cut.wt_mem (apply_mem X.id x) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (tgt_id X)) (le_refl X.full))) (by exact Cut.wt_mem (apply_mem p x) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (tgt_project X U V)) (le_refl X.full))) (by rw [← g, zip_id_left]; exact hp.mem_graph_apply x)
  refine ⟨ProjOn.mk_of_el hp (fun x => (red x).1) ?_, ?_⟩
  · intro x hx
    rw [← hp.zip_mem_graph (hu hx), g]
    apply Cut.mem_sup_left
    refine mem_map.mpr ⟨x, hx, ?_⟩
    (focus (rewrite [pair_apply, tgt_id, zip_id_left, zip_id_right]; rotate_left; exact Eq.refl X.id.src; try with_reducible rfl))
  · change p.ker = V
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨hx, e⟩ := mem_ker.mp hx
      have := (red x).2
      rwa [id_apply (hp.src ▸ hx), e, sub_zero] at this
    · intro x hx
      rw [mem_ker, hp.src, and_iff_right (hv hx), ← hp.zip_mem_graph X.full.zero_mem,
        g, zip_zero_right]
      exact Cut.mem_sup_right (mem_map_of_mem _ hx)

theorem projOn_project (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ProjOn X U := (project_spec hd hs).1

theorem ker_project (hd : Disjoint U V) (hs : U ⊔ V = X.full) :
    (X.project U V).ker = V := (project_spec hd hs).2

theorem project_im_ker (hp : p.Proj X) : X.project p.im p.ker = p := by
  have h := projOn_project hp.disjoint hp.sup
  exact h.toProj.uniq hp h.im.ge (ker_project hp.disjoint hp.sup).ge
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C06.Label.Sheet.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Hom
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Sheet.Ob.Hom
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C : Sheet} {X : C.Ob}

lemma proj {p : X.End} (h : IsIdempotentElem p) : p.arr.Proj X :=
  ⟨p.on, congrArg Hom.arr h⟩

lemma im_le_ker {p q : X.End} (h : q * p = 0) : p.arr.im ≤ q.arr.ker := by
  rintro _ ⟨x,_,rfl⟩
  have hh := congrArg (fun f : X.End ↦ f.arr x) h
  rw [Arr.mem_ker, q.on.src]
  exact ⟨p.on.apply_mem _, hh⟩
variable [C.Length] [C.Ranked]

lemma rr_eq (p : X.End) : rr p = len p.arr := p.dist_zero

@[simp] lemma rr_one (X : C.Ob) : rr (1 : X.End) = X.rk := by
  rw [rr_eq, arr_one]
  simp

instance : RankedRing (X.Hom X) where
  rr_sub_eq_dist p q := (rr_eq _).trans (p.dist_eq q).symm
  rr_mul_le_left p q := by rw [rr_eq, rr_eq]; apply len_comp_le_left
  rr_mul_le_right p q := by rw [rr_eq, rr_eq]; apply len_comp_le_right
  rr_add_of_orthogonal {p q} hp hq ho ho' := by
    have hd := (proj hp).disjoint.mono_right (im_le_ker ho)
    have he := (proj hp).on_im.add (proj hq).on_im (im_le_ker ho) (im_le_ker ho')
    have h := Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_val p.arr.im q.arr.im
    rw [hd.eq_bot, ← he.im] at h
    rw [rr_eq, rr_eq, rr_eq, arr_add]
    simpa using h
end Sheet.Ob.Hom
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (L : Label X.End α)

lemma isProj (s) : (L.proj s).Proj X := Ob.Hom.proj (L.event_idem s)

lemma projOn (s) : (L.proj s).ProjOn X (L.cut s) := (L.isProj s).on_im

lemma cut_le_full (s) : L.cut s ≤ X.full := (L.projOn s).le_full

@[simp] lemma proj_empty : L.proj ∅ = X.zero X := by rw [proj, event_empty]; rfl

@[simp] lemma proj_univ : L.proj univ = X.id := by rw [proj, event_univ]; rfl

@[simp] lemma cut_empty : L.cut ∅ = ⊥ := by rw [cut, proj_empty]; simp

@[simp] lemma cut_univ : L.cut univ = X.full := by rw [cut, proj_univ]; simp

lemma mem_cut {s x} : x ∈ L.cut s ↔ L.proj s x = x := (L.projOn s).mem_iff

lemma proj_mem (s x) : L.proj s x ∈ L.cut s := (L.projOn s).mem x

lemma proj_comm (s t) : (Sheet.Arr.comp (L.proj s) (L.proj t)) = (Sheet.Arr.comp (L.proj t) (L.proj s)) :=
  congrArg Ob.Hom.arr (L.event_commute s t).eq

lemma proj_map_cut_le (s t) : (L.proj s).map (L.cut t) ≤ L.cut t := by
  apply Arr.map_le_iff.mpr
  intro x hx
  rw [mem_cut] at *
  simpa [hx] using Arr.congr_apply (L.proj_comm t s) x

lemma proj_map_cut (s t) : (L.proj s).map (L.cut t) = L.cut t ⊓ L.cut s :=
  (L.isProj s).map_eq_inf (L.proj_map_cut_le s t)

@[simp] lemma len_cut (s) : len (L.cut s) = len (L.proj s) := rfl

lemma rr_event (s) : rr (L.event s) = len (L.proj s) := Ob.Hom.rr_eq _
variable {s t : Set α}

lemma len_proj (hs : MeasurableSet s) : len (L.proj s) = L.law.real s :=
  (L.rr_event s).symm.trans (L.law_real hs).symm

lemma proj_nonmeas (hs : ¬ MeasurableSet s) : L.proj s = X.zero X :=
  congrArg Ob.Hom.arr (L.event_nonmeas hs)

lemma cut_nonmeas (hs : ¬ MeasurableSet s) : L.cut s = ⊥ := by
  rw [cut, L.proj_nonmeas hs]; simp

lemma proj_compl (hs : MeasurableSet s) : L.proj sᶜ = X.id - L.proj s :=
  congrArg Ob.Hom.arr (L.event_compl hs)

lemma proj_compl_rest (hs : MeasurableSet s) : L.proj sᶜ = (L.proj s).rest := by
  rw [L.proj_compl hs, Arr.rest, src_proj]

lemma ker_proj (hs : MeasurableSet s) : (L.proj s).ker = L.cut sᶜ := by
  rw [cut, L.proj_compl_rest hs, (L.isProj s).im_rest]

lemma cut_disjoint_compl (hs : MeasurableSet s) : Disjoint (L.cut s) (L.cut sᶜ) := by
  rw [← L.ker_proj hs]; exact (L.isProj s).disjoint

lemma cut_sup_compl (hs : MeasurableSet s) : L.cut s ⊔ L.cut sᶜ = X.full := by
  rw [← L.ker_proj hs]; exact (L.isProj s).sup

lemma proj_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.proj (s ∩ t) = (Sheet.Arr.comp (L.proj s) (L.proj t)) :=
  congrArg Ob.Hom.arr (L.event_inter hs ht)

lemma cut_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut (s ∩ t) = L.cut s ⊓ L.cut t := by
  rw [cut, L.proj_inter hs ht]
  exact ((L.projOn s).comp (L.projOn t) (L.proj_map_cut_le _ _)).im

lemma proj_union_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    L.proj (s ∪ t) = L.proj s + L.proj t :=
  congrArg Ob.Hom.arr (L.event_union_disjoint hs ht hd)

lemma cut_le_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut s ≤ L.cut t ↔ s ≤ᵐ[L.law] t := by
  rw [ae_le_set, ← L.event_mul_eq_left hs ht, (L.event_commute s t).eq]
  constructor
  · intro h
    exact Ob.Hom.ext ((L.projOn t).absorb (L.projOn s) h)
  · intro h
    have e : L.cut (t ∩ s) = L.cut s :=
      congrArg (fun p ↦ p.arr.im) ((L.event_inter ht hs).trans h)
    rw [L.cut_inter ht hs] at e
    exact e.ge.trans inf_le_left

lemma cut_mono (ht : MeasurableSet t) (hst : s ⊆ t) : L.cut s ≤ L.cut t := by
  by_cases hs : MeasurableSet s
  · exact (L.cut_le_iff hs ht).mpr (.of_forall hst)
  rw [L.cut_nonmeas hs]
  exact bot_le

lemma cut_disjoint (hd : Disjoint s t) : Disjoint (L.cut s) (L.cut t) := by
  by_cases hs : MeasurableSet s
  · exact (L.cut_disjoint_compl hs).mono_right (L.cut_mono hs.compl hd.subset_compl_left)
  rw [L.cut_nonmeas hs]
  exact disjoint_bot_left

lemma cut_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut (s ∪ t) = L.cut s ⊔ L.cut t := by
  refine le_antisymm ?_ (sup_le (L.cut_mono (hs.union ht) subset_union_left)
    (L.cut_mono (hs.union ht) subset_union_right))
  rw [show s ∪ t = s ∪ (t \ s) from by ext; simp, cut, L.proj_union_disjoint hs (ht.diff hs) disjoint_sdiff_right]
  exact (Arr.im_add_le ..).trans (sup_le_sup le_rfl (L.cut_mono ht sdiff_subset))

lemma cut_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut s = L.cut t ↔ s =ᵐ[L.law] t := by
  rw [le_antisymm_iff, L.cut_le_iff hs ht, L.cut_le_iff ht hs]
  exact ⟨fun h ↦ h.1.antisymm h.2, fun h ↦ ⟨h.mono fun _ he => he.mp, h.mono fun _ he => he.mpr⟩⟩

lemma proj_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.proj s = L.proj t ↔ s =ᵐ[L.law] t :=
  Ob.Hom.arr_injective.eq_iff.trans (L.event_eq_event hs ht)

lemma cut_eq_bot (hs : MeasurableSet s) : L.cut s = ⊥ ↔ L.law s = 0 := by
  rw [← L.cut_empty, L.cut_eq_iff hs .empty, ae_eq_empty]

lemma cut_eq_full (hs : MeasurableSet s) : L.cut s = X.full ↔ ∀ᵐ x ∂L.law, x ∈ s := by
  rw [← L.cut_univ, L.cut_eq_iff hs .univ, eventuallyEqSet_univ]
  rfl
open scoped symmDiff

lemma gap_cut (hs : MeasurableSet s) (ht : MeasurableSet t) :
    gap (L.cut s) (L.cut t) = L.law.real (s \ t) := by
  rw [gap_eq, ← L.cut_inter hs ht, len_cut, len_cut,
    L.len_proj hs, L.len_proj (hs.inter ht)]
  nth_rw 1 [show s \ t = s \ (s ∩ t) from by ext; simp]
  unfold Measure.real
  rw [measure_sdiff inter_subset_left (hs.inter ht).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) (measure_ne_top _ _)]

lemma dist_cut (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.cut s) (L.cut t) = L.law.real (s ∆ t) := by
  change gap _ _ + gap _ _ = L.law.real ((s \ t) ∪ (t \ s))
  have hd : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ hs ht ↦ hs.2 ht.1
  rw [gap_cut _ hs ht, gap_cut _ ht hs]
  unfold Measure.real
  rw [measure_union hd (ht.diff hs), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma dist_proj (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.proj s) (L.proj t) = L.law.real (s ∆ t) := L.dist_event hs ht

lemma ext_cut_le {L M : Label X.End α} (h : ∀ s, MeasurableSet s → L.cut s ≤ M.cut s) :
    L = M := by
  refine ext_proj fun s hs ↦ ((M.isProj s).uniq (L.isProj s) (h s hs) ?_).symm
  rw [L.ker_proj hs, M.ker_proj hs]
  exact h _ hs.compl

lemma ext_cut {L M : Label X.End α} (h : ∀ s, MeasurableSet s → L.cut s = M.cut s) :
    L = M := ext_cut_le fun s hs ↦ (h s hs).le

lemma commutes_iff (M : Label X.End β) :
    L.Commutes M ↔ ∀ s t, (Sheet.Arr.comp (L.proj s) (M.proj t)) = (Sheet.Arr.comp (M.proj t) (L.proj s)) :=
  ⟨fun h s t ↦ congrArg Ob.Hom.arr (h s t).eq, fun h s t ↦ Ob.Hom.ext (h s t)⟩

lemma Commutes.proj_comm {L : Label X.End α} {M : Label X.End β}
    (h : L.Commutes M) (s t) :
    (Sheet.Arr.comp (L.proj s) (M.proj t)) = (Sheet.Arr.comp (M.proj t) (L.proj s)) := (commutes_iff _ _).mp h _ _

lemma proj_map {f : α → β} (hf : Measurable f) {s} (hs : MeasurableSet s) :
    (L.map f).proj s = L.proj (f ⁻¹' s) :=
  congrArg Ob.Hom.arr (L.event_map hf hs)

lemma cut_map {f : α → β} (hf : Measurable f) {s} (hs : MeasurableSet s) :
    (L.map f).cut s = L.cut (f ⁻¹' s) := congrArg Arr.im (L.proj_map hf hs)
variable (J : Label X.End (α × β))

lemma proj_fst (hs : MeasurableSet s) :
    J.fst.proj s = J.proj (Prod.fst ⁻¹' s) := J.proj_map measurable_fst hs

lemma proj_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.proj s = J.proj (Prod.snd ⁻¹' s) := J.proj_map measurable_snd hs

lemma cut_fst (hs : MeasurableSet s) :
    J.fst.cut s = J.cut (Prod.fst ⁻¹' s) := J.cut_map measurable_fst hs

lemma cut_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.cut s = J.cut (Prod.snd ⁻¹' s) := J.cut_map measurable_snd hs

lemma proj_prod {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.proj (s ×ˢ t) = (Sheet.Arr.comp (J.fst.proj s) (J.snd.proj t)) :=
  congrArg Ob.Hom.arr (J.event_prod hs ht)

lemma cut_prod {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.cut (s ×ˢ t) = J.fst.cut s ⊓ J.snd.cut t := by
  rw [cut_fst J hs, cut_snd J ht]
  exact J.cut_inter (measurable_fst hs) (measurable_snd ht)

lemma proj_const (x : α) (hs : MeasurableSet s) :
    (const X.End x).proj s = if x ∈ s then X.id else X.zero X := by
  rw [proj, event_const _ hs]; split <;> rfl

lemma cut_const (x : α) (hs : MeasurableSet s) :
    (const X.End x).cut s = if x ∈ s then X.full else ⊥ := by
  rw [cut, proj_const _ hs]; split <;> simp
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Label.Induction.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
open scoped RankedRing symmDiff
namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
open MeasurableSpace
section Tendsto
variable [RankedRing R] (L : Label R α)

lemma dist_event_of_subset {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    dist (L.event s) (L.event t) = L.law.real t - L.law.real s := by
  rw [L.dist_event hs ht, symmDiff_of_le h, Measure.real,
    measure_sdiff h hs.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono h) (measure_ne_top _ _)]
  rfl
variable {ι : Type*} [Preorder ι] [Countable ι]

lemma tendsto_event_iUnion {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s) :
    Tendsto (fun i ↦ L.event (s i)) atTop (𝓝 (L.event (⋃ i, s i))) := by
  have hl : Tendsto (fun i ↦ L.law.real (s i)) atTop (𝓝 (L.law.real (⋃ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := (tendsto_const_nhds (x := L.law.real (⋃ i, s i))).sub hl
  rw [sub_self] at hz
  exact hz.congr fun i ↦ (L.dist_event_of_subset (hs i) (.iUnion hs) (subset_iUnion _ _)).symm

lemma tendsto_event_iInter {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hm : Antitone s) :
    Tendsto (fun i ↦ L.event (s i)) atTop (𝓝 (L.event (⋂ i, s i))) := by
  have hl := L.tendsto_event_iUnion (fun i ↦ (hs i).compl) (fun _ _ h ↦ compl_le_compl (hm h))
  rw [← compl_iInter, L.event_compl (.iInter hs)] at hl
  simpa [L.event_compl (hs _)] using (tendsto_const_nhds (x := (1 : R))).sub hl
end Tendsto
variable {G : Set (Set α)}

private lemma generator_induction
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (p : Set α → Prop) (basic : ∀ s ∈ G, p s)
    (empty : p ∅)
    (compl : ∀ s, MeasurableSet s → p s → p sᶜ)
    (inter : ∀ s t, MeasurableSet s → MeasurableSet t → p s → p t → p (s ∩ t))
    (union : ∀ s : ℕ → Set α, Monotone s → (∀ i, MeasurableSet (s i)) →
      (∀ i, p (s i)) → p (⋃ i, s i))
    (s : Set α) (hs : MeasurableSet s) : p s := by
  have por s t (hs : MeasurableSet s) (ht : MeasurableSet t) (ps : p s) (pt : p t) : p (s ∪ t) := by
    rw [← compl_compl (s ∪ t), compl_union]
    exact compl _ (hs.compl.inter ht.compl) (inter _ _ hs.compl ht.compl (compl _ hs ps)
      (compl _ ht pt))
  rw [← hG] at hs
  have meas : ∀ t, MeasurableSet[generateFrom G] t → MeasurableSet t := by rw [hG]; exact fun _ => id
  induction hs with
  | basic s hs => exact basic s hs
  | empty => exact empty
  | compl s hs ih => exact compl s (meas _ hs) ih
  | iUnion s hs ih =>
    rw [← iUnion_accumulate]
    have ha i : MeasurableSet (accumulate s i) :=
      .iUnion fun _ ↦ .iUnion fun _ ↦ meas _ (hs _)
    refine union _ monotone_accumulate ha fun i ↦ ?_
    induction i with
    | zero => simpa [accumulate] using ih 0
    | succ i ih' =>
      rw [accumulate_succ]
      exact por _ _ (ha _) (meas _ (hs _)) ih' (ih _)
variable [RankedRing R] [RankedRing S]

lemma event_induction₂ (L : Label R α) (M : Label S α)
    (hG : generateFrom G = ‹MeasurableSpace α›) (p : R → S → Prop)
    (closed : IsClosed {x : R × S | p x.1 x.2})
    (zero : p 0 0)
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (basic : ∀ s ∈ G, p (L.event s) (M.event s))
    (s) : p (L.event s) (M.event s) := by
  by_cases hs : MeasurableSet s
  · refine generator_induction hG _ basic (by simpa) ?_ ?_ ?_ s hs
    · rintro t ht ih; rw [event_compl _ ht, event_compl _ ht]; exact compl _ _ ih
    · rintro t u ht hu ih jh
      rw [event_inter _ ht hu, event_inter _ ht hu]; exact mul _ _ _ _ ih jh
    · rintro t hm ht ih
      exact closed.mem_of_tendsto
        ((L.tendsto_event_iUnion ht hm).prodMk_nhds (M.tendsto_event_iUnion ht hm))
        (Eventually.of_forall ih)
  · rw [event_nonmeas _ hs, event_nonmeas _ hs]; exact zero

lemma event_induction (L : Label R α)
    (hG : generateFrom G = ‹MeasurableSpace α›) (p : R → Prop)
    (closed : IsClosed {x | p x})
    (zero : p 0) (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (basic : ∀ s ∈ G, p (L.event s)) (s) : p (L.event s) :=
  L.event_induction₂ L hG (fun a _ ↦ p a) (closed.preimage continuous_fst)
    zero (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) basic s

lemma ext_of_generateFrom {L M : Label R α}
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (h : ∀ s ∈ G, L.event s = M.event s) : L = M :=
  ext fun s _ ↦ L.event_induction₂ M hG Eq isClosed_diagonal rfl
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl) h s

lemma commute_of_generateFrom (L : Label R α) {z : R}
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (h : ∀ s ∈ G, Commute z (L.event s)) (s) : Commute z (L.event s) :=
  L.event_induction hG (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (.zero_right _) (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h s
section Prod

lemma gen_prod :
    generateFrom ({t | ∃ s, MeasurableSet s ∧ Prod.fst ⁻¹' s = t} ∪
      {t | ∃ s, MeasurableSet s ∧ Prod.snd ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (α × β)) := by
  rw [← generateFrom_sup_generateFrom, ← comap_eq_generateFrom, ← comap_eq_generateFrom]
  rfl

lemma event_induction_prod₂ (J : Label R (α × β)) (K : Label S (α × β))
    (p : R → S → Prop) (closed : IsClosed {x : R × S | p x.1 x.2})
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (left : ∀ s, p (J.fst.event s) (K.fst.event s))
    (right : ∀ s, p (J.snd.event s) (K.snd.event s))
    (s) : p (J.event s) (K.event s) := by
  refine J.event_induction₂ K gen_prod p closed (by simpa using left ∅) compl mul ?_ s
  rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · rw [← event_fst _ ht, ← event_fst _ ht]; exact left t
  · rw [← event_snd _ ht, ← event_snd _ ht]; exact right t

lemma event_induction_prod (J : Label R (α × β))
    (p : R → Prop) (closed : IsClosed {x | p x})
    (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (left : ∀ s, p (J.fst.event s)) (right : ∀ s, p (J.snd.event s))
    (s) : p (J.event s) :=
  J.event_induction_prod₂ J (fun a _ ↦ p a) (closed.preimage continuous_fst)
    (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) left right s
variable {J K : Label R (α × β)}

lemma ext_prod (h : J.fst = K.fst) (k : J.snd = K.snd) : J = K :=
  ext fun s _ ↦ J.event_induction_prod₂ K Eq isClosed_diagonal
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl)
    (fun _ ↦ by rw [h]) (fun _ ↦ by rw [k]) s

lemma commute_prod {z : R}
    (h : ∀ s, Commute z (J.fst.event s)) (k : ∀ s, Commute z (J.snd.event s))
    (s) : Commute z (J.event s) :=
  J.event_induction_prod (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h k s

lemma commutes_prod {L : Label R γ}
    (h : L.Commutes J.fst) (k : L.Commutes J.snd) : L.Commutes J :=
  fun s ↦ commute_prod (h s) (k s)

lemma pair_eq {L : Label R α} {M : Label R β}
    (h : J.fst = L) (k : J.snd = M) : L.pair M = J := by
  have e : (L.pair M).fst = L ∧ (L.pair M).snd = M :=
    pick_spec (p := fun X ↦ X.fst = L ∧ X.snd = M) ⟨J, h, k⟩
  exact ext_prod (e.1.trans h.symm) (e.2.trans k.symm)

@[simp] lemma pair_fst_snd (J : Label R (α × β)) : J.fst.pair J.snd = J :=
  pair_eq rfl rfl

lemma pair_map_map (L : Label R γ) {f : γ → α} {g : γ → β}
    (hf : Measurable f) (hg : Measurable g) :
    (L.map f).pair (L.map g) = L.map (fun x ↦ (f x, g x)) :=
  pair_eq (L.map_map measurable_fst (hf.prodMk hg)) (L.map_map measurable_snd (hf.prodMk hg))
end Prod
section Pi
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (J : Label R (∀ i, X i))

omit [RankedRing R] in
lemma event_coord (i : ι) {s : Set (X i)} (hs : MeasurableSet s) :
    (J.coord i).event s = J.event ((fun x ↦ x i) ⁻¹' s) :=
  J.event_map (measurable_pi_apply i) hs

omit [RankedRing R] in
lemma commutes_coord (i j : ι) : (J.coord i).Commutes (J.coord j) :=
  J.commutes_map _ _

lemma gen_pi :
    generateFrom (⋃ i, {t | ∃ s, MeasurableSet s ∧ (fun x ↦ x i) ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (∀ i, X i)) := by
  rw [← iSup_generateFrom]
  simp_rw [← comap_eq_generateFrom]
  rfl

lemma event_induction_pi₂ (K : Label S (∀ i, X i))
    (p : R → S → Prop) (closed : IsClosed {x : R × S | p x.1 x.2})
    (zero : p 0 0)
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (basic : ∀ i s, p ((J.coord i).event s) ((K.coord i).event s))
    (s) : p (J.event s) (K.event s) := by
  refine J.event_induction₂ K gen_pi p closed zero compl mul ?_ s
  intro _ h
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp h
  rw [← event_coord _ _ ht, ← event_coord _ _ ht]
  exact basic i t

lemma event_induction_pi
    (p : R → Prop) (closed : IsClosed {x | p x})
    (zero : p 0)
    (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (basic : ∀ i s, p ((J.coord i).event s))
    (s) : p (J.event s) :=
  J.event_induction_pi₂ J (fun a _ ↦ p a) (closed.preimage continuous_fst)
    zero (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) basic s
variable {J} {K : Label R (∀ i, X i)}

lemma ext_pi (h : ∀ i, J.coord i = K.coord i) : J = K :=
  ext fun s _ ↦ J.event_induction_pi₂ K Eq isClosed_diagonal rfl
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl)
    (fun i _ ↦ by rw [h]) s

lemma commute_pi {z : R}
    (h : ∀ i s, Commute z ((J.coord i).event s))
    (s) : Commute z (J.event s) :=
  J.event_induction_pi (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (.zero_right _) (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h s

lemma commutes_pi {L : Label R α}
    (h : ∀ i, L.Commutes (J.coord i)) : L.Commutes J :=
  fun s ↦ commute_pi (fun i ↦ h i s)

lemma pi_eq {M : ∀ i, Label R (X i)}
    (h : ∀ i, J.coord i = M i) : pi M = J := by
  have e : ∀ i, (pi M).coord i = M i :=
    pick_spec (p := fun K ↦ ∀ i, K.coord i = M i) ⟨J, h⟩
  exact ext_pi (fun i ↦ (e i).trans (h i).symm)

@[simp] lemma pi_coord : pi J.coord = J :=
  pi_eq fun _ ↦ rfl

lemma pi_map (L : Label R α) {f : ∀ i, α → X i}
    (hf : ∀ i, Measurable (f i)) :
    (pi fun i ↦ L.map (f i)) = L.map (fun x i ↦ f i x) :=
  pi_eq fun i ↦ L.map_map (measurable_pi_apply i) (Measurable.of_eval hf)
end Pi
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
section
variable {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob} {α : Type*} [MeasurableSpace α]
@[simp] theorem projDesk (L : Label X.End α) (s : Set α) :
    Conjectures.Bsd.RadcomMegaC07C08.Label.proj L s = L.proj s := rfl
theorem Intertwines.commP {L : Label X.End α} {M : Label Y.End α} {f : C.Arr}
    (h : L.Intertwines M f) (s : Set α) : Arr.comp f (L.proj s) = Arr.comp (M.proj s) f := h.comm s
theorem Same.projEqP {L : Label X.End α} {M : Label Y.End α}
    (h : L.Same M) (s : Set α) : L.proj s = M.proj s := h.proj_eq s
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label

-- C06.Label.Stable.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (L : Label X.End α)

lemma stable_bot : L.Stable ⊥ := ⟨bot_le, fun _ ↦ (Arr.map_bot _).le⟩

lemma stable_full : L.Stable X.full := ⟨le_rfl, fun s ↦ by
  simpa only [tgt_proj] using (L.proj s).map_le_full X.full⟩

lemma stable_cut (s) : L.Stable (L.cut s) :=
  ⟨L.cut_le_full _, fun _ ↦ L.proj_map_cut_le ..⟩

lemma intertwines_id : L.Intertwines L X.id := by
  refine ⟨by exact Arr.on_iff.mpr ⟨Ob.src_id X, Ob.tgt_id X⟩, fun s ↦ ?_⟩
  simp

lemma intertwines_proj (s) : L.Intertwines L (L.proj s) :=
  ⟨L.on_proj _, L.proj_comm s⟩
variable {L} {M : Label Y.End α} {N : Label Z.End α}
  {f g : C.Arr} {U V : C.Cut}

lemma Stable.inf (h : L.Stable U) (h' : L.Stable V) : L.Stable (U ⊓ V) :=
  ⟨inf_le_left.trans h.le_full, fun s ↦ le_inf
    ((Arr.map_mono _ inf_le_left).trans (h.map_le s))
    ((Arr.map_mono _ inf_le_right).trans (h'.map_le s))⟩

lemma Stable.sup (h : L.Stable U) (h' : L.Stable V) : L.Stable (U ⊔ V) :=
  ⟨sup_le h.le_full h'.le_full,
   fun s ↦ by rw [Arr.map_sup]; exact sup_le_sup (h.map_le s) (h'.map_le s)⟩

lemma Stable.map_proj (h : L.Stable U) (s) : (L.proj s).map U = U ⊓ L.cut s :=
  (L.isProj s).map_eq_inf (h.map_le s)

lemma Stable.apply_mem (h : L.Stable U) (s) {x} (hx : x ∈ U) : L.proj s x ∈ U :=
  h.map_le s ((L.proj s).mem_map_of_mem hx)

lemma Stable.split (h : L.Stable U) {s} (hs : MeasurableSet s) :
    U ⊓ L.cut s ⊔ U ⊓ L.cut sᶜ = U := by
  rw [← L.ker_proj hs]
  exact ((L.isProj s).stable_iff h.le_full).mp (h.map_le s)

lemma sup_inf_cut (h : L.Stable U) (k : L.Stable V) (s) :
    (U ⊔ V) ⊓ L.cut s = U ⊓ L.cut s ⊔ V ⊓ L.cut s := by
  rw [← h.map_proj, ← k.map_proj, ← (h.sup k).map_proj, Arr.map_sup]

lemma mkStable (hle : U ≤ X.full)
    (h : ∀ s, MeasurableSet s → (L.proj s).map U ≤ U) : L.Stable U :=
  ⟨hle, fun s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    rw [L.proj_nonmeas hs]; simp⟩

lemma stable_iff_split (hle : U ≤ X.full) :
    L.Stable U ↔ ∀ s, MeasurableSet s → U ⊓ L.cut s ⊔ U ⊓ L.cut sᶜ = U :=
  ⟨fun h _ hs ↦ h.split hs,
   fun h ↦ mkStable hle fun s hs ↦ ((L.isProj s).stable_iff hle).mpr
    (by rw [L.ker_proj hs]; exact h s hs)⟩

lemma mkIntertwines (hf : (Sheet.Arr.On f X Y))
    (h : ∀ s, MeasurableSet s → (Sheet.Arr.comp f (L.proj s)) = (Sheet.Arr.comp (M.proj s) f)) : L.Intertwines M f :=
  ⟨hf, fun s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    rw [projDesk, projDesk, L.proj_nonmeas hs, M.proj_nonmeas hs]; simp [hf.src,hf.tgt]⟩
namespace Intertwines
variable (h : L.Intertwines M f)
include h

lemma comm_apply (s) (x) : f (L.proj s x) = M.proj s (f x) :=
  Arr.congr_apply (h.commP s) x

lemma map_stable (hU : L.Stable U) : M.Stable (f.map U) := by
  refine ⟨(f.map_le_full _).trans (by rw [h.on.tgt]), fun s ↦ ?_⟩
  rw [← Arr.map_comp, ← h.commP s, Arr.map_comp]
  exact f.map_mono (hU.map_le s)

lemma comap_stable (hU : M.Stable U) : L.Stable (f.comap U) := by
  refine ⟨(f.comap_le_full _).trans (by rw [h.on.src]), fun s ↦ ?_⟩
  refine Arr.map_le_iff.mpr fun x hx ↦ Arr.mem_comap.mpr ⟨?_, ?_⟩
  · rw [h.on.src]
    exact (L.on_proj s).apply_mem _
  rw [h.comm_apply]
  exact hU.apply_mem s (Arr.mem_comap.mp hx).2

lemma stable_ker : L.Stable f.ker := h.comap_stable M.stable_bot

lemma stable_im : M.Stable f.im := by
  simpa [← h.on.src] using h.map_stable L.stable_full

lemma map_inf_cut (hU : L.Stable U) (s) :
    f.map (U ⊓ L.cut s) = f.map U ⊓ M.cut s := by
  rw [← hU.map_proj, ← (h.map_stable hU).map_proj, ← Arr.map_comp, ← Arr.map_comp, h.commP]

lemma map_cut (s) : f.map (L.cut s) = f.im ⊓ M.cut s := by
  rw [Arr.im, h.on.src]
  rw [← h.map_inf_cut L.stable_full]
  rw [inf_of_le_right (L.cut_le_full s)]

lemma map_cut_le (s) : f.map (L.cut s) ≤ M.cut s :=
  (h.map_cut s).le.trans inf_le_right

lemma andThen (k : M.Intertwines N g) : L.Intertwines N ((Sheet.Arr.comp g f)) :=
  ⟨k.on.comp h.on, fun s ↦ by
    rw [projDesk, projDesk, Arr.comp_assoc, h.commP, ← Arr.comp_assoc, k.commP, Arr.comp_assoc]⟩

omit h in
lemma comp (k : M.Intertwines N g) (h : L.Intertwines M f) :
    L.Intertwines N ((Sheet.Arr.comp g f)) := h.andThen k
end Intertwines

lemma of_map_cut_le (hf : (Sheet.Arr.On f X Y))
    (h : ∀ s, MeasurableSet s → f.map (L.cut s) ≤ M.cut s) :
    L.Intertwines M f := by
  refine mkIntertwines hf fun s hs ↦ ((L.isProj s).intertwine_iff (M.isProj s) hf).mpr
    ⟨h s hs, ?_⟩
  rw [L.ker_proj hs, M.ker_proj hs]
  exact h _ hs.compl
section Commutes
variable {K : Label X.End β}

lemma commutes_iff_stable :
    L.Commutes K ↔ ∀ t, L.Stable (K.cut t) := by
  constructor
  · intro h t
    refine ⟨K.cut_le_full _, fun s ↦ ?_⟩
    have h' : K.Intertwines K (L.proj s) :=
      ⟨L.on_proj _, h.proj_comm s⟩
    exact h'.map_cut_le t
  · intro h
    refine (commutes_iff _ _).mpr fun s t ↦ ?_
    have h' : K.Intertwines K (L.proj s) :=
      of_map_cut_le (L.on_proj _) fun t _ ↦ (h t).map_le s
    exact h'.commP t

lemma Commutes.stable_cut (h : L.Commutes K) (t) : L.Stable (K.cut t) :=
  commutes_iff_stable.mp h t

lemma Commutes.intertwines_proj (h : L.Commutes K) (t) : L.Intertwines L (K.proj t) :=
  ⟨K.on_proj _, h.symm.proj_comm t⟩
end Commutes

lemma Stable.map (h : L.Stable U) (k : α → β) : (L.map k).Stable U :=
  ⟨h.le_full, fun s ↦ by
    obtain ⟨t,e⟩ := L.event_map_mem k s
    rw [proj, ← e]
    exact h.map_le t⟩

lemma Intertwines.map (h : L.Intertwines M f) {k : α → β} (hk : Measurable k) :
    (L.map k).Intertwines (M.map k) f :=
  mkIntertwines h.on fun s hs ↦ by rw [proj_map _ hk hs, proj_map _ hk hs, h.commP]
section
omit [C.Length] [C.Ranked]

lemma comm_arr_sub {a a' : X.End} {b b' : Y.End}
    (h : (Sheet.Arr.comp f a.arr) = (Sheet.Arr.comp b.arr f)) (h' : (Sheet.Arr.comp f a'.arr) = (Sheet.Arr.comp b'.arr f)) :
    (Sheet.Arr.comp f ((a - a').arr)) = (Sheet.Arr.comp ((b - b').arr) f) := by
  change (Sheet.Arr.comp f ((a.arr + (-a').arr))) = (Sheet.Arr.comp ((b.arr + (-b').arr)) f)
  rw [Arr.comp_add _ (a.par (-a')), Arr.add_comp (b.par (-b')), h,
    Ob.Hom.arr_neg, Ob.Hom.arr_neg, Arr.comp_neg, h', Arr.neg_comp]

lemma comm_arr_mul {a a' : X.End} {b b' : Y.End}
    (h : (Sheet.Arr.comp f a.arr) = (Sheet.Arr.comp b.arr f)) (h' : (Sheet.Arr.comp f a'.arr) = (Sheet.Arr.comp b'.arr f)) :
    (Sheet.Arr.comp f ((a * a').arr)) = (Sheet.Arr.comp ((b * b').arr) f) := by
  rw [Ob.Hom.arr_mul, Ob.Hom.arr_mul, ← Arr.comp_assoc, h, Arr.comp_assoc, h', Arr.comp_assoc]

lemma comm_arr_one (hf : (Sheet.Arr.On f X Y)) :
    (Sheet.Arr.comp f ((1 : X.End).arr)) = (Sheet.Arr.comp ((1 : Y.End).arr) f) := by
  simp [← hf.src, ← hf.tgt]
end
open MeasurableSpace

lemma stable_of_generateFrom {G : Set (Set α)} (hG : generateFrom G = ‹_›)
    (hle : U ≤ X.full) (h : ∀ s ∈ G, (L.proj s).map U ≤ U) : L.Stable U := by
  refine ⟨hle, L.event_induction hG (fun a ↦ a.arr.map U ≤ U)
    (isClosed_le (Arr.continuous_map₂.comp (Ob.Hom.continuous_arr.prodMk continuous_const)) continuous_const) (by simp) ?_ ?_ h⟩
  · intro a ha
    apply Arr.map_le_iff.mpr
    intro x hx
    change (X.id - a.arr) x ∈ U
    rw [Arr.sub_apply (by simp), Ob.id_apply (hle hx)]
    exact U.sub_mem hx (ha (a.arr.mem_map_of_mem hx))
  · intro a b ha hb
    rw [Ob.Hom.arr_mul, Arr.map_comp]
    exact (a.arr.map_mono hb).trans ha

lemma intertwines_of_generateFrom {G : Set (Set α)} (hG : generateFrom G = ‹_›)
    (hf : (Sheet.Arr.On f X Y)) (h : ∀ s ∈ G, (Sheet.Arr.comp f (L.proj s)) = (Sheet.Arr.comp (M.proj s) f)) : L.Intertwines M f :=
  ⟨hf, L.event_induction₂ M hG (fun a b ↦ (Sheet.Arr.comp f a.arr) = (Sheet.Arr.comp b.arr f))
    (isClosed_eq (Arr.continuous_comp.comp (continuous_const.prodMk (Ob.Hom.continuous_arr.comp continuous_fst)))
      (Arr.continuous_comp.comp ((Ob.Hom.continuous_arr.comp continuous_snd).prodMk continuous_const)))
    (by simp [hf.src,hf.tgt]) (fun _ _ ↦ comm_arr_sub (comm_arr_one hf))
    (fun _ _ _ _ ↦ comm_arr_mul) h⟩
section Prod
variable {J : Label X.End (α × β)} {K : Label Y.End (α × β)}

lemma Stable.fst (h : J.Stable U) : J.fst.Stable U := h.map _

lemma Intertwines.fst (h : J.Intertwines K f) : J.fst.Intertwines K.fst f :=
  h.map measurable_fst

lemma Stable.snd (h : J.Stable U) : J.snd.Stable U := h.map _

lemma Intertwines.snd (h : J.Intertwines K f) : J.snd.Intertwines K.snd f :=
  h.map measurable_snd

lemma stable_prod (h : J.fst.Stable U) (k : J.snd.Stable U) : J.Stable U := by
  apply stable_of_generateFrom gen_prod h.le_full
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · rw [← J.proj_fst hs]; exact h.map_le s
  · rw [← J.proj_snd hs]; exact k.map_le s

lemma intertwines_prod (h : J.fst.Intertwines K.fst f)
    (k : J.snd.Intertwines K.snd f) : J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_prod h.on
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · rw [← J.proj_fst hs, ← K.proj_fst hs]; exact h.commP s
  · rw [← J.proj_snd hs, ← K.proj_snd hs]; exact k.commP s
end Prod
section Pi
variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
  {J : Label X.End (∀ i, A i)} {K : Label Y.End (∀ i, A i)}

lemma Stable.coord (h : J.Stable U) (i) : (J.coord i).Stable U := h.map _

lemma Intertwines.coord (h : J.Intertwines K f) (i) :
    (J.coord i).Intertwines (K.coord i) f := h.map (measurable_pi_apply i)

lemma proj_coord (J : Label X.End (∀ i, A i)) {i} {s : Set (A i)} (hs : MeasurableSet s) :
    (J.coord i).proj s = J.proj ((fun x ↦ x i) ⁻¹' s) :=
  J.proj_map (measurable_pi_apply _) hs

lemma stable_pi (hle : U ≤ X.full) (h : ∀ i, (J.coord i).Stable U) : J.Stable U := by
  apply stable_of_generateFrom gen_pi hle
  intro t ht
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp ht
  rw [← J.proj_coord hs]
  exact (h i).map_le _

lemma intertwines_pi (hf : (Sheet.Arr.On f X Y))
    (h : ∀ i, (J.coord i).Intertwines (K.coord i) f) : J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_pi hf
  intro t ht
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp ht
  rw [← J.proj_coord hs, ← K.proj_coord hs]
  exact (h i).commP _
end Pi
namespace Intertwines

lemma cancel_mono (k : M.Intertwines N g) (m : g.Mono) (hf : (Sheet.Arr.On f X Y))
    (h : L.Intertwines N ((Sheet.Arr.comp g f))) : L.Intertwines M f := by
  have hg := k.on
  refine ⟨hf, fun s ↦ m.cancel (by exact Eq.trans (Eq.trans (Arr.tgt_comp f (Conjectures.Bsd.RadcomMegaC07C08.Label.proj L s)) (Arr.on_iff.mp hf).right) (Eq.symm (Arr.on_iff.mp hg).left)) (by simp [hg.src]) ?_⟩
  rw [projDesk, projDesk, ← Arr.comp_assoc, h.commP, ← Arr.comp_assoc g, k.commP, Arr.comp_assoc]

lemma cancel_epi (h : L.Intertwines M f) (e : f.Epi) (hg : (Sheet.Arr.On g Y Z))
    (k : L.Intertwines N ((Sheet.Arr.comp g f))) : M.Intertwines N g := by
  have hf := h.on
  refine ⟨hg, fun s ↦ e.cancel (by simp [hf.tgt]) (by exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Eq.trans (Arr.src_comp (Conjectures.Bsd.RadcomMegaC07C08.Label.proj N s) g) (Arr.on_iff.mp hg).left))) ?_⟩
  rw [projDesk, projDesk, Arr.comp_assoc, ← h.commP, ← Arr.comp_assoc, k.commP, Arr.comp_assoc]

lemma inv (h : L.Intertwines M f) (hf : f.Iso) : M.Intertwines L f.inv := by
  have hon := h.on
  apply h.cancel_mono hf.mono (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hon).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hon).left⟩)
  rw [hf.comp_inv, hon.tgt]
  exact M.intertwines_id

lemma eq {M : Label X.End α} (h : L.Intertwines M X.id) : L = M :=
  ext_proj' fun s ↦ by simpa using h.commP s

lemma eq_src {L' : Label X.End α} (h : L.Intertwines M f) (m : f.Mono)
    (k : L'.Intertwines M f) : L = L' := by
  apply eq
  apply k.cancel_mono m (by exact Arr.on_iff.mpr ⟨Ob.src_id X, Ob.tgt_id X⟩)
  have hf := h.on
  simpa [← hf.src] using h

lemma eq_tgt {M' : Label Y.End α} (h : L.Intertwines M f) (e : f.Epi)
    (k : L.Intertwines M' f) : M = M' := by
  apply eq
  apply h.cancel_epi e (by exact Arr.on_iff.mpr ⟨Ob.src_id Y, Ob.tgt_id Y⟩)
  have hf := k.on
  simpa [← hf.tgt] using k

lemma comap_cut (h : L.Intertwines M f) (s) :
    f.comap (M.cut s) = L.cut s ⊔ f.ker := by
  have e : f.map (L.cut s) = f.map (f.comap (M.cut s)) := by rw [h.map_cut, Arr.map_comap]
  apply le_antisymm
  · intro x hx
    have : x ∈ f.comap (f.map (L.cut s)) := by
      rw [e]
      exact ⟨hx.1, _, hx, rfl⟩
    rw [Arr.comap_map, sup_comm, h.on.src, inf_of_le_left (L.cut_le_full _)] at this
    exact this
  refine sup_le ((Arr.map_le_iff_le_comap ?_).mp (h.map_cut_le s)) (f.comap_mono bot_le)
  rw [h.on.src]; exact L.cut_le_full _

lemma comap_cut_mono (h : L.Intertwines M f) (m : f.Mono) (s) :
    f.comap (M.cut s) = L.cut s := by
  rw [h.comap_cut, m, sup_bot_eq]

lemma map_cut_epi (h : L.Intertwines M f) (e : f.Epi) (s) :
    f.map (L.cut s) = M.cut s := by
  rw [h.map_cut, e, h.on.tgt, inf_of_le_right (M.cut_le_full _)]

lemma len_inf_cut (h : L.Intertwines M f) (m : f.Mono) (s) :
    len (f.im ⊓ M.cut s) = len (L.cut s) := by
  rw [← h.map_cut]
  apply m.len_map
  rw [h.on.src]
  exact L.cut_le_full _

lemma law_le (h : L.Intertwines M f) (m : f.Mono) : L.law ≤ M.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs, L.rr_event, M.rr_event,
    ← L.len_cut, ← M.len_cut, ← h.len_inf_cut m]
  exact ENNReal.ofReal_le_ofReal (len_mono inf_le_right)

lemma law_ge (h : L.Intertwines M f) (e : f.Epi) : M.law ≤ L.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs, L.rr_event, M.rr_event,
    ← L.len_cut, ← M.len_cut, ← h.map_cut_epi e]
  exact ENNReal.ofReal_le_ofReal (f.len_map_le _)

lemma law_eq (h : L.Intertwines M f) (hi : f.Iso) : L.law = M.law :=
  le_antisymm (h.law_le hi.mono) (h.law_ge hi.epi)

lemma law_add (h : L.Intertwines M f) (k : M.Intertwines N g)
    (mf : f.Mono) (eg : g.Epi) (ex : f.im = g.ker) :
    M.law = L.law + N.law := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.add_apply, M.law_apply hs, L.law_apply hs, N.law_apply hs,
    L.rr_event, M.rr_event, N.rr_event, ← L.len_cut, ← M.len_cut, ← N.len_cut,
    ← ENNReal.ofReal_add (Cut.len_nonneg _) (Cut.len_nonneg _), add_comm,
    ← h.len_inf_cut mf, ex, inf_comm, ← k.map_cut_epi eg, g.len_map_add]
  rw [k.on.src]
  exact M.cut_le_full _
end Intertwines

lemma isClosed_stable (L : Label X.End α) : IsClosed {U | L.Stable U} := by
  have h := (isClosed_le continuous_id (continuous_const (y := X.full))).inter
    (isClosed_iInter (fun s ↦ isClosed_le (L.proj s).continuous_map continuous_id))
  convert h using 1
  ext U
  rw [mem_inter_iff, mem_iInter]
  exact ⟨fun h ↦ ⟨h.le_full,h.map_le⟩, fun h ↦ ⟨h.1,h.2⟩⟩
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Label.Extension.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
open scoped RankedRing symmDiff
namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
open MeasurableSpace

structure OnGen (A : Set (Set α)) (e : Set α → R) : Prop where
  alg : IsSetAlgebra A
  gen : generateFrom A = ‹MeasurableSpace α›
  top : e univ = 1
  compl {s} : s ∈ A → e sᶜ = 1 - e s
  inter {s t} : s ∈ A → t ∈ A → e (s ∩ t) = e s * e t
namespace OnGen
variable {A : Set (Set α)} {e : Set α → R}
variable (h : OnGen A e)
include h
section
omit [MetricSpace R]
variable {s t : Set α}

lemma bot : e ∅ = 0 := by
  rw [← compl_univ, h.compl h.alg.univ_mem, h.top, sub_self]

lemma idem (hs : s ∈ A) : IsIdempotentElem (e s) :=
  (h.inter hs hs).symm.trans (congrArg e (inter_self _))

lemma orth (hs : s ∈ A) (ht : t ∈ A) (hd : Disjoint s t) : e s * e t = 0 := by
  rw [← h.inter hs ht, hd.inter_eq, h.bot]

lemma union (hs : s ∈ A) (ht : t ∈ A) (hd : Disjoint s t) : e (s ∪ t) = e s + e t := by
  have a := h.alg.compl_mem hs
  have b := h.alg.compl_mem ht
  rw [← compl_compl (s ∪ t), compl_union, h.compl (h.alg.inter_mem a b), h.inter a b,
    h.compl hs, h.compl ht, sub_mul, one_mul, mul_sub, mul_one, h.orth hs ht hd]
  abel

lemma sdiff (hs : s ∈ A) (ht : t ∈ A) : e (s \ t) = e s - e (s ∩ t) := by
  rw [sdiff_eq, h.inter hs (h.alg.compl_mem ht), h.compl ht, mul_sub, mul_one, h.inter hs ht]
end
variable {s t : Set α}
variable [RankedRing R]

lemma dist_eq (hs : s ∈ A) (ht : t ∈ A) : dist (e s) (e t) = rr (e (s ∆ t)) := by
  have a := h.alg.sdiff_mem hs ht
  have b := h.alg.sdiff_mem ht hs
  have d : Disjoint (s \ t) (t \ s) := disjoint_left.2 fun _ ha hb ↦ ha.2 hb.1
  have u : e (s ∆ t) = e (s \ t) + e (t \ s) := h.union a b d
  rw [u, rr_add_eq_rr_sub (h.idem a) (h.idem b) (h.orth a b d) (h.orth b a d.symm),
    h.sdiff hs ht, h.sdiff ht hs, inter_comm s t, sub_sub_sub_cancel_right, rr_sub_eq_dist]

lemma exists_measure
    (hc : ∀ s : ℕ → Set α, (∀ i, s i ∈ A) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ μ : Measure α, ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s)) := by
  have ha := h.alg.isSetRing
  let m := ha.addContent_of_union (fun s ↦ ENNReal.ofReal (rr (e s)))
    (by simp [h.bot])
    (fun hs ht hd ↦ by
      rw [h.union hs ht hd, rr_add_of_orthogonal (h.idem hs) (h.idem ht)
        (h.orth hs ht hd) (h.orth ht hs hd.symm),
        ENNReal.ofReal_add (rr_nonneg _) (rr_nonneg _)])
  have hm : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum ha (fun _ h₁ ↦
      addContent_iUnion_eq_sum_of_tendsto_zero ha m
        (fun _ _ ↦ ENNReal.ofReal_ne_top) ?_ h₁)
    intro s hs ha he
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_rr.tendsto _).comp (hc s hs ha he))
    rw [rr_zero, ENNReal.ofReal_zero] at ht
    exact ht
  exact ⟨_, fun _ hs ↦ m.measure_eq ha.isSetSemiring h.gen.symm hm hs⟩
end OnGen
section Measured

private lemma denseEq {δ γ : Type*} [TopologicalSpace δ] [TopologicalSpace γ] [T2Space γ]
    {d : Set δ} (hd : Dense d) {f g : δ → γ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ d, f x = g x) (x : δ) : f x = g x :=
  closure_minimal (t := {x | f x = g x}) (fun x hx ↦ h x hx) (isClosed_eq hf hg) (hd x)
variable {μ : Measure α}

private def mc (s : MeasuredSets μ) : MeasuredSets μ := ⟨s.1ᶜ, s.2.compl⟩

private def mi (s t : MeasuredSets μ) : MeasuredSets μ := ⟨s.1 ∩ t.1, s.2.inter t.2⟩

private lemma cont_mc : Continuous (mc (μ := μ)) := by
  refine (LipschitzWith.of_edist_le fun s t ↦ ?_).continuous
  change μ (s.1ᶜ ∆ t.1ᶜ) ≤ μ (s.1 ∆ t.1)
  exact measure_mono (by grind)

private lemma cont_mi : Continuous (Function.uncurry (mi (μ := μ))) := by
  refine LipschitzWith.continuous (K := 1 + 1) (.uncurry ?_ ?_)
  · exact fun z ↦ .of_edist_le fun s t ↦ show μ ((s.1 ∩ z.1) ∆ (t.1 ∩ z.1)) ≤ μ (s.1 ∆ t.1)
      from measure_mono (by grind)
  · exact fun z ↦ .of_edist_le fun s t ↦ show μ ((z.1 ∩ s.1) ∆ (z.1 ∩ t.1)) ≤ μ (s.1 ∆ t.1)
      from measure_mono (by grind)
end Measured
namespace OnGen
variable {A : Set (Set α)} {e : Set α → R}
variable (h : OnGen A e)
include h

omit [MetricSpace R] in
lemma meas {s} (hs : s ∈ A) : MeasurableSet s := by
  rw [← h.gen]
  exact GenerateMeasurable.basic _ hs

omit [MetricSpace R] in
private lemma dense (μ : Measure α) [IsFiniteMeasure μ] :
    Dense {s : MeasuredSets μ | s.1 ∈ A} := by
  rw [EMetric.dense_iff]
  intro s r hr
  obtain ⟨t, ht, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) h.alg.isSetRing
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr h.alg.univ_mem, by simp⟩
    h.gen.symm s.2 hr
  exact ⟨⟨t, h.meas ht⟩, hd, ht⟩
variable [RankedRing R]

private lemma exists_continuous [CompleteSpace R]
    (μ : Measure α) [IsFiniteMeasure μ]
    (hm : ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s))) :
    ∃ f : MeasuredSets μ → R, Continuous f ∧ (∀ s, s.1 ∈ A → f s = e s.1) := by
  let d := {s : MeasuredSets μ | s.1 ∈ A}
  let f : d → R := fun s ↦ e s.val.1
  have hl : LipschitzWith 1 f := by
    refine .of_edist_le fun s t ↦ ?_
    rw [edist_dist]
    change ENNReal.ofReal (dist (e _) (e _)) ≤ μ (s.val.1 ∆ t.val.1)
    rw [h.dist_eq s.property t.property, hm]
    exact h.alg.union_mem (h.alg.sdiff_mem s.property t.property) (h.alg.sdiff_mem t.property s.property)
  have hd : Dense d := h.dense μ
  exact ⟨_, (hd.uniformContinuous_extend hl.uniformContinuous).continuous,
    fun s hs ↦ hd.extend_eq hl.continuous ⟨s, hs⟩⟩

lemma exists_of_law [CompleteSpace R] (μ : Measure α)
    (hm : ∀ s ∈ A, μ s = ENNReal.ofReal (rr (e s))) :
    ∃ L : Label R α, L.law = μ ∧ ∀ s ∈ A, L.event s = e s := by
  have : IsFiniteMeasure μ := ⟨(hm _ h.alg.univ_mem).trans_lt ENNReal.ofReal_lt_top⟩
  have hd := h.dense μ
  obtain ⟨f, cf, ef⟩ := h.exists_continuous μ hm
  have fc (s) : f (mc s) = 1 - f s :=
    denseEq hd (cf.comp cont_mc) (continuous_const.sub cf)
      (fun t ht ↦ (ef _ (h.alg.compl_mem ht)).trans
        ((h.compl ht).trans (congrArg (1 - ·) (ef t ht).symm))) s
  have fi (s t) : f (mi s t) = f s * f t :=
    denseEq (hd.prod hd) (cf.comp cont_mi) ((cf.comp continuous_fst).mul (cf.comp continuous_snd))
      (fun z hz ↦ (ef _ (h.alg.inter_mem hz.1 hz.2)).trans
        ((h.inter hz.1 hz.2).trans (congrArg₂ (· * ·) (ef z.1 hz.1).symm (ef z.2 hz.2).symm))) (s, t)
  have fm (s : MeasuredSets μ) : μ s.1 = ENNReal.ofReal (rr (f s)) :=
    denseEq hd MeasuredSets.continuous_measure
      (ENNReal.continuous_ofReal.comp (continuous_rr.comp cf))
      (fun t ht ↦ (hm _ ht).trans (congrArg (fun x ↦ ENNReal.ofReal (rr x)) (ef t ht).symm)) s
  let L : Label R α := {
    event := fun s ↦ if hs : MeasurableSet s then f ⟨s, hs⟩ else 0
    law := μ
    event_univ := by rw [dite_eq_left .univ]; exact (ef _ h.alg.univ_mem).trans h.top
    event_compl := fun hs ↦ by rw [dite_eq_left hs.compl, dite_eq_left hs]; exact fc ⟨_, hs⟩
    event_inter := fun hs ht ↦ by
      rw [dite_eq_left (hs.inter ht), dite_eq_left hs, dite_eq_left ht]; exact fi ⟨_, hs⟩ ⟨_, ht⟩
    event_nonmeas := fun hs ↦ dite_eq_right hs
    law_apply := fun hs ↦ by rw [dite_eq_left hs]; exact fm ⟨_, hs⟩ }
  exact ⟨L, rfl, fun s hs ↦ by simp only [L, dite_eq_left (h.meas hs)]; exact ef _ hs⟩

lemma exists_of_cont [CompleteSpace R]
    (hc : ∀ s : ℕ → Set α, (∀ i, s i ∈ A) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ L : Label R α, ∀ s ∈ A, L.event s = e s := by
  obtain ⟨μ, hm⟩ := h.exists_measure hc
  obtain ⟨L, -, hl⟩ := h.exists_of_law μ hm
  exact ⟨L, hl⟩
end OnGen

lemma exists_of_event [RankedRing R] (e : Set α → R) (h1 : e univ = 1)
    (hc : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t)
    (hz : ∀ s : ℕ → Set α, (∀ i, MeasurableSet (s i)) → Antitone s → (⋂ i, s i) = ∅ →
      Tendsto (fun i ↦ e (s i)) atTop (𝓝 0)) :
    ∃ L : Label R α, ∀ s, MeasurableSet s → L.event s = e s := by
  have h : OnGen {s | MeasurableSet s} e :=
    ⟨⟨MeasurableSet.empty, fun _ h ↦ MeasurableSet.compl h,
      fun _ _ h k ↦ MeasurableSet.union h k⟩, generateFrom_measurableSet, h1, hc, hi⟩
  obtain ⟨μ, hm⟩ := h.exists_measure hz
  exact ⟨ofEvent e μ h1 hc hi (fun hs ↦ hm _ hs), fun _ hs ↦ event_ofEvent hs⟩
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end
