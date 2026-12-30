import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P039
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal.Link
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage} {P:StagePortal s C D}
variable {X Y Z:ObFam C} {x y z:D.Obj}
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
lemma iso_mem_cut {a} {U:X.Cuts} :
    l.iso a∈l.cut U↔a∈P.transCut l.bound U:=by
  simp [cut,Iso.hom_apply]
lemma cut_eq_map (U:X.Cuts) :
    l.cut U=l.iso.hom.map (P.transCut l.bound U):=by
  have:l.iso.hom.comap (l.cut U)=P.transCut l.bound U :=
    Cut.ext fun _=>l.iso_mem_cut
  rw [← this,Hom.map_comap_of_surjective l.iso.surjective]
lemma cut_surj:Function.Surjective l.cut:=by
  intro V
  obtain ⟨U,hU⟩:=P.transCut_surj l.bound (l.iso.hom.comap V)
  exact ⟨U,by rw [l.cut_eq_map,hU,Hom.map_comap_of_surjective l.iso.surjective]⟩
lemma reads_len (U:X.Cuts):s.Reads (fun i=>len (U i)) (len (l.cut U)):=by
  rw [cut_eq_map,Hom.len_map_of_injective l.iso.injective]
  exact P.transCut_len ..
@[simp] theorem cut_top:l.cut (fun _=>⊤) = ⊤ := by
  simp [cut,P.transCut_top]
@[simp] theorem cut_bot:l.cut (fun _=>⊥) = ⊥ := by
  simp [cut_eq_map,P.transCut_bot]
lemma cut_inf (U V:X.Cuts) :
    l.cut (fun i=>U i⊓V i)=l.cut U⊓l.cut V:=by
  unfold cut
  rw [P.transCut_inf,Hom.comap_inf]
lemma cut_sup (U V:X.Cuts) :
    l.cut (fun i=>U i⊔V i)=l.cut U⊔l.cut V:=by
  simp_rw [cut_eq_map,P.transCut_sup,Hom.map_sup]
lemma cut_mono {U V:X.Cuts} (h:∀ i,U i≤V i):l.cut U≤l.cut V:=by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg _ (funext fun i=>inf_eq_left.mpr (h i))
lemma reads_gap (U V:X.Cuts) :
    s.Reads (fun i=>gap (U i) (V i)) (gap (l.cut U) (l.cut V)):=by
  rw [gap, ← cut_inf]
  exact (l.reads_len _).sub (l.reads_len _)
include l in
lemma reads_vol:s.Reads (fun i=>(X i).vol) x.vol:=by
  simpa using l.reads_len (fun _=>⊤)
lemma map_iso_apply (f:X.Arrow Y) (a) :
    l.map m f (l.iso a)=m.iso (P.transMap l.bound m.bound f a):=by
  simp [map,Iso.hom_apply]
lemma map_comp (g:Y.Arrow Z) (f:X.Arrow Y) :
    l.map n (fun i=>(g i).comp (f i))=(m.map n g).comp (l.map m f):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  obtain ⟨a,rfl⟩:=l.iso.surjective a
  simp [map_iso_apply,P.transMap_comp l.bound m.bound]
lemma map_comp_apply (g:Y.Arrow Z) (f:X.Arrow Y) (a) :
    l.map n (fun i=>(g i).comp (f i)) a=m.map n g (l.map m f a):=by
  rw [l.map_comp m]
  rfl
lemma map_add (f g:X.Arrow Y) :
    l.map m (fun i=>f i+g i)=l.map m f+l.map m g:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  obtain ⟨a,rfl⟩:=l.iso.surjective a
  simp [map_iso_apply,P.transMap_add]
@[simp] theorem map_zero:l.map m (fun _=>0)=0:=by
  simpa using l.map_add m (fun _=>0) (fun _=>0)
lemma map_neg (f:X.Arrow Y) :
    l.map m (fun i => - f i) = - l.map m f:=by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  simp
lemma map_sub (f g:X.Arrow Y) :
    l.map m (fun i=>f i - g i)=l.map m f - l.map m g:=by
  simp [sub_eq_add_neg,map_add,map_neg]
lemma map_sum {κ:Type*} (f:κ→X.Arrow Y) (t:Finset κ) :
    l.map m (fun i => ∑ j∈t,f j i) = ∑ j∈t,l.map m (f j):=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp
  | insert j t hj ih=>simp_rw [Finset.sum_insert hj,map_add,ih]
@[simp] theorem map_id:l.map l (fun i=>(X i).id)=x.id:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  obtain ⟨a,rfl⟩:=l.iso.surjective a
  simp [map_iso_apply,P.transMap_id]
@[simp] theorem map_relink (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x y)) :
    l.map (l.relink e) (fun i=>(X i).id)=e.hom:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  obtain ⟨a,rfl⟩:=l.iso.surjective a
  rw [map_iso_apply,P.transMap_id]
  rfl
lemma ext {l l':P.Link X x}
    (h:l.map l' (fun i=>(X i).id)=x.id):l=l':=by
  have:l.iso=l'.iso:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Iso.ext;intro a
    rw [← Obj.id_apply (l.iso a), ← h,map_iso_apply,P.transMap_id]
    rfl
  cases l;cases l';cases this;rfl
lemma relink_map (f:X.Arrow Y) (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso y z)) :
    l.map (m.relink e) f=e.hom.comp (l.map m f):=by
  rw [← m.map_relink e, ← map_comp]
  rfl
lemma cut_map (f:X.Arrow Y) (U:X.Cuts) :
    m.cut (fun i=>(f i).map (U i))=(l.map m f).map (l.cut U):=by
  rw [cut_eq_map,P.transCut_map l.bound, ← Hom.comp_map,cut_eq_map, ← Hom.comp_map]
  congr 1
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  exact (l.map_iso_apply m f a).symm
lemma cut_comap (f:X.Arrow Y) (V:Y.Cuts) :
    l.cut (fun i=>(f i).comap (V i))=(l.map m f).comap (m.cut V):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro a
  obtain ⟨a,rfl⟩:=l.iso.surjective a
  rw [iso_mem_cut,Hom.mem_comap,map_iso_apply,iso_mem_cut,
      P.transCut_comap _ m.bound,Hom.mem_comap]
lemma cut_range (f:X.Arrow Y) :
    m.cut (fun i=>(f i).range)=(l.map m f).range:=by
  simpa using l.cut_map m f (fun _=>⊤)
lemma cut_ker (f:X.Arrow Y) :
    l.cut (fun i=>(f i).ker)=(l.map m f).ker:=by
  simpa using l.cut_comap m f (fun _=>⊥)
lemma injective {f:X.Arrow Y} (hf:∀ i,Function.Injective (f i)) :
    Function.Injective (l.map m f):=by
  rw [← Hom.ker_eq_bot, ← cut_ker]
  simp [Hom.ker_eq_bot.mpr (hf _)]
lemma surjective {f:X.Arrow Y} (hf:∀ i,Function.Surjective (f i)) :
    Function.Surjective (l.map m f):=by
  rw [← Hom.range_eq_top, ← cut_range]
  simp [Hom.range_eq_top.mpr (hf _)]
lemma bijective {f:X.Arrow Y} (hf:∀ i,Function.Bijective (f i)) :
    Function.Bijective (l.map m f) :=
  ⟨l.injective m fun i=>(hf i).1,l.surjective m fun i=>(hf i).2⟩
def mapIso (e:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Iso (X i) (Y i))):(OAI.NumberTheory.RFS.Stage.Obj.Iso x y) :=
  ⟨l.map m (fun i=>(e i).hom),l.bijective m fun i=>(e i).bijective⟩
def compare (l':P.Link X y):(OAI.NumberTheory.RFS.Stage.Obj.Iso x y) :=
  l.mapIso l' (fun _=>Iso.refl _)
section
variable [D.Strict]
lemma cut_le_iff {U V:X.Cuts} :
    l.cut U≤l.cut V↔s.Reads (fun i=>gap (U i) (V i)) 0:=by
  rw [← gap_eq_zero]
  exact ⟨fun h=>h ▸ l.reads_gap U V,(l.reads_gap U V).unique⟩
lemma cut_mono' {U V:X.Cuts} (h:∀ᶠ i in s.filter,U i≤V i) :
    l.cut U≤l.cut V :=
  l.cut_le_iff.mpr <| s.reads_zero.congr' <| h.mono fun _ hi=>by
    rw [gap,inf_eq_left.mpr hi,sub_self]
lemma cut_congr' {U V:X.Cuts} (h:∀ᶠ i in s.filter,U i=V i) :
    l.cut U=l.cut V :=
  le_antisymm (l.cut_mono' (h.mono fun _=>Eq.le)) (l.cut_mono' (h.mono fun _=>Eq.ge))
lemma map_congr' {f g:X.Arrow Y} (h:∀ᶠ i in s.filter,f i=g i) :
    l.map m f=l.map m g:=by
  have hk:(l.map m f - l.map m g).ker = ⊤ := by
    rw [← map_sub, ← cut_ker, ← l.cut_top]
    refine l.cut_congr' (h.mono fun i hi => ?_)
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx;simp [hi]
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  have:a∈(l.map m f - l.map m g).ker:=hk.symm ▸ Cut.mem_top
  simpa [sub_eq_zero] using this
lemma injective' {f:X.Arrow Y} (hf:∀ᶠ i in s.filter,Function.Injective (f i)) :
    Function.Injective (l.map m f):=by
  rw [← Hom.ker_eq_bot, ← cut_ker, ← l.cut_bot]
  exact l.cut_congr' (hf.mono fun _=>Hom.ker_eq_bot.mpr)
lemma surjective' {f:X.Arrow Y} (hf:∀ᶠ i in s.filter,Function.Surjective (f i)) :
    Function.Surjective (l.map m f):=by
  rw [← Hom.range_eq_top, ← cut_range, ← m.cut_top]
  exact m.cut_congr' (hf.mono fun _=>Hom.range_eq_top.mpr)
end
end OAI.NumberTheory.RFS.StagePortal.Link
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
structure Forest (s:ScoreScale I) (C:I→Stage) where
  M:∀ i,(C i).Motion
  J:Type 1
  S:J→ObFam C
  cover (X:ObFam C):∃ j,Nonempty (∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Iso (S j i) (X i)))
namespace Forest
lemma exists_of_bounded (s:ScoreScale I) [∀ i,(C i).Bounded]
    (M:∀ i,(C i).Motion):∃ F:Forest s C,F.M=M:=by
  choose J Y h using fun i=>Bounded.skeleton (C:=C i)
  refine ⟨⟨M, ∀ i,J i,fun j i=>Y i (j i), ?_⟩,rfl⟩
  intro X
  choose j hj using fun i=>h i (X i)
  exact ⟨j,⟨fun i=>(hj i).some.symm⟩⟩
variable (F:Forest s C)
structure Edge (j k:F.J) where
  f:(F.S k).Arrow (F.S j)
  epic:s.Reads (fun i=>gap ⊤ (f i).range) 0
inductive Path:F.J→Type 1
  | root (j):Path j
  | step {j k} (p:Path j) (e:F.Edge j k):Path k
structure Node where
  j:F.J
  p:F.Path j
namespace Node
variable {F}
def child (a:F.Node) {k} (e:F.Edge a.j k):F.Node:=⟨_,a.p.step e⟩
def Next (a b:F.Node):Prop :=
  ∃ k, ∃ e:F.Edge a.j k,b=a.child e
instance:Preorder F.Node where
  le:=Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _:=Relation.ReflTransGen.trans
lemma le_child (a:F.Node) {k} (e:F.Edge a.j k):a≤a.child e :=
  Relation.ReflTransGen.single ⟨_,e,rfl⟩
lemma induction {a:F.Node} {P:F.Node→Prop}
    (ha:P a)
    (step:∀ b≥a,P b → ∀ k (e:F.Edge b.j k),P (b.child e)) :
    ∀ b≥a,P b:=by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl=>exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩:=g
    exact step _ h ih k e
end Node
def filter:Filter F.Node where
  sets:={u | ∀ a, ∃ b≥a, ∀ c≥b,c∈u}
  univ_sets _:=⟨_,le_rfl,fun _ _=>trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩:=h a
    ⟨b,hb,fun c hc=>h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩:=h a
    let ⟨d,hd,j'⟩:=h' b
    ⟨d,hb.trans hd,fun c hc=>⟨j c (hd.trans hc),j' c hc⟩⟩
lemma eventually {p:F.Node→Prop} :
    (∀ᶠ a in F.filter,p a) ↔ ∀ a, ∃ b≥a, ∀ c≥b,p c:=Iff.rfl
abbrev DataAt (X:ObFam C) (a:F.Node):=∀ i,F.S a.j i→X i
def Compat {X:ObFam C} (x:∀ a,F.DataAt X a) (a:F.Node):Prop :=
  ∀ (k) (e:F.Edge a.j k) i v,x (a.child e) i v=x a i (e.f i v)
abbrev restrictData {X:ObFam C} {a:F.Node} (v:F.DataAt X a)
    {k} (e:F.Edge a.j k):F.DataAt X (a.child e):=fun i w=>v i (e.f i w)
lemma section_rec (D:F.Node→Type 1)
    (base:∀ j,D ⟨_, .root j⟩)
    (step:∀ (a:F.Node) (k) (e:F.Edge a.j k),D a→D (a.child e)) :
    ∃ x:∀ a,D a,
      (∀ j,x ⟨_, .root j⟩=base j) ∧
      ∀ a k (e:F.Edge a.j k),x (a.child e)=step a k e (x a) :=
  ⟨fun a=>Path.rec (motive:=fun j p=>D ⟨j,p⟩) base
    (fun p e=>step ⟨_,p⟩ _ e) a.p,fun _=>rfl,fun _ _ _=>rfl⟩
lemma patch {X:ObFam C} (P:∀ a,F.DataAt X a→Prop)
    (exists_loc:∀ a, ∃ b≥a, ∃ v,P b v)
    (persists:∀ᶠ a in F.filter, ∀ v,P a v →
      ∀ k (e:F.Edge a.j k),P (a.child e) (F.restrictData v e)) :
    ∃ x:∀ a,F.DataAt X a, ∀ᶠ a in F.filter,P a (x a)∧F.Compat x a:=by
  classical
  let fixAt (a) (v) :=
    if P a v then v else if h:∃ v,P a v then h.choose else v
  have spec a v (h:∃ v,P a v):P a (fixAt a v):=by
    dsimp only [fixAt]
    rw [dite_eq_left h];split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩:=F.section_rec (F.DataAt X) (fun _=>fixAt _ 0)
    (fun _ _ e v=>fixAt _ (F.restrictData v e))
  have xp a (h:∃ v,P a v):P a (x a):=by
    rcases a with ⟨j,p⟩
    cases p with
    | root=>rw [xroot];exact spec _ _ h
    | step p e =>
      change P _ (x ((Node.mk _ p).child e))
      rw [xstep];exact spec _ _ h
  refine ⟨x,F.eventually.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩:=F.eventually.mp persists a
  obtain ⟨b,hb,v,hv⟩:=exists_loc a'
  have pk:∀ c≥b,P c (x c):=by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_,H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b,haa.trans hb,fun c hc=>⟨pk c hc,fun k e i w => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
def Safe (T S:Tower M) (f:T→S):Prop :=
  ∀ a, ∀ᶠ c in atBot, ∀ d, ∀ᶠ b in atTop,
    ∃ g:(OAI.NumberTheory.RFS.Stage.Obj.Hom (T.bar a b) (S.bar c d)), ∀ x:T.suf a,
      ∃ h,g (T.see a b x)=S.see c d ⟨f x,h⟩
structure Hom (T S:Tower M) where
  toAdd:T →+ S
  rolls (s) (x):toAdd (T.roll s x)=S.roll s (toAdd x)
  safe:Safe T S toAdd
variable {R:Tower M}
namespace Safe
lemma aligned {f:T→S} (h:∀ a b,
    ∃ g:(OAI.NumberTheory.RFS.Stage.Obj.Hom (T.bar a b) (S.bar a b)), ∀ x:T.suf a,
      ∃ h,g (T.see a b x)=S.see a b ⟨f x,h⟩):Safe T S f:=by
  intro a
  filter_upwards [eventually_le_atBot a] with c hc d
  filter_upwards [eventually_ge_atTop d] with b hb
  obtain ⟨g,hg⟩:=h a b
  refine ⟨(S.trim hc hb).comp g,fun x => ?_⟩
  obtain ⟨k,e⟩:=hg x
  exact ⟨S.anti hc k,by rw [Obj.Hom.comp_apply,e,trim_see]⟩
lemma comp {f g} (hg:Safe S R g) (hf:Safe T S f) :
    Safe T R (fun x=>g (f x)):=by
  intro a
  obtain ⟨a',ha⟩:=(hf a).exists
  filter_upwards [hg a'] with c hc d
  obtain ⟨b',G,hG⟩:=(hc d).exists
  filter_upwards [ha b'] with b hb
  obtain ⟨F,hF⟩:=hb
  refine ⟨G.comp F,fun x => ?_⟩
  obtain ⟨hy,e⟩:=hF x
  simpa only [Obj.Hom.comp_apply,e] using hG ⟨_,hy⟩
lemma zero:Safe T S (fun _=>0):=aligned fun a b =>
  ⟨0,fun _=>⟨(S.suf a).zero_mem,(map_zero (S.see a b)).symm⟩⟩
lemma sub {f g} (hf:Safe T S f) (hg:Safe T S g) :
    Safe T S (fun x=>f x - g x):=by
  intro a
  filter_upwards [hf a,hg a] with c u v d
  filter_upwards [u d,v d] with b u v
  obtain ⟨F,hF⟩:=u
  obtain ⟨G,hG⟩:=v
  refine ⟨F-G,fun x => ?_⟩
  obtain ⟨hy,e⟩:=hF x
  obtain ⟨hz,e'⟩:=hG x
  refine ⟨(S.suf _).sub_mem hy hz, ?_⟩
  rw [Obj.Hom.sub_apply,e,e',← map_sub];rfl
end Safe
namespace Hom
instance:FunLike ((OAI.NumberTheory.RFS.Tower.Hom T S)) T S:=⟨fun f=>f.toAdd,by
  rintro ⟨u,_⟩ ⟨v,_⟩ h
  cases DFunLike.coe_injective (F:=T →+ S) h
  rfl⟩
instance:AddMonoidHomClass ((OAI.NumberTheory.RFS.Tower.Hom T S)) T S where
  map_zero f:=map_zero f.toAdd
  map_add f:=map_add f.toAdd
lemma ext {f g:(OAI.NumberTheory.RFS.Tower.Hom T S)} (h:∀ x,f x=g x):f=g:=DFunLike.ext _ _ h
@[simp] theorem toAdd_apply (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T):f.toAdd x=f x:=rfl
@[simp] theorem map_roll (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (s) (x:T) :
    f (T.roll s x)=S.roll s (f x):=f.rolls ..
instance:Zero ((OAI.NumberTheory.RFS.Tower.Hom T S)):=⟨⟨0,by simp,Safe.zero⟩⟩
instance:Sub ((OAI.NumberTheory.RFS.Tower.Hom T S)):=⟨fun f g=>⟨f.toAdd - g.toAdd,by simp,f.safe.sub g.safe⟩⟩
instance:Neg ((OAI.NumberTheory.RFS.Tower.Hom T S)):=⟨fun f=>⟨-f.toAdd,by simp,by
  change Safe T S (fun x => -f.toAdd x)
  simpa only [zero_sub] using Safe.zero.sub f.safe⟩⟩
instance:Add ((OAI.NumberTheory.RFS.Tower.Hom T S)):=⟨fun f g=>⟨f.toAdd+g.toAdd,by simp,by
  change Safe T S (fun x=>f.toAdd x+g.toAdd x)
  simpa only [zero_sub,sub_neg_eq_add] using f.safe.sub (Safe.zero.sub g.safe)⟩⟩
@[simp] theorem zero_apply (x:T):(0:(OAI.NumberTheory.RFS.Tower.Hom T S)) x=0:=rfl
@[simp] theorem add_apply (f g:(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T):(f+g) x=f x+g x:=rfl
@[simp] theorem neg_apply (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T):(-f) x = -(f x):=rfl
@[simp] theorem sub_apply (f g:(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T):(f - g) x=f x - g x:=rfl
instance:AddCommGroup ((OAI.NumberTheory.RFS.Tower.Hom T S)):={
  zero_add f:=ext fun x=>zero_add (f x)
  , add_assoc f g h:=ext fun x=>add_assoc (f x) (g x) (h x)
  , add_zero f:=ext fun x=>add_zero (f x)
  , add_comm f g:=ext fun x=>add_comm (f x) (g x)
  neg_add_cancel f:=ext fun x=>neg_add_cancel (f x)
  sub_eq_add_neg f g:=ext fun x=>sub_eq_add_neg (f x) (g x)
  nsmul:=nsmulRec
  zsmul:=zsmulRec
}
@[simp] theorem sum_apply {ι:Type*} (s:Finset ι) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T) :
    (∑ i∈s,f i) x = ∑ i∈s,f i x :=
  map_sum (⟨⟨fun g:(OAI.NumberTheory.RFS.Tower.Hom T S)=>g x,rfl⟩,fun _ _=>rfl⟩:((OAI.NumberTheory.RFS.Tower.Hom T S)) →+ S) f s
def comp (g:(OAI.NumberTheory.RFS.Tower.Hom S R)) (f:(OAI.NumberTheory.RFS.Tower.Hom T S)):(OAI.NumberTheory.RFS.Tower.Hom T R) :=
  ⟨g.toAdd.comp f.toAdd,by simp,g.safe.comp f.safe⟩
@[simp] theorem comp_apply (g:(OAI.NumberTheory.RFS.Tower.Hom S R)) (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (x:T) :
    g.comp f x=g (f x):=rfl
end Hom
def id (T:Tower M):(OAI.NumberTheory.RFS.Tower.Hom T T) :=
  ⟨AddMonoidHom.id T,fun _ _=>rfl,
    Safe.aligned (fun _ _=>⟨Obj.id _,fun x=>⟨x.property,rfl⟩⟩)⟩
@[simp] theorem id_apply (x:T):T.id x=x:=rfl
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
private lemma rankObjMapAdd {D:OAI.NumberTheory.RFS.Stage} {x y:D.Obj}
    (f:OAI.NumberTheory.RFS.Stage.Obj.Hom x y) (a b:x) :
    f (a+b)=f a+f b:=map_add f a b
namespace OAI.NumberTheory.RFS.StagePortal.Link
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage} {P:StagePortal s C D}
variable {X Y Z:ObFam C} {x y z:D.Obj}
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
lemma map_from_relink (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x z)) (f:X.Arrow Y) :
    ((l.relink e).map m f).comp e.hom=l.map m f:=by
  rw [← l.map_relink e, ← map_comp]
  rfl
lemma map_from_relink_apply (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x z)) (f:X.Arrow Y) (a) :
    (l.relink e).map m f (e a)=l.map m f a :=
  DFunLike.congr_fun (l.map_from_relink m e f) a
lemma exists_prod :
    ∃ k:P.Link (fun i=>(OAI.NumberTheory.RFS.Stage.Obj.prod (X i) (Y i))) ((OAI.NumberTheory.RFS.Stage.Obj.prod x y)),
      k.map l (fun i=>(X i).fst (Y i))=x.fst y ∧
      k.map m (fun i=>(X i).snd (Y i))=x.snd y:=by
  have hb:s.Fits (fun i=>(OAI.NumberTheory.RFS.Stage.Obj.prod (X i) (Y i))) :=
    (l.bound.add m.bound).congr fun i=>(vol_prod (X i) (Y i)).symm
  obtain ⟨z,⟨n⟩⟩:=P.has hb
  let a:=n.map l (fun i=>(X i).fst (Y i))
  let b:=n.map m (fun i=>(X i).snd (Y i))
  have hi:Function.Injective (a.prod b):=by
    rw [← Hom.ker_eq_bot,show (a.prod b).ker=a.ker⊓b.ker from
      Cut.ext fun _=>Prod.ext_iff]
    unfold a b
    rw [← cut_ker, ← cut_ker, ← cut_inf, ← n.cut_bot]
    exact congrArg _ (funext fun _=>Cut.ext fun _=>by
      rw [Cut.mem_bot,Prod.ext_iff];rfl)
  have hj:Function.Surjective (a.prod b):=by
    rintro ⟨u,v⟩
    refine ⟨l.map n (fun i=>(X i).inl (Y i)) u +
      m.map n (fun i=>(X i).inr (Y i)) v,Prod.ext ?_ ?_⟩
    · change a _=u
      unfold a
      rw [rankObjMapAdd, ← map_comp_apply, ← map_comp_apply]
      change l.map l (fun i=>(X i).id) u+m.map l (fun _=>0) v=u
      simp
    · change b _=v
      unfold b
      rw [rankObjMapAdd, ← map_comp_apply, ← map_comp_apply]
      change l.map m (fun _=>0) u+m.map m (fun i=>(Y i).id) v=v
      simp
  let e:(OAI.NumberTheory.RFS.Stage.Obj.Iso z (((OAI.NumberTheory.RFS.Stage.Obj.prod x y)))):=⟨a.prod b,hi,hj⟩
  refine ⟨n.relink e, ?_, ?_⟩
  all_goals
    apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro uv
    obtain ⟨w,rfl⟩:=e.surjective uv
    rw [map_from_relink_apply]
    rfl
def prod:P.Link (fun i=>(OAI.NumberTheory.RFS.Stage.Obj.prod (X i) (Y i))) ((OAI.NumberTheory.RFS.Stage.Obj.prod x y)) :=
  (l.exists_prod m).choose
@[simp] theorem map_fst:(l.prod m).map l (fun i=>(X i).fst (Y i))=x.fst y :=
  (l.exists_prod m).choose_spec.1
@[simp] theorem map_snd:(l.prod m).map m (fun i=>(X i).snd (Y i))=x.snd y :=
  (l.exists_prod m).choose_spec.2
lemma map_prod (f:X.Arrow Y) (g:X.Arrow Z) :
    l.map (m.prod n) (fun i=>(f i).prod (g i))=(l.map m f).prod (l.map n g):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  refine Prod.ext ?_ ?_
  · change y.fst z _=_
    rw [← m.map_fst n, ← map_comp_apply];rfl
  · change y.snd z _=_
    rw [← m.map_snd n, ← map_comp_apply];rfl
@[simp] theorem map_inl:l.map (l.prod m) (fun i=>(X i).inl (Y i))=x.inl y:=by
  unfold inl
  rw [map_prod,map_id,map_zero]
@[simp] theorem map_inr:m.map (l.prod m) (fun i=>(X i).inr (Y i))=x.inr y:=by
  unfold inr
  rw [map_prod,map_zero,map_id]
private lemma graph_range {C:Stage} {x y:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom x y)) :
    f.graph=(x.id.prod f).range:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;rintro ⟨a,b⟩
  rw [Hom.mem_range]
  change f a=b ↔ ∃ c,(c,f c)=(a,b)
  simp
lemma cut_graph (f:X.Arrow Y) :
    (l.prod m).cut (fun i=>(f i).graph)=(l.map m f).graph:=by
  simp_rw [graph_range]
  rw [l.cut_range,map_prod,map_id]
end OAI.NumberTheory.RFS.StagePortal.Link
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
namespace StagePortal.Link
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage} {P:StagePortal s C D}
variable {X Y Z U:ObFam C} {x y z u:D.Obj}
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z) (o:P.Link U u)
lemma map_triangle {f:X.Arrow Y} {g:Y.Arrow Z} {h:X.Arrow Z}
    (e:∀ i,(g i).comp (f i)=h i) :
    (m.map n g).comp (l.map m f)=l.map n h:=by
  rw [← map_comp,funext e]
lemma map_square {f:X.Arrow Y} {g:Y.Arrow U} {h:X.Arrow Z} {k:Z.Arrow U}
    (e:∀ i,(g i).comp (f i)=(k i).comp (h i)) :
    (m.map o g).comp (l.map m f)=(n.map o k).comp (l.map n h):=by
  rw [← map_comp, ← map_comp,funext e]
lemma range_inf_range {f:X.Arrow Z} {g:Y.Arrow Z}
    (h:∀ i,(f i).range⊓(g i).range = ⊥) :
    (l.map n f).range⊓(m.map n g).range = ⊥ := by
  rw [← cut_range, ← cut_range, ← cut_inf,funext h,cut_bot]
lemma cut_finset_sup {ι:Type*} (t:Finset ι) (V:ι→X.Cuts) :
    l.cut (fun i=>t.sup (fun j=>V j i))=t.sup (fun j=>l.cut (V j)):=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp
  | insert j t _ ih=>simp_rw [Finset.sup_insert,cut_sup,ih]
lemma cut_iSup [∀ i,(C i).Full] [D.Full] {ι:Type*} [Finite ι] (V:ι→X.Cuts) :
    l.cut (fun i => ⨆ j,V j i) = ⨆ j,l.cut (V j):=by
  let:=Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using l.cut_finset_sup Finset.univ V
end StagePortal.Link
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage} {P:StagePortal s C D}
variable {X Y Z:ObFam C} {x y z:D.Obj}
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
def trivialSwing (P:StagePortal s C D)
    (w:I→ℝ) (hw:∀ i,0<w i) (u:ℝ) (hu:0<u) :
    P.Swing (fun i=>(C i).trivialMotion (w i) (hw i)) (D.trivialMotion u hu) where
  mapSemi l m _ f hf:=(l.map m fun i=>⟨f i,hf i⟩).toAdd
  semi l m _ f hf:=(l.map m fun i=>⟨f i,hf i⟩).isHom
  mapSemi_zero _ _ _:=rfl
  mapSemi_comp l m n _ _ f hf g hg :=
    congrArg Hom.toAdd (l.map_comp m n (fun i=>⟨g i,hg i⟩) (fun i=>⟨f i,hf i⟩))
namespace Swing
variable {M:∀ i,(C i).Motion} {N:D.Motion} (W:P.Swing M N)
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
lemma mapSemi_congr {t t' f f' hf hf'} (ht:t=t') (h:∀ i,f i=f' i) :
    W.mapSemi l m t f hf=W.mapSemi l m t' f' hf':=by
  cases ht;cases funext h;rfl
lemma mapSemi_pre (t:ℝ) (f:X.Arrow Y) (g:∀ i,Y i→Z i)
    (hg:∀ i,(M i).Semi t _ _ (g i)) :
    W.mapSemi l n t (fun i a=>g i (f i a))
      (fun i=>without_expected_type (hg i).pre (f i).isHom) =
    (W.mapSemi m n t g hg).comp (l.map m f).toAdd:=by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (zero_add _).symm fun _=>rfl
lemma mapSemi_post (t:ℝ) (f:∀ i,X i→Y i)
    (hf:∀ i,(M i).Semi t _ _ (f i)) (g:Y.Arrow Z) :
    W.mapSemi l n t (fun i a=>g i (f i a))
      (fun i=>without_expected_type (hf i).post (g i).isHom) =
    (m.map n g).toAdd.comp (W.mapSemi l m t f hf):=by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (add_zero _).symm fun _=>rfl
section
variable {t:ℝ} {z:D.Obj} (k:P.Link (fun i=>(M i).twist t (X i)) z)
private def pushFn:x →+ z :=
  W.mapSemi l k t (fun _ a=>a) fun i=>(M i).push ..
private def pullFn:z →+ x :=
  W.mapSemi k l (-t) (fun _ a=>a) fun i=>(M i).pull ..
private lemma pull_push (a):W.pullFn l k (W.pushFn l k a)=a:=by
  change ((W.pullFn l k).comp (W.pushFn l k)) a=x.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp, ← l.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (add_neg_cancel _) fun _=>rfl
private lemma push_pull (a):W.pushFn l k (W.pullFn l k a)=a:=by
  change ((W.pushFn l k).comp (W.pullFn l k)) a=z.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp, ← k.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (neg_add_cancel _) fun _=>rfl
private def twistIso:(OAI.NumberTheory.RFS.Stage.Obj.Iso (N.twist t x) z) where
  hom:=⟨W.pushFn l k,Motion.as_src.mp (W.semi ..)⟩
  bijective :=
    ⟨Function.LeftInverse.injective (W.pull_push l k),
     Function.RightInverse.surjective (W.push_pull l k)⟩
end
lemma exists_twist (t:ℝ) :
    ∃ k:P.Link (fun i=>(M i).twist t (X i)) (N.twist t x),
      ∀ a,W.mapSemi l k t (fun _ a=>a) (fun i=>(M i).push ..) a=a:=by
  have:s.Fits (fun i=>(M i).twist t (X i)) :=
    l.bound.congr fun _=>Motion.vol_twist.symm
  let k:=P.root this
  let e:=W.twistIso l k
  refine ⟨k.relink e.symm,fun a => ?_⟩
  have h:=W.mapSemi_post l k (k.relink e.symm) t
    (fun _ a=>a) (fun i=>(M i).push ..) (fun i=>((M i).twist t _).id)
  rw [k.map_relink] at h
  exact (DFunLike.congr_fun h a).trans (e.symm_apply_apply a)
def twist (t:ℝ):P.Link (fun i=>(M i).twist t (X i)) (N.twist t x) :=
  (W.exists_twist l t).choose
lemma mapSemi_twist (t:ℝ) (a) :
    W.mapSemi l (W.twist l t) t (fun _ a=>a) (fun i=>(M i).push ..) a=a :=
  (W.exists_twist l t).choose_spec _
lemma mapSemi_as_src (t f hf) :
    W.mapSemi l m t f hf =
      ((W.twist l t).map m (fun i=>⟨f i,Motion.as_src.mp (hf i)⟩)).toAdd:=by
  ext a
  have h:=DFunLike.congr_fun (W.mapSemi_post l (W.twist l t) m t
    (fun _ a=>a) (fun i=>(M i).push ..)
    (fun i=>⟨f i,Motion.as_src.mp (hf i)⟩)) a
  rw [AddMonoidHom.comp_apply,mapSemi_twist] at h
  exact h
lemma twist_map (t:ℝ) (f:X.Arrow Y) :
    (W.twist l t).map (W.twist m t) (fun i=>(M i).twistMap t (f i)) =
      N.twistMap t (l.map m f):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  have h:=DFunLike.congr_fun (W.mapSemi_pre l m (W.twist m t) t f
    (fun _ a=>a) (fun i=>(M i).push ..)) a
  rw [AddMonoidHom.comp_apply,mapSemi_twist,mapSemi_as_src] at h
  exact h
lemma twist_cut (t:ℝ) (U:X.Cuts) :
    (W.twist l t).cut (fun i=>(M i).twistCut t (U i)) =
      N.twistCut t (l.cut U):=by
  have h:s.Fits (fun i=>(U i).sub) :=
    (l.reads_len U).bound.congr fun i=>(U i).vol_sub.symm
  have:=(W.twist (P.root h) t).cut_range (W.twist l t)
    (fun i=>(M i).twistMap t (U i).incl)
  rw [twist_map,Motion.range_twistMap, ← Link.cut_range] at this
  simpa only [Motion.range_twistMap,Cut.range_incl] using this
lemma image (t f hf) (U:X.Cuts) (V:Y.Cuts)
    (h:∀ i a,a∈V i ↔ ∃ b∈U i,f i b=a) (a) :
    a∈m.cut V ↔ ∃ b∈l.cut U,W.mapSemi l m t f hf b=a:=by
  rw [mapSemi_as_src]
  let g:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((M i).twist t (X i)) (Y i)) :=
    fun i=>⟨f i,Motion.as_src.mp (hf i)⟩
  have hv:V=fun i=>(g i).map ((M i).twistCut t (U i)) :=
    funext fun i=>Cut.ext (h i)
  rw [hv,(W.twist l t).cut_map,twist_cut]
  rfl
lemma sends (t f hf) (U:X.Cuts) (V:Y.Cuts)
    (h:∀ i a,a∈U i→f i a∈V i) {a} (ha:a∈l.cut U) :
    W.mapSemi l m t f hf a∈m.cut V:=by
  rw [mapSemi_as_src]
  let g:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((M i).twist t (X i)) (Y i)) :=
    fun i=>⟨f i,Motion.as_src.mp (hf i)⟩
  have he:N.twistCut t (l.cut U) ≤
      ((W.twist l t).map m g).comap (m.cut V):=by
    rw [← twist_cut, ← Link.cut_comap]
    exact Link.cut_mono _ (fun i=>h i)
  exact he ha
lemma mapSemi_congr' [D.Strict] {t t' f f' hf hf'} (ht:t=t')
    (h:∀ᶠ i in s.filter,f i=f' i) :
    W.mapSemi l m t f hf=W.mapSemi l m t' f' hf':=by
  subst t'
  rw [mapSemi_as_src,mapSemi_as_src]
  apply congrArg
  apply Link.map_congr'
  exact h.mono fun _ e=>Hom.ext fun a=>congrFun e a
end Swing
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
namespace Forest
variable (F:Forest s C)
variable {X Y Z:ObFam C}
abbrev Maps (X Y:ObFam C):=∀ i,X i→Y i
def Semi (r:ℝ) (f:Maps X Y):Prop :=
  ∀ i,(F.M i).Semi r (X i) (Y i) (f i)
lemma semi_zero (r:ℝ) (X Y:ObFam C):F.Semi r (0:Maps X Y) :=
  fun _=>Motion.as_src.mpr IsHom.zero
lemma semi_arrow (f:X.Arrow Y):F.Semi 0 (fun i=>(f i:X i→Y i)) :=
  fun i=>(F.M i).zero.mpr (f i).isHom
def sections (X:ObFam C):AddSubgroup (ℝ → ∀ a,F.DataAt X a):={
  carrier:={x | ∀ t, ∀ᶠ a in F.filter,F.Semi t (x t a)∧F.Compat (x t) a}
  zero_mem' t:=Eventually.of_forall fun _=>⟨F.semi_zero _ _ _,fun _ _ _ _=>rfl⟩
  , add_mem' {x y} hx hy t:=by
    filter_upwards [hx t,hy t] with a g h
    exact ⟨fun i=>Motion.as_src.mpr
      ((Motion.as_src.mp (g.1 i)).add (Motion.as_src.mp (h.1 i))),
      fun k e i w=>congrArg₂ (· + ·) (g.2 k e i w) (h.2 k e i w)⟩
  neg_mem' {x} hx t:=(hx t).mono fun a h =>
    ⟨fun i=>Motion.as_src.mpr (Motion.as_src.mp (h.1 i)).neg,
      fun k e i w=>congrArg Neg.neg (h.2 k e i w)⟩
}
abbrev Repr (X:ObFam C) := ↥(F.sections X)
def inCut (U:X.Cuts):AddSubgroup (F.Repr X):={
  carrier:={x | ∀ t, ∀ᶠ a in F.filter, ∀ i w,x.val t a i w∈U i}
  zero_mem' _:=Eventually.of_forall fun _ i _=>(U i).zero_mem
  , add_mem' hx hy t:=((hx t).and (hy t)).mono fun _ h i w =>
    (U i).add_mem (h.1 i w) (h.2 i w)
  neg_mem' hx t:=(hx t).mono fun _ h i w=>(U i).neg_mem (h i w)
}
def Point (X:ObFam C) :=
  F.Repr X ⧸ F.inCut (fun _=>⊥)
instance:AddCommGroup (F.Point X):=by unfold Point;infer_instance
def classOf:F.Repr X →+ F.Point X:=QuotientAddGroup.mk' _
lemma classOf_surj:Function.Surjective (F.classOf (X:=X)) :=
  QuotientAddGroup.mk'_surjective _
lemma classOf_eq_zero (x:F.Repr X):F.classOf x=0 ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w,x.val t a i w=0 :=
  QuotientAddGroup.eq_zero_iff x
lemma classOf_eq (x y:F.Repr X):F.classOf x=F.classOf y ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w,x.val t a i w=y.val t a i w:=by
  rw [← sub_eq_zero, ← map_sub,classOf_eq_zero]
  simp [sub_eq_zero]
def cut (U:X.Cuts):AddSubgroup (F.Point X) :=
  (F.inCut U).map F.classOf
lemma mem_cut {U:X.Cuts} {x:F.Repr X} :
    F.classOf x∈F.cut U ↔ ∀ t, ∀ᶠ a in F.filter, ∀ i w,x.val t a i w∈U i:=by
  constructor
  · rintro ⟨y,hy,e⟩ t
    filter_upwards [hy t,(F.classOf_eq ..).mp e t] with a h k i w
    rw [← k];exact h i w
  · exact fun h=>⟨_,h,rfl⟩
lemma cut_top (X:ObFam C):F.cut (X:=X) (fun _=>⊤) = ⊤ := by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x;simp [mem_cut]
lemma cut_bot (X:ObFam C):F.cut (X:=X) (fun _=>⊥) = ⊥ := by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x;simp [mem_cut,classOf_eq_zero]
lemma cut_inf (U V:X.Cuts) :
    F.cut (fun i=>U i⊓V i)=F.cut U⊓F.cut V:=by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x
  simp [mem_cut,forall_and,eventually_and]
lemma cut_mono {U V:X.Cuts} (h:∀ i,U i≤V i) :
    F.cut U≤F.cut V:=by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg F.cut (funext fun i=>inf_eq_left.mpr (h i))
def actRep (r:ℝ) (f:Maps X Y) (hf:F.Semi r f):F.Repr X →+ F.Repr Y where
  toFun x:=⟨fun t a i w=>f i (x.val (t-r) a i w),fun t=>(x.property (t-r)).mono
    fun _ h=>⟨fun i=>by simpa only [sub_add_cancel] using (F.M i).comp (h.1 i) (hf i),
      fun k e i w=>congrArg (f i) (h.2 k e i w)⟩⟩
  map_zero':=Subtype.ext <| funext fun _=>funext fun _=>funext fun i=>funext fun _ =>
    map_zero (⟨_,Motion.as_src.mp (hf i)⟩:(OAI.NumberTheory.RFS.Stage.Obj.Hom _ (Y i)))
  map_add' _ _:=Subtype.ext <| funext fun _=>funext fun _=>funext fun i=>funext fun _ =>
    map_add (⟨_,Motion.as_src.mp (hf i)⟩:(OAI.NumberTheory.RFS.Stage.Obj.Hom _ (Y i))) _ _
lemma actRep_apply (r:ℝ) (f:Maps X Y) hf x t a i w :
    (F.actRep r f hf x).val t a i w=f i (x.val (t-r) a i w):=rfl
def act (r:ℝ) (f:Maps X Y) (hf:F.Semi r f) :
    F.Point X →+ F.Point Y :=
  QuotientAddGroup.lift _ (F.classOf.comp (F.actRep r f hf)) fun x hx =>
    (F.classOf_eq_zero _).mpr fun t=>(hx (t-r)).mono fun _ h i w=>by
      rw [actRep_apply,Cut.mem_bot.mp (h i w)]
      exact map_zero (⟨_,Motion.as_src.mp (hf i)⟩:(OAI.NumberTheory.RFS.Stage.Obj.Hom _ (Y i)))
lemma act_class (r:ℝ) (f:Maps X Y) hf x :
    F.act r f hf (F.classOf x)=F.classOf (F.actRep r f hf x):=rfl
lemma act_comp (r r':ℝ) (f:Maps X Y) (hf:F.Semi r f)
    (g:Maps Y Z) (hg:F.Semi r' g) :
    (F.act r' g hg).comp (F.act r f hf) =
      F.act (r+r') (fun i x=>g i (f i x)) (fun i=>(F.M i).comp (hf i) (hg i)):=by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x
  simp [act_class,classOf_eq,actRep_apply,add_comm r r', ← sub_sub]
def map (f:X.Arrow Y):=F.act 0 _ (F.semi_arrow f)
lemma cut_comap (f:X.Arrow Y) (V:Y.Cuts) :
    F.cut (fun i=>(f i).comap (V i))=(F.cut V).comap (F.map f):=by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x
  simp [mem_cut,map,act_class,actRep_apply]
lemma map_id (X:ObFam C) :
    F.map (fun i=>(X i).id)=AddMonoidHom.id _:=by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x
  simp [map,act_class,classOf_eq,actRep_apply]
lemma act_congr {r r':ℝ} {f g:Maps X Y} {hf hg}
    (e:r=r') (e':f=g):F.act r f hf=F.act r' g hg:=by
  subst r';subst g;congr
lemma map_comp (g:Y.Arrow Z) (f:X.Arrow Y) :
    F.map (fun i=>(g i).comp (f i))=(F.map g).comp (F.map f):=by
  unfold map;rw [act_comp];exact F.act_congr (zero_add _).symm rfl
lemma map_add_map (f g:X.Arrow Y) :
    F.map (fun i=>f i+g i)=F.map f+F.map g:=by
  ext x;obtain ⟨x,rfl⟩:=F.classOf_surj x
  rw [AddMonoidHom.add_apply,map,map,map,act_class,act_class,act_class,
    ← map_add,classOf_eq]
  exact fun _=>Eventually.of_forall fun _ _ _=>rfl
lemma map_zero_map (X Y:ObFam C) :
    F.map (X:=X) (Y:=Y) (fun _=>0)=0:=by
  simpa using (F.map_add_map (X:=X) (Y:=Y) (fun _=>0) (fun _=>0)).symm
lemma map_neg_map (f:X.Arrow Y) :
    F.map (fun i => - f i) = - F.map f:=by
  rw [eq_neg_iff_add_eq_zero, ← map_add_map];simp [map_zero_map]
lemma mem_cut_act (r:ℝ) (f:Maps X Y) hf {U:X.Cuts} {V:Y.Cuts}
    (h:∀ i x,f i x∈V i↔x∈U i) (x:F.Point X) :
    F.act r f hf x∈F.cut V↔x∈F.cut U:=by
  obtain ⟨x,rfl⟩:=F.classOf_surj x
  simp only [act_class,mem_cut,actRep_apply,h]
  exact ⟨fun h t=>by simpa using h (t+r),fun h t=>h _⟩
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
structure Iso (T S:Tower M) extends hom:(OAI.NumberTheory.RFS.Tower.Hom T S) where
  inv:(OAI.NumberTheory.RFS.Tower.Hom S T)
  left (x):inv (hom x)=x
  right (x):hom (inv x)=x
namespace Iso
lemma ext {e f:(OAI.NumberTheory.RFS.Tower.Iso T S)} (h:e.hom=f.hom):e=f:=by
  have k:e.inv=f.inv:=Hom.ext fun x=>by
    calc
      _=e.inv (f.hom (f.inv x)):=by rw [f.right]
      _=_:=by rw [← h,e.left]
  cases e;cases f;cases h;cases k;rfl
instance:FunLike ((OAI.NumberTheory.RFS.Tower.Iso T S)) T S :=
  ⟨fun e=>e.hom,fun _ _ h=>ext (DFunLike.coe_injective h)⟩
instance:AddMonoidHomClass ((OAI.NumberTheory.RFS.Tower.Iso T S)) T S where
  map_zero e:=map_zero e.hom
  map_add e:=map_add e.hom
def symm (e:(OAI.NumberTheory.RFS.Tower.Iso T S)):(OAI.NumberTheory.RFS.Tower.Iso S T):=⟨e.inv,e.hom,e.right,e.left⟩
@[simp] theorem symm_apply_apply (e:(OAI.NumberTheory.RFS.Tower.Iso T S)) (x):e.symm (e x)=x:=e.left _
@[simp] theorem apply_symm_apply (e:(OAI.NumberTheory.RFS.Tower.Iso T S)) (x):e (e.symm x)=x:=e.right _
def refl (T:Tower M):(OAI.NumberTheory.RFS.Tower.Iso T T):=⟨T.id,T.id,fun _=>rfl,fun _=>rfl⟩
def trans {R:Tower M} (e:(OAI.NumberTheory.RFS.Tower.Iso T S)) (f:(OAI.NumberTheory.RFS.Tower.Iso S R)):(OAI.NumberTheory.RFS.Tower.Iso T R) :=
  ⟨f.hom.comp e.hom,e.inv.comp f.inv,
    fun _=>by rw [Hom.comp_apply,Hom.comp_apply,f.left,e.left],
    fun _=>by rw [Hom.comp_apply,Hom.comp_apply,e.right,f.right]⟩
def toEquiv (e:(OAI.NumberTheory.RFS.Tower.Iso T S)):T ≃+ S where
  toFun:=e
  invFun:=e.symm
  left_inv:=e.symm_apply_apply
  right_inv:=e.apply_symm_apply
  map_add':=map_add e
end Iso
def rollHom {u hu} (T:Tower (H.trivialMotion u hu)) (s:ℝ):(OAI.NumberTheory.RFS.Tower.Hom T T) where
  toAdd:=(T.roll s).toAddMonoidHom
  rolls t x:=by
    change T.roll s _=T.roll t (T.roll s x)
    rw [roll_roll,roll_roll,add_comm]
  safe:=by
    intro a
    filter_upwards [eventually_le_atBot (a+s)] with c hc d
    filter_upwards [eventually_ge_atTop (d-s)] with b hb
    let h:(OAI.NumberTheory.RFS.Stage.Obj.Hom (T.bar a b) (T.bar (a+s) (b+s))):=⟨T.slide s a b,T.semi_slide s a b⟩
    refine ⟨(T.trim hc (sub_le_iff_le_add.mp hb)).comp h,
      fun x=>⟨T.anti hc (T.roll_mem s x.property),?_⟩⟩
    change T.trim hc _ (T.slide s a b _)=_
    rw [slide_see,trim_see]
    rfl
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
variable {X Y:H.Obj}
def Reads (T:Tower M) (X:H.Obj) (P:T→X→Prop):Prop :=
  ∀ a, ∀ᶠ b in atTop, ∃ U:((OAI.NumberTheory.RFS.Stage.Obj.prod (T.bar a b) X)).Cut,
    ∀ x:T.suf a, ∀ y,(T.see a b x,y)∈U↔P x y
def Adm (T:Tower M) (P:T→Prop):Prop :=
  ∀ a b,(T.bar a b).IsCut fun z=>∃ x:T.suf a,P x∧T.see a b x=z
namespace Adm
variable {P Q:T→Prop}
def trace (h:T.Adm P) (a b:ℝ):(T.bar a b).Cut:=(h a b).cut
lemma mem_trace (h:T.Adm P) {a b:ℝ} {z:T.bar a b} :
    z∈h.trace a b ↔ ∃ x:T.suf a,P x∧T.see a b x=z := .rfl
lemma congr (h:T.Adm P) (e:∀ x,P x↔Q x):T.Adm Q :=
  (funext fun x=>propext (e x)) ▸ h
lemma top:T.Adm (fun _=>True):=fun a b =>
  IsCut.trivial.congr fun z=>by simpa using T.surj a b z
lemma bot:T.Adm (fun x=>x=0):=by
  intro a b
  refine IsCut.zero.congr fun _ => ?_
  constructor
  · rintro rfl;exact ⟨0,rfl,map_zero _⟩
  · rintro ⟨⟨_,_⟩,rfl,rfl⟩;exact map_zero _
lemma suf (d:ℝ):T.Adm (· ∈ T.suf d):=by
  intro a b
  rcases le_total d a with h | h
  · refine IsCut.trivial.congr fun z => ?_
    obtain ⟨x,rfl⟩:=T.surj a b z
    exact iff_of_true trivial ⟨x,T.anti h x.property,rfl⟩
  · refine (T.trim h (le_refl b)).range.isCut.congr fun z => ?_
    rw [Obj.Hom.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩:=T.surj d b y
      rw [trim_see]
      exact ⟨_,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,T.trim_see _ _ ⟨_,hx⟩⟩
lemma project (h:T.Adm P) {R} (r:T.Reads X R) (a:ℝ) :
    X.IsCut (fun y=>∃ x:T.suf a,P x∧R x y):=by
  obtain ⟨b,U,e⟩:=(r a).exists
  let V:=((T.bar a b).fst X).comap (h.trace a b)⊓U
  refine (((T.bar a b).snd X).map V).isCut.congr fun y => ?_
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨⟨z,y⟩,k,rfl⟩
    change z∈h.trace a b∧(z,y)∈U at k
    obtain ⟨x,hx,rfl⟩:=(h.mem_trace).mp k.1
    exact ⟨x,hx,(e x y).mp k.2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨(_,y),⟨h.mem_trace.mpr ⟨x,hx,rfl⟩,(e x y).mpr hy⟩,rfl⟩
lemma collect (h:T.Adm P) {R} (r:T.Reads X R)
    (a:ℝ) (bound:∀ x y,P x→R x y→x∈T.suf a) :
    X.IsCut (fun y=>∃ x,P x∧R x y) :=
  (h.project r a).congr fun _ =>
    ⟨fun ⟨_,hx,hy⟩=>⟨_,hx,hy⟩,
     fun ⟨x,hx,hy⟩=>⟨⟨x,bound _ _ hx hy⟩,hx,hy⟩⟩
lemma reads {G:AddSubgroup T} (h:T.Adm (· ∈ G)) {a}
    (hlo:T.suf a≤G):T.Reads X (fun x _=>x∈G):=by
  intro c
  filter_upwards [eventually_ge_atTop a] with d hd
  refine ⟨(Obj.fst ..).comap (h.trace c d),fun x _ => ?_⟩
  change T.see c d x∈h.trace c d↔_
  rw [mem_trace]
  constructor
  · rintro ⟨z,hz,e⟩
    have k:=hlo (T.anti hd ((T.see_eq_see ..).mp e.symm))
    simpa using G.add_mem k hz
  · exact fun hx=>⟨x,hx,rfl⟩
lemma roll (h:T.Adm P) (s:ℝ) :
    T.Adm (fun y=>∃ x,P x∧T.roll s x=y):=by
  intro a b
  obtain ⟨c,rfl⟩:∃ c,c+s=a:=⟨_,sub_add_cancel a s⟩
  obtain ⟨d,rfl⟩:∃ d,d+s=b:=⟨_,sub_add_cancel b s⟩
  refine ((T.semi_slide s c d).image (h c d)).congr fun z => ?_
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [slide_see];exact ⟨_,⟨_,hx,rfl⟩,rfl⟩
  · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,rfl⟩
    change _=y at e;subst y
    exact ⟨_,⟨⟨x,(T.roll_mem_iff _).mp hy⟩,hx,rfl⟩,T.slide_see ..⟩
end Adm
namespace Reads
variable {P Q:T→X→Prop}
lemma congr (h:T.Reads X P) (e:∀ x y,P x y↔Q x y) :
    T.Reads X Q :=
  (funext fun x=>funext fun y=>propext (e x y)) ▸ h
lemma and (h:T.Reads X P) (k:T.Reads X Q) :
    T.Reads X (fun x y=>P x y∧Q x y):=fun a=>by
  filter_upwards [h a,k a]
  rintro b ⟨U,u⟩ ⟨V,v⟩
  exact ⟨U⊓V,fun x y=>Cut.mem_inf.trans (and_congr (u x y) (v x y))⟩
lemma arg (h:T.Reads X P) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y X)) :
    T.Reads Y (fun x y=>P x (f y)):=fun a =>
  (h a).mono fun _ ⟨U,u⟩=>⟨((Obj.id _).prodMap f).comap U,fun x y=>u x (f y)⟩
lemma pre (h:T.Reads X P) {f} (hf:Safe S T f) :
    S.Reads X (fun x y=>P (f x) y):=fun a=>by
  obtain ⟨c,hc⟩:=(hf a).exists
  obtain ⟨d,U,u⟩:=(h c).exists
  filter_upwards [hc d]
  rintro b ⟨g,hg⟩
  refine ⟨(g.prodMap X.id).comap U,fun x y => ?_⟩
  obtain ⟨_,e⟩:=hg x
  change (g (S.see a b x),y)∈U↔_
  rw [e,u]
lemma post (h:T.Reads X P) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    T.Reads Y (fun x y=>∃ z,P x z∧g z=y):=fun a=>by
  filter_upwards [h a]
  rintro b ⟨U,u⟩
  refine ⟨((Obj.id _).prodMap g).map U,fun x y => ?_⟩
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨⟨p,z⟩,k,e⟩
    change (p,g z)=(_,y) at e
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    exact ⟨z,(u x z).mp k,rfl⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨_,(u x z).mpr k,rfl⟩
lemma cofinal (h:∀ c, ∃ a≤c, ∃ b, ∃ U:((OAI.NumberTheory.RFS.Stage.Obj.prod (T.bar a b) X)).Cut,
    ∀ x:T.suf a, ∀ y,(T.see a b x,y)∈U↔P x y):T.Reads X P :=
  fun c=>by
    obtain ⟨a,ha,b,U,u⟩:=h c
    filter_upwards [eventually_ge_atTop b] with d hd
    refine ⟨((T.trim ha hd).prodMap X.id).comap U,fun x y => ?_⟩
    change (T.trim ha hd (T.see c d x),y)∈U↔_
    rw [trim_see,u]
lemma see (l r:ℝ) :
    T.Reads (T.bar l r) (fun x z=>∃ h,T.see l r ⟨x,h⟩=z):=by
  apply cofinal
  intro c
  let a:=min l c
  let b:=max l r
  have ha:a≤l:=min_le_left ..
  have hb:r≤b:=le_max_right ..
  have hb':l≤b:=le_max_left ..
  refine ⟨a,min_le_right ..,b,
    ((T.trim ha le_rfl).prod (T.trim le_rfl hb)).range,fun x z => ?_⟩
  rw [Obj.Hom.mem_range]
  simp -index only [Obj.Hom.prod_apply,Prod.mk.injEq]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨t,rfl⟩:=T.surj l b y
    rw [trim_see] at e ⊢
    have k:=(T.see_eq_see ..).mp e.symm
    have hx:(x:T)∈T.suf l:=by
      simpa using (T.suf l).add_mem (T.anti hb' k) t.property
    exact ⟨hx,(T.see_eq_see ..).mpr (T.anti hb k)⟩
  · rintro ⟨h,rfl⟩
    exact ⟨T.see l b ⟨x,h⟩,T.trim_see .., T.trim_see ..⟩
end Reads
lemma Adm.inter {P} (h:T.Adm P) {G:AddSubgroup T}
    (k:T.Adm (· ∈ G)) {d} (hlo:T.suf d≤G) :
    T.Adm (fun x=>P x∧x∈G):=fun a b =>
  (h.project ((k.reads hlo).and (Reads.see a b)) a).congr fun _ =>
    ⟨fun ⟨x,hx,hg,_,e⟩=>⟨x,⟨hx,hg⟩,e⟩,
     fun ⟨x,⟨hx,hg⟩,e⟩=>⟨x,hx,hg,x.property,e⟩⟩
lemma Adm.image {P} (h:T.Adm P) (c:ℝ) (hb:∀ x,P x→x∈T.suf c)
    {f} (hf:Safe T S f) :
    S.Adm (fun y=>∃ x,P x∧f x=y):=fun a b =>
  (h.project ((Reads.see a b).pre hf) c).congr fun z=>by
    constructor
    · rintro ⟨x,hx,hf,e⟩
      exact ⟨_,⟨_,hx,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,k⟩
      change _=y at e
      subst y
      exact ⟨⟨x,hb x hx⟩,hx,hy,k⟩
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Stage.Obj.Hom
variable {C:Stage} {X Y Z:C.Obj}
lemma exists_iso_of_range_eq {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z)} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)}
    (hf:Function.Injective f) (hg:Function.Injective g)
    (h:f.range=g.range) :
    ∃ e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y), ∀ x,g (e x)=f x:=by
  choose e he using (show ∀ x, ∃ y,g y=f x from
    fun x=>mem_range.mp (h.le (mem_range.mpr ⟨x,rfl⟩)))
  have k:IsHom X Y e:=by
    apply IsHom.of_comp_injective g hg
    simpa only [he] using f.isHom
  have hi:Function.Injective e:=fun x y r =>
    hf (by rw [← he, ← he,r])
  have hs:Function.Surjective e:=by
    intro y
    obtain ⟨x,hx⟩:=mem_range.mp (h.ge (mem_range.mpr ⟨y,rfl⟩))
    exact ⟨x,hg ((he x).trans hx)⟩
  exact ⟨⟨⟨e,k⟩,hi,hs⟩,he⟩
lemma exists_iso_of_ker_eq {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z X)} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z Y)}
    (hf:Function.Surjective f) (hg:Function.Surjective g)
    (h:f.ker=g.ker) :
    ∃ e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y), ∀ z,e (f z)=g z:=by
  have ih (z w):f z=f w↔g z=g w:=by
    rw [← sub_eq_zero, ← map_sub, ← mem_ker,h,mem_ker,map_sub,sub_eq_zero]
  choose r hr using (show Function.Surjective f from hf)
  let e:=fun x=>g (r x)
  have he (z):e (f z)=g z:=(ih ..).mp (hr _)
  have k:IsHom X Y e:=by
    apply IsHom.of_comp_surjective f hf
    simpa only [he] using g.isHom
  have hi:Function.Injective e:=fun x y h=>by
    rw [← hr x, ← hr y,ih]
    exact h
  have hs:Function.Surjective e:=by
    intro y
    obtain ⟨z,rfl⟩:=hg y
    exact ⟨_,he z⟩
  exact ⟨⟨⟨e,k⟩,hi,hs⟩,he⟩
end Stage.Obj.Hom
namespace StagePortal.Link
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage} [D.Strict]
variable {P:StagePortal s C D} {X Y:ObFam C} {x y:D.Obj}
lemma over_epi (l:P.Link X x) (f:X.Arrow Y) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom x y))
    (hf:∀ᶠ i in s.filter,Function.Surjective (f i))
    (hg:Function.Surjective g)
    (h:l.cut (fun i=>(f i).ker)=g.ker) :
    ∃ m:P.Link Y y,l.map m f=g:=by
  have b:s.Fits Y:=by
    apply (l.bound.sub (l.reads_len (fun i=>(f i).ker)).bound).congr'
    filter_upwards [hf] with i hi
    symm
    simpa [Hom.range_eq_top.mpr hi,gap] using (f i).len_map ⊤
  obtain ⟨_,⟨m⟩⟩:=P.has b
  obtain ⟨e,he⟩:=Hom.exists_iso_of_ker_eq (l.surjective' m hf) hg
    (by rw [← l.cut_ker,h])
  refine ⟨m.relink e, ?_⟩
  rw [relink_map]
  exact Hom.ext he
lemma over_mono (m:P.Link Y y) (f:X.Arrow Y) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom x y))
    (hf:∀ᶠ i in s.filter,Function.Injective (f i))
    (hg:Function.Injective g)
    (h:m.cut (fun i=>(f i).range)=g.range) :
    ∃ l:P.Link X x,l.map m f=g:=by
  have b:s.Fits X:=by
    apply (m.reads_len (fun i=>(f i).range)).bound.congr'
    filter_upwards [hf] with i hi
    simpa using Hom.len_map_of_injective hi ⊤
  obtain ⟨_,⟨l⟩⟩:=P.has b
  obtain ⟨e,he⟩:=Hom.exists_iso_of_range_eq (l.injective' m hf) hg
    (by rw [← l.cut_range,h])
  refine ⟨l.relink e, ?_⟩
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  obtain ⟨a,rfl⟩:=e.surjective a
  rw [map_from_relink_apply,he]
omit [D.Strict] in
lemma ext_epi (l:P.Link X x) {m m':P.Link Y y} (f:X.Arrow Y)
    (hf:Function.Surjective (l.map m f)) (h:l.map m f=l.map m' f):m=m':=by
  apply Link.ext
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro b
  obtain ⟨a,rfl⟩:=hf b
  rw [← l.map_comp_apply,Obj.id_apply,h]
  rfl
omit [D.Strict] in
lemma ext_mono (m:P.Link Y y) {l l':P.Link X x} (f:X.Arrow Y)
    (hf:Function.Injective (l'.map m f)) (h:l.map m f=l'.map m f):l=l':=by
  apply Link.ext
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro a
  apply hf
  rw [← l.map_comp_apply,Obj.id_apply, ← h]
  rfl
end StagePortal.Link
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
namespace Forest
section
variable {H:Stage} (M:H.Motion) {X Y S:H.Obj} (t:ℝ)
def twistCut (U:X.Cut):(M.twist t X).Cut :=
  ⟨U.sg,(M.tw_adm ..).mpr U.adm⟩
lemma len_twistCut (U:X.Cut):len (twistCut M t U)=len U:=by
  have h:M.Semi t U.sub (twistCut M t U).sub (fun x=>x) :=
    Motion.of_inj (twistCut M t U).incl (Cut.incl_injective _)
      (without_expected_type (M.push t X).pre U.incl.isHom)
  simpa using (h.vol_eq Function.bijective_id).symm
private lemma refine_single (U:X.Cut) (V:Y.Cut) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y))
    (g:S→Y) (hg:M.Semi t S Y g) (hv:∀ w,g w∈V) :
    ∃ (W:H.Obj) (p:(OAI.NumberTheory.RFS.Stage.Obj.Hom W S)) (x:W→X),
      gap ⊤ p.range≤gap V (f.map U) ∧
      M.Semi t W X x ∧
      ∀ w,x w∈U∧f (x w)=g (p w):=by
  let T:=M.twist t S
  let g':(OAI.NumberTheory.RFS.Stage.Obj.Hom T Y):=⟨g,Motion.as_src.mp hg⟩
  have h:((OAI.NumberTheory.RFS.Stage.Obj.prod T X)).IsCut (fun p=>p.2∈U∧f p.2=g' p.1) :=
    (U.isCut.comp (IsHom.snd T X)).and <|
      (f.isHom.comp (IsHom.snd ..)).eq (g'.isHom.comp (IsHom.fst ..))
  let R:=h.cut.sub
  let W:=M.twist (-t) R
  have back:M.Semi t W R (fun w=>w):=by
    simpa only [neg_neg] using! M.pull (-t) R
  let p':(OAI.NumberTheory.RFS.Stage.Obj.Hom R T):=(fst ..).comp h.cut.incl
  have hp:IsHom W S p':=by
    apply M.zero.mp
    simpa only [add_neg_cancel] using! M.comp (back.post p'.isHom) (M.pull t S)
  let p:(OAI.NumberTheory.RFS.Stage.Obj.Hom W S):=⟨_,hp⟩
  refine ⟨W,p,_, ?_,back.post ((snd ..).comp h.cut.incl).isHom,fun w=>w.2⟩
  have hr:g'.comap (f.map U)≤twistCut M t p.range:=by
    intro a ha
    obtain ⟨b,hb,e⟩:=Hom.mem_map.mp (Hom.mem_comap.mp ha)
    exact Hom.mem_range (f:=p) |>.mpr ⟨⟨(a,b),hb,e⟩,rfl⟩
  calc
    gap ⊤ p.range=gap ⊤ (twistCut M t p.range):=by
      simp [gap_eq,len_twistCut]
    _≤gap ⊤ (g'.comap (f.map U)):=gap_anti_right _ hr
    _≤_:=by
      rw [← Hom.gap_map]
      exact gap_mono_left (Hom.map_le.mpr fun _ _=>hv _) _
end
lemma null_mono {x y:I→ℝ} (h:s.Reads x 0) (h₀:∀ i,0≤y i)
    (h₁:∀ i,y i≤x i):s.Reads y 0:=by
  have k:=(h.bound.mono h₀ h₁).reads
  have e:=le_antisymm (k.le h h₁) (k.nonneg h₀)
  rwa [← e]
variable (F:Forest s C) {X Y:ObFam C}
private lemma refine_family (U:X.Cuts) (V:Y.Cuts) (f:X.Arrow Y)
    (hv:s.Reads (fun i=>gap (V i) ((f i).map (U i))) 0)
    (t:ℝ) (j:F.J) (g:Maps (F.S j) Y) (hg:F.Semi t g)
    (h:∀ i w,g i w∈V i) :
    ∃ (k:F.J) (e:F.Edge j k) (x:Maps (F.S k) X),
      F.Semi t x ∧ ∀ i w,x i w∈U i∧f i (x i w)=g i (e.f i w):=by
  choose W p x hp hx H using fun i =>
    refine_single (F.M i) t (U i) (V i) (f i) (g i) (hg i) (h i)
  obtain ⟨k,⟨b⟩⟩:=F.cover W
  refine ⟨k,⟨fun i=>(p i).comp (b i).hom, ?_⟩,fun i w=>x i (b i w),
    fun i=>without_expected_type (hx i).pre (b i).hom.isHom,
    fun i w=>H i (b i w)⟩
  refine null_mono hv (fun i=>gap_nonneg ..) fun i => ?_
  rw [← Hom.map_top,Hom.comp_map,Hom.map_top,Hom.range_eq_top.mpr (b i).surjective]
  exact hp i
lemma lift_le (U:X.Cuts) (V:Y.Cuts) (f:X.Arrow Y)
    (hv:s.Reads (fun i=>gap (V i) ((f i).map (U i))) 0) :
    F.cut V≤(F.cut U).map (F.map f):=by
  intro y hy
  obtain ⟨y,rfl⟩:=F.classOf_surj y
  let P (t:ℝ) a (x:F.DataAt X a) :=
    F.Semi t x ∧ ∀ i w,x i w∈U i∧f i (x i w)=y.val t a i w
  have patched t:∃ x, ∀ᶠ a in F.filter,P t a (x a)∧F.Compat x a:=by
    apply F.patch
    · intro a
      obtain ⟨b,hb,H⟩ :=
        F.eventually.mp ((y.property t).and (F.mem_cut.mp hy t)) a
      obtain ⟨⟨hg,hc⟩,h⟩:=H b le_rfl
      obtain ⟨k,e,x,hx,j⟩:=F.refine_family U V f hv t _ _ hg h
      exact ⟨_,hb.trans (b.le_child e),x,hx,fun i w=>by rw [hc k e];exact j i w⟩
    · filter_upwards [y.property t] with a h x hx k e
      exact ⟨fun i=>(hx.1 i).pre (e.f i).isHom,
        fun i w=>by rw [h.2 k e];exact hx.2 i _⟩
  choose x hx using patched
  let x':F.Repr X:=⟨x,fun t=>(hx t).mono fun _ h=>⟨h.1.1,h.2⟩⟩
  refine ⟨F.classOf x',F.mem_cut.mpr fun t =>
    (hx t).mono fun _ h i w=>(h.1.2 i w).1, ?_⟩
  rw [map,act_class,classOf_eq]
  exact fun t=>(hx t).mono fun _ h i w=>by
    rw [actRep_apply,sub_zero];exact (h.1.2 i w).2
lemma cut_map (f:X.Arrow Y) (U:X.Cuts) :
    F.cut (fun i=>(f i).map (U i))=(F.cut U).map (F.map f):=by
  refine le_antisymm (F.lift_le _ _ _ (by simpa using s.reads_zero)) ?_
  rw [AddSubgroup.map_le_iff_le_comap, ← cut_comap]
  exact F.cut_mono (fun i=>(f i).gc.le_u_l _)
lemma cut_le {U V:X.Cuts} (h:s.Reads (fun i=>gap (U i) (V i)) 0) :
    F.cut U≤F.cut V:=by
  simpa [map_id] using F.lift_le V U (fun i=>(X i).id) (by simpa using h)
lemma cut_sup (U V:X.Cuts) :
    F.cut (fun i=>U i⊔V i)=F.cut U⊔F.cut V:=by
  apply le_antisymm _ (sup_le (F.cut_mono fun _=>le_sup_left)
    (F.cut_mono fun _=>le_sup_right))
  let Z:ObFam C:=fun i=>(OAI.NumberTheory.RFS.Stage.Obj.prod (X i) (X i))
  let W:Z.Cuts:=fun i=>(U i).prod (V i)
  let p:Z.Arrow X:=fun _=>fst ..; let q:Z.Arrow X:=fun _=>snd ..
  let f:Z.Arrow X:=fun i=>p i+q i
  have h i:U i⊔V i≤(f i).map (W i):=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Cut.mem_sup.mp hx
    exact Hom.mem_map.mpr ⟨(a,b),⟨ha,hb⟩,rfl⟩
  refine (F.cut_mono h).trans ?_
  rw [cut_map,show F.map f=_ from F.map_add_map p q]
  rintro _ ⟨z,hz,rfl⟩
  have hp:F.cut W≤(F.cut U).comap (F.map p):=by
    rw [← cut_comap];exact F.cut_mono fun i _ h=>h.1
  have hq:F.cut W≤(F.cut V).comap (F.map q):=by
    rw [← cut_comap];exact F.cut_mono fun i _ h=>h.2
  exact AddSubgroup.mem_sup.mpr ⟨F.map p z,hp hz,F.map q z,hq hz,rfl⟩
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
abbrev prod (T S:Tower M):Tower M where
  α:=T×S
  suf a:=(T.suf a).prod (S.suf a)
  run s:=(T.run s).prodMap (S.run s)
  anti _ _ h _ hx:=⟨T.anti h hx.1,S.anti h hx.2⟩
  cover x:=by
    obtain ⟨a,ha⟩:=T.cover x.1
    obtain ⟨b,hb⟩:=S.cover x.2
    exact ⟨min a b,T.anti (min_le_left ..) ha,S.anti (min_le_right ..) hb⟩
  sep _ h:=Prod.ext (T.sep _ fun a=>(h a).1) (S.sep _ fun a=>(h a).2)
  complete x h:=by
    obtain ⟨y,hy⟩:=T.complete (fun n=>(x n).1) fun n=>(h n).1
    obtain ⟨z,hz⟩:=S.complete (fun n=>(x n).2) fun n=>(h n).2
    exact ⟨(y,z),fun n=>⟨hy n,hz n⟩⟩
  run_zero x:=Prod.ext (T.run_zero x.1) (S.run_zero x.2)
  run_add s t x:=Prod.ext (T.run_add s t x.1) (S.run_add s t x.2)
  run_mem s:=fun h=>⟨T.run_mem s h.1,S.run_mem s h.2⟩
  bar a b:=(OAI.NumberTheory.RFS.Stage.Obj.prod (T.bar a b) (S.bar a b))
  see a b :=
    let l:((T.suf a).prod (S.suf a)) →+ T.suf a:=⟨⟨fun x=>⟨x.val.1,x.property.1⟩,rfl⟩,fun _ _=>rfl⟩
    let r:((T.suf a).prod (S.suf a)) →+ S.suf a:=⟨⟨fun x=>⟨x.val.2,x.property.2⟩,rfl⟩,fun _ _=>rfl⟩
    ((T.see a b).comp l).prod ((S.see a b).comp r)
  surj a b:=by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩:=T.surj a b x
    obtain ⟨y,rfl⟩:=S.surj a b y
    exact ⟨⟨(x,y),x.property,y.property⟩,rfl⟩
  see_eq_zero x :=
    Prod.ext_iff.trans (and_congr (T.see_eq_zero _) (S.see_eq_zero _))
  trim_ex ha hb :=
    ⟨(T.trim ha hb).prodMap (S.trim ha hb),
      fun _=>Prod.ext (T.trim_see ..) (S.trim_see ..)⟩
  slide_ex s a b :=
    ⟨_,((T.semi_slide s a b).pre (IsHom.fst ..)).prod
        ((S.semi_slide s a b).pre (IsHom.snd ..)),
      fun _=>Prod.ext (T.slide_see ..) (S.slide_see ..)⟩
@[simp] theorem roll_prod (s) (x:(OAI.NumberTheory.RFS.Tower.prod T S)) :
    ((OAI.NumberTheory.RFS.Tower.prod T S)).roll s x=(T.roll s x.1,S.roll s x.2):=rfl
def fst (T S:Tower M):(OAI.NumberTheory.RFS.Tower.Hom ((OAI.NumberTheory.RFS.Tower.prod T S)) T) :=
  ⟨AddMonoidHom.fst T S,fun _ _=>rfl,
   Safe.aligned fun _ _=>⟨Obj.fst .., fun x=>⟨x.property.1,rfl⟩⟩⟩
def snd (T S:Tower M):(OAI.NumberTheory.RFS.Tower.Hom ((OAI.NumberTheory.RFS.Tower.prod T S)) S) :=
  ⟨AddMonoidHom.snd T S,fun _ _=>rfl,
   Safe.aligned fun _ _=>⟨Obj.snd .., fun x=>⟨x.property.2,rfl⟩⟩⟩
variable {R:Tower M}
def Hom.prod (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (g:(OAI.NumberTheory.RFS.Tower.Hom T R)):(OAI.NumberTheory.RFS.Tower.Hom T ((OAI.NumberTheory.RFS.Tower.prod S R))) where
  toAdd:=f.toAdd.prod g.toAdd
  rolls s x:=Prod.ext (f.rolls s x) (g.rolls s x)
  safe:=fun a=>by
    filter_upwards [f.safe a,g.safe a] with c hf hg d
    filter_upwards [hf d,hg d]
    rintro b ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F.prod G,fun x => ?_⟩
    obtain ⟨u,e⟩:=hF x
    obtain ⟨v,k⟩:=hG x
    exact ⟨⟨u,v⟩,Prod.ext e k⟩
def inl (T S:Tower M):(OAI.NumberTheory.RFS.Tower.Hom T ((OAI.NumberTheory.RFS.Tower.prod T S))):=T.id.prod 0
def inr (T S:Tower M):(OAI.NumberTheory.RFS.Tower.Hom S ((OAI.NumberTheory.RFS.Tower.prod T S))):=Hom.prod 0 S.id
@[simp] theorem fst_apply (p:(OAI.NumberTheory.RFS.Tower.prod T S)):fst T S p=p.1:=rfl
@[simp] theorem snd_apply (p:(OAI.NumberTheory.RFS.Tower.prod T S)):snd T S p=p.2:=rfl
@[simp] theorem Hom.prod_apply (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (g:(OAI.NumberTheory.RFS.Tower.Hom T R)) (x:T) :
    f.prod g x=(f x,g x):=rfl
@[simp] theorem inl_apply (x:T):inl T S x=(x,0):=rfl
@[simp] theorem inr_apply (y:S):inr T S y=(0,y):=rfl
def Hom.prodMap {R':Tower M} (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (g:(OAI.NumberTheory.RFS.Tower.Hom R R')) :
    (OAI.NumberTheory.RFS.Tower.Hom ((OAI.NumberTheory.RFS.Tower.prod T R)) ((OAI.NumberTheory.RFS.Tower.prod S R'))) :=
  (f.comp (fst ..)).prod (g.comp (snd ..))
@[simp] theorem Hom.prodMap_apply {R':Tower M} (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (g:(OAI.NumberTheory.RFS.Tower.Hom R R')) (p:(OAI.NumberTheory.RFS.Tower.prod T R)) :
    f.prodMap g p=(f p.1,g p.2):=rfl
lemma Adm.prod {P Q} (h:T.Adm P) (k:S.Adm Q) :
    ((OAI.NumberTheory.RFS.Tower.prod T S)).Adm (fun x=>P x.1∧Q x.2):=by
  intro a b
  refine ⟨(h.trace a b).prod (k.trace a b),fun z => ?_⟩
  constructor
  · rintro ⟨⟨x,hx,e⟩,⟨y,hy,f⟩⟩
    exact ⟨⟨(x,y),x.property,y.property⟩,⟨hx,hy⟩,Prod.ext e f⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨⟨_,x.property.1⟩,hx,rfl⟩,⟨⟨_,x.property.2⟩,hy,rfl⟩⟩
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
namespace Forest
variable (F:Forest s C) {X Y Z:ObFam C}
def Epic (f:X.Arrow Y):Prop:=s.Reads (fun i=>gap ⊤ (f i).range) 0
lemma epic_comp {f:X.Arrow Y} {g:Y.Arrow Z}
    (hf:Epic (s:=s) f) (hg:Epic (s:=s) g) :
    Epic (s:=s) (fun i=>(g i).comp (f i)):=by
  unfold Epic at *
  have h:=hg.add hf;rw [add_zero] at h
  refine null_mono h (fun i=>gap_nonneg ..) fun i => ?_
  refine (gap_triangle _ (g i).range _).trans (add_le_add le_rfl ?_)
  rw [← Hom.map_top, ← Hom.map_top,Hom.gap_map,Hom.comp_map]
  exact gap_anti_right _ ((g i).gc.le_u_l _)
lemma generic_proj (X:ObFam C) :
    ∃ (a:F.Node) (p:∀ b:F.Node,(F.S b.j).Arrow X),
      (∀ b≥a,Epic (s:=s) (p b)) ∧
      ∀ b k (e:F.Edge b.j k),p (b.child e)=fun i=>(p b i).comp (e.f i):=by
  classical
  obtain ⟨j,⟨g⟩⟩:=F.cover X
  let base:∀ j,(F.S j).Arrow X :=
    Function.update (fun _ _=>0) j (fun i=>(g i).hom)
  obtain ⟨p,hp,h⟩:=F.section_rec (fun b=>(F.S b.j).Arrow X) base
    (fun _ _ e f i=>(f i).comp (e.f i))
  refine ⟨⟨j, .root j⟩,p,Node.induction ?_ ?_,h⟩
  · have hb:base j=_:=Function.update_self ..
    rw [hp,hb]
    refine s.reads_zero.congr fun i => ?_
    rw [Hom.range_eq_top.mpr (g i).surjective,gap_self]
  · intro b _ ih k e
    rw [h]
    exact epic_comp e.epic ih
lemma null_of_top (V:X.Cuts) (h:F.cut V = ⊤) :
    s.Reads (fun i=>gap ⊤ (V i)) 0:=by
  classical
  obtain ⟨a,p,hp,hc⟩:=F.generic_proj X
  let x:F.Repr X:=⟨fun t=>if t=0 then fun b i=>p b i else 0,by
    intro t
    dsimp only
    split
    · rename_i ht;subst t
      exact Eventually.of_forall fun b =>
        ⟨F.semi_arrow (p b),fun k e i w=>by dsimp;rw [hc];rfl⟩
    · exact Eventually.of_forall fun _=>⟨F.semi_zero _ _ _,fun _ _ _ _=>rfl⟩⟩
  have hx:F.classOf x∈F.cut V:=h.symm ▸ trivial
  obtain ⟨b,hb,k⟩:=F.eventually.mp (F.mem_cut.mp hx 0) a
  have e i:(p b i).range≤V i :=
    Hom.map_le.mpr fun w _=>by simpa [x] using k b le_rfl i w
  exact null_mono (hp b hb) (fun i=>gap_nonneg ..) (fun i=>gap_anti_right _ (e i))
lemma cut_le_iff (U V:X.Cuts) :
    F.cut U≤F.cut V↔s.Reads (fun i=>gap (U i) (V i)) 0:=by
  refine ⟨fun h => ?_,F.cut_le⟩
  let A:ObFam C:=fun i=>(U i).sub
  let f:A.Arrow X:=fun i=>(U i).incl
  have hw:F.cut (fun i=>(f i).comap (V i)) = ⊤ := by
    rw [cut_comap, ← top_le_iff, ← F.cut_top A, ← AddSubgroup.map_le_iff_le_comap,
      ← cut_map]
    simpa [f] using h
  exact (F.null_of_top _ hw).congr fun i=>by rw [← Hom.gap_map];simp [f]
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
structure Lat (T:Tower M) where
  sg:AddSubgroup T
  adm:T.Adm (· ∈ sg)
  lower:∃ a,T.suf a ≤ sg
  upper:∃ a,sg≤T.suf a
  rolls {s}:0 ≤ s → ∀ ⦃x⦄, x∈sg→T.roll s x∈sg
structure Sub (T:Tower M) where
  sg:AddSubgroup T
  adm:T.Adm (· ∈ sg)
  closed (x):(∀ a, ∃ y∈sg,x-y∈T.suf a)→x∈sg
  rolls (s):∀ ⦃x⦄, x∈sg→T.roll s x∈sg
namespace Lat
lemma sg_injective:Function.Injective (sg:T.Lat→_):=by
  rintro ⟨_,_,_ ,_,_⟩ ⟨_,_,_ ,_,_⟩ rfl;rfl
instance:Membership T T.Lat:=⟨fun U x=>x∈U.sg⟩
lemma ext {U V:T.Lat} (h:∀ x,x∈U↔x∈V):U=V :=
  sg_injective (SetLike.ext h)
@[simp] theorem mem_sg {U:T.Lat} {x:T}:x∈U.sg↔x∈U:=Iff.rfl
@[simp] theorem zero_mem (U:T.Lat):(0:T)∈U:=U.sg.zero_mem
lemma add_mem (U:T.Lat) {x y:T} (hx:x∈U) (hy:y∈U):x+y∈U :=
  U.sg.add_mem hx hy
lemma neg_mem (U:T.Lat) {x:T} (hx:x∈U) : -x∈U:=U.sg.neg_mem hx
lemma sub_mem (U:T.Lat) {x y:T} (hx:x∈U) (hy:y∈U):x - y∈U :=
  U.sg.sub_mem hx hy
instance:PartialOrder T.Lat where
  __:=PartialOrder.lift sg sg_injective
  le U V:=∀ ⦃x:T⦄, x∈U→x∈V
lemma le_def {U V:T.Lat}:U≤V ↔ ∀ ⦃x:T⦄, x∈U→x∈V:=Iff.rfl
@[simp] theorem sg_le_sg {U V:T.Lat}:U.sg≤V.sg↔U≤V:=Iff.rfl
end Lat
namespace Sub
lemma sg_injective:Function.Injective (sg:T.Sub→_):=by
  rintro ⟨_,_ ,_,_⟩ ⟨_,_ ,_,_⟩ rfl;rfl
instance:Membership T T.Sub:=⟨fun U x=>x∈U.sg⟩
lemma ext {U V:T.Sub} (h:∀ x,x∈U↔x∈V):U=V :=
  sg_injective (SetLike.ext h)
@[simp] theorem mem_sg {U:T.Sub} {x:T}:x∈U.sg↔x∈U:=Iff.rfl
@[simp] theorem zero_mem (U:T.Sub):(0:T)∈U:=U.sg.zero_mem
lemma add_mem (U:T.Sub) {x y:T} (hx:x∈U) (hy:y∈U):x+y∈U :=
  U.sg.add_mem hx hy
lemma neg_mem (U:T.Sub) {x:T} (hx:x∈U) : -x∈U:=U.sg.neg_mem hx
lemma sub_mem (U:T.Sub) {x y:T} (hx:x∈U) (hy:y∈U):x - y∈U :=
  U.sg.sub_mem hx hy
instance:PartialOrder T.Sub where
  __:=PartialOrder.lift sg sg_injective
  le U V:=∀ ⦃x:T⦄, x∈U→x∈V
lemma le_def {U V:T.Sub}:U≤V ↔ ∀ ⦃x:T⦄, x∈U→x∈V:=Iff.rfl
@[simp] theorem sg_le_sg {U V:T.Sub}:U.sg≤V.sg↔U≤V:=Iff.rfl
end Sub
namespace Sub
instance:BoundedOrder T.Sub where
  top:=⟨⊤, Adm.top,fun _ _=>trivial,fun _ _ _=>trivial⟩
  le_top _ _ _:=trivial
  bot:=⟨⊥, Adm.bot,fun x h=>T.sep x fun a=>by
    obtain ⟨_,rfl,hx⟩:=h a;simpa using hx,
    fun s=>by intro x e;rw [show x=0 from e,map_zero];exact rfl⟩
  bot_le U:=bot_le (a:=U.sg)
@[simp] theorem mem_bot {x:T}:x∈(⊥ : T.Sub)↔x=0 := .rfl
@[simp] theorem mem_top (x:T):x∈(⊤ : T.Sub):=trivial
@[simp] theorem roll_mem (U:T.Sub) (s) (x) :
    T.roll s x∈U↔x∈U :=
  ⟨fun h=>by simpa [roll_roll] using U.rolls (-s) h,fun h=>U.rolls s h⟩
def prod (U:T.Sub) (V:S.Sub):((OAI.NumberTheory.RFS.Tower.prod T S)).Sub where
  sg:=U.sg.prod V.sg
  adm:=U.adm.prod V.adm
  rolls s:=fun _ h=>⟨U.rolls s h.1,V.rolls s h.2⟩
  closed _ h:=⟨U.closed _ fun a =>
    let ⟨x,hx,k⟩:=h a;⟨x.1,hx.1,k.1⟩,
    V.closed _ fun a=>let ⟨x,hx,k⟩:=h a;⟨x.2,hx.2,k.2⟩⟩
@[simp] theorem mem_prod {U:T.Sub} {V:S.Sub} {p:(OAI.NumberTheory.RFS.Tower.prod T S)} :
    p∈U.prod V↔p.1∈U∧p.2∈V := .rfl
end Sub
def tail (T:Tower M) (d:ℝ):T.Lat where
  sg:=T.suf d
  adm:=Adm.suf d
  lower:=⟨_,le_rfl⟩
  upper:=⟨_,le_rfl⟩
  rolls h _ hx:=T.anti (le_add_of_nonneg_right h) (T.roll_mem _ hx)
@[simp] theorem mem_tail {d} {x:T}:x∈T.tail d↔x∈T.suf d := .rfl
namespace Lat
instance:Zero T.Lat:=⟨T.tail 0⟩
lemma lower_ev (L:T.Lat):∀ᶠ a in atTop,T.suf a≤L.sg :=
  let ⟨a,h⟩:=L.lower
  (eventually_ge_atTop a).mono fun _ he=>(T.anti he).trans h
lemma upper_ev (L:T.Lat):∀ᶠ a in atBot,L.sg≤T.suf a :=
  let ⟨a,h⟩:=L.upper
  (eventually_le_atBot a).mono fun _ he=>h.trans (T.anti he)
def prod (U:T.Lat) (V:S.Lat):((OAI.NumberTheory.RFS.Tower.prod T S)).Lat where
  sg:=U.sg.prod V.sg
  adm:=U.adm.prod V.adm
  rolls h _ k:=⟨U.rolls h k.1,V.rolls h k.2⟩
  lower :=
    let ⟨a,h,k⟩:=(U.lower_ev.and V.lower_ev).exists
    ⟨a,fun _ p=>⟨h p.1,k p.2⟩⟩
  upper :=
    let ⟨a,h,k⟩:=(U.upper_ev.and V.upper_ev).exists
    ⟨a,fun _ p=>⟨h p.1,k p.2⟩⟩
@[simp] theorem mem_prod {U:T.Lat} {V:S.Lat} {p:(OAI.NumberTheory.RFS.Tower.prod T S)} :
    p∈U.prod V↔p.1∈U∧p.2∈V := .rfl
lemma adm_sup (L K:T.Lat):T.Adm (· ∈ L.sg⊔K.sg):=by
  obtain ⟨a,h⟩:=(L.prod K).upper
  refine ((L.prod K).adm.image a (fun _ hp=>h hp)
    (T.fst T+T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_,hp,e⟩=>⟨_,hp.1,_,hp.2,e⟩,
    fun ⟨y,h,_,k,e⟩=>⟨(y,_),⟨h,k⟩,e⟩⟩
instance:Lattice T.Lat where
  inf L K:={
    sg:=L.sg⊓K.sg
    adm:=L.adm.inter K.adm K.lower.choose_spec
    rolls:=fun h _ k=>⟨L.rolls h k.1,K.rolls h k.2⟩
    lower:=let ⟨a,h,k⟩:=(L.lower_ev.and K.lower_ev).exists;⟨a,le_inf h k⟩
    upper:=let ⟨a,h⟩:=L.upper;⟨a,inf_le_left.trans h⟩
  }
  sup L K:={
    sg:=L.sg⊔K.sg
    adm:=L.adm_sup K
    rolls:=by
      intro s h x k
      obtain ⟨_,hy,_,hz,rfl⟩:=AddSubgroup.mem_sup.mp k
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr ⟨_,L.rolls h hy,_,K.rolls h hz,rfl⟩
    lower:=let ⟨a,h⟩:=L.lower;⟨a,h.trans le_sup_left⟩
    upper:=let ⟨a,h,k⟩:=(L.upper_ev.and K.upper_ev).exists;⟨a,sup_le h k⟩
  }
  inf_le_left U V:=inf_le_left (a:=U.sg) (b:=V.sg)
  inf_le_right U V:=inf_le_right (a:=U.sg) (b:=V.sg)
  le_inf _ _ _ h k:=show _≤(_:AddSubgroup T)⊓_ from le_inf h k
  le_sup_left U V:=le_sup_left (a:=U.sg) (b:=V.sg)
  le_sup_right U V:=le_sup_right (a:=U.sg) (b:=V.sg)
  sup_le _ _ _ h k:=show (_:AddSubgroup T)⊔_≤_ from sup_le h k
@[simp] theorem mem_inf {U V:T.Lat} {x:T} :
    x∈U⊓V↔x∈U∧x∈V:=Iff.rfl
lemma mem_sup {U V:T.Lat} {x:T} :
    x∈U⊔V ↔ ∃ y∈U, ∃ z∈V,y+z=x:=AddSubgroup.mem_sup
def down (L:T.Lat) (s:ℝ):T.Lat where
  sg:=L.sg.map (T.roll s).toAddMonoidHom
  adm:=L.adm.roll s
  rolls:=by
    intro t h _ hx
    obtain ⟨x,k,rfl⟩:=AddSubgroup.mem_map.mp hx
    refine AddSubgroup.mem_map.mpr ⟨_,L.rolls h k, ?_⟩
    change T.roll s _=T.roll t (T.roll s x)
    rw [roll_roll,roll_roll,add_comm]
  lower:=by
    obtain ⟨a,h⟩:=L.lower
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩:=(T.roll s).surjective x
    exact AddSubgroup.mem_map.mpr ⟨x,h ((T.roll_mem_iff s).mp hx),rfl⟩
  upper:=by
    obtain ⟨a,h⟩:=L.upper
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨_,hy,rfl⟩:=AddSubgroup.mem_map.mp hx
    exact T.roll_mem s (h hy)
lemma mem_down {L:T.Lat} {s} {x:T} :
    x∈L.down s ↔ ∃ y∈L,T.roll s y=x := .rfl
@[simp] theorem roll_mem_down {L:T.Lat} {s} {x:T} :
    T.roll s x∈L.down s↔x∈L:=by simp [mem_down]
instance:Shift T.Lat where
  shift L s:=L.down (-s)
  rate:=T.rank
end Lat
def Hom.Sends (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (L:T.Lat) (K:S.Lat):Prop :=
  ∀ ⦃x⦄, x∈L→f x∈K
lemma Hom.Sends.down {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {L K} (h:f.Sends L K) (s) :
    f.Sends (L.down s) (K.down s):=by
  intro x hx
  obtain ⟨_,hy,rfl⟩:=Lat.mem_down.mp hx
  rw [map_roll,Lat.roll_mem_down]
  exact h hy
def Hom.Carries (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (U:T.Sub) (V:S.Sub):Prop :=
  ∀ ⦃x⦄, x∈U→f x∈V
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
namespace Forest
abbrev Index (s:ScoreScale I) (C:I→Stage) :=
  {X:ObFam C // s.Fits X}
variable (F:Forest s C) {X Y:ObFam C}
def adm (U:AddSubgroup (F.Point X)):Prop :=
  ∃ V,F.cut V=U
def wt (U:AddSubgroup (F.Point X)):ℝ :=
  s.score fun i=>len (Function.invFun F.cut U i)
lemma bound_len (h:s.Fits X) (U:X.Cuts):s.Bound (fun i=>len (U i)) :=
  h.mono (fun _=>Cut.len_nonneg _) (fun _=>Cut.len_le_vol _)
lemma score_le (h:s.Fits X) {U V:X.Cuts} (e:F.cut U≤F.cut V) :
    s.score (fun i=>len (U i)) ≤ s.score (fun i=>len (V i)) :=
  sub_nonpos.mp <| ((bound_len h U).reads.sub (bound_len h V).reads).le
    ((F.cut_le_iff ..).mp e) (fun _=>sub_le_gap ..)
lemma wt_cut (h:s.Fits X) (U:X.Cuts) :
    F.wt (F.cut U)=s.score (fun i=>len (U i)):=by
  have e:F.cut (Function.invFun F.cut (F.cut U))=F.cut U :=
    Function.invFun_eq ⟨_,rfl⟩
  exact le_antisymm (F.score_le h e.le) (F.score_le h e.ge)
lemma reads (h:s.Fits X) (U:X.Cuts) :
    s.Reads (fun i=>len (U i)) (F.wt (F.cut U)):=by
  rw [F.wt_cut h];exact (bound_len h U).reads
def wire (X Y:ObFam C):AddSubgroup (F.Point X →+ F.Point Y):={
  carrier:=Set.range F.map
  zero_mem':=⟨_,F.map_zero_map ..⟩
  , add_mem':=by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨_,F.map_add_map f g⟩
  neg_mem':=by rintro _ ⟨f,rfl⟩;exact ⟨_,F.map_neg_map f⟩
}
lemma map_ker (f:X.Arrow Y) :
    (F.map f).ker=F.cut (fun i=>(f i).ker):=by
  simp only [← Hom.comap_bot,cut_comap,cut_bot];rfl
lemma map_range (f:X.Arrow Y) :
    (F.map f).range=F.cut (fun i=>(f i).range):=by
  simp only [← Hom.map_top,cut_map,cut_top]
  ext;simp [AddSubgroup.mem_map]
lemma map_injective {f:X.Arrow Y} (hf:∀ i,Function.Injective (f i)) :
    Function.Injective (F.map f):=by
  rw [← AddMonoidHom.ker_eq_bot_iff,map_ker]
  simp [Hom.ker_eq_bot.mpr (hf _),cut_bot]
lemma map_surjective {f:X.Arrow Y} (hf:∀ i,Function.Surjective (f i)) :
    Function.Surjective (F.map f):=by
  rw [← AddMonoidHom.range_eq_top,map_range]
  simp [Hom.range_eq_top.mpr (hf _),cut_top]
abbrev Model (i:Index s C):=F.Point i.val
lemma has_prod (i j:Index s C) :
    ∃ k:Index s C,
      ∃ p∈F.wire k.val i.val, ∃ q∈F.wire k.val j.val,
      ∃ l∈F.wire i.val k.val, ∃ r∈F.wire j.val k.val,
      (∀ x y,p (l x+r y)=x∧q (l x+r y)=y) ∧ ∀ z,l (p z)+r (q z)=z:=by
  rcases i with ⟨X,h⟩;rcases j with ⟨Y,h'⟩
  let Z:ObFam C:=fun i=>(OAI.NumberTheory.RFS.Stage.Obj.prod (X i) (Y i))
  let p:Z.Arrow X:=fun _=>fst ..
  let q:Z.Arrow Y:=fun _=>snd ..
  let l:X.Arrow Z:=fun _=>inl ..
  let r:Y.Arrow Z:=fun _=>inr ..
  refine ⟨⟨Z,(h.add h').congr fun _=>(vol_prod ..).symm⟩,F.map p,⟨_,rfl⟩,
    F.map q,⟨_,rfl⟩,F.map l,⟨_,rfl⟩,F.map r,⟨_,rfl⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩:=F.classOf_surj x
    obtain ⟨y,rfl⟩:=F.classOf_surj y
    simp only [map,act_class, ← map_add F.classOf,classOf_eq]
    constructor <;> intro t <;> refine Eventually.of_forall fun a i w => ?_
    · simp only [actRep_apply,AddSubgroup.coe_add,Pi.add_apply,sub_zero]
      exact add_zero _
    · simp only [actRep_apply,AddSubgroup.coe_add,Pi.add_apply,sub_zero]
      exact zero_add _
  · intro z
    obtain ⟨z,rfl⟩:=F.classOf_surj z
    simp only [map,act_class, ← map_add F.classOf,classOf_eq]
    intro t;refine Eventually.of_forall fun a i w => ?_
    simp only [AddSubgroup.coe_add,Pi.add_apply,actRep_apply,sub_zero]
    exact Prod.ext (add_zero _) (zero_add _)
def present:Presentation F.Model where
  adm _:=F.adm
  wt _:=F.wt
  wire _ _:=F.wire _ _
  id _:=⟨_,F.map_id _⟩
  comp:=by rintro _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;exact ⟨_,F.map_comp ..⟩
  adm_bot _:=⟨_,F.cut_bot _⟩
  adm_top _:=⟨_,F.cut_top _⟩
  adm_inf:=by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;exact ⟨_,F.cut_inf ..⟩
  adm_sup:=by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;exact ⟨_,F.cut_sup ..⟩
  wt_bot i:=by
    rw [← F.cut_bot,F.wt_cut i.property]
    simpa using s.reads_zero.score
  wt_mono:=by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ e
    rw [F.wt_cut h,F.wt_cut h]
    exact F.score_le h e
  wt_val:=by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    rw [← cut_inf, ← cut_sup]
    exact (((F.reads h _).add (F.reads h _)).congr fun i=>len_val (U i) (V i)).unique
      ((F.reads h U).add (F.reads h V))
  adm_map:=by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;exact ⟨_,F.cut_map ..⟩
  adm_comap:=by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;exact ⟨_,F.cut_comap ..⟩
  wt_map:=by
    rintro ⟨X,h⟩ ⟨Y,k⟩ _ _ ⟨f,rfl⟩ ⟨U,rfl⟩
    rw [← cut_map,map_ker, ← cut_inf]
    exact (((F.reads k _).add (F.reads h _)).congr fun i=>(f i).rank (U i)).unique
      (F.reads h U)
  has:=⟨⟨fun i=>(C i).pi (fun x:Empty=>x.elim),
    s.bound_zero.congr fun _=>by simp [vol_pi]⟩⟩
  sub:=by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f:(ObFam.Arrow (fun i=>(U i).sub) X):=fun i=>(U i).incl
    refine ⟨⟨_,(bound_len h U).congr (fun i=>(U i).vol_sub.symm)⟩,F.map f,⟨_,rfl⟩,
      F.map_injective (fun i=>(U i).incl_injective), ?_⟩
    simp [map_range,f]
  quo:=by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f:X.Arrow (fun i=>(U i).quot):=fun i=>(U i).proj
    refine ⟨⟨_,(h.sub (bound_len h U)).congr (fun i=>(U i).vol_quot.symm)⟩,F.map f,⟨_,rfl⟩,
      F.map_surjective (fun i=>(U i).proj_surjective), ?_⟩
    simp [map_ker,f]
  prod:=F.has_prod
abbrev D:=F.present.stage
abbrev obj (h:s.Fits X):F.D.Obj:=F.present.obj ⟨X,h⟩
def transMap (h:s.Fits X) (k:s.Fits Y) (f:X.Arrow Y) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom (F.obj h) (F.obj k)) :=
  ⟨_,F.present.hom (i:=⟨_,h⟩) (j:=⟨_,k⟩) (f:=F.map f) ⟨_,rfl⟩⟩
def portal:StagePortal s C F.D where
  base _:=F.obj
  transCut h U:=⟨F.cut U,⟨U,rfl⟩⟩
  transMap:=F.transMap
  transCut_top _:=Cut.sg_injective (F.cut_top _)
  transCut_bot _:=Cut.sg_injective (F.cut_bot _)
  transCut_inf _ U V:=Cut.sg_injective (F.cut_inf U V)
  transCut_sup _ U V:=Cut.sg_injective (F.cut_sup U V)
  transCut_len:=F.reads
  transMap_id {X} _:=Hom.ext (without_expected_type DFunLike.congr_fun (F.map_id X))
  transMap_add _ _ f g:=Hom.ext (without_expected_type DFunLike.congr_fun (F.map_add_map f g))
  transMap_comp _ _ _ g f:=Hom.ext (without_expected_type DFunLike.congr_fun (F.map_comp g f))
  transCut_map _ _ f U:=Cut.sg_injective (F.cut_map f U)
  transCut_comap _ _ f U:=Cut.sg_injective (F.cut_comap f U)
  transCut_surj _ V:=by
    obtain ⟨U,hU⟩:=V.adm
    exact ⟨U,Cut.sg_injective hU⟩
  covers x:=⟨_,_,⟨F.present.iso x⟩⟩
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower.Lat
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RFS.Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
def impose (L:T.Lat) (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (K:S.Lat):T.Lat where
  sg:=L.sg⊓K.sg.comap f.toAdd
  adm a b :=
    (L.adm.project (((K.adm.reads K.lower.choose_spec).pre f.safe).and
      (Reads.see a b)) a).congr fun _ =>
      ⟨fun ⟨x,hx,hf,_,e⟩=>⟨x,⟨hx,hf⟩,e⟩,
       fun ⟨x,⟨hx,hf⟩,e⟩=>⟨x,hx,hf,x.property,e⟩⟩
  lower:=by
    obtain ⟨a,ha⟩:=L.lower
    obtain ⟨c,hc⟩:=(f.safe a).exists
    obtain ⟨d,hd⟩:=K.lower
    obtain ⟨b,⟨g,hg⟩,hb⟩:=((hc d).and (eventually_ge_atTop a)).exists
    refine ⟨b,fun x hx=>⟨ha (T.anti hb hx),hd ?_⟩⟩
    obtain ⟨k,h⟩:=hg ⟨x,T.anti hb hx⟩
    rw [(T.see_eq_zero ..).mpr hx,map_zero] at h
    exact (S.see_eq_zero ..).mp h.symm
  upper :=
    let ⟨a,ha⟩:=L.upper
    ⟨a,inf_le_left.trans ha⟩
  rolls {_} h x hx:=by
    refine ⟨L.rolls h hx.1, ?_⟩
    change f (T.roll _ x)∈K
    rw [Tower.Hom.map_roll]
    exact K.rolls h hx.2
@[simp] theorem mem_impose {L:T.Lat} {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {K:S.Lat} {x:T} :
    x∈L.impose f K↔x∈L∧f x∈K:=Iff.rfl
variable {ι:Type*}
lemma exists_imposeSet (L:T.Lat) (s:Finset ι) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom T S)) (K:S.Lat) :
    ∃ N:T.Lat, ∀ x,x∈N↔x∈L ∧ ∀ i∈s,f i x∈K:=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨L,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨N,hN⟩:=ih
    exact ⟨N.impose (f i) K,fun _=>by
      rw [mem_impose,hN,Finset.forall_mem_insert]
      tauto⟩
def imposeSet (L:T.Lat) (s:Finset ι) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom T S)) (K:S.Lat):T.Lat :=
  (L.exists_imposeSet s f K).choose
@[simp] theorem mem_imposeSet {L:T.Lat} {s:Finset ι} {f:ι→(OAI.NumberTheory.RFS.Tower.Hom T S)} {K:S.Lat} {x:T} :
    x∈L.imposeSet s f K↔x∈L ∧ ∀ i∈s,f i x∈K :=
  (L.exists_imposeSet s f K).choose_spec _
end OAI.NumberTheory.RFS.Tower.Lat
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower.Hom
variable {H:Stage} {M:H.Motion} {T S R:Tower M}
@[simp] theorem comp_zero (g:(OAI.NumberTheory.RFS.Tower.Hom S R)):g.comp (0:(OAI.NumberTheory.RFS.Tower.Hom T S))=0:=by apply OAI.NumberTheory.RFS.Tower.Hom.ext;intro px;simp
@[simp] theorem zero_comp (f:(OAI.NumberTheory.RFS.Tower.Hom T S)):(0:(OAI.NumberTheory.RFS.Tower.Hom S R)).comp f=0:=rfl
lemma comp_add (g:(OAI.NumberTheory.RFS.Tower.Hom S R)) (f f':(OAI.NumberTheory.RFS.Tower.Hom T S)) :
    g.comp (f+f')=g.comp f+g.comp f':=by apply OAI.NumberTheory.RFS.Tower.Hom.ext;intro px;simp
lemma add_comp (g g':(OAI.NumberTheory.RFS.Tower.Hom S R)) (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) :
    (g+g').comp f=g.comp f+g'.comp f:=rfl
lemma comp_sum {ι:Type*} (g:(OAI.NumberTheory.RFS.Tower.Hom S R)) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom T S)) (s:Finset ι) :
    g.comp (∑ i∈s,f i) = ∑ i∈s,g.comp (f i):=by apply OAI.NumberTheory.RFS.Tower.Hom.ext;intro px;simp
lemma sum_comp {ι:Type*} (g:ι→(OAI.NumberTheory.RFS.Tower.Hom S R)) (s:Finset ι) (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) :
    (∑ i∈s,g i).comp f = ∑ i∈s,(g i).comp f:=by apply OAI.NumberTheory.RFS.Tower.Hom.ext;intro px;simp
instance:Ring ((OAI.NumberTheory.RFS.Tower.Hom T T)) where
  one:=T.id
  mul:=comp
  mul_assoc:=fun _ _ _=>rfl
  one_mul:=fun _=>rfl
  mul_one:=fun _=>rfl
  left_distrib:=comp_add
  right_distrib:=add_comp
  zero_mul:=zero_comp
  mul_zero:=comp_zero
@[simp] theorem one_apply (x:T):(1:(OAI.NumberTheory.RFS.Tower.Hom T T)) x=x:=rfl
@[simp] theorem mul_apply (f g:(OAI.NumberTheory.RFS.Tower.Hom T T)) (x:T):(f*g) x=f (g x):=rfl
namespace Sends
variable {L L':T.Lat} {K K':S.Lat} {f g:(OAI.NumberTheory.RFS.Tower.Hom T S)}
lemma mono (h:f.Sends L K) (hL:L'≤L) (hK:K≤K'):f.Sends L' K' :=
  fun _ hx=>hK (h (hL hx))
lemma comp {N:R.Lat} {g:(OAI.NumberTheory.RFS.Tower.Hom S R)}
    (k:g.Sends K N) (h:f.Sends L K):(g.comp f).Sends L N :=
  fun _ hx=>k (h hx)
@[simp] theorem id:T.id.Sends L L:=fun _ hx=>hx
@[simp] theorem one:(1:(OAI.NumberTheory.RFS.Tower.Hom T T)).Sends L L:=id
lemma mul {f g:(OAI.NumberTheory.RFS.Tower.Hom T T)} {L'':T.Lat}
    (h:f.Sends L' L'') (k:g.Sends L L'):(f*g).Sends L L'' :=
  h.comp k
@[simp] theorem zero:(0:(OAI.NumberTheory.RFS.Tower.Hom T S)).Sends L K:=fun _ _=>K.zero_mem
lemma neg (h:f.Sends L K):(-f).Sends L K:=fun _ hx=>K.neg_mem (h hx)
lemma add (h:f.Sends L K) (k:g.Sends L K):(f+g).Sends L K :=
  fun _ hx=>K.add_mem (h hx) (k hx)
lemma sub (h:f.Sends L K) (k:g.Sends L K):(f-g).Sends L K :=
  fun _ hx=>K.sub_mem (h hx) (k hx)
end Sends
namespace Carries
variable {L L':T.Sub} {K K':S.Sub} {f g:(OAI.NumberTheory.RFS.Tower.Hom T S)}
lemma mono (h:f.Carries L K) (hL:L'≤L) (hK:K≤K'):f.Carries L' K' :=
  fun _ hx=>hK (h (hL hx))
lemma comp {N:R.Sub} {g:(OAI.NumberTheory.RFS.Tower.Hom S R)}
    (k:g.Carries K N) (h:f.Carries L K):(g.comp f).Carries L N :=
  fun _ hx=>k (h hx)
@[simp] theorem id:T.id.Carries L L:=fun _ hx=>hx
@[simp] theorem one:(1:(OAI.NumberTheory.RFS.Tower.Hom T T)).Carries L L:=id
lemma mul {f g:(OAI.NumberTheory.RFS.Tower.Hom T T)} {L'':T.Sub}
    (h:f.Carries L' L'') (k:g.Carries L L'):(f*g).Carries L L'' :=
  h.comp k
@[simp] theorem zero:(0:(OAI.NumberTheory.RFS.Tower.Hom T S)).Carries L K:=fun _ _=>K.zero_mem
lemma neg (h:f.Carries L K):(-f).Carries L K:=fun _ hx=>K.neg_mem (h hx)
lemma add (h:f.Carries L K) (k:g.Carries L K):(f+g).Carries L K :=
  fun _ hx=>K.add_mem (h hx) (k hx)
lemma sub (h:f.Carries L K) (k:g.Carries L K):(f-g).Carries L K :=
  fun _ hx=>K.sub_mem (h hx) (k hx)
end Carries
end OAI.NumberTheory.RFS.Tower.Hom
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
variable {ι:Type} [Finite ι]
abbrev pi (A:ι→Tower M):Tower M where
  α:=∀ i,A i
  suf a:=AddSubgroup.pi Set.univ fun i=>(A i).suf a
  run s:=⟨⟨fun x i=>(A i).run s (x i),funext fun i=>map_zero _⟩,
    fun x y=>funext fun i=>map_add _ (x i) (y i)⟩
  anti _ _ h _ hx i hi:=(A i).anti h (hx i hi)
  cover x:=by
    have ev (i):∀ᶠ a in atBot,x i∈(A i).suf a :=
      let ⟨a,h⟩:=(A i).cover (x i)
      (eventually_le_atBot a).mono fun _ he=>(A i).anti he h
    obtain ⟨a,h⟩:=(eventually_all.mpr ev).exists
    exact ⟨a,fun i _=>h i⟩
  sep _ h:=funext fun i=>(A i).sep _ fun a=>h a i trivial
  complete x h:=by
    choose y hy using fun i =>
      (A i).complete (fun n=>x n i) (fun n=>h n i trivial)
    exact ⟨y,fun n i _=>hy i n⟩
  run_zero x:=funext fun i=>(A i).run_zero (x i)
  run_add s t x:=funext fun i=>(A i).run_add s t (x i)
  run_mem s:=fun h i hi=>(A i).run_mem s (h i hi)
  bar a b:=H.pi fun i=>(A i).bar a b
  see a b :=
    let G:=AddSubgroup.pi Set.univ fun i=>(A i).suf a
    let f (i):G →+ (A i).suf a :=
      ⟨⟨fun x=>⟨x.val i,x.property i trivial⟩,rfl⟩,fun _ _=>rfl⟩
    let g (i):=((A i).see a b).comp (f i)
    ⟨⟨fun x i=>g i x,funext fun i=>map_zero (g i)⟩,
     fun x y=>funext fun i=>map_add (g i) x y⟩
  surj a b:=by
    intro z
    choose x h using fun i=>(A i).surj a b (z i)
    exact ⟨⟨fun i=>x i,fun i _=>(x i).property⟩,funext h⟩
  see_eq_zero {a b} x:=by
    let h (i):=(A i).see_eq_zero (b:=b) (a:=a) ⟨_,x.property i trivial⟩
    exact ⟨fun e i _=>(h i).mp (congrFun e i),
      fun e=>funext fun i=>(h i).mpr (e i trivial)⟩
  trim_ex ha hb :=
    ⟨Obj.Hom.piMap fun i=>(A i).trim ha hb,
     fun x=>funext fun i=>(A i).trim_see ha hb ⟨_,x.property i trivial⟩⟩
  slide_ex s a b :=
    ⟨fun z i=>(A i).slide s a b (z i),
     Motion.Semi.pi (fun i=>((A i).semi_slide s a b).pre (Obj.eval _ i).isHom),
     fun x=>funext fun i=>(A i).slide_see s ⟨_,x.property i trivial⟩⟩
def eval (A:ι→Tower M) (i:ι):(OAI.NumberTheory.RFS.Tower.Hom (pi A) (A i)) :=
  ⟨⟨⟨fun x=>x i,rfl⟩,fun _ _=>rfl⟩,fun _ _=>rfl,Safe.aligned fun _ _ =>
    ⟨Obj.eval _ i,fun x=>⟨x.property i trivial,rfl⟩⟩⟩
variable {A:ι→Tower M}
@[simp] theorem eval_apply (i:ι) (x:pi A):eval A i x=x i:=rfl
@[simp] theorem roll_pi (s) (x:pi A) (i) :
    (pi A).roll s x i=(A i).roll s (x i):=rfl
def Hom.pi (f:∀ i,(OAI.NumberTheory.RFS.Tower.Hom T (A i))):(OAI.NumberTheory.RFS.Tower.Hom T (Tower.pi A)) where
  toAdd:=⟨⟨fun x i=>f i x,funext fun i=>map_zero (f i)⟩,
    fun x y=>funext fun i=>map_add (f i) x y⟩
  rolls s x:=funext fun i=>(f i).rolls s x
  safe:=fun a=>by
    filter_upwards [eventually_all.mpr fun i=>(f i).safe a] with c hc d
    filter_upwards [eventually_all.mpr fun i=>hc i d] with b hb
    choose g hg using hb
    refine ⟨Obj.Hom.pi g,fun x => ?_⟩
    choose k hk using fun i=>hg i x
    exact ⟨fun i _=>k i,funext hk⟩
@[simp] theorem Hom.pi_apply (f:∀ i,(OAI.NumberTheory.RFS.Tower.Hom T (A i))) (x:T) (i:ι) :
    Hom.pi f x i=f i x:=rfl
def Hom.piMap {B:ι→Tower M} (f:∀ i,(OAI.NumberTheory.RFS.Tower.Hom (A i) (B i))) :
    (OAI.NumberTheory.RFS.Tower.Hom (Tower.pi A) (Tower.pi B)) :=
  Hom.pi fun i=>(f i).comp (eval A i)
@[simp] theorem Hom.piMap_apply {B:ι→Tower M} (f:∀ i,(OAI.NumberTheory.RFS.Tower.Hom (A i) (B i)))
    (x:Tower.pi A) (i:ι):Hom.piMap f x i=f i (x i):=rfl
section
variable [DecidableEq ι]
def single (A:ι→Tower M) (i:ι):(OAI.NumberTheory.RFS.Tower.Hom (A i) (pi A)) :=
  Hom.pi (Pi.single (M:=fun j=>(OAI.NumberTheory.RFS.Tower.Hom (A i) (A j))) i (A i).id)
@[simp] theorem single_apply_same (i:ι) (x:A i) :
    single A i x i=x:=by simp [single]
@[simp] theorem single_apply_of_ne {i j:ι} (h:j≠i) (x:A i) :
    single A i x j=0:=by simp [single,h]
end
lemma Adm.pi {P:∀ i,A i→Prop} (h:∀ i,(A i).Adm (P i)) :
    (Tower.pi A).Adm (fun x=>∀ i,P i (x i)):=by
  intro a b
  refine ⟨Cut.pi fun i=>(h i).trace a b,fun z => ?_⟩
  rw [Cut.mem_pi]
  simp only [mem_trace]
  constructor
  · intro hz
    choose x hx e using hz
    exact ⟨⟨fun i=>x i,fun i _=>(x i).property⟩,hx,funext e⟩
  · rintro ⟨x,hx,rfl⟩ i
    exact ⟨⟨_,x.property i trivial⟩,hx i,rfl⟩
def Lat.pi (U:∀ i,(A i).Lat):(Tower.pi A).Lat where
  sg:=AddSubgroup.pi Set.univ fun i=>(U i).sg
  adm:=(Adm.pi fun i=>(U i).adm).congr fun _ =>
    ⟨fun h i _=>h i,fun h i=>h i trivial⟩
  rolls s:=fun _ h i hi=>(U i).rolls s (h i hi)
  lower:=let ⟨a,h⟩:=(eventually_all.mpr fun i=>(U i).lower_ev).exists;
           ⟨a,fun _ k i hi=>h i (k i hi)⟩
  upper:=let ⟨a,h⟩:=(eventually_all.mpr fun i=>(U i).upper_ev).exists;
           ⟨a,fun _ k i hi=>h i (k i hi)⟩
@[simp] theorem Lat.mem_pi {U:∀ i,(A i).Lat} {x} :
    x∈Lat.pi U ↔ ∀ i,x i∈U i :=
  ⟨fun h i=>h i trivial,fun h i _=>h i⟩
def Sub.pi (U:∀ i,(A i).Sub):(Tower.pi A).Sub where
  sg:=AddSubgroup.pi Set.univ fun i=>(U i).sg
  adm:=(Adm.pi fun i=>(U i).adm).congr fun _ =>
    ⟨fun h i _=>h i,fun h i=>h i trivial⟩
  rolls s:=fun _ h i hi=>(U i).rolls s (h i hi)
  closed x h:=fun i hi=>(U i).closed (x i) fun a =>
    let ⟨y,hy,e⟩:=h a
    ⟨y i,hy i hi,e i hi⟩
@[simp] theorem Sub.mem_pi {U:∀ i,(A i).Sub} {x} :
    x∈Sub.pi U ↔ ∀ i,x i∈U i :=
  ⟨fun h i=>h i trivial,fun h i _=>h i⟩
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
namespace Sub
variable (U:T.Sub) {a b c d:ℝ}
def piece (a b:ℝ):(T.bar a b).Cut:=U.adm.trace a b
lemma mem_piece {U:T.Sub} {z:T.bar a b} :
    z∈U.piece a b ↔ ∃ x:T.suf a,x.val∈U∧T.see a b x=z := .rfl
lemma trim_map_piece (ha:c≤a) (hb:d≤b) :
    (T.trim ha hb).map (U.piece a b)≤U.piece c d:=by
  rw [Obj.Hom.map_le]
  rintro _ ⟨x,hx,rfl⟩
  rw [trim_see]
  exact ⟨_,hx,rfl⟩
lemma slide_mem_piece (s) {z} (hz:z∈U.piece a b) :
    T.slide s a b z∈U.piece (a+s) (b+s):=by
  obtain ⟨x,hx,rfl⟩:=hz
  rw [slide_see]
  exact ⟨_,U.rolls s hx,rfl⟩
def narrow (a:ℝ):=(T.suf a).comap U.sg.subtype
def brief (a:ℝ):U.narrow a →+ T.suf a :=
  ⟨⟨fun x=>⟨x.val.val,x.property⟩,rfl⟩,fun _ _=>rfl⟩
def briefSee (a b):U.narrow a →+ (U.piece a b).sub :=
  ((T.see a b).comp (U.brief a)).codRestrict (U.piece a b).sg
    (fun x=>⟨_,x.val.property,rfl⟩)
abbrev sub:Tower M where
  α:=U.sg
  suf:=U.narrow
  run s:=((T.run s).comp U.sg.subtype).codRestrict U.sg
    (fun x=>U.rolls s x.property)
  anti _ _ h _ hx:=T.anti h hx
  cover x:=T.cover x.val
  sep x h:=Subtype.ext (T.sep x.val h)
  complete x h:=by
    obtain ⟨y,hy⟩:=T.complete (fun n=>(x n).val) h
    refine ⟨⟨y,U.closed y ?_⟩,hy⟩
    intro a
    obtain ⟨n,hn⟩:=exists_nat_gt a
    exact ⟨_,(x n).property,T.anti hn.le (hy n)⟩
  run_zero x:=Subtype.ext (T.run_zero x.val)
  run_add s t x:=Subtype.ext (T.run_add s t x.val)
  run_mem s:=fun h=>T.run_mem s h
  bar a b:=(U.piece a b).sub
  see:=U.briefSee
  surj a b:=by
    intro z
    obtain ⟨x,hx,e⟩:=mem_piece.mp z.property
    exact ⟨⟨⟨x,hx⟩,x.property⟩,Subtype.ext e⟩
  see_eq_zero x:=by
    rw [Subtype.ext_iff]
    exact T.see_eq_zero (U.brief _ x)
  trim_ex ha hb :=
    ⟨(T.trim ha hb).subMap _ _ (U.trim_map_piece ha hb),
      fun x=>Subtype.ext (T.trim_see ha hb (U.brief _ x))⟩
  slide_ex s a b :=
    ⟨fun z=>⟨_,U.slide_mem_piece s z.property⟩,
      Motion.of_inj (U.piece _ _).incl (U.piece _ _).incl_injective
        ((T.semi_slide s a b).pre (U.piece _ _).incl.isHom),
      fun x=>Subtype.ext (T.slide_see s (U.brief a x))⟩
def incl:(OAI.NumberTheory.RFS.Tower.Hom U.sub T) :=
  ⟨U.sg.subtype,fun _ _=>rfl,
   Safe.aligned fun _ _=>⟨(U.piece _ _).incl,fun x=>⟨x.property,rfl⟩⟩⟩
def rank:ℝ:=U.sub.rank
lemma adm_sub {P:T→Prop} (h:T.Adm (fun x=>x∈U∧P x)) :
    U.sub.Adm (fun x=>P (U.incl x)):=by
  intro a b
  refine ⟨(U.piece a b).incl.comap (h.trace a b),fun z => ?_⟩
  rw [Obj.Hom.mem_comap,Adm.mem_trace]
  exact ⟨fun ⟨x,⟨hx,k⟩,e⟩=>⟨⟨⟨x,hx⟩,x.property⟩,k,Subtype.ext e⟩,
    fun ⟨x,hx,e⟩=>⟨U.brief a x,⟨x.val.property,hx⟩,
      congrArg (U.piece a b).incl e⟩⟩
def subLat (L:T.Lat):U.sub.Lat where
  sg:=L.sg.comap U.incl.toAdd
  adm:=U.adm_sub (P:=(· ∈ L)) (U.adm.inter L.adm L.lower.choose_spec)
  lower:=let ⟨a,h⟩:=L.lower;⟨a,fun _ hx=>h hx⟩
  upper:=let ⟨a,h⟩:=L.upper;⟨a,fun _ hx=>h hx⟩
  rolls h _ k:=L.rolls h k
@[simp] theorem mem_subLat {L} {x}:x∈U.subLat L↔U.incl x∈L := .rfl
def subSub (V:T.Sub) (h:V≤U):U.sub.Sub where
  sg:=V.sg.comap U.incl.toAdd
  adm:=U.adm_sub (P:=(· ∈ V)) (V.adm.congr fun _=>⟨fun k=>⟨h k,k⟩,And.right⟩)
  rolls s:=fun _ hx=>V.rolls s hx
  closed x k:=V.closed (U.incl x) fun a =>
    let ⟨y,hy,e⟩:=k a;⟨U.incl y,hy,e⟩
@[simp] theorem mem_subSub {V h} {x} :
    x∈U.subSub V h↔U.incl x∈V := .rfl
end OAI.NumberTheory.RFS.Tower.Sub
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
namespace Lat
structure Pane (L K:T.Lat) where
  obj:H.Obj
  q:L.sg →+ obj
  surj:Function.Surjective q
  ker (x):q x=0↔x.val∈K
  reads:T.Reads obj (fun x z=>∃ h,q ⟨x,h⟩=z)
lemma pane_exists (L K:T.Lat):Nonempty (L.Pane K):=by
  obtain ⟨a,ha⟩:=L.upper
  obtain ⟨b,hb⟩:=K.lower
  let D:=K.adm.trace a b
  let g:=D.proj
  let r:L.sg →+ D.quot :=
    g.toAdd.comp ((T.see a b).comp (AddSubgroup.inclusion ha))
  have hr:T.Reads D.quot (fun x z=>∃ h,r ⟨x,h⟩=z) :=
    ((L.adm.reads L.lower.choose_spec).and ((Reads.see a b).post g)).congr fun x z =>
      ⟨by rintro ⟨h,_,⟨_,rfl⟩,e⟩;exact ⟨h,e⟩,
       fun ⟨h,e⟩=>⟨h,_,⟨ha h,rfl⟩,e⟩⟩
  have k:D.quot.IsCut (fun z=>∃ x,r x=z) :=
    (Adm.top.project hr a).congr fun _ =>
      ⟨fun ⟨_,_,_,e⟩=>⟨_,e⟩,
       fun ⟨x,e⟩=>⟨⟨_,ha x.property⟩,trivial,x.property,e⟩⟩
  let U:=k.cut
  let q:=r.codRestrict U.sg fun x=>⟨x,rfl⟩
  refine ⟨U.sub,q, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x,e⟩:=z.property
    exact ⟨x,Subtype.ext e⟩
  · intro x
    change (q x:U.sub)=0↔_
    rw [← U.incl_injective.eq_iff,map_zero]
    change D.proj (T.see a b ⟨_,ha x.property⟩)=0↔_
    rw [Cut.proj_eq_zero]
    constructor
    · rintro ⟨y,hy,e⟩
      have ht:(x:T) - (y:T)∈K:=hb ((T.see_eq_see ..).mp e.symm)
      simpa using K.add_mem ht hy
    · exact fun hx=>⟨_,hx,rfl⟩
  · exact (hr.arg U.incl).congr fun x z =>
      exists_congr fun _=>⟨fun h=>U.incl_injective h,fun h=>congrArg U.incl h⟩
def pane (L K:T.Lat):L.Pane K:=Classical.choice (pane_exists L K)
def window (L K:T.Lat):H.Obj:=(L.pane K).obj
def cls (L K:T.Lat):L.sg →+ L.window K:=(L.pane K).q
lemma cls_surj (L K:T.Lat):Function.Surjective (L.cls K):=(L.pane K).surj
@[simp] theorem cls_eq_zero (L K:T.Lat) (x):L.cls K x=0↔x.val∈K :=
  (L.pane K).ker x
lemma cls_eq_cls (L K:T.Lat) (x y) :
    L.cls K x=L.cls K y↔x.val - y.val∈K:=by
  rw [← sub_eq_zero, ← map_sub,cls_eq_zero];rfl
lemma reads_cls (L K:T.Lat) :
    T.Reads (L.window K) (fun x y=>∃ h,L.cls K ⟨x,h⟩=y) :=
  (L.pane K).reads
end Lat
lemma Adm.isCut {P} (h:T.Adm P) (L K:T.Lat) :
    (L.window K).IsCut (fun z=>∃ x:L.sg,P x∧L.cls K x=z):=by
  obtain ⟨a,ha⟩:=L.upper
  exact (h.project (L.reads_cls K) a).congr fun _ =>
    ⟨fun ⟨_,hx,_,e⟩=>⟨_,hx,e⟩,
     fun ⟨x,hx,e⟩=>⟨⟨_,ha x.property⟩,hx,x.property,e⟩⟩
def Sub.cut (U:T.Sub) (L K:T.Lat):(L.window K).Cut :=
  (U.adm.isCut L K).cut
lemma Sub.mem_cut {U:T.Sub} {L K:T.Lat} {z} :
    z∈U.cut L K ↔ ∃ x:L.sg,x.val∈U∧L.cls K x=z := .rfl
def Lat.cut (U L K:T.Lat):(L.window K).Cut :=
  (U.adm.isCut L K).cut
lemma Lat.mem_cut {U L K:T.Lat} {z} :
    z∈U.cut L K ↔ ∃ x:L.sg,x.val∈U∧L.cls K x=z := .rfl
lemma Lat.Pane.map_ex {L K:T.Lat} {N D:S.Lat}
    (P:L.Pane K) (Q:N.Pane D)
    (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (h:f.Sends L N) (k:f.Sends K D) :
    ∃ g:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj), ∀ x,g (P.q x)=Q.q ⟨_,h x.property⟩:=by
  obtain ⟨a,ha⟩:=L.upper
  choose r hr using P.surj
  let g (z:P.obj):=Q.q ⟨_,h (r z).property⟩
  have e (x:L.sg):g (P.q x)=Q.q ⟨_,h x.property⟩:=by
    let y:=r (P.q x)
    have he:P.q y=P.q x:=hr _
    change Q.q ⟨_,h y.property⟩=_
    rw [← sub_eq_zero, ← map_sub,P.ker] at he
    rw [← sub_eq_zero, ← map_sub,Q.ker]
    change f _ - f _∈D
    rw [← map_sub]
    exact k he
  refine ⟨⟨g,?_⟩,e⟩
  refine (Adm.top.project ((P.reads.arg (Obj.fst P.obj Q.obj)).and
      ((Q.reads.pre f.safe).arg (Obj.snd ..))) a).congr ?_
  rintro ⟨z,w⟩
  constructor
  · rintro ⟨x,_,⟨hx,hx'⟩,_,k'⟩
    exact (congrArg g hx'.symm).trans ((e _).trans k')
  · intro hz
    exact ⟨⟨_,ha (r z).property⟩,trivial,⟨_,hr z⟩,_,hz⟩
def Hom.win {L K:T.Lat} {N D:S.Lat}
    (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (h:f.Sends L N) (k:f.Sends K D):(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) (N.window D)) :=
  ((L.pane K).map_ex (N.pane D) f h k).choose
@[simp] theorem Hom.win_cls {L K:T.Lat} {N D:S.Lat}
    (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (h:f.Sends L N) (k:f.Sends K D) (x) :
    f.win h k (L.cls K x)=N.cls D ⟨_,h x.property⟩ :=
  ((L.pane K).map_ex (N.pane D) f h k).choose_spec x
def Lat.idx (L K:T.Lat):ℝ:=((L.window K).vol - (K.window L).vol)/M.unit
instance:Len T.Lat:=⟨fun L=>L.idx 0⟩
def Sub.idx (U:T.Sub) (L K:T.Lat):ℝ :=
  (len (U.cut L K) - len (U.cut K L))/M.unit
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
namespace Forest
variable (F:Forest s C)
variable {X Y Z:ObFam C}
def source (x:F.D.Obj):ObFam C:=(F.present.tag x).index.val
lemma fits_source (x:F.D.Obj):s.Fits (F.source x):=(F.present.tag x).index.property
def chart (x:F.D.Obj):F.Point (F.source x) ≃+ x:=(F.present.tag x).e
def Seed (t:ℝ) (x y:F.D.Obj) (m:x→y):Prop :=
  ∃ (f:Maps (F.source x) (F.source y)) (hf:F.Semi t f),
    ∀ a,m (F.chart x a)=F.chart y (F.act t f hf a)
lemma seed_zero {x y} {m} (h:F.Seed 0 x y m):IsHom x y m:=by
  obtain ⟨f,hf,h⟩:=h
  let g:(F.source x).Arrow (F.source y) :=
    fun i=>⟨_,(F.M i).zero.mp (hf i)⟩
  let ix:(OAI.NumberTheory.RFS.Stage.Obj.Iso (F.obj (F.fits_source x)) x):=F.present.iso x
  let iy:(OAI.NumberTheory.RFS.Stage.Obj.Iso (F.obj (F.fits_source y)) y):=F.present.iso y
  let j:=iy.hom.comp (F.transMap (F.fits_source x) (F.fits_source y) g)
  have e:(fun a=>m (ix.hom a))=j:=funext h
  exact IsHom.of_comp_surjective ix.hom ix.surjective (e.symm ▸ j.isHom)
lemma seed_wire {x y:F.D.Obj} {m} (h:m∈F.D.wire x.mark y.mark) :
    F.Seed 0 x y m:=by
  change ∃ f:(F.source x).Arrow (F.source y),
    F.map f=(F.present.tag x).unwrap (F.present.tag y) m at h
  obtain ⟨f,h⟩:=h
  refine ⟨_,F.semi_arrow f,fun a => ?_⟩
  have e:F.map f a=(F.chart y).symm (m (F.chart x a)) :=
    DFunLike.congr_fun h a
  exact ((F.chart y).eq_symm_apply.mp e).symm
lemma seed_comp {x y z:F.D.Obj} {t u m n}
    (h:F.Seed t x y m) (k:F.Seed u y z n) :
    F.Seed (t+u) x z (fun a=>n (m a)):=by
  obtain ⟨f,hf,h⟩:=h
  obtain ⟨g,hg,k⟩:=k
  refine ⟨fun i a=>g i (f i a),fun i=>(F.M i).comp (hf i) (hg i),fun a => ?_⟩
  dsimp only
  rw [h,k, ← F.act_comp t u f hf g hg]
  rfl
def moved (t:ℝ) (X:ObFam C):ObFam C :=
  fun i=>(F.M i).twist t (X i)
lemma fits_moved (t) (h:s.Fits X):s.Fits (F.moved t X) :=
  h.congr fun i=>((F.M i).tw_wt t (X i)).symm
def up (t) (X:ObFam C):F.Point X →+ F.Point (F.moved t X) :=
  F.act t (fun _ a=>a) (fun i=>(F.M i).push t (X i))
def down (t) (X:ObFam C):F.Point (F.moved t X) →+ F.Point X :=
  F.act (-t) (fun _ a=>a) (fun i=>(F.M i).pull t (X i))
lemma down_up (t) (a:F.Point X):F.down t X (F.up t X a)=a:=by
  have e:(F.down t X).comp (F.up t X)=AddMonoidHom.id _:=by
    erw [down,up,act_comp, ← F.map_id X,map]
    exact F.act_congr (add_neg_cancel _) rfl
  exact DFunLike.congr_fun e a
lemma up_down (t) (a:F.Point (F.moved t X)):F.up t X (F.down t X a)=a:=by
  have e:(F.up t X).comp (F.down t X)=AddMonoidHom.id _:=by
    erw [down,up,act_comp, ← F.map_id (F.moved t X),map]
    exact F.act_congr (neg_add_cancel _) rfl
  exact DFunLike.congr_fun e a
def descend (t) (X:ObFam C):F.Point (F.moved t X) ≃+ F.Point X where
  __:=F.down t X
  invFun:=F.up t X
  left_inv:=F.up_down t
  right_inv:=F.down_up t
def twistMark (t:ℝ) (x:F.D.Obj):F.D.Mark x :=
  ⟨⟨_,F.fits_moved t (F.fits_source x)⟩,(F.descend t (F.source x)).trans (F.chart x)⟩
lemma adm_twistMark (t:ℝ) (x:F.D.Obj) (U) :
    F.D.adm (F.twistMark t x) U↔F.D.adm x.mark U:=by
  let A:=F.source x
  let B:=F.moved t A
  let c:=F.chart x
  let d:=(F.descend t A).trans c
  change (∃ V:B.Cuts,F.cut V=U.comap d) ↔ ∃ V:A.Cuts,F.cut V=U.comap c
  constructor
  · rintro ⟨V,hV⟩
    let W:A.Cuts:=fun i=>⟨(V i).sg,((F.M i).tw_adm t (A i) _).mp (V i).adm⟩
    refine ⟨W, ?_⟩
    ext a
    have e:F.up t A a∈F.cut V↔a∈F.cut W :=
      F.mem_cut_act (X:=A) (Y:=B) (U:=W) (V:=V) t (fun _ a=>a)
        (fun i=>(F.M i).push t (A i)) (fun _ _=>Iff.rfl) a
    rw [← e,hV]
    change c (F.down t A (F.up t A a))∈U↔c a∈U
    rw [down_up]
  · rintro ⟨V,hV⟩
    let W:B.Cuts:=fun i=>twistCut (F.M i) t (V i)
    refine ⟨W, ?_⟩
    ext a
    have e:F.down t A a∈F.cut V↔a∈F.cut W :=
      F.mem_cut_act (X:=B) (Y:=A) (U:=W) (V:=V) (-t) (fun _ a=>a)
        (fun i=>(F.M i).pull t (A i)) (fun _ _=>Iff.rfl) a
    rw [← e,hV];rfl
lemma vol_twistMark (t:ℝ) (x:F.D.Obj) :
    F.D.wt (F.twistMark t x) ⊤ = x.vol:=by
  let A:=F.source x
  let B:=F.moved t A
  have h:s.Fits A:=F.fits_source x
  have k:s.Fits B:=F.fits_moved t h
  change F.wt (X:=B) ⊤ = F.wt (X:=A) ⊤
  rw [← F.cut_top A, ← F.cut_top B,F.wt_cut h,F.wt_cut k]
  exact congrArg s.score (funext fun i=>(F.M i).tw_wt t (A i))
def seed:F.D.MotionSeed where
  Seed:=F.Seed
  zero:=F.seed_zero
  wire:=F.seed_wire
  comp:=F.seed_comp
  tw:=F.twistMark
  push t x:=⟨fun _ a=>a,fun i=>(F.M i).push t (F.source x i),
    fun a=>congrArg (F.chart x) (F.down_up t a).symm⟩
  pull t x:=⟨fun _ a=>a,fun i=>(F.M i).pull t (F.source x i),fun _=>rfl⟩
  adm:=F.adm_twistMark
  vol:=F.vol_twistMark
abbrev motion (u:ℝ) (hu:0<u):=F.seed.motion u hu
variable {x y z:F.D.Obj}
lemma act_semi (u hu) (h:s.Fits X) (k:s.Fits Y) (t) (f:Maps X Y) (hf:F.Semi t f) :
    (F.motion u hu).Semi t (F.obj h) (F.obj k) (F.act t f hf) :=
  F.seed.semi u hu ⟨f,hf,fun _=>rfl⟩
def pre (l:F.portal.Link X x):x →+ F.Point X:=l.iso.symm.hom.toAdd
def post (l:F.portal.Link X x):F.Point X →+ x:=l.iso.hom.toAdd
lemma pre_post (l:F.portal.Link X x) (a):F.pre l (F.post l a)=a :=
  l.iso.symm_apply_apply a
def mapSemi (l:F.portal.Link X x) (m:F.portal.Link Y y) (t)
    (f:Maps X Y) (hf:F.Semi t f):x →+ y :=
  (F.post m).comp ((F.act t f hf).comp (F.pre l))
def swing (u hu):F.portal.Swing F.M (F.motion u hu) where
  mapSemi:=F.mapSemi
  semi l m t f hf:=by
    have h:=F.act_semi u hu l.bound m.bound t f hf
    exact without_expected_type (h.pre l.iso.symm.hom.isHom).post m.iso.hom.isHom
  mapSemi_zero _ _ _:=rfl
  mapSemi_comp l m n t t' f hf g hg:=by
    ext a
    simp only [mapSemi,AddMonoidHom.comp_apply,pre_post]
    rw [← F.act_comp t t' f hf g hg]
    rfl
end Forest
end OAI.NumberTheory.RFS.StagePortal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
lemma descend_add {A B C:Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f:A →+ B) (hf:Function.Surjective f) (g:A →+ C)
    (k:∀ x,f x=0 → g x=0) :
    ∃ u:B →+ C, ∀ x,u (f x)=g x:=by
  choose r hr using hf
  have h:f.ker≤g.ker:=fun {x}=>k x
  exact ⟨f.liftOfRightInverse r hr ⟨g,h⟩,fun x=>DFunLike.congr_fun (f.liftOfRightInverse_comp r hr ⟨g,h⟩) x⟩
namespace Sub
variable (U:T.Sub) {a b c d:ℝ}
def q:T →+ T ⧸ U.sg:=QuotientAddGroup.mk' _
lemma qsurj:Function.Surjective U.q:=QuotientAddGroup.mk'_surjective _
lemma qeq0 (x):U.q x=0↔x∈U:=QuotientAddGroup.eq_zero_iff _
lemma qeq (x y):U.q x=U.q y↔x-y∈U:=by rw [← sub_eq_zero, ← map_sub,qeq0]
def qSuf (a):=(T.suf a).map U.q
lemma q_mem {x} (h:x∈T.suf a):U.q x∈U.qSuf a :=
  AddSubgroup.mem_map.mpr ⟨x,h,rfl⟩
def qmap (a):T.suf a →+ U.qSuf a :=
  (U.q.comp (T.suf a).subtype).codRestrict _ (fun x=>U.q_mem x.property)
lemma qmap_surj:Function.Surjective (U.qmap a):=by
  intro y
  obtain ⟨x,hx,e⟩:=AddSubgroup.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩
lemma qsee_ex (a b) :
    ∃ g:U.qSuf a →+ (U.piece a b).quot,
      ∀ x,g (U.qmap a x)=(U.piece a b).proj (T.see a b x) :=
  descend_add _ U.qmap_surj ((U.piece a b).proj.toAdd.comp (T.see a b)) fun x hx =>
    ((U.piece a b).proj_eq_zero _).mpr
      ⟨x,(U.qeq0 _).mp (congrArg Subtype.val hx),rfl⟩
def qsee (a b):=(U.qsee_ex a b).choose
lemma qsee_qmap (x) :
    U.qsee a b (U.qmap a x)=(U.piece a b).proj (T.see a b x) :=
  (U.qsee_ex a b).choose_spec x
lemma qsee_zero (x):U.qsee a b x=0↔x.val∈U.qSuf b:=by
  obtain ⟨x,rfl⟩:=U.qmap_surj x
  rw [qsee_qmap,Cut.proj_eq_zero]
  change _↔U.q x∈U.qSuf b
  constructor
  · rintro ⟨y,hy,e⟩
    refine AddSubgroup.mem_map.mpr ⟨_,(T.see_eq_see ..).mp e.symm, ?_⟩
    rw [map_sub,(U.qeq0 _).mpr hy,sub_zero]
  · intro h
    rcases le_total b a with he|he
    · rw [(T.see_eq_zero x).mpr (T.anti he x.property)];exact Cut.zero_mem _
    · obtain ⟨y,hy,e⟩:=AddSubgroup.mem_map.mp h
      let z:T.suf a:=⟨y,T.anti he hy⟩
      refine ⟨x-z,(U.qeq ..).mp e.symm, ?_⟩
      rw [map_sub,(T.see_eq_zero z).mpr hy,sub_zero]
lemma qsep (z) (h:∀ a,z∈U.qSuf a):z=0:=by
  obtain ⟨x,rfl⟩:=U.qsurj z
  rw [qeq0]
  apply U.closed
  intro a
  obtain ⟨y,hy,e⟩:=AddSubgroup.mem_map.mp (h a)
  exact ⟨_,(U.qeq ..).mp e.symm,by simpa using hy⟩
lemma qcomplete (z:ℕ→T ⧸ U.sg) (h:∀ n:ℕ,z (n+1) - z n∈U.qSuf n) :
    ∃ y, ∀ n:ℕ,y - z n∈U.qSuf n:=by
  choose w hw e using fun n=>AddSubgroup.mem_map.mp (h n)
  obtain ⟨x,hx⟩:=U.qsurj (z 0)
  let t:ℕ→T:=Nat.rec x (fun n a=>w n+a)
  have step n:t (n+1)=w n+t n:=rfl
  have qt n:U.q (t n)=z n:=by
    induction n with
    | zero=>exact hx
    | succ n ih=>rw [step,map_add,e,ih,sub_add_cancel]
  obtain ⟨y,hy⟩:=T.complete t (fun n=>by simpa [step] using hw n)
  exact ⟨U.q y,fun n=>by simpa only [map_sub,qt] using U.q_mem (hy n)⟩
def qrun (s:ℝ):T ⧸ U.sg →+ T ⧸ U.sg :=
  QuotientAddGroup.map _ _ (T.run s) (fun _ h=>U.rolls s h)
lemma qrun_q (s) (x):U.qrun s (U.q x)=U.q (T.roll s x):=rfl
lemma qslide (s a b) :
    ∃ f,M.Semi s (U.piece a b).quot (U.piece (a+s) (b+s)).quot f ∧
      ∀ x,f ((U.piece a b).proj x) =
        (U.piece (a+s) (b+s)).proj (T.slide s a b x):=by
  let g:(OAI.NumberTheory.RFS.Stage.Obj.Hom (M.twist s (T.bar a b)) (T.bar (a+s) (b+s))) :=
    ⟨_,Motion.as_src.mp (T.semi_slide s a b)⟩
  let k:T.bar a b →+ _:=(U.piece _ _).proj.toAdd.comp g.toAdd
  obtain ⟨f,h⟩:=descend_add (U.piece a b).proj.toAdd (U.piece a b).proj_surjective k
    (fun x hx=>((U.piece _ _).proj_eq_zero _).mpr
      (U.slide_mem_piece s (((U.piece _ _).proj_eq_zero _).mp hx)))
  refine ⟨f,Motion.of_surj (U.piece _ _).proj (U.piece _ _).proj_surjective ?_,h⟩
  have e:(fun x=>f ((U.piece a b).proj x)) =
      (fun x=>(U.piece (a+s) (b+s)).proj (T.slide s a b x)):=funext h
  rw [e]
  exact (T.semi_slide s a b).post (U.piece _ _).proj.isHom
abbrev quot:Tower M where
  α:=T ⧸ U.sg
  suf:=U.qSuf
  run:=U.qrun
  anti _ _ h:=AddSubgroup.map_mono (T.anti h)
  cover z:=by
    obtain ⟨x,rfl⟩:=U.qsurj z
    obtain ⟨a,h⟩:=T.cover x
    exact ⟨a,U.q_mem h⟩
  sep:=U.qsep
  complete:=U.qcomplete
  run_zero z:=by obtain ⟨x,rfl⟩:=U.qsurj z;rw [qrun_q,roll_zero]
  run_add s t z:=by
    obtain ⟨x,rfl⟩:=U.qsurj z
    rw [qrun_q,qrun_q,qrun_q,roll_roll]
  run_mem s:=by
    intro x a h
    obtain ⟨_,k,rfl⟩:=AddSubgroup.mem_map.mp h
    rw [qrun_q]
    exact U.q_mem (T.roll_mem _ k)
  bar a b:=(U.piece a b).quot
  see:=U.qsee
  surj a b:=by
    intro z
    obtain ⟨y,rfl⟩:=(U.piece a b).proj_surjective z
    obtain ⟨x,rfl⟩:=T.surj _ _ y
    exact ⟨_,U.qsee_qmap x⟩
  see_eq_zero:=U.qsee_zero
  trim_ex ha hb:=by
    refine ⟨(T.trim ha hb).quotMap _ _ (U.trim_map_piece ha hb),fun z => ?_⟩
    obtain ⟨x,rfl⟩:=U.qmap_surj z
    rw [qsee_qmap,Obj.Hom.quotMap_proj,trim_see,← qsee_qmap]
    rfl
  slide_ex s a b:=by
    obtain ⟨f,h,e⟩:=U.qslide s a b
    refine ⟨f,h,fun z => ?_⟩
    obtain ⟨x,rfl⟩:=U.qmap_surj z
    rw [qsee_qmap,e,slide_see,← qsee_qmap]
    rfl
def proj:(OAI.NumberTheory.RFS.Tower.Hom T U.quot) :=
  ⟨U.q,fun _ _=>rfl,Safe.aligned fun _ _ =>
    ⟨(U.piece _ _).proj,fun x=>⟨U.q_mem x.property,(U.qsee_qmap x).symm⟩⟩⟩
lemma proj_surjective:Function.Surjective U.proj:=U.qsurj
@[simp] theorem proj_eq_zero (x):U.proj x=0↔x∈U:=U.qeq0 x
lemma mem_quot_suf {z}:z∈U.quot.suf a ↔ ∃ x∈T.suf a,U.proj x=z := .rfl
lemma rolls_proj {G:AddSubgroup T} {s}
    (h:∀ ⦃x⦄, x∈G→T.roll s x∈G) :
    ∀ ⦃z⦄, z∈G.map U.proj.toAdd→U.quot.roll s z∈G.map U.proj.toAdd:=by
  rintro _ ⟨_,hx,rfl⟩
  exact ⟨_,h hx,rfl⟩
def quotLat (L:T.Lat):U.quot.Lat where
  sg:=L.sg.map U.proj.toAdd
  adm:=L.adm.image _ (fun _ h=>L.upper.choose_spec h) U.proj.safe
  lower:=let ⟨a,h⟩:=L.lower;⟨a,AddSubgroup.map_mono h⟩
  upper:=let ⟨a,h⟩:=L.upper;⟨a,AddSubgroup.map_mono h⟩
  rolls h:=U.rolls_proj (L.rolls h)
lemma mem_quotLat {L} {z} :
    z∈U.quotLat L ↔ ∃ x∈L,U.proj x=z := .rfl
lemma proj_mem_image {V:T.Sub} (h:U≤V) (x) :
    U.proj x∈V.sg.map U.proj.toAdd↔x∈V:=by
  constructor
  · rintro ⟨y,hy,e⟩
    simpa using V.add_mem (h ((U.qeq x y).mp e.symm)) hy
  · exact fun hx=>⟨_,hx,rfl⟩
def quotSub (V:T.Sub) (h:U≤V):U.quot.Sub where
  sg:=V.sg.map U.proj.toAdd
  rolls s:=U.rolls_proj (V.rolls s)
  adm:=by
    intro a b
    refine ⟨(U.piece a b).proj.map (V.piece a b),fun z => ?_⟩
    rw [Obj.Hom.mem_map]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨U.qmap a x,⟨_,hx,rfl⟩,U.qsee_qmap x⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,rfl⟩:=U.qmap_surj y
      exact ⟨_,⟨x,(U.proj_mem_image h _).mp hy,rfl⟩,(U.qsee_qmap x).symm⟩
  closed z k:=by
    obtain ⟨x,rfl⟩:=U.proj_surjective z
    rw [proj_mem_image _ h]
    apply V.closed
    intro a
    obtain ⟨y,hy,k⟩:=k a
    obtain ⟨w,hw,e⟩:=U.mem_quot_suf.mp k
    exact ⟨x-w,(U.proj_mem_image h _).mp (by simpa [map_sub,e] using hy),by simpa using hw⟩
@[simp] theorem proj_mem_quotSub {V h} {x} :
    U.proj x∈U.quotSub V h↔x∈V:=U.proj_mem_image h x
end OAI.NumberTheory.RFS.Tower.Sub
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
lemma Reads.roll {X:H.Obj} {P} (h:T.Reads X P) (s) :
    T.Reads (M.twist (-s) X) (fun x z=>P (T.roll s x) z):=by
  apply Reads.cofinal
  intro a
  obtain ⟨d,hd⟩:=(h (a+s)).exists
  obtain ⟨b,rfl⟩:∃ b,b+s=d:=⟨_,sub_add_cancel d s⟩
  obtain ⟨U,u⟩:=hd
  let Y:=M.twist (-s) X
  have k:M.Semi s Y X (fun x=>x):=by simpa using! M.pull (-s) X
  have g:=((T.semi_slide s a b).pre (IsHom.fst _ Y)).prod
    (k.pre (IsHom.snd _ _))
  have c:((OAI.NumberTheory.RFS.Stage.Obj.prod (T.bar a b) Y)).IsCut (fun p=>(T.slide s a b p.1,p.2)∈U) :=
    Motion.twist_cut.mp (U.isCut.comp (Motion.as_src.mp g))
  refine ⟨a,le_rfl,b,c.cut,fun x z => ?_⟩
  change (_,z)∈U↔_
  rw [T.slide_see,u]
namespace Lat
lemma Pane.iso_ex {L K:T.Lat} (P:L.Pane K) :
    ∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Iso (L.window K) P.obj), ∀ x,f (L.cls K x)=P.q x:=by
  obtain ⟨f,h⟩:∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) P.obj), ∀ x,f (L.cls K x)=P.q x :=
    (L.pane K).map_ex P T.id (fun _ k=>k) (fun _ k=>k)
  refine ⟨⟨f, ?_, ?_⟩,h⟩
  · intro x y e
    obtain ⟨z,hz⟩:=L.cls_surj K (x-y)
    rw [← sub_eq_zero, ← hz,cls_eq_zero, ← P.ker, ← h,hz,map_sub,e,sub_self]
  · intro z
    obtain ⟨x,rfl⟩:=P.surj z
    exact ⟨_,h x⟩
def Pane.iso {L K:T.Lat} (P:L.Pane K):(OAI.NumberTheory.RFS.Stage.Obj.Iso (L.window K) P.obj) :=
  P.iso_ex.choose
@[simp] theorem Pane.iso_cls {L K:T.Lat} (P:L.Pane K) (x) :
    P.iso (L.cls K x)=P.q x:=P.iso_ex.choose_spec x
def rollPane (L K:T.Lat) (s:ℝ):L.Pane K where
  obj:=M.twist (-s) ((L.down s).window (K.down s))
  q :=
    let r:L.sg →+ (L.down s).sg :=
      ((T.roll s).toAddMonoidHom.comp L.sg.subtype).codRestrict _
        (fun x=>roll_mem_down.mpr x.property)
    ((L.down s).cls (K.down s)).comp r
  surj:=by
    intro z
    obtain ⟨⟨x,hx⟩,e⟩:=(L.down s).cls_surj (K.down s) z
    obtain ⟨y,hy,rfl⟩:=mem_down.mp hx
    exact ⟨⟨y,hy⟩,e⟩
  ker x:=((L.down s).cls_eq_zero (K.down s) _).trans roll_mem_down
  reads:=(((L.down s).reads_cls (K.down s)).roll s).congr fun _ _ =>
    ⟨fun ⟨h,e⟩=>⟨roll_mem_down.mp h,e⟩,fun ⟨h,e⟩=>⟨roll_mem_down.mpr h,e⟩⟩
def rollWin (L K:T.Lat) (s) :
    L.window K ≃+ (L.down s).window (K.down s) :=
  (L.rollPane K s).iso.toEquiv
@[simp] theorem rollWin_cls (L K:T.Lat) (s) (x) :
    L.rollWin K s (L.cls K x) =
      (L.down s).cls (K.down s) ⟨_,roll_mem_down.mpr x.property⟩ :=
  (L.rollPane K s).iso_cls x
lemma semi_rollWin (L K:T.Lat) (s) :
    M.Semi s (L.window K) ((L.down s).window (K.down s)) (L.rollWin K s) :=
  Motion.as_tgt.mpr (L.rollPane K s).iso.hom.isHom
@[simp] theorem vol_window_down (L K:T.Lat) (s) :
    ((L.down s).window (K.down s)).vol=(L.window K).vol :=
  ((L.semi_rollWin K s).vol_eq (L.rollWin K s).bijective).symm
end Lat
def tailPane (T:Tower M) (a b):(T.tail a).Pane (T.tail b) :=
  ⟨T.bar a b,T.see a b,T.surj a b,fun x=>T.see_eq_zero x,Reads.see a b⟩
def tailIso (T:Tower M) (a b):(OAI.NumberTheory.RFS.Stage.Obj.Iso ((T.tail a).window (T.tail b)) (T.bar a b)) :=
  (T.tailPane a b).iso
@[simp] theorem tailIso_cls (a b) (x) :
    T.tailIso a b ((T.tail a).cls (T.tail b) x)=T.see a b x :=
  (T.tailPane a b).iso_cls x
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
namespace OAI.NumberTheory.RFS
structure Packet (u:Param) where
  m:Reg (u.Box×u.Γ)
  b:Reg (Fin u.r)
  disj:Disjoint m.bits b.bits
namespace Packet
variable {u:Param} (p:Packet u)
def tag (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ) (w:TapeBits):u.Γ :=
  OAI.NumberTheory.RFS.tag q e (p.m w).1 (p.m w).2 (p.b w)
def full:Reg ((u.Box×u.Γ)×Fin u.r):=p.m.prod p.b p.disj
abbrev bits:Finset ℕ:=p.full.bits
lemma bits_eq:p.bits=p.m.bits ∪ p.b.bits:=rfl
lemma m_subset:p.m.bits ⊆ p.bits:=Finset.subset_union_left
lemma b_subset:p.b.bits ⊆ p.bits:=Finset.subset_union_right
lemma full_apply (w:TapeBits):p.full w=(p.m w,p.b w):=rfl
lemma tag_dep (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ):DependsOn (p.tag q e) p.bits:=by
  intro x y hxy
  have h:=p.full.dep hxy
  rw [full_apply,full_apply,Prod.mk.injEq] at h
  rw [tag,tag,h.1,h.2]
def retag (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ) :
    ((u.Box×u.Γ)×Fin u.r) ≃ u.Box×(u.Γ×Fin u.r) where
  toFun r:=(r.1.1,OAI.NumberTheory.RFS.tag q e r.1.1 r.1.2 r.2,r.2)
  invFun s:=((s.1,s.2.1 - OAI.NumberTheory.RFS.tag q e s.1 0 s.2.2),s.2.2)
  left_inv:=by intro r;simp [OAI.NumberTheory.RFS.tag]
  right_inv:=by intro s;simp [OAI.NumberTheory.RFS.tag]
lemma balanced_retag (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ) :
    Balanced (fun w=>((p.m w).1,p.tag q e w,p.b w)) :=
  p.full.balanced.equiv (retag q e)
lemma balanced_tag (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ):Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst
lemma exists_subset (u:Param) {I:Set ℕ} (hI:I.Infinite) :
    ∃ p:Packet u, ↑p.bits ⊆ I:=by
  obtain ⟨b,hb⟩:=Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eq) hI
  have hm:∃ n:ℕ,Nat.card (u.Box×u.Γ)=2^n:=by
    rw [Nat.card_prod,u.card_Γ,Param.Box,Nat.card_fun,Nat.card_fin,Nat.card_fin,
      u.D_dyadic,u.W_dyadic, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_,rfl⟩
  obtain ⟨m,hm⟩:=Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m,b,Finset.disjoint_left.mpr (fun _ hi=>(hm hi).2)⟩, ?_⟩
  rw [bits_eq,Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb
instance:Nonempty (Packet u):=⟨(exists_subset u Set.infinite_univ).choose⟩
lemma exists_disjoint (u:Param) (S:Finset ℕ):∃ p:Packet u,Disjoint p.bits S:=by
  obtain ⟨p,hp⟩:=exists_subset u S.finite_toSet.infinite_compl
  exact ⟨p,Finset.disjoint_left.mpr (fun _ hi=>hp hi)⟩
lemma exists_family (u:Param) (ι:Type*) [Countable ι] {I:Set ℕ} (hI:I.Infinite) :
    ∃ p:ι→Packet u,Pairwise (fun i j=>Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I:=by
  obtain ⟨e,he⟩:=Countable.exists_injective_nat (ι×ℕ)
  let f (i:ι) (n:ℕ):=((hI.natEmbedding I) (e (i,n))).1
  have inj {i j:ι} {n m} (h:f i n=f j m):i=j∧n=m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i:ι)=>exists_subset u (Set.infinite_range_of_injective
    (f:=f i) (fun _ _ h=>(inj h).2))
  refine ⟨p, ?_,fun i=>(hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n,rfl⟩:=hp i hx
    obtain ⟨m,h⟩:=hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_,rfl⟩
    exact Subtype.property _
end Packet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
lemma exists_prob_between {p q r:TapeBits→Prop}
    (lp:Local p) (lq:Local q) (lr:Local r) (h:p≤q)
    (hp:prob p≤prob r) (hq:prob r≤prob q) :
    ∃ c,Local c∧p≤c∧c≤q∧prob c=prob r:=by
  classical
  obtain ⟨B,d⟩:=lp.prod (lq.prod lr)
  obtain ⟨u,e⟩:=(Reg.raw B).factor d
  let P x:=(u x).1
  let Q x:=(u x).2.1
  let R x:=(u x).2.2
  let s:=Reg.raw B
  have ep:p=fun w=>P (s w):=congrArg (fun z w=>(z w).1) e
  have eq:q=fun w=>Q (s w):=congrArg (fun z w=>(z w).2.1) e
  have er:r=fun w=>R (s w):=congrArg (fun z w=>(z w).2.2) e
  rw [ep,eq] at h ⊢
  rw [ep,er] at hp
  rw [eq,er] at hq
  rw [er]
  have inc:(Finset.univ.filter P) ⊆ Finset.univ.filter Q:=by
    intro x
    obtain ⟨w,rfl⟩:=s.surjective x
    simpa using h w
  rw [s.balanced.prob_eq_frac,s.balanced.prob_eq_frac,frac_card,frac_card,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos),Nat.cast_le] at hp hq
  obtain ⟨C,hC1,hC2,card⟩:=Finset.exists_subsuperset_card_eq inc hp hq
  refine ⟨_,s.isLocal.map (· ∈ C),fun w hw=>hC1 (by simpa),
    fun w hw=>by simpa using hC2 hw, ?_⟩
  rw [s.balanced.prob_eq_frac (· ∈ C),s.balanced.prob_eq_frac,frac_card,frac_card]
  simp [card]
namespace Balanced
variable {r s r' s':TapeBits→Bool}
lemma prob_bit (hr:Balanced r) (i:Bool):prob (fun w=>r w=i)=1/2:=by
  rw [hr.prob_eq,Nat.card_eq_fintype_card]
  simp
private lemma prob_off (hr:Balanced r) (hs:Balanced s) (i:Bool) :
    prob (fun w=>r w=i ∧ ¬ s w=i)=prob (fun w=>r w≠s w)/2:=by
  have h:=prob_split (fun w=>r w=i) (fun w=>s w=i)
  have k:=prob_split (fun w=>s w=i) (fun w=>r w=i)
  rw [hr.prob_bit] at h
  rw [hs.prob_bit,prob_congr (fun _=>and_comm)] at k
  have e (w):r w≠s w↔(r w=i ∧ ¬ s w=i)∨(s w=i ∧ ¬ r w=i):=by
    cases i <;> cases r w <;> cases s w <;> decide
  rw [prob_congr e,prob_or (fun _ h1 h2=>h2.2 h1.1)]
  linarith
lemma prob_joint_bit (hr:Balanced r) (hs:Balanced s) (i j:Bool) :
    prob (fun w=>r w=i∧s w=j) =
    if i=j then 1/2 - prob (fun w=>r w≠s w)/2
    else prob (fun w=>r w≠s w)/2:=by
  split
  next h =>
    subst j
    rw [eq_sub_iff_add_eq, ← prob_off hr hs i,prob_split,hr.prob_bit]
  next h =>
    rw [← prob_off hr hs i]
    refine prob_congr fun w=>and_congr Iff.rfl ?_
    cases i <;> cases j <;> cases s w <;> simp_all
lemma exists_gate_bit (hr:Balanced r) (hs:Balanced s)
    (hr':Balanced r') (hs':Balanced s')
    (h:prob (fun w=>r w≠s w)=prob (fun w=>r' w≠s' w)) :
    ∃ g:Gate,(∀ w,r (g w)=r' w)∧(∀ w,s (g w)=s' w):=by
  obtain ⟨g,hg⟩:=exists_gate_of_law (hr.isLocal.prod hs.isLocal)
    (hr'.isLocal.prod hs'.isLocal) (by
      rintro ⟨i,j⟩
      simp only [Prod.mk.injEq]
      rw [prob_joint_bit hr hs,prob_joint_bit hr' hs',h])
  exact ⟨g,fun w=>congrArg Prod.fst (hg w),fun w=>congrArg Prod.snd (hg w)⟩
private lemma off_to_prob {p:ℝ} (hr:Balanced r) (ls:Local s)
    (h:∀ i,prob (fun w=>r w=i∧s w≠i)=p/2) :
    Balanced s∧prob (fun w=>r w≠s w)=p:=by
  have eq (i:Bool):prob (fun w=>s w=i)=1/2:=by
    have e (w):(s w=i ∧ ¬ r w=i)↔r w = !i∧s w ≠ !i:=by
      cases i <;> cases r w <;> cases s w <;> decide
    rw [← prob_split _ (fun w=>r w=i),prob_congr e,h,
      prob_congr (fun _=>and_comm), ← h i,prob_split,hr.prob_bit]
  have k:Balanced s:=balanced_of_prob_constant ls fun i j=>(eq i).trans (eq j).symm
  exact ⟨k,(div_left_inj' two_ne_zero).mp ((prob_off hr k false).symm.trans (h _))⟩
lemma exists_middle_bit (hr:Balanced r) (hs:Balanced s)
    {q:TapeBits→Prop} (lq:Local q) (hq:prob q≤1/2)
    (h:prob (fun w=>r w≠s w)≤2*prob q) :
    ∃ t,Balanced t∧prob (fun w=>r w≠t w)=prob q ∧
      prob (fun w=>s w≠t w)=prob q:=by
  classical
  have carve (i:Bool) :=
    exists_prob_between ((hr.isLocal.prod hs.isLocal).map (fun z=>z.1=i ∧ ¬ z.2=i))
      (hr.isLocal.map (· = i)) lq (fun _=>And.left)
      (by rw [prob_off hr hs];linarith)
      (by rwa [hr.prob_bit])
  choose f lf lo hi pr using carve
  let c w:=f (r w) w
  have lc:Local c:=(hr.isLocal.prod (Local.pi lf)).map (fun z=>z.2 z.1)
  have es (w) (hw:¬ c w):r w=s w :=
    Eq.symm (by_contra fun h=>hw (lo (r w) w ⟨rfl,h⟩))
  have out (i:Bool):prob (fun w=>r w=i ∧ ¬ c w)=1/2 - prob q:=by
    have e (w):(r w=i∧c w)↔f i w :=
      ⟨by rintro ⟨rfl,hw⟩;exact hw,fun h=>⟨hi i w h,by simpa [c,hi i w h]⟩⟩
    rw [eq_sub_iff_add_eq,add_comm, ← pr i, ← prob_congr e,prob_split,hr.prob_bit]
  obtain ⟨B,d⟩:=(hr.isLocal.prod hs.isLocal).prod lc
  have dr:DependsOn r B:=d.map (fun z=>z.1.1)
  have ds:DependsOn s B:=d.map (fun z=>z.1.2)
  have dc:DependsOn c B:=d.map Prod.snd
  obtain ⟨u,du⟩:=hr.exists_reg_fresh B
  let t w:=if c w then u w else r w
  have lt:Local t:=(lc.prod (u.isLocal.prod hr.isLocal)).map
    (fun z=>if z.1 then z.2.1 else z.2.2)
  have step (a:TapeBits→Bool) (ha:Balanced a) (da:DependsOn a B)
      (ea:∀ w, ¬ c w → r w=a w) :
      Balanced t∧prob (fun w=>a w≠t w)=prob q:=by
    refine off_to_prob ha lt fun i => ?_
    have e (w):(a w=i∧t w≠i)↔(u w≠i∧(a w=i∧c w)):=by
      by_cases hc:c w
      · simp [t,hc,and_comm]
      · simp [t,hc,ea w hc]
    rw [prob_congr e,prob_and_disjoint (u.isLocal.map (· ≠ i)) (u.dep.map (· ≠ i))
      ((da.prod dc).map (fun z=>z.1=i∧z.2)) (Finset.disjoint_coe.mpr du),
      prob_not,u.balanced.prob_bit]
    have e' (w):(a w=i ∧ ¬ c w)↔(r w=i ∧ ¬ c w):=by
      by_cases hc:c w
      · simp [hc]
      · rw [ea w hc]
    have hh:=prob_split (fun w=>a w=i) c
    rw [ha.prob_bit,prob_congr e',out] at hh
    linarith
  obtain ⟨ht,prt⟩:=step r hr dr (fun _ _=>rfl)
  exact ⟨t,ht,prt,(step s hs ds es).2⟩
end Balanced
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
def depth:=p.fee/p.t.a
def rate:=wt K*(2*p.depth)
def parcel (j) (m:N→p.M):=p.post j ∘ m
def cue (σ:Arch K):=p.parcel (N:=N) (p.owner σ)
def ticket (ι:K →+* F) (msg:α→N→p.M):Ticket F α :=
  fun σ=>Test.exact p.depth (p.cue (σ.comp ι) ∘ msg)
lemma depth_pos:0<p.depth :=
  div_pos p.good.fee_pos p.t.scale.freq
lemma postage_eq:p.h*p.rate=p.u*p.θ:=by
  unfold h rate wt depth u θ
  have a:0<p.t.a:=by exact p.t.scale.freq
  field_simp
lemma parcels:Function.Bijective (fun m:N→p.M=>fun j=>p.parcel j m):=by
  constructor
  · intro x y e
    exact funext fun l=>p.equiv.1 (funext fun j=>congrFun (congrFun e j) l)
  · intro f
    choose m h using fun l=>p.equiv.2 (fun j=>f j l)
    exact ⟨m,funext fun j=>funext fun l=>congrFun (h l) j⟩
lemma addresses (f:p.J→ℝ) : ∑ σ,f (p.owner σ)=2 * ∑ j,f j:=by
  classical
  rw [←Fintype.sum_fiberwise p.owner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g:=fun _=>f j) (fun σ _=>congrArg f σ.property),
    Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,p.pair,nsmul_eq_mul]
  norm_num
lemma refund [Laws P] (ι:K →+* F) (msg:α→N→p.M) :
    Refundable P msg (p.ticket ι msg) p.rate:=by
  classical
  let pay (j i:p.J):=if i=j then p.depth else 0
  intro β y q
  refine Refundable.assemble p.parcel p.parcels.1
    (fun j σ=>pay j (p.owner (σ.comp ι))) ?_ ?_ ?_ y q
  · intro j σ
    unfold pay;split
    · exact p.depth_pos.le
    · exact le_rfl
  · intro j
    refine (GScan.wt_base ι (fun σ=>pay j (p.owner σ))).trans ?_
    rw [addresses]
    simp [pay,rate]
  · intro j σ
    by_cases h:p.owner (σ.comp ι)=j
    · subst j;right;simp [pay,ticket,cue]
    · exact .inl (ite_eq_right h)
variable [Fintype N]
lemma log_card:log (Nat.card (N→p.M))=(Fintype.card N:ℝ)*p.size:=by
  rw [Nat.card_fun,Nat.cast_pow,log_pow,Nat.card_eq_fintype_card,size]
lemma cue_cost :
    ∑ σ,Config.rangeLog (p.cue (N:=N) σ)=2*((Fintype.card N:ℝ)*p.size):=by
  let f (m:N→p.M) (j):Set.range (p.parcel j):=⟨_,m,rfl⟩
  have bij:Function.Bijective f:=by
    constructor
    · intro x y e
      exact p.parcels.1 (funext fun j=>congrArg Subtype.val (congrFun e j))
    · intro z
      obtain ⟨m,h⟩:=p.parcels.2 (fun j=>(z j).val)
      exact ⟨m,funext fun j=>Subtype.ext (congrFun h j)⟩
  refine (p.addresses (fun j=>Config.rangeLog (p.parcel (N:=N) j))).trans ?_
  rw [←p.log_card,Nat.card_congr (Equiv.ofBijective f bij),Nat.card_pi,Nat.cast_prod,log_prod]
  · rfl
  · intro j _;exact_mod_cast Nat.card_pos.ne'
lemma postage_units [Nonempty N]:p.t.hu N*p.rate=p.t.eu K N*p.θ:=by
  apply mul_right_cancel₀ (lane_pos N).ne'
  rw [mul_assoc,mul_assoc,mul_comm p.rate,mul_comm p.θ,p.hmul,p.emul,p.postage_eq]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter
namespace Plan
variable (p:Plan K)
def room (i:p.I) (σ):=p.w i+2*exp (-p.prec i σ)
def wall (i:p.I):=p.w i+p.B+1
variable [Fintype N]
def Fits (i) (X:α→N→𝓞 K) :=
  ∀ a σ,RMS (fun l=>har σ (X a l)) (exp (p.room i σ))
def Noise (i:p.I) (X:α→N→𝓞 K) :=
  (∀ a σ,RMS (fun l=>har σ (X a l)) (exp (p.w i)))∧Cubic (p.wall i) X
variable {p} {i:p.I} {X:α→N→𝓞 K}
lemma Noise.comp (h:p.Noise i X) (q:β→α):p.Noise i (X ∘ q) :=
  ⟨fun _=>h.1 _,h.2.comp q⟩
lemma Noise.fits (h:p.Noise i X):p.Fits i X :=
  fun a σ=>(h.1 a σ).mono (by unfold room;exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-p.prec i σ)]))
lemma Noise.close (h:p.Noise i X) {Y:α→N→𝓞 K}
    (c:∀ a l (σ:Arch K), ‖σ (↑(Y a l - X a l):K)‖ ≤ exp (p.w i - p.prec i σ)) :
    p.Fits i Y:=by
  intro a σ
  have b:exp (p.w i)+2*exp (p.w i - p.prec i σ)≤exp (p.room i σ):=by
    rw [room,exp_add,sub_eq_add_neg,exp_add]
    nlinarith [add_one_le_exp (2*exp (-p.prec i σ)),exp_pos (p.w i)]
  refine ((h.1 a σ).close (by positivity) ?_).mono b
  intro l
  rw [←map_sub,Real.norm_eq_abs]
  linarith [abs_har_le σ (Y a l - X a l),c a l σ]
variable (p) (P)
def Comfortable (ι:K →+* F) :=
  ∀ m:ℕ,m=0∨m=1 → ∃ T:ℝ,0≤T∧Caps P ι m T ∧
    (∀ i,T*exp (-p.w i)≤exp (-p.B))
lemma eventually_comfortable [IsGalois ℚ K] [Destruction P] (ι:K →+* F) (B:ℝ) :
    ∃ W:ℝ, ∀ p:Plan K,p.B=B→(∀ i,W≤p.w i)→p.Comfortable P ι:=by
  obtain ⟨T,h,c⟩:=Destruction.caps (P:=P) ι 0
  obtain ⟨T',h',c'⟩:=Destruction.caps (P:=P) ι 1
  obtain ⟨W,b⟩:=eventually_atTop.mp
    ((eventually_small T (exp_pos (-B))).and (eventually_small T' (exp_pos (-B))))
  refine ⟨W,?_⟩
  rintro p rfl hw m (rfl|rfl)
  · exact ⟨_,h,c,fun i=>(b _ (hw i)).1⟩
  · exact ⟨_,h',c',fun i=>(b _ (hw i)).2⟩
variable {p} {P} {ι:K →+* F}
private lemma room_sum (p:Plan K) (i:p.I) {T:ℝ} (ht:0≤T)
    (b:T*exp (-p.w i)≤exp (-p.B)) :
    ∑ σ,(p.room i σ+T*exp (-p.room i σ)+HR.gaussianVol - rdLog K/2) ≤
    p.shelf i+(p.band i).ell:=by
  have e:p.shelf i+(p.band i).ell =
      ∑ σ,((p.w i+HR.gaussianVol - rdLog K/2)+4*exp (-p.prec i σ)):=by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,NumberField.Embeddings.card,
      nsmul_eq_mul,←Finset.mul_sum,shelf,error,ideal,HR.vol]
    ring
  rw [e]
  refine Finset.sum_le_sum fun σ _ => ?_
  have i:T*exp (-p.room i σ)≤exp (-p.prec i σ):=by
    refine ((mul_le_mul_of_nonneg_left ?_ ht).trans b).trans (by (gcongr <;> linarith [p.good.hi i σ]))
    unfold room;exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-p.prec i σ)])
  unfold room at *
  (have ii:=i;clear i;rename_i i _;linarith [Real.exp_pos (-p.prec i σ)])
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N]
variable (c:p.Comfortable P ι) {x:Desk P α}
include c
private lemma Comfortable.both {m:ℕ} (hm:m=0∨m=1)
    (f:p.Fits i X) (tag:Mark ι (p.band i) m x X) :
    x.H X≤(Fintype.card N:ℝ)*(p.shelf i+(p.band i).ell - m*(p.band i).ell):=by
  obtain ⟨T,h,a,b⟩:=c m hm
  obtain ⟨y,o,_,vals⟩:=x.image_batch X
  have fit:p.Fits i y.signal:=by
    intro s;obtain ⟨r,e⟩:=vals s;rw [e];exact f r
  rw [←div_le_iff₀' (lane_pos N),←o.e]
  exact (a.rms _ _ (p.good.ratio i) (o.tagged tag) _ fit).trans
    (sub_le_sub (room_sum p i h (b i)) le_rfl)
lemma Comfortable.marked (f:p.Fits i X) (tag:Mark ι (p.band i) 1 x X) :
    x.H X≤(Fintype.card N:ℝ)*p.shelf i:=by simpa using c.both (.inr rfl) f tag
lemma Comfortable.plain (f:p.Fits i X) :
    x.H X≤(Fintype.card N:ℝ)*(p.shelf i+(p.band i).ell):=by
  have tag:Mark ι (p.band i) 0 x X:=by
    intro j v G b _
    have h {R:Type 1} [CommSemiring R] (I:Ideal R) (y:R):y∈I^0:=by simp
    unfold Spectrum.World.Tag;exact h _ _
  simpa using c.both (.inl rfl) f tag
lemma Comfortable.cap (f:p.Fits i X) (tag:Mark ι (p.band i) 1 x X) :
    p.t.eu K N*x.H X≤p.limit i:=by
  rw [limit,←p.emul (N:=N)]
  exact mul_le_mul_of_nonneg_left (c.marked f tag) (by exact (p.t.eu_pos (K:=K) N).le)
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
