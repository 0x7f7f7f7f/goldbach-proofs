import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P025
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P055
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Probability.Independence.Integration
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
namespace OAI.NumberTheory.RankCircuits.HX
open Obj NSA
variable {G:Scale} {k:Sig G} {H:HX G k}
  {a b:k.Wire} {I:Type}
structure Palette (H:HX G k) (I:Type) where
  pick (s:Set I) {a:k.Wire}:H.Zone a→H.Zone a
  union (s t) {a:k.Wire} (U:H.Zone a):pick (s ∪ t) U=pick s U⊔pick t U
  univ {a:k.Wire} (U:H.Zone a):pick Set.univ U=U
  disjoint (s) {a:k.Wire} (U:H.Zone a):pick s U⊓pick sᶜ U = ⊥
  mono (s) {a:k.Wire} {U V:H.Zone a}:U≤V→pick s U≤pick s V
  sends (s) {a b:k.Wire} (U:H.Zone a) (f:k.Arr a b) :
    (pick s U).image f≤pick s (U.image f)
namespace Palette
variable (p:Palette H I) (s:Set I) {X Y:H.Obj} {o:Obs G}
lemma split (U:H.Zone a):p.pick s U⊔p.pick sᶜ U=U:=by
  rw [← p.union,Set.union_compl_self,p.univ]
lemma pick_le (U:H.Zone a):p.pick s U≤U :=
  le_sup_left.trans (p.split s U).le
lemma dim (U:H.Zone a):(p.pick s U).dim+(p.pick sᶜ U).dim=U.dim:=by
  rw [← Zone.dim_inf_add_sup,p.disjoint,p.split,Zone.dim_bot,zero_add]
lemma small (U:H.Zone a) {s t} (h:s ⊆ t):p.pick s U≤p.pick t U:=by
  have e:=p.union s t U
  rw [Set.union_eq_right.mpr h] at e
  exact le_sup_left.trans e.ge
lemma pick_inf {U V:H.Zone a} (h:V≤U):p.pick s U⊓V=p.pick s V:=by
  have e:p.pick sᶜ V⊓p.pick s U = ⊥ :=
    bot_unique <| (inf_le_inf_right _ (p.mono _ h)).trans (by rw [inf_comm,p.disjoint])
  nth_rw 1 [← p.split s V]
  rw [inf_comm,sup_inf_assoc_of_le _ (p.mono _ h),e,sup_bot_eq]
def part (U:X.Sub):X.Sub where
  zone:=p.pick s U.zone⊔X.den
  lo:=le_sup_right
  hi:=sup_le ((p.pick_le s _).trans U.hi) X.le
@[simp] lemma part_zone (U:X.Sub) :
    (p.part s U).zone=p.pick s U.zone⊔X.den:=rfl
lemma part_le (U:X.Sub):p.part s U≤U :=
  Sub.zone_le.mp (sup_le (p.pick_le s _) U.lo)
lemma part_mono {U V:X.Sub} (h:U≤V):p.part s U≤p.part s V :=
  Sub.zone_le.mp (sup_le_sup (p.mono s (Sub.zone_le.mpr h)) le_rfl)
lemma part_univ (U:X.Sub):p.part Set.univ U=U:=by
  apply Sub.zone_injective;rw [part_zone,p.univ,sup_eq_left.mpr U.lo]
lemma part_union (t) (U:X.Sub):p.part (s ∪ t) U=p.part s U⊔p.part t U:=by
  apply Sub.zone_injective
  rw [Sub.zone_sup,part_zone,p.union,part_zone,part_zone]
  conv_lhs=>enter [2];rw [← sup_idem X.den]
  ac_rfl
lemma part_split (U:X.Sub):p.part s U⊔p.part sᶜ U=U:=by
  rw [← part_union,Set.union_compl_self,part_univ]
lemma part_dim (U:X.Sub) :
    (p.part s U).dim=(p.pick s U.zone).dim - (p.pick s X.den).dim:=by
  rw [Sub.dim,part_zone]
  have h:=Zone.dim_inf_add_sup (p.pick s U.zone) X.den
  rw [p.pick_inf s U.lo] at h
  linarith
lemma part_disjoint (U:X.Sub):p.part s U⊓p.part sᶜ U = ⊥ := by
  have h:=Sub.dim_inf_add_sup (p.part s U) (p.part sᶜ U)
  rw [part_split,part_dim,part_dim,show U.dim=U.zone.dim - X.den.dim from rfl] at h
  apply Sub.dim_eq_zero.mp
  linarith [p.dim s U.zone,p.dim s X.den]
def projGraph (X:H.Obj):((HX.Obj.prod X X)).Sub :=
  (Hom.snd X X).preimage (p.part s ⊤)⊓(Hom.fst X X - Hom.snd X X).preimage (p.part sᶜ ⊤)
lemma pair_mem {x y:X.El o}:((p.projGraph s X).contains (x.pair y)) ↔
    ((p.part s ⊤).contains y)∧((p.part sᶜ ⊤).contains ((x-y))):=by simp [projGraph]
def proj (X:H.Obj):(HX.Hom X X) where
  graph:=p.projGraph s X
  isGraph:=by
    constructor
    · intro x
      obtain ⟨y,hy,z,hz,rfl⟩:=Sub.mem_sup.mp <|
        (p.part_split s ⊤).symm.le (Sub.mem_top (x:=x))
      exact ⟨y,(p.pair_mem s).mpr ⟨hy,by simpa using hz⟩⟩
    · intro x y z hy hz
      rw [p.pair_mem] at hy hz
      rw [← sub_eq_zero, ← Sub.mem_bot, ← p.part_disjoint s ⊤]
      exact Sub.mem_inf.mpr ⟨Sub.sub_mem _ hy.1 hz.1,by simpa using Sub.sub_mem _ hz.2 hy.2⟩
lemma proj_eq {x y:X.El o}:p.proj s X x=y ↔
    ((p.part s ⊤).contains y)∧((p.part sᶜ ⊤).contains ((x-y))) :=
  Hom.pair_mem_graph.symm.trans (p.pair_mem s)
lemma proj_mem (x:X.El o):((p.part s ⊤).contains (p.proj s X x)):=((p.proj_eq s).mp rfl).1
lemma sub_mem (x:X.El o):((p.part sᶜ ⊤).contains ((x - p.proj s X x))):=((p.proj_eq s).mp rfl).2
lemma proj_of {x:X.El o} (hx:((p.part s ⊤).contains x)):p.proj s X x=x :=
  (p.proj_eq s).mpr ⟨hx,by simp⟩
lemma proj_off {x:X.El o} (hx:((p.part sᶜ ⊤).contains x)):p.proj s X x=0 :=
  (p.proj_eq s).mpr (by simp [hx])
lemma image_proj (U:X.Sub):(p.proj s X).image U=p.part s U:=by
  apply le_antisymm
  · intro o x hx
    obtain ⟨x,h,rfl⟩:=Hom.mem_image.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩:=Sub.mem_sup.mp ((p.part_split s U).ge h)
    rw [Hom.apply_add,p.proj_of s (p.part_mono s le_top hy),p.proj_off s (p.part_mono _ le_top hz),add_zero]
    exact hy
  · intro o x hx
    exact Hom.mem_image.mpr ⟨x,p.part_le s U hx,p.proj_of s (p.part_mono s le_top hx)⟩
lemma desc {f:k.Arr X.wire Y.wire} (h:Descends X Y f) {x:X.El o}
    (hx:((p.part s ⊤).contains x)):((p.part s ⊤).contains (h.hom x)):=by
  induction x using El.ind with | view i hi => ?_
  rw [Sub.view_mem] at hx
  rw [Descends.hom_view,Sub.view_mem]
  obtain ⟨j,hj,l,hl,rfl⟩:=Zone.mem_sup.mp hx
  rw [HX.act_add]
  have le:X.num.image f≤Y.num:=by
    intro o x hx
    obtain ⟨a,ha,rfl⟩:=Zone.mem_image.mp hx
    exact h.num ha
  exact Zone.mem_sup.mpr ⟨_,p.mono _ le (p.sends s _ _ (Zone.mem_image.mpr ⟨_,hj,rfl⟩)),
    _,h.den hl,rfl⟩
lemma desc_proj {f:k.Arr X.wire Y.wire} (h:Descends X Y f) (x:X.El o) :
    p.proj s Y (h.hom x)=h.hom (p.proj s X x):=by
  rw [proj_eq, ← Hom.apply_sub]
  exact ⟨p.desc s h (p.proj_mem ..),p.desc _ h (p.sub_mem ..)⟩
lemma natural_apply (f:(HX.Hom X Y)) (x:X.El o) :
    p.proj s Y (f x)=f (p.proj s X x):=by
  have le:=p.part_le s f.graph
  rw [← image_proj] at le
  have e:=Hom.mem_graph.mp (le (Hom.mem_image.mpr ⟨x.pair (f x),by simp,rfl⟩))
  have l:p.proj s X ((Hom.fst X Y) (x.pair (f x)))=_ :=
    p.desc_proj s (Descends.fst ..) _
  have r:p.proj s Y ((Hom.snd X Y) (x.pair (f x)))=_ :=
    p.desc_proj s (Descends.snd ..) _
  change _=Hom.fst X Y _ at l
  change _=Hom.snd X Y _ at r
  simp only [Hom.fst_apply,Hom.snd_apply,El.fst_pair,El.snd_pair] at l r
  rw [l,r];exact e.symm
lemma part_sub (U:X.Sub) {s t} (h:s ⊆ t):p.part s U≤p.part t U :=
  Sub.zone_le.mp (sup_le_sup (p.small _ h) le_rfl)
lemma proj_univ:p.proj Set.univ X = .id X:=by
  apply HX.Hom.ext;intro x;rw [Hom.id_apply];exact p.proj_of _ (by simp [part_univ])
lemma proj_empty:p.proj ∅ X=0:=by
  apply HX.Hom.ext;intro x;rw [Hom.zero_apply];exact p.proj_off _ (by simp [part_univ])
lemma proj_union {s t} (h:Disjoint s t) :
    p.proj (s ∪ t) X=p.proj s X+p.proj t X:=by
  apply HX.Hom.ext;intro x
  obtain ⟨y,hy,z,hz,rfl⟩:=Sub.mem_sup.mp ((p.part_split (s ∪ t) ⊤).ge (Sub.mem_top (x:=x)))
  rw [Hom.apply_add,p.proj_of _ hy,p.proj_off _ hz,add_zero,Hom.add_apply,Hom.apply_add,
    Hom.apply_add,p.proj_off s (p.part_sub _ (Set.compl_subset_compl.mpr Set.subset_union_left) hz),
    p.proj_off t (p.part_sub _ (Set.compl_subset_compl.mpr Set.subset_union_right) hz),add_zero,add_zero]
  rw [part_union] at hy
  obtain ⟨a,ha,b,hb,rfl⟩:=Sub.mem_sup.mp hy
  rw [Hom.apply_add,Hom.apply_add,p.proj_of _ ha,p.proj_of _ hb,
    p.proj_off t (p.part_sub _ h.subset_compl_right ha),
    p.proj_off s (p.part_sub _ h.subset_compl_left hb),add_zero,zero_add]
lemma proj_fin (F:Finset I):p.proj F X = ∑ i∈F,p.proj {i} X:=by
  classical
  induction F using Finset.induction_on with
  | empty=>simp [proj_empty]
  | insert i F h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,p.proj_union (by simpa using h),
      Finset.sum_insert h,ih]
abbrev panels:OAI.NumberTheory.RFS.Panels H I where
  proj i:=p.proj {i}
  natural _ _ _ _:=Hom.ext (fun x=>by simp [natural_apply])
  idem i X:=Hom.ext (fun x=>by rw [Hom.comp_apply];exact p.proj_of _ (p.proj_mem _ _))
  orthog h X:=Hom.ext (fun x=>by
    rw [Hom.comp_apply,Hom.zero_apply]
    exact p.proj_off _ (p.part_sub _ (by simpa using h) (p.proj_mem _ _)))
  total X:=by rw [← proj_fin,Finset.coe_univ,proj_univ]
end Palette
end OAI.NumberTheory.RankCircuits.HX
end
section
section
section
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {G:Scale} {κ:Sig G} {C:HX G κ} {D:Stage} {P:Cold C D}
namespace Cold.Covers
lemma strict (h:P.Covers):D.Strict:=by
  refine ⟨fun x=>⟨?_⟩⟩
  obtain ⟨X,⟨l⟩⟩:=h x
  intro u v h
  refine (len_mono h.le).lt_of_ne ?_
  intro e
  apply h.not_ge
  obtain ⟨U,rfl⟩:=l.cut_surj u
  obtain ⟨V,rfl⟩:=l.cut_surj v
  rw [l.cut_le]
  change LeAt here V U
  rw [le_here]
  have hg:=l.st_gap V U
  rw [gap,inf_eq_right.mpr h.le,e,sub_self] at hg
  have:=(hg.eq HasSt.zero).mp rfl
  simpa only [AlmostEq,sub_zero] using this
lemma full [C.FullStock] (h:P.Covers):D.Full:=by
  have:=h.strict
  refine ⟨fun x=>Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)⟩
  obtain ⟨X,⟨l⟩⟩:=h x
  let r (n:ℕ):ℝ:=1/(n+1)
  choose N hN using fun i=>Metric.cauchySeq_iff'.mp hu (r i) (by unfold r;positivity)
  choose V hV using fun i=>l.cut_surj (u (N i))
  let f (i:ℕ) (U:X.Sub):=U.leak (V i)+(V i).leak U - G.ofReal (r i)
  have test i U:(AlmostLE 2 (f i U) 0)↔dist (l.cut U) (u (N i))≤r i:=by
    rw [← hV, ← sub_nonpos]
    exact ((((l.st_gap U (V i)).add (l.st_gap (V i) U)).sub
      (HasSt.of_up _)).le HasSt.zero).symm
  obtain ⟨U,hU⟩:=diagonal X f (by intro p4_2;unfold f;exact fun I=>plot_fun fun J r_1 x a=>Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J) (legal_auto X J)) ‹Plot x›) (legal_auto (V p4_2) J))) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J) (legal_auto X J)) (legal_auto (V p4_2) J)) ‹Plot x›))) (legal_auto (Scale.ofReal G (r p4_2)) J)) (by
    intro n
    obtain ⟨U,e⟩:=l.cut_surj (u ((Finset.Iic n).sup N))
    refine ⟨U,fun i hi => ?_⟩
    rw [test,e]
    exact (hN i _ (Finset.le_sup (Finset.mem_Iic.mpr hi))).le)
  refine ⟨l.cut U,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨i,hi⟩:∃ i,r i<ε/2:=exists_nat_one_div_lt (by positivity)
  filter_upwards [eventually_ge_atTop (N i)] with n hn
  have hi':=(test i U).mp (hU i)
  linarith [dist_triangle (u n) (u (N i)) (l.cut U),dist_comm (u (N i)) (l.cut U),hN i n hn]
end Cold.Covers
lemma exists_cold (C:HX G κ) [C.FullStock] (X:C.Obj) :
    ∃ D:Stage,D.Full∧D.Bounded∧Nonempty (Cold C D):=by
  have:Nonempty C.Obj:=⟨X⟩
  obtain ⟨D,P,h⟩:=Cold.exists_cover C
  exact ⟨_,h.full,h.bounded,⟨P⟩⟩
end OAI.NumberTheory.RFS.RC
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls]
variable {X Y Z:H.Obj} {B:G.R} {D:Stage} {M:D.Motion}
variable {a b c d:ℝ}
open Realize
def left (X:H.Obj) (d:ℝ):X.Sub:=X.rollIm (G.ofReal d)
abbrev Band (X:H.Obj) (d:ℝ):=X.El here ⧸ sg (left X d)
def q (X:H.Obj) (d):X.El here →+ Band X d :=
  QuotientAddGroup.mk' _
lemma q_surj (X:H.Obj) (d):Function.Surjective (q X d) :=
  QuotientAddGroup.mk'_surjective _
lemma q_zero {x}:q X d x=0↔((left X d).contains x) :=
  QuotientAddGroup.eq_zero_iff _
def bandCut (X:H.Obj) (d:ℝ) (U:X.Sub):AddSubgroup (Band X d) :=
  (sg U).map (q X d)
lemma q_mem {U:X.Sub} (h:left X d≤U) (x:X.El here) :
    q X d x∈bandCut X d U↔((U).contains x):=by
  rw [bandCut,AddSubgroup.mem_map]
  refine ⟨?_,fun hx=>⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have hx:((left X d).contains (x - y)):=q_zero.mp (by rw [map_sub,e,sub_self])
  simpa using U.add_mem (h hx) hy
structure Reads (m:D.Mark (Band X d)):Prop where
  adm (U):D.adm m (bandCut X d U)
  weight (U):HasSt (U.leak (left X d)) (D.wt m (bandCut X d U))
  lifts (V):D.adm m V → ∃ U,bandCut X d U=V
structure Deep (B:G.R):Prop where
  pos:0<B
  large:(Much 2 1 B)
structure Vessel (H:HX G κ) [H.Rolls] (B:G.R) (M:D.Motion) where
  deep:Deep B
  mark {X:H.Obj}:Bar B X→(a b:ℝ)→D.Mark (Band X (b-a))
  reads {X:H.Obj} (h:Bar B X) (a b:ℝ):Reads (mark h a b)
  slide {X Y:H.Obj} (h:Bar B X) (k:Bar B Y) (f:(HX.Hom X Y)) (s) {a b c d:ℝ} :
    c≤a+s→d≤b+s →
    ∃ g,M.Semi s ⟨_,mark h a b⟩ ⟨_,mark k c d⟩ g ∧
      ∀ x,g (q X (b-a) x)=q Y (d-c) ((f x).roll (G.ofReal (a+s-c)))
open St in
lemma Deep.upper (h:Deep B) (r:ℝ):G.ofReal r≤B:=by
  (exact (Much.lt_of_mod h.large ((estimates G r).1) h.pos.le).le)
lemma cast_nn {r:ℝ} (h:0≤r):0≤G.ofReal r:=by
  simpa only [St.cast_zero] using (St.cast_le G 0 r).mpr h
lemma back_rollIm (h:Bar B X) {s t:G.R} (hs:0 ≤ s) (ht:t≤B) :
    (X.rollIm t).back s=X.rollIm (t-s):=by
  obtain ⟨_,hx,_⟩:=h
  rw [hx.im,hx.im]
  unfold HX.Obj.rollKer
  rw [HX.Obj.Sub.back_back _ (sub_nonneg.mpr ht) hs,sub_sub_eq_add_sub,add_sub_right_comm]
lemma left_back (hB:Deep B) (h:Bar B X) (ha:0≤a) (d:ℝ) :
    (left X d).back (G.ofReal a)=left X (d-a):=by
  rw [left,left,St.cast_sub,back_rollIm h (cast_nn ha) (hB.upper d)]
open St in
lemma small_prefix (h:Bar B X) (d:ℝ) :
    (Grow 2 ((⊤ : X.Sub).leak (left X d)) 1):=by
  obtain ⟨_,hx,m⟩:=h
  rw [left,hx.leak_rollIm hx]
  refine Grow.mulOne ?_ m
  exact (((estimates G d).1).maxLeft (Grow.zero 1)).boundedBy
    (le_min (le_max_right _ _) hx.nonneg) (min_le_left ..)
end OAI.NumberTheory.RFS.RC.Heating
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
namespace Heat
variable {read:∀ X:H.Obj,X.Sub→X.Sub→G.R}
  {P:Heat H B read M}
  {X Y Z:H.Obj} {x y z:Tower M}
namespace Link
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
    {U V:X.Sub}
lemma mem_lat (U) (u:x) :
    u∈l.lat U↔l.iso.symm u∈P.lat l.bar U:=Iff.rfl
lemma iso_mem (U) (u) :
    l.iso u∈l.lat U↔u∈P.lat l.bar U:=by
  rw [mem_lat,l.iso.symm_apply_apply]
lemma map_apply (f:(HX.Hom X Y)) (u:x) :
    l.map m f u=m.iso (P.map l.bar m.bar f (l.iso.symm u)):=rfl
lemma map_iso (f:(HX.Hom X Y)) (u) :
    l.map m f (l.iso u)=m.iso (P.map l.bar m.bar f u):=by
  rw [map_apply,l.iso.symm_apply_apply]
@[simp] theorem lat_top:l.lat ⊤ = l.base:=rfl
@[simp] theorem map_id:l.map l (HX.Hom.id _)=x.id:=by
  apply Tower.Hom.ext;intro u
  simp [map_apply,Heat.map_id]
lemma map_comp (g:(HX.Hom Y Z)) (f:(HX.Hom X Y)) :
    l.map n (g.comp f)=(m.map n g).comp (l.map m f):=by
  apply Tower.Hom.ext;intro u
  simp [map_apply,P.map_comp _ m.bar _ g f]
lemma map_add (f g:(HX.Hom X Y)) :
    l.map m (f+g)=l.map m f+l.map m g:=by
  apply Tower.Hom.ext;intro u
  simp [map_apply,P.map_add]
@[simp] theorem map_zero:l.map m 0=0:=by
  simpa using (l.map_add m 0 0).symm
lemma map_sub (f g:(HX.Hom X Y)) :
    l.map m (f-g)=l.map m f - l.map m g:=by
  rw [eq_sub_iff_add_eq, ← map_add,sub_add_cancel]
lemma lat_inf (h:Brief U) (k:Brief V) :
    l.lat (U⊓V)=l.lat U⊓l.lat V:=by
  rw [lat,P.inf _ h k]
  apply Tower.Lat.ext;intro v;rfl
lemma lat_sup (h:Brief U) (k:Brief V) :
    l.lat (U⊔V)=l.lat U⊔l.lat V:=by
  rw [lat,P.sup _ h k]
  apply le_antisymm _ (sup_le (l.iso.lat_mono le_sup_left) (l.iso.lat_mono le_sup_right))
  apply l.iso.lat_le.mpr
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩:=Tower.Lat.mem_sup.mp hu
  rw [show l.iso.hom (a+b)=l.iso.hom a+l.iso.hom b from l.iso.hom.toAdd.map_add' a b]
  exact Tower.Lat.mem_sup.mpr ⟨_,(l.iso_mem ..).mpr ha,_,(l.iso_mem ..).mpr hb,rfl⟩
lemma lat_le (h:Brief U) (k:U≤V):l.lat U≤l.lat V:=by
  rw [← inf_eq_left,← l.lat_inf h (h.mono k),inf_eq_left.mpr k]
lemma lat_le_base (h:Brief U):l.lat U≤l.base:=l.lat_le h le_top
lemma lat_st (h:Brief U) (k:Brief V) :
    HasSt (read X U V) (gap (l.lat U) (l.lat V)):=by
  rw [gap, ← l.lat_inf h k, ← Lat.idx_eq,lat,lat,l.iso.idx_lat,Lat.idx_eq,
    P.inf _ h k]
  exact P.measure l.bar h k
lemma lat_down (h:Brief U) {d:ℝ} (hd:0≤d) :
    l.lat (U.roll (G.ofReal d))=(l.lat U).down d:=by
  rw [lat,P.roll _ _ h hd,l.iso.lat_down];rfl
lemma base_down {d:ℝ} (hd:0≤d) :
    l.lat (X.rollIm (G.ofReal d))=l.base.down d :=
  l.lat_down brief_top hd
lemma mem_preimage (f:(HX.Hom X Y)) {W:Y.Sub} (h:Brief W) (u) :
    u∈l.lat (f.preimage W)↔u∈l.base∧l.map m f u∈m.lat W:=by
  rw [mem_lat,P.preimage _ m.bar f h,map_apply,iso_mem];rfl
lemma sends (f:(HX.Hom X Y)):(l.map m f).Sends l.base m.base:=by
  intro u hu
  have e:f.preimage ⊤ = ⊤ := by apply HX.Obj.Sub.ext;intro x;simp
  exact ((l.mem_preimage m f brief_top u).mp (e.symm ▸ hu)).2
lemma sends_lat (f:(HX.Hom X Y)) {W:Y.Sub} (h:Brief U) (k:Brief W)
    (e:f.image U≤W) :
    (l.map m f).Sends (l.lat U) (m.lat W):=fun _ hu =>
  ((l.mem_preimage m f k _).mp (l.lat_le h (HX.Hom.image_le.mp e) hu)).2
lemma lat_image (f:(HX.Hom X Y)) {W:Y.Sub} (h:Brief U) (k:Brief W) :
    (m.lat (f.image U⊔W)).sg =
      (l.lat U).sg.map (l.map m f).toAdd⊔(m.lat W).sg:=by
  apply le_antisymm
  · intro v
    obtain ⟨v,rfl⟩:=m.iso.bijective.2 v
    intro hv
    have hv':=(m.iso_mem ..).mp hv
    rw [← Lat.mem_sg,P.image l.bar _ f h k] at hv'
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩:=AddSubgroup.mem_sup.mp hv'
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨l.iso u,(l.iso_mem ..).mpr hu,l.map_iso m f u⟩,
      _,(m.iso_mem ..).mpr hw,(m.iso.hom.toAdd.map_add' _ _).symm⟩
  · exact sup_le (AddSubgroup.map_le_iff_le_comap.mpr <|
      l.sends_lat m f h (k.mono le_sup_right) le_sup_left) (m.lat_le k le_sup_right)
open Filter Topology
private lemma lat_down' (h:Brief U) (r:ℝ) :
    l.lat (U.roll (G.ofReal r))=(l.lat U).down (max r 0):=by
  rcases le_total 0 r with k|k
  · rw [l.lat_down h k,max_eq_left k]
  · have hk:G.ofReal r≤0:=by simpa only [St.cast_zero] using (St.cast_le G r 0).mpr k
    rw [U.roll_nonpos hk,max_eq_right k,Lat.down_zero]
lemma lat_roll [D.Strict] (h:Brief U) {d:G.R} {r:ℝ}
    (k:HasSt d r) (hr:0≤r) :
    l.lat (U.roll d)=(l.lat U).down r:=by
  rw [← l.lat_down h hr]
  have lo (s:ℝ) (hs:s<r) :
      len (l.lat (U.roll d))≤len (l.lat U) - x.rank*(max s 0):=by
    have q:G.ofReal s≤d :=
      (AlmostLE.false_lt (((HasSt.ofReal G s).lt k).mp hs)).le
    rw [← Lat.len_down,← l.lat_down' h]
    exact len_mono (l.lat_le (h.roll k.bdd) (U.roll_anti q))
  have hi (s:ℝ) (hs:r<s) :
      len (l.lat U) - x.rank*(max s 0)≤len (l.lat (U.roll d)):=by
    have q:d≤G.ofReal s :=
      (AlmostLE.false_lt ((k.lt (HasSt.ofReal G s)).mp hs)).le
    rw [← Lat.len_down,← l.lat_down' h]
    exact len_mono (l.lat_le (h.roll (HasSt.ofReal G s).bdd) (U.roll_anti q))
  have e:len (l.lat (U.roll d))=len (l.lat (U.roll (G.ofReal r))):=by
    rw [l.lat_down' h,Lat.len_down]
    have c:Continuous (fun s:ℝ=>len (l.lat U) - x.rank*(max s 0)) :=
      continuous_const.sub (continuous_const.mul (continuous_id.max continuous_const))
    exact le_antisymm
      (ge_of_tendsto (c.continuousWithinAt (s:=Set.Iio r) (x:=r))
        (eventually_nhdsWithin_of_forall lo))
      (le_of_tendsto (c.continuousWithinAt (s:=Set.Ioi r) (x:=r))
        (eventually_nhdsWithin_of_forall hi))
  rcases le_total d (G.ofReal r) with hd|hd
  · exact (eq_of_len_eq (l.lat_le (h.roll (HasSt.ofReal G r).bdd) (U.roll_anti hd)) e.symm).symm
  · exact eq_of_len_eq (l.lat_le (h.roll k.bdd) (U.roll_anti hd)) e
lemma lat_rollIm [D.Strict] {d:G.R} {r:ℝ}
    (k:HasSt d r) (hr:0≤r) :
    l.lat (X.rollIm d)=l.base.down r :=
  l.lat_roll brief_top k hr
end OAI.NumberTheory.RFS.RC.Heat.Link
end
noncomputable section
namespace OAI.NumberTheory.RFS.Panels
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {κ:Sig G} {H:HX G κ}
variable {I:Type} (P:Panels H I)
variable {X:H.Obj} {U:X.Sub}
lemma sup_ker (i) (U:X.Sub) :
    (P.proj i X).image U⊔U⊓(P.proj i X).ker=U:=by
  apply le_antisymm (sup_le (P.image_le ..) inf_le_left)
  intro _ x hx
  exact Sub.mem_sup.mpr ⟨_,(P.proj i X).mem_image_of_mem hx,x - P.proj i X x,
    Sub.mem_inf.mpr ⟨U.sub_mem hx (P.proj_mem i hx),
      Hom.mem_ker.mpr (by rw [Hom.apply_sub,P.idem_apply,sub_self])⟩,by abel⟩
lemma inf_ker (i) (U:X.Sub) :
    (P.proj i X).image U⊓(U⊓(P.proj i X).ker) = ⊥ := by
  apply bot_unique
  intro _ x hx
  rw [Sub.mem_inf,mem_image,Sub.mem_inf,Hom.mem_ker] at hx
  exact Sub.mem_bot.mpr (hx.1.2.symm.trans hx.2.2)
lemma image_inf_eq (i) (U V:X.Sub) :
    (P.proj i X).image U⊓(P.proj i X).image V=(P.proj i X).image U⊓V:=by
  apply HX.Obj.Sub.ext;intro x
  simp only [Sub.mem_inf,mem_image]
  tauto
lemma leak_image (i) (U V:X.Sub) :
    ((P.proj i X).image U).leak ((P.proj i X).image V)=((P.proj i X).image U).leak V:=by
  rw [Sub.leak,Sub.leak,image_inf_eq]
variable [H.Rolls] {B m n:G.R}
lemma free_image (i) (h:U.Free B m) (d:((P.proj i X).image U).dim=B*n) :
    ((P.proj i X).image U).Free B n :=
  Sub.free_of_summand (k:=m) (by rw [P.sup_ker];exact h) (P.inf_ker i U) d
end OAI.NumberTheory.RFS.Panels
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls]
variable {X Y Z:H.Obj} {B:G.R} {D:Stage} {M:D.Motion}
variable {a b c d:ℝ}
namespace Vessel
variable (P:Vessel H B M) (h:Bar B X) (k:Bar B Y) (l:Bar B Z)
abbrev obj (a b:ℝ):D.Obj:=⟨_,P.mark h a b⟩
def cut (a b:ℝ) (U:X.Sub):(P.obj h a b).Cut :=
  ⟨_,(P.reads h a b).adm U⟩
lemma st_len (a b:ℝ) (U:X.Sub) :
    HasSt (U.leak (left X (b-a))) (len (P.cut h a b U)) :=
  (P.reads h a b).weight U
def atBand (a b:ℝ):X.El here →+ P.obj h a b:=q _ _
lemma at_surj (a b:ℝ):Function.Surjective (P.atBand h a b):=q_surj X _
lemma at_zero (x) :
    P.atBand h a b x=0↔((left X (b-a)).contains x):=q_zero
lemma at_mem {U} (hu:left X (b-a)≤U) (x) :
    P.atBand h a b x∈P.cut h a b U↔((U).contains x):=q_mem hu x
def shift (s:ℝ) (ha:c≤a+s) (hb:d≤b+s) :
    P.obj h a b→P.obj h c d :=
  (P.slide h h (Hom.id X) s ha hb).choose
lemma semi_shift (s) (ha:c≤a+s) (hb:d≤b+s) :
    M.Semi s _ _ (P.shift h s ha hb) :=
  (P.slide h h (Hom.id X) s ha hb).choose_spec.1
lemma shift_at (s:ℝ) (ha:c≤a+s) (hb:d≤b+s) (x) :
    P.shift h s ha hb (P.atBand h a b x) =
      P.atBand h c d (x.roll (G.ofReal (a+s-c))) :=
  by simpa only [Hom.id_apply] using! (P.slide h h (Hom.id X) s ha hb).choose_spec.2 x
def trim (ha:c≤a) (hb:d≤b):(OAI.NumberTheory.RFS.Stage.Obj.Hom (P.obj h a b) (P.obj h c d)) :=
  ⟨_,M.zero.mp (P.semi_shift h 0 (by simpa using ha) (by simpa using hb))⟩
lemma trim_at (ha:c≤a) (hb:d≤b) (x) :
    P.trim h ha hb (P.atBand h a b x)=P.atBand h c d (x.roll (G.ofReal (a-c))):=by
  simpa only [add_zero] using! P.shift_at h 0 (a:=a) (b:=b) (c:=c) (d:=d)
    (by simpa using ha) (by simpa using hb) x
lemma cap_at (hb:d≤b) (x) :
    P.trim h le_rfl hb (P.atBand h a b x)=P.atBand h a d x:=by
  rw [trim_at,sub_self,St.cast_zero,HX.Obj.El.roll_zero]
open Stage.Obj in
abbrev bars:Tower.Bars M where
  bar:=P.obj h
  trim:=P.trim h
  trim_self {a b} x:=by
    obtain ⟨x,rfl⟩:=P.at_surj h a b x
    rw [cap_at]
  inj {a b c} ha:=by
    rw [← Stage.Obj.Hom.ker_eq_bot]
    apply Stage.Obj.Cut.ext;intro x
    obtain ⟨x,rfl⟩:=P.at_surj h a b x
    rw [Stage.Obj.Hom.mem_ker,trim_at,at_zero,Cut.mem_bot,at_zero,
      ← HX.Obj.Sub.mem_back,left_back P.deep h (sub_nonneg.mpr ha),
      sub_sub_sub_cancel_right]
  surj {a b d} hb x:=by
    obtain ⟨x,rfl⟩:=P.at_surj h a d x
    exact ⟨_,P.cap_at h hb _⟩
  exact {a b c} hab hbc:=by
    apply Stage.Obj.Cut.ext;intro x
    rw [Stage.Obj.Hom.mem_range,Stage.Obj.Hom.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩:=P.at_surj h b c y
      rw [trim_at,cap_at,at_zero]
      exact HX.Obj.roll_mem_rollIm _ _
    · obtain ⟨x,rfl⟩:=P.at_surj h a c x
      rw [cap_at,at_zero,left,HX.Obj.mem_rollIm]
      rintro ⟨x,rfl⟩
      exact ⟨_,P.trim_at h hab le_rfl x⟩
  shift s:=P.shift h s
  semi_shift s:=P.semi_shift h s
  shift_zero _ _ _:=rfl
  shift_shift s t {a b c d e f} ha hb hc hd x:=by
    obtain ⟨x,rfl⟩:=P.at_surj h a b x
    rw [shift_at,shift_at,shift_at,HX.Obj.El.roll_roll _
      (cast_nn (sub_nonneg.mpr ha)) (cast_nn (sub_nonneg.mpr hc)),
      ← St.cast_add,show a+s-c+(c+t-e)=a+(s+t)-e by abel]
abbrev tower:Tower M:=(P.bars h).tower
def Near (a b:ℝ) (z:P.tower h) (x:X.El here):Prop :=
  ∃ hz:z∈(P.tower h).suf a,(P.tower h).see a b ⟨z,hz⟩=P.atBand h a b x
lemma near_pin (a b) (x):∃ z,P.Near h a b z x:=by
  obtain ⟨z,e⟩:=(P.tower h).surj a b (P.atBand h a b x)
  exact ⟨z,z.property,e⟩
lemma near_of_mem {z} (hz:z∈(P.tower h).suf a) (b) :
    ∃ x,P.Near h a b z x:=by
  obtain ⟨x,e⟩:=P.at_surj h a b ((P.tower h).see a b ⟨z,hz⟩)
  exact ⟨x,hz,e.symm⟩
namespace Near
variable {P h} {z z':P.tower h} {x x':X.El here}
local instance nearGroup:AddCommGroup (P.tower h).α:=(P.tower h).group
lemma mem (hz:P.Near h a b z x):z∈(P.tower h).suf a:=hz.choose
lemma close (hz:P.Near h a b z x) (hz':P.Near h a b z' x) :
    z - z'∈(P.tower h).suf b :=
  ((P.tower h).see_eq_see ..).mp (hz.choose_spec.trans hz'.choose_spec.symm)
lemma add (hz:P.Near h a b z x) (hz':P.Near h a b z' x') :
    P.Near h a b (z+z') (x+x'):=by
  refine ⟨add_mem hz.mem hz'.mem, ?_⟩
  rw [map_add, ← hz.choose_spec, ← hz'.choose_spec, ← map_add]
  rfl
lemma sub (hz:P.Near h a b z x) (hz':P.Near h a b z' x') :
    P.Near h a b (z - z') (x - x'):=by
  refine ⟨sub_mem hz.mem hz'.mem, ?_⟩
  rw [map_sub, ← hz.choose_spec, ← hz'.choose_spec, ← map_sub]
  rfl
lemma cap (hz:P.Near h a b z x) (hb:d≤b) :
    P.Near h a d z x:=by
  refine ⟨hz.mem,(((P.bars h).witness.trim le_rfl hb ⟨z,hz.mem⟩)).symm.trans ?_⟩
  exact (congrArg _ hz.choose_spec).trans (P.cap_at h hb _)
lemma roll (hz:P.Near h a b z x) (hd:0≤d) :
    P.Near h a b ((P.tower h).roll d z) (x.roll (G.ofReal d)):=by
  have ha:a≤a+d:=by simpa
  have hb:b≤b+d:=by simpa
  refine ⟨(P.tower h).anti ha ((P.tower h).roll_mem d hz.mem),
    ((P.bars h).witness.shift d ha hb ⟨z,hz.mem⟩).symm.trans ?_⟩
  exact (congrArg _ hz.choose_spec).trans (by simpa using! P.shift_at h d ha hb x)
end OAI.NumberTheory.RFS.RC.Heating.Vessel.Near
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls]
variable {X Y Z:H.Obj} {B:G.R} {D:Stage} {M:D.Motion}
variable {a b c d:ℝ}
structure Window (X:H.Obj) where
  a:G.R
  b:G.R
namespace Window
open HX.Obj
variable (w:Window X) (z:Window Y) {o:Obs G}
def p:(HX.Hom X ((X.rollIm w.b).quo)):=(X.rollIm w.b).proj
def room:=w.p.image (X.rollIm w.a)
abbrev cell:=w.room.obj
def put (x:X.El o):w.cell.El o :=
  HX.Obj.Sub.inObj (w.p (x.roll w.a)) (w.p.mem_image_of_mem (roll_mem_rollIm ..))
lemma inc_put (x:X.El o) :
    w.room.inc (w.put x)=w.p (x.roll w.a) :=
  HX.Obj.Sub.inc_inObj ..
def entrance:X.El o →+ w.cell.El o where
  toFun:=w.put
  map_zero':=by
    apply w.room.inc_injective
    simp [inc_put]
  map_add':=by
    intro x y
    apply w.room.inc_injective
    simp [inc_put]
lemma onto (y:w.cell.El o):∃ x,w.put x=y:=by
  obtain ⟨x,hx,e⟩:=Hom.mem_image.mp (w.room.inc_mem y)
  obtain ⟨x,rfl⟩:=mem_rollIm.mp hx
  exact ⟨x,w.room.inc_injective ((w.inc_put x).trans e)⟩
def den:=(X.rollIm w.b).back w.a
lemma put_zero (x:X.El o):w.put x=0↔((w.den).contains x):=by
  rw [← w.room.inc_eq_zero,w.inc_put,p,HX.Obj.Sub.proj_eq_zero,den,HX.Obj.Sub.mem_back]
def push (U:X.Sub):w.cell.Sub :=
  w.room.inc.preimage (w.p.image (U.roll w.a))
def pull (V:w.cell.Sub):X.Sub :=
  (w.p.preimage (w.room.inc.image V)).back w.a
lemma mem_push {U:X.Sub} (y:w.cell.El o) :
    ((w.push U).contains y) ↔ ∃ x,(U).contains x∧w.put x=y:=by
  rw [push,Hom.mem_preimage,Hom.mem_image]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨x,hx',rfl⟩:=HX.Obj.Sub.mem_roll.mp hx
    exact ⟨x,hx',w.room.inc_injective ((w.inc_put x).trans e)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,U.roll_mem_roll w.a hx,(w.inc_put x).symm⟩
lemma mem_pull {V:w.cell.Sub} (x:X.El o) :
    ((w.pull V).contains x)↔((V).contains (w.put x)):=by
  rw [pull,HX.Obj.Sub.mem_back,Hom.mem_preimage,Hom.mem_image, ← w.inc_put]
  simp
lemma push_pull (V:w.cell.Sub):w.push (w.pull V)=V:=by
  apply HX.Obj.Sub.ext;intro y
  rw [mem_push]
  obtain ⟨x,rfl⟩:=w.onto y
  simp_rw [w.mem_pull]
  exact ⟨fun ⟨_,h,e⟩=>e ▸ h,fun h=>⟨x,h,rfl⟩⟩
lemma push_dim (U:X.Sub):(w.push U).dim=U.leak w.den:=by
  have le:w.p.image (U.roll w.a)≤w.room:=w.p.image_mono (U.roll_le_rollIm w.a)
  rw [push, ← w.room.inc_injective.dim_image,Hom.image_preimage,w.room.inc_range,
    inf_eq_right.mpr le, ← HX.Obj.Sub.leak_bot,Hom.leak_image,Hom.preimage_bot,p,
    HX.Obj.Sub.proj_ker,HX.Obj.Sub.leak_roll,den]
lemma cell_dim:w.cell.dim=(⊤ : X.Sub).leak w.den:=by
  have:w.push ⊤ = ⊤ := by
    apply HX.Obj.Sub.ext;intro y;simp [w.mem_push,w.onto]
  rw [← w.push_dim,this,HX.Obj.Sub.dim_top]
lemma trim (f:(HX.Hom X Y)) (ha:z.a≤w.a) (hb:z.b≤w.b) (hz:0≤z.a) :
    ∃ g:(HX.Hom w.cell z.cell), ∀ {s} (x:X.El s),
      g (w.put x)=z.put ((f x).roll (w.a-z.a)):=by
  have le:f.image (X.rollIm w.b)≤Y.rollIm z.b:=by
    rw [f.image_rollIm]
    exact (f.range.roll_le_rollIm _).trans (Y.rollIm_anti hb)
  let f':=f.quoMap _ _ le
  have diag {s} (x:X.El s) :
      f' (w.room.inc (w.put x))=z.room.inc (z.put ((f x).roll (w.a-z.a))):=by
    rw [w.inc_put,z.inc_put,p,p,f.quoMap_proj,Hom.apply_roll,
      El.roll_roll _ (sub_nonneg.mpr ha) hz,sub_add_cancel]
  have le':f'.image w.room≤z.room:=by
    intro s y hy
    obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
    obtain ⟨x,rfl⟩:=HX.Obj.Sub.exists_inc hx
    obtain ⟨x,rfl⟩:=w.onto x
    rw [diag]
    exact z.room.inc_mem _
  refine ⟨f'.subMap _ _ le',fun {s} x=>z.room.inc_injective ?_⟩
  rw [Hom.inc_subMap,diag]
end OAI.NumberTheory.RFS.RC.Heating.Window
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
variable {read:∀ X:H.Obj,X.Sub→X.Sub→G.R}
  {P:Heat H B read M} {X Y Z:H.Obj} {x y z:Tower M}
namespace Heat.Link
variable {l:P.Link X x} {m:P.Link Y y}
  {R:X.Sub} {r:x.Sub} {V:X.Sub} {S:Y.Sub} {s:y.Sub}
namespace Models
lemma sg (h:l.Models R r) (k:Brief V) :
    (l.lat (R⊔V)).sg=r.sg⊓l.base.sg⊔(l.lat V).sg:=by
  simpa using h brief_top k
lemma mem (h:l.Models R r) (k:Brief V) {u} (b:u∈l.base) (e:u∈r) :
    u∈l.lat (R⊔V):=by
  rw [← Lat.mem_sg,h.sg k]
  exact AddSubgroup.mem_sup_left ⟨e,b⟩
lemma cut (h:l.Models R r) (k:Brief V) :
    (l.lat (R⊔V)).cut l.base (l.lat V)=r.cut l.base (l.lat V):=by
  apply Stage.Obj.Cut.ext;intro x
  rw [Lat.mem_cut,Sub.mem_cut]
  constructor
  · rintro ⟨⟨u,b⟩,e,rfl⟩
    change u∈_ at e
    rw [← Lat.mem_sg,h.sg k] at e
    obtain ⟨y,⟨r,hy⟩,z,hz,rfl⟩:=AddSubgroup.mem_sup.mp e
    refine ⟨⟨y,hy⟩,r,Eq.symm <| (Lat.cls_eq_cls ..).mpr ?_⟩
    simpa using hz
  · rintro ⟨u,e,rfl⟩
    exact ⟨u,h.mem k u.property e,rfl⟩
lemma base_idx (h:l.Models R r) (k:Brief V) :
    HasSt (read X (R⊔V) V) (r.idx l.base (l.lat V)):=by
  have b:Brief (R⊔V):=k.mono le_sup_right
  rw [r.idx_of_le (l.lat_le_base k), ← h.cut k,Lat.len_cut,
    inf_eq_right.mpr (l.lat_le_base b),mul_div_cancel_left₀ _ M.pos.ne']
  exact l.lat_st b k
lemma of_all (h:l.Models R r) {u} (t:∀ W,Brief W→u∈l.lat (R⊔W)) :
    u∈r:=by
  apply r.closed
  intro a
  obtain ⟨d,e,hd⟩:=((l.base.ev_down_le (x.tail a)).and (Filter.eventually_ge_atTop 0)).exists
  have k:=brief_rollIm X (HasSt.ofReal G d).bdd
  have m:=t _ k
  rw [← Lat.mem_sg,h.sg k,l.base_down hd] at m
  obtain ⟨y,⟨hy,-⟩,z,hz,rfl⟩:=AddSubgroup.mem_sup.mp m
  exact ⟨y,hy,by rw [add_sub_cancel_left];exact e hz⟩
lemma carries (h:l.Models R r) (g:m.Models S s)
    {f:(HX.Hom X Y)} (p:f.image R≤S):(l.map m f).Carries r s:=by
  intro u hu
  obtain ⟨d,k⟩:=(l.base.ev_mem_down u).exists
  obtain ⟨w,b,rfl⟩:=Lat.mem_down.mp k
  rw [Sub.roll_mem] at hu
  rw [Tower.Hom.map_roll,Sub.roll_mem]
  apply g.of_all
  intro W hw
  have j:=hw.preimage f
  refine l.sends_lat m f (j.mono (show f.preimage W≤R⊔_ from le_sup_right))
    (hw.mono le_sup_right) ?_ (h.mem j b hu)
  rw [HX.Hom.image_sup]
  exact sup_le_sup p (HX.Hom.image_le.mpr le_rfl)
lemma mono (h:l.Models R r) {R' r'} (g:l.Models R' r') (e:R≤R'):r≤r':=by
  have t:=h.carries g (f:=HX.Hom.id X)
    (HX.Hom.image_le.mpr (fun _ _ hx=>HX.Hom.mem_preimage.mpr (by simpa using e hx)))
  rw [l.map_id] at t
  exact t
lemma unique (h:l.Models R r) {r'} (g:l.Models R r'):r=r' :=
  le_antisymm (h.mono g le_rfl) (g.mono h le_rfl)
end Models
lemma models_bot (l:P.Link X x):l.Models ⊥ ⊥ := by
  intro U V _ _
  rw [bot_inf_eq,bot_sup_eq]
  change _ = ⊥ ⊓ _⊔_
  simp
lemma models_top (l:P.Link X x):l.Models ⊤ ⊤ := by
  intro U V h k
  rw [top_inf_eq,l.lat_sup h k]
  change _ = ⊤ ⊓ _⊔_
  rw [top_inf_eq]
  rfl
end OAI.NumberTheory.RFS.RC.Heat.Link
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE→leQ30
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→eq30
open OAI.NumberTheory.RankCircuits.NSA renaming Legal→Lg,legal_fun→lF,plot_fun→pF,legal_all→lA,plot_proof→pP
namespace OAI.NumberTheory.RankCircuits.NSA
private alias Plot.a:=Plot.app
private alias Legal.m:=Legal.map
section
variable {A:Sort*}{B:A->Type*}{C:∀ a,B a->Type*}
 {S T U:Space}[Law A S][∀ a,Law (B a) T][∀ a b,Law (C a b) U]
private lemma a3 {f:∀ i x,C i x}{u:∀ i,B i}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f i (u i)):=
 lF fun _ _ h=>(hf.m h).a (hu.m h)
end
section
variable {A:Sort*}{B:Type*}{C:B->Type*}
 {S T U:Space}[Law A S][Law B T][∀ b,Law (C b) U]
private lemma c3 {f:∀ x,C x}{u:A->B}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f (u i)):=
 lF fun _ _ h=>hf.m (hu.m h)
end
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits
open HX.Obj renaming legal_prod → oP
section
namespace NSA
open HX HX.Obj
namespace Guide30
variable {G:Scale}{κH:HX.Sig G}{H:HX G κH}{P:NSA.Obj.{3}}
lemma pg [H.Wealth] {X Y:P->H.Obj}{f:∀ i,Hom (X i) (Y i)}
 (x:Petit X)(y:Petit Y)(k:Petit f):Richly (fun i=>(f i).graph):=by
 refine Sub.rich_petit ⟨a3 (c3 (oP (C:=H)) x.legal) y.legal,(x.small.and y.small).mp ?_⟩
  ⟨lF fun _ _ h=>k.legal.m h,(x.small.and (y.small.and k.small)).mp ?_⟩
 ·intro i j e;rw [eq_of_heq e.1,eq_of_heq e.2]
 ·rintro i j ⟨a,b,c⟩
  exact (show ∀ {U V U' V':H.Obj}{u:Hom U V}{v:Hom U' V'},U=U'->V=V'->u≍v->u.graph≍v.graph from
   by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq a) (eq_of_heq b) c
lemma pt3 {A B:Type*}{D:A→B→Type*}{E:∀ x y,D x y→Type*}
 {S T U V:Space}[Law A S][Law B T][∀ x y,Law (D x y) U][∀ x y z,Law (E x y z) V]
 {f:∀ x y z,E x y z}{x:P→A}{y:P→B}{z:∀ i,D (x i) (y i)}
 (h:Lg f)(a:Petit x)(b:Petit y)(c:Petit z):Petit (fun i=>f (x i) (y i) (z i)):=by
 refine ⟨lF fun _ _ j=>((h.m (a.legal.m j)).a (b.legal.m j)).a (c.legal.m j),
  (a.small.and (b.small.and c.small)).mp ?_⟩
 rintro i j ⟨u,v,w⟩
 exact (show ∀ {i j:A}{s t:B}{p:D i s}{q:D j t},i=j→s=t→p≍q→f i s p≍f j t q from
  by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq u) (eq_of_heq v) w
lemma pt2 {A B:Type*}{S T:Space}[Law A S][Law B T]{f:P→A→B}{x:P→A}
 (a:Petit f)(b:Petit x):Petit (fun i=>f i (x i)):=
 ⟨a3 a.legal b.legal,(a.small.and b.small).mp fun i j e=>by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
lemma wayAt {A B:Type*} {D:A→B→Type*}
  {S T U:Space} [Law A S] [Law B T] [∀ x y,Law (D x y) U]
  {x:P→HPrime→A} {y:P→HPrime→B} {f:∀ i p,D (x i p) (y i p)} {p:P→HPrime}
  (a:Petit x) (b:Petit y) (c:Petit f) (k:Petit p):Petit (fun i=>f i (p i)):=by
 refine ⟨lF fun _ _ j=>(c.legal.m j).a (k.legal.m j),
  (a.small.and (b.small.and (c.small.and k.small))).mp ?_⟩
 rintro i j ⟨u,v,w,e⟩
 rw [eq_of_heq e]
 exact (show ∀ {X Y:HPrime→A}{V W:HPrime→B}{i:∀ p,D (X p) (V p)}{j:∀ p,D (Y p) (W p)},
  X=Y→V=W→i≍j→∀ p,i p≍j p from
   by rintro _ _ _ _ _ _ rfl rfl h;rw [eq_of_heq h];intros;rfl) (eq_of_heq u) (eq_of_heq v) w _
lemma total {s:HFinset hPrimes} [G.Light s] {f:P→HPrime→G.R}
 (hf:∀ (J:NSA.Obj.{3}) (r:J→P),IsInternal r→∀ k:J→HPrime,Petit k→TwoWay (fun j=>f (r j) (k j))):
 TwoWay (fun i=>Scale.sumOn s (f i)):=by
 have:HMeasure.SlimSupport (HMeasure.count s):=Scale.count_slim G s
 exact Mask.reval_twoway (D:=fun _:P=>hPrimes) (μ:=fun _=>HMeasure.count s) (f:=f)
  (Petit.of_knotted (Knotted.const _) (lF fun _ _ _=>(lA _).plot))
  (Petit.of_knotted (Knotted.const _) (lF fun _ _ _=>(lA _).plot)) hf
end Guide30
end NSA
end
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits
namespace NSA
private lemma Plot.r3 {I:Probe} {α:I→Sort _} {S:Space} [∀ i,Law (α i) S] {x:∀ i,α i}
    (h:Plot x) {J:Probe} (r:Arr J I):Plot (fun j=>x (r j)):=h.reindex r
end NSA
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
variable {G g h:Scale} {x y:G.R}
private lemma mod_le30 (p:0≤x) (b:x≤y) (m:g.Mod y):g.Mod x:=by
 apply Grow.trans _ m
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Scale.R.val_le.mpr p)]
 exact (Scale.R.val_le.mpr b).trans (le_abs_self _)
private lemma mod_between30 (p:x≤y) (u:g.Mod x) (v:g.Mod (max y.val 0)):g.Mod y:=by
 rcases le_total 0 y with l|l
 · rw [max_eq_left (show (0:Hy ℝ)≤y.val from l)] at v
   exact v
 · have e:g.Mod (-y).val:=mod_le30 (neg_nonneg.mpr l) (neg_le_neg p) u.neg
   simpa only [neg_neg] using (show g.Mod (- -y).val from e.neg)
private lemma mod_res30 {a:Hy ℝ} (m:g.Mod a) (u:g≤G):g.Mod (G.res a):=by
 have p:G.Tiny (a-(G.res a).val):=Scale.res_approx (m.mono u)
 simpa only [sub_sub_cancel] using m.sub (p.mono u).mod
private lemma nn_res30 (G:Scale) {a:Hy ℝ} (e:0≤a):0≤G.res a:=by
 by_cases m:G.Mod a
 · rw [← G.res_zero,Scale.res_le_iff G.mod_zero m]
   exact AlmostLE.of_le e
 · rw [Scale.res_of_not_mod m]
private lemma mod_rate30 {x y k:G.R} (p:0≤k) (b:k≤G.res h.v)
   (m:g.Mod y) (t:|x|≤k*y) (d:g≤h) (u:h≤G):h.Mod x:=by
 have a:=mod_le30 p b (mod_res30 (Scale.le_def.mp (le_refl h)) u)
 apply Grow.trans _ (a.mul (m.mono d))
 exact Grow.of_abs_le ((Scale.R.val_le.mpr t).trans (le_abs_self _))
private lemma ae_sub30 {a b:G.R} (r:AlmostEq h.v a.val b.val):
   AlmostEq h.v (b-a).val (0:G.R).val:=by
 simpa only [AlmostEq,Scale.R.val_sub,Scale.R.val_zero,sub_zero] using r.symm
private lemma al_after30 {a b c:G.R} (p:AlmostLE h.v a.val (b+c).val)
   (q:AlmostEq h.v b.val (0:G.R).val):AlmostLE h.v a.val c.val:=by
 have u:=q.le.add (AlmostLE.refl (g:=h.v) c.val)
 rw [Scale.R.val_zero,zero_add] at u
 exact p.trans u
private lemma al_before30 {a b c:G.R} (p:AlmostLE h.v a.val (b+c).val)
   (q:AlmostEq h.v c.val (0:G.R).val):AlmostLE h.v a.val b.val:=by
 have u:=(AlmostLE.refl (g:=h.v) b.val).add q.le
 rw [Scale.R.val_zero,add_zero] at u
 exact p.trans u
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Roof
variable {G:Scale}
structure Speed (t:Roof G) where
 rate:G.R
 nonneg:0≤rate
 le:rate≤G.res t.h.v
def fast (t:Roof G):t.Speed:=⟨G.res t.h.v,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le,le_rfl⟩
variable {t:Roof G}
@[simp] theorem rate_fast:t.fast.rate=G.res t.h.v:=rfl
namespace Speed
instance:Law t.Speed (Space.witness (internalSpace Dyn.{0})):=Law.pull rate
instance:AllLegal t.Speed:=⟨fun k=>legal_all k.rate⟩
lemma legal_rate:Legal (@rate G t):=legal_fun (fun _ _ h=>h)
lemma legal_mk:Legal (@mk G t):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 b hb=>?_
 exact (hI0.r3 rI1).r3 rI2
end Speed
end Roof
namespace Curve.Bundle
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma prodObj30 {I:NSA.Obj.{0}} {A B:I→H.Obj} (a:Legal A) (b:Legal B):
   Legal (fun i=>HX.Obj.prod (A i) (B i)):=
 legal_fun fun _ _ u=>(Obj.legal_prod.map (a.map u)).app (b.map u)
private lemma prodHom30 {I:NSA.Obj.{0}} {A B C D:I→H.Obj} {f:∀ i,HX.Hom (A i) (B i)}
   {g:∀ i,HX.Hom (C i) (D i)} (a:Legal A) (b:Legal B) (c:Legal C) (d:Legal D)
   (p:Legal f) (q:Legal g):Legal (fun i=>(f i).prod (g i)):=
 legal_fun fun _ _ u=>(((((Hom.legal_prod.map (a.map u)).app (b.map u)).app
   (c.map u)).app (d.map u)).app (p.map u)).app (q.map u)
private lemma sumPlot30 {I:Probe} {s:HFinset hPrimes} [G.Light s]
   {f:I→HPrime→G.R} (l:Plot f):Plot (fun i=>Scale.sumOn s (f i)):=
 (((Scale.legal_sumOn.map (legal_all hPrimes).plot).app (legal_all s).plot).app (plot_proof _)).app l
private lemma prodPlot30 {I:Probe} {A B:I→HPrime→H.Obj} (a:Plot A) (b:Plot B):
   Plot (fun i p=>HX.Obj.prod (A i p) (B i p)):=
 plot_fun fun _ r _ c=>(Obj.legal_prod.map ((a.r3 r).app c)).app ((b.r3 r).app c)
end
section
variable {g h:Scale} {a b c d e f u v w:Hy ℝ}
private lemma shift30 (k:AlmostLE g.v a b) (s:c-d≤a-b):AlmostLE g.v c d:=by
 apply Grow.trans_much _ k
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max s le_rfl
private lemma shiftEq30 (k:AlmostEq g.v a b) (s:c-d=a-b):AlmostEq g.v c d:=by
 unfold AlmostEq
 rw [s]
 exact k
private lemma bounds30 (k:AlmostLE h.v a b) (l:g≤h):AlmostLE g.v a b:=
 Scale.Tiny.mono k l
private lemma squeeze30 (k:AlmostLE g.v a b) (l:AlmostLE g.v b c)
   (ha:g.Mod a) (hc:g.Mod c):g.Mod b:=by
 have r:=ha.sub (Scale.Tiny.mod k)
 have s:=hc.add (Scale.Tiny.mod l)
 apply (Grow.of_abs_le _).trans (r.abs.add s.abs)
 rw [abs_of_nonneg (add_nonneg (abs_nonneg (a-max (a-b) 0)) (abs_nonneg (c+max (b-c) 0)))]
 apply abs_le.mpr
 have u:=le_abs_self (c+max (b-c) 0)
 have v:=neg_le_abs (a - max (a-b) 0)
 constructor <;> linarith [le_max_left (a-b) 0,le_max_left (b-c) 0,
   abs_nonneg (a-max (a-b) 0),abs_nonneg (c+max (b-c) 0)]
private lemma splice30 (x:AlmostLE g.v (a-u) c)
   (y:AlmostLE g.v (c+b) (d+e)) (z:AlmostLE g.v d f):
   AlmostLE g.v (a+b) (f+e+u):=by
 apply shift30 ((x.add y).add z)
 exact le_of_eq (by ring)
private lemma spliceFee30 (x:AlmostLE g.v (a-u) c)
   (y:AlmostLE g.v (c+b+w) (d+e)) (z:AlmostLE g.v d f):
   AlmostLE g.v (a+b+w) (f+e+u):=by
 apply shift30 ((x.add y).add z)
 exact le_of_eq (by ring)
private lemma fuse30 (x:AlmostLE g.v a (0+b+c)) (y:AlmostEq g.v c (d+e)) (z:AlmostEq g.v d 0):
   AlmostLE g.v (u-b) (u-a+e):=by
 apply shift30 ((x.add y.le).add z.le)
 exact le_of_eq (by ring)
private lemma zeroMod30 (h0:AlmostEq g.v a 0) (s:g≤h):h.Mod a:=by
 rw [AlmostEq,sub_zero] at h0
 exact (Scale.Tiny.mod h0).mono s
private lemma downEq30 (k:AlmostEq h.v a b) (l:g≤h):AlmostEq g.v a b:=
 Scale.Tiny.mono k l
private lemma upMod30 (x:AlmostLE g.v a b) (n:0≤a) (m:g.Mod b):g.Mod a:=
 squeeze30 (.of_le n) x g.mod_zero m
private lemma inv30 (x:AlmostEq g.v (a-b) (c-d)):AlmostEq g.v c (a+d-b):=by
 apply shiftEq30 x.symm
 ring
private lemma combine30 (x:AlmostEq g.v a (b+c)) (y:AlmostEq g.v d (e+f)):
   AlmostEq g.v (a-d) (b-e+(c-f)):=by
 rw [show b-e+(c-f)=b+c-(e+f) by ring]
 exact x.sub y
end
section
variable {s r h G:Scale} {x y a b c d f u v w p q:Hy ℝ}
private lemma degreeMod30 (m:r≤h) (t:r.Mod p) (j:r.Mod a) (k:r.Mod b)
   (low:AlmostLE h.v (a+y) (x+b+p)) (hi:AlmostLE h.v (x+0) (0+y+p)):
   r.Mod x↔r.Mod y:=by
 have l:=bounds30 low m
 have u:=bounds30 hi m
 constructor
 · intro e
   exact squeeze30 (shift30 u (le_of_eq (by ring))) (shift30 l (le_of_eq (by ring)))
     (e.sub t) (((e.add k).add t).sub j)
 · intro e
   exact squeeze30 (shift30 l (le_of_eq (by ring))) (shift30 u (le_of_eq (by ring)))
     (((j.add e).sub k).sub t) (e.add t)
private lemma degree30 (m:s≤r) (hp:AlmostEq s.v p 0) (hv:AlmostEq s.v a (b-f))
   (l:AlmostLE r.v (a+y+c) (x+b+p)) (k:AlmostLE r.v (x+0+d) (0+y+p))
   (hc:f-u=c) (hd:u≤d):AlmostEq s.v x (y-u):=by
 apply AlmostLE.antisymm
 · apply shift30 ((bounds30 k m).add hp.le)
   linarith only [hd]
 · apply shift30 (((bounds30 l m).add hp.le).add hv.symm.le)
   linarith only [hc]
private lemma vol30 (m:s≤r) (hp:AlmostEq s.v p 0)
   (l:AlmostLE r.v (a+0+f) (0+b+p)) (u:AlmostLE s.v b (a+f)):
   AlmostEq s.v a (b-f):=by
 exact AlmostLE.antisymm (shift30 ((bounds30 l m).add hp.le) (le_of_eq (by ring)))
   (shift30 u (le_of_eq (by ring)))
private lemma rebate30 (k:r≤h) (m:r.Mod c) (n:r.Mod d) (u1:r.Tiny u) (u2:r.Tiny v)
   (l:AlmostLE h.v (x+y+b) w) (z:a-b≤c*(d*(u+v))):AlmostLE r.v (x+y+a) w:=by
 have j:r.Tiny (c*(d*(u+v))):=by
   rw [mul_comm c,mul_comm d]
   exact ((u1.add u2).mul_mod n).mul_mod m
 have j':AlmostEq r.v (c*(d*(u+v))) 0:=by rw [AlmostEq,sub_zero];exact j
 apply shift30 ((bounds30 l k).add j'.le)
 linarith only [z]
private lemma mark30 (m:r.Mod (max x 0)) (k:r.Mod y):r.Mod (max (x+y) 0):=by
 apply (Grow.of_abs_le _).trans (m.add k.abs)
 rw [abs_of_nonneg (le_max_right _ _)]
 apply le_trans _ (le_abs_self _)
 exact max_le (add_le_add (le_max_left _ _) (le_abs_self _))
   (add_nonneg (le_max_right _ _) (abs_nonneg _))
private lemma close30 (m:r<h) (k:h≤G) (p:0≤x)
   (u:r.Mod a) (v:r.Mod b) (j:r.Mod (max c 0))
   (e:a=c-(G.res h.v).val*x-b):r.Tiny x:=by
 have t:G.Mod h.v:=k
 have n:0≤G.res h.v:=by
   rw [← G.res_zero,Scale.res_le_iff G.mod_zero t]
   exact .of_le (zero_le_two.trans h.two_le)
 have z:r.Mod ((G.res h.v).val*x):=by
   refine (Grow.of_abs_le ?_).trans ((j.sub u).sub v)
   rw [abs_of_nonneg (mul_nonneg (Scale.R.val_le.mpr n) p)]
   exact le_trans (by linarith only [e,le_max_left c 0]) (le_abs_self _)
 intro l
 have b':=(Grow.mul (Grow.refl (G.res h.v).val) l).trans z
 rw [mul_one] at b'
 apply Scale.lt_def.mp m
 have o:=(show G.Tiny _ from Scale.res_approx t).mono (m.le.trans k)
 simpa only [Scale.Mod,sub_add_cancel] using o.mod.add (show r.Mod _ from b')
end
section
variable {G g:Scale} {a b c d e f x y r s m n:G.R}
private lemma gap30 (u:AlmostLE g.v (a+b+r).val (c+d).val)
   (l:AlmostLE g.v (e+0+s).val (0+f).val) (p:0≤r) (q:0 ≤  s)
   (i:c-x ≤ m) (j:f-y≤n):
   AlmostLE g.v ((b-x-n)-(m-(e-y))).val (d-a).val:=by
 apply shift30 (u.add l)
 have h:((b-x-n)-(m-(e-y)))-(d-a)≤(a+b+r+(e+0+s))-(c+d+(0+f)):=by
   linarith only [p,q,i,j]
 simpa only [Scale.R.val_sub,Scale.R.val_add] using Scale.R.val_le.mpr h
end
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable (a b)
def score (U V:X.Sub) (k:t.Speed):G.R:=
 a.mark V - k.rate*U.delta V
lemma legal_score:Legal (@score G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have a:=(((p2.r3 r3).r3 r4).r3 r5)
 have u:=((p3.r3 r4).r3 r5)
 have v:=(p4.r3 r5)
 have k:=p5
 have m:=(((legal_mark.map x).app y).app a).app v
 have n:=((Sub.legal_delta.map x).app u).app v
 exact (Scale.legal_sub.map m).app ((Scale.legal_mul.map (Roof.Speed.legal_rate.map k)).app n)
open Classical in
def clip (U:X.Sub) (k:t.Speed):G.R:=
 if h:∃ V,∀ V',a.score U V' k≤a.score U V k
 then a.score U h.choose k else 0
def d (U:X.Sub) (k:t.Speed:=t.fast):G.R:=
 a.clip U k - a.clip ⊥ k
def vol (k:t.Speed:=t.fast):G.R:=a.d ⊤ k
def pole (f:HX.Hom X Y) (k:t.Speed:=t.fast):G.R:=
 a.vol k - (Curve.Bundle.prod a b).d f.graph k
@[simp] theorem d_bot (k:t.Speed:=t.fast):a.d ⊥ k=0:=sub_self _
@[simp] theorem d_top (k:t.Speed:=t.fast):a.d ⊤ k=a.vol k:=rfl
def Best (U V:X.Sub) (k:t.Speed):Prop:=
 ∀ V',a.score U V' k≤a.score U V k
lemma Best.clip {a:W.Bundle X X'} {k:t.Speed} {U V:X.Sub} (h:a.Best U V k):
   a.clip U k=a.mark V - k.rate*U.delta V:=by
 have e:∃ V,∀ V',a.score U V' k≤a.score U V k:=⟨V,h⟩
 rw [Bundle.clip,dite_eq_left e]
 exact le_antisymm (h _) (e.choose_spec V)
section
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
 {x:∀ i,W.Bundle (A i) (B i)} {U V:∀ i,(A i).Sub}
 {k:I→t.Speed}
lemma reward_score (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (v:Richly V) (s:Petit k):
   Reward (fun i=>(x i).score (U i) (V i) (k i)):=by
 have:=W.fertile
 unfold score
 have p:Petit (fun i=>(k i).rate):=by
   refine ⟨legal_fun fun _ _ w=>Roof.Speed.legal_rate.map (s.legal.map w),s.small.mp ?_⟩
   exact fun _ _ e=>heq_of_eq (congrArg Roof.Speed.rate (eq_of_heq e))
 exact (reward_mark h b l v).sub_penalty
   ((((Sub.twoway_leak h u v).add (Sub.twoway_leak h v u)).mul_left p.global).penalty)
end
variable [C.Compact]
lemma exists_best_family {I:NSA.Obj} [Testable I]
   {X:I→C.Obj} {X':I→HPrime→H.Obj} (a:∀ i,W.Bundle (X i) (X' i))
   (U:∀ i,(X i).Sub) (k:I→t.Speed)
   (hx:Legal X:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hx':Legal X':=by first | assumption | exact legal_fun fun _ _ _=>Legal.plot (by assumption))
   (ha:Legal a:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hu:Legal U:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hk:Legal k:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   ∃ V:∀ i,(X i).Sub,Legal V∧∀ i,(a i).Best (U i) (V i) (k i):=
 (stocked_sub X hx).max (fun i V=>(a i).score (U i) V (k i))
   (fun _ r hr _ v=>reward_score (hx.petit.pull r hr) (hx'.petit.pull r hr)
     (ha.petit.pull r hr) (Sub.rich_petit (hx.petit.pull r hr) (hu.petit.pull r hr)) v (hk.petit.pull r hr))
lemma best (U:X.Sub) (k:t.Speed):∃ V,a.Best U V k:=by
 have:=a.legal_hot
 obtain ⟨V,_,h⟩:=exists_best_family (fun _:fixed Unit=>a) (fun _=>U) (fun _=>k)
 exact ⟨_,h (std ())⟩
lemma legal_clip:Legal (@clip G _ C _ H t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun SI3 rI3 oI3 hI3=>?_
 refine plot_fun fun I rI4 k hk=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 (rI3 (rI4 i₀))))
 have hx:Plot X:=((((hI0.r3 rI1).r3 rI2).r3 rI3).r3 rI4)
 let X':=fun i₀:I=>oI1 (rI2 (rI3 (rI4 i₀)))
 have hx':Plot X':=(((hI1.r3 rI2).r3 rI3).r3 rI4)
 let a:=fun i₀:I=>oI2 (rI3 (rI4 i₀))
 have ha:Plot a:=((hI2.r3 rI3).r3 rI4)
 let U:=fun i₀:I=>oI3 (rI4 i₀)
 have hu:Plot U:=(hI3.r3 rI4)
 obtain ⟨V,hv,h⟩:=exists_best_family a U k hx.asLegal hx'.asLegal ha.asLegal hu.asLegal hk.asLegal
 rw [show (fun i=>(a i).clip (U i) (k i)) =
   (fun i=>(a i).score (U i) (V i) (k i)) from funext (fun i=>(h i).clip)]
 exact (((((legal_score.map hx).app hx').app ha).app hu).app
   (hv.map (plot_id _))).app hk
lemma legal_d:Legal (@d G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have u:=(p3.r3 r4)
 have k:=p4
 have b:=((legal_clip.map x).app y).app a
 exact (Scale.legal_sub.map ((b.app u).app k)).app ((b.app (Sub.legal_bot.map x)).app k)
lemma legal_vol:Legal (@vol G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have k:=p3
 exact ((((legal_d.map x).app y).app a).app (Sub.legal_top.map x)).app k
lemma legal_pole:Legal (@pole G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>?_
 have x:=(((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have y:=((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have u:=(((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have v:=((((p3.r3 r4).r3 r5).r3 r6).r3 r7)
 have a:=(((p4.r3 r5).r3 r6).r3 r7)
 have b:=((p5.r3 r6).r3 r7)
 have f:=(p6.r3 r7)
 have k:=p7
 have p:=(((((legal_prod.map x).app y).app u).app v).app a).app b
 have j:=((Hom.legal_graph.map x).app y).app f
 have z:=(((legal_vol.map x).app u).app a).app k
 exact (Scale.legal_sub.map z).app (((((legal_d.map ((Obj.legal_prod.map x).app y)).app (prodPlot30 u v)).app p).app j).app k)
lemma le_clip (U V:X.Sub) (k:t.Speed):
   a.mark V - k.rate*U.delta V≤a.clip U k:=by
 obtain ⟨U',h⟩:=a.best U k
 rw [h.clip]
 exact h V
section
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
 {x:∀ i,W.Bundle (A i) (B i)} {U:∀ i,(A i).Sub} {k:I→t.Speed}
lemma minted_sub_petit (h:Petit A):
   Minted (fun i=>(A i).Sub):=by
 obtain ⟨P,r,Y,l,rfl⟩:=h.factor
 exact (minted_sub Y l).pull r (isInternal_arr r)
lemma reward_clip (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (s:Petit k):
   Reward (fun i=>(x i).clip (U i) (k i)):=by
 refine (minted_sub_petit h).stocked.reward
   (fun i V=>(x i).score (U i) V (k i)) (fun i V=>(x i).le_clip ..) ?_ (fun _ r hr _ v=>
     reward_score (h.pull r hr) (b.pull r hr) (l.pull r hr) (u.pull r hr) v (s.pull r hr))
 intro i
 obtain ⟨V,v⟩:=(x i).best (U i) (k i)
 exact ⟨_,v.clip.symm⟩
lemma reward_d (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (s:Petit k):
   Reward (fun i=>(x i).d (U i) (k i)):=by
 have w:Petit (fun i=>(x i).clip ⊥ (k i)):=by
   refine ⟨legal_fun fun _ _ p=>?_,(h.small.and (b.small.and (l.small.and s.small))).mp ?_⟩
   · have t:=h.legal.map p
     exact ((((legal_clip.map t).app (b.legal.map p)).app (l.legal.map p)).app (Sub.legal_bot.map t)).app (s.legal.map p)
   · rintro i j ⟨a,c,d,e⟩
     have n:(⊥:(A i).Sub) ≍ (⊥:(A j).Sub):=by rw [eq_of_heq a]
     apply heq_of_eq
     congr 1 <;> first | assumption | exact eq_of_heq (by assumption)
 exact (reward_clip h b l u s).sub_penalty w.global.penalty
end
lemma mark_le_clip (U:X.Sub) (k:t.Speed):a.mark U≤a.clip U k:=by
 simpa using a.le_clip U U k
lemma clip_lip (U V:X.Sub) (k:t.Speed):
   |a.clip U k - a.clip V k|≤k.rate*U.delta V:=by
 have aux (U V:X.Sub):a.clip U k - a.clip V k≤k.rate*U.delta V:=by
   obtain ⟨U',h⟩:=a.best U k
   have e:=V.delta_triangle U U'
   rw [V.delta_comm U] at e
   linarith only [a.le_clip V U' k,h.clip,mul_le_mul_of_nonneg_left e k.nonneg]
 have:=aux V U
 rw [V.delta_comm] at this
 exact abs_sub_le_iff.mpr ⟨aux U V,this⟩
lemma d_lip (U V:X.Sub) (k:t.Speed:=t.fast):
   |a.d U k - a.d V k|≤k.rate*U.delta V:=by
 simpa [d] using a.clip_lip U V k
lemma abs_d_le (U:X.Sub) (k:t.Speed:=t.fast):
   |a.d U k|≤k.rate*U.dim:=by simpa using a.d_lip U ⊥ k
variable [W.Sound]
lemma clip_bot_nonneg (k:t.Speed):0≤a.clip ⊥ k:=by simpa only [a.mark_bot] using a.mark_le_clip ⊥ k
lemma clip_upper (U:X.Sub) (k:t.Speed):t.r.Mod (max (a.clip U k) 0):=by
 obtain ⟨V,h⟩:=a.best U k
 rw [h.clip]
 have s:=sub_le_self (a.mark V) (mul_nonneg k.nonneg (U.delta_nonneg V))
 apply (Grow.of_abs_le _).trans (a.mark_upper V)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max (Scale.R.val_le.mpr s) le_rfl
lemma clip_bot_mod (k:t.Speed):t.r.Mod (a.clip ⊥ k):=by
 have u:=a.clip_upper ⊥ k
 have v:(0:Hy ℝ)≤(a.clip ⊥ k).val:=a.clip_bot_nonneg k
 rw [max_eq_left v] at u
 exact u
lemma d_upper (U:X.Sub) (k:t.Speed:=t.fast):t.r.Mod (max (a.d U k) 0):=by
 unfold d
 have s:=sub_le_self (a.clip U k) (a.clip_bot_nonneg k)
 apply (Grow.of_abs_le _).trans (a.clip_upper U k)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max (Scale.R.val_le.mpr s) le_rfl
lemma mod_d (U:X.Sub) (k:t.Speed:=t.fast):t.h.Mod (a.d U k):=by
 exact mod_rate30 k.nonneg k.le (a.mod_sub_dim U) (a.abs_d_le U k) t.gaps.2.1.le t.gaps.2.2.le
lemma mod_vol (k:t.Speed:=t.fast):t.r.Mod (a.vol k):=by
 unfold vol d
 exact (mod_between30 (a.mark_le_clip ⊤ k) a.mark_top (a.clip_upper ⊤ k)).sub (a.clip_bot_mod k)
lemma mod_clip (U:X.Sub) (k:t.Speed):t.h.Mod (a.clip U k):=by
 have h:=a.mod_d U k
 unfold d at h
 have m:t.h.Mod (a.clip U k - a.clip ⊥ k).val:=h
 have v:t.h.Mod ((a.clip U k - a.clip ⊥ k)+a.clip ⊥ k).val:=
   m.add ((a.clip_bot_mod k).mono t.gaps.2.1.le)
 rwa [sub_add_cancel] at v
lemma mod_pole (f:HX.Hom X Y) (k:t.Speed:=t.fast):t.h.Mod (a.pole b f k):=by
 unfold pole
 exact ((a.mod_vol k).mono t.gaps.2.1.le).sub ((Curve.Bundle.prod a b).mod_d f.graph k)
omit [C.Compact] [W.Sound] in
def cap:G.R:=a.clip ⊥ ⟨0,le_rfl,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le⟩
lemma mod_cap:t.r.Mod a.cap:=a.clip_bot_mod _
omit [W.Sound] in
lemma mark_le_cap (U:X.Sub):a.mark U≤a.cap:=by
 unfold cap
 simpa using a.le_clip ⊥ U ⟨0,le_rfl,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le⟩
omit [W.Sound] in
lemma clip_le_cap (U:X.Sub) (k:t.Speed):a.clip U k≤a.cap:=by
 obtain ⟨V,h⟩:=a.best U k
 rw [h.clip]
 exact (sub_le_self _ (mul_nonneg k.nonneg (U.delta_nonneg V))).trans (a.mark_le_cap V)
lemma d_le_cap (U:X.Sub) (k:t.Speed:=t.fast):a.d U k≤a.cap:=
 (sub_le_self _ (a.clip_bot_nonneg k)).trans (a.clip_le_cap U k)
omit [W.Sound] in
lemma legal_cap:Legal (@cap G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>?_
 have x:=((p0.r3 r1).r3 r2)
 have y:=(p1.r3 r2)
 have a:=p2
 exact ((((legal_clip.map x).app y).app a).app (Sub.legal_bot.map x)).app (legal_all _).plot
namespace Best
variable {a} {U V:X.Sub} {k:t.Speed}
lemma affordable (h:a.Best U V k):t.h.Mod (a.mark V):=by
 have p:a.clip U k≤a.mark V:=by
   rw [h.clip]
   exact sub_le_self _ (mul_nonneg k.nonneg (U.delta_nonneg V))
 exact mod_between30 p (a.mod_clip U k) ((a.mark_upper V).mono t.gaps.2.1.le)
set_option maxHeartbeats 850000 in
lemma close (h:a.Best U V t.fast) (hm:t.r.Mod (a.d U)):
   t.r.Tiny (U.delta V):=by
 unfold d at hm
 have p:0≤(U.delta V).val:=U.delta_nonneg V
 exact close30 t.gaps.2.1 t.gaps.2.2.le p hm (a.clip_bot_mod t.fast) (a.mark_upper V)
   (congrArg (fun x:G.R=>(x-a.clip ⊥ t.fast).val) h.clip)
end Best
end Curve.Bundle
end Square
namespace HX.Sizes
open Square.Curve.Bundle
end HX.Sizes
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {d:W.Bundle R R'}
structure Spec (a:W.Bundle X X') (b:W.Bundle Y Y') (p:HPrime)
   (f:HX.Hom X Y) (f':HX.Hom (X' p) (Y' p)):Prop where
 mem:p∈t.primes
 graph:(Curve.Bundle.prod a b).red p f.graph=f'.graph
lemma Spec.unique {f f' g'} (hf:a.Spec b p f f') (hg:a.Spec b p f g'):f'=g':=
 Hom.graph_injective (hf.graph.symm.trans hg.graph)
lemma Spec.congr {f g f' g'} (hf:a.Spec b p f f')
   (h:f=g) (h':f'=g'):a.Spec b p g g':=by rwa [← h,← h']
variable [W.Sound]
namespace Spec
lemma of_le {f f'} (hp:p∈t.primes)
   (h:(Curve.Bundle.prod a b).red p f.graph≤f'.graph):a.Spec b p f f':=
 ⟨hp,Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp,Hom.dim_graph,Hom.dim_graph,a.dim_hot hp])⟩
lemma of_ge {f f'} (hp:p∈t.primes)
   (h:f'.graph≤(Curve.Bundle.prod a b).red p f.graph):a.Spec b p f f':=
 ⟨hp,(Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp,Hom.dim_graph,Hom.dim_graph,
   a.dim_hot hp])).symm⟩
lemma pull {f f'} (hf:b.Spec c p f f') {g g' h h'}
   (hg:a.Arrow b g g') (hh:a.Arrow c h h')
   {U:X.Sub} (e:∀ x:X.El ⊤,(U).contains x→f (g x)=h x)
   {s:Obs G} (x:(X' p).El s) (hx:(a.red p U).contains x):
   f' (g' p x)=h' p x:=by
 have e₀:(g.pair h).image U≤f.graph:=Hom.image_le_iff.mpr (by simpa)
 simpa [hf.graph] using Hom.map_mem ((hg.pair hh).red_maps hf.mem e₀) hx
lemma pair {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec c p g g'):
   a.Spec (Curve.Bundle.prod b c) p (f.pair g) (f'.pair g'):=by
 apply of_le hf.mem
 intro s x hx
 simp [El.ext_iff]
 constructor
 · simpa using hf.pull (a.arrow_fst (Curve.Bundle.prod b c))
     ((b.arrow_fst c).comp (a.arrow_snd (Curve.Bundle.prod b c))) (by simp +contextual [El.ext_iff]) x hx
 · simpa using hg.pull (a.arrow_fst (Curve.Bundle.prod b c))
     ((b.arrow_snd c).comp (a.arrow_snd (Curve.Bundle.prod b c))) (by simp +contextual [El.ext_iff]) x hx
lemma comp_arrow {f f' g g'} (hg:b.Spec c p g g') (hf:a.Arrow b f f'):
   a.Spec c p (g.comp f) (g'.comp (f' p)):=by
 apply of_le hg.mem
 intro s x hx
 simpa using hg.pull (hf.comp (a.arrow_fst c)) (a.arrow_snd c) (by simp) x hx
set_option maxHeartbeats 1200000 in
lemma prod {f f' g g'} (hf:a.Spec b p f f') (hg:c.Spec d p g g'):
   (Curve.Bundle.prod a c).Spec (Curve.Bundle.prod b d) p (f.prod g) (f'.prod g'):=
 (hf.comp_arrow (a.arrow_fst c)).pair (hg.comp_arrow (a.arrow_snd c))
lemma graphOver {f f'} (hf:a.Spec b p f f') (U:X.Sub):
   (Curve.Bundle.prod a b).red p (f.graphOver U)=f'.graphOver (a.red p U):=by
 apply Sub.eq_of_le_of_dim_ge
 · unfold Hom.graphOver
   rw [← hf.graph,← b.red_top hf.mem,← red_prod _ _ hf.mem]
   exact le_inf (red_mono _ hf.mem inf_le_left) (red_mono _ hf.mem inf_le_right)
 · simp [dim_red _ hf.mem]
lemma red_image {f f'} (hf:a.Spec b p f f') (U:X.Sub):
   f'.image (a.red p U)≤b.red p (f.image U):=by
 simpa [hf.graphOver U] using (a.arrow_snd b).red hf.mem (f.graphOver U)
lemma red_maps {f f'} (hf:a.Spec b p f f')
   {U:X.Sub} {V:Y.Sub} (h:f.image U≤V):
   f'.image (a.red p U)≤b.red p V:=
 (hf.red_image U).trans (b.red_mono hf.mem h)
end Spec
lemma Arrow.spec {f f'} (hf:a.Arrow b f f') (hp:p∈t.primes):
   a.Spec b p f (f' p):=by
 apply Spec.of_ge hp
 have:=(a.arrow_id.pair hf).red hp ⊤
 rwa [a.red_top hp,← Hom.graphOver_eq_image,← Hom.graphOver_eq_image,
   Hom.graphOver_top,Hom.graphOver_top] at this
lemma spec_id (a:W.Bundle X X') (hp:p∈t.primes):
   a.Spec a p (Hom.id X) (Hom.id _):=a.arrow_id.spec hp
lemma Spec.comp {f f' g g'} (hg:b.Spec c p g g') (hf:a.Spec b p f f'):
   a.Spec c p (g.comp f) (g'.comp f'):=by
 apply Spec.of_ge hf.mem
 rw [Hom.graph_comp_eq_image,Hom.graph_comp_eq_image,← hf.graph]
 exact ((a.spec_id hf.mem).prod hg).red_image f.graph
section
variable (a b)
lemma spec_zero (hp:p∈t.primes):
   a.Spec b p 0 0:=
 (a.arrow_zero b).spec hp
lemma spec_fst (hp:p∈t.primes):
   (Curve.Bundle.prod a b).Spec a p (Hom.fst ..) (Hom.fst ..):=
 (a.arrow_fst b).spec hp
lemma spec_snd (hp:p∈t.primes):
   (Curve.Bundle.prod a b).Spec b p (Hom.snd ..) (Hom.snd ..):=
 (a.arrow_snd b).spec hp
lemma spec_inl (hp:p∈t.primes):
   a.Spec (Curve.Bundle.prod a b) p (Hom.inl ..) (Hom.inl ..):=
 (a.arrow_inl b).spec hp
lemma spec_inr (hp:p∈t.primes):
   b.Spec (Curve.Bundle.prod a b) p (Hom.inr ..) (Hom.inr ..):=
 (a.arrow_inr b).spec hp
lemma spec_swap (hp:p∈t.primes):
   (Curve.Bundle.prod a b).Spec (Curve.Bundle.prod b a) p (Hom.swap ..) (Hom.swap ..):=
 (a.arrow_swap b).spec hp
end
namespace Spec
lemma add {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec b p g g'):
   a.Spec b p (f+g) (f'+g'):=
 (b.arrow_plus.spec hf.mem).comp (hf.pair hg)
lemma neg {f f'} (hf:a.Spec b p f f'):a.Spec b p (-f) (-f'):=by
 exact ((b.arrow_id.neg.spec hf.mem).comp hf).congr (by apply Hom.ext;intro ξ;simp) (by apply Hom.ext;intro ξ;simp)
lemma sub {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec b p g g'):
   a.Spec b p (f-g) (f'-g'):=by
 simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma copair {f f' g g'} (hf:a.Spec c p f f') (hg:b.Spec c p g g'):
   (Curve.Bundle.prod a b).Spec c p (f.copair g) (f'.copair g'):=
 (hf.comp (a.spec_fst b hf.mem)).add (hg.comp (a.spec_snd b hf.mem))
lemma via_epi {g g' f f'} (hg:a.Spec b p g g')
   (hs:g'.Surjective)
   (h:a.Spec c p (f.comp g) (f'.comp g')):
   b.Spec c p f f':=by
 apply of_ge h.mem
 intro s x hx
 obtain ⟨y,hy⟩:=hs x.fst
 have hh:=(hg.pair h).red_maps
   (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff];simp)
 rw [a.red_top h.mem] at hh
 simpa [hy,Hom.mem_graph.mp hx] using Hom.map_mem hh (x:=y) Sub.mem_top
lemma via_mono {g g' f f'} (hg:b.Spec c p g g')
   (hi:g'.Injective)
   (h:a.Spec c p (g.comp f) (g'.comp f')):
   a.Spec b p f f':=by
 apply of_le h.mem
 intro s x hx
 have hh:=Hom.map_mem (((a.spec_id h.mem).prod hg).red_image f.graph) hx
 rw [← Hom.graph_comp_eq_image,h.graph] at hh
 exact Hom.mem_graph.mpr (hi (by simpa using hh))
lemma inv {f f'} (hf:a.Spec b p f f') (h:f.Bijective) (h':f'.Bijective):
   b.Spec a p (f.inv h) (f'.inv h'):=by
 apply hf.via_epi h'.2
 exact (a.spec_id hf.mem).congr (by apply Hom.ext;intro ξ;simp) (by apply Hom.ext;intro ξ;simp)
lemma red_eq {f f'} (hf:a.Spec b p f f') (hi:f'.Injective) (U:X.Sub):
   b.red p (f.image U)=f'.image (a.red p U):=by
 symm
 refine Sub.eq_of_le_of_dim_ge (hf.red_image U) ?_
 rw [b.dim_red hf.mem,hi.dim_image,a.dim_red hf.mem]
 exact mul_le_mul_of_nonneg_left (f.dim_image_le U) (nn_res30 G t.bar_bounds.1.le)
end Spec
end Curve.Bundle
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma subPlot30 {I:Probe} {X Y:I→H.Obj} {U:∀ i,(Y i).Sub}
   {V:∀ i,(HX.Obj.prod (X i) (Y i)).Sub} {R:∀ i,(Y i).Sub}
   (x:Plot X) (y:Plot Y) (u:Plot U) (v:Plot V) (r:Plot R):
   Plot (fun i=>(U i).leak ((Hom.snd ..).pass (V i) (R i))):=by
 have j:=(Obj.legal_prod.map x).app y
 have n:=(Hom.legal_snd.map x).app y
 exact ((Sub.legal_leak.map y).app u).app ((((Hom.legal_pass.map j).app y).app n).app v |>.app r)
end
section
variable {G:Scale} {I:NSA.Obj.{0}} {x y a b c d:I→G.R}
private lemma add30 (p:Legal x) (q:Legal y):Legal (fun i=>x i+y i):=
 legal_fun fun _ _ h=>(Scale.legal_add.map (p.map h)).app (q.map h)
private lemma sub30 (p:Legal x) (q:Legal y):Legal (fun i=>x i-y i):=
 legal_fun fun _ _ h=>(Scale.legal_sub.map (p.map h)).app (q.map h)
private lemma mul30 (a:G.R) (q:Legal y):Legal (fun i=>a*y i):=
 legal_fun fun _ _ h=>(Scale.legal_mul.map (legal_all a).plot).app (q.map h)
private lemma sum30 (s:HFinset I) [G.Light s] (p:Legal x) (q:Legal y)
   (r:Legal a) (t:Legal b) (u:Legal c) (v:Legal d)
   (e:∀ i∈s,x i+y i+a i≤b i+c i+d i):
   Scale.sumOn s x+Scale.sumOn s y+Scale.sumOn s a≤
     Scale.sumOn s b+Scale.sumOn s c+Scale.sumOn s d:=by
 rw [←Scale.sumOn_add s p q,←Scale.sumOn_add s (add30 p q) r,
     ←Scale.sumOn_add s t u,←Scale.sumOn_add s (add30 t u) v]
 exact Scale.sumOn_mono s (add30 (add30 p q) r) (add30 (add30 t u) v) e
private lemma diff30 (s:HFinset I) [G.Light s] (p:Legal x) (q:Legal y)
   (r:Legal a) (e:∀ i∈s,x i-y i=a i):
   Scale.sumOn s x-Scale.sumOn s y=Scale.sumOn s a:=by
 rw [←Scale.sumOn_sub s p q]
 exact Scale.sumOn_congr s (sub30 p q) r e
private lemma mod30 {r:Scale} {a b d:G.R} (p:r.Mod a) (q:r.Mod b) (s:r.Mod d):
   r.Mod (a-(3*b/2)*d).val:=by
 have u:r.Mod 3:=(HasSt.ofNat (K:=Hy ℝ) 3).bdd.weaken
 have v:r.Mod (2:Hy ℝ)⁻¹:=
   (HasSt.inv (HasSt.ofNat (K:=Hy ℝ) 2) (by norm_num)).bdd.weaken
 rw [div_eq_mul_inv]
 exact p.sub (((u.mul q).mul v).mul s)
end
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable (a b) (f:HX.Hom X Y)
def refund (U:X.Sub) (V:Y.Sub) (p:HPrime):G.R:=
 (b.red p (f.pass U V)).leak
   ((Hom.snd ..).pass ((Curve.Bundle.prod a b).red p (f.graphOver U)) (b.red p V))
def rebate (U:X.Sub) (V:Y.Sub):G.R:=
 Scale.sumOn t.pays (a.refund b f U V)
lemma legal_refund:Legal (@refund G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>plot_fun fun _ r8 _ p8=>plot_fun fun _ r9 _ p9=>?_
 have x:=(((((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have y:=((((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have u:=(((((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have v:=((((((p3.r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have a:=(((((p4.r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have b:=((((p5.r3 r6).r3 r7).r3 r8).r3 r9)
 have f:=(((p6.r3 r7).r3 r8).r3 r9)
 have i:=((p7.r3 r8).r3 r9)
 have j:=(p8.r3 r9)
 have p:=p9
 have z:=(((((legal_prod.map x).app y).app u).app v).app a).app b
 have w:=(((legal_red.map y).app v).app b).app p
 have m:=((((Hom.legal_pass.map x).app y).app f).app i).app j
 have n:=(((Hom.legal_graphOver.map x).app y).app f).app i
 have k:=((((legal_red.map ((Obj.legal_prod.map x).app y)).app (prodPlot30 u v)).app z).app p).app n
 exact subPlot30 (u.app p) (v.app p) (w.app m) k (w.app j)
lemma legal_rebate:Legal (@rebate G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>plot_fun fun _ r8 _ p8=>?_
 have x:=((((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have y:=(((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have u:=((((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have v:=(((((p3.r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have a:=((((p4.r3 r5).r3 r6).r3 r7).r3 r8)
 have b:=(((p5.r3 r6).r3 r7).r3 r8)
 have f:=((p6.r3 r7).r3 r8)
 have i:=(p7.r3 r8)
 have j:=p8
 exact sumPlot30 (s:=t.pays) (((((((((legal_refund.map x).app y).app u).app v).app a).app b).app f).app i).app j)
lemma legal_refund_p (U:X.Sub) (V:Y.Sub):Legal (a.refund b f U V):=by
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 exact (((((((((legal_refund.app (legal_all X)).app (legal_all Y)).app ha).app hb).app
   (legal_all a)).app (legal_all b)).app (legal_all f)).app (legal_all U)).app (legal_all V))
lemma refund_nonneg (U:X.Sub) (V:Y.Sub) (p:HPrime):
   0≤a.refund b f U V p:=Sub.leak_nonneg ..
lemma rebate_nonneg (U:X.Sub) (V:Y.Sub):0≤a.rebate b f U V:=
 Scale.sumOn_nonneg t.pays (f:=a.refund b f U V) (a.legal_refund_p b f U V) (fun p _=>a.refund_nonneg b f U V p)
lemma refund_le (U:X.Sub) (V:Y.Sub) (hp:p∈t.pays):
   a.refund b f U V p≤a.rebate b f U V:=
 Scale.single_le_sumOn _ (a.legal_refund_p b f U V) (fun _ _=>refund_nonneg ..) hp
variable {a b f} [W.Sound]
namespace Spec
variable {f':HX.Hom (X' p) (Y' p)} (hf:a.Spec b p f f')
include hf
lemma pass_le (U:X.Sub) (V:Y.Sub):
   f'.pass (a.red p U) (b.red p V)≤b.red p (f.pass U V):=
 sup_le (hf.red_maps le_sup_left) (red_mono _ hf.mem le_sup_right)
lemma le_stop (U:X.Sub) (V:Y.Sub):
   a.red p (f.stop U V)≤f'.stop (a.red p U) (b.red p V):=
 le_inf (red_mono _ hf.mem inf_le_left)
   (Hom.image_le.mp (hf.red_maps (f.image_stop U V)))
lemma refund_eq (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p =
     (b.red p (f.pass U V)).leak (f'.pass (a.red p U) (b.red p V)):=by
 simp [refund,hf.graphOver,Hom.pass]
lemma refund_eq_pass (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=(b.red p (f.pass U V)).dim -
     (f'.pass (a.red p U) (b.red p V)).dim:=by
 rw [hf.refund_eq,Sub.leak,inf_of_le_right (hf.pass_le U V)]
lemma refund_eq_stop (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=(f'.stop (a.red p U) (b.red p V)).dim -
     (a.red p (f.stop U V)).dim:=by
 have e:=f'.dim_stop_pass (a.red p U) (b.red p V)
 rw [a.dim_red hf.mem,b.dim_red hf.mem] at e
 rw [hf.refund_eq_pass,a.dim_red hf.mem,b.dim_red hf.mem]
 linear_combination (G.res t.bar)*f.dim_stop_pass U V - e
lemma refund_eq_bar (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=G.res t.bar*(f.image U).leak V -
     (f'.image (a.red p U)).leak (b.red p V):=by
 rw [hf.refund_eq_pass,b.dim_red hf.mem,Sub.leak_eq,Sub.leak_eq,b.dim_red hf.mem]
 unfold Hom.pass
 ring
lemma refund_lip (U U':X.Sub) (V V':Y.Sub):
   a.refund b f U V p - a.refund b f U' V' p≤
     G.res t.bar*(U.delta U'+V.delta V'):=by
 rw [hf.refund_eq_pass,hf.refund_eq_pass,b.dim_red hf.mem,b.dim_red hf.mem]
 have e:(f.pass U V).dim - (f.pass U' V').dim≤U.leak U'+V.leak V':=by
   linarith only [(f.pass U V).dim_le_add_leak (f.pass U' V'),f.leak_stop_pass U U' V V',
     (f.stop U V).leak_nonneg (f.stop U' V')]
 have e':(f'.pass (a.red p U') (b.red p V')).dim - (f'.pass (a.red p U) (b.red p V)).dim≤
     G.res t.bar*(U'.leak U+V'.leak V):=by
   linarith only [(f'.pass (a.red p U') (b.red p V')).dim_le_add_leak (f'.pass (a.red p U) (b.red p V)),
     f'.leak_stop_pass (a.red p U') (a.red p U) (b.red p V') (b.red p V),
     a.red_leak hf.mem U' U,b.red_leak hf.mem V' V,
     (f'.stop (a.red p U') (b.red p V')).leak_nonneg (f'.stop (a.red p U) (b.red p V))]
 have h:0≤G.res t.bar:=nn_res30 G t.bar_bounds.1.le
 unfold Sub.delta
 linarith only [mul_le_mul_of_nonneg_left e h,e']
end Spec
lemma Arrow.rebate_lip {f'} (hf:a.Arrow b f f')
   (U U':X.Sub) (V V':Y.Sub):
   a.rebate b f U V - a.rebate b f U' V'≤
     G.res (HFinset.card t.pays)*(G.res t.bar*(U.delta U'+V.delta V')):=by
 rw [← Scale.sumOn_const (G:=G) t.pays,rebate,rebate,
   ← Scale.sumOn_sub _ (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')]
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 refine Scale.sumOn_mono t.pays ?_ ?_ ?_
 · exact sub30 (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')
 · exact legal_fun fun _ _ _=>(legal_all _).plot
 · exact (fun _ hp=>(hf.spec (t.only hp)).refund_lip U U' V V')
lemma rebate_graphOver (a:W.Bundle X X') (b:W.Bundle Y Y') (f:HX.Hom X Y)
   (U:X.Sub) (V:Y.Sub):
   (Curve.Bundle.prod a b).rebate b (Hom.snd ..) (f.graphOver U) V=a.rebate b f U V:=by
 unfold rebate
 refine Scale.sumOn_congr t.pays ((Curve.Bundle.prod a b).legal_refund_p b _ _ _) (a.legal_refund_p b _ _ _) ?_
 intro p hp
 rw [(a.spec_snd b (t.only hp)).refund_eq,refund]
 simp [Hom.pass]
lemma mod_rebate (a:W.Bundle X X') (b:W.Bundle Y Y') (f:HX.Hom X Y)
   (U:X.Sub) (V:Y.Sub):t.r.Mod (a.rebate b f U V):=by
 have h:a.rebate b f U V≤G.res (HFinset.card t.pays)*(G.res t.bar*Y.dim):=by
   rw [← Scale.sumOn_const (G:=G) t.pays,rebate]
   refine Scale.sumOn_mono t.pays (a.legal_refund_p b _ _ _) ?_ ?_
   · exact legal_fun fun _ _ _=>(legal_all _).plot
   · intro p hp
     rw [← b.dim_hot (t.only hp),refund]
     exact (Sub.leak_le_dim ..).trans (Sub.dim_le _)
 have p:=t.gaps.2.1.le.trans t.gaps.2.2.le
 exact mod_le30 (a.rebate_nonneg b f U V) h
   ((mod_res30 (t.r.light_mod t.pays) p).mul ((mod_res30 t.bar_bounds.2 p).mul b.mod_dim))
end Curve.Bundle
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
class Graded {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} (W:Curve C H t):Prop extends W.Sound where
 grade_mark {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}:
   a.Arrow b f f'→∀ U V,t.h.Mod (a.mark U)→t.h.Mod (b.mark V)→
   leQ30 (t.h.v) (a.mark U+b.mark V+a.rebate b f U V) (a.mark (f.stop U V)+b.mark (f.pass U V))
end Curve
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable [C.Compact] [W.Graded] {f:HX.Hom X Y}
namespace Arrow
variable {f':∀ p,HX.Hom (X' p) (Y' p)}
set_option maxHeartbeats 950000 in
lemma grade_best (hf:a.Arrow b f f') {U U':X.Sub} {V V':Y.Sub} {k:t.Speed}
   (hu:a.Best U U' k) (hv:b.Best V V' k):
   leQ30 (t.h.v) (a.d U k+b.d V k+a.rebate b f U' V') (a.d (f.stop U V) k+b.d (f.pass U V) k):=by
 have h:(a.d U k+b.d V k) - (a.d (f.stop U V) k+b.d (f.pass U V) k)≤
     (a.mark U'+b.mark V') - (a.mark (f.stop U' V')+b.mark (f.pass U' V')):=by
   unfold d
   linarith only [hu.clip,hv.clip,mul_le_mul_of_nonneg_left (f.delta_stop_pass U U' V V') k.nonneg,
     a.le_clip (f.stop U V) (f.stop U' V') k,
     b.le_clip (f.pass U V) (f.pass U' V') k]
 apply shift30 (Graded.grade_mark hf U' V' hu.affordable hv.affordable)
 have k:=Scale.R.val_le.mpr h
 simp only [Scale.R.val_add,Scale.R.val_sub] at k
 linarith only [k]
lemma grade (hf:a.Arrow b f f') (U:X.Sub) (V:Y.Sub)
   (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k+b.d V k) (a.d (f.stop U V) k+b.d (f.pass U V) k):=by
 obtain ⟨U',hu⟩:=a.best U k
 obtain ⟨V',hv⟩:=b.best V k
 have e:0≤(a.rebate b f U' V').val:=a.rebate_nonneg b f U' V'
 exact AlmostLE.trans (.of_le (le_add_of_nonneg_right e)) (hf.grade_best hu hv)
set_option maxHeartbeats 950000 in
lemma grade_rebate (hf:a.Arrow b f f') (U:X.Sub) (V:Y.Sub)
   (uu:t.r.Mod (a.d U)) (vv:t.r.Mod (b.d V)):
   leQ30 (t.r.v) (a.d U+b.d V+a.rebate b f U V) (a.d (f.stop U V)+b.d (f.pass U V)):=by
 obtain ⟨U',hu⟩:=a.best U t.fast
 obtain ⟨V',hv⟩:=b.best V t.fast
 have p:=t.gaps.2.1.le.trans t.gaps.2.2.le
 have l:=Scale.R.val_le.mpr (hf.rebate_lip U U' V V')
 simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul] at l
 exact rebate30 t.gaps.2.1.le (mod_res30 (t.r.light_mod t.pays) p)
   (mod_res30 t.bar_bounds.2 p) (hu.close uu) (hv.close vv) (hf.grade_best hu hv)
   l
end Arrow
lemma super (a:W.Bundle X X') (U V:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k+a.d V k) (a.d (U⊓V) k+a.d (U⊔V) k):=by
 simpa using a.arrow_id.grade U V k
namespace Arrow
variable {f':∀ p,HX.Hom (X' p) (Y' p)}
lemma push_d (hf:a.Arrow b f f') (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (a.d (U⊓f.ker) k+b.d (f.image U) k):=by
 simpa using hf.grade U ⊥ k
lemma d_split (hf:a.Arrow b f f') {g g'} (hg:b.Arrow a g g')
   (h:g.comp f=Hom.id X) (U:X.Sub) (V:Y.Sub) (hv:V≤g.ker)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.d (f.image U⊔V) k) (a.d U k+b.d V k):=by
 have hh {s} (x:X.El s):g (f x)=x:=by simpa using Hom.congr h x
 have e₁:f.stop U V=⊥:=by
   refine le_bot_iff.mp ?_
   intro s x hx
   simpa [hh] using hv ((Hom.mem_stop _).mp hx).2
 have e₂:g.image (f.image U⊔V)=U:=by
   have e:g.image V=⊥:=le_bot_iff.mp (Hom.image_le.mpr hv)
   rw [Hom.image_sup,e,sup_bot_eq,← Hom.image_comp,h]
   apply Sub.ext;intro;simp [Hom.mem_image]
 have e₃:V=(f.image U⊔V)⊓g.ker:=by
   apply Sub.eq_of_le_of_dim_ge (le_inf le_sup_right hv)
   have d₁:=f.dim_stop_pass U V
   rw [e₁,Sub.dim_bot,Hom.pass] at d₁
   have d₂:=g.dim_inf_ker_add_image (f.image U⊔V)
   rw [e₂] at d₂
   linarith only [d₁,d₂]
 have up:=hg.push_d (f.image U⊔V) k
 rw [← e₃,e₂] at up
 have low:=hf.grade U V k
 rw [e₁,d_bot _ k,Hom.pass] at low
 rw [add_comm] at up
 rw [Scale.R.val_zero,zero_add] at low
 exact AlmostLE.antisymm up low
lemma d_image (hf:a.Arrow b f f') {g g'} (hg:b.Arrow a g g')
   (h:g.comp f=Hom.id X) (U:X.Sub) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.d (f.image U) k) (a.d U k):=by
 simpa using hf.d_split hg h U ⊥ bot_le k
end Arrow
set_option maxHeartbeats 950000 in
lemma d_prod (a:W.Bundle X X') (b:W.Bundle Y Y') (U:X.Sub) (V:Y.Sub)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a b).d (U.prod V) k) (a.d U k+b.d V k):=by
 have h₁:=(a.arrow_inr b).d_image (a.arrow_snd b) (by apply Hom.ext;intro;simp) V k
 have h₂:=(a.arrow_inl b).d_split (a.arrow_fst b) (by apply Hom.ext;intro;simp)
   U ((Hom.inr ..).image V) (by simp [Hom.image_le_iff]) k
 have e:U.prod V=(Hom.inl ..).image U⊔(Hom.inr ..).image V:=by
   apply Sub.ext;intro;simp [Sub.mem_sup,Hom.mem_image,El.ext_iff,El.exists_pair]
 rw [e]
 exact AlmostEq.trans h₂ ((AlmostEq.refl _).add h₁)
lemma vol_prod (a:W.Bundle X X') (b:W.Bundle Y Y')
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a b).vol k) (a.vol k+b.vol k):=by
 have e:(⊤:X.Sub).prod (⊤:Y.Sub)=⊤:=by apply Sub.ext;intro;simp
 simpa [e] using a.d_prod b ⊤ ⊤ k
section
variable (a b f)
lemma d_graphOver_lower (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k - a.pole b f k) ((Curve.Bundle.prod a b).d (f.graphOver U) k):=by
 have h:=(a.arrow_fst b).grade (f.graphOver ⊤) U k
 have e:(Hom.fst X Y).stop f.graph U=f.graphOver U:=by
   apply Sub.ext;intro;simp;exact and_comm
 rw [Hom.pass,Hom.fst_image_graphOver,top_sup_eq,d_top _ k,
   Hom.graphOver_top,e] at h
 unfold pole
 apply shift30 h
 simp only [Scale.R.val_add,Scale.R.val_sub]
 exact le_of_eq (by ring)
lemma d_graphOver_upper (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) ((Curve.Bundle.prod a b).d (f.graphOver U) k) (a.d U k):=by
 have h:=(a.arrow_fst b).push_d (f.graphOver U) k
 have e:f.graphOver U⊓(Hom.fst ..).ker=⊥:=by
   apply Sub.ext;intro x
   by_cases hx:x.fst=0
   · simp [El.ext_iff,hx,eq_comm]
   · simp [El.ext_iff,hx]
 simpa [e] using h
lemma pole_nonneg (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (0) (a.pole b f k):=by
 have h:=a.d_graphOver_upper b f ⊤ k
 rw [Hom.graphOver_top,d_top _ k] at h
 unfold pole
 apply shift30 h
 simp only [Scale.R.val_sub]
 exact le_of_eq (by ring)
omit [C.Compact] [W.Graded] in
private lemma graph_cuts (U:X.Sub) (V:Y.Sub):
   (Hom.snd X Y).stop (f.graphOver U) V=f.graphOver (f.stop U V)∧
   (Hom.snd X Y).pass (f.graphOver U) V=f.pass U V:=by
 constructor
 · apply Sub.ext;intro x
   by_cases h:f x.fst=x.snd <;> simp [h]
 · simp [Hom.pass]
lemma grade (U:X.Sub) (V:Y.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k+b.d V k) (a.d (f.stop U V) k+b.d (f.pass U V) k+a.pole b f k):=by
 have h:=(a.arrow_snd b).grade (f.graphOver U) V k
 rw [(graph_cuts f U V).1,(graph_cuts f U V).2] at h
 exact splice30 (a.d_graphOver_lower b f U k) h (a.d_graphOver_upper b f (f.stop U V) k)
lemma grade_rebate (U:X.Sub) (V:Y.Sub)
   (uu:t.r.Mod (a.d U)) (vv:t.r.Mod (b.d V)) (pp:t.r.Mod (a.pole b f)):
   leQ30 (t.r.v) (a.d U+b.d V+a.rebate b f U V) (a.d (f.stop U V)+b.d (f.pass U V)+a.pole b f):=by
 have low:=a.d_graphOver_lower b f U
 have u:=squeeze30 (bounds30 low t.gaps.2.1.le)
   (bounds30 (a.d_graphOver_upper b f U) t.gaps.2.1.le) (uu.sub pp) uu
 have h:=(a.arrow_snd b).grade_rebate (f.graphOver U) V u vv
 rw [(graph_cuts f U V).1,(graph_cuts f U V).2,rebate_graphOver] at h
 exact spliceFee30 (bounds30 low t.gaps.2.1.le) h
   (bounds30 (a.d_graphOver_upper b f (f.stop U V)) t.gaps.2.1.le)
lemma push_d (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (a.d (U⊓f.ker) k+b.d (f.image U) k+a.pole b f k):=by
 simpa using a.grade b f U ⊥ k
lemma push_inj (hi:f.Injective) (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (b.d (f.image U) k+a.pole b f k):=by
 simpa [hi.ker] using a.push_d b f U k
end
end Curve.Bundle
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable [C.Compact] [W.Graded]
lemma Arrow.pole {f f'} (hf:a.Arrow b f f') (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b f k) (0):=by
 have h:=(a.arrow_id.pair hf).d_image (a.arrow_fst b) (by apply Hom.ext;intro;simp) ⊤ k
 rw [← Hom.graphOver_eq_image,Hom.graphOver_top,d_top _ k] at h
 unfold Bundle.pole
 exact ae_sub30 h
variable (a b c e)
lemma pole_id (k:t.Speed:=t.fast):eq30 (t.h.v) (a.pole a (Hom.id X) k) (0):=
 a.arrow_id.pole k
lemma pole_zero (k:t.Speed:=t.fast):eq30 (t.h.v) (a.pole b 0 k) (0):=
 (a.arrow_zero b).pole k
lemma pole_inverse (f:HX.Hom X Y) (g:HX.Hom Y X)
   (hfg:f.comp g=Hom.id _) (hgf:g.comp f=Hom.id _)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b f k - a.vol k) (b.pole a g k - b.vol k):=by
 have h:=(a.arrow_swap b).d_image (b.arrow_swap a) (by apply Hom.ext;intro;simp [El.ext_iff]) f.graph k
 have e:(Hom.swap ..).image f.graph=g.graph:=by
   apply Sub.ext;intro x
   simp [Hom.mem_image,El.exists_pair,El.ext_iff]
   constructor
   · intro u
     rw [← u]
     simpa using Hom.congr hgf x.snd
   · intro u
     rw [← u]
     simpa using Hom.congr hfg x.fst
 rw [e] at h
 unfold pole
 apply shiftEq30 h
 simp only [Scale.R.val_sub]
 ring
lemma pole_inv (f:HX.Hom X Y) (hi:f.Bijective) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.pole a (f.inv hi) k) (a.pole b f k+b.vol k - a.vol k):=by
 exact inv30 (a.pole_inverse b f (f.inv hi) (by apply Hom.ext;intro;simp) (by apply Hom.ext;intro;simp) k)
private def switch (X Y Z R:C.Obj):
   HX.Hom (HX.Obj.prod (HX.Obj.prod X Y) (HX.Obj.prod Z R)) (HX.Obj.prod (HX.Obj.prod X Z) (HX.Obj.prod Y R)):=
 ((Hom.fst ..).prod (Hom.fst ..)).pair ((Hom.snd ..).prod (Hom.snd ..))
omit [C.Compact] in
private lemma arrow_switch:
   (Curve.Bundle.prod (Curve.Bundle.prod a b) (Curve.Bundle.prod c e)).Arrow (Curve.Bundle.prod (Curve.Bundle.prod a c) (Curve.Bundle.prod b e))
     (switch X Y Z R) (fun _=>switch ..):=
 ((a.arrow_fst b).prod (c.arrow_fst e)).pair ((a.arrow_snd b).prod (c.arrow_snd e))
set_option maxHeartbeats 950000 in
lemma pole_prod (f:HX.Hom X Y) (g:HX.Hom Z R) (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a c).pole (Curve.Bundle.prod b e) (f.prod g) k) (a.pole b f k+c.pole e g k):=by
 have h:=(arrow_switch a b c e).d_image (arrow_switch a c b e)
   (by apply Hom.ext;intro;simp [switch,El.ext_iff]) (f.graph.prod g.graph) k
 have eh:(switch ..).image (f.graph.prod g.graph)=(f.prod g).graph:=by
   apply Sub.ext;intro
   simp [switch,Hom.mem_image,El.exists_pair,El.ext_iff]
 rw [eh] at h
 unfold pole
 exact combine30 (a.vol_prod c k) (AlmostEq.trans h
   ((Curve.Bundle.prod a b).d_prod (Curve.Bundle.prod c e) f.graph g.graph k))
lemma pole_comp (f:HX.Hom X Y) (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (a.pole b f k+b.pole c g k):=by
 have h:=(Curve.Bundle.prod a b).push_d (Curve.Bundle.prod a c) ((Hom.id X).prod g) f.graph k
 have he:f.graph⊓((Hom.id X).prod g).ker=⊥:=by
   apply Sub.ext;intro x
   by_cases hx:x.fst=0
   · by_cases hy:x.snd=0
     · simp [El.ext_iff,hx,hy]
     · simp [El.ext_iff,hx,hy,Ne.symm hy]
   · simp [El.ext_iff,hx]
 rw [← Hom.graph_comp_eq_image,he,d_bot _ k] at h
 have eq:=a.pole_prod a b c (Hom.id X) g k
 have zero:=a.pole_id k
 unfold pole at h eq zero ⊢
 exact fuse30 h eq zero
lemma pole_after_arrow {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}
   (hf:a.Arrow b f f') (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (b.pole c g k):=by
 exact al_after30 (a.pole_comp b c f g k) (hf.pole k)
lemma pole_before_arrow {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {g g'}
   (hg:b.Arrow c g g') (f:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (a.pole b f k):=by
 exact al_before30 (a.pole_comp b c f g k) (hg.pole k)
lemma pole_pair (f:HX.Hom X Y) (g:HX.Hom X Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole (Curve.Bundle.prod b c) (f.pair g) k) (a.pole b f k+a.pole c g k):=by
 have e:f.pair g=(f.prod g).comp ((Hom.id X).pair (Hom.id X)):=by apply Hom.ext;intro;simp [El.ext_iff]
 rw [e]
 exact AlmostLE.trans ((Curve.Bundle.prod b c).pole_after_arrow (a.arrow_id.pair a.arrow_id) (f.prod g) k)
   (AlmostEq.le (a.pole_prod b a c f g k))
lemma pole_copair (f:HX.Hom X Z) (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) ((Curve.Bundle.prod a b).pole c (f.copair g) k) (a.pole c f k+b.pole c g k):=by
 have e:f.copair g=(Hom.plus _).comp (f.prod g):=by apply Hom.ext;intro;simp
 rw [e]
 exact AlmostLE.trans ((Curve.Bundle.prod a b).pole_before_arrow c.arrow_plus (f.prod g) k)
   (AlmostEq.le (a.pole_prod c b c f g k))
lemma pole_add (f g:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole b (f+g) k) (a.pole b f k+a.pole b g k):=by
 change leQ30 (t.h.v) (a.pole b ((Hom.plus Y).comp (f.pair g)) k) (_)
 exact AlmostLE.trans (a.pole_before_arrow b.arrow_plus (f.pair g) k) (a.pole_pair b b f g k)
lemma pole_neg (f:HX.Hom X Y) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b (-f) k) (a.pole b f k):=by
 have aux (f:HX.Hom X Y):leQ30 (t.h.v) (a.pole b (-f) k) (a.pole b f k):=by
   rw [show -f=(-Hom.id Y).comp f by apply Hom.ext;intro;simp]
   exact a.pole_before_arrow b.arrow_id.neg f k
 have h:=aux (-f)
 rw [neg_neg] at h
 exact AlmostLE.antisymm (aux f) h
lemma pole_sub (f g:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole b (f-g) k) (a.pole b f k+a.pole b g k):=by
 rw [sub_eq_add_neg]
 exact AlmostLE.trans (a.pole_add b f (-g) k) ((AlmostLE.refl (a.pole b f k).val).add (AlmostEq.le (a.pole_neg b g k)))
end Curve.Bundle
end Square
namespace HX.Sizes
open Square.Curve.Bundle
end HX.Sizes
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable {X₀ Y₀:HPrime→H.Obj}
 {a₀:W.Bundle X X₀} {b₀:W.Bundle Y Y₀}
 {i:∀ p,HX.Hom (X₀ p) (X' p)} {j:∀ p,HX.Hom (Y₀ p) (Y' p)}
 {s:Scale}
def wear (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub) (p:HPrime):G.R:=
 (a.red p U).leak (i p).range
def fee (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub):G.R:=
 Scale.sumOn t.pays (a.wear i U)
lemma legal_wear:Legal (@wear G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>?_
 have x:=((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6)
 have y:=(((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6)
 have z:=((((p2.r3 r3).r3 r4).r3 r5).r3 r6)
 have a:=(((p3.r3 r4).r3 r5).r3 r6)
 have i:=((p4.r3 r5).r3 r6)
 have j:=(p5.r3 r6)
 have p:=p6
 have r:=((((legal_red.map x).app y).app a).app p).app j
 have v:=((Hom.legal_range.map (z.app p)).app (y.app p)).app (i.app p)
 exact ((Sub.legal_leak.map (y.app p)).app r).app v
lemma legal_fee:Legal (@fee G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have z:=(((p2.r3 r3).r3 r4).r3 r5)
 have a:=((p3.r3 r4).r3 r5)
 have i:=(p4.r3 r5)
 have j:=p5
 exact sumPlot30 (s:=t.pays) (((((legal_wear.map x).app y).app z).app a).app i |>.app j)
structure Shrink (a:W.Bundle X X') (a₀:W.Bundle X X₀) (i:∀ p,HX.Hom (X₀ p) (X' p))
   (s:Scale:=t.r):Prop where
 le:@LE.le Scale _ s t.r
 legal_i:Legal i
 spec {p:HPrime}:p∈t.pays→a₀.Spec a p (Hom.id X) (i p)
 pole_zero:eq30 (s.v) (a₀.pole a (Hom.id X)) (0)
 volume:eq30 (s.v) (a₀.vol) (a.vol - a.fee i ⊤)
lemma legal_wear_p (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub):
   Legal (a.wear i U):=by
 have hx':Legal X':=a.legal_hot
 exact (((((legal_wear.app (legal_all X)).app hx').app hx).app (legal_all a)).app hi).app (legal_all U)
lemma wear_nonneg (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub) (p:HPrime):
   0≤a.wear i U p:=Sub.leak_nonneg ..
lemma fee_nonneg (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub):
   0≤a.fee i U:=
 Scale.sumOn_nonneg t.pays (a.legal_wear_p hx hi U) (fun _ _=>wear_nonneg ..)
lemma wear_top [W.Sound] (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (hp:p∈t.primes):
   a.wear i ⊤ p=(X' p).dim - (i p).range.dim:=by
 simp [wear,a.red_top hp]
lemma fee_vanish (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub)
   (h:∀ p∈t.pays,a.red p U≤(i p).range):a.fee i U=0:=by
 symm
 have:=Scale.count_slim G t.pays
 rw [← reval_zero (HMeasure.count t.pays)]
 refine Scale.sumOn_congr t.pays ?_ (a.legal_wear_p hx hi U) ?_
 · exact legal_fun fun _ _ _=>(legal_all _).plot
 · exact fun p hp=>(Sub.leak_eq_zero.mpr (h p hp)).symm
lemma fee_id (a:W.Bundle X X') (U:X.Sub):a.fee (fun p=>Hom.id (X' p)) U=0:=by
 have h:Legal X':=a.legal_hot
 refine a.fee_vanish h ?_ U ?_
 · exact legal_fun fun _ _ u=>Hom.legal_id.map (h.map u)
 · intro p hp s x _
   simp [Hom.mem_range]
lemma range_prod_eq (f:HX.Hom X Y) (g:HX.Hom Z R):
   (f.prod g).range=f.range.prod g.range:=by
 apply Sub.ext
 intro x
 simp [Hom.mem_range,El.exists_pair,El.ext_iff]
lemma wear_prod [W.Sound] (a:W.Bundle X X') (b:W.Bundle Y Y')
   (i:∀ p,HX.Hom (X₀ p) (X' p)) (j:∀ p,HX.Hom (Y₀ p) (Y' p))
   (U:X.Sub) (V:Y.Sub) (hp:p∈t.primes):
   (Curve.Bundle.prod a b).wear (fun p=>(i p).prod (j p)) (U.prod V) p =
     a.wear i U p+b.wear j V p:=by
 simp [wear,range_prod_eq,a.red_prod b hp,Sub.leak_prod]
lemma fee_prod [W.Sound] (a:W.Bundle X X') (b:W.Bundle Y Y')
   (hx:Legal X₀) (hy:Legal Y₀) (hi:Legal i) (hj:Legal j)
   (U:X.Sub) (V:Y.Sub):
   (Curve.Bundle.prod a b).fee (fun p=>(i p).prod (j p)) (U.prod V) =
     a.fee i U+b.fee j V:=by
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 unfold fee
 rw [← Scale.sumOn_add t.pays (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V)]
 refine Scale.sumOn_congr t.pays ?_ (add30 (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V))
   (fun p hp=>a.wear_prod b i j U V (t.only hp))
 exact (Curve.Bundle.prod a b).legal_wear_p (prodObj30 hx hy) (prodHom30 hx ha hy hb hi hj) (U.prod V)
namespace Shrink
set_option maxHeartbeats 1100000 in
lemma mono (h:a.Shrink a₀ i s) {s':Scale} (hs:s'≤ s):
   a.Shrink a₀ i s':=
 ⟨hs.trans h.le,h.legal_i,h.spec,downEq30 h.pole_zero hs,downEq30 h.volume hs⟩
lemma legal_wear_p (h:a.Shrink a₀ i s) (U:X.Sub):Legal (a.wear i U):=
 a.legal_wear_p a₀.legal_hot h.legal_i U
variable [C.Compact] [W.Graded]
set_option maxHeartbeats 1100000 in
lemma refl (a:W.Bundle X X'):
   a.Shrink a (fun _=>Hom.id _) where
 le:=le_rfl
 legal_i:=by
   have:Legal X':=a.legal_hot
   exact legal_fun fun _ _ u=>Hom.legal_id.map (this.map u)
 spec hp:=a.spec_id (t.only hp)
 pole_zero:=downEq30 (a.pole_id t.fast) t.gaps.2.1.le
 volume:=by rw [fee_id,Scale.R.val_zero,sub_zero];exact AlmostEq.refl _
set_option maxHeartbeats 1100000 in
lemma prod (h:a.Shrink a₀ i s) (k:b.Shrink b₀ j s):
   (Curve.Bundle.prod a b).Shrink (Curve.Bundle.prod a₀ b₀) (fun p=>(i p).prod (j p)) s:=by
 have eid:(Hom.id X).prod (Hom.id Y)=Hom.id _:=by apply Hom.ext;intro ξ;apply El.ext <;> simp
 refine ⟨h.le,?_,fun hp=>by rw [← eid];exact (h.spec hp).prod (k.spec hp),?_,?_⟩
 · have hx:Legal X₀:=a₀.legal_hot
   have hy:Legal Y₀:=b₀.legal_hot
   have ha:Legal X':=a.legal_hot
   have hb:Legal Y':=b.legal_hot
   have hi:Legal i:=h.legal_i
   have hj:Legal j:=k.legal_i
   exact prodHom30 hx ha hy hb hi hj
 · rw [← eid]
   have p:=downEq30 (a₀.pole_prod a b₀ b (Hom.id X) (Hom.id Y)) (h.le.trans t.gaps.2.1.le)
   simpa only [add_zero] using! p.trans (AlmostEq.add h.pole_zero k.pole_zero)
 · have etop:(⊤:X.Sub).prod (⊤:Y.Sub)=⊤:=by apply Sub.ext;intro;simp
   rw [← etop,a.fee_prod b a₀.legal_hot b₀.legal_hot h.legal_i k.legal_i]
   have l:=h.le.trans t.gaps.2.1.le
   have v:=(downEq30 (a₀.vol_prod b₀) l).trans (AlmostEq.add h.volume k.volume)
   rw [sub_add_sub_comm] at v
   exact v.trans ((downEq30 (a.vol_prod b) l).symm.sub (.refl _))
variable (h:a.Shrink a₀ i s)
include h
omit [C.Compact] in
lemma fee_le_rebate (U:X.Sub):
   a.fee i U≤a₀.rebate a (Hom.id X) U ⊥:=by
 unfold fee rebate
 refine Scale.sumOn_mono t.pays (h.legal_wear_p U) (a₀.legal_refund_p a (Hom.id X) U ⊥) ?_
 intro p hp
 rw [(h.spec hp).refund_eq,Hom.id_pass,sup_bot_eq,a.red_bot (t.only hp),Hom.pass_bot]
 exact Sub.leak_anti_right _ ((i p).image_le_range _)
omit [C.Compact] in
lemma fee_top_sub (U:X.Sub):
   a.fee i ⊤ - a.fee i U=a₀.rebate a (Hom.id X) ⊤ U:=by
 unfold fee rebate
 rw [← Scale.sumOn_sub t.pays (h.legal_wear_p ⊤) (h.legal_wear_p U)]
 refine Scale.sumOn_congr t.pays ?_ (a₀.legal_refund_p a (Hom.id X) ⊤ U) ?_
 · have h₁:Legal (a.wear i ⊤):=h.legal_wear_p ⊤
   have h₂:Legal (a.wear i U):=h.legal_wear_p U
   exact sub30 h₁ h₂
 · intro p hp
   rw [a.wear_top _ (t.only hp),wear,Sub.leak_eq,
     (h.spec hp).refund_eq_pass,Hom.id_pass,top_sup_eq,a.red_top (t.only hp),
     a₀.red_top (t.only hp),Hom.pass,Hom.image_top,sup_comm,Sub.dim_top]
   abel
lemma mod_degree (U:X.Sub):
   t.r.Mod (a₀.d U)↔t.r.Mod (a.d U):=by
 have low:=a₀.grade a (Hom.id X) ⊤ U
 have high:=a₀.grade a (Hom.id X) U ⊥
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
 exact degreeMod30 t.gaps.2.1.le (zeroMod30 h.pole_zero h.le) (a₀.mod_vol t.fast) (a.mod_vol t.fast) low high
set_option maxHeartbeats 1100000 in
lemma degree {U:X.Sub} (u:t.r.Mod (a.d U)):
   eq30 (s.v) (a₀.d U) (a.d U - a.fee i U):=by
 have pp:t.r.Mod (a₀.pole a (Hom.id X)):=zeroMod30 h.pole_zero h.le
 have low:=a₀.grade_rebate a (Hom.id X) ⊤ U (a₀.mod_vol t.fast) u pp
 have high:=a₀.grade_rebate a (Hom.id X) U ⊥ ((h.mod_degree _).mpr u)
   (by rw [a.d_bot,Scale.R.val_zero];exact t.r.mod_zero) pp
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
 exact degree30 h.le h.pole_zero h.volume low high (congrArg Scale.R.val (h.fee_top_sub U))
   (Scale.R.val_le.mpr (h.fee_le_rebate U))
end Shrink
section
variable [C.Compact] [W.Graded]
omit [C.Compact] in
lemma rebate_top (hi:Legal i) (hs:∀ {p},p∈t.pays→a₀.Spec a p (Hom.id X) (i p)):
   a₀.rebate a (Hom.id X) ⊤ ⊥=a.fee i ⊤:=by
 unfold rebate fee
 refine Scale.sumOn_congr t.pays (a₀.legal_refund_p a _ _ _) (a.legal_wear_p a₀.legal_hot hi ⊤) ?_
 intro p hp
 rw [(hs hp).refund_eq,wear,Hom.id_pass,sup_bot_eq,
   a.red_bot (t.only hp),Hom.pass_bot,a₀.red_top (t.only hp),Hom.image_top]
set_option maxHeartbeats 1100000 in
lemma Shrink.of_le (he:s≤t.r) (hi:Legal i)
   (hs:∀ {p},p∈t.pays→a₀.Spec a p (Hom.id X) (i p))
   (pole:eq30 (s.v) (a₀.pole a (Hom.id X)) (0))
   (vol:leQ30 (s.v) (a.vol) (a₀.vol+a.fee i ⊤)):
   a.Shrink a₀ i s:=by
 refine ⟨he,hi,hs,pole,?_⟩
 have v:=a₀.grade_rebate a (Hom.id X) ⊤ ⊥ (a₀.mod_vol t.fast) (by rw [a.d_bot,Scale.R.val_zero];exact t.r.mod_zero) (zeroMod30 pole he)
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_top _ _,d_top _ _,
   d_bot _ _,d_bot _ _,rebate_top hi hs] at v
 exact vol30 he pole v vol
lemma Arrow.volume_gap (h:a₀.Arrow a (Hom.id X) i) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.vol k - a₀.vol k) (a.mark ⊤ - a₀.mark ⊤):=by
 obtain ⟨U,hu⟩:=a.best ⊤ k
 obtain ⟨V,hv⟩:=a₀.best ⊥ k
 have up:=Graded.grade_mark h ⊤ U (a₀.mark_top.mono t.gaps.2.1.le) hu.affordable
 have lo:=Graded.grade_mark h V ⊥ hv.affordable (by rw [mark_bot];exact t.h.mod_zero)
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq] at up
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,mark_bot,mark_bot] at lo
 unfold vol d
 rw [hu.clip,hv.clip]
 exact gap30 up lo (a₀.rebate_nonneg a (Hom.id X) ⊤ U)
   (a₀.rebate_nonneg a (Hom.id X) V ⊥) (a₀.le_clip ⊤ U k) (a.le_clip ⊥ V k)
lemma Arrow.shrink (h:a₀.Arrow a (Hom.id X) i) (hi:Legal i)
   (m:leQ30 (t.r.v) (a.mark ⊤) (a₀.mark ⊤ + a.fee i ⊤)):
   a.Shrink a₀ i:=
 .of_le le_rfl hi (fun hp=>h.spec (t.only hp)) (downEq30 (h.pole t.fast) t.gaps.2.1.le)
   (by
     apply shift30 ((bounds30 (h.volume_gap t.fast) t.gaps.2.1.le).add m)
     exact le_of_eq (by ring))
end
end Curve.Bundle
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Portal
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
 {s:Obs G}
section
variable (P:Portal X X') (Q:Portal Y Y')
abbrev prod:Portal (HX.Obj.prod X Y) (HX.Obj.prod X' Y'):=
 ⟨HX.Obj.prod P.src Q.src,P.i.prod Q.i,P.j.prod Q.j⟩
lemma legal_prod:Legal (@prod G _ H):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ u=>
   plot_fun fun _ t _ v=>plot_fun fun _ w _ p=>plot_fun fun _ z _ q=>?_
 have a:=((((x.r3 r).r3 s).r3 t).r3 w).r3 z
 have b:=(((y.r3 s).r3 t).r3 w).r3 z
 have c:=((u.r3 t).r3 w).r3 z
 have e:=(v.r3 w).r3 z
 have h:=p.r3 z
 have f:=((legal_src.map a).app c).app h
 have g:=((legal_src.map b).app e).app q
 have i:=((((Hom.legal_prod.map f).app a).app g).app b).app (((legal_i.map a).app c).app h)
 have j:=((((Hom.legal_prod.map f).app c).app g).app e).app (((legal_j.map a).app c).app h)
 have o:=((legal_mk.map ((Obj.legal_prod.map a).app b)).app
   ((Obj.legal_prod.map c).app e)).app ((Obj.legal_prod.map f).app g)
 exact (o.app (i.app (((legal_i.map b).app e).app q))).app
   (j.app (((legal_j.map b).app e).app q))
lemma sees_prod {x:(HX.Obj.prod X Y).El s} {x':(HX.Obj.prod X' Y').El s}:
   (P.prod Q).Sees x x'↔P.Sees x.fst x'.fst∧Q.Sees x.snd x'.snd:=by
 simp [Sees,prod,El.exists_pair,El.ext_iff]
 aesop
lemma maps_fst:(P.prod Q).Maps P (Hom.fst ..) (Hom.fst ..):=by
 intro x x' h
 simpa using ((sees_prod ..).mp h).1
lemma maps_snd:(P.prod Q).Maps Q (Hom.snd ..) (Hom.snd ..):=by
 intro x x' h
 simpa using ((sees_prod ..).mp h).2
lemma maps_inl:P.Maps (P.prod Q) (Hom.inl ..) (Hom.inl ..):=by
 intro x x' h
 simp [sees_prod,h,Q.zero]
lemma maps_inr:Q.Maps (P.prod Q) (Hom.inr ..) (Hom.inr ..):=by
 intro x x' h
 simp [sees_prod,h,P.zero]
lemma lattice_prod:
   (P.prod Q).lattice=P.lattice.prod Q.lattice:=
 Curve.Bundle.range_prod_eq _ _
lemma ker_prod (f:HX.Hom X X') (g:HX.Hom Y Y'):
   (f.prod g).ker=f.ker.prod g.ker:=by
 apply Sub.ext;intro x;simp [El.ext_iff]
variable {P Q} [H.Rolls] {B:G.R}
lemma rollIm_prod (B:G.R):
   (HX.Obj.prod X Y).rollIm B=(X.rollIm B).prod (Y.rollIm B):=by
 apply Sub.ext;intro x;simp [HX.Obj.mem_rollIm,El.exists_pair,El.ext_iff]
lemma Valid.prod (hp:P.Valid B) (hq:Q.Valid B):
   (P.prod Q).Valid B where
 injective:=by
   rw [← Hom.ker_eq_bot_iff]
   simp only [Portal.prod,ker_prod,hp.injective.ker,hq.injective.ker]
   apply Sub.ext;intro x;simp [El.ext_iff]
 suffix_le:=by
   rw [lattice_prod,rollIm_prod]
   intro s x hx
   obtain ⟨e,f⟩:=Sub.mem_prod.mp hx
   exact Sub.mem_prod.mpr ⟨hp.suffix_le e,hq.suffix_le f⟩
 surjective:=by
   rw [← Hom.range_eq_top_iff]
   simp only [Portal.prod,Curve.Bundle.range_prod_eq,
     hp.surjective.range,hq.surjective.range]
   apply Sub.ext;intro x;simp
 ker:=by simp only [Portal.prod,ker_prod,hp.ker,hq.ker,rollIm_prod]
end
variable {I:NSA.Obj.{0}} [G.Small I]
 {A A':I→H.Obj} (P:∀ i,Portal (A i) (A' i))
abbrev pi:Portal (HX.Obj.pi (fun i=>A i)) (HX.Obj.pi (fun i=>A' i)):=
 ⟨HX.Obj.pi (fun i=>(P i).src),Hom.block (fun i=>(P i).i),Hom.block (fun i=>(P i).j)⟩
lemma legal_pi:Legal (@pi G _ H):=by
 refine legal_fun fun _ _ l=>plot_fun fun _ r _ e=>plot_fun fun _ s _ a=>
   plot_fun fun _ t _ b=>plot_fun fun _ w P p=>?_
 have i:=(((l.r3 r).r3 s).r3 t).r3 w
 have k:=((e.r3 s).r3 t).r3 w
 have u:=(a.r3 t).r3 w
 have v:=b.r3 w
 have f:Plot (fun j n=>(P j n).src):=by
   refine plot_fun fun _ m _ c=>?_
   exact ((legal_src.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
 have m:=((HX.Obj.legal_pi (C:=H)).map i).app k
 have h:=((legal_mk.map (m.app u)).app (m.app v)).app (m.app f)
 have d:=(((Hom.legal_block (C:=H)).map i).app k).app f
 refine (h.app ((d.app u).app ?_)).app ((d.app v).app ?_)
 · refine plot_fun fun _ m _ c=>?_
   exact ((legal_i.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
 · refine plot_fun fun _ m _ c=>?_
   exact ((legal_j.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
private lemma family30 (a:Legal A) (b:Legal A') (p:Legal P):
   Legal (fun i=>(P i).src)∧Legal (fun i=>(P i).i)∧Legal (fun i=>(P i).j):=
 ⟨legal_fun fun _ _ c=>((legal_src.map (a.map c)).app (b.map c)).app (p.map c),
   legal_fun fun _ _ c=>((legal_i.map (a.map c)).app (b.map c)).app (p.map c),
   legal_fun fun _ _ c=>((legal_j.map (a.map c)).app (b.map c)).app (p.map c)⟩
lemma maps_eval (i:I)
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi P).Maps (P i) (Hom.eval A i) (Hom.eval A' i):=by
 rintro _ _ ⟨z,rfl,rfl⟩
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact ⟨z.eval i,by simp (disch:=assumption) [pi]⟩
lemma maps_single (i:I)
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (P i).Maps (pi P) (Hom.single A i) (Hom.single A' i):=by
 rintro _ _ ⟨z,rfl,rfl⟩
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact ⟨Hom.single (fun i=>(P i).src) i z,by simp (disch:=assumption) [pi]⟩
lemma lattice_pi
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi P).lattice=Sub.pi (fun i=>(P i).lattice):=by
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact Hom.range_block o hA u
end Portal
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
abbrev Roof.double {G:Scale} (t:Roof G):Roof G:=
 { t with
   bar:=2*t.bar
   bar_bounds:=by
     rw [two_mul]
     exact ⟨add_pos t.bar_bounds.1 t.bar_bounds.1,t.bar_bounds.2.add t.bar_bounds.2⟩ }
lemma Roof.res_double {G:Scale} (t:Roof G):
   G.res t.double.bar=2*G.res t.bar:=by
 change G.res (2*t.bar)=_
 have u:=t.bar_bounds.2.mono (t.gaps.2.1.le.trans t.gaps.2.2.le)
 rw [two_mul,two_mul,Scale.res_add u u]
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
structure Cover (W:Curve C H t.double) (X:C.Obj) (X':HPrime→H.Obj) where
 hot:HPrime→H.Obj
 root:W.Bundle X hot
 way:∀ p,Portal (hot p) (X' p)
 legal_out:Legal X'
 legal_way':Legal way
 valid {p:HPrime}:p∈t.primes→(way p).Valid (G.res t.bar)
namespace Cover
abbrev space (W:Curve C H t.double):=
 (lawSpace (HPrime→H.Obj)).prod
   (W.space.prod ((lawSpace HPrime).hom (Portal.space H)))
instance:Law (Cover W X X') (space W):=
 Law.pull (β:=Σ h,W.Bundle X h×(∀ p,Portal (h p) (X' p))) (fun a=>⟨a.hot,a.root,a.way⟩)
instance:AllLegal (Cover W X X'):=
 ⟨fun a I=>⟨a.root.legal_hot I,legal_all a.root I,a.legal_way' I⟩⟩
lemma legal_mk:Legal (@mk G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun SI3 rI3 oI3 hI3=>?_
 refine plot_fun fun SI4 rI4 oI4 hI4=>?_
 refine plot_fun fun SI5 rI5 oI5 hI5=>?_
 refine plot_fun fun SI6 rI6 oI6 hI6=>?_
 refine plot_fun fun I rI7 v hv=>?_
 exact ⟨((((hI2.r3 rI3).r3 rI4).r3 rI5).r3 rI6).r3 rI7,
   (((hI3.r3 rI4).r3 rI5).r3 rI6).r3 rI7,
   ((hI4.r3 rI5).r3 rI6).r3 rI7⟩
lemma legal_hot:Legal (@hot G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.1
lemma legal_root:Legal (@root G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.2.1
lemma legal_way:Legal (@way G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.2.2
variable (a:Cover W X X') (b:Cover W Y Y')
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma portalPlot30 {I:Probe} {A B C D:I→HPrime→H.Obj}
   {f:∀ i p,Portal (A i p) (C i p)} {g:∀ i p,Portal (B i p) (D i p)}
   (a:Plot A) (b:Plot B) (c:Plot C) (d:Plot D) (x:Plot f) (y:Plot g):
   Plot (fun i p=>(f i p).prod (g i p)):=by
 refine plot_fun fun _ r _ p=>?_
 exact (((((Portal.legal_prod.map ((a.r3 r).app p)).app ((b.r3 r).app p)).app
   ((c.r3 r).app p)).app ((d.r3 r).app p)).app ((x.r3 r).app p)).app ((y.r3 r).app p)
private lemma legalWay30 {A B C D:HPrime→H.Obj}
   {f:∀ p,Portal (A p) (C p)} {g:∀ p,Portal (B p) (D p)}
   (a:Legal A) (b:Legal B) (c:Legal C) (d:Legal D) (x:Legal f) (y:Legal g):
   Legal (fun p=>(f p).prod (g p)):=by
 exact legal_fun fun _ _ u=>(((((Portal.legal_prod.map (a.map u)).app (b.map u)).app
   (c.map u)).app (d.map u)).app (x.map u)).app (y.map u)
end
abbrev prod:Cover W (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p)):=by
 have:Legal X':=a.legal_out
 have:Legal Y':=b.legal_out
 exact
   { hot:=fun p=>HX.Obj.prod (a.hot p) (b.hot p)
     root:=Curve.Bundle.prod a.root b.root
     way:=fun p=>(a.way p).prod (b.way p)
     legal_out:=prodObj30 a.legal_out b.legal_out
     legal_way':=legalWay30 a.root.legal_hot b.root.legal_hot a.legal_out b.legal_out a.legal_way' b.legal_way'
     valid:=fun hp=>(a.valid hp).prod (b.valid hp) }
def gainAt (U:X.Sub) (p:HPrime):=
 ((a.way p).cross (a.root.red p U)).dim - (3*G.res t.bar/2)*U.dim
def gain (U:X.Sub):=Scale.sumOn t.pays (a.gainAt U)
def mark' (U:X.Sub):=a.root.mark U+a.gain U
def red' (p:HPrime) (U:X.Sub):=(a.way p).send (a.root.red p U)
lemma legal_prod:Legal (@prod G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have u:=(((p2.r3 r3).r3 r4).r3 r5)
 have v:=((p3.r3 r4).r3 r5)
 have a:=(p4.r3 r5)
 have b:=p5
 exact ⟨prodPlot30 a.1 b.1,(((((Bundle.legal_prod.map x).app y).app a.1).app b.1).app a.2.1).app b.2.1,
   portalPlot30 a.1 b.1 u v a.2.2 b.2.2⟩
lemma legal_gainAt:Legal (@gainAt G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have u:=(p3.r3 r4)
 have p:=p4
 have r:=((((Bundle.legal_red.map x).app a.1).app a.2.1).app p).app u
 have l:=(((legal_hot.map x).app y).app a).app p
 have j:=(((legal_way.map x).app y).app a).app p
 have h:=(((Portal.legal_cross.map l).app (y.app p)).app j).app r
 exact (Scale.legal_sub.map ((Sub.legal_dim.map l).app h)).app
   ((Scale.legal_mul.map (legal_all _).plot).app ((Sub.legal_dim.map x).app u))
lemma legal_gain:Legal (@gain G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have u:=p3
 exact sumPlot30 (s:=t.pays) ((((legal_gainAt.map x).app y).app a).app u)
lemma legal_mark':Legal (@mark' G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have u:=p3
 have m:=(((Bundle.legal_mark.map x).app a.1).app a.2.1).app u
 exact (Scale.legal_add.map m).app ((((legal_gain.map x).app y).app a).app u)
lemma legal_red':Legal (@red' G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have p:=(p3.r3 r4)
 have u:=p4
 have r:=((((Bundle.legal_red.map x).app a.1).app a.2.1).app p).app u
 have l:=(((legal_hot.map x).app y).app a).app p
 have j:=(((legal_way.map x).app y).app a).app p
 exact (((Portal.legal_send.map l).app (y.app p)).app j).app r
lemma legal_gains (U:X.Sub):Legal (a.gainAt U):=by
 have:Legal X':=a.legal_out
 exact (((legal_gainAt.app (legal_all X)).app a.legal_out).app (legal_all a)).app (legal_all U)
def Passes (g:∀ p,HX.Hom (a.hot p) (b.hot p)) (f':∀ p,HX.Hom (X' p) (Y' p)):=
 ∀ p∈t.primes,(a.way p).Maps (b.way p) (g p) (f' p)
variable {I:NSA.Obj.{3}} {x:I→C.Obj} {y:I→HPrime→H.Obj}
 {f:∀ i,Cover W (x i) (y i)} {U:∀ i,(x i).Sub}
open NSA.Guide30
private lemma pw {p:I→HPrime} (hx:Petit x) (hy:Petit y)
 (hf:Petit f) (hp:Petit p):Petit (fun i=>(f i).way (p i)):=
 wayAt (pt3 (legal_hot (W:=W)) hx hy hf) hy (pt3 (legal_way (W:=W)) hx hy hf) hp
lemma twoway_gainAt {p:I→HPrime} (hx:Petit x) (hy:Petit y)
   (hf:Petit f) (hp:Petit p) (hu:Richly U):
   TwoWay (fun i=>(f i).gainAt (U i) (p i)):=by
 have:=W.fertile
 have:=W.warm
 have l:=pt3 (legal_hot (W:=W)) hx hy hf
 have r:=pt3 (legal_root (W:=W)) hx hy hf
 have e:=pt2 l hp
 have b:=pt2 hy hp
 have c:=pw hx hy hf hp
 have s:=pt3 (Portal.legal_src (H:=H)) e b c
 have i:=pg s e (pt3 (Portal.legal_i (H:=H)) e b c)
 exact (Sub.twoway_dim e (Sub.rich_inf (Bundle.rich_red hx l r hp hu)
   (Hom.rich_image s e (Sub.rich_petit s (Petit.of_knotted
     (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted s))
     fun I=>plot_fun fun J r x a=> Plot.app (Sub.legal_top J) (Plot.app (s.legal J) a))) i))).sub
      ((Sub.twoway_dim hx hu).mul_left (.const _))
lemma twoway_gain (hx:Petit x) (hy:Petit y)
   (hf:Petit f) (hu:Richly U):
   TwoWay (fun i=>(f i).gain (U i)):=by
 exact total (s:=t.pays) (f:=fun i=>(f i).gainAt (U i)) fun _ r hr _ hp=>
  twoway_gainAt (hx.pull r hr) (hy.pull r hr) (hf.pull r hr) hp (hu.pull r hr)
end Cover
open NSA.Guide30
def modified (W:Curve C H t.double):Curve C H t where
 Bundle:=Cover W
 space:=Cover.space W
 mark':=Cover.mark'
 red':=Cover.red'
 prod':=Cover.prod
 Arrow' a b f f':=∃ g,a.root.Arrow b.root f g∧a.Passes b g f'
 legal_hot':=Cover.legal_out
 legal_mark':=Cover.legal_mark'
 legal_red':=Cover.legal_red'
 legal_prod':=Cover.legal_prod
 fertile:=W.fertile
 warm:=W.warm
 reward_mark':=fun x y a u=>
   (Bundle.reward_mark x (pt3 (Cover.legal_hot (W:=W)) x y a)
     (pt3 (Cover.legal_root (W:=W)) x y a) u).add (Cover.twoway_gain x y a u).reward
 rich_red':=by
   have:=W.warm
   intro I X Y a p U x y h k u
   have l:=pt3 (Cover.legal_hot (W:=W)) x y h
   have r:=pt3 (Cover.legal_root (W:=W)) x y h
   have e:=pt2 l k
   have b:=pt2 y k
   have c:=Cover.pw x y h k
   have s:=pt3 (Portal.legal_src (H:=H)) e b c
   exact Hom.rich_image s b
    (Hom.rich_preimage s e (Bundle.rich_red x l r k u)
     (pg s e (pt3 (Portal.legal_i (H:=H)) e b c)))
    (pg s b (pt3 (Portal.legal_j (H:=H)) e b c))
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
def label:W.modified.Bundle X X':=a
lemma legal_label:Legal (@label G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 a ha=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 i₀))
 have hX:Plot X:=((hI0.r3 rI1).r3 rI2)
 let X':=fun i₀:I=>oI1 (rI2 i₀)
 have hX':Plot X':=(hI1.r3 rI2)
 exact ha
lemma prod_label:(Curve.Bundle.prod a.label b.label)=(a.prod b).label:=rfl
lemma mark_label (U:X.Sub):
   a.label.mark U=a.root.mark U+a.gain U:=rfl
lemma red_label (p:HPrime) (U:X.Sub):
   a.label.red p U=(a.way p).send (a.root.red p U):=rfl
lemma arrow {f g f'} (h:a.root.Arrow b.root f g)
   (hp:a.Passes b g f'):a.label.Arrow b.label f f':=⟨_,h,hp⟩
lemma arrow_label {f f'}:
   a.label.Arrow b.label f f'↔∃ g,a.root.Arrow b.root f g∧a.Passes b g f':=Iff.rfl
lemma exists_label (a:W.modified.Bundle X X'):
   ∃ c:Cover W X X',a=c.label:=⟨a,rfl⟩
end Cover
end Curve
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
variable [W.Sound]
namespace Cover
omit [W.Sound] in
lemma ind
   {motive:W.modified.Bundle X X'→Prop}
   (label:∀ a:Cover W X X',motive a.label)
   (a:W.modified.Bundle X X'):motive a:=label a
variable (a:Cover W X X')
lemma gain_bot:a.gain ⊥=0:=by
 unfold gain
 rw [Scale.sumOn_congr t.pays (a.legal_gains ⊥)
   (g:=fun _=>0) (legal_fun fun _ _ _=>(legal_all _).plot) (fun p hp=>by
     simp [gainAt,a.root.red_bot (t.only hp),Portal.cross])]
 have:=Scale.count_slim G t.pays
 exact reval_zero (HMeasure.count t.pays)
lemma mod_gain (U:X.Sub):t.r.Mod (a.gain U):=by
 refine budget_sumOn t.pays ?_ (a.legal_gains U)
 intro p hp
 have h:t.r.Mod (a.hot p).dim:=a.root.mod_dim_hot (t.only hp)
 have hu:t.r.Mod U.dim:=a.root.mod_sub_dim U
 unfold gainAt
 exact mod30 (mod_le30 (Sub.dim_nonneg _) (Sub.dim_le _) h)
   (mod_res30 t.bar_bounds.2 (t.gaps.2.1.le.trans t.gaps.2.2.le)) hu
variable [W.IsFree]
omit [W.Sound] in
lemma free_red_doubled (hp:p∈t.primes) (U:X.Sub):
   (a.root.red p U).Free (2*G.res t.bar) U.dim:=by
 rw [← t.res_double]
 exact a.root.free_red hp U
lemma free_doubled (hp:p∈t.primes):
   (a.hot p).Free (2*G.res t.bar) X.dim:=by
 rw [← t.res_double]
 exact a.root.free hp
end Cover
variable [W.IsFree]
instance:W.modified.IsFree where
 free_red a p hp U:=by
   exact (a.valid hp).free_send (a.free_doubled hp) (a.free_red_doubled hp U)
instance:W.modified.Sound where
 mod_dim a:=by
   exact a.root.mod_dim
 mark_bot a:=by
   induction a using Cover.ind with | label a=>
   simp [Cover.mark_label,a.gain_bot,a.root.mark_bot]
 mark_top a:=by
   induction a using Cover.ind with | label a=>
   rw [a.mark_label]
   have:t.r.Mod (a.root.mark ⊤):=a.root.mark_top
   exact this.add (a.mod_gain ⊤)
 mark_upper a U:=by
   induction a using Cover.ind with | label a=>
   rw [a.mark_label]
   have:t.r.Mod (max (a.root.mark U) 0):=a.root.mark_upper U
   exact mark30 this (a.mod_gain U)
 red_top a p hp:=by
   induction a using Cover.ind with | label a=>
   rw [a.red_label,a.root.red_top hp]
   exact (a.way _).send_top (a.valid hp).surjective
 dim_red a p hp U:=(a.free_red hp U).dim
 red_mono a p hp:=by
   exact (a.way _).send_mono.comp (a.root.red_mono hp)
 arrow_zero a b:=by
   exact a.arrow b (a.root.arrow_zero b.root) (fun _ _=>Portal.maps_zero ..)
 arrow_id a:=by
   exact a.arrow a a.root.arrow_id (fun _ _=>Portal.maps_id ..)
 arrow_add hf hg:=by
   obtain ⟨_,hf,ef⟩:=hf
   obtain ⟨_,hg,eg⟩:=hg
   exact ⟨_,hf.add hg,fun p hp=>(ef p hp).add (eg p hp)⟩
 arrow_neg hf:=by
   obtain ⟨_,hf,ef⟩:=hf
   exact ⟨_,hf.neg,fun p hp=>(ef p hp).neg⟩
 arrow_comp hg hf:=by
   obtain ⟨_,hf,ef⟩:=hf
   obtain ⟨_,hg,eg⟩:=hg
   exact ⟨_,hg.comp hf,fun p hp=>(eg p hp).comp (ef p hp)⟩
 arrow_inl a b:=by
   exact ⟨_,a.root.arrow_inl b.root,fun p _=>(a.way p).maps_inl (b.way p)⟩
 arrow_inr a b:=by
   exact ⟨_,a.root.arrow_inr b.root,fun p _=>(a.way p).maps_inr (b.way p)⟩
 arrow_fst a b:=by
   exact ⟨_,a.root.arrow_fst b.root,fun p _=>(a.way p).maps_fst (b.way p)⟩
 arrow_snd a b:=by
   exact ⟨_,a.root.arrow_snd b.root,fun p _=>(a.way p).maps_snd (b.way p)⟩
 arrow_red hf p hp U:=by
   obtain ⟨_,hf,ef⟩:=hf
   exact (ef p hp).image (hf.red hp U)
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
lemma spec {f g f'} (h:a.root.Spec b.root p f g)
   (hp:(a.way p).Maps (b.way p) g f'):
   a.label.Spec b.label p f f':=by
 apply Spec.of_le (t:=t) h.mem
 rw [prod_label,red_label]
 change ((a.way p).prod (b.way p)).send
   ((Curve.Bundle.prod a.root b.root).red p f.graph)≤_
 rw [h.graph,Sub.le_iff]
 intro x' hx'
 obtain ⟨x,hx,e⟩:=(Portal.mem_send ..).mp hx'
 obtain ⟨e₁,e₂⟩:=(Portal.sees_prod ..).mp e
 exact Hom.mem_graph.mpr
   ((hp e₁).unique (b.valid h.mem).injective (by rwa [Hom.mem_graph.mp hx]))
end Cover
end Curve
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
open scoped Tally
variable [W.Graded] [W.IsFree]
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
lemma grade_gain {f f' g}
   (h:a.root.Arrow b.root f g) (pass:a.Passes b g f')
   (U:X.Sub) (V:Y.Sub):
   a.gain U+b.gain V+a.label.rebate b.label f U V≤
   a.gain (f.stop U V)+b.gain (f.pass U V)+a.root.rebate b.root f U V:=by
 have:Legal X':=a.legal_out
 have:Legal Y':=b.legal_out
 unfold gain rebate
 refine sum30 t.pays (a.legal_gains U) (b.legal_gains V)
   (a.label.legal_refund_p b.label f U V) (a.legal_gains _) (b.legal_gains _)
   (a.root.legal_refund_p b.root f U V) ?_
 intro p hp
 have ok:=t.only hp
 have s:=h.spec ok
 rw [((a.arrow b h pass).spec ok).refund_eq,s.refund_eq_stop,
     red_label,red_label,red_label]
 have k:=(pass p ok).grade (b.valid ok).injective
   _ (a.root.red p (f.stop U V)) _ _ (s.pass_le U V)
 have le {A B:(a.hot p).Sub} (h:B≤A):A.leak B=A.dim - B.dim:=by
   rw [Sub.leak,inf_of_le_right h]
 rw [le (s.le_stop U V)] at k
 unfold gainAt
 have d:=congrArg (fun x:G.R=>3*G.res t.bar/2*x) (f.dim_stop_pass U V)
 rw [mul_add,mul_add] at d
 linarith only [k,d]
omit [W.IsFree] in
lemma mod_root_mark (U:X.Sub)
   (hu:t.h.Mod (a.label.mark U)):
   t.h.Mod (a.root.mark U):=by
 rw [mark_label] at hu
 rw [Scale.R.val_add] at hu
 simpa only [add_sub_cancel_right] using hu.sub ((a.mod_gain U).mono t.gaps.2.1.le)
end Cover
instance:W.modified.Graded where
 grade_mark:=by
   intro X Y X' Y' a b f f'
   induction a using Cover.ind with | label a=>
   induction b using Cover.ind with | label b=>
   intro h U V hu hv
   obtain ⟨g,hg,hp⟩:=(a.arrow_label b).mp h
   have up:=Graded.grade_mark hg U V (a.mod_root_mark U hu) (b.mod_root_mark V hv)
   simp only [Cover.mark_label]
   have q:=Scale.R.val_le.mpr (a.grade_gain b hg hp U V)
   apply shift30 up
   simp only [Scale.R.val_add] at q ⊢
   linarith only [q]
namespace Cover
variable (a:Cover W X X')
variable (Q:∀ p,Portal (a.hot p) (Y' p))
 (hy:Legal Y') (hq:Legal Q)
 (v:∀ {p},p∈t.primes→(Q p).Valid (G.res t.bar))
abbrev recut:Cover W X Y':=
 ⟨a.hot,a.root,Q,hy,hq,v⟩
set_option maxHeartbeats 1100000 in
lemma shrink [C.Compact] (i:∀ p,HX.Hom (Y' p) (X' p)) (hi:Legal i)
   (h:∀ p∈t.primes,(Q p).Maps (a.way p) (Hom.id _) (i p)):
   a.label.Shrink (a.recut Q hy hq v).label i:=by
 let b:=a.recut Q hy hq v
 have f:b.label.Arrow a.label (Hom.id X) i:=b.arrow a a.root.arrow_id h
 refine Arrow.shrink f hi ?_
 have:Legal X':=a.legal_out
 have e:a.gain ⊤ - b.gain ⊤=a.label.fee i ⊤:=by
   unfold gain fee
   refine diff30 t.pays (a.legal_gains ⊤) (b.legal_gains ⊤)
     (a.label.legal_wear_p b.label.legal_hot hi ⊤) ?_
   intro p hp
   rw [wear,red_label,(h p (t.only hp)).leak_range (a.valid (t.only hp)) (v (t.only hp))]
   simp [gainAt,b,recut]
 change AlmostLE t.r.v (a.root.mark ⊤ + a.gain ⊤).val
  (a.root.mark ⊤ + b.gain ⊤ + a.label.fee i ⊤).val
 rw [← e,add_assoc,add_sub_cancel]
 exact AlmostLE.refl _
end Cover
end Curve
end Square
end
end
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Pin21
namespace Stamp
def notch (s:Stamp) (n i:ℕ):Stamp :=
  { s with
    t:=min s.t (((max i 1:ℕ):ℝ)/(max n 1:ℕ))
    t_pos:=lt_min s.t_pos (by positivity) }
end Stamp
namespace Params
variable (z:Params)
def notch (s:Slot) (i:(fixed ℕ)):Slot :=
  (Prog.read ((_:(_:(_:PUnit.{1})×Stamp)×ℕ)×ℕ) (fun ρ=>Stamp) (fun ρ=>ρ.1.1.2.notch ρ.1.2 ρ.2) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Stamp) _ Prog.empty (s)) (z.toSettings.9)) (i)) _ (zc (fun w0=>(zx (z.toSettings.9) (zs (ℕ)) (fun w1 w2=>(zx (s) (zs (Stamp)) (fun w3 w4=>(zx (i) (zs (ℕ)) (fun w5 w6=>(zb (zg (zm (zm (zm zk w4) w2) w6) (zs (Stamp)))))))))))))
variable (s:Slot) (i:(fixed ℕ))
@[simp] theorem notch_I:(z.notch s i).I=s.I:=by
  refine (askB1 (adB1 (adB1 (adB1 start s) z.n) i) _).use ?_
  rintro ⟨⟨⟨_,s⟩,capture⟩,i⟩
  rfl
lemma notch_le:z.notch s i ≤ s:=by
  rw [Slot.le_def,notch_I,HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩, ?_⟩
  refine (askB1 (adB1 (adB1 (adB1 start s) z.n) i) _).use ?_
  rintro ⟨⟨⟨_,s⟩,capture⟩,i⟩
  apply min_le_left
lemma notch_mono {i j:(fixed ℕ)} (h:i≤j):z.notch s i≤z.notch s j:=by
  rw [Slot.le_def,notch_I,notch_I,HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩, ?_⟩
  revert h
  refine (askB1 (adB1 (adB1 (adB1 (adB1 start s) z.n) i) j) _).use ?_
  rintro ⟨⟨⟨⟨_,s⟩,capture⟩,i⟩,j⟩ h
  simp only [Stamp.notch]
  gcongr
lemma notch_t:(z.notch s i).t=min s.t ((max (i:(fixed ℝ)) 1)/z.n):=by
  have h:=z.n_pos
  revert h
  refine (askB1 (adB1 (adB1 (adB1 start s) z.n) i) _).use ?_
  rintro ⟨⟨⟨_,s⟩,capture⟩,i⟩ h
  simp [Stamp.notch,max_eq_left (show 1≤_ from h)]
lemma notch_m:(z.notch s i).m z.n=min (s.m z.n) (max i 1):=by
  have h:=z.n_pos
  revert h
  refine (askB1 (adB1 (adB1 (adB1 start s) z.n) i) _).use ?_
  rintro ⟨⟨⟨_,s⟩,capture⟩,i⟩ h
  simp only [Stamp.m,Stamp.notch,max_eq_left (show 1≤_ from h)]
  rw [mul_min_of_nonneg _ _ (by positivity),mul_div_cancel₀ _ (by positivity),
    Monotone.map_min Nat.ceil_mono,Nat.ceil_natCast]
lemma notch_zero_mu:z.G.res (z.notch s 0).mu=0:=by
  unfold Slot.mu Slot.ell
  rw [notch_I,notch_t]
  rw [show ((0:(fixed ℕ)):(fixed ℝ))=0 by refine (askB1 start _).use ?_;intro;simp]
  rw [max_eq_right zero_le_one]
  have hT:Grow z.sharp.v 1 ((z.T:(fixed ℝ))^4):=by
    simpa only [one_pow] using z.bounds.1.grow.pow 4
  have hn:Much z.G.v 1 (z.n:(fixed ℝ)) :=
    (hT.trans_much z.bounds.2).shrink (Scale.le_def.mp z.sharp_ge)
  have hn0:0<(z.n:(fixed ℝ)):=z.toSettings.on_n.1
  have ht:Much z.G.v (min s.t (1/(z.n:(fixed ℝ)))) 1 :=
    hn.invTiny.of_bound (le_min s.t_pos.le (div_nonneg zero_le_one hn0.le))
      ((min_le_right ..).trans (one_div _).le)
  have h:=ht.mul_bounded (Grow.of_nonneg_le s.I.ell_pos.le s.ell_lt.le)
  exact Scale.res_eq (z:=0) (AlmostEq.ofTiny h)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
variable [FlagTheory.{u}]
variable {n k:ℕ} {L M:Type u} [RankLat L] [RankLat M] {m:Meter (F L)}
variable {moves:Moves n k} {d:ℝ} {S H:F L}
open Filter Topology
namespace Schedule
variable (s:Schedule m moves S)
def gain (H:F L):ℝ:=pair H (s.T (Fin.last n)) - pair H (s.T 0)
lemma won_bound {f:Family m moves} {v:ℝ} {nearby:F L}
    (invariant:Invariant m moves H) (approx:dist nearby H≤1)
    (win:f.Won S nearby v) :
    v ≤ s.gain H+n*k*(6*tail)+3 * √n:=by
  have lim:=(((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d*(n*k*(6*tail)))).add_const (f.d*(3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h
  have close:=((f.proj q).dist_le nearby H).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a:=s.carries_bound invariant (r:=3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d),Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]
variable {α:Type*}
lemma switching (leaf:α→F L) (good:α→Prop) [DecidablePred good]
    (leaf_invariant:∀ a,Invariant m moves (leaf a)) (orthog:∀ a,pair (leaf a) S=0)
    (invariant:Invariant m moves H)
    (tree:Blend α) (approx:dist (tree.eval leaf) H≤1)
    (many:9/10≤tree.avg (fun a=>if good a then 1 else 0))
    {v:ℝ} (hv:0<v) (avail:Winnable m moves S leaf good v) :
    0.8*v ≤ s.gain H+n*k*(6*tail)+3 * √n:=by
  let indicator a:=if good a then (1:ℝ) else 0
  have key (t:Blend α):∃ req:Finset α, ∀ f:Family m moves,
      (∀ a∈req,good a → ∀ᶠ q in cofinite,(f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2*t.avg indicator - 1)*v):=by
    induction t with
    | leaf a =>
      refine ⟨{a},fun f h=>Family.won_of_eventually ?_⟩
      by_cases ha:good a
      · norm_num [Blend.avg,indicator,ha]
        exact h a (by simp) ha
      · exact .of_forall fun q=>(f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg,indicator,ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A,hA⟩:=hl
      obtain ⟨B,hB⟩:=hr
      classical
      refine ⟨A ∪ B,fun f h => ?_⟩
      rw [Blend.avg,Blend.eval]
      convert (hA f (fun a ha=>h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha=>h a (Finset.mem_union_right _ ha))) u using 1
      all_goals first | rfl | ring
  obtain ⟨req,hr⟩:=key tree
  obtain ⟨f,hf⟩:=avail req
  apply le_trans _ (s.won_bound invariant approx (hr f hf))
  change 9/10≤tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le
end Schedule
end Terminal
end OAI.NumberTheory.RFS
end
