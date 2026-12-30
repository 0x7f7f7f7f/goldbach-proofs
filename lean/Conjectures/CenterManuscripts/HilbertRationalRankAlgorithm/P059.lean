import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P056
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P058
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.SetTheory.Cardinal.Finite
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
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.Panels
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj RC
variable {G:Scale} {κ:Sig G} {H:HX G κ}
variable {I:Type} (P:Panels H I) (i:I)
variable {X Y Z:H.Obj}
abbrev part (X:H.Obj):=(P.proj i X).image ⊤
abbrev mask (X:H.Obj):=(P.part i X).obj
lemma mem_part {s} (x:X.El s):((P.part i X).contains x)↔P.proj i X x=x:=by
  simp only [part,mem_image,Sub.mem_top,true_and]
lemma maps (f:(HX.Hom X Y)):f.image (P.part i X)≤P.part i Y:=by
  intro _ y h
  obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp h
  rw [mem_part,P.natural_apply,(P.mem_part i x).mp hx]
def map (f:(HX.Hom X Y)):(HX.Hom (P.mask i X) (P.mask i Y)):=f.subMap _ _ (P.maps i f)
abbrev inc (X:H.Obj):=(P.part i X).inc
lemma inc_map {s} (f:(HX.Hom X Y)) (x:(P.mask i X).El s) :
    P.inc i Y (P.map i f x)=f (P.inc i X x):=by
  exact Hom.inc_subMap ..
lemma map_id:P.map i (Hom.id X)=Hom.id (P.mask i X):=by
  apply HX.Hom.ext;intro x
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply,Hom.id_apply]
lemma map_add (f g:(HX.Hom X Y)):P.map i (f+g)=P.map i f+P.map i g:=by
  apply HX.Hom.ext;intro x
  apply (P.part i Y).inc_injective
  rw [P.inc_map,Hom.add_apply,Hom.add_apply,Hom.apply_add,P.inc_map,P.inc_map]
lemma map_comp (g:(HX.Hom Y Z)) (f:(HX.Hom X Y)) :
    P.map i (g.comp f)=(P.map i g).comp (P.map i f):=by
  apply HX.Hom.ext;intro x
  apply (P.part i Z).inc_injective
  rw [P.inc_map,Hom.comp_apply,Hom.comp_apply,P.inc_map,P.inc_map]
lemma map_proj:P.map i (P.proj i X)=Hom.id (P.mask i X):=by
  apply HX.Hom.ext;intro x
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply]
  exact (P.mem_part i _).mp (Sub.inc_mem ..)
def shade (U:X.Sub):(P.mask i X).Sub:=(P.inc i X).preimage U
lemma inc_shade (U:X.Sub) :
    (P.inc i X).image (P.shade i U)=(P.proj i X).image U:=by
  rw [shade,Hom.image_preimage,inc,Sub.inc_range]
  apply HX.Obj.Sub.ext;intro x
  simp only [Sub.mem_inf,Sub.mem_top,mem_image]
  tauto
private lemma inj_image:Function.Injective (P.inc i X).image :=
  Function.LeftInverse.injective (g:=(P.inc i X).preimage)
    (P.part i X).inc_injective.preimage_image
lemma shade_inf (U V:X.Sub) :
    P.shade i (U⊓V)=P.shade i U⊓P.shade i V:=Hom.preimage_inf ..
lemma shade_top:P.shade i (⊤ : X.Sub) = ⊤ :=
  (P.inc i X).preimage_top
lemma shade_sup (U V:X.Sub) :
    P.shade i (U⊔V)=P.shade i U⊔P.shade i V:=by
  apply P.inj_image i
  simp only [Hom.image_sup,inc_shade]
lemma shade_preimage (f:(HX.Hom X Y)) (V:Y.Sub) :
    P.shade i (f.preimage V)=(P.map i f).preimage (P.shade i V):=by
  apply HX.Obj.Sub.ext;intro x
  erw [shade,shade,Hom.mem_preimage,Hom.mem_preimage,Hom.mem_preimage,Hom.mem_preimage,inc_map]
lemma shade_image (f:(HX.Hom X Y)) (U:X.Sub) :
    P.shade i (f.image U)=(P.map i f).image (P.shade i U):=by
  apply P.inj_image i
  have e:(P.inc i Y).comp (P.map i f)=f.comp (P.inc i X):=by
    apply HX.Hom.ext;intro x
    exact (Hom.comp_apply (P.inc i Y) (P.map i f) x).trans <|
      (P.inc_map i f x).trans (Hom.comp_apply f (P.inc i X) x).symm
  rw [inc_shade, ← Hom.image_comp,P.natural, ← Hom.image_comp,e,Hom.image_comp,
    Hom.image_comp,inc_shade]
lemma leak_shade (U V:X.Sub) :
    (P.shade i U).leak (P.shade i V) =
      ((P.proj i X).image U).leak ((P.proj i X).image V):=by
  rw [← P.inc_shade, ← P.inc_shade]
  exact ((P.part i X).inc_injective.leak_image ..).symm
variable [H.Rolls]
lemma shade_roll (U:X.Sub) (d:G.R) :
    P.shade i (U.roll d)=(P.shade i U).roll d:=by
  apply P.inj_image i
  simp only [Hom.image_roll,inc_shade]
lemma brief_shade {U:X.Sub} (k:Brief U):Brief (P.shade i U) :=
  k.preimage _
lemma bar_mask {B:G.R} (b:0<B) (h:Bar B X) :
    Bar B (P.mask i X):=by
  obtain ⟨m,hf,hb⟩:=h
  have k:(P.part i X).Free B ((P.part i X).dim/B) :=
    P.free_image i hf (by rw [mul_div_cancel₀ _ b.ne'])
  refine ⟨_,Sub.free_obj.mpr k,?_⟩
  have le:(P.part i X).dim/B ≤ m:=by
    rw [div_le_iff₀ b,mul_comm, ← hf.dim]
    exact Sub.dim_le _
  (exact Grow.boundedBy hb (Sub.Free.mass_nonneg k b) le)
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
def Matches (f:(HX.Hom X Y)) (g:(OAI.NumberTheory.RFS.Tower.Hom (P.tower h) (P.tower k))):Prop :=
  ∀ {a b z x},P.Near h a b z x→P.Near k a b (g z) (f x)
lemma has_match (f:(HX.Hom X Y)):∃ g,P.Matches h k f g:=by
  have step (a b):∃ g:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((P.tower h).bar a b) ((P.tower k).bar a b)),
      ∀ x,g (P.atBand h a b x)=P.atBand k a b (f x):=by
    obtain ⟨g,hg,e⟩:=P.slide h k f 0 (add_zero a).ge (add_zero b).ge
    exact ⟨⟨_,M.zero.mp hg⟩,fun x=>by simpa [St.cast_zero] using! e x⟩
  choose g e using step
  obtain ⟨g',hg',ee⟩:=(P.tower h).liftHom (P.tower k) g (by
    intro s a b c d ha hb x
    obtain ⟨x,rfl⟩:=P.at_surj h a b x
    rw [e]
    change g c d ((P.bars h).tower.bars.shift s ha hb (P.atBand h a b x)) =
      (P.bars k).tower.bars.shift s ha hb (P.atBand k a b (f x))
    rw [Tower.Bars.tower_shift,Tower.Bars.tower_shift]
    change g c d (P.shift h s ha hb (P.atBand h a b x))=P.shift k s ha hb (P.atBand k a b (f x))
    rw [shift_at,shift_at,e,Hom.apply_roll])
  refine ⟨g',fun {a b z x} hx=>⟨hg' a hx.mem, ?_⟩⟩
  exact (ee a b ⟨z,hx.mem⟩).symm.trans (by rw [hx.choose_spec,e])
def map (f:(HX.Hom X Y)):(OAI.NumberTheory.RFS.Tower.Hom (P.tower h) (P.tower k)) :=
  (P.has_match h k f).choose
lemma near_map (f):P.Matches h k f (P.map h k f) :=
  (P.has_match h k f).choose_spec
lemma map_eq {f g} (hg:P.Matches h k f g):P.map h k f=g:=by
  apply Tower.Hom.ext;intro z
  obtain ⟨a,ha⟩:=(P.tower h).cover z
  letI:AddCommGroup (P.tower k).α:=(P.tower k).group
  refine sub_eq_zero.mp ((P.tower k).sep _ (fun b => ?_))
  obtain ⟨x,hx⟩:=P.near_of_mem h ha b
  exact (P.near_map h k f hx).close (hg hx)
lemma map_id:P.map h h (Hom.id X)=(P.tower h).id:=by
  apply P.map_eq
  intro a b z x hx
  simpa using! hx
lemma map_add (f g):P.map h k (f+g)=P.map h k f+P.map h k g:=by
  apply P.map_eq
  intro a b z x hx
  simpa using! (P.near_map h k f hx).add (P.near_map h k g hx)
lemma map_comp (g f) :
    P.map h l (Hom.comp g f)=(P.map k l g).comp (P.map h k f):=by
  apply P.map_eq
  intro a b z x hx
  simpa using! P.near_map k l g (P.near_map h k f hx)
end OAI.NumberTheory.RFS.RC.Heating.Vessel
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
namespace Tower.Lat
variable {D:Stage} {M:D.Motion} {X Y:Tower M}
lemma cut_pass {f:(OAI.NumberTheory.RFS.Tower.Hom X Y)} {L K S:X.Lat} {L' K' T P:Y.Lat}
    (h:f.Sends L L') (k:f.Sends K K')
    (s:S≤L) (t:T≤L')
    (e:P.sg=S.sg.map f.toAdd⊔T.sg) :
    P.cut L' K'=(f.win h k).map (S.cut L K)⊔T.cut L' K':=by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨z,hz⟩,b,rfl⟩:=mem_cut.mp hz
    change z∈P.sg at b
    rw [e] at b
    obtain ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩:=AddSubgroup.mem_sup.mp b
    let u:L.sg:=⟨x,s hx⟩
    refine Stage.Obj.Cut.mem_sup.mpr ⟨_,
      Stage.Obj.Hom.mem_map.mpr ⟨_,mem_cut.mpr ⟨u,hx,rfl⟩,rfl⟩,
      _,mem_cut.mpr ⟨⟨y,t hy⟩,hy,rfl⟩,?_⟩
    rw [f.win_cls, ← map_add];rfl
  · apply sup_le
    · intro z hz
      obtain ⟨x,gx,rfl⟩:=Stage.Obj.Hom.mem_map.mp hz
      obtain ⟨x,hx,rfl⟩:=mem_cut.mp gx
      rw [f.win_cls]
      refine mem_cut.mpr ⟨_,?_,rfl⟩
      change _∈P.sg
      rw [e]
      exact AddSubgroup.mem_sup_left ⟨_,hx,rfl⟩
    · apply cut_mono
      change T.sg≤P.sg
      rw [e]
      exact le_sup_right
end Tower.Lat
namespace RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
variable {read:∀ X:H.Obj,X.Sub→X.Sub→G.R}
  {P:Heat H B read M} {X Y Z:H.Obj} {x y z:Tower M}
namespace Heat.Link
variable {l:P.Link X x} {m:P.Link Y y}
  {R:X.Sub} {r:x.Sub} {S:Y.Sub} {s:y.Sub}
lemma Models.pass {U:X.Sub} {V:Y.Sub} (u:Brief U) (v:Brief V)
    (hr:l.Models R r) (hs:m.Models S s)
    {f:(HX.Hom X Y)} (le:f.image U≤V) :
    (m.lat (f.image R⊔S⊔V)).cut m.base (m.lat V) =
      ((l.map m f).win (l.sends m f) (l.sends_lat m f u v le)).map
        (r.cut l.base (l.lat U))⊔s.cut m.base (m.lat V):=by
  rw [← hr.cut u, ← hs.cut v]
  refine Lat.cut_pass _ _ (l.lat_le_base (u.mono le_sup_right))
    (m.lat_le_base (v.mono le_sup_right)) ?_
  rw [← l.lat_image m f (u.mono le_sup_right) (v.mono le_sup_right),HX.Hom.image_sup,
    sup_assoc,sup_assoc,sup_eq_right.mpr (le.trans le_sup_right)]
lemma Models.defect (unit:M.unit=1)
    {L K:x.Lat} {L' K':y.Lat} {U:X.Sub} {V:Y.Sub}
    (eL:l.base=L) (eL':m.base=L')
    (eK:l.lat U=K) (eK':m.lat V=K')
    (u:Brief U) (v:Brief V)
    (hr:l.Models R r) (hs:m.Models S s)
    {T t} (ht:m.Models T t)
    {f:(HX.Hom X Y)} (le:f.image U≤V) (pass:f.image R⊔S≤T)
    (h:(l.map m f).Sends L L') (k:(l.map m f).Sends K K') :
    HasSt (read Y (T⊔V) (f.image R⊔S⊔V))
      (len (t.cut L' K') -
        len (((l.map m f).win h k).map (r.cut L K)⊔s.cut L' K')):=by
  subst L L' K K'
  have j:=v.mono (show V≤T⊔V from le_sup_right)
  have w:=v.mono (show V≤f.image R⊔S⊔V from le_sup_right)
  rw [← ht.cut v, ← Models.pass u v hr hs le,
    Lat.len_cut_of_le (m.lat_le v le_sup_right) (m.lat_le_base j),
    Lat.len_cut_of_le (m.lat_le v le_sup_right) (m.lat_le_base w),
    unit,one_mul,one_mul,sub_sub_sub_cancel_right,
    ← gap_of_ge (m.lat_le w (sup_le_sup_right pass _))]
  exact m.lat_st j w
end OAI.NumberTheory.RFS.RC.Heat.Link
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
variable (l:P.Link X x) (m:P.Link Y y)
variable {f:(HX.Hom X Y)}
lemma reflects (h:f.Injective) :
    (l.map m f).Reflects l.base m.base:=by
  obtain ⟨a,u,-⟩:=l.bar
  obtain ⟨b,v,-⟩:=m.bar
  have g:f.range.Free B a:=by
    rw [← f.image_top]
    exact (HX.Obj.Sub.free_image_iff h).mpr u
  apply (l.sends m f).reflects
  intro d hd z hz k
  rw [← m.base_down hd] at k
  have eq:f.preimage (Y.rollIm (G.ofReal d))=X.rollIm (G.ofReal d):=by
    apply (show Function.LeftInverse f.preimage f.image from h.preimage_image).injective
    rw [f.image_preimage,f.image_rollIm,g.inf_rollIm v]
  rw [← l.base_down hd, ← eq,l.mem_preimage m f (brief_rollIm Y (HasSt.ofReal G d).bdd)]
  exact ⟨hz,k⟩
lemma models_range (h:f.Injective) :
    m.Models f.range (l.reflects m h).range:=by
  intro U V hu hv
  rw [← f.image_preimage,l.lat_image m f (hu.preimage f) hv]
  congr 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,((l.mem_preimage m f hu z).mp hz).2⟩
  · rintro ⟨⟨z,rfl⟩,k⟩
    exact ⟨z,(l.mem_preimage m f hu z).mpr
      ⟨(l.reflects m h z).mp (m.lat_le_base hu k),k⟩,rfl⟩
lemma exists_models (R:X.Sub) (k:Bar B R.obj):∃ r,l.Models R r:=by
  rw [← R.inc_range]
  exact ⟨_,fun {_ _} h k'=>(P.root _ k).models_range l R.inc_injective h k'⟩
end OAI.NumberTheory.RFS.RC.Heat.Link
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
variable {read:∀ X:H.Obj,X.Sub→X.Sub→G.R}
  {P:Heat H B read M} {X Y Z:H.Obj} {x y z:Tower M}
lemma Bar.prod (h:Bar B X) (k:Bar B Y):Bar B ((HX.Obj.prod X Y)):=by
  obtain ⟨a,u,ha⟩:=h
  obtain ⟨b,v,hb⟩:=k
  exact ⟨a+b,u.prod v,by (exact Grow.add ha hb)⟩
namespace Heat.Link
variable (l:P.Link X x) (m:P.Link Y y)
open HX.Hom (fst snd inl inr)
lemma map_after (n:P.Link Z z) (g:(HX.Hom Y Z)) (f:(HX.Hom X Y)) (u) :
    m.map n g (l.map m f u)=l.map n (g.comp f) u:=by
  rw [l.map_comp m n];rfl
section
variable (n:P.Link ((HX.Obj.prod X Y)) z)
def π:(OAI.NumberTheory.RFS.Tower.Hom z ((OAI.NumberTheory.RFS.Tower.prod x y))) :=
  (n.map l (fst X Y)).prod (n.map m (snd X Y))
def ι:(OAI.NumberTheory.RFS.Tower.Hom ((OAI.NumberTheory.RFS.Tower.prod x y)) z) :=
  (l.map n (inl X Y)).comp (x.fst y)+(m.map n (inr X Y)).comp (x.snd y)
lemma ι_π (w):ι l m n (π l m n w)=w:=by
  have e:(inl X Y).comp (fst X Y)+(inr X Y).comp (snd X Y)=HX.Hom.id _:=by
    apply HX.Hom.ext;intro x <;> simp <;> apply HX.Obj.El.ext <;> simp
  rw [ι,π,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.comp_apply,Tower.Hom.prod_apply]
  change l.map n (inl X Y) (n.map l (fst X Y) w) +
    m.map n (inr X Y) (n.map m (snd X Y) w)=w
  rw [map_after,map_after,← Tower.Hom.add_apply,← map_add,e,map_id];rfl
lemma π_pair {W:H.Obj} {w} (k:P.Link W w) (f:(HX.Hom W X)) (g:(HX.Hom W Y)) (u) :
    π l m n (k.map n (f.pair g) u)=(k.map l f u,k.map m g u):=by
  have a:(fst X Y).comp (f.pair g)=f:=by apply HX.Hom.ext;intro x;simp
  have b:(snd X Y).comp (f.pair g)=g:=by apply HX.Hom.ext;intro x;simp
  rw [π,Tower.Hom.prod_apply,map_after,map_after,a,b]
lemma π_inl (u):π l m n (l.map n (inl X Y) u)=(u,0):=by
  rw [show inl X Y=(HX.Hom.id X).pair 0 from by apply HX.Hom.ext;intro x <;> simp <;> apply HX.Obj.El.ext <;> simp,π_pair,map_id,map_zero]
  rfl
lemma π_inr (u):π l m n (m.map n (inr X Y) u)=(0,u):=by
  rw [show inr X Y=HX.Hom.pair 0 (HX.Hom.id Y) from by apply HX.Hom.ext;intro x <;> simp <;> apply HX.Obj.El.ext <;> simp,π_pair,map_id,map_zero]
  rfl
lemma π_ι (p):π l m n (ι l m n p)=p:=by
  rw [ι,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.comp_apply,
    show ∀ u v,(π l m n) (u+v)=(π l m n) u+(π l m n) v from (π l m n).toAdd.map_add',
    π_inl,π_inr]
  exact Prod.ext (add_zero _) (zero_add _)
end
def prod:P.Link ((HX.Obj.prod X Y)) ((OAI.NumberTheory.RFS.Tower.prod x y)) :=
  let n:=P.root _ (l.bar.prod m.bar)
  ⟨n.bar,⟨π l m n,ι l m n,ι_π l m n,π_ι l m n⟩⟩
private lemma π_prod (p):π l m (l.prod m) p=p :=
  π_ι l m (P.root _ (l.bar.prod m.bar)) p
lemma map_fst:(l.prod m).map l (fst X Y)=x.fst y:=by
  apply Tower.Hom.ext;intro p;exact congrArg Prod.fst (π_prod l m p)
lemma map_snd:(l.prod m).map m (snd X Y)=x.snd y:=by
  apply Tower.Hom.ext;intro p;exact congrArg Prod.snd (π_prod l m p)
lemma map_inl:l.map (l.prod m) (inl X Y)=x.inl y:=by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inl ..)
lemma map_inr:m.map (l.prod m) (inr X Y)=x.inr y:=by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inr ..)
lemma map_pair (k:P.Link Z z) (f:(HX.Hom Z X)) (g:(HX.Hom Z Y)) :
    k.map (l.prod m) (f.pair g)=(k.map l f).prod (k.map m g):=by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_pair ..)
lemma base_prod:(l.prod m).base=l.base.prod m.base:=by
  apply le_antisymm
  · intro p hp
    have a:=(l.prod m).sends l (fst X Y) hp
    have b:=(l.prod m).sends m (snd X Y) hp
    rw [map_fst] at a;rw [map_snd] at b;exact ⟨a,b⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    have a:=l.sends (l.prod m) (inl X Y) hu
    have b:=m.sends (l.prod m) (inr X Y) hv
    rw [map_inl] at a;rw [map_inr] at b
    have eq:(u,v)=x.inl y u+x.inr y v :=
      (Prod.ext (add_zero _) (zero_add _)).symm
    rw [eq]
    exact Lat.add_mem _ a b
end OAI.NumberTheory.RFS.RC.Heat.Link
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
namespace Heat
variable {I:Type} (P:Panels H I) (i:I)
variable {d:G.R}
def mask (Q:Heat H B (fun _ U V=>d*U.leak V) M) (b:0<B) :
    Heat H B (fun _ U V =>
      d*((P.proj i _).image U).leak ((P.proj i _).image V)) M where
  loc _ h:=Q.loc _ (P.bar_mask i b h)
  lat h U:=Q.lat (P.bar_mask i b h) (P.shade i U)
  map h k f:=Q.map (P.bar_mask i b h) (P.bar_mask i b k) (P.map i f)
  map_id h:=by rw [P.map_id,Q.map_id]
  map_add _ _ _ _:=by rw [P.map_add,Q.map_add]
  map_comp _ k _ _ _:=by rw [P.map_comp,Q.map_comp _ (P.bar_mask i b k)]
  inf _ _ _ h k:=by rw [P.shade_inf,Q.inf _ (P.brief_shade i h) (P.brief_shade i k)]
  sup _ _ _ h k:=by rw [P.shade_sup,Q.sup _ (P.brief_shade i h) (P.brief_shade i k)]
  roll _ _ _ h hd:=by rw [P.shade_roll,Q.roll _ _ (P.brief_shade i h) hd]
  preimage _ _ _ _ h _:=by
    rw [P.shade_preimage,P.shade_top]
    exact Q.preimage _ _ _ (P.brief_shade i h) _
  image _ _ _ _ _ h k:=by
    rw [P.shade_sup,P.shade_image]
    exact Q.image _ _ _ (P.brief_shade i h) (P.brief_shade i k)
  measure _ _ _ h k:=by
    rw [← P.leak_shade]
    exact Q.measure _ (P.brief_shade i h) (P.brief_shade i k)
lemma mask_proj (Q:Heat H B (fun _ U V=>d*U.leak V) M) (b:0<B)
    {X:H.Obj} {x:Tower M} (l:(Q.mask P i b).Link X x) :
    l.map l (P.proj i X)=x.id:=by
  have e:(Q.mask P i b).map l.bar l.bar (P.proj i X) =
      (Q.mask P i b).map l.bar l.bar (HX.Hom.id X):=by
    dsimp [mask]
    rw [P.map_proj,P.map_id]
  rw [← l.map_id]
  unfold Link.map
  rw [e]
end OAI.NumberTheory.RFS.RC.Heat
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
lemma Models.graph {f:(HX.Hom X Y)} {r} (h:(l.prod m).Models f.graph r) :
    r=(l.map m f).graph:=by
  apply le_antisymm
  · have g:(f.comp (HX.Hom.fst ..) - HX.Hom.snd X Y).image f.graph ≤ ⊥ := by
      rw [HX.Hom.image_le]
      intro _ _ e;simpa [sub_eq_zero] using e
    have k:=h.carries m.models_bot g
    rw [map_sub,(l.prod m).map_comp l m,map_fst,map_snd] at k
    intro z hz
    exact (Tower.Hom.mem_graph _).mpr (sub_eq_zero.mp (Sub.mem_bot.mp (k hz)))
  · have g:((HX.Hom.id X).pair f).image ⊤ ≤ f.graph:=by
      intro _ _ e
      obtain ⟨_,_,rfl⟩:=HX.Hom.mem_image.mp e
      simp
    have k:=Models.carries l.models_top h g
    rw [map_pair,map_id] at k
    rintro ⟨u,v⟩ e
    obtain rfl:l.map m f u=v:=(Tower.Hom.mem_graph _).mp e
    exact k trivial
end OAI.NumberTheory.RFS.RC.Heat.Link
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Params
variable (z:Params)
lemma B_pos:0<z.B:=by
  have m:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono z.toSettings.rG.le
  have q:=z.gaps.2.1.le_one z.gaps.2.2.1
  exact m.posRes q
end Params
lemma Chassis.free_red₂ (z:Chassis) {p A} (hp:z.Has p) (U:z.C.Zone A) :
    (z.red₂ p U).obj.Free (2*z.B) U.dim :=
  z.Q.free_red hp _
namespace Sheets
section
variable {plain:Bool} (z:Sheets plain)
lemma free_V₂_dim {p} (hp:z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.V x).dim:=by
  let D:(z.red₂ p (z.v x)).obj.Sub:=⟨z.den₂ p,bot_le,z.den₂_le p x⟩
  have d:D.obj.Free (2*z.B) z.den.dim:=by
    change (z.den₂ p).obj.Free (2*z.B) _
    rw [← z.red_den p]
    exact z.free_red₂ hp _
  exact (Obj.Sub.free_obj.mp d).quo (z.free_red₂ hp _)
lemma free_Vy_dim {p} (hp:z.Has p) (x) :
    (z.Vy x p).Free z.B (z.V x).dim :=
  (z.free_V₂_dim hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2+z.B≤2*z.B by linarith [z.B_pos])
lemma slice_surj (x p):(z.slice x p).Surjective :=
  Obj.Sub.proj_surjective _
end
variable (z:Sheets true)
lemma free_V₂' {p} (hp:z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.v x).dim :=
  z.free_red₂ hp _
lemma free_Vy' {p} (hp:z.Has p) (x) :
    (z.Vy x p).Free z.B (z.v x).dim :=
  (z.free_V₂' hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2+z.B≤2*z.B by linarith [z.B_pos])
end Sheets
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA Growth HX
variable {plain:Bool} (z:Plates plain)
variable (s:Slot) (p:HPrime) {I:NSA.Obj.{0}}
def rayCanon (t:Slot) (A:z.localMat p) :
    (HX.Hom (z.Y s p .canon) (z.Y t p .canon)) :=
  (z.resY s t p .canon).comp (z.fly s p .canon .canon A)
lemma legal_rayCanon:Legal z.rayCanon:=by unfold rayCanon;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_fly z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3)) (legal_auto Mode.canon J_3)) ‹Plot x_3›)
variable [z.G.Small I]
def fluency (t:I→Slot) (A:I→z.localMat p) :=
  (Hom.pi (fun i=>z.rayCanon s p (t i) (A i))).rank
end OAI.NumberTheory.RankCircuits.Square.Plates
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
def tailY (s:Slot) (p:HPrime) (m:Mode) (i:(fixed ℕ)):(z.Y s p m).Sub :=
  (z.resY s (z.notch s i) p m).ker
variable [HotPage z] {s:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include hs hp hm
lemma tailY_anti {i j} (h:i≤j):z.tailY s p m j≤z.tailY s p m i:=by
  intro _ x hx
  rw [tailY, ← z.resY_comp hs (z.notch_le s j) hp hm (z.notch_mono s h),
    Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
lemma fly_tailY {n A} (hn:z.Valid n) (h:z.Flies s p m n A) (i) :
    (z.fly s p m n A).image (z.tailY s p m i)≤z.tailY s p n i:=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  rw [tailY,Hom.mem_ker, ← Hom.comp_apply,z.resY_fly hs (z.notch_le ..) hp hm hn h,
    Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Plates
section
variable {plain:Bool} (z:Plates plain) [SectionPage z]
lemma vx_descent {x y A} (h:z.Pass x y A) :
    Descends (z.V x) (z.V y) (z.track A) :=
  (z.vx_desc h).choose
lemma vx_view {x y A} (h:z.Pass x y A) {s} {a:z.C.Pin s z.w} (ha:(((z.V x).num).contains a)) :
    z.vx x y A ((z.V x).view a ha) =
      (z.V y).view (z.C.act (z.track A) a) ((z.vx_descent h).num ha):=by
  rw [(z.vx_desc h).choose_spec,Descends.hom_view]
lemma vx_one {x} (hx:z.Width x):z.vx x x 1=Hom.id _:=by
  apply HX.Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view hx.diag,Hom.id_apply,Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _
lemma vx_mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B) :
    z.vx x w (A*B)=(z.vx y w A).comp (z.vx x y B):=by
  apply HX.Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view (h.mul j),Hom.comp_apply,z.vx_view j,z.vx_view h,Obj.view_eq,
    z.track_mul h.ok j.ok,act_comp,sub_self]
  exact Zone.zero_mem _
lemma vx_add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B) :
    z.vx x y (A+B)=z.vx x y A+z.vx x y B:=by
  apply HX.Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view (h.add j),Hom.add_apply,z.vx_view h,z.vx_view j,Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok,act_add_map,sub_self]
  exact Zone.zero_mem _
lemma vx_zero {x y} (h:z.Pass x y 0) :
    z.vx x y 0=0:=by
  apply HX.Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view h,Hom.zero_apply,Obj.view_eq_zero,z.track_zero,act_zero_map]
  exact Zone.zero_mem _
lemma v_mono {x y} (hx:z.Width x) (hy:z.Width y) (h:(AlmostLE z.G.v x y)) :
    z.v x≤z.v y:=by
  rcases le_total x y with i|i
  · intro s a ha
    simpa only [z.track_one,act_id] using (z.vx_descent (hx.pass hy (by (apply AlmostLE.of_le;linarith only [i,(Settings.on_r z.toSettings).right,z.gaps.right.left])))).num ha
  have r:z.v y≤z.v x:=by
    intro s a ha
    simpa only [z.track_one,act_id] using (z.vx_descent (hy.pass hx (by (apply AlmostLE.of_le;linarith only [i,(Settings.on_r z.toSettings).right,z.gaps.right.left])))).num ha
  apply le_of_eq;symm
  refine Zone.eq_of_le_of_dim_ge r ?_
  rw [← sub_le_sub_iff_right z.den.dim]
  change (z.V x).dim≤(z.V y).dim
  rw [z.dim_V_mass hx,z.dim_V_mass hy]
  have d:z.d<z.r:=fun e=>z.gaps_d.2 (Grow.change z.gaps.2.2.2.1 e)
  have dG:z.d≤z.G:=d.le.trans z.toSettings.rG.le
  exact mul_le_mul_of_nonneg_left ((Scale.res_le_iff (hx.2.mono dG) (hy.2.mono dG)).mpr h) z.unit_nonneg
lemma vx_inc_inj {x y} (h:z.Pass x y 1):(z.vx x y 1).Injective:=by
  intro _ a b e
  induction a using Obj.El.ind;induction b using Obj.El.ind
  rw [z.vx_view h,z.vx_view h,Obj.view_eq,z.track_one,act_id,act_id] at e
  exact Obj.view_eq.mpr e
variable {p:HPrime} (hp:z.Has p)
include hp
lemma vy₂_descent {x y A} (h:z.Pass x y A) :
    Descends (z.V₂ x p) (z.V₂ y p) (z.track A) :=
  (z.vy₂_desc hp h).choose
lemma vy₂_view {x y A} (h:z.Pass x y A) {s} {a:z.H.Pin s z.w} (ha:(((z.V₂ x p).num).contains a)) :
    z.vy₂ p x y A ((z.V₂ x p).view a ha) =
      (z.V₂ y p).view (z.H.act (z.track A) a) ((z.vy₂_descent hp h).num ha):=by
  rw [(z.vy₂_desc hp h).choose_spec,Descends.hom_view]
lemma vy₂_one {x} (hx:z.Width x):z.vy₂ p x x 1=Hom.id _:=by
  apply HX.Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp hx.diag,Hom.id_apply,Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _
end
variable (z:Plates true) [SectionPage z]
lemma vx_wire {x y A} (h:z.Pass x y A) :
    ∃ e:(z.v x).image (z.track A)≤(z.v y),
      z.vx x y A=(z.v x).map (z.v y) (z.track A) e :=
  ⟨(z.vx_descent h).num_image,(z.vx_desc h).choose_spec⟩
variable {p:HPrime} (hp:z.Has p)
include hp
lemma vy₂_wire {x y A} (h:z.Pass x y A) :
    ∃ e:(z.red₂ p (z.v x)).image (z.track A)≤(z.red₂ p (z.v y)),
      z.vy₂ p x y A=(z.red₂ p (z.v x)).map (z.red₂ p (z.v y)) (z.track A) e :=
  ⟨(z.vy₂_descent hp h).num_image,(z.vy₂_desc hp h).choose_spec⟩
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
class Pages {plain:Bool} (z:Plates plain):Prop extends
  SectionPage z,ColdPage z,FlightPage z,HotPage z,TrayPage z,
  EdgePage z,MaskPage z,DigitPage z,LensPage z
structure Trial (plain:Bool) extends Plates plain where
  pages:Pages toPlates
instance rinst20b897b2:rankInstanceType (@Trial.pages) := @Trial.pages
abbrev Chassis.rate (z:Chassis):=z.Q.δ
structure Factory extends Trial true where
  unit_eq:toChassis.unit=1
  discount:(Much h.v toChassis.rate.val 1)
  price_page:PricePage toPlates
instance rinst19b99183:rankInstanceType (@Factory.price_page) := @Factory.price_page
open HX Classical
namespace Factory
variable (z:Factory)
lemma dim_V {x} :
    z.Width x→(z.V x).dim=z.G.res x:=by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_V_mass (x:=x)
lemma dim_V_bound (x:(fixed ℝ)) :
    (z.V x).dim≤z.B:=by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_V_bound_mass x
lemma free_Y {s p m} :
    z.Live s→z.Has p→z.Valid m→(z.Y s p m).Free z.B (z.G.res s.mu):=by
  simpa only [unit_eq,one_mul,mul_one] using z.free_Y_mass (s:=s) (p:=p) (m:=m)
lemma cost_twist {s p m e} :
    z.Live s→z.Has p→z.Valid m→z.d.Mod (z.load e) →
    z.cost s p (m.twist e)=z.cost s p m - (z.G.res (z.fare p e*s.nu)):=by
  simpa only [unit_eq,one_mul,mul_one] using z.cost_twist_mass (s:=s) (p:=p) (m:=m) (e:=e)
lemma dim_changeY {s p m n} :
    z.Live s→z.Has p→z.Valid m→z.Valid n→z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B*(z.G.res s.mu) - (z.cost s p n - z.cost s p m):=by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_changeY_mass (s:=s) (p:=p) (m:=m) (n:=n)
lemma arc_free {p x a b} :
    z.Has p→z.Width x→0<a→a≤b→b≤a*p.num →
    (z.arc p x a b).range.Free z.B ((z.G.res (x*(hlog (b/a)/p.log)))):=by
  simpa only [unit_eq,one_mul,mul_one] using z.arc_free_mass (p:=p) (x:=x) (a:=a) (b:=b)
lemma dim_X {s} (hs:z.Live s):(z.X s).dim=z.G.res s.mu :=
  z.dim_V hs.mu
lemma dim_v_bound (x):(z.v x).dim≤z.B :=
  (Zone.dim_obj _).symm.le.trans (z.dim_V_bound x)
end Factory
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
namespace Params
variable (z:Params)
def loft:=(z.basic.mid z.bigger).v
def ledge:=(z.basic.mid (z.basic.mid z.bigger)).v
def Extra (s:Slot) :=
  s.t≤z.loft∧s.a⁻¹≤z.bar^2∧s.b≤z.slotCap
end Params
class PlusPage (z:Plates true):Prop where
  plus_ev_self {s}:z.Extra s→z.ev s s.mu=Hom.id (z.X s)
  plus_ev_one {s x y}:z.Extra s→z.Pass x y 1 →
    (z.ev s y).comp (z.vx x y 1)=z.ev s x
  plus_res {s t x}:z.Extra s→t ≤ s→z.Width x →
    (z.res s t).comp (z.ev s x)=z.ev t x
namespace Plates
export PlusPage (plus_ev_self plus_ev_one plus_res)
def onDouble {plain} (z:Plates plain) (p:HPrime) {x} (U:(z.V x).Sub) :
    (z.V₂ x p).Sub:=(z.V₂ x p).hull (z.red₂ p U.zone)
def onMiddle {plain} (z:Plates plain) (p:HPrime) {x} (U:(z.V x).Sub) :
    (z.Vy x p).Sub:=(z.slice x p).image
      ((z.film x p).inc.preimage (z.onDouble p U))
end Plates
structure Air (z:Plates true) where
  fly₂ (s:Slot) (p:HPrime) (A:z.localMat p):(HX.Hom (z.Y₂ s p) (z.Y₂ s p))
  legal_fly₂:Legal fly₂
structure AirPage {z:Plates true} (a:Air z):Prop where
  aux_spec {s p x y h} :
    z.Extra s→z.Has p→x=s.t*p.log→0≤y→0≤h →
    h≤z.bar→z.G.res (y+h*s.b)<z.G.res x→y≤x →
    ((z.arc p y s.a s.b).comp (z.cut p x y)).image
        (z.onMiddle p (z.ev s x).ker)≤(z.Vy y p).rollIm (z.G.res h)
  fly₂_one {s p} :
    z.Live s→z.Has p →
    a.fly₂ s p 1=Hom.id _
  fly₂_add {s p A B} :
    z.Live s→z.Has p →
    z.Flies s p .canon .canon A→z.Flies s p .canon .canon B →
    a.fly₂ s p (A+B)=a.fly₂ s p A+a.fly₂ s p B
  fly₂_mul {s p A B} :
    z.Live s→z.Has p →
    z.Flies s p .canon .canon A→z.Flies s p .canon .canon B →
    a.fly₂ s p (A*B)=(a.fly₂ s p A).comp (a.fly₂ s p B)
  fly₂_res {s t p A} :
    z.Live s→z.Has p→t ≤ s→z.Flies s p .canon .canon A →
    (z.res₂ s t p).comp (a.fly₂ s p A)=(a.fly₂ t p A).comp (z.res₂ s t p)
  fly₂_mask {s p} :
    z.Live s→z.Has p → ∀ U f,(a.fly₂ s p (z.mask f)).image U≤U
  pour_fly {s p q m n A} :
    z.Live s→z.Has p→z.Seat q→z.Valid m→z.Valid n →
    z.Flies s p .canon .canon A→z.Flies s p m n A →
    Mounts (a.fly₂ s p A) (z.fly s p m n A) (z.pour s p q m) (z.pour s p q n)
  fly₂_ver {s p A} :
    z.Live s→z.Has p→z.OK A →
    a.fly₂ s p (z.atPrime p (z.vert A))=z.ver₂ s p A
  emit₂_MM {s p x y A} :
    z.Live s→z.Has p→z.Wide x→z.Wide y →
    z.CheapB A→z.FliesB s p .canon .canon A →
    ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
      (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p (z.MM s x y A))) ≤
        (a.fly₂ s p (z.atPrime p A)).graph
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Plates
variable (z:Plates true) (h:Printing z.toSheets)
abbrev stitch:Printing z.toSheets :=
  { h with
    vx:=z.vx
    vy:=z.vy
    vy₂:=z.vy₂
    ev:=z.ev
    br:=z.br
    res:=z.res
    rad:=z.rad
    legal_vx:=z.legal_vx
    legal_vy:=z.legal_vy
    legal_vy₂:=z.legal_vy₂
    legal_ev:=z.legal_ev
    legal_br:=z.legal_br
    legal_res:=z.legal_res
    legal_rad:=z.legal_rad }
abbrev hoist:Plates true:=⟨z.toSheets,z.stitch h⟩
lemma hoist_sections [s:SectionPage z]:SectionPage (z.hoist h):=by
  cases s
  constructor <;> assumption
lemma hoist_cold [s:ColdPage z]:ColdPage (z.hoist h):=by
  cases s
  constructor <;> assumption
lemma hoist_plus [s:PlusPage z]:PlusPage (z.hoist h):=by
  cases s
  constructor <;> assumption
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.Square
structure Scope (p:Params) where
  L:Scale
  le:L≤p.G
  bigger:p.h<L
abbrev Scope.drop {p} (r:Scope p):Params :=
  { p with
    G:=r.L
    sharp_ge:=le_trans r.le p.sharp_ge
    gaps:=by
      rcases p.gaps with ⟨a,b,c,d,e,_⟩
      exact ⟨a,b,c,d,e,r.bigger⟩
    fits:=⟨p.fits.log_dg,p.fits.rd,p.fits.kit,p.fits.ram⟩ }
structure KitParts (p:Params) where
  engine:Motor p
  paper:Liner true ⟨p,engine⟩
  ink:Printing ⟨⟨p,engine⟩,paper⟩
abbrev KitParts.out {p} (b:KitParts p):Plates true :=
  ⟨⟨⟨p,b.engine⟩,b.paper⟩,b.ink⟩
section
variable {G L:Scale} {kx:Sig G} {ky:Sig L} {C:HX G kx} {D:HX L ky}
variable {X Y Z:C.Obj} {x y z:D.Obj}
variable {t:Tune G L}
variable [C.Rolls] [D.Rolls]
structure Portal.Gentle (a:Portal t X x):Prop where
  roll {U u T l}:a.Matches U u→t.Fix T l→a.Matches (U.roll T) (u.roll l)
  back {U u T l}:a.Matches U u→t.Fix T l→a.Matches (U.back T) (u.back l)
end
structure Render (z:Plates false) (r:Scope z.toParams) (b:KitParts r.drop) where
  tune:Tune z.G r.L
  unit:tune.unit=z.unit
  one:b.out.unit=1
  V (x):Portal tune (z.V x) (b.out.V x)
  V₂ (x p):Portal tune (z.V₂ x p) (b.out.V₂ x p)
  gentle_V₂ (x p):(V₂ x p).Gentle
  Vy (x p):Portal tune (z.Vy x p) (b.out.Vy x p)
  gentle_Vy (x p):(Vy x p).Gentle
  Y₂ (s p):Portal tune (z.Y₂ s p) (b.out.Y₂ s p)
  gentle_Y₂ (s p):(Y₂ s p).Gentle
  Y (s p m):Portal tune (z.Y s p m) (b.out.Y s p m)
  gentle_Y (s p m):(Y s p m).Gentle
  Lens (s t p):Portal tune (z.Lens s t p) (b.out.Lens s t p)
  gentle_Lens (s t p):(Lens s t p).Gentle
  tray (s p q m):(Y₂ s p).Matches (z.tray s p q m) (b.out.tray s p q m)
  film (x p):(V₂ x p).Matches (z.film x p) (b.out.film x p)
  cost (s p m):tune.Span (z.cost s p m) (b.out.cost s p m)
  permit:z.permit=b.out.permit
  vx (x y A):(V x).Maps (V y) (z.vx x y A) (b.out.vx x y A)
  vy (p x y A):(Vy x p).Maps (Vy y p) (z.vy p x y A) (b.out.vy p x y A)
  vy₂ (p x y A):(V₂ x p).Maps (V₂ y p) (z.vy₂ p x y A) (b.out.vy₂ p x y A)
  ev (s x):(V x).Maps (V s.mu) (z.ev s x) (b.out.ev s x)
  br (s A):(V s.mu).Maps (V s.mu) (z.br s A) (b.out.br s A)
  res (s t):(V s.mu).Maps (V t.mu) (z.res s t) (b.out.res s t)
  rad (s a):(V s.mu).Maps (V s.mu) (z.rad s a) (b.out.rad s a)
  ey (s p x):(Vy x p).Maps (Y s p .canon) (z.ey s p x) (b.out.ey s p x)
  resY (s t p m):(Y s p m).Maps (Y t p m) (z.resY s t p m) (b.out.resY s t p m)
  radY (s p m a):(Y s p m).Maps (Y s p m) (z.radY s p m a) (b.out.radY s p m a)
  fly (s p m n A):(Y s p m).Maps (Y s p n) (z.fly s p m n A) (b.out.fly s p m n A)
  ey₂ (s p x):(V₂ x p).Maps (Y₂ s p) (z.ey₂ s p x) (b.out.ey₂ s p x)
  ver₂ (s p A):(Y₂ s p).Maps (Y₂ s p) (z.ver₂ s p A) (b.out.ver₂ s p A)
  res₂ (s t p):(Y₂ s p).Maps (Y₂ t p) (z.res₂ s t p) (b.out.res₂ s t p)
  pour (s p q m):((tray s p q m).obj).Maps (Y s p m) (z.pour s p q m) (b.out.pour s p q m)
  lo (s t p):(Y s p .canon).Maps (Lens s t p) (z.lo s t p) (b.out.lo s t p)
  hi (s t p):(Y t p .canon).Maps (Lens s t p) (z.hi s t p) (b.out.hi s t p)
  focus (s t s' t' p):(Lens s t p).Maps (Lens s' t' p) (z.focus s t s' t' p) (b.out.focus s t s' t' p)
  beam (s t p A B):(Lens s t p).Maps (Lens s t p) (z.beam s t p A B) (b.out.beam s t p A B)
  cut (p x y):(Vy x p).Maps (Vy y p) (z.cut p x y) (b.out.cut p x y)
  arc (p x a b'):(Vy x p).Maps (Vy x p) (z.arc p x a b') (b.out.arc p x a b')
  slice (x p):((film x p).obj).Maps (Vy x p) (z.slice x p) (b.out.slice x p)
  double (x p) {U u}:(V x).Matches U u →
    (V₂ x p).Matches (z.onDouble p U) (b.out.onDouble p u)
  red_pair (x y p) {U u}:((V x).prod (V y)).Matches U u →
    ((V₂ x p).prod (V₂ y p)).Matches
      (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p U.zone))
      (((HX.Obj.prod (b.out.V₂ x p) (b.out.V₂ y p))).hull (b.out.red₂ p u.zone))
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
variable {G:Scale} {kx:Sig G} {C:HX G kx}
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {X Y Z W:C.Obj} {S:X.Sub} {T:Y.Sub}
variable {p:(HX.Hom S.obj Z)} {q:(HX.Hom T.obj W)}
def drip (p:(HX.Hom S.obj Z)) (U:X.Sub) :=
  p.image (S.inc.preimage U)
lemma legal_drip:Legal (@drip G kx C):=by unfold drip;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_4) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Sub.legal_inc J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) ‹Plot x_4›)
lemma drip_mono (p:(HX.Hom S.obj Z)):Monotone (drip p) :=
  fun _ _ h=>p.image_mono (S.inc.preimage_mono h)
namespace Mounts
variable {f:(HX.Hom X Y)} {g:(HX.Hom Z W)}
lemma moves (h:Mounts f g p q):f.image S≤T:=h.choose
lemma lift (h:Mounts f g p q) {s} (x:S.obj.El s) :
    ∃ y,T.inc y=f (S.inc x)∧q y=g (p x):=by
  refine ⟨_,Hom.inc_subMap f S T h.choose x, ?_⟩
  simpa using Hom.congr h.choose_spec x
lemma of_lift (h:∀ x:S.obj.El ⊤, ∃ y,T.inc y=f (S.inc x)∧q y=g (p x)) :
    Mounts f g p q:=by
  have h':f.image S≤T:=by
    rw [Hom.image_le, ← leAt_top]
    intro x hx
    obtain ⟨y,e,_⟩:=h (S.inObj x hx)
    rw [Sub.inc_inObj] at e
    rw [Hom.mem_preimage, ← e]
    exact T.inc_mem _
  refine ⟨h', ?_⟩
  apply HX.Hom.ext;intro x
  obtain ⟨y,e,k⟩:=h x
  rw [Hom.comp_apply,Hom.comp_apply, ← k]
  exact congrArg _ (T.inc_injective (by simp [e]))
lemma drip_le (h:Mounts f g p q) {U V} (e:f.image U≤V) :
    g.image (drip p U)≤drip q V:=by
  rw [Hom.image_le]
  intro _ x hx
  obtain ⟨x,hx1,rfl⟩:=Hom.mem_image.mp hx
  obtain ⟨y,a,b⟩:=h.lift x
  rw [Hom.mem_preimage, ← b]
  apply q.mem_image_of_mem
  rw [Hom.mem_preimage,a]
  exact e (f.mem_image_of_mem (Hom.mem_preimage.mp hx1))
end Mounts
variable [C.Rolls]
structure Wrap (p:(HX.Hom S.obj Z)) (B:G.R):Prop where
  onto:p.Surjective
  swells:X.rollIm B≤S
  ker:p.ker=S.obj.rollIm B
namespace Wrap
variable {B m k:G.R} (w:Wrap p B)
variable {U:X.Sub}
include w
lemma ker_slice (h:X.Free (2*B) k) (u:U.Free (2*B) m) :
    S.inc.preimage U⊓p.ker=(S.inc.preimage U).roll B:=by
  rw [w.ker]
  apply le_antisymm _ (le_inf (Sub.roll_le_self ..) (Sub.roll_le_rollIm ..))
  intro s x hx
  obtain ⟨xu,xi⟩:=Sub.mem_inf.mp hx
  obtain ⟨y,rfl⟩:=mem_rollIm.mp xi
  rw [Hom.mem_preimage,Hom.apply_roll] at xu
  obtain ⟨x,xu,e⟩:=Sub.mem_roll.mp (show ((U.roll B).contains ((S.inc y).roll B)) by
    rw [← u.inf_rollIm h]
    exact Sub.mem_inf.mpr ⟨xu,mem_rollIm.mpr ⟨_,rfl⟩⟩)
  have d:((S).contains (x - S.inc y)):=by
    apply w.swells
    rw [h.im,show 2*B-B=B by ring,mem_rollKer]
    simp [e]
  have xs:((S).contains x):=by simpa using S.add_mem d (S.inc_mem y)
  refine Sub.mem_roll.mpr ⟨S.inObj x xs,by simpa,S.inc_injective (by simpa)⟩
lemma free_drip (h:X.Free (2*B) k) (u:U.Free (2*B) m) :
    (drip p U).Free B m:=by
  let D:=S.inc.preimage U
  have b:0≤B:=by linarith [h.nonneg]
  have d {t} (t0:0≤t) (tb:t≤B):D.depth t=t*m:=by
    have i:X.rollKer t≤S:=by
      rw [h.ker]
      exact le_trans (Sub.roll_anti _ (by linarith)) w.swells
    have g:(S.inc.image D).depth t=U.depth t:=by
      unfold D
      rw [Hom.image_preimage,Sub.inc_range,Sub.depth_ker,Sub.depth_ker]
      rw [inf_comm S U,inf_assoc,inf_eq_right.mpr i]
    rw [u.depth,max_eq_left t0,min_eq_left (by linarith),
      Sub.depth, ← Hom.image_roll,S.inc_injective.dim_image,S.inc_injective.dim_image] at g
    exact g
  apply Sub.free_of_interval b
  intro t t0 tb
  have i:D.roll t⊓p.ker=D.roll B :=
    le_antisymm ((inf_le_inf_right _ (Sub.roll_le_self ..)).trans (w.ker_slice h u).le)
      (le_inf (Sub.roll_anti D tb) ((w.ker_slice h u).ge.trans inf_le_right))
  change ((p.image D).roll t).dim=_
  rw [Sub.dim_roll_image,Sub.leak,i]
  have:=d t0 tb;have:=d b le_rfl
  unfold Sub.depth at *
  linarith
end Wrap
lemma wrap_crop {B:G.R} (b:0≤B) (X:C.Obj):Wrap (X.cropProj (B/2) B) B :=
  ⟨Sub.proj_surjective _,Sub.roll_anti _ (by linarith),Sub.proj_ker _⟩
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
abbrev Quota:NSA.Obj:=HFin (EjN 14)
abbrev quoteMesh:(fixed ℝ):=Slack 590000000
structure QuoteData where
  s:Stamp
  x:ℝ
  y:ℝ
abbrev Quotes:=(fixed QuoteData)
abbrev Quote:=Hy QuoteData
namespace Quote
def s (r:Quote):Slot:=(by refine (im (ad start r) _).pick ?_;exact (fun ρ=>ρ.2.s))
def x (r:Quote):(fixed ℝ):=(by refine (im (ad start r) _).pick ?_;exact (fun ρ=>ρ.2.x))
def y (r:Quote):(fixed ℝ):=(by refine (im (ad start r) _).pick ?_;exact (fun ρ=>ρ.2.y))
def floor (r:Quote):=(r.y - r.s.mu)*r.s.nu
end Quote
namespace Params
variable (z:Params)
def Client (c:Quote) :=
  z.Live c.s∧quoteMesh⁻¹≤c.s.mu ∧
  z.floorWide≤c.x∧c.x≤z.ledge∧z.floorWide≤c.y∧c.y≤z.ledge
def Buys (c:Quote) (A:z.branch) :=
  A=0 ∨ ∃ B:z.branch,A=z.booked B∧z.Dyad c.s∧z.OkB B ∧
    c.x+z.htB B+z.logSize z.bookingNum+(Ej 0)⁻¹≤c.y
def target (c:Quote) :=
  z.K0/100*c.s.self
def cashBound (c:Quote) :=
  c.y*c.s.nu+z.K0/100000000*c.s.self
abbrev Cart:=Arr Quota z.branch
def Filled (c:Quote) (f:z.Cart) :=
  ∀ i,z.Buys c (f i)
def replace (f:z.Cart) (i:Quota) (A:z.branch):z.Cart :=
  (by refine (im (ad (ad (ad (ad (ad (ad start (EjN 14)) z.toAmbient.1) z.toSettings.12) f) i) A) _).pick ?_;exact (fun ρ=>Function.update ρ.1.1.2 ρ.1.2 ρ.2))
end Params
namespace Plates
variable (z:Plates true) [z.G.Small Quota]
def costCart (c:Quote) (f:z.Cart) (U:z.C.Zone z.w) :=
  z.bill c.s c.x c.y f ((z.X c.s).hull U)
def Sale :=
  ∀ {c f},z.Client c→z.Filled c f →
    z.costCart c f ⊥ ≤ z.G.res (z.cashBound c)*z.unit
def Saturated (c:Quote) (f:z.Cart) :=
  z.Filled c f ∧ ∃ i:Quota,f i=0 ∧ ∀ A,z.Buys c A →
    (AlmostLE (Ej 12) ((z.costCart c (z.replace f i A) ⊥).val) ((z.costCart c f ⊥).val))
end Plates
structure QuoteSheet where
  J:NSA.Obj.{0}
  [finite:HFinite J]
  [nonempty:Nonempty J]
  ask:(Arr J Quotes)
  small:(hcard J:(fixed ℝ))≤Slack 580000000
instance rinst6ddbc2dc:rankInstanceType (@QuoteSheet.finite) := @QuoteSheet.finite
instance rinstc2a03a78:rankInstanceType (@QuoteSheet.nonempty) := @QuoteSheet.nonempty
namespace Params
def Quoted (z:Params) (q:QuoteSheet) :=
  ∀ j,z.Client (q.ask j)
def Net (z:Params) (q:QuoteSheet) :=
  z.Quoted q ∧ ∀ c:Quote,z.Client c → ∃ j,
    let d:Quote:=q.ask j
    |d.s.a - c.s.a| ≤ quoteMesh⁻¹ ∧
    |d.s.b - c.s.b| ≤ quoteMesh⁻¹ ∧
    |d.s.t - c.s.t| ≤ quoteMesh⁻¹ ∧
    |d.x - c.x| ≤ quoteMesh⁻¹ ∧
    |d.y - c.y| ≤ quoteMesh⁻¹ ∧
    (z.Dyad c.s→z.Dyad d.s)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
namespace Sheets
variable {plain:Bool} (z:Sheets plain)
def restrict (U:z.C.Zone z.w) (x:(fixed ℝ)):(z.V x).Sub :=
  (z.V x).hull U
lemma legal_restrict:Legal z.restrict:=by unfold restrict;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Obj.legal_hull J_1) (Plot.app (legal_V z J_1) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))
abbrev mass (U:z.C.Zone z.w):=(z.restrict U 1).dim
end Sheets
structure Sync (z:Plates true) (U:z.C.Zone z.w):Prop where
  ht:z.height U=0
  track (A):U.image (z.track A)≤U
  dim_restrict {x} :
    z.Width x→(z.restrict U x).dim=z.mass U*z.G.res x
  ev {s x} :
    z.Live s→z.Width x →
    (z.ev s x).image (z.restrict U x)≤z.restrict U s.mu
  ev_extra {s x} :
    z.Extra s→0≤x→x≤z.loft^2 →
    (z.ev s x).image (z.restrict U x)≤z.restrict U s.mu
  br {s A} :
    z.Live s→z.CheapB A →
    (z.br s A).image (z.restrict U s.mu)≤z.restrict U s.mu
structure RadixSync {z:Plates true} (g:GridAction z.toSheets)
    (W:(fixed ℕ)) (U:z.C.Zone z.w):Prop extends Sync z U where
  dim:U.dim=z.G.res W*z.mass U
  strut (M):U.image (g.strut M)≤U
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z W:C.Obj}
lemma dim_image_leak (f:(HX.Hom X Y)) (U:X.Sub):(f.image U).dim=U.leak f.ker:=by
  rw [Sub.leak,eq_sub_iff_add_eq',f.dim_inf_ker_add_image]
variable [C.Rolls]
variable {S:X.Sub} {T:Y.Sub} {p:(HX.Hom S.obj Z)} {q:(HX.Hom T.obj W)}
variable {f:(HX.Hom X Y)} {g:(HX.Hom Z W)} {B:G.R}
lemma Mounts.dim_drip (h:Mounts f g p q) (w:Wrap q B) (U:X.Sub) :
    (g.image (drip p U)).dim=(f.image (S⊓U)).leak (T.roll B):=by
  have e:T.inc.comp (f.subMap S T h.moves)=f.comp S.inc:=by apply HX.Hom.ext;intro x;simp
  rw [drip, ← Hom.image_comp, ← h.choose_spec,Hom.image_comp,dim_image_leak,
    w.ker, ← T.inc_injective.leak_image, ← Hom.image_comp,e,Hom.image_comp,
    Hom.image_preimage,Sub.inc_range,Hom.image_rollIm,Sub.inc_range]
lemma dim_crop {A m n k}
    (h:Mounts f g p q) (w:Wrap q B)
    (hx:X.Free (2*B) k) (hy:Y.Free (2*B) n)
    (a₀:0≤A) (ab:A≤B)
    (s:S=X.rollIm A) (t:T=Y.rollIm A)
    {U:X.Sub} (u:U.Free (2*B) m) :
    (g.image (drip p U)).dim=((f.image U).roll B).dim:=by
  have d:T.roll B=Y.rollKer (B-A):=by
    rw [hy.ker,show 2*B-(B-A)=A+B by ring,t]
    exact Sub.roll_roll _ a₀ (a₀.trans ab)
  rw [h.dim_drip w,d,s,inf_comm,u.inf_rollIm hx,Hom.image_roll,Sub.leak,
    ← Sub.dim_roll,Sub.roll_roll _ a₀ (sub_nonneg.mpr ab),add_sub_cancel]
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
variable {plain:Bool}
structure GoodCut (z:Plates plain) (g:GridAction z.toSheets) (U:z.C.Zone z.w):Prop where
  den_le:z.den≤U
  ht:z.height U=0
  track (A):U.image (z.track A)≤U
  strut (M):U.image (g.strut M)≤U
  dim_restrict {x} :
    z.Width x→(z.restrict U x).dim=z.mass U*z.G.res x
  ev {s x} :
    z.Live s→z.Width x →
    (z.ev s x).image (z.restrict U x)≤z.restrict U s.mu
  br {s A} :
    z.Live s→z.CheapB A →
    (z.br s A).image (z.restrict U s.mu)≤z.restrict U s.mu
  ey_image_dim {s p x} :
    z.Live s→z.Has p→z.Wide x →
    ((z.ey s p x).image (z.onMiddle p (z.restrict U x))).dim =
      z.B*(z.mass U*z.G.res s.mu)
structure Total (z:Plates plain):Prop where
  ey₂_all (s p):(z.ey₂ s p z.floorWide).Surjective
  pour_all {s}:z.Live s → ∀ p m,(z.pour s p 0 m).Surjective
  lo_all (s t p):(z.lo s t p).Surjective
  cost_all (s p m) : |z.cost s p m| ≤ z.unit*z.B^2
structure Bounded (z:Plates plain) (g:GridAction z.toSheets) (W:(fixed ℕ))
    (top:z.C.Zone z.w):Prop where
  v_le (x):z.v x≤top
  zero:z.height top=0
  den_track (A):z.den.image (z.track A)≤z.den
  top_track (A):top.image (z.track A)≤top
  top_strut (M):top.image (g.strut M)≤top
  dimension:top.dim - z.den.dim=z.unit*z.G.res W
namespace Params
def limit (z:Params) (c:Quote) :=
  c.y*c.s.nu+z.K0*c.s.self
end Params
def MeshSale (z:Plates plain) (q:QuoteSheet):Prop :=
  ∀ (j:q.J),let c:Quote:=q.ask j;
      z.Wide c.x→z.Wide c.y → ∀ A,z.Buys c A →
      (AlmostLE (Slack 600000000) ((z.height (z.MM c.s c.x c.y A)/z.unit).val) (z.limit c))
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
structure MeshParameters (z:Params):Prop where
  large:1000000000≤z.K0
  low_bar:(SlackS 600000000).Mod z.bar
class Rooted (z:Plates true):Prop extends Pages z,PlusPage z where
  mesh:MeshParameters z.toParams
  has_air:∃ a:Air z,AirPage a
  top:∃ U,Sync z U ∧ ∀ V,V≤U
  prime_small {p}:z.Has p→z.u.Mod p.num
  mid:z.G=EjS 17
  sharp:z.sharp=z.G
  roomy:z.roomy=true
  sharper:z.G≤EjS 54
  large_n:((Much ((EjS 54).v) 1 ((z.T:(fixed ℝ))))) ∧
    ((Much ((EjS 54).v) ((z.T:(fixed ℝ))^4) ((z.n:(fixed ℝ)))))
  lanes:(Much ((EjS 54).v) (hlog (hcard z.L)) ((z.n:(fixed ℝ))))
structure Watered (z:Plates true) [z.G.Small Quota]:Prop where
  rooted:Rooted z
  unit:z.unit=z.G.res (Ej 12)
  rebate:(Much (Ej 12) z.rate.val 1)
  sale:z.Sale
structure Span (z:Plates true) where
  L:z.C.Zone z.w
  U:z.C.Zone z.w
  le:L≤U
  syncL:Sync z L
  syncU:Sync z U
namespace Span
variable {z:Plates true} (b:Span z)
def amount:=z.mass b.U - z.mass b.L
def Grid (g:GridAction z.toSheets) :=
  ∀ M,b.L.image (g.strut M)≤b.L∧b.U.image (g.strut M)≤b.U
section
variable [z.G.Small Quota]
def gain (c:Quote) (f:z.Cart) :=
  z.costCart c f b.L - z.costCart c f b.U - z.G.res c.floor*b.amount
def Paid (c:Quote) :=
  ∃ f,z.Saturated c f ∧
    (AlmostLE (Slack 600000000) ((b.gain c f/b.amount).val) ((50*z.target c)))
structure Mint (q:QuoteSheet):Prop where
  quoted:z.Quoted q
  pos:0<b.amount
  big:(Grow (Ej 12) 1 b.amount.val)
  paid (j:q.J):b.Paid (q.ask j)
end
set_option maxHeartbeats 1400000 in
def sheets [Rooted z]:Sheets false where
  toAmbient:=z.toAmbient
  toSettings:={ z.toSettings with
    roomy:=false
    sharp:=EjS 54
    sharp_ge:=Rooted.sharper (z:=z)
    bounds:=Rooted.large_n (z:=z) }
  fits:=by
    rcases z.fits with ⟨a,x,c,d⟩
    exact ⟨a,x,c,d⟩
  motor:={
    sigX:=z.sigX
    Q:=z.Q
    w:=z.w
    track:=z.track
    legal_track:=z.legal_track
    track_one:=z.track_one
    track_mul:=z.track_mul
    track_add:=z.track_add
    unit:=b.amount }
  liner:={
    v:=fun x=>(b.U⊓z.v (min z.ledge (max 0 x)))⊔b.L
    legal_v:=by
      change Legal (fun x=>(b.U⊓z.v (min z.ledge (max 0 x)))⊔b.L)
      refine legal_fun fun J _ h=>?_
      have d:=Lift.plot_map₂ (max:ℝ→ℝ→ℝ) (legal_auto (0:Hy ℝ) J) h
      have e:=Lift.plot_map₂ (min:ℝ→ℝ→ℝ) (legal_auto z.ledge J) d
      exact ((Zone.legal_sup.map (legal_auto z.w J)).app
        (((Zone.legal_inf.map (legal_auto z.w J)).app (legal_auto b.U J)).app
          ((Sheets.legal_v z.toSheets).map e))).app (legal_auto b.L J)
    den:=b.L
    le:=fun _=>le_sup_right }
end Span
set_option maxHeartbeats 1400000 in
structure Rolling (z:Plates true) [Rooted z] where
  printing (b:Span z):Printing b.sheets
  pages (b:Span z):Pages ⟨b.sheets,printing b⟩
  total (b:Span z):Total ⟨b.sheets,printing b⟩
  grid (b:Span z) (g:GridAction z.toSheets) :
    b.Grid g→GridAction b.sheets
  strut (b g h):(grid b g h).strut=g.strut
namespace Rolling
variable {z:Plates true} [Rooted z] (r:Rolling z)
def trial (b:Span z):Trial false :=
  ⟨⟨b.sheets,r.printing b⟩,r.pages b⟩
structure Sound:Prop where
  bounded {W} {b:Span z} {g} (h:b.Grid g) :
    RadixSync g W b.L→RadixSync g W b.U →
    Bounded (r.trial b).toPlates (r.grid b g h) W b.U
  cuts {W} {b:Span z} {g U} (h:b.Grid g) :
    RadixSync g W U→b.L≤U→U≤b.U →
    GoodCut (r.trial b).toPlates (r.grid b g h) U
  price [z.G.Small Quota] {b:Span z} {q} :
    Watered z→b.Mint q→MeshSale (r.trial b).toPlates q
end Rolling
def GainLaw (z:Plates true) [z.G.Small Quota] :=
  ∀ (b:Span z) (c:Quote) (f:z.Cart),
    z.Client c→z.Filled c f →
      (AlmostLE (Ej 12) 0 ((b.gain c f).val))
structure MeshLaw (z:Params):Prop where
  exists_net:∃ q:QuoteSheet,z.Net q
  floor {c}:z.Client c→0≤c.floor∧c.floor≤Slack 580000000
  slack {c}:z.Client c→z.cashBound c≤c.floor+z.target c/10000
  target {c}:z.Client c →
    (Slack 580000000)⁻¹≤z.target c∧z.target c≤Slack 580000000
  width {c}:z.roomy=true→z.Client c→z.Wide c.x∧z.Wide c.y
  cheap {c A}:z.roomy=true→z.Client c→z.Buys c A→z.CheapB A
def Upgrade (z:Plates true) :=
  ∀ (q:QuoteSheet),z.Net q→MeshSale z q→PricePage z
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
open SaleRow
variable {plain:Bool} {n:ℕ}
namespace Plates
variable (z:Plates plain)
def column (s:Slot) (x:(fixed ℝ)) (A:z.branch):(HX.Hom (z.V x) (z.X s)) :=
  -((z.br s A).comp (z.ev s x))
def rowN (s:Slot) (x y:(fixed ℝ)) (A:Fin (n+1)→z.branch) :
    (HX.Hom ((HX.Obj.prod (tuple n (z.V x)) (z.V y))) (z.X s)) :=
  (stripe (fun i=>z.column s x (A i))).copair (z.ev s y)
def MMN (s:Slot) (x y:(fixed ℝ)) (A:Fin (n+1)→z.branch) :
    z.C.Zone (Knobs.prod (cord z.w n) z.w) :=
  (z.rowN s x y A).ker.zone
end Plates
open ScaleSeq
def MeshSaleN (z:Plates plain) (n:ℕ) (q:QuoteSheet):Prop :=
  ∀ (j:q.J),let c:Quote:=q.ask j
    z.Wide c.x→z.Wide c.y → ∀ A:Fin (n+1)→z.branch,(∀ i,z.Buys c (A i)) →
    (AlmostLE (Slack 600000000) ((z.height (z.MMN c.s c.x c.y A)/z.unit).val) (z.limit c))
def PriceN (z:Plates true) (n:ℕ):Prop :=
  ∀ {s x y} (A:Fin (n+1)→z.branch),z.Live s→((Grow z.G.v 1 s.mu)) →
    z.Wide x→z.Wide y →
    z.Dyad s→(∀ i,z.OkB (A i))→(∀ i,z.htB (A i)≤0) →
    ((AlmostLE z.sharp.v (x+z.logSize z.bookingNum) y)) →
    z.height (z.MMN s x y (fun i=>z.booked (A i)))≤z.G.res (y*s.nu+z.K0*s.self)
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Rolling
open NSA
variable {z:Plates true} [Rooted z] (r:Rolling z)
set_option maxHeartbeats 900000 in
def SoundScan :=
  ∀ b:Span z, ∃ c d:Span z,
    z.unit=b.amount+c.amount+d.amount ∧
    ∀ (s:Slot),z.Live s→b.sheets.Live s →
     ∀ (p:HPrime),z.Has p →
      ∀ (I:NSA.Obj.{0}) [h:z.G.Small I]
        (t:I→Slot) (A:I→z.localMat p),
        Legal t→Legal A→(∀ i,t i ≤ s) →
        (∀ i,z.Flies s p .canon .canon (A i)) →
        (∀ e:Span z, ∀ i,(r.trial e).Flies s p .canon .canon (A i)) →
        let v (e:Span z):z.G.R :=
          @Plates.fluency _ (r.trial e).toPlates s p I h t A
        v b+v c+v d≤z.fluency s p t A
end OAI.NumberTheory.RankCircuits.Square.Rolling
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
variable {N D:C.Zone X.wire}
abbrev sheetObj (X:C.Obj) {N D:C.Zone X.wire} (e:D≤N):C.Obj :=
  ⟨X.wire,N,D,e⟩
def stitch (U:X.Sub) (e:D≤N):Trace X (sheetObj X e) :=
  ((HX.Obj.prod X (sheetObj X e))).hull (U.zone.image ((Knobs.id _).pair (Knobs.id _)))
lemma legal_sheetObj:Legal (@sheetObj G κ C):=by unfold sheetObj;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex ‹Plot x_2› r_2)) (plot_proof fun i=>x_3 i)
lemma legal_stitch:Legal (@stitch G κ C):=by unfold stitch;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (legal_hull J_4) (Plot.app (Plot.app (legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sheetObj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (plot_proof fun i=>x_4 i)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3))) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sheetObj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (plot_proof fun i=>x_4 i))))) (Plot.app (Plot.app (Sub.legal_zone J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3))) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sheetObj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (plot_proof fun i=>x_4 i)))) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3))) (Plot.app (Knobs.Coherent.legal_id J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)))) (Plot.app (Knobs.Coherent.legal_id J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)))))
variable {e:D≤N}
structure Anchor (r:Trace X (sheetObj X e)) (L U:X.Sub):Prop where
  lo:L.zone=U.zone⊓D
  hi:N=U.zone⊔D
  same {o:Obs G} {x:X.El o} {x'} :
    Match r x x' ↔ ∃ a,(U.zone).contains a ∧ ∃ h h',X.view a h=x∧(sheetObj X e).view a h'=x'
lemma Anchor.mk_stitch (l:L.zone=U.zone⊓D) (u:N=U.zone⊔D) :
    Anchor (stitch U e) L U:=by
  refine ⟨l,u,?_⟩
  intro o x x'
  rw [Match,stitch,mem_hull]
  constructor
  · rintro ⟨a,i,h,d⟩
    obtain ⟨b,v,ab⟩:=Zone.mem_image.mp i
    rw [act_pair,act_id] at ab
    subst a
    refine ⟨_,v,U.hi v,(le_sup_left.trans u.ge) v,El.pair_inj.mp ?_⟩
    rw [El.pair_view]
    exact d
  · rintro ⟨a,k,h,h',rfl,rfl⟩
    rw [El.pair_view]
    exact ⟨_,Zone.mem_image.mpr ⟨_,k,by simp⟩,_,rfl⟩
namespace Anchor
variable {r:Trace X (sheetObj X e)}
variable (h:Anchor r L U)
include h
lemma top:U.zone≤N:=le_sup_left.trans h.hi.ge
lemma den:X.den≤D:=L.lo.trans (h.lo.le.trans inf_le_right)
lemma post {a:C.Pin o X.wire} (u:((U.zone).contains a)) :
    Match r (X.view a (U.hi u)) ((sheetObj X e).view a (h.top u)) :=
  h.same.mpr ⟨_,u,_,_,rfl,rfl⟩
lemma frames:Frames r L U:=by
  apply Frames.of_match
  · intro _ _ _ m n
    obtain ⟨a,_,_,_,rfl,rfl⟩:=h.same.mp m
    obtain ⟨b,_,_,_,eqn,rfl⟩:=h.same.mp n
    exact view_eq.mpr (h.den (view_eq.mp eqn.symm))
  · rw [forall_view]
    intro a u
    obtain ⟨b,v,c,d,rfl⟩:=Zone.mem_sup.mp (h.hi.le u)
    have w:(sheetObj X e).view c (e d)=0:=view_eq_zero.mpr d
    rw [← add_view (h:=h.top v) (k:=e d),w,add_zero]
    exact ⟨_,h.post v⟩
  · intro x
    constructor
    · intro m
      obtain ⟨_,v,_,_,rfl,a⟩:=h.same.mp m
      exact Sub.view_mem.mpr <| h.lo.ge <| Zone.mem_inf.mpr ⟨v,view_eq_zero.mp a⟩
    induction x using El.ind with | view a u =>
    rw [Sub.view_mem,h.lo,Zone.mem_inf]
    rintro ⟨v,d⟩
    have w:(sheetObj X e).view a (h.top v)=0:=view_eq_zero.mpr d
    exact w ▸ h.post v
  · intro x
    constructor
    · rintro ⟨_,m⟩
      obtain ⟨_,v,_,_,rfl,_⟩:=h.same.mp m
      exact Sub.view_mem.mpr v
    induction x using El.ind with | view a u =>
    intro v;exact ⟨_,h.post (Sub.view_mem.mp v)⟩
lemma down_zone (T:X.Sub) :
    (r.down T).zone=(U.zone⊓T.zone)⊔D:=by
  refine le_antisymm ?_ (sup_le ?_ (r.down T).lo)
  · intro _ a i
    have k:=(r.down T).hi i
    obtain ⟨_,u,m⟩:=mem_down.mp ((Sub.view_mem (h:=k)).mpr i)
    obtain ⟨b,v,_,_,rfl,d⟩:=h.same.mp m
    exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr ⟨v,Sub.view_mem.mp u⟩,
      a-b,view_eq.mp d.symm,by abel⟩
  intro _ _ i
  obtain ⟨v,a⟩:=Zone.mem_inf.mp i
  exact Sub.view_mem.mp ((h.post v).down (Sub.view_mem.mpr a))
lemma sends_wire {M F:C.Zone Y.wire} {i:F≤M} {s:Trace Y (sheetObj Y i)}
    (g:Anchor s K V)
    {w} (d:Descends X Y w) (a:D.image w≤F)
    (yes:d.hom.image U≤V) :
    ∃ m:Descends (sheetObj X e) (sheetObj Y i) w,Sends r s d.hom m.hom:=by
  have v:U.zone.image w≤V.zone:=by
    rw [← Sub.zone_le,d.zone_image] at yes
    exact le_sup_left.trans yes
  have num:N.image w≤M:=by
    rw [h.hi,g.hi]
    intro _ _ c
    obtain ⟨_,k,rfl⟩:=Zone.mem_image.mp c
    obtain ⟨_,b,_,l,rfl⟩:=Zone.mem_sup.mp k
    rw [act_add]
    exact Zone.mem_sup.mpr ⟨_,v (Zone.mem_image.mpr ⟨_,b,rfl⟩),_,a (Zone.mem_image.mpr ⟨_,l,rfl⟩),rfl⟩
  have m:Descends (sheetObj X e) (sheetObj Y i) w:=by
    apply Descends.mk'
    · exact fun _ u=>num (Zone.mem_image.mpr ⟨_,u,rfl⟩)
    · exact fun _ u=>a (Zone.mem_image.mpr ⟨_,u,rfl⟩)
  refine ⟨m,h.frames.toPartial,g.frames.toPartial,?_⟩
  intro _ _ _ n
  obtain ⟨_,u,_,_,rfl,rfl⟩:=h.same.mp n
  rw [Descends.hom_view,Descends.hom_view]
  exact g.post (v (Zone.mem_image.mpr ⟨_,u,rfl⟩))
end Anchor
def stone (s:X.Sector):Trace X s.obj :=
  stitch s.hi (Sub.zone_le.mpr s.le)
lemma legal_stone:Legal (@stone G κ C):=by unfold stone;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_stitch J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Plot.app (Sector.legal_hi J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Plot.app (Sector.legal_lo J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›))) (Plot.app (Plot.app (Sector.legal_hi J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (plot_proof fun i=>(fun {G} {κ} {C} {X} s=>Sub.zone_le.mpr s.le) (x_1 i))
lemma stone_frames (s:X.Sector):Frames (stone s) s.lo s.hi :=
  (Anchor.mk_stitch (inf_eq_right.mpr (Sub.zone_le.mpr s.le)).symm
    (sup_eq_left.mpr (Sub.zone_le.mpr s.le)).symm).frames
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
variable {S:X.Sub} {S':X'.Sub}
def Trace.on (r:Trace X X') (S:X.Sub) (S':X'.Sub):Trace S.obj S'.obj :=
  (S.inc.prod S'.inc).preimage r
def Trace.off (r:Trace X X') (f:(HX.Hom X Y)) (f':(HX.Hom X' Y')):Trace Y Y' :=
  (f.prod f').image r
lemma Trace.legal_on:Legal (@Trace.on G κ C):=by unfold on;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_4) (Plot.app (Plot.app (legal_prod J_4) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›))) (Plot.app (Plot.app (legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_4) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Sub.legal_inc J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.app (Plot.app (Sub.legal_inc J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)
lemma Trace.legal_off:Legal (@Trace.off G κ C):=by unfold off;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>plot_fun fun J_5 r_4 x_5 a=>plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_6) (Plot.app (Plot.app (legal_prod J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) r_5))) (Plot.app (Plot.app (legal_prod J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4) r_5))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4) r_5)) (Plot.reindex ‹Plot x_5› r_5)) ‹Plot x_6›)) (Plot.reindex (Plot.reindex ‹Plot x_4› r_4) r_5)
lemma on_match {x:S.obj.El o} {x':S'.obj.El o} :
    Match (r.on S S') x x'↔Match r (S.inc x) (S'.inc x'):=by
  simp [Match,Trace.on]
lemma off_match {y:Y.El o} {y'} :
    Match (r.off f f') y y' ↔ ∃ x x',Match r x x'∧f x=y∧f' x'=y':=by
  simp [Match,Trace.off,Hom.mem_image,El.exists_pair]
namespace Frames
variable (h:Frames r L U)
include h
lemma on_frames (e:r.down S=S') :
    Frames (r.on S S') (S.inc.preimage L) (S.inc.preimage U):=by
  apply of_match
  · exact fun m n=>S'.inc_injective (h.eq (on_match.mp m) (on_match.mp n))
  · intro x'
    obtain ⟨x,a,m⟩:=mem_down.mp (e.ge (S'.inc_mem x'))
    exact ⟨S.inObj _ a,on_match.mpr (by simpa)⟩
  · simp [on_match,h.lower]
  intro x;rw [Hom.mem_preimage]
  constructor
  · rintro ⟨_,m⟩;exact h.upper (on_match.mp m)
  · intro a
    obtain ⟨x',m⟩:=h.post a
    exact ⟨S'.inObj _ (e.le (m.down (S.inc_mem x))),on_match.mpr (by simpa)⟩
lemma off_frames (k:r.down f.ker=f'.ker) (surj:f'.Surjective) :
    Frames (r.off f f') (f.image L) (f.image U):=by
  apply of_match
  · intro y y' z' m n
    obtain ⟨x,x',a,c,d⟩:=off_match.mp (m.sub n)
    rw [sub_self] at c
    exact sub_eq_zero.mp (d.symm.trans (Hom.mem_ker.mp (k.le (a.down (Hom.mem_ker.mpr c)))))
  · intro y'
    obtain ⟨x',rfl⟩:=surj y'
    obtain ⟨_,m⟩:=h.lift x'
    exact ⟨_,off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩
  · intro y
    rw [off_match,Hom.mem_image]
    constructor
    · rintro ⟨x,x',m,rfl,d⟩
      obtain ⟨z,c,n⟩:=mem_down.mp (k.ge (Hom.mem_ker.mpr d))
      exact ⟨_,h.ker.le (m.diff n),by simp [Hom.mem_ker.mp c]⟩
    · rintro ⟨_,l,rfl⟩
      exact ⟨_,_,h.lower.mpr l,rfl,by simp⟩
  intro y
  rw [Hom.mem_image]
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨x,x',a,rfl,-⟩:=off_match.mp m
    exact ⟨_,h.upper a,rfl⟩
  · rintro ⟨_,u,rfl⟩
    obtain ⟨_,m⟩:=h.post u
    exact ⟨_,off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩
end Frames
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma Frames.down_cap (h:Frames r L U) (D):r.down (U⊓D)=r.down D:=by
  refine le_antisymm (down_mono _ inf_le_right) ?_
  intro _ _ a
  obtain ⟨_,d,m⟩:=mem_down.mp a
  exact m.down (Sub.mem_inf.mpr ⟨h.upper m,d⟩)
lemma Frames.cost (h:Frames r L U) (D) :
    X'.dim - (r.down D).dim=U.leak D - L.leak D:=by
  rw [h.dim,h.dim_down,inf_comm D,inf_comm D,Sub.leak,Sub.leak]
  ring
lemma Sends.range_down (h:Sends r s f f') (hr:Frames r L U)
    (hs:Frames s K V) (strict:f.image U=V⊓f.range) :
    f'.range=s.down f.range:=by
  rw [h.range hr,strict,hs.down_cap]
lemma Sends.central {f f'} (h:Sends r r f f') (g:∀ D,f.image D≤D)
    (D'):f'.image D'≤D':=by
  rw [Hom.image_le];intro _ x' d
  obtain ⟨x,m⟩:=h.source.lift x'
  rw [Hom.mem_preimage,← h.target.pull_iff (h.sends m)]
  exact g _ (f.mem_image_of_mem ((h.source.pull_iff m D').mpr d))
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
def couple (r:Trace X X') (s:Trace Y Y'):Trace ((HX.Obj.prod X Y)) ((HX.Obj.prod X' Y')) :=
  ((Hom.fst X Y).prod (Hom.fst X' Y')).preimage r ⊓
  ((Hom.snd X Y).prod (Hom.snd X' Y')).preimage s
@[simp] theorem match_couple {x:((HX.Obj.prod X Y)).El o} {x'} :
    Match (couple r s) x x'↔Match r x.fst x'.fst∧Match s x.snd x'.snd:=by
  simp [Match,couple]
lemma Frames.prod (h:Frames r L U) (k:Frames s K V) :
    Frames (couple r s) (L.prod K) (U.prod V):=by
  apply Frames.of_match
  · simp only [match_couple]
    rintro _ _ _ ⟨a,b⟩ ⟨c,d⟩
    exact El.ext (h.eq a c) (k.eq b d)
  · intro x'
    obtain ⟨x,i⟩:=h.lift x'.fst
    obtain ⟨y,j⟩:=k.lift x'.snd
    exact ⟨x.pair y,by simp [i,j]⟩
  · simp [h.lower,k.lower]
  · intro x
    simp only [match_couple,Sub.mem_prod]
    constructor
    · rintro ⟨_,a,b⟩;exact ⟨h.upper a,k.upper b⟩
    rintro ⟨a,b⟩
    obtain ⟨x',i⟩:=h.post a
    obtain ⟨y',j⟩:=k.post b
    exact ⟨x'.pair y',by simp [i,j]⟩
lemma Partial.prod (h:Partial r) (k:Partial s):Partial (couple r s) :=
  (h.frame.prod k.frame).toPartial
namespace Sends
lemma pair {g g'} (h:Sends r s f f') (k:Sends r t g g') :
    Sends r (couple s t) (f.pair g) (f'.pair g') :=
  ⟨h.source,h.target.prod k.target,fun m=>by simp [h.sends m,k.sends m]⟩
lemma copair {g g'} (h:Sends r s f f') (k:Sends t s g g') :
    Sends (couple r t) s (f.copair g) (f'.copair g') :=
  ⟨h.source.prod k.source,h.target,fun m=>by
    obtain ⟨a,b⟩:=match_couple.mp m
    simpa using (h.sends a).add (k.sends b)⟩
lemma bij (h:Sends r s f f') (hr:Frames r L U) (hs:Frames s K V)
    (inj:f.Injective) (lo:L.dim=K.dim) (hi:U.dim=V.dim) :
    f'.Bijective:=by
  have e:f.image U=V :=
    Sub.eq_of_le_of_dim_ge (h.high hr hs) (by rw [inj.dim_image,hi])
  exact (h.surj hr hs e).bijective (by rw [hr.dim,hs.dim,lo,hi])
lemma auto {f f'} (h:Sends r r f f') (inj:f.Injective):f'.Bijective :=
  h.bij h.source.frame h.target.frame inj rfl rfl
lemma self {f f'} (h:Sends r r f f') (e:f=Hom.id _):f'=Hom.id _ :=
  h.eq (id h.source) e
end Sends
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma Frames.down_sup (h:Frames r L U) {D E}
    (i:U⊓(D⊔E)≤U⊓D⊔U⊓E) :
    r.down (D⊔E)=r.down D⊔r.down E:=by
  refine le_antisymm ?_ (sup_le (down_mono _ le_sup_left) (down_mono _ le_sup_right))
  intro _ _ a
  obtain ⟨_,d,m⟩:=mem_down.mp a
  obtain ⟨_,g,_,k,rfl⟩:=Sub.mem_sup.mp (i (Sub.mem_inf.mpr ⟨h.upper m,d⟩))
  rw [Sub.mem_inf] at g k
  obtain ⟨_,l⟩:=h.post g.1
  obtain ⟨_,j⟩:=h.post k.1
  exact Sub.mem_sup.mpr ⟨_,l.down g.2,_,j.down k.2,h.eq (l.add j) m⟩
lemma Sends.down_pre (h:Sends r s f f') (D) :
    r.down (f.preimage D)≤f'.preimage (s.down D):=by
  intro _ _ a
  obtain ⟨_,d,m⟩:=mem_down.mp a
  exact Hom.mem_preimage.mpr <| (h.sends m).down (Hom.mem_preimage.mp d)
lemma Sends.preimage (h:Sends r s f f')
    (hr:Frames r L U) (hs:Frames s K V) (e:f.image L=K) (D) :
    f'.preimage (s.down D)=r.down (f.preimage D):=by
  refine le_antisymm ?_ (h.down_pre D)
  intro _ x' d
  obtain ⟨x,m⟩:=h.source.lift x'
  rw [Hom.mem_preimage,hs.down_iff (h.sends m),← e,Sub.mem_sup] at d
  obtain ⟨_,d,_,j,w⟩:=d
  obtain ⟨l,a,rfl⟩:=Hom.mem_image.mp j
  refine mem_down.mpr ⟨x-l,?_,by simpa using m.sub (hr.lower.mpr a)⟩
  rwa [Hom.mem_preimage,Hom.apply_sub,← w,add_sub_cancel_right]
lemma Sends.pre_projector {p p'} (h:Sends r r p p')
    (k:p.Projector) {D} (i:p.image D≤D) :
    p'.preimage (r.down D)=r.down (p.preimage D):=by
  refine le_antisymm ?_ (h.down_pre D)
  intro _ x' d
  obtain ⟨x,m⟩:=h.source.lift x'
  have hr:=h.source.frame
  rw [Hom.mem_preimage,hr.down_iff (h.sends m),Sub.mem_sup] at d
  obtain ⟨_,d,l,a,w⟩:=d
  refine mem_down.mpr ⟨x-l,?_,by simpa using m.sub (hr.lower.mpr a)⟩
  rw [Hom.mem_preimage,Hom.apply_sub, ← k.twice x, ← w,Hom.apply_add,add_sub_cancel_right]
  exact i (p.mem_image_of_mem d)
lemma Sends.projector_dim {p p'} (h:Sends r r p p')
    (hr:Frames r L U) (k:p.Projector) :
    p'.range.dim=(p.image U).dim - (p.image L).dim :=
  h.dim_range hr hr <| le_trans
    (le_inf inf_le_right (inf_le_left.trans (p.image_le_range _)))
    (k.inf_range L)
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Scale
namespace Hom
variable {X Y:C.Obj}
lemma integer_constant (u:G.Integer→((HX.Hom X Y)))
    (step:∀ a,u (a+1)=u a) (a:G.Integer) (hu:Legal u:=by exact byPlot _) :
    u a=u 0:=by
  have bump (x z:G.Integer) :
      u (x+Integer.sum (fun _:HFin (Integer.pos z)=>1))=u x:=by
    have k:=ipred_constant (hu:=by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (hu J) (Plot.app (Plot.app (Integer.legal_add J) (legal_auto x J)) (Plot.app (Plot.app (Plot.app (Plot.app (Integer.legal_partSum J) (legal_auto (HFin (Integer.pos z)) J)) (plot_proof fun i=>Integer.small_pos z)) (plot_fun fun J_1 r x a=>legal_auto 1 J_1)) ‹Plot x_1›)))
      (fun p:IPred (HFin (Integer.pos z))=>u (x+Integer.partSum (fun _=>1) p))
      (fun p i hi=>by rw [Integer.partSum_plus (hf:=by exact fun I=>plot_fun fun J r x a=>legal_auto 1 J) _ hi,add_comm 1,←add_assoc,step])
    rw [Integer.partSum_fullP,Integer.partSum_emptyP,add_zero] at k;exact k
  rw [←bump a (-a),←bump 0 a,zero_add,
    ← eq_add_of_sub_eq (Integer.pos_sub_neg a)]
variable (X)
def copies (n:(fixed ℕ)) [G.Small (HFin n)]:(HX.Hom X X):=(HX.Hom.sum (fun _:HFin n=>id X))
lemma legal_copies:Legal (@copies G kx C):=by unfold copies;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2) (Transfer.Prog.plot_readType ((_:PUnit.{1})×ℕ) (fun ρ=>Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.reindex ‹Plot x_1› r_1)))) (plot_proof fun i=>x_2 i)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (plot_fun fun J_3 r_2 x_3 a=>Plot.app (legal_id J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2))
lemma copies_congr {m n:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin n)] (e:m=n) :
    copies X m=copies X n:=by cases e;rfl
private def copyIndex {Γ:Type*} {C:Context Γ} {I J:NSA.Obj.{0}} {A B:Γ→Type}
    (u:Val C I A) (v:Val C J B) :
    Claim C (∃ (r:Arr I J) (a:J),(∀ i j,r i=r j→i=j) ∧ ∀ j,j≠a ↔ ∃ i,r i=j):=by
  refine ⟨fun t=>∃ (r:A t→B t) (a:B t),(∀ i j,r i=r j→i=j) ∧ ∀ j,j≠a ↔ ∃ i,r i=j, ?_⟩
  have w:Val C (Arr I J) (fun t=>A t→B t):=⟨fun g=>rep_arr (u.get g) (v.get g)⟩
  refine someV (q:=fun (t:Σ u,A u→B u)=>∃ a:B t.1,(∀ i j,t.2 i=t.2 j→i=j) ∧ ∀ j,j≠a ↔ ∃ i,t.2 i=j) w fun r =>
    someV (q:=fun (t:Σ r:(Σ u,A u→B u),B r.1)=>(∀ i j,t.1.2 i=t.1.2 j→i=j) ∧ ∀ j,j≠t.2 ↔ ∃ i,t.1.2 i=j) (prev v) fun a=>andV ?_ ?_
  · refine everyV (q:=fun (t:Σ z:(Σ r:(Σ u,A u→B u),B r.1),A z.1.1)=>∀ j,t.1.1.2 t.2=t.1.1.2 j→t.2=j) (prev (prev u)) fun i =>
      everyV (q:=fun (t:Σ i:(Σ z:(Σ r:(Σ u,A u→B u),B r.1),A z.1.1),A i.1.1.1)=>t.1.1.1.2 t.1.2=t.1.1.1.2 t.2→t.1.2=t.2) (prev (prev (prev u))) fun j =>
      impV (eqV ?_ ?_) (eqV (prev here) here)
    · exact ⟨fun g=>rep_ieval (u.get g.1.1.1.1) (v.get g.1.1.1.1) g.1.1.1.2 g.1.2⟩
    · exact ⟨fun g=>rep_ieval (u.get g.1.1.1.1) (v.get g.1.1.1.1) g.1.1.1.2 g.2⟩
  · refine everyV (q:=fun (t:Σ z:(Σ r:(Σ u,A u→B u),B r.1),B z.1.1)=>t.2≠t.1.2 ↔ ∃ i,t.1.1.2 i=t.2) (prev (prev v)) fun j=>iffV (negV (eqV here (prev here)))
      (someV (q:=fun (t:Σ i:(Σ z:(Σ r:(Σ u,A u→B u),B r.1),B z.1.1),A i.1.1.1)=>t.1.1.1.2 t.2=t.1.2) (prev (prev (prev u))) fun i=>eqV ?_ (prev here))
    exact ⟨fun g=>rep_ieval (u.get g.1.1.1.1) (v.get g.1.1.1.1) g.1.1.1.2 g.2⟩
lemma copies_step {m n:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin n)] (e:m=n+1) :
    copies X m=copies X n+id X:=by
  classical
  obtain ⟨r,a,inj,cover⟩ :
      ∃ (r:(Arr (HFin n) (HFin m))) (a:HFin m),
        (∀ i j,r i=r j→i=j) ∧ ∀ j,j≠a ↔ ∃ i,r i=j:=by
    subst m
    let D:=adB1 start n
    refine (copyIndex (imB1 D (HFin n)).val (imB1 D (HFin (n+1))).val).use ?_
    rintro ⟨_,n⟩
    exact ⟨Fin.succ,0,fun _ _ h=>Fin.succ_injective n h,
      Fin.cases (by simp) (fun i=>by simp)⟩
  have one (j:HFin m) :
      ((HX.Hom.sum (fun i=>if r i=j then id X else 0)))+(if a=j then id X else 0)=id X:=by
    by_cases h:j=a
    · subst j
      have nr i:r i≠a:=fun hi=>(cover _).mpr ⟨i,hi⟩ rfl
      simp [nr]
    rw [ite_eq_right (Ne.symm h),add_zero]
    obtain ⟨i,rfl⟩:=(cover j).mp h
    rw [sum_eq_single i,ite_eq_left rfl]
    intro i' h';rw [ite_eq_right (mt (inj i' i) h')]
  unfold copies
  rw [←sum_congr one,sum_add (hf:=by exact fun I=>plot_fun fun J r_1 x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (legal_auto X J)) (legal_auto X J)) (plot_fun fun J_1 r_2 x_1 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (HFin m) J_1)) (Plot.app (legal_ieval_const r J_1) ‹Plot x_1›)) (Plot.reindex ‹Plot x› r_2)) (legal_auto (id X) J_1) (legal_auto 0 J_1))) (hg:=by exact fun I=>plot_fun fun J r x a_1=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (HFin m) J)) (legal_auto a J)) ‹Plot x›) (legal_auto (id X) J) (legal_auto 0 J)),sum_comm (ha:=by exact fun I=>plot_fun fun J r_1 x a=>plot_fun fun J_1 r_2 x_1 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (HFin m) J_1)) (Plot.app (legal_ieval_const r J_1) ‹Plot x_1›)) (Plot.reindex ‹Plot x› r_2)) (legal_auto (id X) J_1) (legal_auto 0 J_1))]
  simp
def scalar (a:G.Integer):(HX.Hom X X):=copies X a.pos - copies X (Integer.pos (-a))
lemma legal_scalar:Legal (@scalar G kx C):=by unfold scalar;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J_1) (Plot.reindex ‹Plot x› r)) (Plot.reindex ‹Plot x› r)) (Plot.app (Plot.app (Plot.app (legal_copies J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Integer.legal_pos J_1) ‹Plot x_1›)) (plot_proof fun i=>Integer.small_pos (x_1 i)))) (Plot.app (Plot.app (Plot.app (legal_copies J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Integer.legal_pos J_1) (Plot.app (Integer.legal_neg J_1) ‹Plot x_1›))) (plot_proof fun i=>(fun {G:Scale} (a:Integer G)=>Integer.small_pos (-a)) (x_1 i)))
@[simp] theorem scalar_zero:scalar X 0=0:=by
  unfold scalar;apply sub_eq_zero.mpr;apply copies_congr;rw [neg_zero]
lemma scalar_step (a:G.Integer):scalar X (a+1)=scalar X a+id X:=by
  have h :
      Integer.pos (a+1)=a.pos+1∧Integer.pos (-(a+1))=Integer.pos (-a) ∨
      Integer.pos (a+1)=a.pos∧Integer.pos (-a)=Integer.pos (-(a+1))+1:=by
    simp only [Integer.pos,Subring.coe_add,Subring.coe_neg,Subring.coe_one]
    generalize (a:(fixed ℤ))=z
    (refine (ask (ad start z) _).use ?_;rintro ⟨_,z⟩);dsimp only;omega
  unfold scalar
  rcases h with h|h
  · rw [copies_step X h.1,copies_congr X h.2,add_sub_right_comm]
  · rw [copies_congr X h.1,copies_step X h.2,←sub_sub,sub_add_cancel]
@[simp] theorem scalar_one:scalar X 1=id X:=by
  have h:=scalar_step X 0
  rw [zero_add,scalar_zero,zero_add] at h
  exact h
variable (a b:G.Integer)
@[simp] theorem scalar_add:scalar X (a+b)=scalar X a+scalar X b:=by
  have h:=integer_constant (hu:=by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app (Integer.legal_add J) (legal_auto a J)) ‹Plot x›))) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) ‹Plot x›)) (fun z=>scalar X (a+z) - scalar X z)
    (fun z=>by rw [←add_assoc,scalar_step,scalar_step,add_sub_add_right_eq_sub]) b
  rw [add_zero,scalar_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h
@[simp] theorem scalar_neg:scalar X (-a) = -scalar X a :=
  eq_neg_of_add_eq_zero_left (by rw [←scalar_add,neg_add_cancel,scalar_zero])
@[simp] theorem scalar_sub:scalar X (a-b)=scalar X a - scalar X b:=by
  rw [sub_eq_add_neg,scalar_add,scalar_neg,sub_eq_add_neg]
@[simp] theorem scalar_mul:scalar X (a*b)=(scalar X a).comp (scalar X b):=by
  apply sub_eq_zero.mp
  rw [integer_constant (hu:=by exact fun I=>plot_fun fun J r x a_1=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app (Integer.legal_mul J) (legal_auto a J)) a_1))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto X J)) (legal_auto X J)) (legal_auto (scalar X a) J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) a_1)))) (fun z=>scalar X (a*z) - (scalar X a).comp (scalar X z)) (by
    intro z;rw [mul_add,mul_one,scalar_add,scalar_step];apply Hom.ext;intro x;simp)]
  rw [mul_zero];apply Hom.ext;intro x;simp
lemma scalar_natural {X:C.Obj} (f:(HX.Hom X Y)) (a:G.Integer) :
    f.comp (scalar X a)=(scalar Y a).comp f:=by
  apply sub_eq_zero.mp
  rw [integer_constant (hu:=by exact fun I=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto X J)) (legal_auto Y J)) (legal_auto f J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Y J)) (legal_auto Y J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto Y J)) a)) (legal_auto f J)))) (fun z=>f.comp (scalar X z) - (scalar Y z).comp f)
    (fun z=>by rw [scalar_step,scalar_step];apply Hom.ext;intro x;simp)]
  apply Hom.ext;intro x;simp
lemma scalar_natural_apply {X:C.Obj} (f:(HX.Hom X Y)) (a:G.Integer) (x:X.El s) :
    f (scalar X a x)=scalar Y a (f x):=by
  rw [←comp_apply,scalar_natural,comp_apply]
lemma scalar_widen_sum {H:Scale} (h:H≤G)
    [H.Small I] [G.Small I] {u:I→H.Integer}
    (hu:Legal u:=by exact byPlot _) :
    scalar X ((Integer.sum u).widen h)=(HX.Hom.sum (fun i=>scalar X ((u i).widen h))):=by
  have e:=sum_of_steps (hu:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app (Integer.legal_widen J) (plot_proof fun i=>h)) (Plot.app (Plot.app (Plot.app (Plot.app (Integer.legal_partSum J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small H I›)) (hu J)) ‹Plot x›))) (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app (Integer.legal_widen J) (plot_proof fun i=>h)) (Plot.app (hu J) ‹Plot x›)))
    (fun p=>scalar X ((Integer.partSum u p).widen h))
    (fun i=>scalar X ((u i).widen h))
    (fun p i hi=>by rw [Integer.partSum_plus (hf:=hu) u hi,←scalar_add];rfl)
  rw [Integer.partSum_emptyP,Integer.partSum_fullP,
    show Integer.widen h 0=0 from rfl,scalar_zero,add_zero] at e
  exact e
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma join_pair {w v:κ.Wire} (A B:C.Zone w) (D E:C.Zone v) :
    (A⊔B).prod (D⊔E)=A.prod D⊔B.prod E:=by
  apply Zone.ext;intro x
  rw [Zone.mem_prod,Zone.mem_sup,Zone.mem_sup,Zone.mem_sup]
  constructor
  · rintro ⟨⟨a,ha,b,hb,e⟩,⟨c,hc,d,hd,f⟩⟩
    refine ⟨a.pair c,by simp [ha,hc],b.pair d,by simp [hb,hd], ?_⟩
    simp [Pin.ext_iff,e,f]
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨p,q⟩:=Zone.mem_prod.mp ha
    obtain ⟨r,s⟩:=Zone.mem_prod.mp hb
    exact ⟨⟨_,p,_,r,by simp⟩,⟨_,q,_,s,by simp⟩⟩
variable {N D:C.Zone X.wire} {M E:C.Zone Y.wire}
variable {a:D≤N} {b:E≤M}
variable {r:Trace X (sheetObj X a)} {s:Trace Y (sheetObj Y b)}
lemma Anchor.prod (h:Anchor r L U) (j:Anchor s K V) :
    Anchor (X:=(HX.Obj.prod X Y)) (e:=((HX.Obj.prod (sheetObj X a) (sheetObj Y b))).le)
      (couple r s) (L.prod K) (U.prod V) where
  lo:=by
    change L.zone.prod K.zone=U.zone.prod V.zone⊓D.prod E
    rw [h.lo,j.lo]
    apply Zone.ext;intro x;simp;tauto
  hi:=by
    change N.prod M=U.zone.prod V.zone⊔D.prod E
    rw [h.hi,j.hi,join_pair]
  same {o x x'}:=by
    refine match_couple.trans ?_
    rw [h.same,j.same]
    constructor
    · rintro ⟨⟨p,u,i,i',e,e'⟩,⟨q,v,k,k',f,f'⟩⟩
      refine ⟨p.pair q, ?_,?_,?_, ?_,?_⟩
      · change ((U.zone.prod V.zone).contains _)
        simp [u,v]
      · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
      · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
      · exact (El.pair_view p q i k).symm.trans (by rw [e,f,El.eta])
      · exact (El.pair_view (X:=sheetObj X a) (Y:=sheetObj Y b) p q i' k').symm.trans (by rw [e',f',El.eta])
    · rintro ⟨p,u,i,i',rfl,rfl⟩
      exact ⟨⟨_,(Zone.mem_prod.mp u).1,(Zone.mem_prod.mp i).1,(Zone.mem_prod.mp i').1,rfl,rfl⟩,
        ⟨_,(Zone.mem_prod.mp u).2,(Zone.mem_prod.mp i).2,(Zone.mem_prod.mp i').2,rfl,rfl⟩⟩
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
namespace Runner
variable {n:(fixed ℕ)}
def num (n:(fixed ℕ)) (hn:G.Mod n):G.Integer :=
  ⟨n,by change G.Mod (↑(↑n:(fixed ℤ)));simpa⟩
set_option maxHeartbeats 550000 in
lemma legal_num:Legal (@num G):=by
  unfold num
  exact legal_fun fun J x hx=>plot_fun fun K r _ _ =>
    plot_subtype_mk (Lift.plot_map (fun n:ℕ=>(n:ℤ)) (hx.reindex r))
lemma val_lt (i:HFin n):hval i<n:=by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact i.isLt
lemma mod_val (i:HFin n) (hn:G.Mod n):G.Mod (hval i):=by
  have h:(hval i:(fixed ℝ))<n:=hnatCast_lt.mpr (val_lt i)
  (apply Grow.boundedBy hn <;> first | positivity | linarith only [h,trop_hnatCast (hval i)])
end Runner
scoped instance:SMul G.Integer (X.El s):=⟨fun a x=>Hom.scalar X a x⟩
scoped instance:SMul G.Integer ((HX.Hom X Y)):=⟨fun a f=>(Hom.scalar Y a).comp f⟩
lemma smul_el (a:G.Integer) (x:X.El s):a•x=Hom.scalar X a x:=rfl
@[simp] lemma smul_apply (a:G.Integer) (f:(HX.Hom X Y)) (x:X.El s) :
    (a•f) x=a•f x:=Hom.comp_apply ..
@[simp] lemma map_smul (a:G.Integer) (f:(HX.Hom X Y)) (x:X.El s) :
    f (a•x)=a•f x:=f.scalar_natural_apply ..
scoped instance:Module G.Integer (X.El s):={
  one_smul:=by simp [smul_el]
  mul_smul:=by simp [smul_el]
  smul_zero:=by simp [smul_el]
  smul_add:=by simp [smul_el]
  , add_smul:=by simp [smul_el]
  zero_smul:=by simp [smul_el]
}
scoped instance:Module G.Integer ((HX.Hom X Y)):={
  one_smul f:=by apply Hom.ext;intro x;simp
  mul_smul a b f:=by apply Hom.ext;intro x;simp [mul_smul]
  smul_zero a:=by apply Hom.ext;intro x;simp
  smul_add a f g:=by apply Hom.ext;intro x;simp [smul_add]
  , add_smul a b f:=by apply Hom.ext;intro x;simp [add_smul]
  zero_smul f:=by apply Hom.ext;intro x;simp
}
lemma legal_hsmul:Legal (fun X Y:C.Obj =>
    (· • · : G.Integer→((HX.Hom X Y))→((HX.Hom X Y)))):=by
  change Legal (fun _ _ a f=>Hom.comp (Hom.scalar _ a) f)
  exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.app (Plot.app (Hom.legal_scalar J_3) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex ‹Plot x_2› r_2))) ‹Plot x_3›
@[simp] lemma fst_smul (a:G.Integer) (x:((HX.Obj.prod X Y)).El s) :
    (a•x).fst=a•x.fst:=by rw [← Hom.fst_apply,Dense.map_smul,Hom.fst_apply]
@[simp] lemma snd_smul (a:G.Integer) (x:((HX.Obj.prod X Y)).El s) :
    (a•x).snd=a•x.snd:=by rw [← Hom.snd_apply,Dense.map_smul,Hom.snd_apply]
@[simp] lemma eval_smul {W:I→C.Obj} (a:G.Integer) (x:(Obj.pi W).El s) (i:I) :
    (a•x).eval i=a•x.eval i:=map_smul ..
@[simp] lemma entry_smul {W:I→C.Obj} {Z:J→C.Obj} (a:G.Integer)
    (f:(HX.Hom (Obj.pi Z) (Obj.pi W))) (i j) :
    (a•f).entry i j=a•f.entry i j:=by apply Hom.ext;intro x;simp [Hom.entry_apply]
lemma smul_mem (a:G.Integer) {x:X.El s} {U:X.Sub} (h:((U).contains x)) :
    ((U).contains (a•x)):=by
  rw [← U.proj_eq_zero,map_smul,U.proj_eq_zero.mpr h,smul_zero]
class Flat (X:C.Obj):Prop where
  inj {a:G.Integer} (h:a≠0):(Hom.scalar X a).Injective
namespace Flat
variable [Flat X]
lemma smul_inj {a:G.Integer} (h:a≠0) {x y:X.El s} (e:a•x=a•y) :
    x=y:=inj h e
lemma unsmul {a:G.Integer} (h:a≠0) (x:X.El s):∃ y,a•y=x :=
  ((inj h).bijective le_rfl).2 x
instance [Flat Y]:Flat ((HX.Obj.prod X Y)) where
  inj {a} h:=by
    rw [Hom.injective_iff_top]
    intro x y he
    change a•x=a•y at he
    apply El.ext
    · exact smul_inj h (by simpa using congrArg El.fst he)
    · exact smul_inj h (by simpa using congrArg El.snd he)
instance:Flat (X.pow I) where
  inj {a} h:=by
    rw [Hom.injective_iff_top]
    intro x y he
    change a•x=a•y at he
    apply El.pi_ext;intro i
    exact smul_inj h (by simpa using congrArg (·.eval i) he)
instance (U:X.Sub):Flat U.obj where
  inj {a} h _ _ _ he:=U.inc_injective (smul_inj h (by rw [← map_smul, ← map_smul];exact congrArg _ he))
instance (U:X.Sub):Flat U.quo where
  inj {a} h:=by
    suffices hh:(Hom.scalar U.quo a).Surjective from (hh.bijective le_rfl).1
    intro s x
    obtain ⟨x,rfl⟩:=U.proj_surjective x
    obtain ⟨y,rfl⟩:=unsmul h x
    exact ⟨_,(map_smul ..).symm⟩
lemma unsmul_mem {a:G.Integer} (h:a≠0) {x:X.El s} {U:X.Sub} (hx:((U).contains (a•x))) :
    ((U).contains x):=by
  rw [← U.proj_eq_zero] at hx ⊢
  exact smul_inj h (by rw [← map_smul,hx,smul_zero])
end Flat
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X X':C.Obj} {r:Trace X X'} {L U:X.Sub}
variable {I:NSA.Obj.{0}} [G.Small I]
variable {Y Y':I→C.Obj}
lemma Frames.pi_inj
    (hr:Frames r L U)
    {K:∀ i,(Y i).Sub} {f:∀ i,(HX.Hom X (Y i))} {f':∀ i,(HX.Hom X' (Y' i))}
    (send:∀ i {x:X.El ⊤} {x'},Match r x x'→(((K i).contains (f i x))↔f' i x'=0))
    (inj:(Hom.pi f).Injective)
    (dim:(Sub.pi K).dim=L.dim)
    (y:Legal Y:=by exact byPlot _) (y':Legal Y':=by exact byPlot _)
    (k:Legal K:=by exact byPlot _) (g:Legal f:=by exact byPlot _) (g':Legal f':=by exact byPlot _) :
    (Hom.pi f').Injective:=by
  have e:(Hom.pi f).image L=Sub.pi K:=by
    apply Sub.eq_of_le_of_dim_ge _ (by rw [dim,inj.dim_image])
    rw [Hom.image_le,Sub.le_iff]
    intro x a
    rw [Hom.mem_preimage,Sub.mem_pi]
    intro i
    rw [Hom.eval_pi]
    exact (send i (hr.lower.mpr a)).mpr (by simp)
    all_goals assumption
  rw [Hom.injective_iff]
  intro x' h
  obtain ⟨x,m⟩:=hr.lift x'
  rw [← hr.lower_iff m,← inj.apply_mem_image,e,Sub.mem_pi]
  intro i
  rw [Hom.eval_pi,send i m,← Hom.eval_pi,h]
  simp
  all_goals assumption
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls]
variable {X Y Z:H.Obj} {B:G.R} {D:Stage} {M:D.Motion}
variable {a b c d:ℝ}
variable {P:Cold H D}
structure Stamp (P:Cold H D) (w:Window X) (d:ℝ) where
  mark:D.Mark (Band X d)
  l:P.Link w.cell ⟨_,mark⟩
  put (x):l.pin (w.put x)=q X d x
  den:w.den=left X d
variable {w:Window X} {z:Window Y}
def stamp (P:Cold H D) (hx:Bar B X) (hw:w.den=left X d):Stamp P w d:=by
  let f:=w.entrance (o:=here)
  have ke:Realize.sg (left X d)=f.ker:=by
    rw [← hw]
    exact SetLike.ext (fun x=>(w.put_zero x).symm)
  let e:Band X d ≃+ w.cell.El here :=
    (QuotientAddGroup.quotientAddEquivOfEq ke).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f w.onto)
  have h:(Grow 2 w.cell.dim 1):=by
    rw [w.cell_dim,hw]
    exact small_prefix hx d
  exact ⟨((P.obj _ h).transport e.symm).mark,
    ⟨h,(P.obj _ h).transportIso e.symm⟩,fun x=>e.symm_apply_apply (q X d x),hw⟩
lemma Stamp.sg (S:Stamp P w d) (U) :
    bandCut X d U=(S.l.cut (w.push U)).sg:=by
  ext y
  obtain ⟨y,rfl⟩:=S.l.pin.surjective y
  rw [bandCut,AddSubgroup.mem_map,Stage.Obj.Cut.mem_sg,S.l.mem_cut,w.mem_push]
  simp [← S.put]
lemma Stamp.reads (S:Stamp P w d):Reads S.mark where
  adm U:=by rw [S.sg];exact (S.l.cut (w.push U)).adm
  weight U:=by rw [S.sg, ← congrArg U.leak S.den, ← w.push_dim];exact S.l.st_len (w.push U)
  lifts V hv:=by
    obtain ⟨U,e⟩:=S.l.cut_surj ⟨V,hv⟩
    exact ⟨w.pull U,by rw [S.sg,w.push_pull,e]⟩
lemma Stamp.trim {r} (S:Stamp P w d) (T:Stamp P z r)
    (f:(HX.Hom X Y)) (ha:z.a≤w.a) (hb:z.b≤w.b) (hz:0≤z.a) :
    ∃ g,Stage.Obj.IsHom (C:=D) ⟨_,S.mark⟩ ⟨_,T.mark⟩ g ∧
      ∀ x,g (q X d x)=q Y r ((f x).roll (w.a-z.a)):=by
  obtain ⟨g,h⟩:=w.trim z f ha hb hz
  refine ⟨_,(S.l.map T.l g).isHom,fun x => ?_⟩
  rw [← S.put,S.l.map_pin,h,T.put]
def drifting (m:ℝ→D.Mark (Band X d)) (h:∀ t,Reads (m t)) :
    D.drift.Mark (Band X d) :=
  ⟨m,fun V hv t s=>by
    obtain ⟨U,rfl⟩:=(h t).lifts V (hv t)
    exact ((h t).weight U).unique ((h s).weight U)⟩
lemma reads_drifting (m:ℝ→D.Mark (Band X d)) (h:∀ t,Reads (m t)) :
    Reads (drifting m h) where
  adm U t:=(h t).adm U
  weight U:=(h 0).weight U
  lifts V hv:=(h 0).lifts V (hv 0)
variable (P) (hB:Deep B)
def center (B:G.R) (s:ℝ):=B/2+G.ofReal s
def mid (B:G.R) (X:H.Obj) (a b t:ℝ):Window X :=
  ⟨center B (a+t),center B (b+t)⟩
lemma center_le (B:G.R):Monotone (center B) :=
  fun _ _ h=>add_le_add_right ((St.cast_le ..).mpr h) _
include hB in
open St in
lemma bounds (s):0≤center B s∧center B s≤B:=by
  unfold center
  have t:=(Grow.twoBound (2:G.R)).mulOne (St.estimates G s).1
  have p:=hB.large.lt_of_mod t hB.pos.le
  have q:=hB.large.lt_of_mod t.negLeft hB.pos.le
  constructor <;> linarith only [p,q]
lemma center_sub (B:G.R) (s t) :
    center B s - center B t=G.ofReal (s - t):=by
  rw [St.cast_sub]
  exact add_sub_add_left_eq_sub ..
include hB in
lemma middle_den (hx:Bar B X) (a b t:ℝ):(mid B X a b t).den=left X (b-a):=by
  change (X.rollIm (center B (b+t))).back (center B (a+t))=_
  rw [back_rollIm hx (bounds hB _).1 (bounds hB _).2,center_sub,add_sub_add_right_eq_sub,left]
def middle (hB:Deep B) (hx:Bar B X) (a b t:ℝ):Stamp P (mid B X a b t) (b-a) :=
  stamp P hx (middle_den hB hx ..)
include P hB in
lemma vessel:Nonempty (Vessel H B (Drift.motion D)):=by
  refine ⟨⟨hB,fun h a b=>drifting _ (fun t=>(middle P hB h a b t).reads),
    fun _ _ _=>reads_drifting .., ?_⟩⟩
  intro X Y h k f s a b c d ha hb
  have step (t):∃ g,Stage.Obj.IsHom (C:=D)
      ⟨_,(middle P hB h a b (t+s)).mark⟩ ⟨_,(middle P hB k c d t).mark⟩ g ∧
      ∀ x,g (q X (b-a) x)=q Y (d-c) ((f x).roll (G.ofReal (a+s-c))):=by
    have e:(mid B X a b (t+s)).a - (mid B Y c d t).a=G.ofReal (a+s-c):=by
      rw [mid,mid,center_sub]
      congr 1
      abel
    rw [← e]
    apply Stamp.trim
    · exact center_le B (show c+t≤a+(t+s) by linarith)
    · exact center_le B (show d+t≤b+(t+s) by linarith)
    · exact (bounds hB _).1
  obtain ⟨g,_,e⟩:=step 0
  refine ⟨g,fun t => ?_,e⟩
  obtain ⟨g',hg',e'⟩:=step t
  have eq:g=g':=funext <| (q_surj X (b-a)).forall.mpr (fun x=>(e x).trans (e' x).symm)
  exact eq.symm ▸ hg'
end OAI.NumberTheory.RFS.RC.Heating
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Classical
lemma d_sq_bracket {X Y:V.Flag} {a:(fixed ℝ)} (m:G.Mod a)
    (l:X≤Y.shift a m) (r:Y≤X.shift a m) :
    X.d Y^2≤G.res a^2*V.dim:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [x.d_sq y, ← F.sum_mass]
  have ll:=legal_bin Scale.legal_sub x.legal_res y.legal_res
  have z:=legal_fun (f:=fun i=>(x.res i - y.res i)^2) fun _ _ h =>
    (Scale.legal_pow 2).map (ll.map h)
  rw [← Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (legal_bin Scale.legal_mul z F.legal_mass)
    (legal_bin Scale.legal_mul (legalK _) F.legal_mass) ?_
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e];simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p:=(x.le_iff (y.shift _ m)).mp l i e
  have q:=(y.le_iff (x.shift _ m)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  rw [Frame.Code.res_eq,Frame.Code.res_eq]
  have u:=(Scale.res_le_iff (x.mod i) ((y.mod i).add m)).mpr (.of_le p)
  have v:=(Scale.res_le_iff (y.mod i) ((x.mod i).add m)).mpr (.of_le q)
  rw [Scale.res_add (y.mod i) m] at u
  rw [Scale.res_add (x.mod i) m] at v
  exact sq_le_sq.mpr ((abs_le.mpr (by constructor <;> linarith only [u,v])).trans (le_abs_self _))
lemma d_sq_unit {X Y:V.Flag} (x:X.Within 0 1) (y:Y.Within 0 1) :
    X.d Y^2≤V.dim:=by
  have h {X Y:V.Flag} (x:X.Within 0 1) (y:Y.Within 0 1):X≤Y.shift 1 G.mod_one:=by
    intro t;rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [x.high l];exact bot_le
    · rw [y.low (sub_nonpos.mpr l)];exact le_top
  simpa using d_sq_bracket G.mod_one (h x y) (h y x)
abbrev Holds (g:Hom V V) (X:V.Flag):=∀ t,g.image (X.cut t)≤X.cut t
def tick (m k:(fixed ℕ)):(fixed ℝ):=(k:(fixed ℝ))/(m:(fixed ℝ))
lemma tickLegal:Legal tick :=
  legal_fun fun _ _ h=>plot_fun fun _ r _ l =>
    Lift.plot_map₂ (· / ·) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) l)
      (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (h.reindex r))
abbrev Rung (M:(fixed ℕ)):=HFin (M+1)
def rung (M k:(fixed ℕ)):Rung M:=(by refine (im (ad (ad start M) k) _).pick ?_;exact (fun ρ=>⟨min ρ.2 ρ.1.2,Nat.lt_succ_of_le (min_le_right ..)⟩))
variable {M:(fixed ℕ)}
instance:Nonempty (HFin (M+1)):=⟨rung M 0⟩
structure Marks (m:(fixed ℕ)) (U:(fixed ℕ)→V.Sub):Prop where
  pos:0 < m
  lic:Legal U
  mono:Antitone U
  zero:U 0 = ⊤
namespace Marks
variable {m:(fixed ℕ)} {U:(fixed ℕ)→V.Sub} (mu:Marks m U)
include mu
def stepAt (m:(fixed ℕ)) (j:Rung M):=min (hval j) m
lemma mod (j:Rung M):G.Mod (tick m (stepAt m j)):=by
  have mp:=mu.pos
  have:0≤tick m (stepAt m j)∧tick m (stepAt m j)≤1:=by
    (revert mp;refine (ask (ad (ad (ad start m) M) j) _).use ?_;rintro ⟨⟨⟨_,m⟩,M⟩,j⟩ mp);exact ⟨by positivity,(div_le_one (by positivity)).mpr
      (by exact_mod_cast min_le_right _ _)⟩
  exact Scale.Mod.of_between G.mod_one this.1 this.2
variable (M) [G.Small (Rung M)]
lemma span:Sub.join (fun j:Rung M=>U (stepAt m j)) = ⊤ := by
  apply top_unique;apply le_trans _ (Sub.le_join _ (rung M 0))
  rw [show stepAt m (rung M 0)=0 by (refine (ask (ad (ad start M) m) _).use ?_;rintro ⟨⟨_,M⟩,m⟩);simp,mu.zero]
def flag:V.Flag:=by
  have l:Legal (fun j:Rung M=>stepAt m j):=legal_fun fun P _ h =>
    Lift.plot_map₂ min (legal_hval.map h) (legal_auto m P)
  exact Flag.span (fun j:Rung M=>tick m (stepAt m j)) (fun j=>U (stepAt m j)) (mod mu) (span M mu)
    (legal_fun fun P _ h=>(tickLegal.map (legal_auto m P)).app (l.map h))
    (legal_fun fun _ _ h=>mu.lic.map (l.map h))
omit mu in
lemma legal_flag:Legal (@flag G kx C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ a _ hM =>
    plot_fun fun _ b _ hm=>plot_fun fun _ c _ hU =>
    plot_fun fun _ d _ _=>plot_fun fun P e _ hS => ?_
  have i:=Lift.plot_map₂ (· + ·) ((((hM.reindex b).reindex c).reindex d).reindex e)
    (legal_auto (1:fixed ℕ) P)
  have h:=Screen.legalFin.map i
  have w:=(((hm.reindex c).reindex d).reindex e)
  have s:=(((((v.reindex a).reindex b).reindex c).reindex d).reindex e)
  unfold flag
  refine (((((((((Flag.legal_span.map s).app h).app hS).app
    (plot_proof _)).app ?_).app ?_).app (plot_proof _)).app
    (plot_proof _)).app (plot_proof _)).app (plot_proof _)
  · refine plot_fun fun _ r _ hr => ?_
    exact (tickLegal.map (w.reindex r)).app
      (Lift.plot_map₂ min (Screen.plotVal (i.reindex r) hr) (w.reindex r))
  · refine plot_fun fun _ r _ hr => ?_
    exact (((hU.reindex d).reindex e).reindex r).app
      (Lift.plot_map₂ min (Screen.plotVal (i.reindex r) hr) (w.reindex r))
structure Shows (m:(fixed ℕ)) (U:(fixed ℕ)→V.Sub) (X:V.Flag):Prop extends Marks m U where
  cut_le {t S}:X.cut t≤S ↔ ∀ k ≤ m,t≤tick m k→U k≤S
lemma shows (le:m≤M):Shows m U (mu.flag M) where
  toMarks:=mu
  cut_le:=by
    intro t S;rw [flag,Flag.cut_span_le];constructor
    · intro h k km
      have e:stepAt m (rung M k)=k:=by
        (revert km le;refine (ask (ad (ad (ad start k) m) M) _).use ?_;rintro ⟨⟨⟨_,k⟩,m⟩,M⟩ km le)
        exact (show ∀ k m M:ℕ,k ≤ m→m≤M→min (min k M) m=k from by
          intro k m M h u;rw [min_eq_left (h.trans u),min_eq_left h]) k m M (by assumption) (by assumption)
      simpa only [e] using h (rung M k)
    · exact fun h j=>h _ (min_le_right ..)
omit mu
variable {X:V.Flag} (s:Shows m U X)
include s
lemma Shows.within:X.Within 0 1 where
  low h:=top_unique <| s.zero ▸ s.cut_le.mp le_rfl 0 s.pos.le
    (h.trans (by (refine (ask (ad start m) _).use ?_;rintro ⟨_,m⟩);simp))
  high h:=bot_unique <| s.cut_le.mpr fun k km l =>
    ((h.trans_le l).not_ge (by
      have p:=s.pos;(revert km p;refine (ask (ad (ad start m) k) _).use ?_;rintro ⟨⟨_,m⟩,k⟩ km p)
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast km))).elim
lemma Shows.holds {g:Hom V V} (h:∀ k,g.image (U k)≤U k):Holds g X:=by
  intro t;rw [Hom.image_le,s.cut_le]
  intro k km l;rw [←Hom.image_le]
  exact (h k).trans (s.cut_le.mp le_rfl k km l)
lemma Shows.witness {a:(fixed ℝ)} (l:a≤1) :
    ∃ k ≤ m,a≤tick m k∧X.cut a≤U k:=by
  obtain ⟨k,km,h,min⟩:∃ k ≤ m,a≤tick m k ∧ ∀ j,a≤tick m j→k≤j:=by
    have p:=s.pos
    refine ⟨Lift.map (fun z:ℝ => ⌈z⌉₊) (a*m), ?_, ?_, ?_⟩
    · (revert p l;refine (ask (ad (ad start m) a) _).use ?_;rintro ⟨⟨_,m⟩,a⟩ p l)
      exact Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) p)
    · (revert p;refine (ask (ad (ad start m) a) _).use ?_;rintro ⟨⟨_,m⟩,a⟩ p)
      exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    · intro j h
      (revert p h;refine (ask (ad (ad (ad start m) a) j) _).use ?_;rintro ⟨⟨⟨_,m⟩,a⟩,j⟩ p h)
      exact Nat.ceil_le.mpr ((le_div_iff₀ (by positivity)).mp h)
  exact ⟨k,km,h,s.cut_le.mpr fun _ _ b=>s.mono (min _ b)⟩
lemma Shows.round {F:V.Flag} (f:F.Within 0 1)
    (h:∀ k,U k=F.cut (tick m k)) :
    X.d F^2≤G.res (m:(fixed ℝ))⁻¹^2*V.dim:=by
  have p:=s.pos
  have lower:(1:(fixed ℝ)) ≤ m:=by (revert p;refine (ask (ad start m) _).use ?_;rintro ⟨_,m⟩ p);exact_mod_cast p
  have mn:=inv_nonneg.mpr (trop_hnatCast m)
  apply d_sq_bracket (Scale.mod_inv_of_nontiny (fun h =>
    h (Grow.of_abs_le (by rw [abs_one,abs_of_nonneg (trop_hnatCast _)];exact lower))))
  · intro t;rw [Flag.cut_shift,s.cut_le]
    intro k km l;rw [h];apply F.antitone;exact (sub_le_self _ mn).trans l
  · intro t;rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [f.high l];exact bot_le
    rcases lt_or_ge t 0 with t0|t0
    · rw [s.within.low ((sub_le_self _ mn).trans t0.le)];exact le_top
    obtain ⟨k,km,b,w⟩:∃ k ≤ m,t - (m:(fixed ℝ))⁻¹≤tick m k∧tick m k≤t:=by
      refine ⟨Lift.map (fun z:ℝ => ⌊z⌋₊) (t*m), ?_, ?_, ?_⟩
      · (revert l;refine (ask (ad (ad start t) m) _).use ?_;rintro ⟨⟨_,t⟩,m⟩ l)
        apply Nat.floor_le_of_le;exact mul_le_of_le_one_left (by positivity) l
      · (revert p;refine (ask (ad (ad start t) m) _).use ?_;rintro ⟨⟨_,t⟩,m⟩ p)
        rw [le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
        exact (Nat.sub_one_lt_floor _).le
      · (revert t0 p;refine (ask (ad (ad start t) m) _).use ?_;rintro ⟨⟨_,t⟩,m⟩ t0 p)
        exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    exact (F.antitone w).trans ((h k) ▸ s.cut_le.mp le_rfl k km b)
omit s
def left (m k j:(fixed ℕ)):=max (k-m) (min k (min m j))
def right (m k j:(fixed ℕ)):=k - left m k j
variable {Y Z:V.Flag} {A B:(fixed ℕ)→V.Sub}
lemma Shows.merge (x:Shows m A X) (y:Shows m B Y)
    (z:Shows (2*m) U Z) (d:m≤M)
    (h:∀ k,U k=Sub.join (fun j:Rung M=>A (left m k (hval j))⊓B (right m k (hval j)))) :
    Z=X.mid Y:=by
  have sum (a b):tick (2*m) (a+b)=(tick m a+tick m b)/2:=by
    (refine (ask (ad (ad (ad start a) b) m) _).use ?_;rintro ⟨⟨⟨_,a⟩,b⟩,m⟩);push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
  apply HX.Obj.Flag.ext
  intro t
  rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [z.cut_le]
    intro k km l;rw [h]
    have lz:Legal (fun j:Rung M=>A (left m k (hval j))⊓B (right m k (hval j))):=by
      refine legal_fun fun P _ h => ?_
      have lm:=legal_auto m P
      have lk:=legal_auto k P
      have q:=Lift.plot_map₂ max (Lift.plot_map₂ (· - ·) lk lm)
        (Lift.plot_map₂ min lk (Lift.plot_map₂ min lm (legal_hval.map h)))
      exact (((Sub.legal_inf P).app (legal_auto V P)).app (x.lic.map q)).app
        (y.lic.map (Lift.plot_map₂ (· - ·) lk q))
    refine Sub.join_le ?_ lz
    intro j
    generalize hval j=r
    obtain ⟨a,b,c⟩:left m k r ≤ m∧right m k r ≤ m∧left m k r+right m k r=k:=by
      (revert km;refine (ask (ad (ad (ad start k) m) r) _).use ?_;rintro ⟨⟨⟨_,k⟩,m⟩,r⟩ km);change k≤2*m at km;rw [two_mul] at km
      exact (show ∀ k m r:ℕ,k ≤ m+m →
          let x:=max (k-m) (min k (min m r))
          x ≤ m∧k-x ≤ m∧x+(k-x)=k from by
        intro k m r h
        let x:=max (k-m) (min k (min m r))
        change x ≤ m∧k-x ≤ m∧x+(k-x)=k
        have u:x ≤ m:=max_le (by omega) ((min_le_right ..).trans (min_le_left ..))
        have v:x≤k:=max_le (Nat.sub_le ..) (min_le_left ..)
        have b:k-m≤x:=le_max_left ..
        omega) k m r km
    refine (inf_le_inf (x.cut_le.mp le_rfl _ a le_rfl)
      (y.cut_le.mp le_rfl _ b le_rfl)).trans (Flag.le_cut_add ?_)
    rw [div_le_iff₀ (by norm_num),mul_one_div,←sum,c];exact l
  · rw [Flag.cut_add_le]
    intro a b l
    rcases lt_or_ge 1 a with e|e
    · simp [x.within.high e]
    rcases lt_or_ge 1 b with f|f
    · simp [y.within.high f]
    obtain ⟨i,u,a1,a2⟩:=x.witness e
    obtain ⟨j,v,b1,b2⟩:=y.witness f
    have w:i+j≤2*m:=by rw [two_mul];exact add_le_add u v
    rw [div_le_iff₀ (by norm_num)] at l
    have r:t≤tick (2*m) (i+j):=by rw [sum];linarith only [a1,b1,l]
    refine le_trans (inf_le_inf a2 b2) (le_trans ?_ (z.cut_le.mp le_rfl _ w r))
    rw [h];refine le_trans ?_ (Sub.le_join _ (rung M i))
    obtain ⟨g,k⟩:left m (i+j) (hval (rung M i))=i∧right m (i+j) (hval (rung M i))=j:=by
      (revert u v d;refine (ask (ad (ad (ad (ad start i) m) j) M) _).use ?_;rintro ⟨⟨⟨⟨_,i⟩,m⟩,j⟩,M⟩ u v d)
      exact (show ∀ i m j M:ℕ,i ≤ m→j ≤ m→m≤M →
          let x:=max (i+j-m) (min (i+j) (min m (min i M)))
          x=i∧i+j - x=j from by
        intro i m j M h v d
        rw [min_eq_left (h.trans d),min_eq_right h,min_eq_right (by omega:i ≤ i+j),
          max_eq_right (by omega:i+j-m ≤ i)]
        simp) i m j M (by assumption) (by assumption) (by assumption)
    rw [g,k]
end Marks
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls]
variable {X Y Z:H.Obj} {B:G.R} {D:Stage} {M:D.Motion}
variable {a b c d:ℝ}
namespace Vessel
open Tower Filter
variable (P:Vessel H B M) (h:Bar B X) (k:Bar B Y)
variable {U V:X.Sub}
local instance centerGroup {X:H.Obj} {P:Vessel H B M} {h:Bar B X}:AddCommGroup (P.tower h).α:=(P.tower h).group
structure Realizes (U:X.Sub) (d:ℝ) (L:(P.tower h).Lat):Prop where
  le:L≤(P.tower h).tail 0
  mem {z x}:P.Near h 0 d z x→(z∈L↔((U).contains x))
  sw:left X d≤U
  st:HasSt (U.leak (left X d)) (M.unit*(len L - len ((P.tower h).tail d)))
lemma realization (hd:0≤d) (hu:left X d≤U) :
    ∃ L,P.Realizes h U d L:=by
  let T:=P.tower h
  let e:=T.tailIso 0 d
  let W:=e.hom.comap (P.cut h 0 d U)
  have test (z:(T.tail 0).sg) x (hzx:P.Near h 0 d z x) :
      (T.tail 0).cls (T.tail d) z∈W↔((U).contains x):=by
    change e ((T.tail 0).cls _ z)∈P.cut h 0 d U↔_
    rw [show e _=P.atBand h 0 d x from (T.tailIso_cls 0 d z).trans hzx.choose_spec]
    exact P.at_mem h (by rwa [sub_zero]) _
  have stable:Lat.Stable W:=by
    intro s hs v hv
    obtain ⟨z,rfl⟩:=(T.tail 0).cls_surj (T.tail d) v
    obtain ⟨x,hx⟩:=P.near_of_mem h z.property d
    rw [Lat.shiftWin_cls]
    exact (test _ _ (hx.roll hs)).mpr (U.roll_mem _ ((test z x hx).mp hv))
  refine ⟨stable.pull,stable.pull_le,fun {z x} hx => ?_,hu, ?_⟩
  · exact (stable.val_mem_pull ⟨_,hx.mem⟩).trans (test _ x hx)
  have len_eq:len W=len (P.cut h 0 d U) :=
    (Stage.Obj.Hom.len_map_of_injective e.injective W).symm.trans
      (congrArg len (e.hom.map_comap_of_surjective e.surjective _))
  rw [stable.len_pull (T.tail_anti hd),add_sub_cancel_left,
    mul_div_cancel₀ _ M.pos.ne',len_eq]
  simpa using P.st_len h 0 d U
lemma Realizes.le_of_le {L K:(P.tower h).Lat}
    (hL:P.Realizes h U c L) (hK:P.Realizes h V d K) (hle:U≤V):L≤K:=by
  intro z hz
  obtain ⟨x,hx⟩:=P.near_of_mem h (hL.le hz) (max c d)
  exact (hK.mem (hx.cap (le_max_right ..))).mpr
    (hle ((hL.mem (hx.cap (le_max_left ..))).mp hz))
lemma realized (hu:Brief U) :
    ∃ L, ∀ᶠ d in atTop,P.Realizes h U d L:=by
  have ev:∀ᶠ d in atTop, ∃ L,P.Realizes h U d L:=by
    obtain ⟨c,_,hc,le⟩:=hu
    filter_upwards [eventually_ge_atTop 0,eventually_gt_atTop (sts c)] with d hd g
    have hcd:¬ (AlmostLE 2 (G.ofReal d) c):=((has_sts hc).lt (HasSt.of_up _)).mp g
    exact P.realization h hd ((X.rollIm_anti (AlmostLE.false_lt hcd).le).trans le)
  obtain ⟨_,L,r⟩:=ev.exists
  refine ⟨L, ?_⟩
  filter_upwards [ev] with d e
  obtain ⟨K,s⟩:=e
  rwa [le_antisymm (Realizes.le_of_le P h r s le_rfl) (Realizes.le_of_le P h s r le_rfl)]
open Classical in
def lat (U:X.Sub):(P.tower h).Lat :=
  if hu:Brief U then (P.realized h hu).choose else 0
lemma spec (hu:Brief U) :
    ∀ᶠ d in atTop,P.Realizes h U d (P.lat h U):=by
  rw [lat,dite_eq_left hu]
  exact (P.realized h hu).choose_spec
lemma lat_top:P.lat h ⊤ = (P.tower h).tail 0:=by
  obtain ⟨d,r⟩:=(P.spec h brief_top).exists
  refine le_antisymm r.le (fun _ hz => ?_)
  obtain ⟨_,hx⟩:=P.near_of_mem h hz d
  exact (r.mem hx).mpr HX.Obj.Sub.mem_top
lemma lat_inf (hu:Brief U) (hv:Brief V) :
    P.lat h (U⊓V)=P.lat h U⊓P.lat h V:=by
  obtain ⟨d,r,s,t⟩ :=
    ((P.spec h hu).and ((P.spec h hv).and (P.spec h (hu.inf hv)))).exists
  refine le_antisymm (le_inf
    (Realizes.le_of_le P h t r inf_le_left) (Realizes.le_of_le P h t s inf_le_right)) ?_
  rintro z ⟨hz,kz⟩
  obtain ⟨_,hx⟩:=P.near_of_mem h (r.le hz) d
  exact (t.mem hx).mpr (HX.Obj.Sub.mem_inf.mpr ⟨(r.mem hx).mp hz,(s.mem hx).mp kz⟩)
lemma lat_preimage (f:(HX.Hom X Y)) {W:Y.Sub} (hw:Brief W) (z) :
    z∈P.lat h (f.preimage W)↔z∈P.lat h ⊤ ∧ P.map h k f z∈P.lat k W:=by
  obtain ⟨d,r,s⟩:=((P.spec h (hw.preimage f)).and (P.spec k hw)).exists
  rw [P.lat_top]
  by_cases hz:z∈(P.tower h).tail 0
  · obtain ⟨_,hx⟩:=P.near_of_mem h hz d
    rw [r.mem hx,s.mem (P.near_map h k f hx),and_iff_right hz,HX.Hom.mem_preimage]
  · exact iff_of_false (fun g=>hz (r.le g)) (fun g=>hz g.1)
lemma lat_image (f:(HX.Hom X Y)) (hu:Brief U) {W:Y.Sub} (hw:Brief W) :
    (P.lat k (f.image U⊔W)).sg =
      (P.lat h U).sg.map (P.map h k f).toAdd⊔(P.lat k W).sg:=by
  obtain ⟨d,r,s,t⟩:=((P.spec h hu).and ((P.spec k hw).and
    (P.spec k (hw.mono (le_sup_right (a:=f.image U)))))).exists
  apply le_antisymm
  · intro z hz
    obtain ⟨y,hy⟩:=P.near_of_mem k (t.le hz) d
    replace hz:=(t.mem hy).mp hz
    obtain ⟨y,h1,v,hv,rfl⟩:=HX.Obj.Sub.mem_sup.mp hz
    obtain ⟨x,hx,rfl⟩:=HX.Hom.mem_image.mp h1
    obtain ⟨a,ha⟩:=P.near_pin h 0 d x
    refine AddSubgroup.mem_sup.mpr
      ⟨P.map h k f a,⟨a,(r.mem ha).mpr hx,rfl⟩,_, ?_,add_sub_cancel ..⟩
    exact (s.mem (hy.sub (P.near_map h k f ha))).mpr (by simpa)
  · refine sup_le ?_ (Realizes.le_of_le P k s t le_sup_right)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨_,hx⟩:=P.near_of_mem h (r.le hz) d
    exact (t.mem (P.near_map h k f hx)).mpr
      ((show f.image U≤f.image U⊔W from le_sup_left)
        (f.mem_image_of_mem ((r.mem hx).mp hz)))
lemma lat_sup (hu:Brief U) (hv:Brief V) :
    P.lat h (U⊔V)=P.lat h U⊔P.lat h V:=by
  have hi:=P.lat_image h h (HX.Hom.id X) hu hv
  rw [P.map_id,show (HX.Hom.id X).image U=U by apply HX.Obj.Sub.ext;intro x;simp [HX.Hom.mem_image]] at hi
  change _=AddSubgroup.map (AddMonoidHom.id _) _⊔_ at hi
  rw [AddSubgroup.map_id] at hi
  exact Tower.Lat.ext fun _=>SetLike.ext_iff.mp hi _
open St in
lemma lat_roll (s:ℝ) (hu:Brief U) (hs:0 ≤ s) :
    P.lat h (U.roll (G.ofReal s))=(P.lat h U).down s:=by
  have hv:Brief (U.roll (G.ofReal s)):=hu.roll (by (exact (estimates G s).left))
  obtain ⟨d,r,t,le⟩:=((P.spec h hu).and ((P.spec h hv).and
    ((P.lat h U).down s).lower_ev)).exists
  apply le_antisymm
  · intro z hz
    obtain ⟨x,hx⟩:=P.near_of_mem h (t.le hz) d
    obtain ⟨x,h1,rfl⟩:=HX.Obj.Sub.mem_roll.mp ((t.mem hx).mp hz)
    obtain ⟨y,hy⟩:=P.near_pin h 0 d x
    simpa using ((P.lat h U).down s).add_mem (le (hx.close (hy.roll hs)))
      (Lat.roll_mem_down.mpr ((r.mem hy).mpr h1))
  · intro z hz
    obtain ⟨z,rfl⟩:=((P.tower h).roll s).surjective z
    rw [Lat.roll_mem_down] at hz
    obtain ⟨_,hx⟩:=P.near_of_mem h (r.le hz) d
    exact (t.mem (hx.roll hs)).mpr (U.roll_mem_roll _ ((r.mem hx).mp hz))
lemma measure (hm:M.unit=1) (hu:Brief U) (hv:Brief V) :
    HasSt (U.leak V) (gap (P.lat h U) (P.lat h V)):=by
  obtain ⟨d,r,t⟩:=((P.spec h hu).and (P.spec h (hu.inf hv))).exists
  have hr:=r.st.sub t.st
  rw [HX.Obj.Sub.leak,HX.Obj.Sub.leak,inf_eq_right.mpr r.sw,
    inf_eq_right.mpr t.sw,hm,one_mul,one_mul,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hr
  rw [gap, ← P.lat_inf h hu hv]
  exact hr
include P in
lemma has_heat (hm:M.unit=1) :
    Nonempty (Heat H B (fun _ U V=>U.leak V) M):=by
  exact ⟨{
    loc _ h:=P.tower h
    lat:=P.lat
    map:=P.map
    map_id:=P.map_id
    map_add:=P.map_add
    map_comp:=P.map_comp
    inf h:=P.lat_inf h
    sup h:=P.lat_sup h
    roll h:=P.lat_roll h
    preimage h k f:=P.lat_preimage h k f
    image h k f _ _ hu hv:=P.lat_image h k f hu hv
    measure h:=P.measure h hm
  }⟩
end OAI.NumberTheory.RFS.RC.Heating.Vessel
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
namespace Input
variable (D)
set_option maxRecDepth 16384 in
def switch (a:ℝ) (w:D.Ω):=ρ p*D.X w+a*θ p*D.R w
set_option maxRecDepth 16384 in
lemma switch_bound (w):D.switch 1 w∈Set.Icc (-M p) (M p):=by
  rw [switch,one_mul]
  have:=ρ_pos p
  have:=θ_pos p
  constructor
  · linear_combination ρ p*(D.X_bound w).1+θ p*(D.R_bound w).1 +
      M p*ρ_add_θ p
  · linear_combination ρ p*(D.X_bound w).2+θ p*(D.R_bound w).2 +
      M p*ρ_add_θ p
end Input
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
def E:=Read.mixture (fun i=>D.law (some i)) (fun i=>r.ν_nn (some i) ⊤)
set_option maxRecDepth 16384 in
lemma E_run (f):r.E f=𝔼 i,r.ν (some i) ⊤ * D.law (some i) f :=
  Read.mixture_run ..
set_option maxRecDepth 16384 in
lemma E_const (c):r.E (fun _=>c)=c:=by
  simp only [E_run,D.law_const, ← Finset.expect_mul,ν_avg,ν_total,one_mul]
set_option maxRecDepth 16384 in
lemma E_X:r.E D.X=0:=by simp [E_run,D.X_mean]
set_option maxRecDepth 16384 in
lemma E_R:r.E D.R=0:=by simp [E_run,D.R_mean]
set_option maxRecDepth 16384 in
lemma E_switch (a):r.E (D.switch a)=0:=by
  unfold Input.switch
  rw [Read.add,Read.mul,Read.mul,E_X,E_R]
  ring
set_option maxRecDepth 16384 in
def call (a z:ℝ):=r.E fun w=>max (D.switch a w - z) 0
set_option maxRecDepth 16384 in
lemma call_nn (a z):0≤r.call a z:=r.E.nn fun _=>le_max_right ..
set_option maxRecDepth 16384 in
lemma call_cont (a):Continuous (r.call a) :=
  r.E.continuous fun _=>(continuous_const.sub continuous_id).max continuous_const
set_option maxRecDepth 16384 in
lemma call_lip (a z t):r.call a z≤r.call a t + |z - t| := by
  rw [call,call, ← r.E_const |z - t|, ← Read.add]
  refine r.E.mono fun w=>max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
  linear_combination le_max_left (D.switch a w - t) 0+neg_le_abs (z - t)
variable (n:ℕ) {c a:ℝ}
set_option maxRecDepth 16384 in
def voices (c:ℝ) (x:r.Tan):=𝔼 i,r.P n (some i) c x
set_option maxRecDepth 16384 in
lemma voices_double (hc:0<c) (x):r.voices n (2*c) x≤r.voices n c x :=
  avg_le fun i=>r.P_double n i hc x
set_option maxRecDepth 16384 in
@[simp] lemma voices_bot (c):r.voices n c ⊥ = 0:=by simp [voices]
set_option maxRecDepth 16384 in
def H (c a:ℝ) (x:r.Tan) :=
  r.h x/c - a*θ p*r.P n none (a*c) x - ρ p*r.voices n c x
set_option maxRecDepth 16384 in
def Q (c a z:ℝ) (x:r.Tan) :=
  r.H n c a x+z*r.ν none x+r.call a z
set_option maxRecDepth 16384 in
lemma H_one (c x) :
    r.H n c 1 x =
      r.h x/c - θ p*r.P n none c x - ρ p*(𝔼 i,r.P n (some i) c x):=by
  rw [H,one_mul,one_mul,voices]
set_option maxRecDepth 16384 in
lemma H_sub (hc:0<c) (ha:0<a):Submod (r.H n c a):=by
  have h:=r.shock_sub n hc ((D.probe_cap none).dil a) (fun i=>D.probe_cap (some i))
  simp only [r.resp_dil n none hc ha (D.probe_cap _), ← mul_assoc,mul_comm (θ p) a] at h
  exact h
set_option maxRecDepth 16384 in
lemma Q_sub (hc:0<c) (ha:0<a) (z):Submod (r.Q n c a z):=by
  intro x y
  unfold Q
  linear_combination r.H_sub n hc ha x y+z*(r.ν none).add x y
set_option maxRecDepth 16384 in
lemma Q_bot (c a z):r.Q n c a z ⊥ = r.call a z:=by simp [Q,H]
set_option maxRecDepth 16384 in
lemma Q_top (hc:0<c) (ha:0<a) (z) :
    r.Q n c a z ⊤ = z+r.call a z:=by
  simp [Q,H,P_top _ _ _ (mul_pos ha hc),voices,P_top _ _ _ hc]
set_option maxRecDepth 16384 in
lemma Q_high (c) {z} (hz:M p≤z):r.Q n c 1 z ⊥ = 0:=by
  rw [Q_bot,call]
  exact (r.E.congr (g:=fun _=>0) fun w =>
    max_eq_right (sub_nonpos.mpr ((D.switch_bound w).2.trans hz))).trans r.E.zero
set_option maxRecDepth 16384 in
lemma Q_low (hc:0<c) {z} (hz:z ≤ -M p):r.Q n c 1 z ⊤ = 0:=by
  have e:r.call 1 z=r.E (fun w=>D.switch 1 w - z) :=
    r.E.congr fun w=>max_eq_left (sub_nonneg.mpr (hz.trans (D.switch_bound w).1))
  rw [r.Q_top n hc one_pos,e,Read.sub,E_switch,E_const]
  ring
set_option maxRecDepth 16384 in
lemma Q_cont (c a x):Continuous fun z=>r.Q n c a z x :=
  (continuous_const.add (continuous_id.mul continuous_const)).add (r.call_cont _)
set_option maxRecDepth 16384 in
lemma ν_root_le (x):r.ν none x≤1:=((r.ν none).mono le_top).trans_eq r.ν_total
set_option maxRecDepth 16384 in
lemma Q_lip (c a z t x) :
    r.Q n c a z x≤r.Q n c a t x+2 * |z - t| := by
  unfold Q
  have h:=mul_le_mul (le_abs_self (z - t)) (r.ν_root_le x) (r.ν_nn none x) (abs_nonneg _)
  linear_combination h+r.call_lip a z t
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace Stock
variable {d:ℕ} (S:Stock d)
lemma weight_univ:S.weight Set.univ = ∑ᶠ x,(S.place x).payload:=by
  simp [weight]
@[simp] theorem weight_empty:S.weight ∅ = 0:=by simp [weight]
lemma weight_sum (X:Set S.slot):S.weight X = ∑ᶠ x:X,(S.place x).payload:=by
  rw [finsum_set_coe_eq_finsum_mem (f:=fun x=>(S.place x).payload)]
  exact finsum_congr fun x=>(finsum_eq_indicator_apply _ _ x).symm
lemma weight_const {X:Set S.slot} {c:ℝ} (h:∀ x∈X,(S.place x).payload=c) :
    S.weight X=Nat.card X*c:=by
  rw [weight_sum,←FinSum.const]
  exact finsum_congr fun x=>h _ x.2
end Stock
namespace Fits
variable {e:Env} {S:Stock e.d} (hf:Fits e S) (v:e.Valid)
include hf v
lemma payload_pos (x):0<(S.place x).payload:=(hf.cells _).payload_pos v
lemma indicator_nonneg (X:Set S.slot) (x) :
    0≤X.indicator (fun x=>(S.place x).payload) x:=by
  by_cases hx:x∈X
  · rw [Set.indicator_of_mem hx]
    exact (hf.payload_pos v x).le
  rw [Set.indicator_of_notMem hx]
lemma weight_nonneg (X:Set S.slot):0≤S.weight X :=
  FinSum.nonneg (hf.indicator_nonneg v X)
lemma weight_pos {X:Set S.slot} (h:X.Nonempty):0<S.weight X:=by
  obtain ⟨x,hx⟩:=h
  have hh:=FinSum.single_le (hf.indicator_nonneg v X) x
  rw [Set.indicator_of_mem hx] at hh
  exact (hf.payload_pos v x).trans_le hh
lemma full_pos:0<S.weight Set.univ:=hf.weight_pos v ⟨hf.inhabited.some,Set.mem_univ _⟩
lemma weight_mono:Monotone S.weight:=by
  intro X Y h
  apply FinSum.le
  intro x
  by_cases hx:x∈X
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h hx)]
  rw [Set.indicator_of_notMem hx]
  exact hf.indicator_nonneg v _ _
lemma weight_cover {ι:Type*} [Finite ι] {X:Set S.slot} {Y:ι→Set S.slot}
    (h:∀ x∈X, ∃ i,x∈Y i):S.weight X ≤ ∑ᶠ i,S.weight (Y i):=by
  unfold Stock.weight
  rw [FinSum.comm]
  apply FinSum.le
  intro x
  by_cases hx:x∈X
  · obtain ⟨i,hi⟩:=h x hx
    have hi':=FinSum.single_le (fun j=>hf.indicator_nonneg v (Y j) x) i
    rw [Set.indicator_of_mem hi] at hi'
    rw [Set.indicator_of_mem hx]
    exact hi'
  rw [Set.indicator_of_notMem hx]
  exact FinSum.nonneg fun j=>hf.indicator_nonneg v _ _
end Fits
end OAI.NumberTheory.EllipticRank.Housing
end
