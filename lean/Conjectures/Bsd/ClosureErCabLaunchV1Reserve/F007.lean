import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F006
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB117
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
private def mapH (s : Hy A) (f : A → B) : Hy B :=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j : ShelfModel.Stage} {s : Hy A} {a : ShelfModel.Sample → A}
    (h : Rep j s a) (f : A → B) : Rep j (mapH s f) (fun i => f (a i)) := by
  apply rep_hy.mpr
  rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mapH_comp (s : Hy A) (f : A → B) (g : B → C) :
    mapH (mapH s f) g = mapH s (fun i => g (f i)) := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs : Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i => g (f i))).symm)
private theorem mapH_id (s : Hy A) : mapH s id = s := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs : Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s : Hy A) (b : B) : mapH s (fun _ => b) = std b := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _ => b)).trans (rep_std j b).symm)
private theorem pairH_exists (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) : ∃ z : Hy (Sigma F),mapH z Sigma.fst = s ∧
      ∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → Sigma F),
        Rep j z a ∧ Rep j x (fun i => (a i).2) := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have h₀ : Rep j s a := rep_hy.mpr h.symm
  have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
  obtain ⟨r,y,hy⟩ := h₁.exists_rep x
  let p : ShelfModel.Sample → Sigma F := fun i => ⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
private def pairH (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) : Hy (Sigma F) :=
  (pairH_exists s F x e).choose
private theorem mapH_pair (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) (g : A → C) :
    mapH (pairH s F x e) (fun p => g p.1) = mapH s g := by
  rw [← mapH_comp _ Sigma.fst g]
  exact congrArg (fun q => mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s : Hy A) (F : A → Type v) (f : ∀ a,F a)
    {I : Obj.{v}} (e : I = mapH s F) : I := by
  have h : ∃ x : I,∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → A),
      Rep j s a ∧ Rep j x (fun i => f (a i)) := by
    obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
    have h₀ : Rep j s a := rep_hy.mpr h.symm
    have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
    obtain ⟨x,hx⟩ := h₁.exists_represented (fun i => f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
private def zipH (x : Hy A) (y : Hy B) : Hy (A × B) :=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x : Hy A) (y : Hy B) (f : A → C) :
    mapH (zipH x y) (fun p => f p.1) = mapH x f := by
  obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mapH zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private def valH (s : Hy A) (f : A → GermKit.D.{v}) {I : Obj.{v}}
    (e : I = mapH s (fun i => (f i).type)) : I :=
  readH s (fun i => (f i).type) (fun i => (f i).val) e
private def tyH (s : Hy A) (F : A → Type v) : Obj.{v} := mapH s F
end
end WdB117
open WdB117

open OAI.NumberTheory.RankCircuits.NSA
private abbrev J117:=ShelfModel.Stage
private lemma pM117.{u,v}{j:J117}{Γ:Type u}{A:Γ→Type v}{I:Obj.{v}}
 {e:Transfer.Prog.Env Γ}{x:I}{s:ShelfModel.Sample→Γ}{y:∀ i,A (s i)}
 (t:Transfer.Prog.Models j e s)(h:Rep j x y):
 Transfer.Prog.Models j (Transfer.Prog.push Γ A I e x) (fun i=>⟨s i,y i⟩):=
 Transfer.Prog.models_push _ _ _ _ _ _ _ t h
namespace WdB117
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u}{B:Type v}{C:Type w}
private lemma rHr {s:Hy A}(F:A→Type v)(f:∀ a,F a)
  {I:Obj.{v}}(e:I=mapH s F)
  {j:J117}{a:ShelfModel.Sample→A}(h:Rep j s a):
  Rep j (readH s F f e) (fun i=>f (a i)):=by
 have d:∃k,∃b:ShelfModel.Sample→A,Rep k s b∧
   Rep k (readH s F f e) (fun i=>f (b i)):=by
  have hex:∃x:I,∃k,∃b:ShelfModel.Sample→A,Rep k s b∧
    Rep k x (fun i=>f (b i)):=by
   have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h F
   obtain ⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
   exact ⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain ⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b)=
  GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw [← rep_hy.mp hb, ← rep_hy.mp h]
open Filter ShelfModel
private lemma some_inj {q r:GermKit.G A}
  (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
 obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw [← ex, ← ey] at h ⊢
 have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)
private lemma pHr {s:Hy A}(F:A→Type v){I:Obj.{v}}{x:I}
  (e:I=mapH s F){j:Stage}{a:Sample→A}
  {b:∀ i,F (a i)}(hs:Rep j s a)(hx:Rep j x b):
  Rep j (pairH s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain ⟨he,k,c,hc,hx'⟩:=(pairH_exists s F x e).choose_spec
 have hs' :Rep k s (fun i=>(c i).1):=he ▸ mapH_rep hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact some_inj (hk.symm.trans hj)

private lemma pfU {s:Hy A}{F:A→Type v}{I:Obj.{v}}{x:I}
 {e:I=mapH s F}{j:Stage}{a:Sample→Sigma F}
 (h:Rep j (pairH s F x e) a):Rep j s (fun i=>(a i).1):=
 (pairH_exists s F x e).choose_spec.1 ▸ mapH_rep h Sigma.fst
private lemma psU {s:Hy A}{F:A→Type v}{I:Obj.{v}}{x:I}
  {e:I=mapH s F}{j:J117}{a:Sample→Sigma F}
  (h:Rep j (pairH s F x e) a):Rep j x (fun i=>(a i).2):=by
 obtain ⟨_,k,c,hc,hx⟩:=(pairH_exists s F x e).choose_spec
 refine hx.trans ?_
 change GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g k c)=
  GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g j a)
 rw [← rep_hy.mp hc,← rep_hy.mp h]
 rfl

private lemma zfU {s:Hy A}{t:Hy B}{j:Stage}{a:Sample→A×B}
 (h:Rep j (zipH s t) a):Rep j s (fun i=>(a i).1):=
 ((mapH_fst s t id).trans (mapH_id s)) ▸ mapH_rep h Prod.fst
private lemma zsU {s:Hy A}{t:Hy B}{j:Stage}{a:Sample→A×B}
 (h:Rep j (zipH s t) a):Rep j t (fun i=>(a i).2):=by
 have q:mapH (zipH s t) Prod.snd=t:=by
  obtain ⟨k,b,c,hb,hc⟩:=GermKit.pair_surj (germEquiv _ s) (germEquiv _ t)
  apply (germEquiv _).injective
  unfold mapH zipH
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,←hb,←hc]
  rfl
 exact q ▸ mapH_rep h Prod.snd
private lemma eqU {s:Hy A}{F:A→Type v}{I:Obj.{v}}
 (h:∀{j:Stage} {a:Sample→A}, Rep j s a→Rep j I (fun i=>F (a i))):I=mapH s F:=by
 obtain ⟨j,a,hs⟩:=exists_rep_hy s
 exact payload_inj ((h hs).trans (mapH_rep hs F).symm)
end
end WdB117
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma aR117.{u,v}{A:Type u}{s:Hy A}(F:A→Type v)
  {I:NSA.Obj.{v}}{x:I}{j:J117}{a:Sample→A}{b:∀ i,F (a i)}
  (h:Rep j s a)(k:Rep j x b):
  Rep j (pairH s F x (payload_inj (k.type.trans (mapH_rep h F).symm)))
   (fun i=>(⟨a i,b i⟩:Sigma F)):=
 pHr _ _ h k
private lemma rBy117.{u,v}{A:Type u}{s:Hy A}{j:J117}
  {a:Sample→A}(h:Rep j s a)(F:A→Type v)(f:∀ a,F a)
  {I:NSA.Obj.{v}}(k:Rep j I (fun i=>F (a i))):
  Rep j (readH s F f (payload_inj (k.trans (mapH_rep h F).symm))) (fun i=>f (a i)):=
 rHr F f _ h
private lemma dT117.{u,v}{J:J117}{Γ:Type u}{A:Γ→Type v}{f:∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ}{T:Sample→Type v}{y:∀ i,T i}
  (t:Models J e s)(eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private lemma tTL117.{u,v}{J:J117}{Γ:Type u}{A:Γ→Type v}{e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ}{T:Sample→Type v}
  (t:Models J e s)(eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
private lemma wiT (W:Wire):W.G=mapH W (fun w=>w.G):=rfl
private lemma suT (z:Run):z.feed.shapes=mapH z.p (fun P=>P.Shape):=by
 obtain ⟨j,a,hp⟩:=exists_rep_hy z.p
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun P=>P.frame)
 have he:Rep j z.feed.shapes (fun i=>(a i).Shape):=by
   apply tTL117
   · solve_by_elim only [models_push,models_empty,hf]
   · rfl
 exact payload_inj (he.trans (mapH_rep hp (fun P=>P.Shape)).symm)
set_option maxHeartbeats 1300000 in
private lemma poT {z:Run}{j:J117}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}(hp:Rep j z.p a)(hr:Rep j R.val u):
   Rep j (z.Pool R) (fun i=>(a i).Ore (u i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun P=>P.frame)
 apply tTL117
 · solve_by_elim (maxDepth:=15) only [models_push,models_empty,hf,hr]
 · rfl
private noncomputable abbrev seatT117 (z:Run):=pairH z.p (fun P=>P.Shape) z.String.val (suT z)
private noncomputable abbrev ptT (z:Run):=pairH (seatT117 z) (fun q=>q.1.Panel q.2)
 (I:=mapH (seatT117 z) (fun q=>q.1.Panel q.2)) z.panel rfl
private lemma paT (z:Run):mapH (ptT z) (fun q=>q.1.1)=z.p:=by
 refine (mapH_pair (seatT117 z) (fun q=>q.1.Panel q.2)
  (I:=mapH (seatT117 z) (fun q=>q.1.Panel q.2)) z.panel rfl (fun q=>q.1)).trans ?_
 exact (mapH_pair z.p (fun P=>P.Shape) z.String.val (suT z) id).trans (mapH_id z.p)
private lemma viT {z:Run}{j:J117}{a:Sample→Production}
   {R S:z.feed.sig.Wire}{u v:∀ i,(a i).Shape}(hp:Rep j z.p a)
   (hr:Rep j R.val u)(hs:Rep j S.val v):
   Rep j (z.feed.Map R S) (fun i=>(u i).Hom (v i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun P=>P.frame)
 apply tTL117
 · exact pM117 (models_push _ _ _ _ _ _ _
     (pM117 models_empty hf) hr) hs
 · rfl
universe uT vT
private lemma bkT {A:Type uT}(s:Hy A)(F:A→Type vT)
  {I:NSA.Obj.{vT}}(x:I)(e:I=mapH s F):
  mapH (pairH s F x e) Sigma.fst=s:=
 (pairH_exists s F x e).choose_spec.1
private lemma snT {A:Type uT}{s:Hy A}(F:A→Type vT){I:NSA.Obj.{vT}}{x:I}
  (e:I=mapH s F){j:J117}{a:Sample→Sigma F}
  (h:Rep j (pairH s F x e) a):Rep j x (fun i=>(a i).2):=by
 obtain ⟨_,k,c,hc,hx⟩:=(pairH_exists s F x e).choose_spec
 refine hx.trans ?_
 change GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g k c)=
  GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g j a)
 rw [← rep_hy.mp hc,← rep_hy.mp h]
 rfl
private abbrev BdR:=Σ w:(Σ P:Production,P.Shape),w.1.Panel w.2
private lemma dfT.{u,v}{J:J117}{Γ:Type u}{A:Γ→Type v}{f:∀ t,A t}
  {e:Prog.Env Γ}{I:NSA.Obj.{v}}{s:Sample→Γ}{T:Sample→Type v}{y:∀ i,T i}
  (t:Models J e s)(ti:Rep J I (fun i=>A (s i)))
  (eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (Prog.read Γ A f e I (Prog.fits _ _ _ _ _ _ t ti)) y:=
 (rep_read _ _ _ _ _ _ _ t).trans eq
private lemma vce117 {z:Run}{j:J117}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}(hp:Rep j z.p a)(hu:Rep j R.val u):
   Rep j (z.feed.Voices R) (fun i=>FQ.Voice (u i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun P=>P.frame)
 apply tTL117
 · exact pM117 (pM117 models_empty hf) hu
 · rfl

end
end EllipticRank.Casting
end
end OAI.NumberTheory
-- OAI.NumberTheory.EllipticRank.Ambient.Marina.Humming
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Production
variable (P : Production) {R : P.Shape}
abbrev delta (R : P.Shape) : (R.prod R).Hom R :=
  LinearMap.fst .. - LinearMap.snd ..
def diffSong (r : FQ.Voice R) (a : (R.prod R).Label) :=
  r.code (fun i => (a i).1) - r.code (fun i => (a i).2)
def Audible (x : P.Ore R) (r : FQ.Voice R) :=
  ∀ a b,P.hear (x.prod x) (P.delta R) a = P.hear (x.prod x) (P.delta R) b →
    P.diffSong r (P.call (x.prod x) a) = P.diffSong r (P.call (x.prod x) b)
lemma sing_le [DeskTheory.Laws P.theater.P] {x} {r : FQ.Voice R} (h : P.Plain (x.prod x))
    (a : P.Audible x r) {w} (hw : P.frame.Good w) :
    P.frame.joint x r w ≤ P.heardEnt (x.prod x) (P.delta R) := by
  have e : P.frame.joint x r w =
      P.reader.fresh ⟨(x.prod x).ctx,none,0,.exact 1 (P.diffSong r)⟩ w :=
    ((P.reader.blanket w).reindex ((x.prodView x).map P.frame.C.offer)
      none 0 (.exact 1 (fun u => r.code u.1 - r.code u.2))).symm
  rw [e,P.cold h hw]
  exact div_le_div_of_nonneg_right ((P.floor _).ent_mono a) (P.stage.E_pos _).le
end Production
namespace Run
variable (z : Run)
abbrev Horn := z.feed.Voices
variable {R : z.feed.sig.Wire}
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma sh117 {z:Run}{j:J117}{a:Sample→Production}(h:Rep j z.p a):
 Rep j z.feed.shapes (fun i=>(a i).Shape):= (suT z) ▸ mapH_rep h (fun P=>P.Shape)
end

def Audible (x : z.Pool R) (r : z.Horn R) := (Truth (mapH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (R.val) (suT z)) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU h) (psU h)))) (fun ρ => ρ.1.1.Ore ρ.1.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU h)) (psU (pfU h))))) (fun ρ => ρ.1.1.1.Audible ρ.2 ρ.1.2)))
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}
 {R S T:z.feed.sig.Wire}{u v w:∀ i,(a i).Shape}
 {r:z.Horn R}{s:z.Horn S}{b:∀ i,Voice (u i)}{d:∀ i,Voice (v i)}
 {t:z.feed.Cmd r}{k:z.feed.Cmd s}{l:z.feed.Cmd r}
 {A L:∀ i,(a i).frame.Cmd (b i)}{K:∀ i,(a i).frame.Cmd (d i)}
 (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j S.val v)(hb:Rep j r b)(hd:Rep j s d)
 (ht:Rep j t A)(hk:Rep j k K)(hl:Rep j l L)
include hp hu
private lemma id117 :
 Rep j (@Knobs.id z.feed.knobs R) (fun i=>(LinearMap.id:(u i).Hom (u i))):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 models_empty f₀) hu)
 · rfl
include hv
private lemma pair117 :
 Rep j (@Knobs.prod z.feed.knobs R S).val (fun i=>(u i).prod (v i)):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 models_empty f₀) hu) hv)
 · rfl
private lemma fst117 :
 Rep j (@Knobs.fst z.feed.knobs R S) (fun i=>LinearMap.fst (Gems.Grid.𝕜 (a i).frame.g) (u i).Sig (v i).Sig):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 models_empty f₀) hu) hv)
 · rfl
private lemma snd117 :
 Rep j (@Knobs.snd z.feed.knobs R S) (fun i=>LinearMap.snd (Gems.Grid.𝕜 (a i).frame.g) (u i).Sig (v i).Sig):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 models_empty f₀) hu) hv)
 · rfl
private lemma comp117 {f:z.Via R S}{g:z.Via S T}
 {F:∀i,(u i).Hom (v i)}{G:∀i,(v i).Hom (w i)}
 (hw:Rep j T.val w)(hg:Rep j g G)(hf:Rep j f F):
 Rep j (g.comp f) (fun i=>(G i).comp (F i)):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 (pM117 (pM117 (pM117 models_empty f₀) hu) hv) hw) hg) hf)
 · rfl
end
private def plain117 {z:Run} {R:z.feed.sig.Wire} (x:z.Pool R):Prop:=
 (Truth (mapH (pairH (pairH (z.p) (fun P => P.Shape) (R.val) (suT z)) (fun ρ => ρ.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU h) (psU h)))) (fun ρ => ρ.1.1.Plain ρ.2)))
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}{R S:z.feed.sig.Wire}
 {u v:∀i,(a i).Shape}{x:z.Pool R}{y:∀i,(a i).Ore (u i)}
 {r:z.Horn R}{b:∀i,Voice (u i)}{w:Oracle.Worlds}{W:Sample→Oracle.World}
 (P:Rep j z.p a)(U:Rep j R.val u)(Y:Rep j x y)(B:Rep j r b)(L:Rep j w W)
include P
private lemma good117 (l:Rep j w W):Tr j (z.feed.Good w) (fun i=>(a i).frame.Good (W i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P Production.frame
 exact tr_readProp _ _ _ _ (pM117 (pM117 models_empty k) l)
include U
private lemma diff117:
 Rep j ((@Knobs.fst z.feed.knobs R R)-(@Knobs.snd z.feed.knobs R R)) (fun i=>(a i).delta (u i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P Production.frame
 apply dT117
 · exact pM117 (pM117 (pM117 (pM117 (pM117 models_empty k) (pair117 P U U)) U) (fst117 P U U)) (snd117 P U U)
 · rfl
include Y
private lemma oreprod117:
 Rep j (z.combine x x) (fun i=>(y i).prod (y i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P Production.frame
 apply dT117
 · exact pM117 (pM117 (pM117 (pM117 (pM117 models_empty k) U) U) Y) Y
 · rfl
private lemma pl117:Tr j (plain117 x) (fun i=>(a i).Plain (y i)):=by
 have h:=aR117 (fun t:Production=>t.Shape) P U
 have k:=aR117 (fun t=>t.1.Ore t.2) h Y
 exact rep_truth (mapH_rep k (fun t=>t.1.1.Plain t.2))
private lemma hr117 {f:z.Via R S}{G:∀i,(u i).Hom (v i)}(V:Rep j S.val v)(F:Rep j f G):
 Rep j (z.heard x f) (fun i=>(a i).heardEnt (y i) (G i)):=by
 have h:=aR117 (fun t:Production=>t.Shape) P U
 have k:=aR117 (fun t=>t.1.Ore t.2) h Y
 have l:=aR117 (fun t=>t.1.1.Shape) k V
 have m:=aR117 (fun t=>t.1.1.2.Hom t.2) l F
 exact mapH_rep m (fun t=>t.1.1.1.1.heardEnt t.1.1.2 t.2)
include B
private lemma aud117:Tr j (z.Audible x r) (fun i=>(a i).Audible (y i) (b i)):=by
 have h:=aR117 (fun t:Production=>t.Shape) P U
 have l:=aR117 (fun t=>Voice t.2) h B
 have m:=aR117 (fun t=>t.1.1.Ore t.1.2) l Y
 exact rep_truth (mapH_rep m (fun t=>t.1.1.1.Audible t.2 t.1.2))
include L
private lemma joint117:Rep j (z.feed.joint x r w) (fun i=>(a i).frame.joint (y i) (b i) (W i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P Production.frame
 have e:Rep j (z.feed.joint x r) (fun i=>(a i).frame.joint (y i) (b i)):=by
  apply dT117
  · exact pM117 (pM117 (pM117 (pM117 models_empty k) U) Y) B
  · rfl
 exact rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) e L

end
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NSA.Pin21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma sing117 [z.toPlayhouse.OffBook] {x:z.Pool R}{r:z.Horn R}
 (a:z.Audible x r)(b:plain117 (z.combine x x)){w:Oracle.Worlds}(hw:z.feed.Good w):
 z.feed.joint x r w ≤ z.heard (z.combine x x) ((@Knobs.fst z.feed.knobs R R)-(@Knobs.snd z.feed.knobs R R)):=by
 obtain ⟨j,pr,ws,P,L⟩:=pair_rep_hy z.p w
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (U.reidx rr1)).exists_rep x
 have P:=(((P.reidx rr0).reidx rr1).reidx rr2)
 have B:=(B.reidx rr2)
 have U:=((U.reidx rr1).reidx rr2)
 have L:=(((L.reidx rr0).reidx rr1).reidx rr2)
 have v:=pair117 P U U
 have d:=diff117 P U
 have g:=oreprod117 P U Y
 apply (ple (joint117 P U Y B L) (hr117 P v g U d)).mpr
 filter_upwards [(good117 P L).mp hw,(aud117 P U Y B).mp a,
   (pl117 P v g).mp b,(rep_truth (mapH_rep P (fun t=>Score t.theater.P t.K0))).mp z.score] with i l m n k
 letI:=k.laws
 exact Production.sing_le _ n m l
set_option synthInstance.maxSize 2048 in
lemma clear [z.toPlayhouse.OffBook] {x : z.Pool R} {r}
    (h : z.Feed x) (a : z.Audible x r) :
    z.feed.Clear x r := by
  let g := h.combine h
  let f : z.Via (Knobs.prod R R) R := Knobs.fst .. - Knobs.snd ..
  have low : ((z.rc (z.combine x x)).image f).dim ≤ (z.rc x).dim := by
    apply Zone.dim_mono
    rw [z.rc_combine h h]
    refine Zone.image_le_iff.mpr fun y hy => ?_
    rw [Zone.mem_prod] at hy
    unfold f;rw [HX.act_sub_map]
    exact Zone.sub_mem _ hy.1 hy.2
  refine z.feed.clear_of h.fine fun w hw => ?_
  have e:=z.sing117 a g.plain hw
  exact AlmostLE.trans (AlmostLE.of_le e) (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (z.size_image g f)))
    (AlmostLE.trans (Scale.R.le_iff.mp low) (AlmostEq.le (AlmostEq.symm (z.press.dim_ingot h.fine)))))
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Marina.Mayday
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable (z : Run) {R S : z.feed.sig.Wire}
abbrev Both := z.feed.prodVoice (a := R) (b := S)
abbrev Call := z.feed.Cmd (a := R)
abbrev Valid := @FQ.Input.Valid z.feed R
abbrev Clear := @FQ.Input.Clear z.feed R
structure Cued (x : z.Pool R) (r : z.Horn R) : Prop extends z.Feed x where
  listen : z.feed.Clear x r
variable {r : z.Horn R}
abbrev flood (p : HPrime) (x : z.Pool R) := z.base.red₂ p (z.rc x)
abbrev mute (p : HPrime) (x : z.Pool R) (t : z.Call r) : z.H.Zone R :=
  z.press.mute (z.label z.v p) x t
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma call117 {z:Run}{j:J117}{P:Sample→Production}
   {R:z.feed.sig.Wire}{X:∀ i,(P i).Shape}{r:z.Horn R}{B:∀ i,Voice (X i)}
   (h:Rep j z.p P)(x:Rep j R.val X)(b:Rep j r B):
   Rep j (z.Call r) (fun i=>(P i).frame.Cmd (B i)):=by
 have f:Rep j z.feed.f (fun i=>(P i).frame):=mapH_rep h (fun t=>t.frame)
 apply tTL117
 · exact pM117 (pM117 (pM117 models_empty f) x) b
 · rfl
end

def meter (p : HPrime) (x : z.Pool R) (t : z.Call r) : (fixed Real) :=
  (mapH (pairH (zipH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (R.val) (suT z)) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU h) (psU h)))) (fun ρ => ρ.1.1.Ore ρ.1.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU h)) (psU (pfU h))))) (p)) (fun ρ => ρ.1.1.1.1.frame.Cmd ρ.1.1.2) (t) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (zfU h)))) (psU (pfU (pfU (zfU h)))) (psU (pfU (zfU h)))))) (fun ρ => ρ.1.1.1.1.1.fee ρ.1.1.2 ρ.1.2 ρ.2))
set_option synthInstance.maxSize 2048 in
def Bonus (p : HPrime) (x : z.Pool R) (t u : z.Call r) : Prop :=
  (Truth (mapH (pairH (pairH (zipH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (R.val) (suT z)) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU h) (psU h)))) (fun ρ => ρ.1.1.Ore ρ.1.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU h)) (psU (pfU h))))) (p)) (fun ρ => ρ.1.1.1.1.frame.Cmd ρ.1.1.2) (t) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (zfU h)))) (psU (pfU (pfU (zfU h)))) (psU (pfU (zfU h)))))) (fun ρ => ρ.1.1.1.1.1.frame.Cmd ρ.1.1.1.2) (u) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (zfU (pfU h))))) (psU (pfU (pfU (zfU (pfU h))))) (psU (pfU (zfU (pfU h))))))) (fun ρ => ρ.1.1.1.1.1.1.Bonus ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)))
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}
 {R S T:z.feed.sig.Wire}{u v w:∀ i,(a i).Shape}
 {r:z.Horn R}{s:z.Horn S}{b:∀ i,Voice (u i)}{d:∀ i,Voice (v i)}
 {t:z.Call r}{k:z.Call s}{l:z.Call r}
 {A L:∀ i,(a i).frame.Cmd (b i)}{K:∀ i,(a i).frame.Cmd (d i)}
 (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j S.val v)(hb:Rep j r b)(hd:Rep j s d)
 (ht:Rep j t A)(hk:Rep j k K)(hl:Rep j l L)
include hp hu
include hb
private lemma zero117 :
 Rep j (0:z.Call r) (fun i=>(0:(a i).frame.Cmd (b i))):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 models_empty f₀) hu) hb)
 · rfl
include ht hl
private lemma add117 :
 Rep j (t+l) (fun i=>A i+L i):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 (pM117 (pM117 models_empty f₀) hu) hb) ht) hl)
 · rfl

end
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NSA.Pin21
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}
 {r:z.Horn R}{b:∀ i,Voice (u i)}{p:HPrime}
 {x:z.Pool R}{y:∀ i,(a i).Ore (u i)}
 (P:Rep j z.p a)(Q:Rep j p q)(U:Rep j R.val u)(B:Rep j r b)(Y:Rep j x y)
include P Q U B Y
private lemma mtr117 {t:z.Call r}{T:∀ i,(a i).frame.Cmd (b i)}(h:Rep j t T):
 Rep j (z.meter p x t) (fun i=>(a i).fee (y i) (q i) (T i)):=by
 have a:=aR117 (fun t:Production=>t.Shape) P U
 have g:=aR117 (fun t=>Voice t.2) a B
 have o:=aR117 (fun t=>t.1.1.Ore t.1.2) g Y
 have u:=aR117 (fun t=>t.1.1.1.1.frame.Cmd t.1.1.2) (Lift.rep_map₂ Prod.mk o Q) h
 exact mapH_rep u (fun t=>t.1.1.1.1.1.fee t.1.1.2 t.1.2 t.2)
private lemma bonus121 {t l:z.Call r}{T L:∀ i,(a i).frame.Cmd (b i)}
 (h:Rep j t T)(k:Rep j l L):
 Tr j (z.Bonus p x t l) (fun i=>(a i).Bonus (y i) (q i) (T i) (L i)):=by
 have a:=aR117 (fun t:Production=>t.Shape) P U
 have g:=aR117 (fun t=>Voice t.2) a B
 have o:=aR117 (fun t=>t.1.1.Ore t.1.2) g Y
 have u:=aR117 (fun t=>t.1.1.1.1.frame.Cmd t.1.1.2) (Lift.rep_map₂ Prod.mk o Q) h
 have v:=aR117 (fun t=>t.1.1.1.1.1.frame.Cmd t.1.1.1.2) u k
 have r:=rep_truth (mapH_rep v (fun t=>t.1.1.1.1.1.1.Bonus t.1.1.1.2 t.1.1.2 t.1.2 t.2))
 exact r

end
variable {x : z.Pool R} {t u : z.Call r}
lemma mute_le (p) (h : z.Cued x r) (ht : z.Valid t) :
    z.mute p x t ≤ z.flood p x :=
  z.press.mute_le _ h.listen ht
lemma mute_add (p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u) :
    z.mute p x (t+u) = z.mute p x t ⊓ z.mute p x u :=
  z.press.mute_add _ h.listen ht hu
lemma mute_tap (p) (h : z.Cued x r) (f : z.Via R S) :
    z.mute p x (z.feed.tap r f) = (z.flood p x).ker f :=
  z.press.mute_tap _ h.listen f
lemma flood_combine {y : z.Pool S} (p) (h : z.Feed x) (g : z.Feed y) :
    z.flood p (z.combine x y) = (z.flood p x).prod (z.flood p y) := by
  rw [flood,z.rc_combine h g]
  exact z.base.Q.red_prod ..
lemma Cued.combine {z : Run} {R S} {x : z.Pool R} {r} {y : z.Pool S} {s}
    (h : z.Cued x r) (g : z.Cued y s) : z.Cued (z.combine x y) (z.Both r s) :=
  ⟨h.toFeed.combine g.toFeed,z.press.clear_prod h.listen g.listen⟩
variable {p : HPrime}
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {p:HPrime}
private lemma hasR {z:Run}{j:J117}{a:Sample→Production}
  {q:Sample→Nat.Primes}(hp:Rep j z.p a)(hq:Rep j p q):
  Tr j (z.cfg.Has p) (fun i=>q i∈(a i).primes):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
  mapH_rep hp (fun P:Production=>P.toScenery)
 have ht:Rep j z.cfg.primes (fun i=>(a i).primes):=by
  change Rep j (snapshot (sceneOf z.p)).primes _
  have k:=models_push Unit (fun _=>Scenery) (fixed Scenery) Prog.empty (sceneOf z.p)
    (fun _=>()) _ models_empty hs
  exact rep_read (Σ _:Unit, Scenery) (fun _=>Finset Nat.Primes)
    (fun r=>r.2.primes) _ (HFinset hPrimes) _ _ k
 exact HFinset.rep_mem (rep_std j Nat.Primes) ht hq

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}
 {r:z.Horn R}{b:∀ i,Voice (u i)}{p:HPrime}
 {x:z.Pool R}{y:∀ i,(a i).Ore (u i)}{w:Oracle.Worlds}{W:Sample→Oracle.World}
private lemma feed117 {t:z.Call r}{T:∀ i,(a i).frame.Cmd (b i)}
 (P:Rep j z.p a)(Q:Rep j p q)(U:Rep j R.val u)(B:Rep j r b)(Y:Rep j x y)
 (h:Rep j t T)(l:Rep j w W):
 Rep j (z.feed.meter (z.label z.v p) x t w) (fun i=>(a i).frame.meter (q i) (y i) (T i) (W i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P Production.frame
 have lift (A B:NSA.Obj.{0}) (e:A=B) (v:A) (r:Rep j v q):Rep j (itransport A B e v) q:=by
   subst B
   rw [itransport_eq]
   exact r
 have g:Rep j (z.label z.v p) q:=lift _ _ (z.showing z.v).label.symm p Q
 have m:Rep j (z.feed.meter (z.label z.v p) x t) (fun i=>(a i).frame.meter (q i) (y i) (T i)):=by
   apply dT117
   · exact pM117 (pM117 (pM117 (pM117 (pM117 (pM117 models_empty k) U) g) Y) B) h
   · rfl
 exact rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) m l

end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma equal117 (hp:z.cfg.Has p) (g:plain117 x) (t:z.Call r)
 (w:Oracle.Worlds)(hw:z.feed.Good w):
 z.feed.meter (z.label z.v p) x t w=z.meter p x t:=by
 obtain ⟨j,a,q,P,Q⟩:=pair_rep_hy z.p p
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (U.reidx rr1)).exists_rep x
 obtain ⟨rr3,tT,T⟩:=(call117 (R:=R) (r:=r) (((P.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2) (B.reidx rr2)).exists_rep t
 obtain ⟨rr4,tL,L⟩:=(rep_std rr3.stage Oracle.World).exists_rep w
 have P:=(((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have Q:=(((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have B:=(((B.reidx rr2).reidx rr3).reidx rr4)
 have Y:=((Y.reidx rr3).reidx rr4)
 have U:=((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have T:=(T.reidx rr4)
 apply ((feed117 P Q U B Y T L).eq_iff (mtr117 P Q U B Y T)).mpr
 filter_upwards [(good117 P L).mp hw,(pl117 P U Y).mp g,(hasR P Q).mp hp] with i u v k
 exact Production.meter _ k v u _
lemma muted_meter (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((z.flood p x).dim - (z.mute p x t).dim).val) (z.meter p x t)) := by
  refine AlmostEq.trans (AlmostEq.symm (z.press.mute_price ((z.label_mem _ _).mp hp) h.listen ht)) ?_
  exact z.listen _ (z.feed.meter_bounded _ _ _) (z.equal117 hp h.toFeed.plain t)
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma bonus (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u)
    (a : z.Bonus p x t u) :
    z.mute p x t ≤ z.mute p x u := by
  have l : z.meter p x (t+u) ≤ z.meter p x t := by
    obtain ⟨j,pr,q,P,Q⟩:=pair_rep_hy z.p p
    obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
    obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
    obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (U.reidx rr1)).exists_rep x
    obtain ⟨rr3,tT,T⟩:=(call117 (R:=R) (r:=r) (((P.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2) (B.reidx rr2)).exists_rep t
    obtain ⟨rr4,tL,L⟩:=(call117 (R:=R) (r:=r) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((U.reidx rr1).reidx rr2).reidx rr3) ((B.reidx rr2).reidx rr3)).exists_rep u
    have P:=(((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
    have Q:=(((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
    have B:=(((B.reidx rr2).reidx rr3).reidx rr4)
    have Y:=((Y.reidx rr3).reidx rr4)
    have U:=((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4)
    have T:=(T.reidx rr4)
    have b:=(bonus121 P Q U B Y T L).mp a
    have c:=add117 P U B T L
    apply (ple (mtr117 P Q U B Y c) (mtr117 P Q U B Y T)).mpr
    exact b.mono fun _ h=>Production.bonus_le _ h
  rw [← inf_eq_left,← z.mute_add p h ht hu]
  refine Zone.eq_of_le_of_dim_ge ((z.mute_add p h ht hu).le.trans inf_le_left) ?_
  apply (sub_le_sub_iff_left (z.flood p x).dim).mp
  apply Scale.R.le_iff.mpr
  exact AlmostLE.trans (AlmostEq.le (z.muted_meter hp h (ht.add hu)))
    (AlmostLE.trans (AlmostLE.of_le l) (AlmostEq.le (AlmostEq.symm (z.muted_meter hp h ht))))
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Bridgehead
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable (z : Run)
set_option synthInstance.maxSize 2048 in
def Relay {R S : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S}
    (f : z.Via R S) (a : z.Call r) (b : z.Call s) :=
  (Truth (mapH (pairH (pairH (pairH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (R.val) (suT z)) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU h) (psU h)))) (fun ρ => ρ.1.1.Shape) (S.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => FQ.Voice ρ.2) (s) ((by apply eqU;intro j q h;exact vce117 (R:=S) (pfU (pfU (pfU h))) (psU h)))) (fun ρ => ρ.1.1.1.2.Hom ρ.1.2) (f) ((by apply eqU;intro j q h;exact viT (R:=R) (S:=S) (pfU (pfU (pfU (pfU h)))) (psU (pfU (pfU (pfU h)))) (psU (pfU h))))) (fun ρ => ρ.1.1.1.1.1.frame.Cmd ρ.1.1.1.2) (a) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (pfU (pfU h))))) (psU (pfU (pfU (pfU (pfU h))))) (psU (pfU (pfU (pfU h))))))) (fun ρ => ρ.1.1.1.1.1.1.frame.Cmd ρ.1.1.2) (b) ((by apply eqU;intro j q h;exact call117 (R:=S) (r:=s) (pfU (pfU (pfU (pfU (pfU (pfU h)))))) (psU (pfU (pfU (pfU h)))) (psU (pfU (pfU h)))))) (fun ρ => ρ.1.1.1.1.1.1.1.Relay ρ.1.1.2 ρ.1.2 ρ.2)))
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}
 {R S T:z.feed.sig.Wire}{u v w:∀ i,(a i).Shape}
 {r:z.Horn R}{s:z.Horn S}{b:∀ i,Voice (u i)}{d:∀ i,Voice (v i)}
 {t:z.Call r}{k:z.Call s}{l:z.Call r}
 {A L:∀ i,(a i).frame.Cmd (b i)}{K:∀ i,(a i).frame.Cmd (d i)}
 (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j S.val v)(hb:Rep j r b)(hd:Rep j s d)
 (ht:Rep j t A)(hk:Rep j k K)(hl:Rep j l L)
include hp hu
include hv
include hb hd
private lemma voicePair117 :
 Rep j (z.Both r s) (fun i=>(b i).prod (d i)):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 (pM117 (pM117 models_empty f₀) hu) hv) hb) hd)
 · rfl
include ht hk
private lemma stereo117 :
 Rep j (z.feed.stereo t k) (fun i=>(a i).frame.stereo (A i) (K i)):=by
 have f₀:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun t=>t.frame)
 apply dT117
 · exact (pM117 (pM117 (pM117 (pM117 (pM117 (pM117 (pM117 models_empty f₀) hu) hv) hb) hd) ht) hk)
 · rfl


end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 1100000 in
private lemma relay121 {z:Run}{j:J117}{P:Sample→Production}
  {R S:z.feed.sig.Wire}{x y:∀ i,(P i).Shape}
  {r:z.Horn R}{s:z.Horn S}{b:∀ i,Voice (x i)}{c:∀ i,Voice (y i)}
  {g:z.Via R S}{d:∀ i,(x i).Hom (y i)}
  {a:z.Call r}{u:z.Call s}{j₁:∀ i,(P i).frame.Cmd (b i)}{j₂:∀ i,(P i).frame.Cmd (c i)}
  (A:Rep j z.p P)(Y:Rep j R.val x)(X:Rep j r b)(W:Rep j S.val y)
  (U:Rep j s c)(Z:Rep j g d)(O:Rep j a j₁)(cut:Rep j u j₂):
  Tr j (z.Relay g a u) (fun i=>(P i).Relay (d i) (j₁ i) (j₂ i)):=by
 have i₀:=aR117 (fun P:Production=>P.Shape) A Y
 have i₁:=aR117 (fun t:Σ P:Production,P.Shape=>FQ.Voice t.2) i₀ X
 have j₀:=aR117 (fun t=>t.1.1.Shape) i₁ W
 have i₂:=aR117 (fun t=>FQ.Voice t.2) j₀ U
 have i₃:=aR117 (fun t=>t.1.1.1.2.Hom t.1.2) i₂ Z
 have i₄:=aR117 (fun t=>t.1.1.1.1.1.frame.Cmd t.1.1.1.2) i₃ O
 have i₅:=aR117 (fun t=>t.1.1.1.1.1.1.frame.Cmd t.1.1.2) i₄ cut
 have out:=rep_truth (mapH_rep i₅ (fun t=>t.1.1.1.1.1.1.1.Relay t.1.1.2 t.1.2 t.2))
 exact out

end
structure Session (p : HPrime) (o : Obs z.G) where
  port : z.feed.sig.Wire
  load : z.Pool port
  horn : z.Horn port
  cued : z.Cued load horn
  pin : z.H.Pin o port
  mem : ((z.flood p load).contains (pin))
section
variable {R S T : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S} {q : z.Horn T}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma relay_id (a : z.Call r) : z.Relay (Knobs.id (K := z.feed.knobs) _) a a := by
 obtain ⟨j,pr,P⟩:=exists_rep_hy z.p
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tT,T⟩:=(call117 (R:=R) (r:=r) ((P.reidx rr0).reidx rr1) (U.reidx rr1) B).exists_rep a
 have P:=(((P.reidx rr0).reidx rr1).reidx rr2)
 have B:=(B.reidx rr2)
 have U:=((U.reidx rr1).reidx rr2)
 apply (relay121 P U B U B (id117 P U) T T).mpr
 exact Eventually.of_forall fun i=>Production.Relay.refl _ _
variable {z} in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma Relay.trans {f : z.Via R S} {g : z.Via S T}
    {a : z.Call r} {b : z.Call s} {c : z.Call q}
    (h : z.Relay f a b) (k : z.Relay g b c) :
    z.Relay (g.comp f) a c := by
 obtain ⟨j,pr,P⟩:=exists_rep_hy z.p
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tV,V⟩:=(sh117 ((P.reidx rr0).reidx rr1)).exists_rep S.val
 obtain ⟨rr3,tC,C⟩:=(vce117 (R:=S) (((P.reidx rr0).reidx rr1).reidx rr2) V).exists_rep s
 obtain ⟨rr4,tW,W⟩:=(sh117 ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3)).exists_rep T.val
 obtain ⟨rr5,tD,D⟩:=(vce117 (R:=T) (((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) W).exists_rep q
 obtain ⟨rr6,tZ,Z⟩:=(call117 (R:=T) (r:=q) ((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5) (W.reidx rr5) D).exists_rep c
 obtain ⟨rr7,tG,G⟩:=(viT (R:=S) (S:=T) (((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6) ((((V.reidx rr3).reidx rr4).reidx rr5).reidx rr6) ((W.reidx rr5).reidx rr6)).exists_rep g
 obtain ⟨rr8,tT,T⟩:=(call117 (R:=R) (r:=r) ((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) (((((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) ((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)).exists_rep a
 obtain ⟨rr9,tL,L⟩:=(call117 (R:=S) (r:=s) (((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) ((((((V.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) (((((C.reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8)).exists_rep b
 obtain ⟨rr10,tF,F⟩:=(viT (R:=R) (S:=S) ((((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) (((((((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) (((((((V.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9)).exists_rep f
 have W:=((((((W.reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have P:=(((((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have B:=(((((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have U:=((((((((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have D:=(((((D.reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have V:=((((((((V.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have C:=(((((((C.reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have T:=((T.reidx rr9).reidx rr10)
 have L:=(L.reidx rr10)
 have Z:=((((Z.reidx rr7).reidx rr8).reidx rr9).reidx rr10)
 have G:=(((G.reidx rr8).reidx rr9).reidx rr10)
 have v:=comp117 P U V W G F
 apply (relay121 P U B W D v T Z).mpr
 filter_upwards [(relay121 P U B V C F T L).mp h,
   (relay121 P V C W D G L Z).mp k] with i h₁ h₂
 exact Production.Relay.trans h₁ h₂
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma relay_fst (a : z.Call r) (s : z.Horn S) :
    z.Relay (Knobs.fst (K := z.feed.knobs) ..) (z.feed.stereo a (0 : z.Call s)) a := by
 obtain ⟨j,pr,P⟩:=exists_rep_hy z.p
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tV,V⟩:=(sh117 ((P.reidx rr0).reidx rr1)).exists_rep S.val
 obtain ⟨rr3,tC,C⟩:=(vce117 (R:=S) (((P.reidx rr0).reidx rr1).reidx rr2) V).exists_rep s
 obtain ⟨rr4,tT,T⟩:=(call117 (R:=R) (r:=r) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((U.reidx rr1).reidx rr2).reidx rr3) ((B.reidx rr2).reidx rr3)).exists_rep a
 have P:=(((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have B:=(((B.reidx rr2).reidx rr3).reidx rr4)
 have U:=((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have V:=((V.reidx rr3).reidx rr4)
 have C:=(C.reidx rr4)
 have uv:=pair117 P U V
 have rs:=voicePair117 P U V B C
 have k:=zero117 P V C
 have e:=stereo117 P U V B C T k
 apply (relay121 P uv rs U B (fst117 P U V) e T).mpr
 exact Eventually.of_forall fun i=>Production.Relay.fst _ _ _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma relay_snd (r : z.Horn R) (b : z.Call s) :
    z.Relay (Knobs.snd (K := z.feed.knobs) ..) (z.feed.stereo (0 : z.Call r) b) b := by
 obtain ⟨j,pr,P⟩:=exists_rep_hy z.p
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tV,V⟩:=(sh117 ((P.reidx rr0).reidx rr1)).exists_rep S.val
 obtain ⟨rr3,tC,C⟩:=(vce117 (R:=S) (((P.reidx rr0).reidx rr1).reidx rr2) V).exists_rep s
 obtain ⟨rr4,tL,L⟩:=(call117 (R:=S) (r:=s) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (V.reidx rr3) C).exists_rep b
 have P:=(((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have B:=(((B.reidx rr2).reidx rr3).reidx rr4)
 have U:=((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4)
 have V:=((V.reidx rr3).reidx rr4)
 have C:=(C.reidx rr4)
 have uv:=pair117 P U V
 have rs:=voicePair117 P U V B C
 have k:=zero117 P U B
 have e:=stereo117 P U V B C k L
 apply (relay121 P uv rs V C (snd117 P U V) e L).mpr
 exact Eventually.of_forall fun i=>Production.Relay.snd _ _ _
end
variable {z} {p : HPrime} {o : Obs z.G}
namespace Session
variable (b d : z.Session p o)
def Silent (t : z.Call b.horn) :=
  ((z.mute p b.load t).contains (b.pin))
lemma silent_zero : b.Silent 0 := by
  rw [Silent,mute,z.press.mute_zero _ b.cued.listen]
  exact b.mem
lemma silent_add {t u : z.Call b.horn} (ht : z.Valid t) (hu : z.Valid u) :
    b.Silent (t+u) ↔ b.Silent t ∧ b.Silent u := by
  rw [Silent,z.mute_add p b.cued ht hu,Zone.mem_inf]
  rfl
structure Access (f : z.Via b.port d.port) : Prop where
  projects : z.Projects b.load d.load f
  pin : z.H.act f b.pin = d.pin
  listen {t} : z.Valid t → ∃ a,z.Valid a ∧ z.Relay f a t ∧ (b.Silent a ↔ d.Silent t)
lemma access_id : b.Access b (Knobs.id (K := z.feed.knobs) _) :=
  ⟨z.projects_id _,act_id ..,fun ht => ⟨_,ht,z.relay_id _,Iff.rfl⟩⟩
variable {b d} in
lemma Access.trans {e : z.Session p o} {f g}
    (h : b.Access d f) (k : d.Access e g) :
    b.Access e (g.comp f) := by
  refine ⟨h.projects.trans k.projects,by rw [act_comp,h.pin,k.pin],fun ht => ?_⟩
  obtain ⟨_,hu,r,s⟩ := k.listen ht
  obtain ⟨_,hv,r',s'⟩ := h.listen hu
  exact ⟨_,hv,r'.trans r,s'.trans s⟩
instance : Preorder (z.Session p o) where
  le b d := ∃ f,d.Access b f
  le_refl b := ⟨_,b.access_id⟩
  le_trans _ _ _ := by rintro ⟨_,h⟩ ⟨_,k⟩;exact ⟨_,k.trans h⟩
abbrev prod : z.Session p o where
  port := Knobs.prod (K := z.feed.knobs) b.port d.port
  load := z.combine b.load d.load
  horn := z.Both b.horn d.horn
  cued := b.cued.combine d.cued
  pin := b.pin.pair d.pin
  mem := by
    rw [z.flood_combine p b.cued.toFeed d.cued.toFeed]
    simpa using And.intro b.mem d.mem
lemma silent_stereo {t : z.Call b.horn} {u : z.Call d.horn}
    (ht : z.Valid t) (hu : z.Valid u) :
    (b.prod d).Silent (z.feed.stereo t u) ↔ b.Silent t ∧ d.Silent u := by
  change (z.press.mute (z.label z.v p) (z.feed.prodOre b.load d.load) (z.feed.stereo t u)).contains (b.pin.pair d.pin) ↔ _
  rw [z.press.mute_stereo _ b.cued.listen d.cued.listen ht hu]
  have w := Zone.mem_prod (U:=z.press.mute (z.label z.v p) b.load t)
    (V:=z.press.mute (z.label z.v p) d.load u) (z:=b.pin.pair d.pin)
  rw [Pin.fst_pair, Pin.snd_pair] at w
  exact w
open FQ.Input
instance : IsDirectedOrder (z.Session p o) where
  directed b d := by
    refine ⟨b.prod d,⟨_,z.projects_fst ..,by simp [prod],?_⟩,⟨_,z.projects_snd ..,by simp [prod],?_⟩⟩
    · exact fun ht => ⟨_,ht.stereo valid_zero,z.relay_fst ..,
        (silent_stereo b d ht valid_zero).trans (and_iff_left d.silent_zero)⟩
    · exact fun ht => ⟨_,valid_zero.stereo ht,z.relay_snd ..,
        (silent_stereo b d valid_zero ht).trans (and_iff_right b.silent_zero)⟩
open Filter
lemma reaches : ∀ᶠ b in atTop,∃ f,Session.Access b d f :=
  eventually_ge_atTop d
end Session
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Floodgate
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance OAI.NumberTheory.EllipticRank.FQ
namespace Run
variable (z : Run)
variable {R : z.feed.sig.Wire} {r : z.Horn R} {I : NSA.Obj.{0}}
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

def Lineup (I : NSA.Obj.{0}) (r : z.Horn R) :=
  (tyH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU (pfU (pfU h))) (psU h)))) (I)) (fun ρ => ρ.1.1.1.1.1.BandRead ρ.1.1.1.2.Seats ρ.2 ρ.1.2))
set_option synthInstance.maxSize 2048 in
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable (z:Run)
section
variable {z}{j:J117}{w:Sample→BdR}
 (hw:Rep j (ptT z) w)
include hw
private lemma cbT:
  Rep j z.p (fun i=>(w i).1.1)∧Rep j z.String.val (fun i=>(w i).1.2):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mapH_rep hw (fun t=>t.1.1)
 have a:Rep j (seatT117 z) (fun i=>(w i).1):=
  (bkT (seatT117 z) (fun t=>t.1.Panel t.2)
   (I:=mapH (seatT117 z) (fun t=>t.1.Panel t.2)) z.panel rfl) ▸ mapH_rep hw Sigma.fst
 have h:=snT (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (suT z) a
 exact ⟨hp,h⟩
end
section
variable {z}{j:J117}{w:Sample→BdR}{U:z.feed.sig.Wire}{v:∀i,(w i).1.1.Shape}
 {I:NSA.Obj.{0}}{J:Sample→Type}{r:z.Horn U}{b:∀ i,FQ.Voice (v i)}
 (hw:Rep j (ptT z) w)
 (hv:Rep j U.val v)(hr:Rep j r b)(hi:Rep j I J)
include hw
include hv hr hi
private lemma luR:
  Rep j (z.Lineup I r) (fun i=>(w i).1.1.BandRead (w i).2.Seats (J i) (b i)):=by
 have h₁:=aR117 (fun t=>t.1.1.Shape) hw hv
 have h₂:=aR117 (fun t=>FQ.Voice t.2) h₁ hr
 have h:=mapH_rep (Lift.rep_map₂ Prod.mk h₂ hi) (fun t=>t.1.1.1.1.1.BandRead t.1.1.1.2.Seats t.2 t.1.2)
 exact h
end

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] (z:Run) {p:HPrime}
private noncomputable def chA (P:Production)(q:Nat.Primes):P.Port q:=
 Classical.ofNonempty
set_option maxHeartbeats 890000 in
private lemma data122 {j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
   (u:Params)(hp:Rep j p q)
   (hk:Rep j u.k (fun i=>(a i).toStationField))
   (hn:Rep j u.n (fun i=>(a i).n))
   (hb:Rep j u.bar (fun i=>(a i).bar)):
   Rep j (u.chip p) (fun i=>(chA (a i) (q i)).Chip)∧
   Rep j (u.cloud p) (fun i=>(chA (a i) (q i)).measure)∧
   Rep j (u.dust p) (fun i=>(chA (a i) (q i)).g.err)∧
   Rep j (u.platesOf p) (fun i=>(a i).Port (q i))∧
   Rep j (u.atlas p) (fun i=>chA (a i) (q i)):=by
 have k:=models_push PUnit.{1} (fun _=>StationField) _ _ u.k _ _ models_empty hk
 have n:=models_push _ (fun _=>ℕ) _ _ u.n _ _ k hn
 have b:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ n hb
 have hm:Rep j u.maps (fun i=>chA (a i)):=by
   unfold Params.maps
   exact rep_read ((_:(_:(_:PUnit.{1}) × StationField) × ℕ) × ℝ) (fun v=> ∀ q:Nat.Primes,Atlas v.1.1.2 q v.1.2 v.2)
     (fun _ _=>Classical.ofNonempty) _ _ _ _ b
 have x:=models_push _ (fun _=>Nat.Primes) _ _ p _ _ k hp
 have y:=models_push _ (fun _=>ℕ) _ _ u.n _ _ x hn
 have d:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ y hb
 have t:=models_push _ (fun r=> ∀ l:Nat.Primes,Atlas r.1.1.1.2 l r.1.2 r.2) _ _
   u.maps _ _ d hm
 have v:=models_push PUnit.{1} (fun _=>Nat.Primes) _ _ p _ _ models_empty hp
 have w:=models_push _ (fun _=>StationField) _ _ u.k _ _ v hk
 have i:=models_push _ (fun _=>ℕ) _ _ u.n _ _ w hn
 have l:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ i hb
 have m:=models_push _ (fun r=> ∀ h:Nat.Primes,Atlas r.1.1.2 h r.1.2 r.2) _ _
   u.maps _ _ l hm
 refine ⟨?_,?_,?_,?_,?_⟩
 · unfold Params.chip
   exact rep_readType _ _ _ _ t
 · unfold Params.cloud
   exact rep_read _ _ _ _ _ _ _ t
 · unfold Params.dust
   apply dT117
   · exact m
   · rfl
 · unfold Params.platesOf
   exact rep_readType _ _ _ _ d
 · have hM:=models_push _ (fun r=> ∀ v:Nat.Primes,Atlas r.1.1.2 v r.1.2 r.2) _ _ u.maps _ _ b hm
   have hP:=models_push _ (fun _=>Nat.Primes) _ _ p _ _ hM hp
   unfold Params.atlas
   exact rep_read _ _ _ _ _ _ _ hP
set_option maxHeartbeats 1000000 in
private lemma clR {j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hp:Rep j p q):
   Rep j (z.cfg.chip p) (fun i=>(chA (a i) (q i)).Chip)∧
   Rep j (z.cfg.cloud p) (fun i=>(chA (a i) (q i)).measure)∧
   Rep j (z.cfg.dust p) (fun i=>(chA (a i) (q i)).g.err)∧
   Rep j (z.cfg.platesOf p) (fun i=>(a i).Port (q i))∧
   Rep j (z.cfg.atlas p) (fun i=>chA (a i) (q i)):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
   mapH_rep ha (fun P:Production=>P.toScenery)
 apply data122 (a:=a) z.cfg hp
 · change Rep j (snapshot (sceneOf z.p)).k _
   have v:=Lift.rep_map Scenery.toStationField hs
   rw [Lift.map_eq] at v
   exact v
 · change Rep j (snapshot (sceneOf z.p)).n _
   have v:=Lift.rep_map (fun r:Scenery=>r.dial.n) hs
   rw [Lift.map_eq] at v
   exact v
 · change Rep j (snapshot (sceneOf z.p)).bar _
   have v:=Lift.rep_map Scenery.bar hs
   rw [Lift.map_eq] at v
   exact v
private abbrev up122.{u,v}{G:Type u}(e:Prog.Env G)(A:G→Type v){J:NSA.Obj.{v}}(x:J):=
 Prog.push G A J e x
private abbrev env122 (u:Params)(p:HPrime):=
 up122 (up122 (up122 (up122 (up122 Prog.empty (fun _=>StationField) u.k)
  (fun _=>Nat.Primes) p) (fun _=>ℕ) u.n) (fun _=>ℝ) u.bar)
  (fun t=> ∀ b:Nat.Primes,Atlas t.1.1.1.2 b t.1.2 t.2) u.maps
private abbrev point122 (P:Production)(p:Nat.Primes):=
 (⟨⟨⟨⟨⟨PUnit.unit,P.toStationField⟩,p⟩,P.n⟩,P.bar⟩,chA P⟩:
  Σ t:(Σ _:(Σ _:(Σ _:(Σ _:PUnit.{1},StationField),Nat.Primes),ℕ),ℝ),
   ∀ b:Nat.Primes,Atlas t.1.1.1.2 b t.1.2 t.2)
set_option maxHeartbeats 1000000 in
private lemma bas {j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hq:Rep j p q):
   Models j (env122 z.cfg p) (fun i=>point122 (a i) (q i))∧
   Rep j z.cfg.L (fun i=>(a i).L)∧
   Rep j z.cfg.k (fun i=>(a i).toStationField)∧
   Rep j z.cfg.n (fun i=>(a i).n)∧
   Rep j z.cfg.bar (fun i=>(a i).bar):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
   mapH_rep ha (fun P:Production=>P.toScenery)
 have hk:=Lift.rep_map Scenery.toStationField hs
 have hn:=Lift.rep_map (fun r:Scenery=>r.dial.n) hs
 have hb:=Lift.rep_map Scenery.bar hs
 rw [Lift.map_eq] at hk hn hb
 refine ⟨?_,?_,hk,hn,hb⟩
 · have k:=models_push PUnit.{1} (fun _=>StationField) _ _ z.cfg.k _ _ models_empty hk
   have n:=models_push _ (fun _=>ℕ) _ _ z.cfg.n _ _ k hn
   have b:=models_push _ (fun _=>ℝ) _ _ z.cfg.bar _ _ n hb
   have hm:Rep j z.cfg.maps (fun i=>chA (a i)):=by
     unfold Params.maps
     exact rep_read ((_:(_:(_:PUnit.{1}) × StationField) × ℕ) × ℝ)
       (fun v=> ∀ q:Nat.Primes,Atlas v.1.1.2 q v.1.2 v.2)
       (fun _ _=>Classical.ofNonempty) _ _ _ _ b
   exact pM117 (models_push _ _ _ _ _ _ _
     (pM117 (pM117 k hq) hn) hb) hm
 · exact rep_readType _ (fun t=>t.2.L) _ _
     (models_push _ (fun _=>Scenery) _ _ _ _ _ models_empty hs)

private lemma land117 {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {I:NSA.Obj.{0}}{J:Sample→Type}(ha:Rep j z.p a)(hq:Rep j p q)(hi:Rep j I J):
 Rep j (z.cfg.parcel p I) (fun i=>(chA (a i) (q i)).Land (J i)):=by
 apply tTL117
 · exact pM117 (z.bas ha hq).1 hi
 · rfl

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma ve117 [PrismAPI] {z:Run}{p:HPrime}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {I:NSA.Obj.{0}}{J:Sample→Type}{u:z.cfg.Cell p}{C:∀i,(chA (a i) (q i)).Chip}
 (ha:Rep j z.p a)(hq:Rep j p q)(hi:Rep j I J)(hc:Rep j u C):
 Rep j (z.cfg.vec u I) (fun i=>(C i).Vec (J i)):=by
 apply tTL117
 · exact pM117 (pM117 (z.bas ha hq).1 hc) hi
 · rfl

end

def Focus (x : z.Pool R) (f : z.Lineup I r) (w : (fixed Real)) :=
  (Truth (mapH (zipH (pairH (zipH (pairH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU (pfU (pfU h))) (psU h)))) (fun ρ => ρ.1.1.1.1.Ore ρ.1.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU (pfU h)))) (psU (pfU h))))) (I)) (fun ρ => ρ.1.1.1.1.1.1.BandRead ρ.1.1.1.1.2.Seats ρ.2 ρ.1.1.2) (f) ((by apply eqU;intro j q h;exact luR (pfU (pfU (pfU (zfU h)))) (psU (pfU (pfU (zfU h)))) (psU (pfU (zfU h))) (zsU h)))) (w)) (fun ρ => ρ.1.1.1.1.1.1.1.1.Focus ρ.1.1.1.1.1.1.2.stops ρ.2 (ρ.1.1.1.1.1.1.1.1.floor ρ.1.1.1.2) (ρ.1.1.1.1.1.1.1.1.broadcast ρ.1.1.1.2 ρ.1.2))))
variable [PrismAPI] [fin : HFinite I] {p : HPrime}
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def siren (f : z.Lineup I r) (X : z.cfg.Land p I) : z.Call r :=
  (readH (pairH (pairH (pairH (zipH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => FQ.Voice ρ.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU (pfU (pfU h))) (psU h)))) (I)) (fun ρ => ρ.1.1.1.1.1.BandRead ρ.1.1.1.2.Seats ρ.2 ρ.1.2) (f) (rfl)) (p)) (fun ρ => ρ.1.1.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU (pfU (zfU h))))))) (zsU h)).2.2.2.1))) (fun ρ => Fintype ρ.1.1.1.2) ((HIdx.classical I).idxFin) ((by apply eqU;intro j q h;exact rep_FintObj (zsU (pfU (zfU (pfU h))))))) (fun ρ => ρ.1.2.Land ρ.1.1.1.1.2) (X) (by
    obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
    have P:=(cbT W).1
    obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
    obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
    obtain ⟨rr2,tH,H⟩:=(rep_std rr1.stage (Type)).exists_rep I
    obtain ⟨rr3,tF,F⟩:=(luR (((W.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2) (B.reidx rr2) H).exists_rep f
    obtain ⟨rr4,tM,M⟩:=(rep_FintObj (H.reidx rr3)).exists_rep (HIdx.classical I).idxFin
    have a:=aR117 (fun t=>t.1.1.Shape) (((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) ((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4)
    have g:=aR117 (fun t=>FQ.Voice t.2) a (((B.reidx rr2).reidx rr3).reidx rr4)
    have o:=aR117 (fun t=>t.1.1.1.1.1.BandRead t.1.1.1.2.Seats t.2 t.1.2) (Lift.rep_map₂ Prod.mk g ((H.reidx rr3).reidx rr4)) (F.reidx rr4)
    have u:=aR117 (fun t=>t.1.1.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk o (((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)) (z.clR (((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) (((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4)).2.2.2.2
    have n:=aR117 (fun t=>Fintype t.1.1.1.2) u M
    exact payload_inj ((land117 (((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) (((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) ((H.reidx rr3).reidx rr4)).trans (mapH_rep n (fun t=>t.1.2.Land t.1.1.1.1.2)).symm)
     )) (fun ρ => ρ.1.1.1.1.1.1.1.1.1.1.frame.Cmd ρ.1.1.1.1.1.1.2) (fun ρ => letI := ρ.1.2;ρ.1.1.1.1.1.1.1.1.1.1.siren ρ.1.1.2 ρ.1.1.1.1.2 ρ.2) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (pfU (zfU (pfU (zfU (pfU (pfU (pfU h)))))))))) (psU (pfU (zfU (pfU (zfU (pfU (pfU (pfU h)))))))) (psU (zfU (pfU (zfU (pfU (pfU (pfU h))))))))))
abbrev lock (x : z.Pool R) (f : z.Lineup I r) (X : z.cfg.Land p I) :=
  z.mute p x (z.siren f X)
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:J117}{a:Sample→Production}
 {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}
 {r:z.Horn R}{b:∀ i,Voice (u i)}{t:z.Call r}{A:∀ i,(a i).frame.Cmd (b i)}
private lemma valid117 (P:Rep j z.p a)(U:Rep j R.val u)(B:Rep j r b)(T:Rep j t A):
 Tr j (z.Valid t) (fun i=>(a i).frame.Valid (A i)):=by
 have k:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep P (fun t=>t.frame)
 exact tr_readProp _ _ _ _ (pM117 (pM117 (pM117 (pM117 models_empty k) U) B) T)

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {z:Run} {R:z.feed.sig.Wire} {r:z.Horn R}
 {I:NSA.Obj.{0}} [HFinite I] {p:HPrime}
variable {j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {u:∀i,(w i).1.1.Shape}{b:∀i,Voice (u i)}{J:Sample→Type}
 (W:Rep j (ptT z) w)(Q:Rep j p q)(U:Rep j R.val u)(B:Rep j r b)
include W Q U B
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
private lemma siren121 (H:Rep j I J)
 {m:∀ i,Fintype (J i)}(M:Rep j (HIdx.classical I).idxFin m)
 {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
 (hf:Rep j f F){X:z.cfg.Land p I}{V:∀ i,(chA (w i).1.1 (q i)).Land (J i)}(v:Rep j X V):
 Rep j (z.siren f X) (fun i=>letI:=m i; (w i).1.1.siren (chA (w i).1.1 (q i)) (F i) (V i)):=by
 have P:=(cbT W).1
 have a:=aR117 (fun t=>t.1.1.Shape) W U
 have g:=aR117 (fun t=>Voice t.2) a B
 have o:=aR117 (fun t=>t.1.1.1.1.1.BandRead t.1.1.1.2.Seats t.2 t.1.2) (Lift.rep_map₂ Prod.mk g H) hf
 have u:=aR117 (fun t=>t.1.1.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk o Q) (z.clR P Q).2.2.2.2
 have n:=aR117 (fun t=>Fintype t.1.1.1.2) u M
 have l:=aR117 (fun t=>t.1.2.Land t.1.1.1.1.2) n v
 have out:=rBy117 l (fun t=>t.1.1.1.1.1.1.1.1.1.1.frame.Cmd t.1.1.1.1.1.1.2)
  (fun t=>letI:=t.1.2;t.1.1.1.1.1.1.1.1.1.1.siren t.1.1.2 t.1.1.1.1.2 t.2) (call117 P U B)
 exact out

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {p:HPrime}{I:NSA.Obj.{0}}{J:Sample→Type}
 (P:Rep j z.p a)(Q:Rep j p q)(H:Rep j I J)
 {X:z.cfg.Land p I}{V:∀i,(chA (a i) (q i)).Land (J i)}
include P Q H
private lemma ocean117:
 Rep j (z.cfg.sea:z.cfg.Land p I) (fun i=>(chA (a i) (q i)).sea (J i)):=by
 apply dT117
 · exact pM117 (z.bas P Q).1 H
 · rfl
private lemma low117 (v:Rep j X V):
 Tr j (z.cfg.sea≤X) (fun i=>Atlas.landLe ((chA (a i) (q i)).sea (J i)) (V i)):=
 tr_readProp _ _ _ _ (pM117 (pM117 (pM117 (z.bas P Q).1 H) (ocean117 P Q H)) v)
private lemma held117 {c:z.cfg.Cell p}{C:∀i,(chA (a i) (q i)).Chip}
 {u:z.cfg.vec c I}{U:∀i,(C i).Vec (J i)}
 (hc:Rep j c C)(h:Rep j X V)(k:Rep j u U):
 Tr j (Params.Land.Holds X u) (fun i=>U i∈V i (C i)):=by
 unfold Params.Land.Holds
 exact tr_readProp _ _ _ _ (pM117 (models_push _ _ _ _ _ _ _
  (pM117 (pM117 (z.bas P Q).1 H) hc) h) k)

end
variable [z.toPlayhouse.OffBook]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma valid_siren (f : z.Lineup I r) (X : z.cfg.Land p I) : z.Valid (z.siren f X) := by
 obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tH,H⟩:=(rep_std rr1.stage (Type)).exists_rep I
 obtain ⟨rr3,tF,F⟩:=(luR (((W.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2) (B.reidx rr2) H).exists_rep f
 obtain ⟨rr4,tX,X⟩:=(land117 ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) ((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (H.reidx rr3)).exists_rep X
 obtain ⟨rr5,tM,M⟩:=(rep_FintObj ((H.reidx rr3).reidx rr4)).exists_rep (HIdx.classical I).idxFin
 have W:=((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have P:=((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have Q:=((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have B:=((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have H:=(((H.reidx rr3).reidx rr4).reidx rr5)
 have U:=(((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have F:=((F.reidx rr4).reidx rr5)
 have X:=(X.reidx rr5)
 have y:=siren121 W Q U B H M F X
 apply (valid117 P U B y).mpr
 have h:=(rep_truth (mapH_rep P (fun t=>t.Inked))).mp z.ink
 filter_upwards [h] with i hi
 letI:=tM i
 exact Production.valid_siren _ _ _ _ hi
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

private lemma pairPlot117.{u,v} {J:Probe} {A:Type u} {s:J→Hy A}
 {F:A→Type v}{I:J→NSA.Obj.{v}}{x:∀i,I i}{e:∀i,I i=mapH (s i) F}
 (h:Plot s)(k:Plot x):Plot (fun i:J=>pairH (s i) F (I:=I i) (x i) (e i)):=by
 have a (i:J):mapH (pairH (s i) F (I:=I i) (x i) (e i)) some=NSA.Transfer.Prog.push A F (I i) (mapH (s i) some) (x i):=by
  have p:=(pairH_exists (s i) F (x i) (e i)).choose_spec
  obtain ⟨j,r,h,g⟩:=p.2
  have b:=mapH_rep h Sigma.fst
  rw [p.1] at b
  exact (mapH_rep h some).unique (rep_hy.mpr (NSA.Transfer.Prog.models_push A F (I i) (mapH (s i) some) (x i) _ _
   (rep_hy.mp (mapH_rep b some)) g))
 have v:Plot (fun i:J=>mapH (pairH (s i) F (I:=I i) (x i) (e i)) some):=by
  simp only [a]
  exact NSA.Transfer.Prog.plot_push A F (Lift.plot_map some h) k
 let b:Option (Sigma F)→GermKit.D.{max u v}:=fun o=>o.elim ⟨PUnit,PUnit.unit⟩ (fun p=>⟨Sigma F,p⟩)
 change IsInternal (fun i:J=>ibox (pairH (s i) F (I:=I i) (x i) (e i)))
 convert (Lift.plot_map b v).internal using 1
 funext i
 obtain ⟨j,r,m⟩:=exists_rep_hy (pairH (s i) F (I:=I i) (x i) (e i))
 exact (rep_ibox m.type m).unique (Lift.rep_map b (mapH_rep m some))
private lemma readPlot117.{u,v} {J:Probe} {A:Type u} {s:J→Hy A}
 {F:A→Type v}{f:∀a,F a}{I:NSA.Obj.{v}}{e:∀i,I=mapH (s i) F}
 (h:Plot s):Plot (fun i:J=>readH (s i) F f (I:=I) (e i)):=by
 let b:A→GermKit.D.{v}:=fun p=>⟨_,f p⟩
 change IsInternal (fun i:J=>ibox (readH (s i) F f (I:=I) (e i)))
 convert (Lift.plot_map b h).internal using 1
 funext i
 obtain ⟨j,r,m⟩:=exists_rep_hy (s i)
 have q:=rHr F f (e i) m
 exact (rep_ibox q.type q).unique (Lift.rep_map b m)
private lemma label117 (z:Run):Legal (z.label z.v):=by
 have aux (A B:NSA.Obj.{0})(h:A=B):Legal (itransport A B h):=by
   subst B
   rw [show itransport A A rfl = fun x=>x from funext (itransport_eq _ _ rfl)]
   exact legal_fun fun _ _ h=>h
 exact aux _ _ _
private lemma atlas117 (z:Run):Legal z.cfg.atlas:=by
 refine legal_fun fun J p h=>?_
 unfold Params.atlas
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) h)

end
variable {x : z.Pool R}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma lock_legal (q : z.Cued x r) (f : z.Lineup I r) :
    Legal (fun (p : HPrime) (X : z.cfg.Land p I) => z.lock x f X) := by
  change Legal (fun p X =>
    z.press.silence (z.label z.v p) x (z.siren f X) q.listen (z.valid_siren ..))
  refine legal_fun fun J p hp=>plot_fun fun K ι X hX=>?_
  have h:Plot (fun i=>z.siren f (X i)):=by
    unfold siren
    refine readPlot117 (pairPlot117 (pairPlot117 (pairPlot117 ?_ ?_) ?_) hX)
    · exact Lift.plot_map₂ Prod.mk (legal_auto _ K) (hp.reindex ι)
    · exact (z.atlas117.map hp).reindex ι
    · exact legal_auto _ K
  exact ((((((z.press.legal_silence.map ((z.label117.map hp).reindex ι)).app
    (legal_auto R K)).app (legal_auto x K)).app (legal_auto r K)).app h).app
    (plot_proof fun _=>q.listen)).app (plot_proof fun i=>z.valid_siren f (X i))
lemma lock_le (q : z.Cued x r) (f : z.Lineup I r) (X : z.cfg.Land p I) :
    z.lock x f X ≤ z.flood p x :=
  z.mute_le p q (z.valid_siren ..)
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{R:z.feed.sig.Wire}{r:z.Horn R}{I:NSA.Obj.{0}}
 {j:J117}{w:Sample→BdR}{u:∀i,(w i).1.1.Shape}{b:∀i,Voice (u i)}
 {x:z.Pool R}{y:∀ i,(w i).1.1.Ore (u i)}{J:Sample→Type}
 {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
 {v:fixed ℝ}{V:Sample→ℝ}
private lemma focus117 (H:Rep j (ptT z) w)(R':Rep j R.val u)(B:Rep j r b)
 (O:Rep j x y)(L:Rep j I J)(g:Rep j f F)(W:Rep j v V):
 Tr j (z.Focus x f v) (fun i=>(w i).1.1.Focus (w i).2.stops (V i)
  ((w i).1.1.floor (y i)) ((w i).1.1.broadcast (y i) (F i))):=by
 have h₁:=aR117 (fun t=>t.1.1.Shape) H R'
 have h₂:=aR117 (fun t=>Voice t.2) h₁ B
 have h₃:=aR117 (fun t=>t.1.1.1.1.Ore t.1.2) h₂ O
 have h₄:=aR117 (fun t=>t.1.1.1.1.1.1.BandRead t.1.1.1.1.2.Seats t.2 t.1.1.2) (Lift.rep_map₂ Prod.mk h₃ L) g
 exact rep_truth (mapH_rep (Lift.rep_map₂ Prod.mk h₄ W) (fun t=>t.1.1.1.1.1.1.1.1.Focus t.1.1.1.1.1.1.2.stops t.2
   (t.1.1.1.1.1.1.1.1.floor t.1.1.1.2) (t.1.1.1.1.1.1.1.1.broadcast t.1.1.1.2 t.1.2)))

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism DeskTheory
variable [PrismAPI] {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {p:HPrime}{l:fixed ℕ}{L:Sample→ℕ}
 (P:Rep j z.p a)(Q:Rep j p q)
private lemma logN117 (g:Rep j p q):Rep j p.log (fun i=>ell (q i)):=
 Lift.rep_map Real.log (NSA.phnat (α:=ℝ) (Lift.rep_map (fun a:Nat.Primes=>a.val) g))
private lemma three117 {a:fixed ℕ} {b c:fixed ℝ} {A:Sample→ℕ} {B C:Sample→ℝ}
 (f:ℕ→ℝ→ℝ→ℕ) (u:Rep j a A) (v:Rep j b B) (w:Rep j c C):
 Rep j (Pin27.map₃ f a b c) (fun i=>f (A i) (B i) (C i)):=by
 unfold Pin27.map₃
 exact rep_read _ _ _ _ _ _ _ (pM117 (Pin27.model₂ u v) w)
include P Q
private lemma master117:Rep j (z.cfg.countMaster p) (fun i=>(chA (a i) (q i)).k):=by
 obtain ⟨_,_,_,n,b⟩:=z.bas P Q
 have wide:Rep j z.cfg.wideMaster (fun i=>(a i).bar^2):=pnp 2 b
 exact three117 (fun n l x=>⌈x*n/l⌉₊) n (logN117 Q) wide
private lemma crate117 {I:NSA.Obj.{0}}{J:Sample→Type} (H:Rep j I J)(k:Rep j l L):
 Rep j (z.cfg.crates (p:=p) (I:=I) l) (fun i=>(chA (a i) (q i)).crates (L i) (J i)):=by
 apply dT117
 · exact pM117 (pM117 (z.bas P Q).1 k) H
 · rfl

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma tap121 {z:Run}{j:J117}{a:Sample→Production}
   {R U:z.feed.sig.Wire}{u v:∀ i,(a i).Shape}
   {r:z.Horn R}{b:∀ i,FQ.Voice (u i)}
   {f:z.Via R U}{g:∀ i,(u i).Hom (v i)}
   (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j U.val v)(hr:Rep j r b)(hf:Rep j f g):
   Rep j (z.feed.tap r f) (fun i=>(a i).frame.tap (b i) (g i)):=by
 have ha:Rep j z.feed.f (fun i=>(a i).frame):=mapH_rep hp (fun P=>P.frame)
 apply dfT
 · exact pM117 (pM117 (models_push _ _ _ _ _ _ _
     (pM117 (pM117 models_empty ha) hu) hv) hr) hf
 · apply tTL117
   · exact pM117 (pM117 (pM117 models_empty ha) hu) hr
   · rfl
 · rfl

end
open NSA.Pin21
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NumberField DeskTheory WPrism
variable [PrismAPI] {z:Run}{j:J117}{a:Sample→Production}{q:Sample→Nat.Primes}
 {p:HPrime}{I:NSA.Obj.{0}}{J:Sample→Type}
 (P:Rep j z.p a)(Q:Rep j p q)(H:Rep j I J)
 {X Y:z.cfg.Land p I}{U V:∀i,(chA (a i) (q i)).Land (J i)}
include P Q H
private lemma earth117:
 Rep j (z.cfg.earth:z.cfg.Land p I) (fun i=>(chA (a i) (q i)).earth (J i)):=by
 apply dT117
 · exact pM117 (z.bas P Q).1 H
 · rfl
private lemma meet117 (x:Rep j X U)(y:Rep j Y V):
 Rep j (X⊓Y) (fun i=>U i⊓V i):=by
 apply dT117
 · exact pM117 (pM117 (pM117 (z.bas P Q).1 H) x) y
 · rfl
set_option maxHeartbeats 1300000 in
private lemma fee117 (x:Rep j X U)(y:Rep j Y V):
 Rep j (z.cfg.req X Y) (fun i=>(chA (a i) (q i)).fee (U i) (V i)):=by
 obtain ⟨_,_,k,n,b⟩:=z.bas P Q
 have hm:Rep j z.cfg.maps (fun i=>chA (a i)):=by
   unfold Params.maps
   exact rep_read ((_:(_:(_:PUnit.{1}) × StationField) × ℕ) × ℝ)
     (fun v=> ∀ q:Nat.Primes,Atlas v.1.1.2 q v.1.2 v.2)
     (fun _ _=>Classical.ofNonempty) _ _ _ _ (pM117 (pM117 (pM117 models_empty k) n) b)
 apply dT117
 · exact pM117 (pM117 (pM117 (pM117 (pM117 (pM117 (Pin27.model₂ k Q) n) b) H) hm) x) y
 · rfl
set_option maxHeartbeats 1400000 in
private lemma vol117 [HFinite I] (x:Rep j X U)(y:Rep j Y V):
 Rep j (z.cfg.vol X Y) (fun i=>(a i).tonnage (chA (a i) (q i)) (U i) (V i)):=by
 rw [←z.cfg.total_req]
 obtain ⟨_,l,k,n,_⟩:=z.bas P Q
 have h:=fee117 P Q H x y
 apply dT117
 · exact pM117 (pM117 (pM117 (Pin27.model₂ k Q) h) l) n
 · rfl
private lemma mult117:
 Rep j (z.cfg.multiple I) (fun i=>(a i).laneFactor (J i)):=
 pd (phnat (α:=ℝ) (rep_hcard H)) (phnat (α:=ℝ) (rep_hcard (z.bas P Q).2.1))

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma str117 {z:Run}{j:J117}{w:Sample→BdR}(h:Rep j (ptT z) w):
 Rep j z.strings (fun i=>(w i).2.count):=
 phnat (α:=ℝ) (rep_hcard (mapH_rep h (fun t=>t.2.T)))
end
variable {f : z.Lineup I r} {w : (fixed Real)}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma digit117 (hp:z.cfg.Has p)(h:z.Focus x f w)
 {j:fixed ℕ}(hj:j≤z.cfg.countMaster p)(lo:w+2≤z.n*z.cfg.fare p j):
 z.Bonus p x (z.siren f (z.cfg.crates (p:=p) j)) (z.feed.tap r (Knobs.id (K:=z.feed.knobs) R)):=by
 rw [z.cfg.fare_eq,Params.load,hintCast_hnatCast] at lo
 obtain ⟨jj,sw,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (U.reidx rr1)).exists_rep x
 obtain ⟨rr3,tH,H⟩:=(rep_std rr2.stage (Type)).exists_rep I
 obtain ⟨rr4,tF,F⟩:=(luR ((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((U.reidx rr1).reidx rr2).reidx rr3) ((B.reidx rr2).reidx rr3) H).exists_rep f
 obtain ⟨rr5,tE,E⟩:=(rep_std _ (ℝ)).exists_rep w
 obtain ⟨rr6,tN,N⟩:=(rep_std _ (ℕ)).exists_rep j
 obtain ⟨rr7,tM,M⟩:=(rep_FintObj (((H.reidx rr4).reidx rr5).reidx rr6)).exists_rep (HIdx.classical I).idxFin
 have W:=((((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have P:=((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have Q:=((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have B:=((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have Y:=(((((Y.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have H:=((((H.reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have U:=(((((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have F:=(((F.reidx rr5).reidx rr6).reidx rr7)
 have N:=(N.reidx rr7)
 have E:=((E.reidx rr6).reidx rr7)
 have Y₁:=crate117 P Q H N
 have A:=siren121 W Q U B H M F Y₁
 have d:=tap121 P U U B (id117 P U)
 apply (bonus121 P Q U B Y A d).mpr
 have nn:=phnat (α:=ℝ) (z.bas P Q).2.2.2.1
 have jj:=phnat (α:=ℝ) N
 have h₁:=(ple N (master117 P Q)).mp hj
 have h₂:=(ple (pa E (rep_std _ (2:ℝ))) (pm nn (pm (pd jj nn) (logN117 Q)))).mp lo
 have a:=(rep_truth (mapH_rep P (fun P=>Score P.theater.P P.K0))).mp z.score
 filter_upwards [h₁,h₂,a,(focus117 W U B Y H F E).mp h,(hasR P Q).mp hp] with i l v s t g
 letI:=tM i
 letI:=s.laws
 apply Production.siren_cleat _ g l _ t
 let p₀:=(sw (rr0 (rr1 (rr2 (rr3 (rr4 (rr5 (rr6 (rr7 i))))))))).1.1
 have hn:(p₀.n:ℝ)≠0:=p₀.stage.n_pos.ne'
 rw [←mul_assoc,mul_div_cancel₀ _ hn] at v
 exact v
set_option synthInstance.maxSize 2048 in
lemma lock_digit (hp : z.cfg.Has p) (q : z.Cued x r) (h : z.Focus x f w)
    {j : (fixed Nat)} (hj : j ≤ z.cfg.countMaster p)
    (lo : w + 2 ≤ z.n * z.cfg.fare p j) :
    z.lock x f (z.cfg.crates (p := p) j) = ⊥ := by
  refine bot_unique ((z.bonus hp q (z.valid_siren ..)
    (FQ.Input.valid_tap (Knobs.id (K := z.feed.knobs) R)) ?_).trans ?_)
  · exact z.digit117 hp h hj lo
  · rw [z.mute_tap p q]
    intro _ _ m
    rw [Zone.mem_ker,HX.act_id] at m
    exact Zone.mem_bot.mpr m.2
omit [z.toPlayhouse.OffBook] in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma lock_meter [Spectrum.WAPI] (g : Provisions z.p) (hw : 0 ≤ w)
    (h : z.Focus x f w)
    (hp : z.cfg.Has p) {X : z.cfg.Land p I} (hX : z.cfg.sea ≤ X) :
    z.meter p x (z.siren f X) ≤
      z.strings * z.cfg.vol X z.cfg.earth +
        2*z.bar * (8 * (z.strings * z.cfg.multiple I / z.n)) ∧
    z.meter p x (z.siren f (z.cfg.sea (p := p))) ≤
      z.meter p x (z.siren f X) +
        z.strings * z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) +
        2*z.bar * ((w+8)*(z.strings * z.cfg.multiple I / z.n) -
            z.heard x (Knobs.id (K := z.feed.knobs) R)) := by
 obtain ⟨j,sw,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) U).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (U.reidx rr1)).exists_rep x
 obtain ⟨rr3,tH,H⟩:=(rep_std rr2.stage (Type)).exists_rep I
 obtain ⟨rr4,tF,F⟩:=(luR ((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((U.reidx rr1).reidx rr2).reidx rr3) ((B.reidx rr2).reidx rr3) H).exists_rep f
 obtain ⟨rr5,tE,E⟩:=(rep_std _ (ℝ)).exists_rep w
 obtain ⟨rr6,tX,X⟩:=(land117 ((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5) ((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5) ((H.reidx rr4).reidx rr5)).exists_rep X
 obtain ⟨rr7,tM,M⟩:=(rep_FintObj (((H.reidx rr4).reidx rr5).reidx rr6)).exists_rep (HIdx.classical I).idxFin
 have W:=((((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have P:=((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have Q:=((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have B:=((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have Y:=(((((Y.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have H:=((((H.reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have U:=(((((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7)
 have F:=(((F.reidx rr5).reidx rr6).reidx rr7)
 have X:=(X.reidx rr7)
 have E:=((E.reidx rr6).reidx rr7)
 have o:=ocean117 P Q H
 have y:=earth117 P Q H
 have u:=siren121 W Q U B H M F X
 have v:=siren121 W Q U B H M F o
 have L:=mtr117 P Q U B Y u
 have K:=mtr117 P Q U B Y v
 have s:=str117 W
 have t:=vol117 P Q H X y
 have a:=vol117 P Q H o (meet117 P Q H X y)
 have b:=pm (rep_std _ (2:ℝ)) (z.bas P Q).2.2.2.2
 have n:=phnat (α:=ℝ) (z.bas P Q).2.2.2.1
 have l:=pd (pm s (mult117 P Q H)) n
 have d:=hr117 P U Y U (id117 P U)
 have r:=(ple (rep_std _ (0:ℝ)) E).mp hw
 have e:=(focus117 W U B Y H F E).mp h
 have c:=(rep_truth (mapH_rep P (fun t=>t.toScenery.Privileges))).mp g.privileges
 have hn:=(hasR P Q).mp hp
 have le:=(low117 P Q H X).mp hX
 have i₀:=(rep_std rr7.stage (8:ℝ))
 constructor
 · apply (ple L (pa (pm s t) (pm b (pm i₀ l)))).mpr
   filter_upwards [r,e,c,hn,le] with i r' e' c' p' l'
   letI:=tM i
   letI:=c'.score.laws
   exact ((sw (rr0 (rr1 (rr2 (rr3 (rr4 (rr5 (rr6 (rr7 i))))))))).2.weighing c'.house.some.estate r' e' p' l').1
 · apply (ple K (pa (pa L (pm s a)) (pm b (ps (pm (pa E i₀) l) d)))).mpr
   filter_upwards [r,e,c,hn,le] with i r' e' c' p' l'
   letI:=tM i
   letI:=c'.score.laws
   exact ((sw (rr0 (rr1 (rr2 (rr3 (rr4 (rr5 (rr6 (rr7 i))))))))).2.weighing c'.house.some.estate r' e' p' l').2
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Shortwave
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
open Filter
variable [PrismAPI] (z : Run)
    {R U : z.feed.sig.Wire} {p : HPrime} {x : z.Pool R} {r : z.Horn R}
def specimen (p : HPrime) (x : z.Pool R) :=
  (tyH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => ρ.1.1.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU h))) (psU h)))) (p)) (fun ρ => ρ.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU h))))) (zsU h)).2.2.2.1))) (fun ρ => ρ.1.1.1.1.1.1.Trial ρ.2 ρ.1.1.2 ρ.1.1.1.1.2.Seats))
set_option synthInstance.maxSize 2048 in
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {p:HPrime}
section
variable {z}{j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)
include hw hq hu hy
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private lemma samples122:
  Rep j (z.specimen p x) (fun i=>
   (w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mapH_rep hw (fun t=>t.1.1)
 have ha:=(z.clR hp hq).2.2.2.2
 have hr:=aR117 (fun t=>t.1.1.Shape) hw hu
 have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) hr hy
 have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) ha
 exact mapH_rep he (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats)
end

end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def cell (D : z.specimen p x) : z.cfg.Cell p := (readH (pairH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => ρ.1.1.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU h))) (psU h)))) (p)) (fun ρ => ρ.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU h))))) (zsU h)).2.2.2.1))) (fun ρ => ρ.1.1.1.1.1.1.Trial ρ.2 ρ.1.1.2 ρ.1.1.1.1.2.Seats) (D) (rfl)) (fun ρ => ρ.1.2.Chip) (fun ρ => ρ.2.c) (by
    obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
    have P:=(cbT W).1
    obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
    obtain ⟨rr1,tY,Y⟩:=(poT (R:=R) (P.reidx rr0) U).exists_rep x
    obtain ⟨rr2,tD,D⟩:=(samples122 ((W.reidx rr0).reidx rr1) ((Q.reidx rr0).reidx rr1) (U.reidx rr1) Y).exists_rep D
    have hc:=z.clR (((P.reidx rr0).reidx rr1).reidx rr2) (((Q.reidx rr0).reidx rr1).reidx rr2)
    have hr:=aR117 (fun t=>t.1.1.Shape) (((W.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2)
    have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) hr (Y.reidx rr2)
    have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx (((Q.reidx rr0).reidx rr1).reidx rr2)) hc.2.2.2.2
    have hd:=aR117 (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he D
    exact payload_inj (hc.1.trans (mapH_rep hd (fun t=>t.1.2.Chip)).symm)
     ))
set_option synthInstance.maxSize 2048 in
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {p:HPrime}
section
variable {z}{j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)
include hw hq hu hy
variable {D:z.specimen p x}{d:∀ i,
 (w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 (hd:Rep j D d)
include hd
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma cll:Rep j (z.cell D) (fun i=>(d i).c):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mapH_rep hw (fun t=>t.1.1)
 have hc:=z.clR hp hq
 have hr:=aR117 (fun t=>t.1.1.Shape) hw hu
 have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) hr hy
 have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hv:=aR117 (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 exact rHr (fun t=>t.1.2.Chip) (fun t=>t.2.c)
  (payload_inj (hc.1.trans (mapH_rep hv (fun t=>t.1.2.Chip)).symm)) hv
end

end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def Sees (D : z.specimen p x) (t : z.Call r) := (Truth (mapH (pairH (pairH (pairH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => ρ.1.1.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU h))) (psU h)))) (p)) (fun ρ => ρ.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU h))))) (zsU h)).2.2.2.1))) (fun ρ => ρ.1.1.1.1.1.1.Trial ρ.2 ρ.1.1.2 ρ.1.1.1.1.2.Seats) (D) (rfl)) (fun ρ => FQ.Voice ρ.1.1.1.1.2) (r) ((by apply eqU;intro j q h;exact vce117 (R:=R) (pfU (pfU (pfU (pfU (zfU (pfU (pfU h))))))) (psU (pfU (zfU (pfU (pfU h)))))))) (fun ρ => ρ.1.1.1.1.1.1.1.1.frame.Cmd ρ.2) (t) ((by apply eqU;intro j q h;exact call117 (R:=R) (r:=r) (pfU (pfU (pfU (pfU (zfU (pfU (pfU (pfU h)))))))) (psU (pfU (zfU (pfU (pfU (pfU h)))))) (psU h)))) (fun ρ => ρ.1.1.2.Sees ρ.2)))
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {z:Run}{p:HPrime}
section
variable {j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 {D:z.specimen p x}{d:∀ i,(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)(hd:Rep j D d)
include hw hq hu hy hd
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
private lemma sees121 {r:z.Horn R}{b:∀ i,FQ.Voice (u i)}
  {t:z.Call r}{v:∀ i,(w i).1.1.frame.Cmd (b i)}(hr:Rep j r b)(ht:Rep j t v):
  Tr j (z.Sees D t) (fun i=>(d i).Sees (v i)):=by
 have hc:=z.clR (cbT hw).1 hq
 have h₁:=aR117 (fun t=>t.1.1.Shape) hw hu
 have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) h₁ hy
 have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hd' :=aR117 (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 have h₂:=aR117 (fun t=>FQ.Voice t.1.1.1.1.2) hd' hr
 have h₃:=aR117 (fun t=>t.1.1.1.1.1.1.1.1.frame.Cmd t.2) h₂ ht
 have out:=rep_truth (mapH_rep h₃ (fun t=>t.1.1.2.Sees t.2))
 exact out
end

end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma sees_add (D : z.specimen p x) (a b : z.Call r) :
    z.Sees D (a+b) ↔ z.Sees D a ∧ z.Sees D b := by
 obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tY,Y⟩:=(poT (R:=R) (P.reidx rr0) U).exists_rep x
 obtain ⟨rr2,tD,D⟩:=(samples122 ((W.reidx rr0).reidx rr1) ((Q.reidx rr0).reidx rr1) (U.reidx rr1) Y).exists_rep D
 obtain ⟨rr3,tB,B⟩:=(vce117 (R:=R) (((P.reidx rr0).reidx rr1).reidx rr2) ((U.reidx rr1).reidx rr2)).exists_rep r
 obtain ⟨rr4,tT,T⟩:=(call117 (R:=R) (r:=r) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((U.reidx rr1).reidx rr2).reidx rr3) B).exists_rep a
 obtain ⟨rr5,tL,L⟩:=(call117 (R:=R) (r:=r) (((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4) ((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4) (B.reidx rr4)).exists_rep b
 have W:=((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have P:=((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have Q:=((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have B:=((B.reidx rr4).reidx rr5)
 have Y:=((((Y.reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have U:=(((((U.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5)
 have D:=(((D.reidx rr3).reidx rr4).reidx rr5)
 have T:=(T.reidx rr5)
 have t:=(sees121 W Q U Y D B T)
 have k:=(sees121 W Q U Y D B L)
 have l:=sees121 W Q U Y D B (add117 P U B T L)
 constructor
 · intro h
   have e:=(l.mp h).mono fun _ f=> (Production.Trial.sees_add ..).mp f
   exact ⟨t.mpr (e.mono fun _ x=>x.1),k.mpr (e.mono fun _ x=>x.2)⟩
 · rintro ⟨j,k'⟩
   apply l.mpr
   filter_upwards [t.mp j,k.mp k'] with i h h'
   exact (Production.Trial.sees_add ..).mpr ⟨h,h'⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private abbrev ds117 (D:z.specimen p x):=
  (pairH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => ρ.1.1.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU h))) (psU h)))) (p)) (fun ρ => ρ.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU h))))) (zsU h)).2.2.2.1))) (fun ρ => ρ.1.1.1.1.1.1.Trial ρ.2 ρ.1.1.2 ρ.1.1.1.1.2.Seats) (D) (rfl))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma cv117 (D:z.specimen p x) (I:NSA.Obj.{0}):
 z.cfg.vec (z.cell D) I=mapH (zipH (z.ds117 D) I) (fun q=>q.1.2.c.Vec q.2):=by
 obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,U⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tY,Y⟩:=(poT (R:=R) (P.reidx rr0) U).exists_rep x
 obtain ⟨rr2,tD,D⟩:=(samples122 ((W.reidx rr0).reidx rr1) ((Q.reidx rr0).reidx rr1) (U.reidx rr1) Y).exists_rep D
 obtain ⟨rr3,tH,H⟩:=(rep_std rr2.stage (Type)).exists_rep I
 have W:=((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3)
 have P:=((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3)
 have Q:=((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3)
 have Y:=((Y.reidx rr2).reidx rr3)
 have U:=(((U.reidx rr1).reidx rr2).reidx rr3)
 have D:=(D.reidx rr3)
 have hc:=z.clR P Q
 have hr:=aR117 (fun t=>t.1.1.Shape) W U
 have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) hr Y
 have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx Q) hc.2.2.2.2
 have hd:=aR117 (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he D
 have d:=cll W Q U Y D
 have hv:=ve117 P Q H d
 exact payload_inj (hv.trans (mapH_rep (Lift.rep_map₂ Prod.mk hd H) (fun t=>t.1.2.c.Vec t.2)).symm)
variable {I : NSA.Obj.{0}} {s : z.Horn U}
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def pigment (D : z.specimen p x) (g : z.Via R U)
    (f : z.Lineup I s) : z.cfg.vec (z.cell D) I :=
  (readH (I:=z.cfg.vec (z.cell D) I) (pairH (pairH (zipH (pairH (pairH (pairH (pairH (zipH (pairH (pairH (pairH (pairH (z.p) (fun P => P.Shape) (z.String.val) (suT z)) (fun ρ => ρ.1.Panel ρ.2) (z.panel) (rfl)) (fun ρ => ρ.1.1.Shape) (R.val) ((by apply eqU;intro j q h;exact (suT z) ▸ mapH_rep (pfU (pfU h)) (fun P:Production=>P.Shape)))) (fun ρ => ρ.1.1.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pfU (pfU (pfU h))) (psU h)))) (p)) (fun ρ => ρ.1.1.1.1.1.Port ρ.2) (z.cfg.atlas p) ((by apply eqU;intro j q h;exact (z.clR (pfU (pfU (pfU (pfU (zfU h))))) (zsU h)).2.2.2.1))) (fun ρ => ρ.1.1.1.1.1.1.Trial ρ.2 ρ.1.1.2 ρ.1.1.1.1.2.Seats) (D) (rfl)) (fun ρ => ρ.1.1.1.1.1.1.1.Shape) (U.val) ((by apply eqU;intro j q h;exact sh117 (pfU (pfU (pfU (pfU (zfU (pfU (pfU h)))))))))) (fun ρ => ρ.1.1.1.1.1.2.Hom ρ.2) (g) ((by apply eqU;intro j q h;exact viT (R:=R) (S:=U) (pfU (pfU (pfU (pfU (zfU (pfU (pfU (pfU h)))))))) (psU (pfU (zfU (pfU (pfU (pfU h)))))) (psU h)))) (I)) (fun ρ => FQ.Voice ρ.1.1.2) (s) ((by apply eqU;intro j q h;exact vce117 (R:=U) (pfU (pfU (pfU (pfU (zfU (pfU (pfU (pfU (pfU (zfU h)))))))))) (psU (pfU (zfU h)))))) (fun ρ => ρ.1.1.1.1.1.1.1.1.1.1.1.BandRead ρ.1.1.1.1.1.1.1.1.1.2.Seats ρ.1.2 ρ.2) (f) ((by apply eqU;intro j q h;exact luR (pfU (pfU (zfU (pfU (pfU (pfU (pfU (zfU (pfU h))))))))) (psU (pfU (zfU (pfU h)))) (psU h) (zsU (pfU h))))) (fun ρ => ρ.1.1.1.1.1.2.c.Vec ρ.1.1.2) (fun ρ => ρ.1.1.1.1.1.2.val (ρ.1.1.1.1.1.1.1.1.1.1.1.1.audibleTapes ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)) (by refine (z.cv117 D I).trans ?_;apply eqU;intro j q h;exact mapH_rep (Lift.rep_map₂ Prod.mk (pfU (pfU (zfU (pfU (pfU h))))) (zsU (pfU (pfU h)))) (fun t=>t.1.2.c.Vec t.2)))
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {z:Run}{p:HPrime}
section
variable {j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R U:z.feed.sig.Wire}{u v:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 {D:z.specimen p x}{d:∀ i,(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 {I:NSA.Obj.{0}}{J:Sample→Type}{r:z.Horn U}{b:∀ i,FQ.Voice (v i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)(hd:Rep j D d)
 (hv:Rep j U.val v)(hr:Rep j r b)(hi:Rep j I J)
include hw
include hv hr hi
include hq hu hy hd
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
private lemma pig121 {g:z.Via R U}{G:∀ i,(u i).Hom (v i)}(hg:Rep j g G)
   {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
   (hf:Rep j f F):
   Rep j (z.pigment D g f) (fun i=>(d i).val ((w i).1.1.audibleTapes (y i) (G i) (F i))):=by
 have hp:=(cbT hw).1
 have hc:=z.clR hp hq
 have h₁:=aR117 (fun t=>t.1.1.Shape) hw hu
 have hx:=aR117 (fun t=>t.1.1.1.Ore t.2) h₁ hy
 have he:=aR117 (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hd' :=aR117 (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 have h₂:=aR117 (fun t=>t.1.1.1.1.1.1.1.Shape) hd' hv
 have h₃:=aR117 (fun t=>t.1.1.1.1.1.2.Hom t.2) h₂ hg
 have h₄:=aR117 (fun t=>FQ.Voice t.1.1.2) (Lift.rep_map₂ Prod.mk h₃ hi) hr
 have h₅:=aR117 (fun t=>t.1.1.1.1.1.1.1.1.1.1.1.BandRead t.1.1.1.1.1.1.1.1.1.2.Seats t.1.2 t.2) h₄ hf
 have hD:=cll hw hq hu hy hd
 have hv' :Rep j (z.cfg.vec (z.cell D) I) (fun i=>(d i).c.Vec (J i)):=by
   apply tTL117
   · exact pM117 (pM117 (z.bas hp hq).1 hD) hi
   · rfl
 have h:=rBy117 h₅ (fun t=>t.1.1.1.1.1.2.c.Vec t.1.1.2)
   (fun t=>t.1.1.1.1.1.2.val (t.1.1.1.1.1.1.1.1.1.1.1.1.audibleTapes t.1.1.1.1.1.1.1.1.2 t.1.1.1.2 t.2)) hv'
 exact h
end

end
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable [PrismAPI] {z:Run}{p:HPrime}
section
variable {j:J117}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R U:z.feed.sig.Wire}{u v:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 {I:NSA.Obj.{0}}{J:Sample→Type}{r:z.Horn U}{b:∀ i,FQ.Voice (v i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)
 (hv:Rep j U.val v)(hr:Rep j r b)(hi:Rep j I J)

include hw hq hu hy hv hr hi
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private lemma all117 {g:z.Via R U}{G:∀ i,(u i).Hom (v i)}(hg:Rep j g G)
 {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
 {X:z.cfg.Land p I}{V:∀i,(chA (w i).1.1 (q i)).Land (J i)}
 {s:z.Horn R}{S:∀i,Voice (u i)}{a:z.Call s}{A:∀i,(w i).1.1.frame.Cmd (S i)}
 (hf:Rep j f F)(hx:Rep j X V)(hs:Rep j s S)(ha:Rep j a A):
 Tr j (∀D:z.specimen p x,z.Sees D a→Params.Land.Holds X (z.pigment D g f))
 (fun i=>∀D:(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats,
  D.Sees (A i)→ D.val ((w i).1.1.audibleTapes (y i) (G i) (F i))∈V i D.c):=by
 refine tr_all _ _ _ _ (samples122 hw hq hu hy) ?_
 intro D r d k
 have W:=hw.reidx r
 have Q:=hq.reidx r
 have H:=hi.reidx r
 have T:=hu.reidx r
 have Y:=hy.reidx r
 have e:=pig121 W Q T Y k (hv.reidx r) (hr.reidx r) H (hg.reidx r) (hf.reidx r)
 have c:=cll W Q T Y k
 exact tr_arrow _ _ _ _ (sees121 W Q T Y k (hs.reidx r) (ha.reidx r))
   (held117 (cbT W).1 Q H c (hx.reidx r) e)
end

end
section
variable [z.toPlayhouse.OffBook] [fin : HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {a : z.Call r} {f : z.Lineup I s} {g : z.Via R U}
    (e : z.Relay g a (z.siren f X))
include hp h e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma relay_sees (D : z.specimen p x) (saw : z.Sees D a) :
    (Square.Params.Land.Holds X (z.pigment D g f)) := by
 obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,u₀⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) u₀).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (u₀.reidx rr1)).exists_rep x
 obtain ⟨rr3,tV,V⟩:=(sh117 (((P.reidx rr0).reidx rr1).reidx rr2)).exists_rep U.val
 obtain ⟨rr4,tG,G⟩:=(viT (R:=R) (S:=U) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((u₀.reidx rr1).reidx rr2).reidx rr3) V).exists_rep g
 obtain ⟨rr5,tH,H⟩:=(rep_std rr4.stage (Type)).exists_rep I
 obtain ⟨rr6,tC,C⟩:=(vce117 (R:=U) ((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5) ((V.reidx rr4).reidx rr5)).exists_rep s
 obtain ⟨rr7,tF,F⟩:=(luR (((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6) (((V.reidx rr4).reidx rr5).reidx rr6) C (H.reidx rr6)).exists_rep f
 obtain ⟨rr8,tX,X⟩:=(land117 ((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) ((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) ((H.reidx rr6).reidx rr7)).exists_rep X
 obtain ⟨rr9,tT,T⟩:=(call117 (R:=R) (r:=r) (((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) ((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) (((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8)).exists_rep a
 obtain ⟨rr10,tD,D⟩:=(samples122 ((((((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) ((((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) (((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) (((((((Y.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9)).exists_rep D
 obtain ⟨rr11,tM,M⟩:=(rep_FintObj (((((H.reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)).exists_rep (HIdx.classical I).idxFin
 have W:=((((((((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have P:=((((((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have Q:=((((((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have B:=((((((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have Y:=(((((((((Y.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have H:=((((((H.reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have U:=(((((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have D:=(D.reidx rr11)
 have F:=((((F.reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have V:=((((((((V.reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have C:=(((((C.reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have X:=(((X.reidx rr9).reidx rr10).reidx rr11)
 have T:=((T.reidx rr10).reidx rr11)
 have G:=(((((((G.reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have i₀:=siren121 W Q V C H M F X
 have er:=(relay121 P U B V C G T i₀).mp e
 have sc:=(rep_truth (mapH_rep P (fun t=>Score t.theater.P t.K0))).mp z.score
 have pn:=(hasR P Q).mp hp
 have le:=(low117 P Q H X).mp h
 have c:=cll W Q U Y D
 have v:=pig121 W Q U Y D V C H G F
 apply (held117 P Q H c X v).mpr
 filter_upwards [er,sc,pn,le,(sees121 W Q U Y D B T).mp saw] with i e' s' p' l' h'
 letI:=tM i
 letI:=s'.laws
 exact Production.Relay.sees p' l' e' _ h'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma relay_free (b : z.Call r)
    (read : ∀ D : z.specimen p x,z.Sees D b → (Square.Params.Land.Holds X (z.pigment D g f))) :
    z.Bonus p x b a := by
 obtain ⟨j,w,q,W,Q⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT W).1
 obtain ⟨rr0,tU,u₀⟩:=(sh117 P).exists_rep R.val
 obtain ⟨rr1,tB,B⟩:=(vce117 (R:=R) (P.reidx rr0) u₀).exists_rep r
 obtain ⟨rr2,tY,Y⟩:=(poT (R:=R) ((P.reidx rr0).reidx rr1) (u₀.reidx rr1)).exists_rep x
 obtain ⟨rr3,tV,V⟩:=(sh117 (((P.reidx rr0).reidx rr1).reidx rr2)).exists_rep U.val
 obtain ⟨rr4,tG,G⟩:=(viT (R:=R) (S:=U) ((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3) (((u₀.reidx rr1).reidx rr2).reidx rr3) V).exists_rep g
 obtain ⟨rr5,tH,H⟩:=(rep_std rr4.stage (Type)).exists_rep I
 obtain ⟨rr6,tC,C⟩:=(vce117 (R:=U) ((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5) ((V.reidx rr4).reidx rr5)).exists_rep s
 obtain ⟨rr7,tF,F⟩:=(luR (((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6) (((V.reidx rr4).reidx rr5).reidx rr6) C (H.reidx rr6)).exists_rep f
 obtain ⟨rr8,tX,X⟩:=(land117 ((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) ((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7) ((H.reidx rr6).reidx rr7)).exists_rep X
 obtain ⟨rr9,tT,T⟩:=(call117 (R:=R) (r:=r) (((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) ((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8) (((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8)).exists_rep a
 obtain ⟨rr10,tL,L⟩:=(call117 (R:=R) (r:=r) ((((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) (((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9) ((((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9)).exists_rep b
 obtain ⟨rr11,tM,M⟩:=(rep_FintObj (((((H.reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10)).exists_rep (HIdx.classical I).idxFin
 have W:=((((((((((((W.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have P:=((((((((((((P.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have Q:=((((((((((((Q.reidx rr0).reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have B:=((((((((((B.reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have Y:=(((((((((Y.reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have H:=((((((H.reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have U:=(((((((((((u₀.reidx rr1).reidx rr2).reidx rr3).reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have F:=((((F.reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have V:=((((((((V.reidx rr4).reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have C:=(((((C.reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have X:=(((X.reidx rr9).reidx rr10).reidx rr11)
 have T:=((T.reidx rr10).reidx rr11)
 have L:=(L.reidx rr11)
 have G:=(((((((G.reidx rr5).reidx rr6).reidx rr7).reidx rr8).reidx rr9).reidx rr10).reidx rr11)
 have i₀:=siren121 W Q V C H M F X
 have er:=(relay121 P U B V C G T i₀).mp e
 have sc:=(rep_truth (mapH_rep P (fun t=>Score t.theater.P t.K0))).mp z.score
 have pn:=(hasR P Q).mp hp
 have le:=(low117 P Q H X).mp h
 apply (bonus121 P Q U B Y L T).mpr
 have u:=(all117 W Q U Y V C H G F X B L).mp read
 filter_upwards [er,sc,pn,le,u] with i e' s' p' l' h'
 letI:=tM i
 letI:=s'.laws
 exact Production.Relay.free p' l' e' _ h'
end
variable {z} {o : Obs z.G}
namespace Session
variable (b : z.Session p o)
def filter : Filter (z.specimen p b.load) where
  sets := {U | ∃ a,z.Valid a ∧ b.Silent a ∧
    ∀ D,z.Sees D a → D ∈ U}
  univ_sets := ⟨0,FQ.Input.valid_zero,b.silent_zero,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨a,v,s,h⟩ l
    exact ⟨a,v,s,fun D hd => l (h D hd)⟩
  inter_sets := by
    rintro _ _ ⟨a,v,s,h⟩ ⟨u,w,t,k⟩
    refine ⟨a+u,v.add w,(b.silent_add v w).mpr ⟨s,t⟩,fun D hd => ?_⟩
    rw [sees_add] at hd
    exact ⟨h D hd.1,k D hd.2⟩
lemma sees_silent {a} (v : z.Valid a) (s : b.Silent a) :
    ∀ᶠ D in b.filter,z.Sees D a :=
  ⟨a,v,s,fun _ => id⟩
variable {b} [z.toPlayhouse.OffBook]
set_option synthInstance.maxSize 2048 in
lemma Access.truth [HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {d : z.Session p o} {g} (k : b.Access d g)
    (f : z.Lineup I d.horn) :
    ((z.lock d.load f X).contains (d.pin)) ↔
      ∀ᶠ D in b.filter,(Square.Params.Land.Holds X (z.pigment D g f)) := by
  obtain ⟨a,v,e,s⟩ := k.listen (z.valid_siren f X)
  change d.Silent _ ↔ _
  rw [← s]
  refine ⟨fun quiet => (b.sees_silent v quiet).mono (z.relay_sees hp h e),?_⟩
  rintro ⟨u,w,t,read⟩
  exact z.bonus hp b.cued w v (z.relay_free hp h e u read) t
end Session
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Deadweight
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable (z : Run)
def rangeLog (x : (fixed Real)) : (fixed Real) := z.n * (x - z.fold)
variable {R : z.feed.sig.Wire} {r : z.Horn R} {I : NSA.Obj.{0}}
structure Laden (x : z.Pool R) (f : z.Lineup I r) : Prop extends z.Cued x r where
  focus : z.Focus x f (z.rangeLog z.master)
  mass : z.G.Mod (z.cfg.multiple I)
  weight : (z.rc x).dim = z.base.unit * (z.G.res (z.cfg.multiple I) * z.G.res z.master)
private lemma size117 {x y:Hy ℝ} (h:Much x 1 y):Grow y x 1:=
 Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much h).abs_lt.le
private lemma bar117:z.G.Mod z.bar:=by
 rw[z.facts.1]
 have v:StageSize.R≤SlackS 600000000 :=
  (QS_strictMono.monotone (by decide:300000000≤509999999)).trans
    ((QS_cmp _).1.change ((size117 (Q_Slack_gap _)).change (SlackS_cmp _).2))
 have q:SlackS 600000000≤EjS 17:=by
  have h:=(Slack_growth 600000000).2.2.1
  rw [Slack_zero,←Ej_zero] at h
  exact (SlackS_cmp _).1.change ((Grow.base_of_le (by
    rw [abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 17))]
    exact h.trans (Ej_trigger 17).1)).change (EjS_cmp _).2)
 exact v.trans (q.trans z.v.range.1)
lemma full_mod : z.G.Mod z.master := (z.bar117).pow 2
private theorem mod2117:z.G.Mod (2*z.bar):=(z.G.mod_std 2).mul z.bar117
section
variable [z.toPlayhouse.OffBook]
private lemma gap117:Much z.G.v 1 z.fader:=by
 rw [z.weather.1]
 exact fun e=>Ej_gap (by decide:50<75) (e.change (Grow.change (Scale.le_def.mp z.v.range.2) (EjS_cmp 50).1))
omit [z.toPlayhouse.OffBook] in
private lemma n117:0<(z.n:Hy ℝ):=z.facts.2.1.symm ▸ Q_pos _
private lemma fad117:2≤z.fader:=by rw [z.weather.1];exact Ej_two_le _
private lemma fold117:2≤(z.n:Hy ℝ)*z.fold:=by
 have p:0<z.fader:=zero_lt_two.trans_le z.fad117
 have q:0≤z.tix:=by rw[z.weather.2.2.2.2];exact sq_nonneg _
 exact (z.fad117.trans (le_self_pow₀ (one_le_two.trans z.fad117) (by decide:10≠0))).trans
   ((le_add_of_nonneg_left q).trans z.fold_covers)
private lemma fsmall117:z.fold≤z.master:=by
 rw[z.weather.2.2.1,Playhouse.master,z.facts.1,inv_pow]
 exact (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans z.fad117))).trans
  (one_le_pow₀ (one_le_two.trans StageSize.R.two_le))
private lemma t117 {x:Hy ℝ} (p:0<x) (h:z.fader≤x):z.G.Tiny x⁻¹:=by
 intro k
 apply z.gap117
 have v:=Grow.mul k (Grow.refl x)
 rw[one_mul,inv_mul_cancel₀ p.ne'] at v
 exact (Grow.of_abs_le ((abs_of_pos (zero_lt_two.trans_le z.fad117)).le.trans (h.trans (le_abs_self _)))).trans v
private lemma invn117:z.G.Tiny (z.n:Hy ℝ)⁻¹:=by
 apply z.t117 z.n117
 rw [z.weather.1,z.facts.2.1]
 have q:=((Grow.base_of_le le_rfl).trans_much (Ej_trigger 75).2.2).abs_lt
 rw [abs_of_pos (Q_pos _)] at q
 exact ((le_abs_self _).trans q.le).trans (Q_strictMono (by decide:510000001<1000000000)).le
private lemma tf117:z.G.Tiny z.fold:=by
 rw [z.weather.2.2.1,inv_pow]
 have p:=zero_lt_two.trans_le z.fad117
 exact z.t117 (pow_pos p _) (le_self_pow₀ (one_le_two.trans z.fad117) (by decide))
end
private lemma err117 {g F L a b m d e f:Hy ℝ}
  (h:AlmostEq g F (a+b)) (s:AlmostEq g F d) (p:AlmostEq g (F-L) m)
  (u:AlmostEq g e 0) (v:AlmostEq g f 0) (x : m ≤ b + e) (y : d ≤ m + a + f):AlmostEq g L a:=by
 have l:=p.le.trans ((AlmostLE.of_le x).trans ((AlmostEq.refl b).add u).le)
 rw[add_zero] at l
 have r:=s.le.trans ((AlmostLE.of_le y).trans ((p.symm.add (AlmostEq.refl a)).add v).le)
 rw[add_zero] at r
 have k:=l.add h.symm.le
 apply AlmostLE.antisymm
 · unfold AlmostLE at r ⊢
   rwa [show F-(F-L+a)=L-a by ring] at r
 · unfold AlmostLE at k ⊢
   rwa [show F-L+(a+b)-(b+F)=a-L by ring] at k

variable {x : z.Pool R} {f : z.Lineup I r} {p : HPrime}
lemma cargo (h : z.Laden x f) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.heard x (Knobs.id (K := z.feed.knobs) R)) (z.strings * (z.cfg.multiple I * z.master))) := by
  refine AlmostEq.trans (AlmostEq.symm (z.size_image h.toFeed (Knobs.id (K:=z.feed.knobs) R))) ?_
  rw [Zone.image_id,h.weight,←Scale.res_mul h.mass z.full_mod,z.unit,
      ←Scale.res_mul z.strings_spec.2.2 (h.mass.mul z.full_mod)]
  exact AlmostEq.symm (Scale.res_approx (z.strings_spec.2.2.mul (h.mass.mul z.full_mod)))
variable [PrismAPI] [HFinite I]
set_option synthInstance.maxSize 2048 in
lemma weight_flood (h : z.Laden x f) (hp : z.cfg.Has p) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((z.flood p x).dim.val) (z.strings * z.cfg.vol (I := I) (p := p) z.cfg.sea z.cfg.earth)) := by
  refine AlmostEq.trans ?_ (AlmostEq.mul_left (AlmostEq.symm (z.cfg.vol_all hp h.mass)) z.strings_spec.2.2)
  have d : 2*z.base.B = z.G.res (2*z.bar) := by
    unfold Params.B
    have two : z.G.Mod 2 := z.G.mod_std 2
    rw [Scale.res_mul two z.bar117,Scale.res_ofNat]


  have m := z.mod2117
  rw [flood,Chassis.red₂,z.base.Q.dim_red_pos hp,h.weight,d,mul_left_comm,z.unit,
    ←Scale.res_mul h.mass z.full_mod,←Scale.res_mul m (h.mass.mul z.full_mod),
    ←Scale.res_mul z.strings_spec.2.2 (m.mul (h.mass.mul z.full_mod))]
  exact AlmostEq.symm (Scale.res_approx (z.strings_spec.2.2.mul (m.mul (h.mass.mul z.full_mod))))
variable [z.toPlayhouse.OffBook]
lemma lock_sea (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.sea (p := p)) = ⊥ := by
  rw [← z.cfg.crates_master]
  apply z.lock_digit hp h.toCued h.focus le_rfl
  have l : z.master ≤ z.cfg.fare p (z.cfg.countMaster p) := (z.cfg.fare_step ..).1
  apply le_trans _ (mul_le_mul_of_nonneg_left l z.n117.le)
  rw [rangeLog,mul_sub]
  linarith only [z.fold117]
omit [PrismAPI] [HFinite I] in
set_option synthInstance.maxSize 2048 in
private lemma lower_err (h : z.Laden x f) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (2*z.bar * ((z.rangeLog z.master + 8)*(z.strings * z.cfg.multiple I / z.n) - z.heard x (Knobs.id (K := z.feed.knobs) R))) 0) := by
  have b := z.mod2117
  have g : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((z.rangeLog z.master + 8)/z.n) z.master) := by
    rw [add_div,rangeLog,mul_div_cancel_left₀ _ z.n117.ne']
    change z.G.Tiny (z.master-z.fold+8/(z.n:Hy ℝ)-z.master)
    rw [show z.master-z.fold+8/(z.n:Hy ℝ)-z.master=(z.n:Hy ℝ)⁻¹*8-z.fold by ring]
    exact (z.invn117.mul_mod (z.G.mod_std 8)).sub z.tf117
  have k := AlmostEq.mul_left (AlmostEq.mul_left g h.mass) z.strings_spec.2.2
  rw [←mul_div_assoc,mul_comm (z.rangeLog z.master + 8),mul_div_assoc,mul_assoc z.strings]
  change z.G.Tiny (2*z.bar * (z.strings * (z.cfg.multiple I * ((z.rangeLog z.master + 8)/(z.n:Hy ℝ))) -
    z.heard x (Knobs.id (K:=z.feed.knobs) R)) - 0)
  rw [sub_zero,mul_comm (2*z.bar)]
  exact Scale.Tiny.mul_mod (AlmostEq.trans k (AlmostEq.symm (z.cargo h))) b
variable [Spectrum.WAPI] (g : Provisions z.p)
include g
open Params
set_option synthInstance.maxSize 2048 in
lemma weight_lock (h : z.Laden x f) (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (hX : z.cfg.sea ≤ X) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((z.lock x f X).dim.val) (z.strings * z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))) := by
  have t := z.weight_flood h hp
  rw [← z.cfg.vol_add link_rect (le_inf hX Land.sea_earth) inf_le_right,
      z.cfg.vol_inf,mul_add] at t
  have e : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (2*z.bar * (8 * (z.strings * z.cfg.multiple I / z.n))) 0) := by
    change z.G.Tiny (2*z.bar*(8*(z.strings*z.cfg.multiple I/(z.n:Hy ℝ)))-0)
    rw [sub_zero,show 2*z.bar*(8*(z.strings*z.cfg.multiple I/(z.n:Hy ℝ)))=
        (z.n:Hy ℝ)⁻¹*(2*z.bar*(8*(z.strings*z.cfg.multiple I))) by ring]
    exact z.invn117.mul_mod (z.mod2117.mul ((z.G.mod_std 8).mul (z.strings_spec.2.2.mul h.mass)))
  have r : 0 ≤ z.rangeLog z.master := mul_nonneg z.n117.le (sub_nonneg.mpr z.fsmall117)
  have price (Y : z.cfg.Land p I) :
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((z.flood p x).dim - (z.lock x f Y).dim).val) (z.meter p x (z.siren f Y))) :=
    z.muted_meter hp h.toCued (z.valid_siren ..)
  have b := price z.cfg.sea
  rw [z.lock_sea h hp,Zone.dim_bot,sub_zero] at b
  have u:=price X
  rw [Scale.R.val_sub] at u
  exact err117 t b u e (z.lower_err h) (z.lock_meter g r h.focus hp hX).1 (z.lock_meter g r h.focus hp hX).2
lemma lock_earth (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.earth (p := p)) = z.flood p x := by
  refine Zone.eq_of_le_of_dim_ge (z.lock_le h.toCued ..) ?_
  have d := z.weight_lock g h hp Land.sea_earth
  rw [inf_idem] at d
  exact Scale.R.eq_iff.mpr (AlmostEq.trans (z.weight_flood h hp) (AlmostEq.symm d)) |>.le
end Run
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
