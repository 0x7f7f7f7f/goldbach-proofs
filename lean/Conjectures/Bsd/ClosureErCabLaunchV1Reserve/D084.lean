import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D083
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB108
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→B):Hy B :=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→A}
    (h:Rep j s a) (f:A→B):Rep j (mapH s f) (fun i=>f (a i)):=by
  apply rep_hy.mpr
  rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mapH_comp (s:Hy A) (f:A→B) (g:B→C) :
    mapH (mapH s f) g = mapH s (fun i=>g (f i)):=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=>g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id = s:=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=>b) = std b:=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=>b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F) : ∃ z:Hy (Sigma F), mapH z Sigma.fst = s ∧
      ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→Sigma F),
        Rep j z a ∧ Rep j x (fun i=>(a i).2):=by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨r,y,hy⟩ := h₁.exists_rep x
  let p:ShelfModel.Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F):Hy (Sigma F) :=
  (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mapH s F) (g:A→C) :
    mapH (pairH s F x e) (fun p=>g p.1) = mapH s g:=by
  rw [← mapH_comp _ Sigma.fst g]
  exact congrArg (fun q=>mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→Type v) (f:∀ a, F a)
    {I:Obj.{v}} (e:I = mapH s F):I:=by
  have h : ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→A),
      Rep j s a ∧ Rep j x (fun i=>f (a i)):=by
    obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
    have h₀:Rep j s a:=rep_hy.mpr h.symm
    have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h₀ F
    obtain ⟨x,hx⟩ := h₁.exists_represented (fun i=>f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A × B) :=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→C) :
    mapH (zipH x y) (fun p=>f p.1) = mapH x f:=by
  obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mapH zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private theorem cutH_exists (s:Hy A) (P:A→Prop)
    (h:mapH s P = std True) : ∃ z:Hy (Subtype P), mapH z Subtype.val = s:=by
  obtain ⟨j,a,ha⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr ha.symm
  have ht:Rep j (std True) (fun i=>P (a i)):=h ▸ mapH_rep hs P
  have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
  obtain ⟨r,_,hr⟩ := reindex_of_eventually (p:=fun i=>P (a i)) (he.mono fun _ e=>of_eq_true e)
  let b:ShelfModel.Sample→Subtype P:=fun i=>⟨a (r i),hr i⟩
  exact ⟨germ r.stage b,payload_inj ((mapH_rep (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
private def cutH (s:Hy A) (P:A→Prop) (h:mapH s P = std True):Hy (Subtype P) :=
  (cutH_exists s P h).choose
private theorem mapH_cut (s:Hy A) (P:A→Prop) (h:mapH s P = std True) (f:A→C) :
    mapH (cutH s P h) (fun a=>f a.val) = mapH s f:=by
  rw [← mapH_comp _ Subtype.val f]
  exact congrArg (fun q=>mapH q f) (cutH_exists s P h).choose_spec
private def valH (s:Hy A) (f:A→GermKit.D.{v}) {I:Obj.{v}}
    (e:I = mapH s (fun i=>(f i).type)):I :=
  readH s (fun i=>(f i).type) (fun i=>(f i).val) e
private def tyH (s:Hy A) (F:A→Type v):Obj.{v}:=mapH s F
private theorem read108 {s:Hy A} (F:A→Type v) (f:∀ a, F a)
    {I:Obj.{v}} (e:I = mapH s F)
    {j:ShelfModel.Stage} {a:ShelfModel.Sample→A} (h:Rep j s a) :
    Rep j (readH s F f e) (fun i=>f (a i)):=by
  have d : ∃ k, ∃ b:ShelfModel.Sample→A, Rep k s b ∧
      Rep k (readH s F f e) (fun i=>f (b i)):=by
    have hex : ∃ x:I, ∃ k, ∃ b:ShelfModel.Sample→A, Rep k s b ∧
        Rep k x (fun i=>f (b i)):=by
      have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h F
      obtain ⟨x,hx⟩ := hi.exists_represented (fun i=>f (a i))
      exact ⟨x,j,a,h,hx⟩
    exact hex.choose_spec
  obtain ⟨k,b,hb,hf⟩ := d
  refine Eq.trans hf ?_
  change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b) =
    GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
  rw [← rep_hy.mp hb, ← rep_hy.mp h]
private theorem legalVal108 (s:Hy A) (F:A→Type) {I:Obj.{0}} {J:Obj.{v}} (e:I=mapH s F)
    (f:Sigma F→GermKit.D.{v}) {d:∀ x:I,J=mapH (pairH s F x e) (fun q=>(f q).type)}:
    Legal (fun x:I=>valH (pairH s F x e) f (d x)):=by
  classical
  let g:=fun a (t:GermKit.D.{0})=>if h:t.type=F a then f ⟨a,cast h t.val⟩ else ⟨PUnit.{v+1},PUnit.unit⟩
  refine legal_fun fun K x u=>?_
  change IsInternal (fun i=>ibox (valH (pairH s F (x i) e) f (d (x i))))
  convert (Lift.plot_map₂ g (legal_auto s K) (plot_ibox u)).internal using 1
  funext i
  obtain ⟨r,j,b,hb,hx⟩:=(pairH_exists s F (x i) e).choose_spec
  have m:Rep j s (fun i=>(b i).1):=r ▸ mapH_rep hb Sigma.fst
  have y:=read108 (fun q=>(f q).type) (fun q=>(f q).val) (d (x i)) hb
  apply ((rep_ibox y.type y).eq_iff (Lift.rep_map₂ g m (rep_ibox hx.type hx))).mpr
  exact Filter.Eventually.of_forall fun i=>by simp [g]
private theorem lc108 {I J:Obj.{0}} (h:I=J):Legal (fun x:I=>(h ▸ x:J)):=by
  subst J
  exact legal_fun fun _ _ t=>t
end
end WdB108
open WdB108
noncomputable section
namespace OAI.NumberTheory
-- OAI.NumberTheory.EllipticRank.ANG.Enable
namespace EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Ctx)
open LEX.Env Filter
open scoped NumberField
variable {k:Sector ι} {f:Face ι} {m:ℕ} [NeZero m]
lemma rangeLog_zmod {α:Type} [Nonempty α] (x:α→ZMod m) :
    Config.rangeLog x ≤ Real.log m:=by
  apply Real.log_le_log (by exact_mod_cast (Nat.card_pos (α:=Set.range x)))
  have h:=Nat.card_le_card_of_injective (α:=Set.range x) _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] at h
  exact_mod_cast h
omit [NeZero m] in
private lemma recover {S:Scene} {K:Type} [Field K] [NumberField K]
    {C:Config.Costs S K} {kit:Kit C} (c:Ctx kit.flow)
    (a:Wind.Chart S ι) (s:Split k f)
    (x:c.Ω→ZMod m) (y:c.Ω→ZMod m × ZMod m)
    (L:Hue a (rigSt c) s.l (Prod.fst ∘ y))
    (R:Hue a (rigSt c) s.r (Prod.snd ∘ y))
    (v:Option (FinPlace K)) (u d:ℝ) (T:Test (ports S v) c.Ω) :
    let z:=x - Prod.fst ∘ y - Prod.snd ∘ y
    c.Q v (fun _=>u) (T + .exact d x + .exact d z + .exact d y)
      ≤ c.Q v (fun _=>u) (T + .exact d x + .exact d z):=by
  intro z
  rw [add_assoc T, add_comm T, add_right_comm _ T,
      ← widen_exact d x, ← widen_exact d z, ← widen_exact d y, ← map_add, ← map_add]
  apply vertical c a
  intro b be h hold r mr
  replace be:b.x = rigSt c:=be
  rw [← be] at L R
  simp at mr
  subst r
  let p:=(d-u) • coord (ι:=ι) none
  change ANG.Knows b h a y p
  have hx:ANG.Knows b h a x p:=hold (.exact d x) (by simp)
  have hz:ANG.Knows b h a z p:=hold (.exact d z) (by simp)
  have sum:ANG.Knows b h a (Prod.fst ∘ y + Prod.snd ∘ y) p:=by
    rw [show Prod.fst ∘ y + Prod.snd ∘ y = x - z by unfold z; abel]
    exact (hx.fetch₂ hz fun _ _=>congrArg₂ (·-·)).weaken (by simp)
  have low:=Offer.pivot L R f s.ne (fun _ t=>s.low t)
    (fun z m=>(mem_side_neg z).mp (s.high m)) sum
  refine (low.fetch₂ sum ?_).weaken (by simp)
  intro i j e t
  apply Prod.ext e
  exact add_left_cancel ((congrArg (· + (y i).2) e.symm).trans t)
namespace Split
variable (s:Split k f) {x:E.Ω→ZMod m}
lemma enabled (t:Typed k x):Enabled (E:=E.lex) (s.kind m:E.lex.Kind) x:=by
  refine ⟨t.on_, ?_⟩
  intro n name h
  let a:=Key.mk (E:=E.lex) n (s.kind m:E.lex.Kind) name
  let y:E.Ω→ZMod m × ZMod m:=a.pad
  have ht:Typed k (a.arg:E.Ω→ZMod m):=h.2.1.symm ▸ t
  have left (c:E.lex.Chart) (mem:Spot.key a ∈ c) :
      Hue E.a (gallery c) s.l (Prod.fst ∘ (y ∘ c.emb)) :=
    (hue_spot (k:=s.l) (F:=E.lex) (p := .key a) E.a mem
      (Prod.fst (α:=ZMod m) (β:=ZMod m))).mpr (pad_l E (s.kind m))
  have right (c:E.lex.Chart) (mem:Spot.key a ∈ c) :
      Hue E.a (gallery c) s.r (Prod.snd ∘ (y ∘ c.emb)) :=
    (hue_spot (k:=s.r) (F:=E.lex) (p := .key a) E.a mem
      (Prod.snd (α:=ZMod m) (β:=ZMod m))).mpr (pad_r E (s.kind m))
  refine ⟨?_,pad_ht E (s.kind m),?_,fun c _ mem =>
    recover c.ctx E.a s (a.arg ∘ c.emb) (y ∘ c.emb)
      (left c mem) (right c mem)⟩
  · rw [h.2.1]; exact h.1
  intro c use mem
  let z:c.ctx.Ω→ZMod m:=a.res ∘ c.emb
  have g:Hue E.a (gallery c) k z :=
    ((ht.every use).sub ((left c mem).mono s.l_le)).sub ((right c mem).mono s.r_le)
  apply le_trans _ (s.budget E m)
  change c.ctx.ent z ≤ _
  rw [Kit.ent_eq]
  exact g.capacity.trans (mul_le_mul_of_nonneg_left (rangeLog_zmod z) MeasureTheory.measureReal_nonneg)
end Split
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Cutout
namespace EllipticRank.Casting
open RankCircuits Square
open Gate DeskTheory Frost
namespace Scenery
variable (z:Scenery) {r:Shard}
abbrev entrance (b:(z.Duo r).Label) (j):=z.album b (.inl j)
abbrev encore (b:(z.Duo r).Label):=z.album b (.inr 0)
end Scenery
namespace Flyer
variable {z:Scenery} {f:Flyer z} {r:Shard}
variable [PrismAPI]
lemma encore_cut {α} {d:Desk z.theater.P α} {b:α→(z.Duo r).Label}
    (h:(z.shade f.s).check d (f.flicker ∘ b)) (k:d.Vanish (z.entrance ∘ b)) :
    (z.shade f.s).check d (fun u=>z.sing (z.encore (b u))):=by
  let m:=z.shade (r:=r) f.s
  have a:m.check d (fun u => ∑ j, z.play (f.A j) (z.sing (z.entrance (b u) j))) :=
    m.vanish (k.comp fun x => ∑ j, z.play (f.A j) (z.sing (x j)))
  exact sub_add_cancel (fun u=>z.sing (z.encore (b u))) _ ▸ m.add h a
namespace Released
variable {p:z.Demo r} (h:f.Released p)
include h
omit [PrismAPI] in
lemma whole :
    Function.Injective (fun u=>(z.entrance (p.signal u), z.encore (p.signal u))):=by
  intro a b e
  apply p.inj
  apply z.album_injective
  funext i
  rcases i with j|j
  · exact congrFun (congrArg Prod.fst e) j
  by_cases l:j = 0
  · subst j; exact congrArg Prod.snd e
  · have c:f.span (.inr j) = 0:=ite_eq_right l
    rw [h.zero c,h.zero c]
lemma shortfall [Spectrum.WAPI] [Laws z.theater.P]
    (curtain:z.Curtained) (t:f.s.t ≤ z.N) (y:f.y ≤ f.s.t * f.s.ell) :
    z.theater.Pe r p ≤ p.desk.2.H (z.entrance ∘ p.signal) / z.stage.E r + 1/z.n:=by
  let b:=z.entrance ∘ p.signal
  let c:=z.encore ∘ p.signal
  obtain ⟨d,_,k,-⟩ := Grading.reveal p.desk.2 b
  change p.desk.2.e / z.stage.E r ≤ _
  rw [← sub_le_iff_le_add',← sub_div,← k.e]
  have a:d.e ≤ d.H b + d.H c :=
    (d.H_inj h.whole).symm.trans_le (d.ctx.ent_pair_le b c)
  rw [k.trivial,zero_add] at a
  apply (div_le_div_of_nonneg_right a (z.stage.E_pos _).le).trans
  refine (z.reach_one t).quiet curtain.height (fun _ => ?_) ?_
  · apply (z.shade_sing ..).mp
    exact encore_cut (f:=f)
      ((z.shade _).carry h.flicker (k.carry.comp (f.flicker ∘ p.signal))) k.vanish
  · intro u
    have g:=h.span (.inr 0) u
    rw [show f.span (.inr 0) = f.y by simp [Flyer.span,Scenery.format]] at g
    exact g.mono (mul_le_mul_of_nonneg_left (sub_le_sub_right y _) (by positivity))
variable [Laws z.theater.P]
omit [PrismAPI] in
lemma album_cap {a} (nn:0 ≤ f.span a) :
    p.desk.2.H (fun u=>z.album (p.signal u) a) / z.stage.E r ≤ f.span a + 2/z.n:=by
  have n:(z.n:ℝ) ≠ 0:=z.stage.n_pos.ne'
  rw [← mul_div_cancel_left₀ (f.span a) n, ← add_div]
  exact (z.timbre_album h.tone a).cap (by positivity)
    fun u=>(h.span a u).mono
      (mul_le_mul_of_nonneg_left (sub_le_self _ z.fold_pos.le) (by positivity))
lemma peak [Spectrum.WAPI]
    (curtain:z.Curtained) (t:f.s.t ≤ z.N) (y:f.y ≤ f.s.t * f.s.ell)
    (nn:∀ j, 0 ≤ f.x j) :
    z.theater.Pe r p ≤ ((∑ j, f.x j) + z.pad * (2/z.n)) + 1/z.n:=by
  refine (h.shortfall curtain t y).trans (add_le_add ?_ le_rfl)
  apply (div_le_div_of_nonneg_right (subadd ..) (z.stage.E_pos _).le).trans
  rw [finsum_eq_sum_of_fintype, Finset.sum_div]
  apply (Finset.sum_le_sum (fun j _=>h.album_cap (a := .inl j) (nn j))).trans_eq
  simp [Flyer.span,Scenery.format,Finset.sum_add_distrib]
end Released
end Flyer
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Apex.Bank.Reel
noncomputable section
open scoped Classical
namespace EllipticRank.Apex
open RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
structure Reel (T:Theater S v α) (N:Lens J) (L:Desk C I G) where
  r:N.Route L
  f:I→α→P
  w:F.Slot→Row S P
abbrev Lens.win (N:Lens J) (s:N.Fine):C.Window (N.span s):=(N.x s.1).win _
abbrev Lens.screen (N:Lens J) (z:N.Zoom):C.Window (N.pan z):=(N.z z.1).win _
abbrev Edges (F:Fleet):=F.Entry→F.Slot→F.Slot→Prop
namespace Reel
variable (D:Reel T N L)
variable (u:Log S P α)
def old (i:I):T.Voice:=fun u=>(T.showAt u).value 0 (Sheet.old L D.f i)
def tone (s:N.Fine):T.Voice :=
  fun u=>helm (T.showAt u) (N.span s) (T.sw D.w s.1 u)
def share (i:I):T.Voice :=
  fun u => ∑ s ∈ OAI.NumberTheory.EllipticRank.Apex.over D.r.index i, D.tone s u
def diff (i:I):T.Voice :=
  fun u=>helm (T.showAt u) (L.U i) (D.old i u - D.share i u)
def trem (e:Edges F) (j:F.Entry):T.Voice :=
  fun u=>chord (fun s t:N.Fine=>e j s.1 t.1) (fun s=>D.tone s u)
def note (e:Edges F) (z:N.Zoom):T.Voice :=
  fun u=>helm (T.showAt u) (N.pan z) (D.trem e z.1 u)
section
omit [Fintype I]
lemma tone_fixed (s:N.Fine) :
    helm (T.showAt u) (N.span s) (D.tone s u) = D.tone s u :=
  ((T.showAt u).action 0).idempotent C (N.win s).cell _
lemma old_shape (i):D.old i u =
    helm (T.showAt u) (L.U i) ((T.showAt u).value 0 (.leaf (D.f i))) :=
  World.value_cut _ _ _ _
lemma diff_shape (i):D.diff i u = D.old i u - D.share i u:=by
  unfold diff share
  rw [old_shape,map_sub,map_sum,helm,Action.idempotent _ _ (L.win i).cell]
  congr 1
  refine Finset.sum_congr rfl (fun s h => ?_)
  obtain rfl:=mem_over.mp h
  rw [tone,helm,Action.inter _ _ (L.win _).cell (N.win s).cell,
    inter_eq_right.mpr (D.r.room s)]
end
lemma pass_full:T.Passes (Full L D.f) u ↔ ∀ i, High L.d (D.old i u):=by
  simp [Passes,Full,full,body_iff,old_shape]
lemma old_chord (j) :
    (T.showAt u).value 0 (song J L D.f j) =
      chord (edges J L j) (fun i=>D.old i u):=by
  have z:(T.showAt u).value 0 (.leaf 0) = 0:=by simp [World.value,Room.eval]
  rw [song,read_total _ _ z (World.value_add _ _)]
  exact Finset.sum_congr rfl (fun _ _=>World.value_mul _ _ _ _)
lemma pass_ask:T.Passes (Ask J L D.f) u ↔
    ∀ j, High (J.h j.1) (helm (T.showAt u) (J.Z j)
      (chord (edges J L j) (fun i=>D.old i u))):=by
  simp [Passes,-Sigma.exists,Ask,ask,body_iff,old_chord]
lemma trem_has (j) :
    D.trem J.has j u = chord (edges J L j) (fun i=>D.share i u) :=
  (chord_pull D.r.index (fun i k=>by dsimp [Stencil.has,edges]; rw [D.r.tag i,D.r.tag k])
    (fun _=>rfl)).symm
omit [Fintype I]
lemma note_part (g:J.Good) (z:N.Zoom) :
    D.note Fleet.kept z u = D.note J.has z u -
      D.note (fun j s t=>J.has j s t ∧ ¬Fleet.kept j s t) z u:=by
  rw [eq_sub_iff_add_eq]
  unfold note trem
  rw [←map_add]
  exact congrArg _ (chord_part (fun _ _=>g.kept_has _ _ _) _)
lemma high_note (e:Edges F) (z:N.Zoom) {a:N.Fine→ℝ} {b:ℝ}
    (x:∀ s, High (a s) (D.tone s u))
    (g:∀ s t, N.Hits z s t→e z.1 s.1 t.1→b ≤ a s + a t) :
    High b (D.note e z u):=by
  rw [note,trem,chord,map_sum]
  refine .sum (fun ⟨s,t⟩ m => ?_)
  by_cases d:Disjoint (N.span s + N.span t) (N.pan z)
  · rw [helm,mul_miss_window _ (N.win s) (N.win t) (N.screen z).cell d
      (D.tone_fixed _ s) (D.tone_fixed _ t)]
    exact .zero
  · exact (((x s).mul (x t)).weaken (g s t d (mem_pairs.mp m))).cut (N.screen z).cell
structure Sound:Prop where
  old (i):High 0 (D.old i u)
  tone (s):High 0 (D.tone s u)
  weave (s):T.sw D.w s u = ∑ t, D.tone ⟨s,t⟩ u
lemma sound {c:Cage J.D} (le:c.ignite D.w ≤ u.1) (unit:∀ i k, ‖D.f i k‖ ≤ 1) :
    D.Sound u where
  old i:=by
    rw [old_shape]
    apply High.cut _ (L.win i).cell
    rw [High,neg_zero,Real.exp_zero,World.value,Room.eval]
    exact World.norm_leaf _ _ _ 1 zero_le_one (unit i)
  tone s:=(sw_high le _).cut (N.win s).cell
  weave s:=(sw_cut le s).symm.trans ((N.x s).view ((T.showAt u).action 0) (T.sw D.w s u))
end Reel
end EllipticRank.Apex
end
-- OAI.NumberTheory.EllipticRank.Low.Cabinet
namespace EllipticRank.Low
open RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
-- Adapted from the B070 proofs of legality for live slots and their widths
open ScaleSeq
private theorem live108 (v:Params):Legal v.Live:=by
  refine legal_fun fun _ _ h=> (legal_and.map ?_).app ((legal_and.map ?_).app ?_)
  all_goals refine legal_truth.map (Lift.plot_map₂ _ ?_ (legal_auto v.slotCap).plot)
  · exact Lift.plot_map Band.b (Lift.plot_map Stamp.toBand h)
  · exact Lift.plot_map Inv.inv (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand h))
  · exact Lift.plot_map Stamp.t h
private theorem mu108:Legal Slot.mu:=
 legal_fun fun _ _ h=> Lift.plot_map₂ _ (Lift.plot_map Stamp.t h)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand h))
set_option synthInstance.maxSize 2048 in
def first (s p):a.Chart p (z.Y₂ s p) :=
  (a.glaze _ p).via _ (a.total.ey₂_all s p)
set_option synthInstance.maxSize 2048 in
theorem legal_first:Legal a.first:=by
  refine legal_fun fun _ s h=>plot_fun fun I j p i=>?_
  have w:=h.reindex j
  have k:=legal_auto z.floorWide I
  exact ((((((Booth.Facet.legal_via.map i).app (legal_auto a.tinwire I)).app ((z.legal_V₂.map k).app i)).app
    ((z.legal_Y₂.map w).app i)).app ((a.legal_glaze.map k).app i)).app (((z.legal_ey₂.map w).app i).app k)).app
    (plot_proof (fun x=>a.total.ey₂_all (s (j x)) (p x)))
open Classical in
set_option synthInstance.maxSize 2048 in
def gem (s p m):a.Chart p (z.Y s p m) :=
  if h:z.Live s then
    ((a.first s p).sub (z.tray s p 0 m)).via _ (a.total.pour_all h p m)
  else
    (a.middle s.mu p).relabel (letI:=a.pages; z.Y_off h p m)
set_option synthInstance.maxSize 2048 in
theorem gem_off {s} (h : ¬ z.Live s) (p m) :
    (a.gem s p m).obj = a.sheets.Vy s.mu p:=by
  rw [gem,dite_eq_right h,Booth.Facet.relabel_obj]; rfl
set_option synthInstance.maxSize 2048 in
theorem legal_gem:Legal a.gem:=by
  classical
  letI:=a.pages
  refine legal_fun fun _ s hs=>plot_fun fun _ j p hp=>plot_fun fun _ k m hm=>?_
  have w:=(hs.reindex j).reindex k
  have v:=hp.reindex k
  unfold gem
  refine plot_dite ((live108 _).map w) ?_ ?_
  · refine plot_fun fun I d u _=>?_
    have i:=w.reindex d
    have t:=v.reindex d
    have y:=hm.reindex d
    have c:=legal_auto a.tinwire I
    have b:=legal_auto (0:fixed ℕ) I
    have X:=(z.legal_Y₂.map i).app t
    have V:=(((z.legal_tray.map i).app t).app b).app y
    have H:=((((Booth.Facet.legal_sub.map t).app c).app X).app ((a.legal_first.map i).app t)).app V
    exact ((((((Booth.Facet.legal_via.map t).app c).app ((Sub.legal_obj.map X).app V)).app
      (((z.legal_Y.map i).app t).app y)).app H).app ((((z.legal_pour.map i).app t).app b).app y)).app
      (plot_proof (fun x=>a.total.pour_all (u x) (p (k (d x))) (m (d x))))
  · refine plot_fun fun I d u _=>?_
    have i:=w.reindex d
    have t:=v.reindex d
    have x:=mu108.map i
    exact (((((Booth.Facet.legal_relabel.map (legal_auto a.tinwire I)).app t).app ((z.legal_Vy.map x).app t)).app
      (((z.legal_Y.map i).app t).app (hm.reindex d))).app ((a.legal_middle.map x).app t)).app
      (plot_proof (fun y=>z.Y_off (u y) (p (k (d y))) (m (d y))))
set_option synthInstance.maxSize 2048 in
def face (s t p):a.Chart p (z.Lens s t p) :=
  (a.gem s p .canon).via _ (a.total.lo_all s t p)
set_option synthInstance.maxSize 2048 in
theorem legal_face:Legal a.face:=by
  refine legal_fun fun _ s hs=>plot_fun fun _ j t ht=>plot_fun fun I k p v=>?_
  have i:=(hs.reindex j).reindex k
  have w:=ht.reindex k
  have m:=legal_auto Mode.canon I
  exact ((((((Booth.Facet.legal_via.map v).app (legal_auto a.tinwire I)).app (((z.legal_Y.map i).app v).app m)).app
    (((z.legal_Lens.map i).app w).app v)).app (((a.legal_gem.map i).app v).app m)).app (((z.legal_lo.map i).app w).app v)).app
    (plot_proof (fun x=>a.total.lo_all (s (j (k x))) (t (k x)) (p x)))
set_option synthInstance.maxSize 2048 in
def tab (s p m):=a.b.tune.score (z.cost s p m)
set_option synthInstance.maxSize 2048 in
theorem fits_cost (s p m):a.b.tune.Fits (z.cost s p m):=by
  have h : |z.cost s p m / z.unit| ≤ z.B ^ 2:=by
    rw [abs_div,abs_of_pos a.pos,div_le_iff₀ a.pos,mul_comm]
    exact a.total.cost_all s p m
  have w:r.L.Mod z.bar:=Scale.Mod.mono z.gaps.2.2.2.1 (z.gaps.2.2.2.2.1.le.trans r.bigger.le)
  have d:=Scale.Tiny.mono (show z.G.Tiny (z.bar-z.B.val) from Scale.res_approx (w.mono r.le)) r.le
  have e:r.L.Mod z.B.val:=by simpa only [sub_sub_cancel] using w.sub d.mod
  change r.L.Mod (z.cost s p m / z.unit).val
  have u:=Scale.R.val_le.mpr h
  rw [Scale.R.val_abs,Scale.R.val_pow] at u
  exact Grow.trans (Grow.of_abs_le (u.trans (le_abs_self _))) (e.pow 2)
set_option synthInstance.maxSize 2048 in
theorem span_cost (s p m):a.b.tune.Span (z.cost s p m) (a.tab s p m) :=
  (a.fits_cost s p m).span
set_option synthInstance.maxSize 2048 in
theorem legal_tab:Legal a.tab:=by
  apply legal_fun; intro I₀ s hs; apply plot_fun; intro J3 ρ3 p hp; apply plot_fun; intro P ρ5 m hm
  exact plot_iff_legal.mpr (Tune.legal_score (plot_iff_legal.mp (((z.legal_cost.map ((hs.reindex ρ3).reindex ρ5)).app (hp.reindex ρ5)).app hm)) (fun _=>a.fits_cost ..))
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Pas.Long
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI] [SQ.Passage]
open Shore
variable {z:Archive} {s t:Slot} {F:Cab z} {p:HPrime}
variable {q r:HParam} {a b:Param}
variable {x:(fixed Real)} {j:(fixed Int)}
variable (F)
theorem portEnd:F.PortEnd:=by
 intro s hs hn q hq
 obtain ⟨S,k,c⟩:=F.catches hs hn hq
 refine ⟨S,k,?_⟩
 intro p hp e u fare x j hx d fade
 have thin:Pas.Thin volLong p e:=by
  have w:0<pencilWidth:=Q_pos _
  have q:=Q_pos 10000000
  have t:=(u.add u).mul (Grow.refl pencilWidth⁻¹)
  rw [mul_inv_cancel₀ w.ne'] at t
  have f:=(t.trans_much (Q_gap (by decide:2000000<10000000))).abs_lt
  rw [abs_of_pos q,←div_eq_mul_inv] at f
  have g:=(Q_large 10000000).2.abs_lt
  rw [abs_one,abs_of_pos q] at g
  unfold Pas.Thin
  rw [volLong_real,le_div_iff₀ zero_lt_two,mul_two,mul_comm pencilWidth,←div_le_iff₀ w]
  exact ((le_abs_self _).trans f.le).trans (le_self_pow₀ g.le (by decide))
 exact ((c p hp).sonar range_long thin fare).glide_match thin hx d fade
omit [SQ.Passage] in
private lemma diagonalize (hs:s.Good gS) (hq:NS q) (hr:NS r):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) ((F.orbit s q).nd (F.orbit s r)) (
     (F.move s ((q.θ-r.θ)*hsqrt s.a) q).nd (F.lamp s r)):=by
 rw [← nd_smul (F.move ..) _ (F.glide s (r.θ*hsqrt s.a))]
 apply Mist.nd _ (.refl _)
 have q':=(HParam.ns_iff.mp hq).2.2.1
 have r':=(HParam.ns_iff.mp hr).2.2.1
 have l:(QS 20000000).Mod (hsqrt s.a):=by
  have e:=trop_hsqrt s.a
  refine Scale.Mod.of_between ((hs.1.1.mono (QS_strictMono.monotone (by decide:1000000≤20000000))).add (Scale.mod_one _)) e.1 ?_
  nlinarith only [e.2.trans (max_eq_left s.a_pos.le),s.a_pos]
 have k {x:Hy ℝ} (h:Grow 2 x 1):Grow (Q 20000000) (x*hsqrt s.a) 1:=
  Grow.change (Scale.Mod.mul (Grow.weaken h) l) (QS_cmp _).1
 have v:=F.lamp_compose hs hq (k r') (k (q'.add ((Grow.of_abs_le (abs_neg _).le).trans r')))
 rw [←sub_eq_add_neg,show r.θ*hsqrt s.a+(q.θ-r.θ)*hsqrt s.a=q.θ*hsqrt s.a by ring] at v
 unfold orbit
 apply Mist.symm
 apply Mist.mono (z:=z.main.G.res (Q 1300)) v
 rw [←one_add_one_eq_two]
 exact Grow.add_of_abs_le le_rfl
theorem pas:F.PAS where
 compose:=F.lamp_compose
 upper {s q r} hs hn hq hr:=by
  apply AlmostLE.trans (AlmostEq.le (F.diagonalize hs hq hr))
  obtain ⟨a,c⟩:=hq
  obtain ⟨b,d⟩:=hr
  have u:=(HParam.near_iff.mp c).2.2.1.sub (HParam.near_iff.mp d).2.2.1
  have g:=F.choose_echo hs hn c d (x:=(q.θ-r.θ)*hsqrt s.a) (y:=a.θ-b.θ)
   (by rw [mul_div_cancel_right₀ _ (by
    intro z
    have k:=(trop_hsqrt s.a).2.trans (max_eq_left s.a_pos.le)
    rw [z,zero_pow (by decide)] at k
    exact s.a_pos.ne k)]; exact u)
  rw [echo_angle] at g
  have h:=HParam.ρ_near (.of_std z.rankR) c d
  have v:HasSt (z.main.G.res (HParam.ρ (std z.rankR) q r)) (Param.ρ z.rankR a b):=
   HasSt.val.mp (h.of_approx (AlmostEq.symm (fun x=>Scale.res_approx (G:=z.main.G) h.bdd.weaken x.weaken)))
  exact AlmostLE.trans g (AlmostEq.le (((HasSt.ofReal _ _).eq v).mp rfl))
 thicker {s t q r} hs ht ha hb hn le hq hr:=by
  refine AlmostLE.trans (AlmostEq.le (F.diagonalize hs hq hr))
   (AlmostLE.trans ?_ (AlmostEq.le (AlmostEq.symm (F.diagonalize ht hq hr))))
  rw [← ha]
  have band:s.I=t.I:=HB.ext ha hb
  exact F.choose_thicker hs hn ht band le hq hr
   (by
    have w:=(HParam.ns_iff.mp hr).2.2.1
    have k:=(HParam.ns_iff.mp hq).2.2.1
    simpa only [one_mul,sub_eq_add_neg] using
     Grow.mul (k.add ((Grow.of_abs_le (abs_neg _).le).trans w)) (Grow.refl (hsqrt s.a)))
end Assembly.Cab
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Por.Chill
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Take
variable (t:Take F ξ ε)
 {a:Slot} {x y:(fixed Real)} {u v:ℝ}
lemma tail_ui (ha:Sector ξ ε a) (hx:HasSt x u) (hy:HasSt y v):
  (t.wave a x).unitPt.UITail (t.wave a y).unitPt:=by
 intro k p inf
 let f:=(t.wave a x).unitPt.tail (t.wave a y).unitPt
 let σ:=Real.sqrt 2*|u-v|
 have s (b):HasSt (f (z.main.G.ofReal b)) (Normal.tail σ b):=t.tail ha hx hy b
 have l (b):f (-k)≤f (z.main.G.ofReal b):=
  Arena.Pt.tail_mono _ _ _ _ le_rfl le_rfl (by
   have q:=((EmbedStd.bounded b).trans_much inf).abs_lt
   rw [abs_of_nonneg p] at q
   exact neg_le.mpr ((neg_le_abs _).trans q.le))
 have n:0≤f (-k):=Arena.Pt.tail_nonneg ..
 change Much (2) (f (-k)) (1)
 have d:=has_sts ((Grow.of_abs_le ((abs_of_nonneg n).le.trans ((l 0).trans (le_abs_self _)))).trans (s 0).bdd)
 by_contra j
 have a:0<sts (f (-k)):=(HasSt.zero.lt d).mpr (by change ¬AlmostLE 2 (f (-k)) 0;simpa [AlmostLE,max_eq_left n] using j)
 obtain ⟨r,m,h⟩:=exists_between a
 have w:=((d.le (s (Real.log r - σ^2))).mpr (AlmostLE.of_le (l _))).trans (Normal.tail_exp ..)
 rw [sub_add_cancel,Real.exp_log m] at w
 exact h.not_ge w
lemma ui (ha:Sector ξ ε a) (hx:HasSt x u):
  (t.wave a x).unitPt.UI (t.cold a).unitPt:=by
 rw [← t.wave_zero ha]
 exact ⟨t.tail_ui ha hx HasSt.zero,t.tail_ui ha HasSt.zero hx⟩
lemma ready (ha:Sector ξ ε a):(t.choir ha).Ready:=by
 let b:=t.choir ha
 let Y (w:Phase):=b.focus.proj (t.wave a (std w.1)).unitPt (t.ui ha (.of_std _))
 have c (w):(Y w).Seen (t.wave a (std w.1)).unitPt:=b.focus.seen_proj _
 have d (w z):Velo.D (Y w) (Y z)=2*(w.1-z.1)^2:=
  ((c w).D (c z)).unique (t.chord ha (.of_std _) (.of_std _))
 have j:Y 0=0:=by
  have p:=c 0
  rw [Prod.fst_zero,std_zero,t.wave_zero ha] at p
  exact p.unique b.tangent_zero
 have flat:Flat Y:=by
  refine ⟨⟨j,fun w z u=>?_⟩,fun w q=>?_⟩
  ·rw [d,d,Prod.fst_add,Prod.fst_add,add_sub_add_right_eq_sub]
  ·rw [← j,d,d,show (q • w).1=q*w.1 from rfl,Prod.fst_zero]; ring
 refine ⟨⟨Y,flat⟩,?_⟩
 intro k
 match k with
 | Baton.zero=>
  change (Y 0).Seen _
  rw [j]; exact b.tangent_zero
 | Baton.tap x l y=>
  apply (c (sts x,y)).of_tiny
  have g:=t.chord ha (has_sts l) (.of_std (sts x))
  simp only [sub_self,zero_pow (by decide:2 ≠ 0),mul_zero] at g
  change Much (2) ((t.wave a x).nd (t.wave a (std (sts x)))) (1)
  have j:=AlmostEq.trans g (AlmostEq.symm HasSt.zero)
  intro hx
  apply j
  rw [sub_zero]
  simpa only [one_pow] using Grow.pow hx 2
abbrev base (ha:Sector ξ ε a):=(t.choir ha).car (t.ready ha)
lemma center (ha:Sector ξ ε a):(t.base ha).Seen 0 (t.cold a):=
 (t.choir ha).base_seen _
lemma runs (ha:Sector ξ ε a) (hx:HasSt x u) (v:ℝ):
  (t.base ha).Seen (lin (u,v)) (t.wave a x):=by
 rw [← (has_sts hx.bdd).unique hx]
 exact (t.choir ha).motion _ (Baton.tap x hx.bdd v)
lemma first (ha:Sector ξ ε a):
  (t.base ha).Seen Prod.fst (t.wave a 1):=by
 rw [show @Prod.fst ℝ ℝ=lin (1,0) from by ext; simp [lin]]
 exact t.runs ha HasSt.one 0
end Take
end RankCircuits.Por
-- OAI.NumberTheory.EllipticRank.ANG.Splice
namespace EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open LEX.Env Filter
namespace Split
variable {k:Sector ι} {f:Face ι} (s:Split k f)
variable {m:ℕ} [NeZero m] {x:E.Ω→ZMod m}
abbrev key (n:ℕ) (name:E.lex.Name n (s.kind m)):E.lex.Key:=
 ⟨n,s.kind m,name⟩
lemma cases (h:Typed k x):
  ((∀ u v,x u=x v)∧∀ u v,s.pad x u=s.pad x v) ∨
  ∃ (n:ℕ) (name:E.lex.Name n (s.kind m)),
   (s.key n name).arg=x∧(s.key n name).pad=s.pad x∧
   ∀ᶠ c in E.lex.charts,Spot.key (s.key n name) ∈ c:=by
 by_cases hx:∀ u v,x u=x v
 ·left
  refine ⟨hx,?_⟩
  rw [pad,split_of_const (E:=E.lex) (k:=s.kind m) hx]
  exact fun _ _=>rfl
 push Not at hx
 obtain ⟨n,name,j⟩:=On.exists_first (E:=E.lex) (k:=s.kind m) h.on_ hx
 exact .inr ⟨n,name,j.2.1,j.split_eq.symm,(s.enabled h).key_charts j⟩
lemma pad_typed (h:Typed k x) {l:Sector ι}
  (g:ZMod m × ZMod m→A)
  (hg:Hue E.a (E.lex.pad (s.kind m)) l g):
  Typed l (g ∘ s.pad x):=by
 rcases s.cases h with ⟨_,m⟩ | ⟨n,name,_,p,v⟩
 ·exact Typed.const fun _ _=>congrArg g (m _ _)
 rw [← p]
 exact Typed.spot (E:=E) (p:= .key (s.key n name)) (f:=g) v hg
lemma left_typed (h:Typed k x):Typed s.l (s.L x):=
 s.pad_typed h Prod.fst (pad_l E (s.kind m))
lemma right_typed (h:Typed k x):Typed s.r (s.R x):=
 s.pad_typed h Prod.snd (pad_r E (s.kind m))
lemma pad_on (h:Typed k x) {r:Set E.lex.Root} (m:On r x):
  On r (s.pad x):=
 m.split (s.enabled h)
lemma holds_residual (h:Typed k x) (b:Realm E) (d:ℝ→ℝ):
  b.Holds (x - s.L x - s.R x) (fun v=>vert (d v) v):=by
 rcases s.cases h with ⟨hx,m⟩ | ⟨n,name,hx,p,v⟩
 ·refine .const fun u v=>?_
  change x u - (s.pad x u).1 - (s.pad x u).2=x v - (s.pad x v).1 - (s.pad x v).2
  rw [m u v,hx u v]
 ·unfold L R
  rw [← p]
  rw [← hx]
  exact b.key _ v d
end Split
lemma Typed.everywhere {k:Sector ι} {x:E.Ω→A} {b:Realm E}
  (t:Typed k x) (h:∀ d:ℝ→ℝ,b.Holds x (fun v=>vert (d v) v))
  (p:Temp ι):b.Holds x p:=by
 choose d hd using fun v=>k.compact.bddAbove_image
  (show Continuous (fun s=>p v (dir s)) from (p v).continuous.comp continuous_dir).continuousOn
 exact (h d).move t fun v s m=>by
  simpa using hd v (show p v (dir s) ∈ _ from ⟨s,m,rfl⟩)
lemma Split.agree {k:Sector ι} {f:Face ι} (s:Split k f)
  {m:ℕ} [NeZero m] {x:E.Ω→ZMod m} (h:Typed k x):
  Agree x (s.L x+s.R x):=by
 intro b p
 rw [← sub_sub]
 exact ((h.sub ((s.left_typed h).mono s.l_le)).sub
  ((s.right_typed h).mono s.r_le)).everywhere (s.holds_residual h b) p
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.Apex.Bank.Tune
noncomputable section
open scoped Classical
namespace EllipticRank.Apex
open RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
namespace Reel
variable (D:Reel T N L)
variable {u:Log S P α}
abbrev Pitch (N:Lens J):=N.Fine→ℝ
abbrev Bass (N:Lens J):=N.Zoom→ℝ
def Tune (e:Edges F) (a:Pitch N) (b:Bass N) (u:Log S P α):=
 (∀ i,High L.d (D.diff i u))∧
 (∀ s,High (a s) (D.tone s u))∧
 ∀ z,High (b z) (D.note e z u)
variable {D}
omit [Fintype I] in
lemma high_share {d} (x:∀ s,High d (D.tone s u)) (i):High d (D.share i u):=
 .sum (fun s _=>x s)
omit [Fintype I] in
lemma Sound.diff (h:D.Sound u) (i):High 0 (D.diff i u):=by
 rw [diff_shape]
 exact (h.old i).sub (high_share h.tone i)
lemma Sound.asked (h:D.Sound u)
  (fit:J.Fits L) (ask:T.Passes (Ask J L D.f) u)
  (dif:∀ i,High L.d (D.diff i u)):
  D.Tune J.has (fun _=>0) (fun z=>J.h z.1.1) u:=by
 refine ⟨dif,h.tone,fun z=>?_⟩
 rw [pass_ask] at ask
 simp_rw [diff_shape] at dif
 rw [note,trem_has]
 have k:=((High.relative h.old (high_share h.tone) dif (edges J L z.1)).cut
  (N.screen z).cell).weaken (fit.low z.1.1)
 rw [map_sub] at k
 exact k.undo ((ask z.1).inside (J.out _).cell (N.screen z).cell ((N.z z.1).sub z.2))
variable {a:Pitch N} {b:Bass N}
lemma response (full:T.Passes (Full L D.f) u)
  (x:∀ s,High (a s) (D.tone s u))
  {e:Edges F}
  (hi:∀ s,L.d≤a s)
  (sum:∀ z s t,N.Hits z s t→e z.1 s.1 t.1→b z≤a s+a t):
  D.Tune e a b u:=by
 rw [pass_full] at full
 refine ⟨fun i=>?_,x,fun z=>D.high_note u e z x (sum z)⟩
 rw [diff_shape]
 exact (full i).sub (high_share (fun s=>(x s).weaken (hi s)) i)
omit [Fintype I] in
lemma Tune.swap (t:D.Tune J.has a b u) (g:J.Good)
  (high:∀ z s t,N.Hits z s t→J.has z.1 s.1 t.1 →
   ¬Fleet.kept z.1 s.1 t.1→b z≤a s+a t):
  D.Tune Fleet.kept a b u:=by
 refine ⟨t.1,t.2.1,fun z=>?_⟩
 rw [note_part D u g z]
 exact (t.2.2 z).sub (D.high_note u _ z t.2.1 (fun _ _ m k=>high _ _ _ m k.1 k.2))
omit [Fintype I] in
lemma trem_body (g:J.Good) (j:F.Entry):
  helm (T.showAt u) (J.Z j) (D.trem Fleet.kept j u)=D.trem Fleet.kept j u:=by
 unfold trem chord
 rw [map_sum]
 refine Finset.sum_congr rfl (fun ⟨s,t⟩ m=>?_)
 exact ((T.showAt u).action 0).mul C (N.win s).cell (N.win t).cell (J.out j).cell
  ((add_subset_add ((N.x s.1).sub s.2) ((N.x t.1).sub t.2)).trans
   (g.kept_sum _ _ _ (mem_pairs.mp m)))
  (D.tone_fixed u s) (D.tone_fixed u t)
omit [Fintype I] in
lemma Sound.trem_flash (h:D.Sound u) (j:F.Entry):
  F.emit (fun s=>T.sw D.w s u) j=D.trem Fleet.kept j u:=by
 rw [←chord_kept]
 unfold trem
 exact chord_pull Sigma.fst (fun _ _=>Iff.rfl)
  (fun s=>by rw [over_sigma]; exact h.weave s)
lemma Tune.flash {d:ℝ} {k:F.I→ℝ}
  (t:D.Tune Fleet.kept (fun _=>d) (fun z=>2*d+k z.1.1) u)
  (g:J.Good) (h:D.Sound u) (le:L.d≤d):
  T.Passes (Full L D.f) u∧T.Shines D.w d k u:=by
 rw [pass_full]
 refine ⟨fun i=>?_,fun s=>?_,fun j=>?_⟩
 ·exact (D.diff_shape u i ▸ t.1 i:High _ (_ - _)).redo ((high_share t.2.1 i).weaken le)
 ·rw [h.weave]
  exact .sum (fun _ _=>t.2.1 _)
 ·rw [h.trem_flash,←trem_body g,helm,(N.z j).view]
  exact .sum (fun i _=>t.2.2 ⟨j,i⟩)
end Reel
end EllipticRank.Apex
end
-- OAI.NumberTheory.EllipticRank.Low.Print
namespace EllipticRank.Low
open RankCircuits NSA Growth
open HX Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
open ScaleSeq
open NSA renaming plot_fun → pf, legal_fun → lf
open NSA.Plot renaming reindex → rr
private theorem m8:Legal Slot.mu:=
 lf λ _ _ h=>Lift.plot_map₂ _ (Lift.plot_map Stamp.t h)
 (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand h))
private theorem d8 {I:Probe} {p:I→HPrime} {X Y:I→z.H.Obj}
  {h:∀i,a.Chart (p i) (X i)} {k:∀i,a.Chart (p i) (Y i)} {F:∀i,HX.Hom (X i) (Y i)}
  (r:Plot p) (x:Plot X) (y:Plot Y) (u:Plot h) (v:Plot k) (w:Plot F):
  Plot (fun i=>(h i).down (k i) (F i)):=
 have t:=legal_auto a.tinwire I
 ((((((((Booth.Facet.legal_down (b:=a.b)).map t).app t).app r).app x).app y).app u).app v).app w
set_option maxHeartbeats 950000 in
private lemma p8:Legal (fun s p q m=>((a.first s p).sub (z.tray s p q m)).down (a.gem s p m) (z.pour s p q m)):=
 lf λ _ _ s=>pf λ _ j _ p=>pf λ _ l _ q=>pf λ I o _ m=>
 let s:=rr (rr (rr s j) l) o
 let p:=rr (rr p l) o
 let q:=rr q o
 have u:=(z.legal_Y₂.map s).app p
 have h:=(((z.legal_tray.map s).app p).app q).app m
 have k:=((((((Booth.Facet.legal_sub (b:=a.b)).map p).app (legal_auto a.tinwire I)).app u).app ((a.legal_first.map s).app p)).app h)
 have t:=(Sub.legal_obj.map u).app h
 have r:=a.d8 p t (((z.legal_Y.map s).app p).app m) k (((a.legal_gem.map s).app p).app m) ((((z.legal_pour.map s).app p).app q).app m)
 r
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
abbrev ink:Printing a.sheets where
 permit:=z.permit
 Y s p m:=(a.gem s p m).obj
 Y₂ s p:=(a.first s p).obj
 Lens s t p:=(a.face s t p).obj
 tray s p q m:=(a.first s p).into (z.tray s p q m)
 cost:=a.tab
 vx x y A:=a.carry (z.vx x y A) (a.funds.vx x y A)
 ev s x:=a.carry (z.ev s x) (a.funds.ev s x)
 br s A:=a.carry (z.br s A) (a.funds.br s A)
 res s t:=a.carry (z.res s t) (a.funds.res s t)
 rad s u:=a.carry (z.rad s u) (a.funds.rad s u)
 vy p x y A:=(a.middle x p).down (a.middle y p) (z.vy p x y A)
 vy₂ p x y A:=(a.glaze x p).down (a.glaze y p) (z.vy₂ p x y A)
 ey s p x:=(a.middle x p).down (a.gem s p .canon) (z.ey s p x)
 resY s t p m:=(a.gem s p m).down (a.gem t p m) (z.resY s t p m)
 radY s p m u:=(a.gem s p m).down (a.gem s p m) (z.radY s p m u)
 fly s p m n A:=(a.gem s p m).down (a.gem s p n) (z.fly s p m n A)
 ey₂ s p x:=(a.glaze x p).down (a.first s p) (z.ey₂ s p x)
 ver₂ s p A:=(a.first s p).down (a.first s p) (z.ver₂ s p A)
 res₂ s t p:=(a.first s p).down (a.first t p) (z.res₂ s t p)
 pour s p q m:=((a.first s p).sub (z.tray s p q m)).down (a.gem s p m) (z.pour s p q m)
 lo s t p:=(a.gem s p .canon).down (a.face s t p) (z.lo s t p)
 hi s t p:=(a.gem t p .canon).down (a.face s t p) (z.hi s t p)
 focus s t u v p:=(a.face s t p).down (a.face u v p) (z.focus s t u v p)
 beam s t p A B:=(a.face s t p).down (a.face s t p) (z.beam s t p A B)
 cut p x y:=(a.middle x p).down (a.middle y p) (z.cut p x y)
 arc p x u v:=(a.middle x p).down (a.middle x p) (z.arc p x u v)
 legal_Y:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ I l _ m=>let s:=rr (rr s j) l;let p:=rr p l;⟨legal_auto a.tinwire I,(((a.legal_gem.map s).app p).app m).1.2⟩
 legal_Y₂:=
  lf λ _ _ s=>pf λ I j _ p=>let s:=rr s j;⟨legal_auto a.tinwire I,((a.legal_first.map s).app p).1.2⟩
 legal_Lens:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ I l _ p=>let s:=rr (rr s j) l;let t:=rr t l;⟨legal_auto a.tinwire I,(((a.legal_face.map s).app t).app p).1.2⟩
 legal_tray:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ _ l _ q=>pf λ I o _ m=>let s:=rr (rr (rr s j) l) o;let p:=rr (rr p l) o;let q:=rr q o;((((((Booth.Facet.legal_into (b:=a.b)).map (legal_auto a.tinwire I)).app p).app ((z.legal_Y₂.map s).app p)).app ((a.legal_first.map s).app p)).app ((((z.legal_tray.map s).app p).app q).app m))
 legal_cost:=a.legal_tab
 legal_vx:=
  lf λ _ x0 x=>pf λ _ j x1 y=>pf λ I l x2 A=>let x:=rr (rr x j) l;let y:=rr y l;((((a.legal_carry.map x).app y).app (((z.legal_vx.map x).app y).app A)).app (plot_proof (fun i=>a.funds.vx (x0 (j (l i))) (x1 (l i)) (x2 i))))
 legal_ev:=
  lf λ _ x0 s=>pf λ I j x1 x=>let s:=rr s j;((((a.legal_carry.map x).app (m8.map s)).app ((z.legal_ev.map s).app x)).app (plot_proof (fun i=>a.funds.ev (x0 (j i)) (x1 i))))
 legal_br:=
  lf λ _ x0 s=>pf λ I j x1 A=>let s:=rr s j;((((a.legal_carry.map (m8.map s)).app (m8.map s)).app ((z.legal_br.map s).app A)).app (plot_proof (fun i=>a.funds.br (x0 (j i)) (x1 i))))
 legal_res:=
  lf λ _ x0 s=>pf λ I j x1 t=>let s:=rr s j;((((a.legal_carry.map (m8.map s)).app (m8.map t)).app ((z.legal_res.map s).app t)).app (plot_proof (fun i=>a.funds.res (x0 (j i)) (x1 i))))
 legal_rad:=
  lf λ _ x0 s=>pf λ I j x1 u=>let s:=rr s j;((((a.legal_carry.map (m8.map s)).app (m8.map s)).app ((z.legal_rad.map s).app u)).app (plot_proof (fun i=>a.funds.rad (x0 (j i)) (x1 i))))
 legal_vy:=
  lf λ _ _ p=>pf λ _ j _ x=>pf λ _ l _ y=>pf λ I o _ A=>let p:=rr (rr (rr p j) l) o;let x:=rr (rr x l) o;let y:=rr y o;a.d8 p ((z.legal_Vy.map x).app p) ((z.legal_Vy.map y).app p) ((a.legal_middle.map x).app p) ((a.legal_middle.map y).app p) ((((z.legal_vy.map p).app x).app y).app A)
 legal_vy₂:=
  lf λ _ _ p=>pf λ _ j _ x=>pf λ _ l _ y=>pf λ I o _ A=>let p:=rr (rr (rr p j) l) o;let x:=rr (rr x l) o;let y:=rr y o;a.d8 p ((z.legal_V₂.map x).app p) ((z.legal_V₂.map y).app p) ((a.legal_glaze.map x).app p) ((a.legal_glaze.map y).app p) ((((z.legal_vy₂.map p).app x).app y).app A)
 legal_ey:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ I l _ x=>let s:=rr (rr s j) l;let p:=rr p l;a.d8 p ((z.legal_Vy.map x).app p) (((z.legal_Y.map s).app p).app (legal_auto Mode.canon I)) ((a.legal_middle.map x).app p) (((a.legal_gem.map s).app p).app (legal_auto Mode.canon I)) (((z.legal_ey.map s).app p).app x)
 legal_resY:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ _ l _ p=>pf λ I o _ m=>let s:=rr (rr (rr s j) l) o;let t:=rr (rr t l) o;let p:=rr p o;a.d8 p (((z.legal_Y.map s).app p).app m) (((z.legal_Y.map t).app p).app m) (((a.legal_gem.map s).app p).app m) (((a.legal_gem.map t).app p).app m) ((((z.legal_resY.map s).app t).app p).app m)
 legal_radY:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ _ l _ m=>pf λ I o _ u=>let s:=rr (rr (rr s j) l) o;let p:=rr (rr p l) o;let m:=rr m o;a.d8 p (((z.legal_Y.map s).app p).app m) (((z.legal_Y.map s).app p).app m) (((a.legal_gem.map s).app p).app m) (((a.legal_gem.map s).app p).app m) ((((z.legal_radY.map s).app p).app m).app u)
 legal_fly:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ _ l _ m=>pf λ _ o _ n=>pf λ I e _ A=>let s:=rr (rr (rr (rr s j) l) o) e;let p:=rr (rr (rr p l) o) e;let m:=rr (rr m o) e;let n:=rr n e;a.d8 p (((z.legal_Y.map s).app p).app m) (((z.legal_Y.map s).app p).app n) (((a.legal_gem.map s).app p).app m) (((a.legal_gem.map s).app p).app n) (((((z.legal_fly.map s).app p).app m).app n).app A)
 legal_ey₂:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ I l _ x=>let s:=rr (rr s j) l;let p:=rr p l;a.d8 p ((z.legal_V₂.map x).app p) ((z.legal_Y₂.map s).app p) ((a.legal_glaze.map x).app p) ((a.legal_first.map s).app p) (((z.legal_ey₂.map s).app p).app x)
 legal_ver₂:=
  lf λ _ _ s=>pf λ _ j _ p=>pf λ I l _ A=>let s:=rr (rr s j) l;let p:=rr p l;a.d8 p ((z.legal_Y₂.map s).app p) ((z.legal_Y₂.map s).app p) ((a.legal_first.map s).app p) ((a.legal_first.map s).app p) (((z.legal_ver₂.map s).app p).app A)
 legal_res₂:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ I l _ p=>let s:=rr (rr s j) l;let t:=rr t l;a.d8 p ((z.legal_Y₂.map s).app p) ((z.legal_Y₂.map t).app p) ((a.legal_first.map s).app p) ((a.legal_first.map t).app p) (((z.legal_res₂.map s).app t).app p)
 legal_pour:=a.p8
 legal_lo:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ I l _ p=>let s:=rr (rr s j) l;let t:=rr t l;a.d8 p (((z.legal_Y.map s).app p).app (legal_auto Mode.canon I)) (((z.legal_Lens.map s).app t).app p) (((a.legal_gem.map s).app p).app (legal_auto Mode.canon I)) (((a.legal_face.map s).app t).app p) (((z.legal_lo.map s).app t).app p)
 legal_hi:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ I l _ p=>let s:=rr (rr s j) l;let t:=rr t l;a.d8 p (((z.legal_Y.map t).app p).app (legal_auto Mode.canon I)) (((z.legal_Lens.map s).app t).app p) (((a.legal_gem.map t).app p).app (legal_auto Mode.canon I)) (((a.legal_face.map s).app t).app p) (((z.legal_hi.map s).app t).app p)
 legal_focus:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ _ l _ u=>pf λ _ o _ v=>pf λ I e _ p=>let s:=rr (rr (rr (rr s j) l) o) e;let t:=rr (rr (rr t l) o) e;let u:=rr (rr u o) e;let v:=v.reindex e;a.d8 p (((z.legal_Lens.map s).app t).app p) (((z.legal_Lens.map u).app v).app p) (((a.legal_face.map s).app t).app p) (((a.legal_face.map u).app v).app p) (((((z.legal_focus.map s).app t).app u).app v).app p)
 legal_beam:=
  lf λ _ _ s=>pf λ _ j _ t=>pf λ _ l _ p=>pf λ _ o _ A=>pf λ I e _ B=>let s:=rr (rr (rr (rr s j) l) o) e;let t:=rr (rr (rr t l) o) e;let p:=rr (rr p o) e;let A:=rr A e;a.d8 p (((z.legal_Lens.map s).app t).app p) (((z.legal_Lens.map s).app t).app p) (((a.legal_face.map s).app t).app p) (((a.legal_face.map s).app t).app p) (((((z.legal_beam.map s).app t).app p).app A).app B)
 legal_cut:=
  lf λ _ _ p=>pf λ _ j _ x=>pf λ I l _ y=>let p:=rr (rr p j) l;let x:=rr x l;a.d8 p ((z.legal_Vy.map x).app p) ((z.legal_Vy.map y).app p) ((a.legal_middle.map x).app p) ((a.legal_middle.map y).app p) (((z.legal_cut.map p).app x).app y)
 legal_arc:=
  lf λ _ _ p=>pf λ _ j _ x=>pf λ _ l _ u=>pf λ I o _ v=>let p:=rr (rr (rr p j) l) o;let x:=rr (rr x l) o;let u:=rr u o;a.d8 p ((z.legal_Vy.map x).app p) ((z.legal_Vy.map x).app p) ((a.legal_middle.map x).app p) ((a.legal_middle.map x).app p) ((((z.legal_arc.map p).app x).app u).app v)
abbrev kit:KitParts r.drop:=⟨a.engine,a.paper,a.ink⟩
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Por.ColdLaw
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open HX HX.Obj ProbabilityTheory
lemma gauss_test:TailTest Window.gauss (fun k=>Normal.tail (Real.sqrt 2) k ^ 2):=by
 have e:(gaussianReal 0 1).map (fun x=>Real.sqrt 2*x)=Window.gauss:=by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  unfold Window.gauss
  congr 1
  ext; norm_num
 rw [← e]
 intro k
 rw [hasMean_map (by fun_prop) (by unfold hinge; fun_prop)]
 exact ⟨(Normal.hinge_mem ..).integrable_sq,(Normal.tail_sq ..).symm⟩
lemma Car.gauss {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {c:Car X}
  {f A B} (h:c.Seen f A) (s:c.Seen 0 B)
  (n:∀ k,HasSt (A.ntail B (G.ofReal k)^2) (Normal.tail (Real.sqrt 2) k ^ 2)):
  MeasurePreserving f c.law Window.gauss:=by
 refine ⟨h.pl.cont.measurable,c.plane.marginal h.pl (fun k=>?_)⟩
 rw [show tailCurve (c.plane.render f) 0 k=_ from
  (h.seen.tail ((c.seen_zero B).mp s) k).unique (n k)]
 exact gauss_test k
lemma Car.Seen.ae {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {c:Car X}
  {f g A} (h:c.Seen f A) (k:c.Seen g A):f =ᵐ[c.law] g:=by
 have m:=c.plane.distance h.pl k.pl
 have z: ∫ x,(f x - g x)^2 ∂c.law=0:=m.val.trans (D_zero.mpr (h.seen.unique k.seen))
 filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) m.1).mp z]
 intro x s; exact sub_eq_zero.mp (sq_eq_zero_iff.mp s)
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Take
variable (t:Take F ξ ε)
 {a:Slot} {x y:(fixed Real)} {u v:ℝ}
lemma first_tail (ha:Sector ξ ε a) (k):
  HasSt ((t.wave a 1).ntail (t.cold a) (z.main.G.ofReal k)^2)
   (Normal.tail (Real.sqrt 2) k ^ 2):=by
 have h:=t.tail ha HasSt.one HasSt.zero k
 rw [t.wave_zero ha,sub_zero,abs_one,mul_one] at h
 exact h.pow 2
lemma second (ha:Sector ξ ε a):(t.base ha).Seen Prod.snd (t.cold a):=by
 rw [show @Prod.snd ℝ ℝ=lin (0,1) from by ext; simp [lin],← t.wave_zero ha]
 exact t.runs ha HasSt.zero _
lemma law (ha:Sector ξ ε a):(t.base ha).law=coldLaw:=by
 have e:=Car.gauss (t.first ha) (t.center ha) (t.first_tail ha)
 rw [coldLaw,← e.map_eq,Measure.map_map (by fun_prop) e.measurable]
 conv=>lhs; rw [← Measure.map_id (μ:=(t.base ha).law)]
 apply Measure.map_congr
 filter_upwards [(t.second ha).ae (t.center ha)] with x hx
 exact Prod.ext rfl hx
end Take
end RankCircuits.Por
-- OAI.NumberTheory.RankCircuits.Por.Tempo
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
section
open HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {A B U:X.Flag} {q:ℝ}
lemma Cost.tiny (h:Cost A B 0):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (A.nd B) (1):=by
 have e:=AlmostEq.trans h.sq (AlmostEq.symm HasSt.zero)
 rw [AlmostEq,sub_zero] at e
 intro a
 exact e (by simpa only [one_pow] using a.pow 2)
lemma Cost.change (h:Cost A B q) (k:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (U.nd A) (1)):Cost U B q:=by
 let d:=A.nd B
 have s:HasSt (d^2) q:=h.sq
 have l:AlmostEq (2) (U.nd B) (d):=by
  exact Grow.trans_much (.of_abs_le ((U.unitPt.abs_d_sub A.unitPt B.unitPt).trans (le_abs_self _))) k
 have a:=has_sts (show Grow 2 d 1 by
  rcases le_total |d| 1 with e|e
  ·exact .of_abs_le (e.trans (le_abs_self _))
  exact Grow.trans (.of_abs_le (by rw [abs_pow];exact le_self_pow₀ e (by decide))) s.bdd)
 refine ⟨(Arena.Pt.UI.of_tiny k).trans h.ui,?_⟩
 rw [← (a.pow 2).unique s]
 exact (show HasSt (U.nd B) (sts d) from AlmostEq.trans l a).pow 2
lemma Cost.move (h:Cost A B q) (u:X.Aut):Cost (u • A) (u • B) q:=by
 refine ⟨?_,by rw [Pas.nd_smul]; exact h.sq⟩
 exact (push_gentle u.surjective (Grow.refl _)).ui h.ui
end
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Take
variable (t:Take F ξ ε) (S:Stage F ξ ε r)
 {w h:(fixed Real)} (W:Size w ε) (H:Size h ε)
include t
lemma home (i:ℤ) {x u} (l:HasSt x u):
  Cost ((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i 2 x • (Body.base (Stage.rect S W H))) (Body.base (Stage.rect S W H)) (2*u^2):=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H i
 obtain ⟨_,b⟩:=S.hatch W H ha f
 let k:=Token.tap i x l.bdd
 change Cost ((S.rect W H).run k) _ _
 constructor
 ·apply b.ui
  rw [← S.dye_wave ha H l.bdd]
  change Arena.Pt.UI _ (S.bar ha H).base.unitPt
  rw [← S.dye_base]
  exact (S.dyed ha H).gentle.ui (t.ui (S.sector ha) l)
 ·rw [← (has_sts l.bdd).unique l,← t.rect_pace S W H i l.bdd]
  exact ((t.cruise S).rect_fin l.bdd i W H).st
lemma any_axis (i:ℤ) {j:Fin 12} (hj:j < 8) {x u} (l:HasSt x u):
  Cost ((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i j x • (Body.base (Stage.rect S W H))) (Body.base (Stage.rect S W H)) (2*u^2):=by
 apply (t.home S W H i l).change
 have w:=((t.cruise S).beats W H).wobble i i hj (j:=2) (by decide) l l
 have y:AlmostLE (2) (((F.strike (S.rectM W H).deck S.unit) i j x • (S.rect W H).base).nd ((F.strike (S.rectM W H).deck S.unit) i 2 x • (S.rect W H).base)) (z.main.G.ofReal 0):=by
  simpa [Pas.Roll.wobble] using! w
 rw [← Scale.res_std,std_zero,Scale.res_zero] at y
 have e:=y.antisymm (.of_le (Arena.Pt.d_nonneg ..))
 rwa [AlmostEq,sub_zero] at e
lemma axis_cost (i:ℤ) {j:Fin 12} (hj:j < 8) (x y:ℝ):
  Cost ((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i j (std x) • (Body.base (Stage.rect S W H))) ((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i j (std y) • (Body.base (Stage.rect S W H)))
   ((x-y)^2*2):=by
 rw [mul_comm]
 apply ((t.any_axis S W H i hj ((HasSt.of_std x).sub (.of_std y))).move ((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i j (std y))).change
 have k:=((t.cruise S).beats W H).add i j
  (HasSt.of_std y).bdd ((HasSt.of_std x).sub (.of_std y)).bdd
 rw [add_sub_cancel] at k
 rw [Flag.nd,Arena.Pt.d_comm]
 exact k
def axes (v:Phase):=
 (Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) 0 0 (std v.1) • (Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) (-1) 1 (std v.2) • (Body.base (Stage.rect S W H))
lemma axes_swap (x y):axes S W H (x,y) =
  (Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) (-1) 1 (std y) • (Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) 0 0 (std x) • (Body.base (Stage.rect S W H)):=by
 have k:=((t.cruise S).beats W H).comm 0 (-1) (i:=0) (j:=1) (.inr (by decide))
  (HasSt.of_std x).bdd (HasSt.of_std y).bdd
 simp only [axes,← mul_smul,k.eq]
lemma axes_ray (i:ℤ) {x u} (l:HasSt x u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)) i 2 x • (Body.base (Stage.rect S W H))).nd (axes S W H (back (r.θ z) (ray (r.θ z) i u)))) (1):=by
 unfold axes
 apply ((t.cruise S).beats W H).formula i (by decide) l
 all_goals
  convert HasSt.of_std _ using 1
  simp [back,ray,Pas.Roll.va,Pas.Roll.vb]
  ring
lemma axes_zero:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((Body.base (Stage.rect S W H))).nd (axes S W H 0)) (1):=by
 have k:=t.axes_ray S W H 0 HasSt.zero
 rw [show ray (r.θ z) 0 0=0 by simp [ray],back_zero] at k
 have m:=t.home S W H 0 HasSt.zero
 rw [zero_pow (by decide:2 ≠ 0),mul_zero] at m
 let f:=(F.strike (S.rectM W H).deck S.unit) 0 2 0 • (S.rect W H).base
 have d:Much (2) (((S.rect W H).base).nd f) (1):=by
  rw [Flag.nd,Arena.Pt.d_comm]; exact m.tiny
 have s:=((Body.base (Stage.rect S W H))).unitPt.d_triangle f.unitPt (axes S W H 0).unitPt
 exact Grow.trans_much (.of_abs_le ((abs_of_nonneg (Arena.Pt.d_nonneg ..)).le.trans (s.trans (le_abs_self _)))) (d.add k)
lemma rect_ready:(S.rect W H).Ready:=by
 apply grid_ready _ (r.θ z) (axes S W H)
 ·intro x y c
  rw [t.axes_swap,t.axes_swap]
  exact (t.axis_cost S W H 0 (j:=0) (by decide) x y).move _
 ·intro x y c
  unfold axes
  exact (t.axis_cost S W H (-1) (j:=1) (by decide) x y).move _
 ·intro k
  match k with
  | Token.zero=>
   change Much (2) (((S.rect W H).base).nd (axes S W H (back (r.θ z) 0))) (1)
   rw [back_zero]; exact t.axes_zero S W H
  | Token.tap i _ l=>exact t.axes_ray S W H i (has_sts l)
  | Token.pair v=>
   change Much (2) ((((F.strike (S.rectM W H).deck S.unit) 0 0 (std v.1)*(F.strike (S.rectM W H).deck S.unit) (-1) 1 (std v.2)) • (S.rect W H).base).nd
    (axes S W H (back (r.θ z) (two (r.θ z) v)))) (1)
   rw [back_two S.sin,axes,mul_smul,Flag.nd,Arena.Pt.d_self]
   exact fun k=>one_ne_zero k.eq_zero
end Take
end RankCircuits.Por
-- OAI.NumberTheory.EllipticRank.ANG.Algebra
namespace EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open LEX.Env
variable {k l:Sector ι} {m n:ℕ} [NeZero m] [NeZero n]
variable {x y:E.Ω→ZMod m}
lemma trim_path (t:List (Face ι)) (h:Typed k x):
  Path t x (trim t k x):=by
 induction t generalizing k x with
 | nil=>rw [trim]; exact Agree.refl x
 | cons f t ih=>
  rw [trim]
  cases slice k f with
  | all low=>exact ⟨_,.low (.inr ⟨_,h,low⟩),ih h⟩
  | none ne high=>
   exact ⟨_,.high (.inr ⟨_,h,high⟩) ne,.low (fun _ _=>.inl rfl)⟩
  | split s=>
   exact ⟨_,⟨.inr ⟨_,s.left_typed h,s.low⟩,_,.inr ⟨_,s.right_typed h,s.high⟩,
    fun e=>(s.ne e).elim,s.agree h⟩,ih (s.left_typed h)⟩
lemma trim_on {r:Set E.lex.Root} (t:List (Face ι)) (h:Typed k x) (g:On r x):
  On r (trim t k x):=by
 induction t generalizing k x with
 | nil=>simpa [trim]
 | cons f t ih=>
  rw [trim]
  cases slice k f with
  | all low=>exact ih h g
  | none=>exact On.const _
  | split s=>exact ih (s.left_typed h) ((s.pad_on h g).map Prod.fst)
lemma trim_support (t:List (Face ι)) (h:Typed k x):
  trim t k x=0 ∨ ∃ l≤k,(∀ f ∈ t,l.carrier ⊆ side f)∧Typed l (trim t k x):=by
 induction t generalizing k x with
 | nil=>rw [trim]; exact .inr ⟨_,le_rfl,by simp,h⟩
 | cons f t ih=>
  rw [trim]
  cases slice k f with
  | all low=>
   rcases ih h with e|⟨l,m,j,u⟩
   ·exact .inl e
   exact .inr ⟨_,m,List.forall_mem_cons.mpr ⟨fun _ p=>low (m p),j⟩,u⟩
  | none=>exact .inl rfl
  | split s=>
   rcases ih (s.left_typed h) with e|⟨l,m,j,u⟩
   ·exact .inl e
   exact .inr ⟨_,m.trans s.l_le,List.forall_mem_cons.mpr ⟨fun _ p=>s.low (m p),j⟩,u⟩
private lemma trim_sector (l:Sector ι) (h:Typed k x):
  trim l.faces.toList k x=0 ∨
   ∃ j≤k,j≤l∧Typed j (trim l.faces.toList k x):=by
 rcases trim_support l.faces.toList h with e|⟨j,m,n,t⟩
 ·exact .inl e
 exact .inr ⟨_,m,fun _ p=>
  Sector.mem_iff_faces.mpr (fun _ q=>n _ (by simpa) p),t⟩
section Colorful
variable {x:E.Ω→A} {y:E.Ω→B}
lemma Typed.color (h:Typed k x):Colorful x:=⟨_,h⟩
namespace Colorful
lemma start (h:Colorful x):Typed (origin x) x:=
 Classical.epsilon_spec h
lemma supp (h:Colorful x):On Set.univ x:=h.start.on_
lemma map (h:Colorful x) (f:A→B):Colorful (fun u=>f (x u)):=
 (h.start.map f).color
lemma constant (a:A):Colorful (fun _:E.Ω=>a):=
 ⟨Classical.ofNonempty,.constant _⟩
lemma by_pair {z:E.Ω→D} (h:Colorful x) (j:Colorful y)
  (e:∀ u v,x u=x v→y u=y v→z u=z v):Colorful z:=
 ((h.start.mono (hull_left ..)).by_pair (j.start.mono (hull_right ..)) e).color
lemma zero [Zero A]:Colorful (0:E.Ω→A):=constant 0
lemma neg [Neg A] (h:Colorful x):Colorful (-x):=h.map _
lemma add [Add A] {y:E.Ω→A} (h:Colorful x) (j:Colorful y):Colorful (x+y):=
 h.by_pair j fun _ _=>congrArg₂ (·+·)
lemma sub [Sub A] {y:E.Ω→A} (h:Colorful x) (j:Colorful y):Colorful (x - y):=
 h.by_pair j fun _ _=>congrArg₂ (·-·)
lemma mul [Mul A] {y:E.Ω→A} (h:Colorful x) (j:Colorful y):Colorful (x*y):=
 h.by_pair j fun _ _=>congrArg₂ (·*·)
lemma sum {I:Type} [AddCommMonoid A] {s:Finset I} {x:I→E.Ω→A}
  (h:∀ i ∈ s,Colorful (x i)):Colorful (∑ i ∈ s,x i):=
 Finset.sum_induction _ _ (fun _ _=>add) zero h
end Colorful
end Colorful
lemma proj_path (k:Sector ι) (h:Colorful x):Path k.faces.toList x (proj k x):=
 trim_path _ h.start
lemma proj_on (k:Sector ι) (h:Colorful x) {r:Set E.lex.Root} (g:On r x):
  On r (proj k x):=
 trim_on _ h.start g
lemma proj_typed (k:Sector ι) (h:Colorful x):Typed k (proj k x):=by
 unfold proj
 rcases trim_sector k h.start with e|⟨_,_,j,t⟩
 ·rw [e]
  exact .zero
 exact t.mono j
lemma proj_holds {b:Realm E} {p:Temp ι} (k:Sector ι) (h:Colorful x)
  (m:b.Holds x p):b.Holds (proj k x) p:=
 (proj_path k h).holds m
lemma proj_agree (k:Sector ι) (h:Colorful x) (j:Colorful y) (m:Agree x y):
  Agree (proj k x) (proj k y):=
 (proj_path k h).agree (proj_path k j) m
lemma proj_black (k:Sector ι) (h:Colorful x) (m:Black x):
  Black (proj k x):=
 fun _ _=>proj_holds k h (m ..)
lemma proj_zero (k:Sector ι):Black (proj k (0:E.Ω→ZMod m)):=
 proj_black k .zero .zero
lemma proj_add (k:Sector ι) (h:Colorful x) (j:Colorful y):
  Agree (proj k (x+y)) (proj k x+proj k y):=
 (proj_path k (h.add j)).agree ((proj_path k h).add (proj_path k j)) (.refl _)
lemma proj_map (k:Sector ι) (h:Colorful x) (f:ZMod m →+ ZMod n):
  Agree (proj k (fun u=>f (x u))) (fun u=>f (proj k x u)):=
 (proj_path k (h.map f)).agree ((proj_path k h).map f) (.refl _)
lemma proj_neg (k:Sector ι) (h:Colorful x):
  Agree (proj k (-x)) (-proj k x):=
 (proj_path k h.neg).agree ((proj_path k h).neg) (.refl _)
lemma proj_sub (k:Sector ι) (h:Colorful x) (j:Colorful y):
  Agree (proj k (x-y)) (proj k x - proj k y):=by
 rw [sub_eq_add_neg,sub_eq_add_neg]
 exact (proj_add k h j.neg).trans ((Agree.refl _).add (proj_neg k j))
lemma proj_sum (k:Sector ι) {I:Type} {s:Finset I} {x:I→E.Ω→ZMod m}
  (h:∀ i ∈ s,Colorful (x i)):
  Agree (proj k (∑ i ∈ s,x i)) (∑ i ∈ s,proj k (x i)):=by
 classical induction s using Finset.induction with
 | empty=>simp [proj_zero]
 | insert i s is ih=>
  rw [Finset.sum_insert is,Finset.sum_insert is]
  rw [Finset.forall_mem_insert] at h
  obtain ⟨a,b⟩:=h
  exact (proj_add k a (.sum b)).trans ((Agree.refl _).add (ih b))
lemma proj_of_typed (h:Typed k x):Agree (proj k x) x:=
 (proj_path k h.color).agree (.low fun f m=>
  .inr ⟨_,h,fun _ s=>Sector.mem_iff_faces.mp s f (by simpa using m)⟩)
  (.refl _)
lemma proj_support (l:Sector ι) (h:Typed k x):
  Black (proj l x) ∨ ∃ y j,Agree (proj l x) y∧j≤k∧j≤l∧Typed j y:=by
 have a:=(proj_path l h.color).agree (trim_path _ h) (.refl _)
 rcases trim_sector l h with e|⟨_,m,j,t⟩
 ·left
  simpa [e] using a
 exact .inr ⟨_,_,a,m,j,t⟩
lemma proj_orthogonal (h:Typed k x)
  (d:Disjoint (interior (k:Set (Slope ι))) (interior (l:Set (Slope ι)))):
  Black (proj l x):=by
 rcases proj_support l h with m|⟨_,j,_,p,q,_⟩
 ·exact m
 obtain ⟨s,g⟩:=j.solid
 exact (Set.disjoint_left.mp d (interior_mono p g) (interior_mono q g)).elim
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.Apex.Bank.Rig
noncomputable section
open scoped Classical
namespace EllipticRank.Apex
open RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
namespace Reel
variable (D:Reel T N L)
structure Rig (b:Log S P α) (q p:ℝ):Prop where
 finite: ⊥ < T.cost b.1
 sound (u):b≤u→D.Sound u
 diff (i):T.Dial b (L.U i) (D.diff i)
 tone (s):T.Dial b (N.span s) (D.tone s)
 note (e z):T.Dial b (N.pan z) (D.note e z)
 ask:T.Reach b q (T.Passes (Ask J L D.f))
 full:T.Reach b p (T.Passes (Full L D.f))
 finish (g:J.Good) {d:ℝ} (hd:1≤d) {k:F.I→ℝ} (hn:∀ i,0≤k i)
  {x} (win:T.Reach b x
   (fun u=>T.Passes (Full L D.f) u∧T.Shines D.w d k u)):
  p+((∑ s,d*C.mass (J.D s))+F.payoff J.R J.q k)≤x
variable {R:T.Rehearsal}
lemma play_old
  (word:R.J.word=readout D.f) (center:R.J.center=0)
  (i):R.Plays (D.old i):=by
 refine Rehearsal.play_word _ (fun t=>?_)
 have h:=t.held
 rw [word,Word.all_map,center,readout_all _ _ (by intro _ _ _; rfl)] at h
 exact h i
abbrev base (R:T.Rehearsal) (B:Block R.J):Log S P α:=⟨_,B.physical⟩
lemma exist_rig (e:Hydro T.E)
  {ts} (g:Valid T.c ts) (finite: ⊥ < T.cost 0)
  {f:I→α→P} (held:∀ i,T.c.Holds (S.core 0) (f i))
  (unit:∀ i k,‖f i k‖≤1)
  (q p:ℝ) (eq:T.endpoint ts (Ask J L f)=q) (ep:T.endpoint ts (Full L f)=p)
  (r:N.Route L):
  ∃ (D:Reel T N L),∃ b,D.Rig b q p:=by
 obtain ⟨c⟩:=Cage.nonempty J.slot
 obtain ⟨R,w,word,center,le,amp⟩:=lift e g finite c (readout f)
  ((readout_all _ _ (by intro _ _ _; rfl)).mpr held)
 let D:Reel T N L:=⟨r,f,w⟩
 have sw (s):R.Plays (T.sw D.w s):=Rehearsal.play_sw le s
 have tone (s):R.Plays (D.tone s):=(sw _).cut (N.win s).cell
 have share (i):R.Plays (D.share i):= .sum tone _
 have trem (e j):R.Plays (D.trem e j):=
  Rehearsal.Plays.sum (f:=fun t:N.Fine × N.Fine=>D.tone t.1*D.tone t.2)
   (fun _=>(tone _).mul (tone _)) _
 have a:∀ᶠ B in R.stage,∀ i,T.Dial (base R B) (L.U i) (D.diff i):=
  eventually_all.mpr fun i=>
   (((D.play_old word center i).sub (share i)).dial (L.win i)).mono
    fun _ h=>h _ le_rfl
 have s:∀ᶠ B in R.stage,∀ i,T.Dial (base R B) (N.span i) (D.tone i):=
  eventually_all.mpr fun i=>
   ((sw i.1).dial (N.win i)).mono fun _ h=>h _ le_rfl
 have n:∀ᶠ B in R.stage,∀ e z,T.Dial (base R B) (N.pan z) (D.note e z):=
  eventually_all.mpr fun e=>eventually_all.mpr fun z=>
   ((trem e z.1).dial (N.screen z)).mono fun _ h=>h _ le_rfl
 obtain ⟨B,⟨l,h⟩,d,t,v⟩:=(amp.and (a.and (s.and n))).exists
 have valid:=full_valid L held g
 refine ⟨D,base R B,h.finite,fun u m=>D.sound u (l.trans m) unit,d,t,v,
  h.start (ask_valid J L held g) q eq.le,
  h.start valid p ep.le,?_⟩
 intro good d hd k hn x win
 have price:=h.finish valid _ good.wet good.rate hd hn win
 rw [ep,←EReal.coe_add] at price
 exact EReal.coe_le_coe_iff.mp price
end Reel
end EllipticRank.Apex
end
-- OAI.NumberTheory.EllipticRank.Low.Performance
namespace EllipticRank.Low
open RankCircuits NSA Growth
open HX Square
open Obj Cable
theorem zone_double_pair {plain} (z:Plates plain) {x y} (p) (U:((HX.Obj.prod (z.V x) (z.V y))).Sub):
  (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p U.zone)).zone=z.red₂ p U.zone:=by
 change _ ⊓ ((z.red₂ p (z.v x)).prod (z.red₂ p (z.v y))) ⊔ (z.den₂ p).prod (z.den₂ p)=_
 rw [← z.red_den]
 unfold Chassis.red₂
 rw [← z.Q.red_prod,← z.Q.red_prod,inf_eq_left.mpr (z.Q.red_mono p U.hi),
  sup_eq_left.mpr (z.Q.red_mono p U.lo)]
theorem Booth.Facet.gentle {b:Booth} {p w} {X:b.Q.H.Obj} (h:b.Facet p w X):
  h.gate.Gentle:=⟨fun e k=>h.roll e k,fun e k=>h.back e k⟩
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
theorem match_double (x p) {U u} (e:(a.gate x).Matches U u):
  (a.gateD x p).Matches (z.onDouble p U) (a.kit.out.onDouble p u):=by
 rw [gateD_eq]
 apply (a.ruby x p).test.mpr
 rw [zone_double,zone_double]
 exact a.b.hit_red p ((a.pale x).test.mp e)
theorem match_pair (x y p) {U u} (e:((a.gate x).prod (a.gate y)).Matches U u):
  ((a.gateD x p).prod (a.gateD y p)).Matches
   (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p U.zone))
   (((HX.Obj.prod (a.kit.out.V₂ x p) (a.kit.out.V₂ y p))).hull (a.kit.out.red₂ p u.zone)):=by
 rw [gateD_eq,gateD_eq,Lamp.Lit.gate_prod]
 rw [show (a.gate x).prod (a.gate y)=_ from (a.pale x).gate_prod (a.pale y)] at e
 apply Lamp.Lit.test _ |>.mpr
 rw [zone_double_pair z,zone_double_pair a.kit.out]
 exact a.b.hit_red p ((Lamp.Lit.test _).mp e)
set_option maxHeartbeats 500000 in
abbrev performance:Render z r a.kit where
 tune:=a.b.tune
 unit:=rfl
 one:=rfl
 V:=a.gate
 V₂:=a.gateD
 gentle_V₂ x p:=(a.glaze x p).gentle
 Vy x p:=(a.middle x p).gate
 gentle_Vy x p:=(a.middle x p).gentle
 Y s p m:=(a.gem s p m).gate
 gentle_Y s p m:=(a.gem s p m).gentle
 Y₂ s p:=(a.first s p).gate
 gentle_Y₂ s p:=(a.first s p).gentle
 Lens s t p:=(a.face s t p).gate
 gentle_Lens s t p:=(a.face s t p).gentle
 film:=a.film
 tray s p q m:=(a.first s p).match_into (z.tray s p q m)
 cost:=a.span_cost
 permit:=rfl
 vx x y A:=a.maps_carry (z.vx x y A) (a.funds.vx x y A)
 ev s x:=a.maps_carry (z.ev s x) (a.funds.ev s x)
 br s A:=a.maps_carry (z.br s A) (a.funds.br s A)
 res s t:=a.maps_carry (z.res s t) (a.funds.res s t)
 rad s u:=a.maps_carry (z.rad s u) (a.funds.rad s u)
 vy p x y A:=(a.middle x p).maps_down (a.middle y p) (z.vy p x y A)
 vy₂ p x y A:=(a.glaze x p).maps_down (a.glaze y p) (z.vy₂ p x y A)
 ey s p x:=(a.middle x p).maps_down (a.gem s p .canon) (z.ey s p x)
 resY s t p m:=(a.gem s p m).maps_down (a.gem t p m) (z.resY s t p m)
 radY s p m u:=(a.gem s p m).maps_down (a.gem s p m) (z.radY s p m u)
 fly s p m n A:=(a.gem s p m).maps_down (a.gem s p n) (z.fly s p m n A)
 ey₂ s p x:=(a.glaze x p).maps_down (a.first s p) (z.ey₂ s p x)
 ver₂ s p A:=(a.first s p).maps_down (a.first s p) (z.ver₂ s p A)
 res₂ s t p:=(a.first s p).maps_down (a.first t p) (z.res₂ s t p)
 lo s t p:=(a.gem s p .canon).maps_down (a.face s t p) (z.lo s t p)
 hi s t p:=(a.gem t p .canon).maps_down (a.face s t p) (z.hi s t p)
 focus s t u v p:=(a.face s t p).maps_down (a.face u v p) (z.focus s t u v p)
 beam s t p A B:=(a.face s t p).maps_down (a.face s t p) (z.beam s t p A B)
 cut p x y:=(a.middle x p).maps_down (a.middle y p) (z.cut p x y)
 arc p x u v:=(a.middle x p).maps_down (a.middle x p) (z.arc p x u v)
 pour s p q m:=by
  have h:=((a.first s p).sub (z.tray s p q m)).maps_down (a.gem s p m) (z.pour s p q m)
  rw [Booth.Facet.gate_sub] at h
  exact h
 slice:=a.slice
 double:=a.match_double
 red_pair:=a.match_pair
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Por.Vanes
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Take
variable (t:Take F ξ ε) (S:Stage F ξ ε r)
  {a:Slot} {i:ℤ} {h:(fixed Real)}
lemma ambient (ha:r.Tag ε i a) (H:Size h ε):
  Proportional (S.dye a h):=
 ⟨(S.choir (S.sector ha)).volume,(S.bar ha H).volume,
  _,z.main.barDye_homothetic S.has (S.pos H).le (S.below H) .canon⟩
include t
lemma concert:S.Concert:=fun W H=>t.rect_ready S W H
variable (ha:r.Tag ε i a) (H:Size h ε)
abbrev flute:=(S.bar ha H).car (Stage.Concert.bar (t.concert S) ha H)
lemma flute_law:(t.flute S ha H).law=S.hall.law:=
 ((S.bar ha H).law_eq _).symm.trans (Stage.Concert.bar_law (t.concert S) ha H)
lemma dry_seen:(t.flute S ha H).Seen 0 ((S.dye a h).map (t.cold a)):=by
 rw [S.dye_base ha H]
 exact (S.bar ha H).base_seen _
lemma wet_seen {x u} (l:HasSt x u):
  (t.flute S ha H).Seen (fun v=>u*axis (r.θ z) i v) ((S.dye a h).map (t.wave a x)):=by
 rw [← lin_ray,← (has_sts l.bdd).unique l,S.dye_wave ha H l.bdd]
 exact (S.bar ha H).motion _ (Token.tap i x l.bdd)
lemma moment (i:ℤ):
  ∫ v,axis (r.θ z) i v ^ 2 ∂S.hall.law=2:=by
 have l:HasSt (1:(fixed Real)) 1:=HasSt.one
 let k:=Token.tap i 1 l.bdd
 have e:=S.hall.speed_st (Stage.Concert.hall (t.concert S)) k
 have p:=e.unique ((t.cruise S).rect_fin l.bdd i S.radius S.radius).st
 rw [t.rect_pace S _ _ _ _] at p
 change (∫ v,lin (ray (r.θ z) i (sts (1:(fixed Real)))) v ^ 2 ∂S.hall.law)=_ at p
 rw [(has_sts l.bdd).unique l,lin_ray] at p
 simpa using p
lemma projects (i:ℤ):MeasurePreserving (axis (r.θ z) i) S.hall.law Window.gauss:=by
 obtain ⟨a,ha,_⟩:=S.zone.slot i S.radius
 have y:=t.first (S.sector ha)
 have v:=t.wet_seen S ha S.radius HasSt.one
 simp only [one_mul] at v
 have m:HasSt ((t.wave a 1).nd (t.cold a)^2) 2:=by
  simpa [t.wave_zero (S.sector ha)] using! t.chord (S.sector ha) HasSt.one HasSt.zero
 have e:=(y.nd_sq (t.center _)).unique m
 refine ⟨axis_measurable ..,?_⟩
 rw [← t.flute_law S ha S.radius,
  ← (ambient S ha S.radius).marginal (t.center _) (t.dry_seen S ha S.radius) y v]
 ·exact (Car.gauss y (t.center _) (t.first_tail (S.sector ha))).map_eq
 ·rw [t.flute_law,t.moment]; simpa using e
lemma relabel {f A} (p:(t.base (S.sector ha)).Seen f A):
  (t.flute S ha H).Seen (fun v=>f (axis (r.θ z) i v,0))
   (z.main.barDy a r.p .canon (z.main.G.res h) A):=by
 let d (v:Phase):Phase:=(axis (r.θ z) i v,0)
 rw [S.dye_eq]
 refine (ambient S ha H).relabel (φ:=d) _ _ ?_ ?_ ?_ p
 ·intro g k
  have l:=pl_lin (ray (r.θ z) i 1)
  rw [lin_ray] at l; simp only [one_mul] at l
  exact pl_comp (φ:=d) l (PL.const _) k
 ·refine ⟨(axis_measurable ..).prodMk measurable_const,?_⟩
  rw [t.flute_law,t.law,coldLaw,← (t.projects S i).map_eq,
   Measure.map_map (by fun_prop) (axis_measurable ..)]
  rfl
 ·rintro ⟨x,y⟩
  refine ⟨_,t.runs _ (.of_std x) y,?_⟩
  rw [show lin (x,y) ∘ d=fun v=>x*axis (r.θ z) i v by
   funext v; simp [d,lin]]
  exact t.wet_seen S ha H (.of_std x)
end Take
end RankCircuits.Por
-- OAI.NumberTheory.EllipticRank.ANG.Product
namespace EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
variable {m:ℕ} [NeZero m]
variable {k l j:Sector ι}
variable {x y z:E.Ω→ZMod m}
lemma Realm.Holds.product {a b c:Temp ι} {R:Realm E}
  (h:R.Holds x a) (s:R.Holds y b) (tx:Typed k x) (ty:Typed l y)
  (eq:∀ p ∈ k.cone,∀ q ∈ l.cone,p+q ∈ j.cone→(p+q) none=1 →
   ∀ t,c t (p+q)≤a t p+b t q):
  R.Holds (proj j (x*y)) c:=by
 choose f left right high using fun t=>
  balance (fun p hp q hq r e=>eq p hp q hq r e t)
 have m:=tx.color.mul ty.color
 exact (proj_holds j m ((h.move tx left).mul (s.move ty right))).move (proj_typed j m) high
lemma Realm.Holds.product_vert {a b c:ℝ} {R:Realm E}
  (h:R.Held x a) (s:R.Held y b) (tx:Typed k x) (ty:Typed l y)
  (eq:∀ p ∈ k.cone,∀ q ∈ l.cone,p+q ∈ j.cone→(p+q) none=1 →
   c≤a*p none+b*q none):
  R.Held (proj j (x*y)) c:=
 h.product s tx ty fun p hp q hq r e t=>by
  simpa only [vert,smul_apply,coord_apply,e,smul_eq_mul,mul_one]
   using eq p hp q hq r e
lemma Black.product (h:Black x) (tx:Colorful x) (ty:Typed l y)
  (dis:Disjoint (l:Set (Slope ι)) (j:Set (Slope ι))):
  Black (proj j (x*y)):=by
 intro R c
 choose f low high using fun t=>across dis (vert t t) (c t)
 have m:=tx.mul ty.color
 exact (proj_holds j m ((h R f).mul ((R.ground y).move ty low))).move (proj_typed j m) high
lemma Agree.product (h:Agree x z) (tx:Colorful x) (tz:Colorful z) (ty:Typed l y)
  (dis:Disjoint (l:Set (Slope ι)) (j:Set (Slope ι))):
  Agree (proj j (x*y)) (proj j (z*y)):=by
 apply (proj_sub j (tx.mul ty.color) (tz.mul ty.color)).black
 rw [← sub_mul]
 exact Black.product h (tx.sub tz) ty dis
lemma product_missing (tx:Typed k x) (ty:Typed l y)
  (h:∀ p ∈ interior k.cone,∀ q ∈ interior l.cone,
   p+q ∈ interior j.cone→(p+q) none=1→False):
  Black (proj j (x*y)):=by
 apply proj_orthogonal
  ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..)))
 rw [Set.disjoint_left]
 intro r m n
 obtain ⟨p,hp,q,hq,e⟩:=hull_interior ((Sector.dir_mem_interior_cone r).mpr m)
 exact h p hp q hq (e.symm ▸ (Sector.dir_mem_interior_cone r).mpr n) (by rw [e,dir_none])
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Refine
namespace EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
variable {m:ℕ} [NeZero m]
variable {k l j:Sector ι}
variable {x y z:E.Ω→ZMod m}
open Set
lemma side_strict {f:Face ι} (ne:f ≠ 0) (low:k.carrier ⊆ side f)
  {p:Mom ι} (m:p ∈ interior k.cone):f p < 0:=by
 have h:k.cone ⊆ f ⁻¹' Iic 0:=fun _=>side_cone low
 have t:=interior_mono h m
 rw [interior_half ne] at t
 exact t
def Facing (k l:Sector ι):Prop:=
 k≤l ∨ Disjoint (interior k.cone) l.cone
private def Fixed (k:Sector ι) (f:Face ι):Prop:=
 k.carrier ⊆ side f ∨ (f ≠ 0∧k.carrier ⊆ side (-f))
private lemma Fixed.down {f:Face ι} (m:Fixed k f) (e:l≤k):Fixed l f:=by
 rcases m with a|⟨n,a⟩
 ·exact .inl fun _ u=>a (e u)
 ·exact .inr ⟨n,fun _ u=>a (e u)⟩
private lemma facing (m:∀ f ∈ l.faces,Fixed k f):Facing k l:=by
 by_cases d:Disjoint (interior k.cone) l.cone
 ·exact .inr d
 rw [Set.not_disjoint_iff] at d
 obtain ⟨p,i,j⟩:=d
 refine .inl fun _ u=>Sector.mem_iff_faces.mpr fun f fm=>?_
 rcases m f fm with a|⟨n,a⟩
 ·exact a u
 ·have t:=side_strict (neg_ne_zero.mpr n) a i
  rw [neg_apply,neg_lt_zero] at t
  exact (t.not_ge (Sector.facets_le j f fm)).elim
private lemma refine_rec (P:(E.Ω→ZMod m)→Prop)
  (add:∀ x y z,Colorful x → Colorful y → Colorful z →
   Agree x (y+z)→P y→P z→P x)
  (L:List (Face ι)) (t:Typed k x)
  (cell:∀ j≤k,(∀ f ∈ L,Fixed j f)→∀ y,Typed j y→P y):P x:=by
 induction L generalizing k x with
 | nil=>exact cell _ le_rfl (by simp) x t
 | cons f L ih=>
  have step (j) (le:j≤k) (m:Fixed j f) (y) (s:Typed j y):P y:=
   ih s fun i u c=>cell i (u.trans le)
    (List.forall_mem_cons.mpr ⟨m.down u,c⟩)
  cases slice k f with
  | all h=>exact step _ le_rfl (.inl h) _ t
  | none n h=>exact step _ le_rfl (.inr ⟨n,h⟩) _ t
  | split s=>
   exact add x _ _ t.color (s.left_typed t).color (s.right_typed t).color
    (s.agree t) (step _ s.l_le (.inl s.low) _ (s.left_typed t))
    (step _ s.r_le (.inr ⟨s.ne,s.high⟩) _ (s.right_typed t))
lemma Typed.refine (t:Typed k x)
  {I:Type} (l:I→Sector ι) (S:Finset I)
  (P:(E.Ω→ZMod m)→Prop)
  (add:∀ x y z,Colorful x → Colorful y → Colorful z →
   Agree x (y+z)→P y→P z→P x)
  (cell:∀ j≤k,(∀ i ∈ S,Facing j (l i))→∀ y,Typed j y→P y):P x:=
 refine_rec P add (S.toList.flatMap (fun i=>(l i).faces.toList)) t fun j le m=>
  cell j le fun i mi=>facing fun f mf=>m f (List.mem_flatMap.mpr
   ⟨i,by simpa,by simpa⟩)
lemma slope_disjoint (d:Disjoint (interior k.cone) (interior l.cone)):
  Disjoint (interior (k:Set (Slope ι))) (interior (l:Set (Slope ι))):=
 Set.disjoint_left.mpr fun _ m n=>
  Set.disjoint_left.mp d ((Sector.dir_mem_interior_cone _).mpr m)
   ((Sector.dir_mem_interior_cone _).mpr n)
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.Apex.Bank.Ticket
noncomputable section
open scoped Classical
namespace EllipticRank.Apex
open RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
namespace Reel
def coverFee (a:Pitch N):=∑ s,a s*C.mass (N.span s)
lemma coverFee_flat {d:ℝ} (dn:0≤d) (N:Lens J):
  coverFee (N:=N) (fun _=>d)≤∑ s,d*C.mass (J.D s):=by
 rw [coverFee,Fintype.sum_sigma]
 refine Finset.sum_le_sum (fun s _=>?_)
 rw [←Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left (N.x s).mass dn
variable {D:Reel T N L} {b:Log S P α} {q p:ℝ}
namespace Rig
variable (r:D.Rig b q p)
def Ticket (_:D.Rig b q p) (e:Edges F) (x:ℝ) (a:Pitch N) (n:Bass N):=
 T.Reach b (x+coverFee a) (D.Tune e a n)
lemma call (fit:J.Fits L):r.Ticket J.has (q+L.cap)
  (fun _=>0) (fun z=>J.h z.1.1):=
 (r.ask.drive r.diff L.win (fun i u h=>(r.sound u h).diff i)
  (fun _=>fit.pos.le)).map
   (fun u h g=>(r.sound u h).asked fit g.1 g.2)
   (by simp [coverFee,Desk.cap])
lemma bid (fit:J.Fits L) {e:Edges F} {a:Pitch N} {n:Bass N}
  (lo:∀ s,L.d≤a s)
  (sum:∀ z s t,N.Hits z s t→e z.1 s.1 t.1→n z≤a s+a t):
  r.Ticket e p a n:=
 (r.full.drive r.tone N.win (fun s u h=>(r.sound u h).tone s)
  (fun s=>fit.pos.le.trans (lo s))).map
   (fun _ _ g=>response g.1 g.2 lo sum) le_rfl
variable {r} {x y:ℝ} {a a' a'':Pitch N} {n n' n'':Bass N}
lemma Ticket.mid {e:Edges F}
  (h:r.Ticket e x a n) (h':r.Ticket e y a' n')
  (ma:∀ s,a'' s=(a s+a' s)/2)
  (mn:∀ z,n'' z=(n z+n' z)/2):
  r.Ticket e ((x+y)/2) a'' n'':=by
 have eq:coverFee a''=(coverFee a+coverFee a')/2:=by
  unfold coverFee
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _=>by rw [ma]; ring)
 rw [Ticket,eq,←add_div,add_add_add_comm]
 refine Reach.mid h h' ?_ r.finite
 refine .and (.all (fun i=>(r.diff i).trio _ _ _ (by ring)))
  (.and (.all (fun s=>(r.tone s).trio _ _ _ (ma s)))
     (.all (fun z=>(r.note e z).trio _ _ _ (mn z))))
lemma Ticket.swap (t:r.Ticket J.has x a n) (g:J.Good)
  (hi:∀ z s t,N.Hits z s t→J.has z.1 s.1 t.1 →
   ¬Fleet.kept z.1 s.1 t.1→n z≤a s+a t):
  r.Ticket Fleet.kept x a n:=
 Reach.map t (fun _ _ h=>h.swap g hi) le_rfl
lemma Ticket.redeem {d:ℝ} {k:F.I→ℝ}
  (t:r.Ticket Fleet.kept x (fun _=>d) (fun z=>2*d+k z.1.1))
  (g:J.Good) (one:1≤d) (le:L.d≤d) (ok:∀ i,0≤k i):
  p+F.payoff J.R J.q k≤x:=by
 have earn:=r.finish g one ok (Reach.map t
  (fun u h win=>win.flash g (r.sound u h) le) le_rfl)
 linarith only [earn,coverFee_flat (zero_le_one.trans one) N]
variable (r) {δ:ℝ}
lemma opening (A:N.Focus L.d δ) (g:J.Good) (fit:J.Fits L):
  r.Ticket Fleet.kept ((q+L.cap+p)/2) A.a (fun z=>A.b z+J.h z.1.1/2 - δ):=by
 have b:r.Ticket J.has p (fun s=>2*A.a s) (fun z=>2*A.b z-2*δ):=by
  refine r.bid fit (fun s=>by linarith only [A.lo s,fit.pos]) (fun z s t hit has=>?_)
  by_cases h:Fleet.kept z.1 s.1 t.1
  ·linarith only [(abs_le.mp (A.equal _ _ _ hit h)).1]
  linarith only [A.high _ _ _ hit has h,fit.pos]
 refine Ticket.swap ((r.call fit).mid b (fun _=>by ring) (fun _=>by ring))
  g (fun z s t hit has off=>?_)
 linarith only [A.high _ _ _ hit has off,fit.pos,fit.low z.1.1]
include r in
lemma settle (A:N.Focus L.d δ) (g:J.Good) (fit:J.Fits L)
  (ok:∀ i,0≤J.h i/4 - δ):
  p+4*F.payoff J.R J.q (fun i=>J.h i/4 - δ)≤q+L.cap:=by
 obtain ⟨m,h⟩:=(finite_range A.a).bddAbove
 let d:=max m (max L.d 1)
 have big:m≤d:=le_max_left ..
 have one:1≤d:=le_max_of_le_right (le_max_right ..)
 have le:L.d≤d:=le_max_of_le_right (le_max_left ..)
 have b:r.Ticket Fleet.kept p (fun s=>2*d-A.a s) (fun z=>4*d-A.b z-δ):=by
  refine r.bid fit (fun s=>?_) (fun z s t hit kept=>?_)
  ·linarith only [show A.a s ≤ m from h ⟨s,rfl⟩,big,le]
  linarith only [(abs_le.mp (A.equal _ _ _ hit kept)).2]
 have earned:=Ticket.redeem ((r.opening A g fit).mid b
  (fun _=>by ring) (fun _=>by ring)) g one le ok
 linarith only [earned]
end Rig
end Reel
end EllipticRank.Apex
end
-- OAI.NumberTheory.EllipticRank.Low.Cast
namespace EllipticRank.Low
open RankCircuits NSA Growth
open HX Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
theorem maps_strut (x y M) (k:Descends (z.V x) (z.V y) (a.grid.strut M)):
  ∃ k':Descends (a.sheets.V x) (a.sheets.V y) (a.lineup.strut M),
   (a.gate x).Maps (a.gate y) k.hom k'.hom:=
 ⟨_,(a.pale x).maps (a.pale y) (a.lineup.strut M) k⟩
theorem crew:Crew a.kit.out:=by
 let:=a.pages
 exact {
  fly_mask_le:=fun {s p m} hs hp hm U f=>
   (a.gem s p m).stable (a.performance.fly s p m m _)
    (fun W=>z.fly_mask_le hs hp hm W f) U
  Y_off:=fun h p m=>a.gem_off h p m
  ht_v:=fun x=>a.b.beat_zero (a.cold_v x) (a.hit_v x) (z.ht_v x)
  vx_desc:=fun {x y A} h=>
   let ⟨k,e⟩:=z.vx_desc (a.performance.pass h)
   ⟨_,(a.performance.vx x y A).eq
    ((a.pale x).maps (a.pale y) (a.engine.track A) k) e⟩
  vy₂_desc:=fun {p x y A} hp h=>by
   obtain ⟨k,e⟩:=z.vy₂_desc hp (a.performance.pass h)
   have m:(a.gateD x p).Maps (a.gateD y p) (z.vy₂ p x y A) (a.kit.out.vy₂ p x y A):=
    a.performance.vy₂ p x y A
   rw [gateD_eq,gateD_eq] at m
   exact ⟨_,m.eq ((a.ruby x p).maps (a.ruby y p) (a.engine.track A) k) e⟩
 }
theorem pass_pages:Pages a.kit.out:=
 letI:=a.pages
 a.performance.pages a.crew
theorem ht_MM (s x y A):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (r.L.v) ((a.kit.out.height (a.kit.out.MM s x y A)).val) ((z.height (z.MM s x y A)/z.unit).val)):=by
 have m:=((a.performance.ev s x).prod (a.performance.ev s y)).preimage
  (a.performance.br s A).graph
 have eq:(a.performance.V x).prod (a.performance.V y)=_:=
  (a.pale x).gate_prod (a.pale y)
 rw [eq] at m
 have k:=(Lamp.Lit.test _).mp m
 exact a.b.beat ⟨k.has,a.funds.mm s x y A⟩ k
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Por.Motion
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
omit [PlaceAPI] in
lemma Bridge.passes {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} {P:Board G}
  {a:Body P X} {b:Body P Y} {u:(HX.Hom (X) (Y))} {ha:a.Ready} {hb:b.Ready}
  (g:Bridge a b u):(a.car ha).Passes (b.car hb) u:=
 ⟨g.epi,fun h=>g.seen h⟩
namespace Take
variable (t:Take F ξ ε) (S:Stage F ξ ε r)
  {a:Slot} {i:ℤ} {h:(fixed Real)}
def winter (t:Take F ξ ε):
  Cold (F.ret y₀) (fun s w=>F.move s w y₀) ξ ε t.mod where
 car p:=t.base p
 law:=t.law
 center:=t.center
 res p q i l:=(t.cold_res p q i l).passes
 motion {s} p w x k:=by
  have m:=t.runs p k 0
  rw [t.wave_eq,angle,div_mul_cancel₀ _ (mul_ne_zero t.e.1.ne' (by
   intro h
   have g:=(trop_hsqrt s.a).2.trans (max_eq_left s.a_pos.le)
   rw [h,zero_pow (by decide:2≠0)] at g
   exact s.a_pos.ne' g.symm))] at m
  have e:lin (x,0)=fun v=>x*v.1:=by ext; simp [lin]
  exact e ▸ m
def summer (t:Take F ξ ε) (S:Stage F ξ ε r):Hot t.winter r where
 vane:=⟨S.hall.law,t.projects S⟩
 sector:=S.sector
 bar:=t.flute S
 bar_law:=t.flute_law S
 specialize:=t.relabel S
 bar_res p q H l:=(S.bar_res p q l H).passes
 bar_cut p H K l:=(S.bar_cut p H K l).passes
 lens p q l:=(S.lens p q l).car (Stage.Concert.lens (t.concert S) p q l)
 lens_law p q l:=((S.lens p q l).law_eq _).symm.trans
  (Stage.Concert.lens_law (t.concert S) t.narrow p q l)
 lo p q l H f e:=(S.lo p q l H f e).passes
 hi p q l H f e:=(S.hi p q l H f e).passes
 focus p q l p' q' x y:=(S.focus p q l p' q' x y).passes
 chamber W H:=(S.rect W H).car (t.concert S W H)
 chamber_law W H:=((S.rect W H).law_eq _).symm.trans
  (Stage.Concert.rect_law (t.concert S) W H)
 panel W H:=(S.rect W H).base_seen _
 shutter p D W H fit u e:=(S.bar_shutter W H p fit D u e).passes
 trim W H X Y x y:=(S.trim W H X Y x y).passes
def table:Table (F.ret y₀) (fun s w=>F.move s w y₀) ξ ε t.mod where
 cold:=t.winter
 hot _ good well:=t.summer (t.stage good well)
end Take
open Filter
theorem motion [SQ.Passage] [SQ.PassagePlus]
  (bright:Bright z) (lit:F.Lit) (pulse:F.Pulse):
  ∀ᶠ ξ in Slow,∀ᶠ ε in Slow,∃ m,
   Nonempty (Table (F.ret y₀) (fun s w=>F.move s w y₀) ξ ε m):=
 (Oath.take ⟨bright,pulse,lit⟩).mono fun _ h=>h.mono fun _ t=>⟨_,⟨t.table⟩⟩
end RankCircuits.Por
end OAI.NumberTheory
end
