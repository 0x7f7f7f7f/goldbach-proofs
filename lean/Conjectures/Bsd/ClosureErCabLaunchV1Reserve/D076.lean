import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D075
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip
variable {ι:Type*} {E S K:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]
def sweep (u:Pair E) (t:ℝ) (p:Pair E):Pair E:=
 ⟨p.site+ t• u.site,p.score+ t*u.score⟩
@[simp] lemma sweep_zero (u p:Pair E):sweep u 0 p= p:=by simp [sweep]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Good.union {r:Pair E} {F G} (h:Good r F) (g:Good r G):Good r (F∪G):=
 fun p hp=> (Finset.mem_union.mp hp).elim (h p) (g p)
lemma Good.sweep {r:Pair E} {F} (h:Good r F) {u:Pair E} (hu:u.score< 0)
   {s t} (ht:s≤ t):
   Good (sweep u s r) (F.image (sweep u t)):=by
 rintro _ hp
 obtain ⟨p,hm,rfl⟩:=Finset.mem_image.mp hp
 rcases h p hm with hp | rfl
 · exact .inl (add_lt_add_of_lt_of_le hp (mul_le_mul_of_nonpos_right ht hu.le))
 rcases ht.eq_or_lt with rfl | hlt
 · exact .inr rfl
 · exact .inl (by dsimp [Bose.sweep]; nlinarith)
namespace Heat
variable (L:Heat ι E K S) {r:Pair E} {F H:Finset (Pair E)}
def tariff (r p:Pair E):ℝ:=
 hingeCost (dist p.site r.site) ((r.score- p.score)/L.T)
def rate (u:Pair E):ℝ:=
 hingeCost ‖u.site‖ (-u.score/L.T)
lemma tariff_shift (u:Pair E) (t:ℝ) (p q:Pair E):
 L.tariff (sweep u t p) (sweep u t q)= L.tariff p q:=by simp [tariff,sweep]
lemma tariff_sweep (u:Pair E) {s t:ℝ} (h:s≤ t) (r:Pair E):
   L.tariff (sweep u s r) (sweep u t r)= (t-s)* L.rate u:=by
 rcases h.eq_or_lt with rfl | h
 · simp [tariff,hingeCost]
 have hp:t-s≠ 0:=sub_ne_zero.mpr h.ne'
 dsimp [tariff,sweep]
 rw [dist_add_left,dist_eq_norm, ← sub_smul,norm_smul,
   Real.norm_of_nonneg (sub_nonneg.mpr h.le)]
 unfold hingeCost rate
 rw [show-((r.score+ s* u.score- (r.score+ t* u.score))/L.T)=
    (t-s)* -(-u.score/L.T) by ring,mul_div_mul_left _ _ hp,mul_assoc]
 rfl
omit [NormedSpace ℝ E] in
lemma U_one_attach (p:Pair E) (h:Good r H) (hp:p.score< r.score∨ p=r):
  L.U r (insert p H)≤ L.U r H+ L.tariff r p:=by
 have h' :Good r (H∪ ({p}:Finset (Pair E)).image id):=
  h.union (by simpa [Good])
 have:=L.U_attach {p} r H id (fun _=> r) h' (by simp) (by simpa)
 simpa [tariff] using this
lemma U_sweep_le (hr:r∈ F) (hf:Good r F)
  {u:Pair E} (hu:u.score< 0)
  {s t:ℝ} (hst:s≤ t) (hh:Good (sweep u s r) H):
  L.U (sweep u s r) (H∪ F.image (sweep u t))≤
    L.U (sweep u s r) H+ (t-s)*L.rate u+ ∑ p∈ F,L.tariff r p:=by
 have h:=hf.sweep hu hst
 have hr' :=Finset.mem_image_of_mem (sweep u t) hr
 have e:insert (sweep u t r) H∪ F.image (sweep u t)= H∪ F.image (sweep u t):=by
  rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ hr')]
 rw [← e,← L.tariff_sweep u hst r]
 refine (L.U_attach F _ _ (sweep u t) (fun _=> sweep u t r)
  (e.symm ▸ hh.union h) (by simp) (fun p hp=> hf.sweep hu (le_refl t) _
    (Finset.mem_image_of_mem _ hp))).trans
    (add_le_add (L.U_one_attach _ hh (h _ hr'))
     (Finset.sum_le_sum (fun p _=> (L.tariff_shift u t r p).le)))
lemma U_sweep_ge (hr:r∈ F) (hf:Good r F)
  {u:Pair E} (hu:u.score< 0)
  {s t:ℝ} (hst:s≤ t):
  (t-s)*L.rate u≤ L.U (sweep u s r) (F.image (sweep u t)):=by
 have h:=hf.sweep hu hst
 have hr' :=Finset.mem_image_of_mem (sweep u t) hr
 rw [← L.tariff_sweep u hst r,tariff, ← L.U_wire (h _ hr')]
 exact L.U_mono h (Finset.singleton_subset_iff.mpr hr')
variable [Price.Geometry]
lemma U_sweep_mix (hf:Good r F) {u:Pair E} (hu:u.score< 0)
   {s a b c t:ℝ} (ha:s≤ a) (hb:s≤ b) (ht:t∈ Set.Icc 0 1)
   (hc:(1-t)*a+t*b=c) (hh:Good (sweep u s r) H):
   L.U (sweep u s r) (H∪ F.image (sweep u c))≤
     (1-t)*L.U (sweep u s r) (H∪ F.image (sweep u a))+
     t*L.U (sweep u s r) (H∪ F.image (sweep u b)):=by
 have hc' :s≤ c:=by
   rw [← hc]
   linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
     mul_nonneg ht.1 (sub_nonneg.mpr hb)]
 refine L.U_mix _ _ _ (hh.union (hf.sweep hu ha)) (hh.union (hf.sweep hu hb))
   (hh.union (hf.sweep hu hc')) ht ?_
 intro x hx
 rcases Finset.mem_union.mp hx with hx | hx
 · exact ⟨x,by simp [hx],x,by simp [hx],by module,by linarith⟩
 obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
 rw [← hc]
 refine ⟨sweep u a p, ?_,sweep u b p, ?_, ?_, ?_⟩
 · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
 · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
 · dsimp [sweep]; module
 · dsimp [sweep]; linarith
lemma extrusion (hr:r∈ F) (hf:Good r F)
   {u:Pair E} (hu:u.score< 0):
   L.U r (F∪ F.image (sweep u 1))= L.U r F+ L.rate u:=by
 have ez:F.image (sweep u 0)= F:=by ext; simp
 let c:= ∑ p∈ F,L.tariff r p
 have tc:Tendsto (fun t:ℝ=> t*c) (𝓝[>] 0) (𝓝 0):=by
   simpa using (tendsto_nhdsWithin_of_tendsto_nhds
     (s:=Set.Ioi 0) (a:=(0:ℝ)) tendsto_id).mul_const c
 have ts: ∀ᶠ t:ℝ in 𝓝[>] 0,t∈ Set.Ioc 0 1:=
   Ioc_mem_nhdsGT zero_lt_one
 apply le_antisymm
 · conv_rhs=> rw [← add_zero (_+_)]
   refine ge_of_tendsto (tc.const_add _) ?_
   filter_upwards [ts] with t ht
   have hh:Good (sweep u 0 r) F:=by simpa
   have hi:0≤ 1/ t:=div_nonneg zero_le_one ht.1.le
   have hm:=(L.U_sweep_mix hf hu (le_refl 0) hi ⟨ht.1.le,ht.2⟩
     (c:=1) (by field_simp [ht.1.ne']; ring) hh).trans
     (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.U_sweep_le hr hf hu hi hh) ht.1.le))
   rw [sweep_zero,ez,Finset.union_idempotent] at hm
   refine hm.trans_eq ?_
   dsimp [c]
   field_simp [ht.1.ne']
   ring
 · conv_rhs=> rw [← add_zero (L.U _ _)]
   refine ge_of_tendsto (tc.const_add _) ?_
   filter_upwards [ts] with t ht
   let s:=1-1/t
   have hs:s≤ 0:=
     sub_nonpos.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2))
   have hs1:s≤ 1:=hs.trans zero_le_one
   have hi:(1-t)*1+t*s=0:=by unfold s; field_simp [ht.1.ne']; ring
   have hi' :t*((1-s)*L.rate u)= L.rate u:=by linear_combination-L.rate u* hi
   have hh:Good (sweep u s r) ∅ :=by simp [Good]
   have hm:=(L.U_sweep_mix hf hu hs1 (le_refl s) ⟨ht.1.le,ht.2⟩ hi hh).trans
     (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (L.U_sweep_le hr hf hu (le_refl s) hh) ht.1.le))
   rw [ez,Finset.empty_union,Finset.empty_union,U_empty,sub_self,zero_mul,
     (add_zero),zero_add] at hm
   have hg:=mul_le_mul_of_nonneg_left (L.U_sweep_ge hr hf hu hs1) ht.1.le
   rw [hi'] at hg
   have hv:=(ez ▸ hf.sweep hu hs:Good (sweep u s r) F).union (hf.sweep hu hs1)
   have hm2:=L.U_mono hv Finset.subset_union_right
   have hm3:=L.U_increment _ r F _ F (by simp [hr]) hv
     (hf.union (by simpa using hf.sweep hu zero_le_one))
   linear_combination hm+ hg+ hm2+ hm3
end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
variable (F)
set_option synthInstance.maxSize 2048 in
def pointer (p:Aperture) (a) (x):=
 (p.φ z.main a (F.dart a x)).nd (p.φ z.main a (F.lamp a y₀))^ 2
set_option synthInstance.maxSize 2048 in
def probe (p:Aperture) (a) (x):=
 (z.main.barDy a p.p .canon (p.depth z.main) (F.dart a x)).nd
  (z.main.barDy a p.p .canon (p.depth z.main) (F.lamp a y₀))^ 2
set_option synthInstance.maxSize 2048 in
lemma legal_pointer:Legal (pointer F):=by
 refine legal_fun fun _ _ hp=> plot_fun fun _ r _ ha=> plot_fun fun J t _ hx=> ?_
 have P:=(hp.reindex r).reindex t
 have A:=ha.reindex t
 have D:=(F.legal_dart.map A).app hx
 have L:=(F.legal_lamp.map A).app (legal_auto y₀ J)
 have c:=(Aperture.legal_chamber z.main).map P
 have u:=((Aperture.legal_φ z.main).map P).app A
 exact (Scale.legal_pow 2).map (((Flag.legal_nd.map c).app (u.app D)).app (u.app L))
set_option synthInstance.maxSize 2048 in
lemma legal_probe:Legal (probe F):=by
 refine legal_fun fun _ _ hp=> plot_fun fun _ r _ ha=> plot_fun fun J t _ hx=> ?_
 have P:=(hp.reindex r).reindex t
 have A:=ha.reindex t
 have D:=(F.legal_dart.map A).app hx
 have L:=(F.legal_lamp.map A).app (legal_auto y₀ J)
 have prime:=Aperture.legal_p.map P
 have depth:=(Aperture.legal_depth z.main).map P
 have mode:=legal_auto Mode.canon J
 have c:=(Obj.legal_bar.map (((z.main.legal_Y.map A).app prime).app mode)).app depth
 have u:=(((z.main.legal_barDy.map A).app prime).app mode).app depth
 exact (Scale.legal_pow 2).map (((Flag.legal_nd.map c).app (u.app D)).app (u.app L))
variable {F}
set_option synthInstance.maxSize 2048 in
lemma Span.dart (s:Span F ξ ε) (a x):
  s.wave a x= (F.dart a (x*ε)).scale ε⁻¹ s.mod:=by
 rw [s.wave_eq,angle,Cab.dart,mul_assoc]
open Filter
open scoped Topology
namespace Stage.Cruise
variable {S:Stage F ξ ε r} {C:ℝ} (q:S.Cruise C)
 {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (i:ℤ) {h w:(fixed Real)}
include q
set_option synthInstance.maxSize 2048 in
lemma pointer_st (W:Size w ε) (H:Size h ε) {a}
  (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a):
  HasSt ((pointer F (r.pane w h) a (x*ε)).val/ε^2)
   ((S.rect W H).pace (Token.tap i x l)):=by
 rw [pointer,← sq_scale _ _ S.e.1 S.mod,f.φ_eq, ← CutMap.map_scale, ← CutMap.map_scale,
   ← f.φ_eq,← S.dart]
 exact q.glass l i W H ha f
set_option synthInstance.maxSize 2048 in
lemma probe_st (W:Size w ε) (H:Size h ε) {a} (ha:r.Tag ε i a):
  HasSt ((probe F (r.pane w h) a (x*ε)).val/ε^2)
   ((S.bar ha H).pace (Token.tap i x l)):=by
 rw [probe,← sq_scale _ _ S.e.1 S.mod,(S.ok W H).depth]
 rw [S.dye_eq,S.dye_eq, ← CutMap.map_scale, ← CutMap.map_scale, ← S.dart,
   S.dye_wave ha H l]
 rw [show (F.lamp a y₀).scale ε⁻¹ S.mod= S.cold a from rfl,S.dye_base ha H]
 exact (q.bar_fin l ha H).st
end Stage.Cruise
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB101
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→ B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→ A}
  (h:Rep j s a) (f:A→ B):Rep j (mapH s f) (fun i=> f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem mapH_comp (s:Hy A) (f:A→ B) (g:B→ C):
  mapH (mapH s f) g= mapH s (fun i=> g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=> g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id= s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=> b)= std b:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=> b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ Sigma F),
    Rep j z a∧ Rep j x (fun i=> (a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→ Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F) (g:A→ C):
  mapH (pairH s F x e) (fun p=> g p.1)= mapH s g:=by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q=> mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ A),
    Rep j s a∧ Rep j x (fun i=> f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=> f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→ C):
  mapH (zipH x y) (fun p=> f p.1)= mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private def valH (s:Hy A) (f:A→ GermKit.D.{v}) {I:Obj.{v}}
  (e:I= mapH s (fun i=> (f i).type)):I:=
 readH s (fun i=> (f i).type) (fun i=> (f i).val) e
private def tyH (s:Hy A) (F:A→ Type v):Obj.{v}:=mapH s F
end
end WdB101
open WdB101
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B:Type} {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι} {f:α→ A} {g:α→ B}
variable {x:Station C α} {b:Booth C α} {u:Config S K α} {k l:Sector ι}
omit [NumberField K] in
lemma tap_vert (a:Chart S ι) (f:α→ A) (d:ℝ):
  tap (K:=K) a f (d• coord none)= send d f:=by
 rw [tap,here_vertical]
lemma solo_down (a:Chart S ι) (x:Station C α) (f:α→ A)
  {d:ℝ} (hd:d≤ 0):solo x a f (d• coord none)= 0:=by
 rw [solo,tap_vert, ← x.ready.roll.cold_zero,
  ← zero_add (send ..)]
 exact x.ready.roll.record_free _ good_zero
  ((x.ready.anchor hd).mono fun _ h=> (h.mono (fun _ _=> congrArg f)).add)
lemma Offer.down {e d:ℝ} (h:Knows b u a f (e• coord none)) (le:d≤ e):
  Knows b u a f (d• coord none):=
 (h.copy _).weaken (by
  rw [← sub_smul d e (coord (ι:=ι) none),solo_down _ _ _ (sub_nonpos.mpr le),add_zero])
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open scoped NumberField
lemma vertical {k:Kit C} (c:Ctx k.flow) (a:Chart S ι) (s:ℝ)
  (v:Option (FinPlace K)) (X Y:Exact c.Ω)
  (h: ∀ (b:Booth C c.Ω) (_:b.x= (Kit.rig_ready c).box) (u:Config S K c.Ω),
    (∀ r∈ Y,Knows b u a r.fn ((r.depth- s)• coord none))→
    ∀ r∈ X,Knows b u a r.fn ((r.depth- s)• coord none))
  (T:Test (ports S v) c.Ω):
  c.Q v (fun _=> s) (widen (Y+ X)+ T)≤ c.Q v (fun _=> s) (widen Y+ T):=by
 let b:Booth C c.Ω:=⟨(Kit.rig_ready c).box,v,k.lab v,T.shift (-s)⟩
 let u:=manifest S K (Y.shift (-s))
 have hk:=h b rfl u (by
  rintro ⟨d,_|l,f⟩ m
  · unfold Knows
    rw [tap_vert]
    apply Offer.read
    apply manifest_holds
    unfold Test.shift
    rw [Test.mem_retime]
    exact ⟨.exact d f,m,rfl⟩
  · exact l.elim)
 have o:Offer b u (manifest S K (X.shift (-s))) 0:=by
  clear h
  induction X using test_cases with
  | zero=> simpa using (@Offer.zero _ _ _ _ _ _ b u)
  | add X X' i j=>
    simp only [Test.add_shift,map_add]
    simp [or_imp,forall_and] at hk
    simpa using (i hk.1).add (j hk.2)
  | exact d f=>
    rw [Test.exact_shift,manifest_exact, ← tap_vert a]
    exact hk (.exact d f) (by simp)
  | probe _ l=> exact l.elim
 have law:=k.flow_laws
 have e (Z:Exact c.Ω):
    c.Q v (fun _=> s) (widen Z+ T)=
     b.q (manifest S K (Z.shift (-s)))- b.R.price (flavor v) 0:=by
  rw [← c.Q_shift _ _ _ (-s),Test.add_shift,Test.widen_shift,
    show (fun _:c.I=> s+ -s)= (0:c.I→ ℝ) by ext; simp]
  exact b.pay_vertical (Z.shift (-s))
 rw [e,e,Test.add_shift,map_add]
 exact sub_le_sub_right (by simpa using o.cost (good_manifest _ _ _)) _
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
open HMeasure Filter Classical
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
def Dry (f:z.Flag p):Prop:=
 (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (heval (z.cloud p) (z.shade f)) 0)
set_option synthInstance.maxSize 2048 in
lemma dry_empty: ∃ f:z.Flag p,z.Dry f:=by
 let f:z.Flag p:=IPred.emptyP
 refine ⟨f, ?_⟩
 have h:z.shade f= fun _=> 0:=by
  funext c
  exact if_neg (IPred.mem_emptyP c)
 rw [Dry,h,heval_zero]
 exact AlmostLE.of_le le_rfl
variable {z}
open ShelfModel Transfer Transfer.Prog
private lemma shadePacked101 (f:z.Flag p):IsInternal (z.shade f):=by
 obtain ⟨a,l,r⟩:=switch_exists f (iconst (z.chip p) (1:fixed ℝ)) (iconst (z.chip p) (0:fixed ℝ))
 refine ⟨a,funext fun c=> ?_⟩
 by_cases h:c∈ f
 · exact (if_pos h).trans ((l c h).trans (iconst_apply _ _)).symm
 · exact (if_neg h).trans ((r c h).trans (iconst_apply _ _)).symm
set_option maxHeartbeats 1200000 in
private lemma sumBound101 {I:NSA.Obj} (μ:HMeasure I)
  {a b d:I→ fixed ℝ} (q:fixed ℝ)
  (ha:IsInternal a) (hb:IsInternal b) (hd:IsInternal d)
  (le: ∀ i,a i≤ b i+ q* d i):
  heval μ a≤ heval μ b+ q* heval μ d:=by
 obtain ⟨a,rfl⟩:=ha
 obtain ⟨b,rfl⟩:=hb
 obtain ⟨d,rfl⟩:=hd
 rw [heval_arr,heval_arr,heval_arr]
 obtain ⟨j,A,Q,hA,hQ⟩:=pair_rep_hy I q
 obtain ⟨r,M,hM⟩:=(rep_hMeasure hA).exists_rep μ
 obtain ⟨u,F,hF⟩:=(rep_arr (hA.reidx r) (rep_std r.stage ℝ)).exists_rep a
 obtain ⟨v,G,hG⟩:=(rep_arr ((hA.reidx r).reidx u) (rep_std u.stage ℝ)).exists_rep b
 obtain ⟨w,D,hD⟩:=(rep_arr (((hA.reidx r).reidx u).reidx v) (rep_std v.stage ℝ)).exists_rep d
 have ai:=(((hA.reidx r).reidx u).reidx v).reidx w
 have mq:=(((hQ.reidx r).reidx u).reidx v).reidx w
 have m:=((hM.reidx u).reidx v).reidx w
 have la:=(hF.reidx v).reidx w
 have lb:=hG.reidx w
 apply (ple (rep_eval ai m la) (pa (rep_eval ai m lb) (pm mq (rep_eval ai m hD)))).mpr
 have t:=tr_all _ _ (fun k=> a k≤ b k+ q* d k)
  (fun i k=> F (v (w i)) k≤ G (w i) k+ Q (r (u (v (w i))))* D i k) ai (by
    intro k e x hx
    exact ple (rep_ieval (ai.reidx e) (rep_std _ ℝ) (la.reidx e) hx)
     (pa (rep_ieval (ai.reidx e) (rep_std _ ℝ) (lb.reidx e) hx)
      (pm (mq.reidx e) (rep_ieval (ai.reidx e) (rep_std _ ℝ) (hD.reidx e) hx))))
 refine (t.mp le).mono fun i hi=> ?_
 rw [← FMeasure.eval_mul,← FMeasure.eval_add]
 exact FMeasure.mono_on _ fun k _=> hi k
set_option synthInstance.maxSize 2048 in
lemma Dry.union {f g:z.Flag p} (h:z.Dry f) (k:z.Dry g):
  ∃ u:z.Flag p,z.Dry u∧ ∀ c,c∈ u↔ c∈ f∨ c∈ g:=by
 obtain ⟨u,fu,gu⟩:=switch_exists f (IPred.fullP:z.Flag p) g
 have mem (c:z.Cell p):c∈ u↔ c∈ f∨ c∈ g:=by
  change Truth (u c)↔ _
  by_cases a:c∈ f
  · rw [fu c a]
    exact ⟨fun _=> Or.inl a,fun _=> IPred.mem_fullP c⟩
  · rw [gu c a,or_iff_right a]
    exact Iff.rfl
 refine ⟨u,?_,mem⟩
 have b:heval (z.cloud p) (z.shade u)≤
    heval (z.cloud p) (z.shade f)+ heval (z.cloud p) (z.shade g):=by
  rw [← one_mul (heval (z.cloud p) (z.shade g))]
  refine sumBound101 _ 1 (shadePacked101 u) (shadePacked101 f) (shadePacked101 g) ?_
  intro c
  by_cases a:c∈ f<;> by_cases b:c∈ g<;> simp [shade,mem,a,b]
 have t:=AlmostLE.add h k
 rw [add_zero] at t
 exact (AlmostLE.of_le b).trans t
section
universe u v
variable {j b:Stage} {q₀:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b q₀ I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b q₀ I w a
private abbrev zb:=doneBase j q₀
private abbrev zc:=doneClose b q₀
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zT (e:Prog.Env G) (F:G→Type v):=Prog.readType G F e
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
private abbrev zr {h:Prog.Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zwp {P:G→ Prop}:= @tr_readProp j G P e s
end
private abbrev env101 (z:Params) (p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private theorem with101 (z:Params) (p:HPrime) {b:Stage} {q:Prop}
  (k: ∀ {j s},Models j (env101 z p) s→Need j b q):q:=
 zc (fun _=>zx z.k _ (zs StationField) (fun _ a=>zx p _ (zs Nat.Primes) (fun _ c=>
  zx z.n _ (zs ℕ) (fun _ d=>zx z.bar _ (zs ℝ) (fun _ e=>
  zd z.maps _ (zt (zp (zp (zp zm a) d) e)) (fun r _ f=>
  k (zp (zp (zp (zp (zp zm (zi a r)) (zi c r)) (zi d r)) (zi e r)) f)))))))
variable (z) {I:NSA.Obj.{0}}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
def widen (X:z.Land p I) (f:z.Flag p):z.Land p I:=
 zv (zu (zu (zu (env101 z p) (fun _=> Type) I)
  (fun ρ=> Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X)
  (fun ρ=> Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2)→ Prop) f)
  (fun ρ=> Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2)
  (fun ρ c=> if ρ.2 c then ⊤ else ρ.1.2 c) (z.parcel p I)
  (with101 z p fun m=> zx I _ (zs Type) fun _ hi=>
   zd X _ (zt (zp m hi)) fun r _ hx=>
   zd f _ (rep_arr (zt (m.reidx r)) (zs Prop)) fun t _ hf=>
   zb (zf (zp (zp (zp ((m.reidx r).reidx t) ((hi.reidx r).reidx t)) (hx.reidx t)) hf)
    (zt (zp ((m.reidx r).reidx t) ((hi.reidx r).reidx t)))))
set_option maxHeartbeats 1200000 in
private lemma wide101 (X:z.Land p I) (f:z.Flag p)
  {j:Stage} {s} (m:Models j (env101 z p) s)
  {a:Sample→ Type} (hi:Rep j I a)
  {x: ∀ i,Atlas.Land ((s i).2 (s i).1.1.1.2) (a i)} (hx:Rep j X x)
  {d: ∀ i,Atlas.Chip ((s i).2 (s i).1.1.1.2)→ Prop} (hf:Rep j f d):
  Rep j (z.widen X f) (fun i=> (fun c=> if d i c then ⊤ else x i c:
    Atlas.Land ((s i).2 (s i).1.1.1.2) (a i))):=
 zr (zp (zp (zp m hi) hx) hf)
set_option synthInstance.maxSize 2048 in
lemma le_widen (X:z.Land p I) (f:z.Flag p):X≤ z.widen X f:=by
 refine with101 z p fun m=> zx I _ (zs Type) fun _ hi=>
  zd X _ (zt (zp m hi)) fun r _ hx=>
  zd f _ (rep_arr (zt (m.reidx r)) (zs Prop)) fun t _ hf=> zb ?_
 have hw:=wide101 z X f ((m.reidx r).reidx t) ((hi.reidx r).reidx t) (hx.reidx t) hf
 have w:Tr _ (X≤ z.widen X f) _:=
  zwp (zp (zp (zp ((m.reidx r).reidx t) ((hi.reidx r).reidx t)) (hx.reidx t)) hw)
 apply w.mpr
 refine Eventually.of_forall fun i c=> ?_
 dsimp only
 split<;> simp
set_option maxHeartbeats 1500000 in
private theorem has101 {X:z.Land p I} {c:z.Cell p} {u:z.vec c I}
  {j:Stage} {s} (m:Models j (env101 z p) s)
  {a:Sample→ Type} (hi:Rep j I a)
  {x: ∀ i,Atlas.Land ((s i).2 (s i).1.1.1.2) (a i)} (hx:Rep j X x)
  {k: ∀ i,Atlas.Chip ((s i).2 (s i).1.1.1.2)} (hc:Rep j c k)
  {v: ∀ i,Atlas.Chip.Vec (k i) (a i)} (hu:Rep j u v):
  Tr j (Square.Params.Land.Holds X u) (fun i=> Atlas.landHas (x i) (v i)):=
 zwp (zp (zp (zp (zp m hi) hc) hx) hu)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
lemma holds_widen {X:z.Land p I} {f:z.Flag p} {c:z.Cell p} {u:z.vec c I}
   (h:c∉ f→ (Square.Params.Land.Holds X u)):
   (Square.Params.Land.Holds (z.widen X f) u):=by
 by_cases on:c∈ f
 · refine with101 z p fun m=> zx I _ (zs Type) fun _ hi=>
    zd c _ (zt m) fun r _ hc=>
    zd X _ (zt (zp (m.reidx r) (hi.reidx r))) fun t _ hx=>
    zd f _ (rep_arr (zt ((m.reidx r).reidx t)) (zs Prop)) fun v _ hf=>
    zd u _ (zt (zp (zp (((m.reidx r).reidx t).reidx v) ((hc.reidx t).reidx v))
     (((hi.reidx r).reidx t).reidx v))) fun w _ hu=> zb ?_
   have mm:=(((m.reidx r).reidx t).reidx v).reidx w
   have ii:=(((hi.reidx r).reidx t).reidx v).reidx w
   have cc:=((hc.reidx t).reidx v).reidx w
   have ff:=hf.reidx w
   have hw:=wide101 z X f mm ii ((hx.reidx v).reidx w) ff
   apply (has101 z mm ii hw cc hu).mpr
   have e:=(rep_truth (rep_ieval (zt mm) (zs Prop) ff cc)).mp on
   filter_upwards [e] with i hi
   unfold Atlas.landHas
   dsimp only
   rw [if_pos hi]
   exact trivial
 · exact (h on).mono (z.le_widen X f)
private lemma read101 {j:Stage} {G:Type 1} {u:Prog.Env G} {w:Sample→ G}
  (m:Models j u w) (f:G→ ℝ) {h:Prog.Fits G (fun _=> ℝ) f u (fixed ℝ)}:
  Rep j (Prog.read G (fun _=> ℝ) f u (fixed ℝ) h) (fun i=> f (w i)):=
 rep_read _ _ _ _ _ _ _ m
private lemma div101 {j:Stage} {a b c:Hy ℝ} {x y z:Sample→ ℝ}
  (ha:Rep j a x) (hb:Rep j b y) (hc:Rep j c z):
  Rep j (a/ b/ c) (fun i=> x i/ y i/ z i):=
 pd (pd ha hb) hc
private lemma length101 {k₀:StationField} {q:Nat.Primes} {n:ℕ} {b:ℝ}
   {A:Atlas k₀ q n b} {U:Type} (S X Y:A.Land U) (f:A.Chip→ Prop) (c:A.Chip):
   Atlas.len S (Atlas.landInf (fun t=> if f t then ⊤ else X t) Y) c=
     if f c then Atlas.len S Y c else Atlas.len S (Atlas.landInf X Y) c:=by
 change c.P.len (S c) ((if f c then ⊤ else X c)⊓ Y c)=
   if f c then c.P.len (S c) (Y c) else c.P.len (S c) (X c⊓ Y c)
 by_cases h:f c
 · rw [if_pos h,if_pos h,top_inf_eq]
 · rw [if_neg h,if_neg h]
set_option maxHeartbeats 1800000 in
private lemma freq101 {j:Stage} {s} (m:Models j (env101 z p) s) {c:z.Cell p}
  {k: ∀ i,Atlas.Chip ((s i).2 (s i).1.1.1.2)} (hc:Rep j c k):
  Rep j c.freq (fun i=> (Atlas.Chip.cell (k i)).b):=by
 have t:Models j (zu (env101 z p) (fun ρ=> Atlas.Chip (ρ.2 ρ.1.1.1.2)) c)
    (fun i=> ⟨s i,k i⟩):=zp m hc
 unfold Cell.freq
 refine read101 t (fun ρ=> (Atlas.Chip.cell ρ.2).b) (h:=?_)
section
variable {j:Stage} {s} (m:Models j (env101 z p) s)
 {a:Sample→ Type} (hi:Rep j I a)
 {X Y:z.Land p I}
 {x y: ∀ i,Atlas.Land ((s i).2 (s i).1.1.1.2) (a i)}
 (hx:Rep j X x) (hy:Rep j Y y)
include m hi
set_option maxHeartbeats 1200000 in
private lemma inf101 (hx:Rep j X x) (hy:Rep j Y y):
  Rep j (X⊓ Y) (fun i=> Atlas.landInf (x i) (y i)):=
 zr (zp (zp (zp m hi) hx) hy)
private lemma sea101:
  Rep j (z.sea (p:=p) (I:=I)) (fun i=> Atlas.sea ((s i).2 (s i).1.1.1.2) (a i)):=
 zr (zp m hi)
private lemma earth101:
  Rep j (z.earth (p:=p) (I:=I)) (fun i=> Atlas.earth ((s i).2 (s i).1.1.1.2) (a i)):=
 zr (zp m hi)
set_option maxHeartbeats 1700000 in
private lemma density101 (hx:Rep j X x) (hy:Rep j Y y)
  {e:Sample→ ℝ} (he:Rep j z.area e) {c:z.Cell p}
  {k: ∀ i,Atlas.Chip ((s i).2 (s i).1.1.1.2)} (hc:Rep j c k):
  Rep j (z.density X Y c)
    (fun i=> Atlas.len (x i) (y i) (k i)/ (Atlas.Chip.cell (k i)).b/ e i):=by
 let u:=zu (zu (zu (zu (env101 z p) (fun _=> Type) I)
  (fun ρ=> Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X)
  (fun ρ=> Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y)
  (fun ρ=> Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c
 have t:Models j u (fun i=> ⟨⟨⟨⟨s i,a i⟩,x i⟩,y i⟩,k i⟩):=
  zp (zp (zp (zp m hi) hx) hy) hc
 unfold density
 refine div101 (read101 t (fun ρ=> Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (h:=?_))
  (freq101 z m hc) he
 exact Prog.fits _ _ _ _ _ _ t (rep_std j ℝ)
end
set_option maxHeartbeats 1800000 in
private lemma packDensity101 (X Y:z.Land p I):IsInternal (z.density X Y):=by
 refine with101 z p fun m=> zx I _ (zs Type) fun _ hi=>
  zx z.area _ (zs ℝ) fun E ha=>
  zd X _ (zt (zp m hi)) fun r F hx=>
  zd Y _ (zt (zp (m.reidx r) (hi.reidx r))) fun t G hy=> zb ?_
 have mm:=(m.reidx r).reidx t
 have ii:=(hi.reidx r).reidx t
 have ee:=(ha.reidx r).reidx t
 have xx:=hx.reidx t
 have hc:Rep t.stage (z.chip p) _:=zt mm
 obtain ⟨g,hg⟩:=(rep_arr hc (rep_std _ ℝ)).exists_represented
  (fun i k=> Atlas.len (F (t i)) (G i) k/ (Atlas.Chip.cell k).b/ E (r (t i)))
 refine ⟨g,funext fun c=> ?_⟩
 obtain ⟨w,k,hk⟩:=hc.exists_rep c
 exact (density101 z (mm.reidx w) (ii.reidx w) (xx.reidx w) (hy.reidx w) (ee.reidx w) hk).unique
  (rep_ieval (hc.reidx w) (rep_std _ ℝ) (hg.reidx w) hk)
set_option maxHeartbeats 2000000 in
private lemma wider_bound (X:z.Land p I) (f:z.Flag p)
   (c:z.Cell p):
   z.density z.sea (z.widen X f⊓ z.earth) c≤
    z.density z.sea (X⊓ z.earth) c+
     z.density (I:=I) z.sea z.earth c* z.shade f c:=by
 refine with101 z p fun {_ s₀} m=> zx I _ (zs Type) fun a₀ hi=>
   zx z.area _ (zs ℝ) fun E ha=>
   zd X _ (zt (zp m hi)) fun r x hx=>
   zd f _ (rep_arr (zt (m.reidx r)) (zs Prop)) fun t f' hf=>
   zd c _ (zt ((m.reidx r).reidx t)) fun v k hc=> zb ?_
 have mm:=((m.reidx r).reidx t).reidx v
 have ii:=((hi.reidx r).reidx t).reidx v
 have ee:=((ha.reidx r).reidx t).reidx v
 have xx:=(hx.reidx t).reidx v
 have ff:=hf.reidx v
 have ww:=wide101 z X f mm ii xx ff
 have top:=earth101 z mm ii
 have bottom:=sea101 z mm ii
 have lhs:=density101 z mm ii bottom (inf101 z mm ii ww top) ee hc
 have mem:=rep_truth (rep_ieval (zt mm) (zs Prop) ff hc)
 by_cases a:c∈ f
 · have h:z.density z.sea (z.widen X f⊓ z.earth) c=
     z.density (I:=I) z.sea z.earth c:=by
    apply (lhs.eq_iff (density101 z mm ii bottom top ee hc)).mpr
    filter_upwards [mem.mp a] with i h
    have e:=length101 (Atlas.sea ((s₀ (r (t (v i)))).2 (s₀ (r (t (v i)))).1.1.1.2) (a₀ (r (t (v i))))) (x (t (v i)))
     (Atlas.earth ((s₀ (r (t (v i)))).2 (s₀ (r (t (v i)))).1.1.1.2) (a₀ (r (t (v i))))) (f' (v i)) (k i)
    rw [if_pos h] at e
    exact congrArg (fun u:ℝ=> u/ (Atlas.Chip.cell (k i)).b/ E (r (t (v i)))) e
   rw [h,shade,if_pos a,mul_one]
   exact le_add_of_nonneg_left (z.density_nonneg ..)
 · have h:z.density z.sea (z.widen X f⊓ z.earth) c=
     z.density z.sea (X⊓ z.earth) c:=by
    apply (lhs.eq_iff (density101 z mm ii bottom (inf101 z mm ii xx top) ee hc)).mpr
    filter_upwards [(tr_not _ _ mem).mp a] with i h
    have e:=length101 (Atlas.sea ((s₀ (r (t (v i)))).2 (s₀ (r (t (v i)))).1.1.1.2) (a₀ (r (t (v i))))) (x (t (v i)))
     (Atlas.earth ((s₀ (r (t (v i)))).2 (s₀ (r (t (v i)))).1.1.1.2) (a₀ (r (t (v i))))) (f' (v i)) (k i)
    rw [if_neg h] at e
    exact congrArg (fun u:ℝ=> u/ (Atlas.Chip.cell (k i)).b/ E (r (t (v i)))) e
   rw [h,shade,if_neg a,mul_zero,add_zero]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma dry_widen [HFinite I] (_hp:z.Has p) (mi:z.G.Mod (z.multiple I))
  {f:z.Flag p} (h:z.Dry f) (X:z.Land p I):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.vol z.sea (z.widen X f⊓ z.earth)) (z.vol z.sea (X⊓ z.earth))):=by
 let a:=z.multiple I* z.runs (z.countMaster p)
 let M:= |a* (2*z.bar)| + 1
 have mb:z.G.Mod z.bar:=z.on_r.2.mono z.rG.le
 have two:z.G.Mod 2:=z.G.mod_std 2
 have ml:z.G.Mod p.log⁻¹:=by
  refine Grow.trans (Grow.of_abs_le ?_) two
  rw [abs_of_pos (inv_pos.mpr p.log_pos),abs_of_pos zero_lt_two,inv_le_comm₀ p.log_pos zero_lt_two]
  simpa only [one_div] using p.log_bounds.1
 have mr:z.G.Mod (z.runs (z.countMaster p)):=by
  apply AlmostEq.bounded (z.run_master p).2
  rw [div_eq_mul_inv]
  exact (mb.pow 2).mul ml
 have ma:z.G.Mod a:=mi.mul mr
 have m:z.G.Mod M:=(ma.mul (two.mul mb)).abs.add z.G.mod_one
 have k (c:z.Cell p):z.density (I:=I) z.sea z.earth c≤ M:=by
  rw [density_all]
  have t:=AlmostEq.mul_left (z.beats_full p c) ma
  have b:=Much.abs_lt t
  rw [abs_one] at b
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans b.le)).trans
    (add_le_add (le_abs_self _) le_rfl)
 have l:z.vol z.sea (z.widen X f⊓ z.earth)≤
    z.vol z.sea (X⊓ z.earth)+ M* heval (z.cloud p) (z.shade f):=by
  refine sumBound101 (z.cloud p) M (z.packDensity101 _ _) (z.packDensity101 _ _) (shadePacked101 f) ?_
  intro c
  exact (z.wider_bound X f c).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (k c) (by unfold shade; split<;> norm_num)))
 have pos:0≤ M:=add_nonneg (abs_nonneg _) zero_le_one
 have t:=AlmostLE.mul_left_nonneg h pos m
 rw [mul_zero] at t
 have e:=(AlmostLE.refl (z.vol z.sea (X⊓ z.earth))).add t
 rw [add_zero] at e
 exact (AlmostLE.of_le l).trans e
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
open DeskTheory DeskTheory.Proof ANG Config
namespace Cabin
variable [NumberField K] {H:Config.Costs S K} {v:FinEmb K two}
variable (K) (P:Cabin C α)
variable (d:ℝ) (t:A.Wire→ ℝ) (m:ℝ)
variable [Fintype A.Wire]
section
omit [NumberField K]
def guard:Config S K α:=
 (∑ q, ∑ f∈ (C.color q).faces,record (here a (dab (C.color q) d f)) (P.send q))
  + ∑ i,record (S.core (-(t i))) (P.wire i)
lemma guard_comp {β:Type} (f:β→ α):
  pull f (P.guard K d t)= (P.comp f).guard K d t:=by
 simp only [guard,map_add,map_sum,pull_record,send_comp]
 rfl
lemma good_guard:(P.guard K d t).Good:=by simp [guard]
variable {K}
lemma shield_guard {x:Config S K α} (h: ∀ q,x.Holds (S.core 0) (P.send q)):
   P.Shield d (x+ P.guard K d t):=
 ⟨fun q=> (h q).add,fun q _ hf=>
   (holds_sum (Finset.mem_univ q) (holds_sum hf holds_record)).add.add_left⟩
lemma back_guard (x:Config S K α):
  P.Back t (x+ P.guard K d t):=
 fun i=> (holds_sum (Finset.mem_univ i) holds_record).add_left.add_left
end
variable {K}
lemma offer_guard (hd:0< d) (ht: ∀ i,0≤ t i)
   {b:Booth H α} (col: ∀ q,Hue a b.x (C.color q) (P.send q))
   {x:Config S K α} (h: ∀ q,x.Holds (S.core m) (P.send q)):
   Offer b x (shift m (P.guard K d t)) 0:=by
 have base (q):Offer b x (tap a (P.send q) (m• coord none)) 0:=by
   rw [tap,here_vertical]
   exact Offer.read (h q)
 have sum0 {i:Type} {s:Finset i} {y:i→ Config S K α}
     (hy: ∀ j∈ s,Offer b x (y j) 0):
     Offer b x (∑ j∈ s,y j) 0:=by simpa using Offer.sum s y (fun _=> 0) hy
 rw [guard,map_add]
 refine (Offer.add (c:=0) (d:=0) ?_ ?_).weaken (by simp)
 · simp only [map_sum,shift_record]
   refine sum0 fun q _=> sum0 fun f hf=> ?_
   rw [← here_add_vertical]
   refine (base q).move (col q) (fun s hs=> ?_)
   exact (add_le_add_left (dab_low _ hd hf s hs) _).trans_eq (zero_add _)
 · simp only [map_sum,shift_record,Scene.shift_core]
   refine sum0 fun i _=> ?_
   rw [← here_vertical a]
   refine (base (.inl i)).move (col _) (fun s _=> ?_)
   simp [ht]
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P:Ports} {Ω A:Type} {T U:Test P Ω} {d:ℝ}
lemma on_floor (T:Test P Ω):0≤ T:=nonneg
lemma both {X:Test P Ω} (l:T≤ X) (r:U≤ X):T+ U≤ X:=
 (add_le).mpr ⟨l,r⟩
lemma subleft (X:Test P Ω) (l:T≤ U):T≤ U+ X:=l.trans fst_le
lemma subright (X:Test P Ω) (l:T≤ U):T≤ X+ U:=l.trans snd_le
lemma subtap {f:Ω→ A} {e} (r:exact e f≤ T) (l:d≤ e):
  exact d f≤ T:=
 (exact_mono l).trans r
lemma tap_add [Add A] {f g:Ω→ A}
  (l:exact d f≤ T) (r:exact d g≤ T):
  exact d (f+ g)≤ T:=
 exact_le.mpr fun _ _ a=> congrArg₂ (· + ·) (a.eq l) (a.eq r)
lemma tap_sub [Sub A] {f g:Ω→ A}
  (l:exact d f≤ T) (r:exact d g≤ T):
  exact d (f- g)≤ T:=
 exact_le.mpr fun _ _ a=> congrArg₂ (· - ·) (a.eq l) (a.eq r)
section
variable [AddCommGroup A]
lemma tap_of_add (g:Ω→ A) {f}
  (l:exact d (f+ g)≤ T) (r:exact d g≤ T):exact d f≤ T:=by
 simpa using tap_sub l r
lemma tap_of_sum (f:Ω→ A) {g}
  (l:exact d (f+ g)≤ T) (r:exact d f≤ T):exact d g≤ T:=by
 rw [add_comm] at l
 exact tap_of_add _ l r
lemma tap_of_sub (g:Ω→ A) {f}
  (l:exact d (f- g)≤ T) (r:exact d g≤ T):exact d f≤ T:=by
 simpa using tap_add l r
end
lemma Stitch.retain {X:Test P Ω} {Y:DeskTheory.Exact Ω}
  (l:T≤ X) (r:T.solid.stamp 0≤ Y):Stitch X Y T:=
 (show Stitch T (T.solid.stamp 0) T by simpa using stitch_dil T 1 0).up l r
lemma Stitch.retain_plain {X Y A:DeskTheory.Exact Ω}
  (l:A≤ X) (r:A.stamp 0≤ Y):Stitch X Y A:=
 retain l (by simpa)
end OAI.NumberTheory.RankCircuits.Flow.Test
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
namespace Lamp
variable {b:Booth} {ℓ:Lamp b} {a c:b.W}
variable {U:ℓ.H.Zone (core a)} {u:ℓ.L.Zone a}
variable {V:ℓ.H.Zone (core c)} {v:ℓ.L.Zone c}
variable {X:Band ℓ.H (core a)} {x:Band ℓ.L a}
variable {Y:Band ℓ.H (core c)} {y:Band ℓ.L c}
namespace Lit
set_option synthInstance.maxSize 2048 in
abbrev unpack (i:ℓ.Lit X x) (W:X.obj.Sub) (w:ℓ.L.Zone a)
   (e:ℓ.Hit W.zone w):x.obj.Sub:=
 ⟨w,i.d.le e W.lo,e.le i.n W.hi⟩
set_option synthInstance.maxSize 2048 in
theorem legal_unpack:Legal (@unpack b ℓ):=by
 exact legal_fun fun _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ h=>plot_fun fun _ f _ _=>h.reindex f
set_option synthInstance.maxSize 2048 in
theorem match_unpack (i:ℓ.Lit X x) (W:X.obj.Sub) (w:ℓ.L.Zone a)
  (e:ℓ.Hit W.zone w):i.gate.Matches W (i.unpack W w e):=
 i.test.mpr e
variable (i:ℓ.Lit X x) (j:ℓ.Lit Y y) (F:(HX.Hom (X.obj) (Y.obj)))
 (w:ℓ.L.Zone (Knobs.prod a c)) (e:ℓ.Hit F.graph.zone w)
set_option synthInstance.maxSize 2048 in
theorem match_graph:
  (i.gate.prod j.gate).Matches F.graph ((i.prod j).unpack F.graph w e):=by
 rw [i.gate_prod j]
 exact (i.prod j).match_unpack _ _ e
set_option synthInstance.maxSize 2048 in
def restore:(HX.Hom (x.obj) (y.obj)):=
 ⟨(i.prod j).unpack F.graph w e,(i.match_graph j F w e).is_graph⟩
set_option synthInstance.maxSize 2048 in
theorem maps_restore:i.gate.Maps j.gate F (i.restore j F w e):=
 Portal.Matches.maps (i.match_graph j F w e)
set_option synthInstance.maxSize 2048 in
theorem legal_restore:Legal (@restore b ℓ):=by
 exact legal_fun fun _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ _=>
  plot_fun fun _ _ _ h=>plot_fun fun _ f _ _=>h.reindex f
set_option synthInstance.maxSize 2048 in
theorem restore_zone:(i.restore j F w e).graph.zone= w:=rfl
end Lit
end Lamp
end OAI.NumberTheory.EllipticRank.Low
end
end
section
namespace OAI.NumberTheory.RankCircuits.Analytic
open DeskTheory
theorem analyticStep [Spectrum.WAPI]:
  ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
   (S:Scene) (P:Setup F S),
   Laws P→ Harvest P→ Rebates P→ Gaussian P∧ Destruction P:=by
 intro F _ _ _ S P laws harvest rebates
 obtain ⟨p,_,v,ρ,h⟩:=pad_exists_split F 0
 exact ⟨GScan.gaussian_of_place P ⟨p,v⟩ ρ h,DES.destruction P⟩
end OAI.NumberTheory.RankCircuits.Analytic
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Eng
section
omit [PlaceAPI]
variable {H:Scale}
set_option synthInstance.maxSize 2048 in
def Covers (x:(fixed Real)) (y:H.R):=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (y.val) (x)
set_option synthInstance.maxSize 2048 in
lemma Covers.capped {x} {y:H.R} (h:Covers x y) {a} (k:Capped x a):
  Capped y a:=by
 have t:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (y.val) (std a):=AlmostLE.trans h k
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (y) (H.ofReal a)
 exact t
set_option synthInstance.maxSize 2048 in
lemma Covers.add {x x'} {y y' :H.R} (h:Covers x y) (k:Covers x' y'):
 Covers (x+ x') (y+ y'):=AlmostLE.add h k
set_option synthInstance.maxSize 2048 in
lemma Covers.sum {I:Type} [Fintype I] {f:I→ (fixed Real)} {g:I→ H.R}
  (h: ∀ i,Covers (f i) (g i)):
  Covers (∑ i,f i) (∑ i,g i):=by
 classical
 generalize (Finset.univ:Finset I)= t
 induction t using Finset.induction_on with
 | empty=> rw [Finset.sum_empty,Finset.sum_empty]; exact AlmostLE.refl _
 | insert a s ha ih=>
  rw [Finset.sum_insert ha,Finset.sum_insert ha]
  exact (h a).add ih
set_option synthInstance.maxSize 2048 in
lemma Covers.scale {x} {y:H.R} (h:Covers x y) {a:ℝ} (p:0≤ a):
  Covers (std a* x) (H.ofReal a* y):=
 AlmostLE.mul_left_nonneg (z:=std a) h (show 0≤ std a from std_le.mpr p) (grow_std a)
end
namespace Layout
variable {I E:Type} (L:Layout I E) {ε:(fixed Real)}
variable (p:Pace ε)
include p
set_option synthInstance.maxSize 2048 in
lemma covers_tally (G:Gear z.rankR) {s} (X A B:(z.main.X s).Flag):
  Covers ((price z.torque (std G.m) s X A- price z.torque (std G.m) s X B)/ ε^2)
   (tally G ε X X A B):=by
 rw [← tally_res p G, ← rating_eq G, ← rating_eq G]
 unfold Covers
 have large:QS 509999999≤ SlackS 600000000:=
  (QS_cmp _).1.change ((Grow.base_of_le (Grow.trans_much
   (Grow.base_of_le le_rfl) (Q_Slack_gap 600000000)).abs_lt.le).change (SlackS_cmp 600000000).2)
 have m:z.main.G.Mod ε⁻¹:=
  Scale.Mod.mono p.2.2 ((QS_strictMono.monotone (show 30000≤ 509999999 by decide)).trans large)
 have a:=((rating G X A).mod.sub (rating G X B).mod).mul (m.pow 2)
 rw [div_eq_mul_inv,← inv_pow]
 exact fun k=> (Scale.res_approx a).symm.le (Grow.weaken k)
set_option synthInstance.maxSize 2048 in
lemma single_covers (G:Gear z.rankR) (i)
  (X A B:(z.main.X (((L.board z none ε)).s i)).Flag):
  Covers (((L.board z none ε)).score z.torque ε (std G.m) i X A B)
   ((z.main.G.ofReal) (L.slot i).buy* tally G ε X X A B):=by
 have t:((L.board z none ε)).α i* (((L.board z none ε)).s i).mu= std (L.slot i).buy:=by
  rw [board_s,board_α,Strip.slot_mu _ p.1,Recipe.alpha_none,
   ← Strip.vol_α,std_mul]
  field_simp [p.1.ne']
 rw [Board.score,t,mul_div_assoc]
 exact (covers_tally p G X A B).scale (L.slot i).buy_pos.le
set_option synthInstance.maxSize 2048 in
lemma play_covers [Fintype I] (G:Gear z.rankR) (j:L.d.Run)
  (X A B:((L.board z j ε)).Flags):
  Covers (∑ i,((L.board z j ε)).score z.torque ε (std G.m) i (X i) (A i) (B i))
   ((z.main.G.ofReal) (L.d.tag j)* ∑ i,(z.main.G.ofReal) (L.slot i).buy* tally G ε (X i) (X i) (A i) (B i)):=by
 rw [Finset.mul_sum]
 refine Covers.sum fun i=> ?_
 have t:((L.board z j ε)).α i* (((L.board z j ε)).s i).mu= std (L.d.tag j)* std (L.slot i).buy:=by
  rw [board_s,board_α,Strip.slot_mu _ p.1,Recipe.alpha_some,
   ← Strip.vol_α,std_mul,std_mul]
  field_simp [p.1.ne']
 rw [Board.score,t,mul_div_assoc,mul_assoc]
 exact ((covers_tally p G (X i) (A i) (B i)).scale (L.slot i).buy_pos.le).scale
  (zero_le_one.trans (L.d.tag_range j).1)
end Layout
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
open DeskTheory DeskTheory.Proof ANG Config
namespace Cabin
variable [NumberField K] {H:Config.Costs S K} {v:FinEmb K two}
variable [Fintype A.Wire]
abbrev fl (v:FinEmb K two):Flavor K:= .fin ⟨two,v⟩
lemma station_price (radar:Radar H v C) (kit:Kit H) (P:Cabin C α)
  (s:Station H α) (col: ∀ q,Hue a s (C.color q) (P.send q))
  (m:ℝ) {x:Config S K α} (good:x.Good)
  (held: ∀ q,x.Holds (S.core m) (P.send q)):
  s.reel.price (fl v) (x+ shift m (P.In K))+ (B.J.credit- B.toll)
   ≤ s.reel.price (fl v) (x+ shift m (P.Out K)):=by
 rw [← le_sub_iff_add_le']
 refine le_of_forall_lt_imp_le_of_dense fun p hp=> ?_
 rw [le_sub_iff_add_le']
 obtain ⟨d,t,hd,ht,k⟩:=radar p hp
 let plus y:=x+ shift m (P.guard K d t)+ shift m y
 have gg:=(good_shift m).mpr (P.good_guard K d t)
 have layer (y) (g:Config.Good y):(x+ shift m y).Good:=
  good.add ((good_shift m).mpr g)
 let b:Booth H α:=⟨s,some ⟨two,v⟩,kit.lab _,0⟩
 have price {u:Config S K α} (g:u.Good):b.q u= s.reel.price (fl v) u:=by
  have hb:=b.plain g (map_zero _)
  simp [b] at hb
  exact hb
 have swap (y) (g:Config.Good y):
   s.reel.price (fl v) (x+ shift m y)= s.reel.price (fl v) (plus y):=by
  have l:=(P.offer_guard d t m hd ht (b:=b) col held).le (layer y g)
  rw [price ((layer y g).add gg),price (layer y g),add_zero] at l
  unfold plus
  rw [add_right_comm x (shift m (P.guard K d t))]
  exact le_antisymm (s.ready.roll.mono _ (layer y g) gg) l
 rw [swap _ (P.good_In K),swap _ (P.good_Out K)]
 have gd (y) (g:Config.Good y):(plus y).Good:=
  (good.add gg).add ((good_shift m).mpr g)
 refine le_of_tendsto_of_tendsto ((s.ready.roll.tendsto (fl v) (gd _ (P.good_In K))).add_const p)
  (s.ready.roll.tendsto _ (gd _ (P.good_Out K))) ?_
 filter_upwards [Clock.eventually_ge 0] with z hz
 rw [Shot.bill,Shot.bill,Reel.trial_q,Reel.trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right]
 let xp:=shift (-m) (s.reel.trial x z).cfg
 let Q:=P.comp s.reel.port
 have repr (y) (g:Config.Good y):
   H.cost (fl v) (s.reel.trial (plus y) z).cfg=
   H.cost (fl v) (xp+ Q.guard K d t+ pull s.reel.port y):=by
  rw [← H.shift _ (s.ready.roll.trial_valid (gd y g) hz) (-m)]
  simp [Reel.trial_cfg,plus,xp,pull_shift,shift_shift,guard_comp,Q,add_assoc]
 rw [repr _ (P.good_In K),repr _ (P.good_Out K),pull_In,pull_Out]
 have vx:xp.Valid:=(valid_shift _).mpr (s.ready.roll.trial_valid good hz)
 refine k Q _ (vx.add (Q.good_guard K d t))
  (Q.shield_guard d t (fun q=> ?_)) (Q.back_guard d t xp)
 unfold Q xp
 rw [send_comp,Reel.trial_cfg,map_add]
 apply Config.Holds.add_left
 simpa using ((held q).pull s.reel.port).shift (-m)
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.ANG
open RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B:Type} {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι} {f:α→ A} {g:α→ B}
variable {x:Station C α} {b:Booth C α} {u:Config S K α} {k l:Sector ι}
variable {β:Type}
abbrev prodSt (x:Station C α) (y:Station C β):Station C (α× β):=
 (x.ready.prod y.ready).box
abbrev rigSt {K:Type} [Field K] [NumberField K] {S:Scene} {C:Costs S K}
  {k:Kit C} (c:Flow.Ctx k.flow):Station C c.Ω:=
 (Kit.rig_ready c).box
variable (a) (x:Station C α) (y:Station C β)
lemma solo_iso {e E} (i:x.reel.Iso y.reel e E) (f:β→ A) (p):
  solo x a (f∘ e) p= solo y a f p:=by
 unfold solo tap
 rw [← pull_record]
 exact i.price y.ready.roll _ good_record
lemma hue_iso {e E} (i:x.reel.Iso y.reel e E) (f:β→ A):
  Hue a x k (f∘ e)↔ Hue a y k f:=by
 unfold Hue
 simp_rw [solo_iso a x y i]
lemma solo_fst (f:α→ A) (p):
  solo (prodSt x y) a (f∘ Prod.fst) p= solo x a f p:=by
 have h:=x.ready.roll.price_prod y.ready.roll .cold
  (good_record (p:=here a p) (f:=f)) good_zero
 rwa [Config.prod,map_zero,pull_record,add_zero,y.ready.roll.cold_zero,add_zero] at h
lemma solo_snd (f:β→ A) (p):
  solo (prodSt x y) a (f∘ Prod.snd) p= solo y a f p:=by
 have h:=x.ready.roll.price_prod y.ready.roll .cold good_zero
  (good_record (p:=here a p) (f:=f))
 rwa [Config.prod,map_zero,pull_record,zero_add,x.ready.roll.cold_zero,zero_add] at h
lemma hue_fst (f:α→ A):
  Hue a (prodSt x y) k (f∘ Prod.fst)↔ Hue a x k f:=by
 simp_rw [Hue,solo_fst]
lemma hue_snd (f:β→ A):
  Hue a (prodSt x y) k (f∘ Prod.snd)↔ Hue a y k f:=by
 simp_rw [Hue,solo_snd]
variable {I:Type} [Fintype I] {T:I→ Type}
abbrev piSt (x: ∀ i,Station C (T i)):Station C (∀ i,T i):=
 (Reel.Ready.pi fun i=>(x i).ready).box
lemma solo_pi (x: ∀ i,Station C (T i)) (i:I) (f:T i→ A) (p):
  solo (piSt x) a (fun y=>f (y i)) p= solo (x i) a f p:=by
 let u: ∀ j,Config S K (T j):=Pi.single i (tap a f p)
 have h:=Reel.price_pi (fun i=>(x i).ready.roll) .cold (T:=u) (fun j=>by
  by_cases h:j= i
  · subst j
    simp [u,tap]
  · simp [u,h])
 rw [Finset.sum_eq_single i,Finset.sum_eq_single i,
  show u i= record (here a p) f from Pi.single_eq_same ..,pull_record] at h
 · exact h
 · intro j _ hj
   simpa [u,hj] using (x j).ready.roll.cold_zero
 · simp
 · intro j _ hj
   simp [u,hj]
 · simp
lemma hue_pi (x: ∀ i,Station C (T i)) (i:I) (f:T i→ A):
  Hue a (piSt x) k (fun y=>f (y i))↔ Hue a (x i) k f:=by
 simp_rw [Hue,solo_pi]
variable {kit:Kit C} (c d:Flow.Ctx kit.flow)
lemma hue_rename (r:c.Rename d) (f:d.Ω→ A):
  Hue a (rigSt c) k (f∘ r.send)↔ Hue a (rigSt d) k f:=
 hue_iso a (rigSt c) (rigSt d) (r.iso 0) f
lemma hue_prod (f:c.Ω× d.Ω→ A):
  Hue a (rigSt (c.prod d)) k f↔ Hue a (prodSt (rigSt c) (rigSt d)) k f:=
 hue_iso a (rigSt (c.prod d)) (prodSt (rigSt c) (rigSt d)) (Kit.prod_zero_iso c d) f
lemma hue_sym (i) (f:kit.flow.Sym (c.desk i)→ A):
  Hue a (rigSt c) k (f∘ c.sym i)↔ Hue a (Kit.item c i) k f:=
 (hue_iso a (rigSt c) (piSt (Kit.item c)) (Kit.rig_zero_iso c)
  (fun z=>f (z i))).trans (hue_pi ..)
end EllipticRank.ANG
namespace RankCircuits
namespace Flow.Test
variable {P:Ports} {Ω:Type} {s:ℝ} {X Y T:Test P Ω}
inductive Mix (s:ℝ):Test P Ω→ Test P Ω→ Test P Ω→ Prop
 | shift (T:Test P Ω) (a b):
  Mix s (T.shift a) (T.shift b) (T.shift ((1-s)*a+ s*b))
 | add {X Y T X' Y' T'}:
  Mix s X Y T→ Mix s X' Y' T'→ Mix s (X+ X') (Y+ Y') (T+ T')
lemma Mix.refl (T:Test P Ω):Mix s T T T:=by simpa using Mix.shift (s:=s) T 0 0
lemma Mix.read (k:Band P) (f:Ω→ k.Val) (a b):
  Mix s {⟨a,k,f⟩} {⟨b,k,f⟩} {⟨(1-s)*a+s*b,k,f⟩}:=by
 simpa [Read.retime] using Mix.shift (s:=s) ({⟨0,k,f⟩}:Test P Ω) a b
lemma mix_dil (T:Test P Ω) (s a b):
  Mix s (T.dil a) (T.dil b) (T.dil ((1-s)*a+s*b)):=by
 induction T using Test.induction with
 | zero=>exact Mix.refl 0
 | step r T ih=>
   rw [add_dil,add_dil,add_dil]
   refine Mix.add ?_ ih
   simpa [Read.retime,add_mul,mul_assoc] using
    Mix.read (s:=s) r.band r.fn (a*r.depth) (b*r.depth)
lemma Mix.tape (m:Mix s X Y T):
  DeskTheory.Proof.Tape.Mix s (DeskTheory.Proof.tape X)
   (DeskTheory.Proof.tape Y) (DeskTheory.Proof.tape T):=by
 induction m with
 | shift=>exact DeskTheory.Proof.tape_mix ..
 | add _ _ i j=>simpa using i.add j
end Flow.Test
namespace DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
open RankCircuits.Flow (Test Ctx Ports)
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω α:Type}
namespace Lab
variable {P:OAI.NumberTheory.RankCircuits.Flow.Ports} {v:Flavor K} {s:ℝ} {X Y T:Test P α}
omit [NumberField K] in
lemma manifest_mix (m:Test.Mix s X Y T):
  Mix s (manifest S K X) (manifest S K Y) (manifest S K T):=by
 induction m with
 | shift=>simp only [manifest_shift]; exact mix_shift_same ..
 | add _ _ i j=>simpa using i.add j
variable [Finite Ω] [Nonempty Ω] (L:Lab C v P)
lemma meter_mix {x y z:Config S K Ω} {h p}
  (hx:Plug h x p) (hy:Plug h y p) (hz:Plug h z p)
  (hs:s∈ Set.Icc 0 1) (m:Mix s x y z) (mt:Test.Mix s X Y T):
  L.meter h z p T≤ (1-s)*L.meter h x p X+ s*L.meter h y p Y:=
 L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
  (m.add ((manifest_mix mt).pull p)) (mt.tape.pull p)
lemma mount_mix {x y z:Reel C Ω α} (hx:x.Roll) (hy:y.Roll) (hz:z.Roll)
  (hs:s∈ Set.Icc 0 1) (w:Reel.Blend s x y z) (mt:Test.Mix s X Y T) (h:ℝ):
  L.mount z h T≤ (1-s)*L.mount x h X+ s*L.mount y h Y:=by
 apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
  (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
 filter_upwards [Clock.eventually_ge 0] with d hd
 unfold raw
 rw [w.left,w.right,w.q hd,mul_sub,mul_sub,← add_sub_add_comm]
 exact sub_le_sub (L.meter_mix
  (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
  hs ((w.mix hd).add (.refl _)) mt) le_rfl
lemma pay_mix {x y z:Reel C Ω α} (hx:x.Run) (hy:y.Run) (hz:z.Run)
  (hs:s∈ Set.Icc 0 1) (w:Reel.Blend s x y z)
  (p:x.price v 0= z.price v 0) (q:y.price v 0= z.price v 0)
  (mt:Test.Mix s X Y T):
  L.pay z T≤ (1-s)*L.pay x X+ s*L.pay y Y:=by
 obtain ⟨h,i,j,k⟩:=(hx.anchors.and (hy.anchors.and hz.anchors)).exists
 rw [L.pay_eq hx i,L.pay_eq hy j,L.pay_eq hz k,p,q,mul_sub,mul_sub,
  ← add_sub_add_comm,← add_mul,sub_add_cancel,one_mul]
 exact sub_le_sub (L.mount_mix hx.toRoll hy.toRoll hz.toRoll hs w mt h) le_rfl
end Lab
namespace Kit
variable {k:Kit C} (c:Ctx k.flow) (v:Option (FinPlace K))
 {X Y T:Test (ports S v) c.Ω}
lemma Q_mix {s:ℝ} (hs:s∈ Set.Icc 0 1) (m:Test.Mix s X Y T) (a b):
  c.Q v ((1-s)• a+ s• b) T≤ (1-s)*c.Q v a X+ s*c.Q v b Y:=by
 rw [Q_eq,Q_eq,Q_eq]
 exact (k.lab v).pay_mix (rig_run c a) (rig_run c b) (rig_run c _) hs
  (Reel.Blend.rename
   (Reel.Blend.pi fun i=>(Reel.Blend.refl _ s).placeAt (a i) (b i)) _ _)
  (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) m
lemma continuous_dil (T:Test (ports S v) c.Ω) (b):
  Continuous fun a=>c.Q v (a• b) (T.dil a):=by
 suffices h:ConvexOn ℝ Set.univ (fun a=>c.Q v (a• b) (T.dil a)) from
  continuousOn_univ.mp (h.continuousOn isOpen_univ)
 refine ⟨convex_univ,?_⟩
 intro x _ y _ p q hp hq e
 obtain rfl:p= 1- q:=eq_sub_of_add_eq e
 simpa only [smul_eq_mul,add_smul,mul_smul] using
  Q_mix c v ⟨hq,sub_nonneg.mp hp⟩ (T.mix_dil _ x y) (x• b) (y• b)
lemma mix_stitch {Y:Exact c.Ω} (h:X.Stitch Y T) {s u w:ℝ}
  (hu:0≤ u) (hw:0≤ w) (eu:(1-s)*u= 1) (ew:s*w= 1):
  ∃ A B D,Test.Mix s A B D∧ A≤ X.dil u∧ B≤ widen (Y.dil w)∧ T≤ D:=by
 induction h with
 | zero=>exact ⟨_,_,_,.refl 0,Test.nonneg,Test.nonneg,le_rfl⟩
 | down _ l ih=>
   obtain ⟨_,_,_,m,a,b,t⟩:=ih
   exact ⟨_,_,_,m,a,b,l.trans t⟩
 | add _ _ i j=>
   obtain ⟨_,_,_,m,a,b,t⟩:=i
   obtain ⟨_,_,_,m',a',b',t'⟩:=j
   exact ⟨_,_,_,m.add m',Test.add_le.mpr ⟨a,a'⟩,Test.add_le.mpr ⟨b,b'⟩,add_le_add t t'⟩
 | @give k f d e l r=>
   refine ⟨_,_,_,.read k f (u*d) (w*e),
    Test.dil_mono _ hu (Test.singleton_le.mpr l),?_,?_⟩
   · have j:Test.exact (w*e) f≤ widen (J:=ports S v) (Y.dil w):=
      Test.widen_mono (Test.dil_mono _ hw r)
     exact Test.singleton_le.mpr (.determined (Test.exact_le.mp j))
   · rw [← mul_assoc,← mul_assoc s,eu,ew,one_mul,one_mul]
lemma limit_widen (Y:Exact c.Ω) (b):
  Tendsto (fun w:ℝ=>w⁻¹* c.Q v (w• b) (widen (Y.dil w)))
   atTop (𝓝 (c.Q none b Y)):=by
 cases v with
 | some v=>simpa [div_eq_inv_mul,Test.dil] using cold_limit c v b Y
 | none=>
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_gt_atTop 0] with w hw
   refine (inv_mul_cancel_left₀ hw.ne' (c.Q none b Y)).symm.trans ?_
   refine congrArg (w⁻¹* ·) ((cold_scale c b Y hw.le).symm.trans ?_)
   exact congrArg (fun Z:Exact c.Ω=>c.Q none (w• b) Z) (Test.widen_plain (Y.dil w)).symm
lemma Q_stitch {Y:Exact c.Ω} (h:X.Stitch Y T) (a b):
  c.Q v (a+ b) T≤ c.Q v a X+ c.Q none b Y:=by
 let p (w:ℝ):=1- w⁻¹
 have tp:Tendsto p atTop (𝓝 1):=by
  simpa [p] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
   (tendsto_inv_atTop_zero (𝕜:=ℝ)))
 have ti:Tendsto (fun w=>(p w)⁻¹) atTop (𝓝 1):=by simpa using tp.inv₀ one_ne_zero
 have t:Tendsto (fun w=>p w* c.Q v ((p w)⁻¹• a) (X.dil (p w)⁻¹))
   atTop (𝓝 (c.Q v a X)):=by
  simpa [Function.comp_def] using tp.mul (((continuous_dil c v X a).tendsto 1).comp ti)
 apply ge_of_tendsto (t.add (limit_widen c v Y b))
 filter_upwards [tp.eventually (Ioi_mem_nhds (show (0:ℝ)< 1 by norm_num)),
  eventually_gt_atTop 0] with w hp hw
 change 0< p w at hp
 obtain ⟨_,_,D,m,x,y,t⟩:=mix_stitch c v h
  (inv_nonneg.mpr hp.le) hw.le (mul_inv_cancel₀ hp.ne') (inv_mul_cancel₀ hw.ne')
 have j:=Q_mix c v ⟨inv_nonneg.mpr hw.le,sub_nonneg.mp hp.le⟩ m
  ((p w)⁻¹• a) (w• b)
 rw [smul_smul,show 1-w⁻¹= p w from rfl,
  mul_inv_cancel₀ hp.ne',one_smul,
  smul_smul,inv_mul_cancel₀ hw.ne',one_smul] at j
 exact (mono c v _ (t.trans Test.fst_le)).trans
  (j.trans (add_le_add
   (mul_le_mul_of_nonneg_left (mono c v _ (x.trans Test.fst_le)) hp.le)
   (mul_le_mul_of_nonneg_left (mono c v _ (y.trans Test.fst_le)) (inv_nonneg.mpr hw.le))))
end Kit
end DeskTheory.Proof
end RankCircuits
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
private theorem span98 {G L:Scale} {t:Tune G L} {I:NSA.Obj.{0}}
  [G.Small I] [L.Small I] {F:I→G.R} {f:I→L.R} (h:Legal F) (e:∀ i,t.Span (F i) (f i)):
  t.Span (Scale.sum F) (Scale.sum f):=by
 have w:Legal (fun i=>t.unit⁻¹*F i):=legal_bin Scale.legal_mul
  (legal_fun fun I _ _=>legal_auto t.unit⁻¹ I) h
 have p:=Tune.fix_sum (t:=t) (f:=f) w (fun i=>by rw [← div_eq_inv_mul];exact e i)
 rw [Scale.sum_mul _ h,← div_eq_inv_mul] at p
 exact p
theorem Tune.span_sumOn {G L:Scale} {t:Tune G L} {P:NSA.Obj.{0}} {s:HFinset P}
  [G.Light s] [L.Light s] {F:P→ G.R} {f:P→ L.R}
  (hF:Legal F) (hf:Legal f) (e: ∀ p,t.Span (F p) (f p)):
  t.Span (Scale.sumOn s F) (Scale.sumOn s f):=by
 have sub: ∀ i,i∈ HFinset.pred s↔ i∈ s:=fun _=>HFinset.mem_pred
 have w:Legal (fun i:ISub (HFinset.pred s)=>F (ival i)):=
  legal_fun fun _ _ i=>hF.map ((HMeasure.legal_ival (p:=HFinset.pred s)).map i)
 have p:=span98 (t:=t) (f:=fun i=>f (ival i)) w (fun i=>e (ival i))
 exact Eq.mp (congrArg₂ t.Span (Scale.sum_subtype sub hF) (Scale.sum_subtype sub hf)) p
namespace Booth
variable (b:Booth) {a c:b.W}
def Bid (u:b.C.Zone a) (x:b.L.R):=
 ∃ U,b.s.spool.Cheap U∧ Screens U u∧ b.t.Span (b.total U) x
def pct:=b.L.res b.Q.δ.val
theorem fix_pct:b.t.Fix b.Q.δ b.pct:=Scale.res_approx b.discount
theorem pct_nonneg:0≤ b.pct:=b.t.fix0.le b.fix_pct b.Q.δ_nonneg
theorem bid_nonneg {u:b.C.Zone a} {x} (k:b.Bid u x):0≤ x:=
 let ⟨_,_,_,s⟩:=k
 b.t.zero.le s (b.total_nonneg _)
theorem bid_prod {u:b.C.Zone a} {v:b.C.Zone c} {x y} (k:b.Bid u x) (h:b.Bid v y):
  ∃ z,b.Bid (u.prod v) z∧ z≤ x+y:=by
 obtain ⟨U,hU,e,s⟩:=k
 obtain ⟨V,hV,d,r⟩:=h
 have le:=b.total_lag (U.prod V)
 rw [b.total_prod] at le
 have w:=((s.add r).fits.of_le (b.total_nonneg _) le).span
 exact ⟨_,⟨_,
  Spool.lag_prod (fun i:Probe.solo=>i) (fun _=>a) (fun _=>c) hU hV
   ⟨iid _,funext fun i=>(iid_apply i).symm⟩ (legal_fun fun I _ _=>legal_auto a I) (legal_fun fun I _ _=>legal_auto c I),
  (e.prod d).lag (b.s.spool.prod hU.script hV.script),w⟩,
  w.le (s.add r) le⟩
theorem bid_grade {u:b.C.Zone a} {x} (f:b.reel.sig.Arr a c) (k:b.Bid u x):
  ∃ y z,b.Bid (u.ker f) y∧ b.Bid (u.image f) z∧ y+z≤ x∧
  y+z+back b.bar u f≤ (1+b.pct)*x:=by
 obtain ⟨U,hU,e,s⟩:=k
 obtain ⟨i,j⟩:=hU.io f
 obtain ⟨h,g⟩:=b.total_grade U f
 have w:b.t.Span (b.voucher U f) (back b.bar u f):=
  Tune.span_sumOn (by
   refine legal_fun fun I _ p=>?_
   have X:=legal_auto a I
   have Y:=legal_auto c I
   have d:=((b.legal_dye.map X).app p).app (legal_auto U I)
   have w:=(((Film.legal_image.map X).app Y).app d).app (legal_auto f I)
   have m:=(Film.legal_montage.map Y).app w
   exact (Scale.legal_sub.map (legal_auto (b.D* (U.image f).montage.dim) I)).app
    ((Obj.Sub.legal_dim.map (legal_auto (b.hot.box c) I)).app m)) (by
   refine legal_fun fun I _ p=>?_
   have X:=legal_auto a I
   have Y:=legal_auto c I
   have d:=((b.legal_red.map X).app p).app (legal_auto u I)
   have w:=(((Zone.legal_image.map X).app Y).app d).app (legal_auto f I)
   exact (Scale.legal_sub.map (legal_auto (b.d* (u.image f).dim) I)).app
    ((Zone.legal_dim.map Y).app w))
   fun p=>(b.money.times (e.image f).dim).sub ((b.red_screen p e).image f).dim
 have le:=add_le_add (b.total_lag (U.ker f)) (b.total_lag (U.image f))
 have le' :=le.trans h
 have si:=(s.fits.of_le (b.total_nonneg _)
  ((le_add_of_nonneg_left (b.total_nonneg _)).trans le')).span
 have sj:=(s.fits.of_le (b.total_nonneg _)
  ((le_add_of_nonneg_right (b.total_nonneg _)).trans le')).span
 refine ⟨_,_,⟨_,j,(e.ker f).lag (b.s.spool.ker f hU.script),sj⟩,
  ⟨_,i,(e.image f).lag (b.s.spool.image f hU.script),si⟩,
  (sj.add si).le s le',?_⟩
 exact ((sj.add si).add w).le ((b.t.fix1.add b.fix_pct).times s)
  ((add_le_add le le_rfl).trans g)
end Booth
end EllipticRank.Low
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
abbrev room (a:b.W):Band b.Q.C (core a):=
 ⟨(bay a).num,(bay a).den,(bay a).le⟩
abbrev bake (p:b.P) {A:b.K.Wire} (X:Band b.Q.C A):Band b.Q.H A:=
 ⟨_,_,b.Q.red_mono p X.le⟩
theorem n_prod (a c:b.W):
  (b.room (Knobs.prod a c)).n= (b.room a).n.prod (b.room c).n:=
 prod_edge ..
theorem d_prod (a c:b.W):
  (b.room (Knobs.prod a c)).d= (b.room a).d.prod (b.room c).d:=
 prod_edge ..
variable {U:b.Q.C.Zone (core a)} {V:b.Q.C.Zone (core c)}
def white (U:b.Q.C.Zone (core a)):Film b.cold a:=
 ⟨fun _=>(bay a).hull U,legal_fun fun I _ _=>legal_auto ((bay a).hull U) I⟩
theorem legal_white:Legal (@white b):=by
 refine legal_fun fun _ A a=>plot_fun fun _ j U u=>?_
 unfold white
 change Plot (fun i (_:b.J)=>(bay (A (j i))).hull (U i))
 exact plot_fun fun _ k _ _=>(Obj.legal_hull.map (legal_bay.map ((a.reindex j).reindex k))).app (u.reindex k)
theorem frame_white (k:(b.room a).Has U) (j):(b.white U).frame j= U:=
 Band.zone_hull k
theorem has_pair (k:(b.room a).Has U) (w:(b.room c).Has V):
  (b.room (Knobs.prod a c)).Has (U.prod V):=
 ⟨by rw [d_prod];exact Band.prod_mono k.1 w.1,
   by rw [n_prod];exact Band.prod_mono k.2 w.2⟩
abbrev pale:Lamp b where
 h:=b.cold
 s:=b.s.spool
 room:=b.room
 prod_n:=b.n_prod
 prod_d:=b.d_prod
 desc f:=b.cold.desc f Classical.ofNonempty
 pad _:=Hom.id _
 mono _:=by intro _ _ _;simp
 natural f:=by rw [Hom.comp_id,Hom.id_comp];rfl
 echo:=b.white
 montage {a U} k:=by
  have img {X:b.Q.C.Obj} (V:X.Sub):(Hom.id X).image V= V:=by apply Sub.ext;intro x;rw [Hom.mem_image];simp
  rw [img]
  unfold Tune.cell Film.montage
  have hk:(b.white U).still= fun _=>Band.box k:=funext fun j=>
   Sub.zone_injective (b.frame_white k j)
  rw [hk]
 product k w:=Film.byFrame (fun j=>by
  rw [b.frame_white (b.has_pair k w),Film.frame_prod,b.frame_white k,b.frame_white w])
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq Param Filter Ballet St
namespace Cab
variable {F:Cab z} {ε:(fixed Real)} (f:F.Flight ε)
variable (q:Strip) (d:Recipe)
section
omit [PlaceAPI]
def wingK:=4* Real.exp 2
lemma wingK_ok:2≤ wingK:=by
 unfold wingK;linarith [Real.add_one_le_exp 2]
lemma tail_room {r} (p:0≤ r) (w:r≤ 1) {u v} (k: |u-v| ≤ 1) {c:ℝ} (h:0< c):
  Normal.tail (Real.sqrt 2* |r* ((q.δ d)*u)- r* ((q.δ d)*v)|) (-((q.δ d)* c))≤
   (q.δ d)* (wingK/ (1+c)^2):=by
 have e:=q.δ_pos d
 rw [← mul_sub,← mul_sub,mul_left_comm r,abs_mul,abs_of_pos e,mul_left_comm,
  ← mul_neg,Normal.tail_scale _ _ e.le]
 gcongr
 refine (Normal.tail_exp ..).trans ?_
 rw [Real.exp_add]
 have t:(Real.sqrt 2* |r*(u-v)|)^2≤ 2:=by
  rw [mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤ 2)]
  have: |r*(u-v)| ≤ 1:=by rw [abs_mul,abs_of_nonneg p];exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right w (abs_nonneg _) k
  linarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
 have b:Real.exp (-c)≤ 4/(1+c)^2:=by
  rw [Real.exp_neg,show Real.exp c= Real.exp (c/2)^2 by
   rw [sq,← Real.exp_add,add_halves]]
  have g₀:=Real.add_one_le_exp (c/2)
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  nlinarith
 unfold wingK
 rw [mul_div_right_comm]
 exact mul_le_mul b (Real.exp_le_exp.mpr t) (by positivity) (by positivity)
end
section
open NSA.Transfer NSA.Transfer.Prog
omit [PlaceAPI]
private lemma scope98 (s:Slot):Legal s.scopeBand:=by
 refine legal_fun fun J w h=>?_
 unfold Slot.scopeBand
 apply plot_dite
 · exact legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤ y) (Lift.plot_map Band.b h)
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (2:Hy ℝ) J) (Lift.plot_map Band.a h)))
 · apply plot_fun
   intro V t p _
   unfold Slot.mk Slot.mkCore
   refine plot_read _ _ _ ?_
   apply plot_assumeProof
   exact plot_push _ _ (plot_push _ _ (legal_auto Prog.empty V) (h.reindex t)) (legal_auto s.t V)
 · exact plot_fun fun K _ _ _=>legal_auto s K
private lemma hv98 (n:Hy ℕ):Legal (fun i:HFin n=>(hval i:Hy ℝ)):=
 legal_fun fun _ _ h=>Lift.plot_map (fun a:ℕ=>(a:ℝ)) (NSA.P743Read.indexLeg.map h)
private lemma sector98 (s:Slot) (n:Hy ℕ):Legal (fun i:HFin n=>s.sector i):=
 legal_fun fun J _ h=>(scope98 s).map (Lift.plot_map₂ logBand
  (Lift.plot_map₂ (fun x y:ℝ=>x+y) (legal_auto (hlog s.a) J)
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) ((hv98 n).map h) (legal_auto (s.threadWidth n) J)))
  (legal_auto (s.threadWidth n) J))
end
include f
lemma Flight.sector_tail (a:wing.Arc) {u v} (j: |u-v| ≤ 1) {c} (h:0< c):
  Capped (((F.move (((q.slot ε)).sector a) ((tempo d ε)* std u) y₀).ntail
    (F.move (((q.slot ε)).sector a) ((tempo d ε)* std v) y₀)
    (z.main.G.res (std (-((q.δ d)*c))*ε))).val/ ε)
   ((q.δ d)* (wingK/ (1+c)^2)):=by
 let r:=q.vaneFactor a
 have b:0≤ r∧ r≤ 1:=q.vane_bound a
 have k:HasSt r (sts r):=has_sts (Grow.of_abs_le (by rw [abs_of_nonneg b.1,abs_one]; exact b.2))
 have pos:0≤ sts r∧ sts r≤ 1:=by
  exact ⟨(HasSt.zero.le k).mpr (AlmostLE.of_le b.1),(k.le HasSt.one).mpr (AlmostLE.of_le b.2)⟩
 have rwrt (w):
   F.move (((q.slot ε)).sector a) ((tempo d ε)*w) y₀=
    F.dart (((q.slot ε)).sector a) (r* (std (q.δ d)* w)* ε):=by
  rw [dart,mul_comm _ ε]
  unfold r
  rw [←q.tempo_bias d,Strip.bias,← q.arc_freq (ε:=ε),div_mul_cancel₀]
  have hz:=(((q.slot ε)).sector a).a_pos
  intro e
  have m:=(trop_hsqrt _).2.trans (max_eq_left hz.le)
  rw [e,sq,zero_mul] at m
  exact hz.ne m
 rw [rwrt,rwrt]
 have t:=f.tone.dart_tail (f.pace.rib q a)
  (k.mul ((HasSt.of_std (q.δ d)).mul (.of_std u)))
  (k.mul ((HasSt.of_std (q.δ d)).mul (.of_std v))) (.of_std (-((q.δ d)*c)))
 exact (Capped.st t).mono (tail_room q d pos.1 pos.2 j h)
lemma Flight.max_tail (u v:(fixed Real)) {t:((z.main.G)).R} (m:gS.Mod t):
  ∃ a:wing.Arc,
   let r (slot:Slot):=(F.move slot u y₀).ntail (F.move slot v y₀) t
   AlmostLE (z.main.G.res gS.v) (r ((q.slot ε))) (r (((q.slot ε)).sector a)):=by
 let r (slot:Slot):=(F.move slot u y₀).ntail (F.move slot v y₀) t
 have:Nonempty (HFin wing.n):=wing_nonempty
 have k:Legal (fun a:HFin wing.n=>r ((q.slot ε).sector a)^2):=by
  refine legal_fun fun I _ h=>?_
  have w:=(sector98 (q.slot ε) wing.n).map h
  exact (Scale.legal_pow 2).map ((((Flag.legal_ntail.map (z.main.legal_X.map w)).app
   ((F.project_move (ns_std (y 0)) u).legal.map w)).app
   ((F.project_move (ns_std (y 0)) v).legal.map w)).app (legal_auto t I))
 have p:AlmostEq (z.main.G.res gS.v) (r ((q.slot ε))^2) (ravg (fun a:HFin wing.n=>r (((q.slot ε)).sector a)^2)):=
  (F.project_move (ns_std _) u).tail_sq (F.project_move (ns_std _) v)
   (by
    have d:deskScale≤ gS:=QS_strictMono.monotone (by decide:30000≤ 1000000)
    have h:=f.pace.site q
    exact ⟨⟨h.1.1.mono d,h.1.2.1.mono d,h.1.2.2.mono d⟩,h.2.1.mono d,h.2.2.mono d⟩)
   (by
    rw [wing_n]
    exact Scale.Mod.mono (show (QS 60000).Mod _ from (QS_cmp _).2)
     (QS_strictMono.monotone (by decide:60000≤ 1000000))) t m
 obtain ⟨a,h⟩:=exists_high k
 refine ⟨a,?_⟩
 have e:=AlmostLE.trans (AlmostEq.le p) (AlmostLE.of_le h)
 let x:=r (q.slot ε)
 let y:=r ((q.slot ε).sector a)
 have ny:0≤ y:=Flag.ntail_nonneg ..
 change AlmostLE _ x y
 intro d
 apply e
 have u:=Grow.mul d d
 rw [one_mul] at u
 refine Grow.trans u (Grow.of_abs_le ?_)
 change |max (x-y) 0* max (x-y) 0| ≤ |max (x^2-y^2) 0|
 rw [abs_of_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..)),abs_of_nonneg (le_max_right ..)]
 rcases le_total x y with l|l
 · rw [max_eq_right (sub_nonpos.mpr l),zero_mul]; exact le_max_right ..
 rw [max_eq_left (sub_nonneg.mpr l)]
 exact le_trans (by nlinarith) (le_max_left ..)
omit f [PlaceAPI] in
set_option maxHeartbeats 800000 in
private lemma lift98 {G:Scale} {r:ℝ} {w:Hy ℝ} (m:G.Mod w) (b:Capped w r):
  Capped (G.res w) r:=by
 have l:AlmostLE (2:Hy ℝ) (G.res w).val w:=
  fun k=>(AlmostEq.le (AlmostEq.symm (Scale.res_approx m))) (Grow.weaken k)
 have q:Capped (G.res w).val r:=Capped.down b l
 exact q
omit f [PlaceAPI] in
set_option maxHeartbeats 1400000 in
private lemma cap_down {G:Scale} (gg:gS≤ G)
  {x y:G.R} {r:ℝ} (p:Pace ε)
  (h:AlmostLE (G.res gS.v) (x) (y)) (b:Capped (y.val/ ε) r):
  Capped (G.res ε⁻¹* x) r:=by
 have q:=p.eps.2.2
 have u:=q.mono gg
 have pos:0≤ G.res ε⁻¹:=by
  rw [← G.res_zero]
  exact (Scale.res_le_iff G.mod_zero u).mpr (AlmostLE.of_le (inv_pos.mpr p.1).le)
 have l:AlmostLE (G.res gS.v) (G.res ε⁻¹*x) (G.res ε⁻¹*y):=
  D37.mul gg (edge_res gg q) pos h (le_of_eq (by ring))
 rw [div_eq_mul_inv,mul_comm] at b
 have t:=lift98 (u.mul y.mod) b
 rw [Scale.res_mul u y.mod,Scale.res_val] at t
 exact Capped.down t (fun k=>l (Grow.weaken k))
set_option maxHeartbeats 900000 in
lemma Flight.tail {u v} (j: |u-v| ≤ 1) {c} (h:0< c):
  Capped ((F.lead q d ε (y 0) (std u)).ntail
   (F.lead q d ε (y 0) (std v)) ((z.main.G.ofReal) (-((q.δ d)*c)))) ((q.δ d)* (wingK/ (1+c)^2)):=by
 let t:=z.main.G.res (std (-((q.δ d)*c))*ε)
 have gg:=gS_G z
 have me:gS.Mod ε:=Grow.weaken (Much.grow f.pace.2.1)
 have m:=(gS.mod_std (-((q.δ d)*c))).mul me
 have i:=(Pace.eps f.pace).2.2.mono gg
 have pos:0≤ z.main.G.res ε⁻¹:=by
  rw [← z.main.G.res_zero]
  exact (Scale.res_le_iff z.main.G.mod_zero i).mpr (AlmostLE.of_le (inv_pos.mpr f.pace.1).le)
 have e:(z.main.G.ofReal) (-((q.δ d)*c))= z.main.G.res ε⁻¹* t:=by
  unfold t
  rw [← Scale.res_mul i (m.mono gg),
   mul_comm (std _) ε,inv_mul_cancel_left₀ f.pace.1.ne',Scale.res_std]
 obtain ⟨a,k⟩:=f.max_tail q ((tempo d ε)* std u) ((tempo d ε)* std v)
  (t:=t) (edge_res gg m)
 rw [e,lead,lead,F.run_scalar (Pace.eps f.pace),F.run_scalar (Pace.eps f.pace),
  Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,
  Arena.Pt.tail_smul _ _ _ pos]
 exact cap_down gg f.pace k (f.sector_tail q d a j h)
theorem Flight.angle (G:Gear z.rankR) {K:ℝ} (k:wingK≤ K):
  (F.dance G d q ε).Angle K where
 line:=by
  obtain ⟨A,p,b,t⟩:=f.lead_line q d
  exact ⟨A,p,b.trans (wingK_ok.trans k),t⟩
 tail u c hu hc:=by
  have v: |u| ≤ 1:=by rcases hu with h|h<;> rw [h]<;> norm_num
  have a:=f.tail q d (show |u-0| ≤ 1 by simpa) hc
  have b:=f.tail q d (show |0-u| ≤ 1 by simpa) hc
  rw [show std (0:ℝ)= 0 by rfl] at a b
  have w:(q.δ d)* (wingK/ (1+c)^2)≤ (q.δ d)* (K/ (1+c)^2):=by
   have:=q.δ_pos d
   gcongr
  exact ⟨a.mono w,b.mono w⟩
 lipschitz _ _ mu mv:=f.lead_lip q d (still_east z.rankR_pos G) mu mv (wingK_ok.trans k)
 switch j _:=(f.lead_increment q d still_y (still_east z.rankR_pos G)
  (u:=(j:(fixed Real))) (by
   rw [show (j:fixed ℝ)=std (j:ℝ) by rfl]
   exact grow_std _)).mono
  (mul_le_mul_of_nonneg_right (wingK_ok.trans k) (sq_nonneg _))
end Cab
end RankCircuits.Assembly
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Collision Ballet
variable {ε:(fixed Real)} (p:Pace ε) (d:Recipe) (q:Strip)
section
omit [PlaceAPI]
lemma budget_ok (i:d.Reg):0< budget q i∧ budget q i≤ d.radius q i/ 12:=by
 have a:0< 8*(1+q.C)*(q.δ d):=by nlinarith [q.clip,q.δ_pos d]
 have b:8*(1+q.C)*(q.δ d)≤ q.D d/ 12:=by
  (have:=q.bank;have:=q.clip;have:=q.δ_pos d;try simp only [Strip.D] at*;nlinarith)
 cases i
 · rw [budget,Recipe.radius,q.scale d]
   constructor
   · nlinarith [d.casts]
   · linear_combination (d.N:ℝ)*b
 · exact ⟨a,b⟩
lemma penalty_ok (z:Archive) [PlaceAPI] (j:d.Run):
  budget q (some j)* 12* (overhead z* (q.blemish/q.vol))
   ≤ overhead z* q.loss d/ d.N:=by
 have a:=(budget_ok d q (some j)).2
 rw [Recipe.radius] at a
 have t:q.store* (q.blemish/q.vol)≤ q.loss d:=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
   (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) q.store_pos.le).trans (q.loss_floor d)
 rw [q.scale d] at t
 have bp:=q.blemish_pos
 have vp:=q.vol_pos
 have o:0< overhead z:=one_pos.trans_le (over_bounds z).1
 rw [le_div_iff₀ (by linarith [d.casts]:(0:ℝ)< d.N)]
 linear_combination (overhead z)*t+ (overhead z*(q.blemish/q.vol)*d.N*12)*a
end
namespace Cab
variable (F:Cab z) (G:Gear z.rankR) (χ:Window.Color)
def turnstile (ε:(fixed Real)):d.Reg→ (z.main.X (q.slot ε)).Aut
 | none=>1
 | some _=>F.twist χ (q.slot ε)
abbrev target (ε:(fixed Real)) (j:d.Run):=
 F.mark d q (j.val+1) ε (q.slot ε)• F.ideal d q j ε χ
def Ready (R:d.Reg→ ((z.main.X (q.slot ε))).Flag):Prop:=
 ∀ i,(R i).Fits deskScale∧ Much (2) ((R i).nd (((F.dance G d q ε)).center i)) (1)
lemma tw_self (i):(Cab.turnstile d q F χ ε) i* (Cab.turnstile d q F χ ε) i= 1:=by
 cases i
 · simp [turnstile]
 · exact F.twist_sq χ _
include p
variable [Passage]
private lemma rad98:Rad ε:=
 ⟨p.1,Much.grow p.2.1,p.2.2.mono (QS_strictMono.monotone (by decide:30000≤700000))⟩
private lemma good98:(q.slot ε).Good gR:=by
 have a:=(Pace.site q p)
 have e:deskScale≤ gR:=QS_strictMono.monotone (by decide:30000≤700000)
 exact ⟨Slot.later35 a.1 e,a.2.1.mono e,a.2.2.mono e⟩
omit p [PlaceAPI] [Passage] in
private lemma tri98 {H:Scale} {x y u:H.R} (n:0≤ x) (w:x≤ y+u)
  (a:Much 2 y 1) (b:Much 2 u 1):Much 2 x 1:=by
 apply Grow.trans_much _ (Much.add a b)
 exact Grow.of_abs_le ((abs_of_nonneg n).le.trans (w.trans (le_abs_self _)))
omit p [PlaceAPI] [Passage] in
private lemma tiny98 {H:Scale} {x:H.R} (k:gR.Tiny x.val):Much 2 x 1:=by
 change Much 2 x.val 1
 exact fun a=>k (Grow.weaken a)
lemma tw_center (i):
  Much (2) ((((Cab.turnstile d q F χ ε) i)• ((F.dance G d q ε)).center i).nd (((F.dance G d q ε)).center i)) (1):=by
 cases i with
 | none=>rw [turnstile,one_smul,Flag.nd_self]; exact fun e=>one_ne_zero e.eq_zero
 | some j=>
   have k:=F.twist_entry d q j (ε:=ε) (s:=(q.slot ε))
    (rad98 p) (ns_std (Param.y 0)) (good98 p q) χ
   change gR.Tiny ((((Cab.turnstile d q F χ ε) (some j))• ((F.dance G d q ε)).center (some j)).nd (((F.dance G d q ε)).center (some j))).val at k
   exact tiny98 k
lemma tw_ready {R:d.Reg→ ((z.main.X (q.slot ε))).Flag}
  (h:Ready d q F G R):
  Ready d q F G (fun i=>((Cab.turnstile d q F χ ε) i)• R i):=by
 intro i
 let C:=((F.dance G d q ε)).center i
 refine ⟨(h i).1.map ((Cab.turnstile d q F χ ε) i).cutMap,?_⟩
 have w:=Flag.nd_triangle (((Cab.turnstile d q F χ ε) i)• R i) (((Cab.turnstile d q F χ ε) i)• C) C
 rw [show (((Cab.turnstile d q F χ ε) i)• R i).nd (((Cab.turnstile d q F χ ε) i)• C)= (R i).nd C from ((Cab.turnstile d q F χ ε) i).nd_move ..] at w
 unfold C at w
 exact tri98 (Flag.nd_nonneg _ _) w (h i).2 (tw_center p d q F G χ i)
lemma ante_tw (j:d.Run):
  (((F.dance G d q ε)).ante (some j)).Fits deskScale∧
   deskScale.Tiny (((F.twist χ (q.slot ε))• ((F.dance G d q ε)).ante (some j)).nd (((F.dance G d q ε)).ante (some j))).val:=by
 have ns:NS G.ex:=ns_std _
 have k:=F.twist_entry d q j (ε:=ε) (s:=(q.slot ε))
  (rad98 p) ns (good98 p q) χ
 have b:(F.base ε G.ex (q.slot ε)).Fits deskScale:=by
  rw [F.base_eq p.eps]
  have am:deskScale.Mod amplitude:=Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2)
   (QS_strictMono.monotone (by decide:1100≤30000))
  exact ((F.lamp_box (q.slot ε) ns).fits am).scale p.2.2
 exact ⟨b.map (F.mark d q (j.val+1) ε (q.slot ε)).cutMap,k.mono (QS_strictMono.monotone (by decide:30000≤700000))⟩
def changeOne (i) (R T:((z.main.X (q.slot ε))).Flag):=
 (Ballet.cost (z.torque.body (q.slot ε) 0) ε G.m) T (((F.dance G d q ε)).post i)- (Ballet.cost (z.torque.body (q.slot ε) 0) ε G.m) R (((F.dance G d q ε)).ante i)
lemma tw_all (R T:d.Reg→ ((z.main.X (q.slot ε))).Flag) (r:Ready d q F G R)
  (t: ∀ i,(T i).Nudged (R i) (std (budget q i))):
  Capped ((∑ i,changeOne d q F G i (((Cab.turnstile d q F χ ε) i)• R i) (((Cab.turnstile d q F χ ε) i)• T i))-
   ∑ i,changeOne d q F G i (R i) (T i)) (overhead z* q.loss d):=by
 rw [← Finset.sum_sub_distrib,Fintype.sum_option,turnstile,one_smul,one_smul,sub_self,zero_add]
 have pos:(0:ℝ)< d.N:=by linarith [d.casts]
 rw [show overhead z* q.loss d= ∑ _:d.Run,overhead z* q.loss d/ d.N by
  simp [Recipe.Run];field_simp]
 apply Capped.sum
 intro j _
 obtain ⟨x,n⟩:=ante_tw p d q F G χ j
 exact (twist_cost p q F χ (r _).1 (t _) (budget_ok d q (some j)).1 x n G.m).mono
  (penalty_ok d q z j)
theorem perform_tw (K) (k:((F.dance G d q ε)).Perform ((z.torque.body (q.slot ε) 0)) G.m K)
  (R:d.Reg→ ((z.main.X (q.slot ε))).Flag) (r:Ready d q F G R):
  ∃ T:d.Reg→ ((z.main.X (q.slot ε))).Flag,
   (∀ i,(T i).Nudged (R i) (std (budget q i)))∧
   (∀ j,Much (2) ((T (some j)).nd ((target d q F χ ε j).scale ε⁻¹ (p.eps.2.2.mono (gS_G z)))) (1))∧
   Capped (∑ i,changeOne d q F G i (R i) (T i)) ((K+ overhead z)* q.loss d):=by
 let S:=fun i=>((Cab.turnstile d q F χ ε) i)• R i
 have h:Ready d q F G S:=tw_ready p d q F G χ r
 obtain ⟨B,n,g,c⟩:=k S (fun i=>(h i).1.up (((QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_u z)).trans (z.main.ur.trans z.main.on_h.2).le)) (fun i=>(h i).2)
 have b (i):((Cab.turnstile d q F χ ε) i)• S i= R i:=by rw [←mul_smul,tw_self,one_smul]
 refine ⟨fun i=>((Cab.turnstile d q F χ ε) i)• B i,fun i=> ?_,fun j=> ?_,?_⟩
 · rw [← b i];exact (n i).move _
 · let X:=B (some j)
   let Y:=((F.dance G d q ε)).goal j
   let Z:=(target d q F χ ε j).scale ε⁻¹ (p.eps.2.2.mono (gS_G z))
   have i:Much (2) (((F.twist χ (q.slot ε))• X).nd ((F.twist χ (q.slot ε))• Y)) (1):=by
    rw [show ((F.twist χ (q.slot ε))• X).nd ((F.twist χ (q.slot ε))• Y)= X.nd Y from ((F.twist χ (q.slot ε))).nd_move ..]
    exact g j
   have e' :gR.Tiny (((F.twist χ (q.slot ε))• Y).nd Z).val:=
    F.twist_goal d q j (rad98 p) χ G.ex
   change Much (2) (((F.twist χ (q.slot ε))• X).nd Z) (1)
   exact tri98 (Flag.nd_nonneg _ _) (Flag.nd_triangle _ _ _) i (tiny98 e')
 · have dlt:=tw_all p d q F G χ S B h n
   change Capped (∑ i,changeOne d q F G i (S i) (B i)) _ at c
   simp_rw [b] at dlt
   have t:=c.add dlt
   rw [add_sub_cancel,←add_mul] at t
   exact t
end Cab
end RankCircuits.Assembly
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
local instance cabLaunchInst0120x1:(fun {t:Sort _} (_:t)=>t) (@Kit.flow_laws):= @Kit.flow_laws
lemma Spot.rate_eq (p:E.Spot):E.flow.e p.bundle* (E.D/ E.Z)= p.e:=
 congrArg (· * _) (Kit.e_eq (E.kit.box p.st))
namespace Chart
variable (c:E.Chart) (v:E.Mode) (u:ℝ)
 {T X:Test (E.port v) E.Ω} {A:Type}
@[simp] lemma q_zero:c.q v u 0= 0:=by
 simp [q]
lemma mono (h:T≤ X):c.q v u T≤ c.q v u X:=
 div_le_div_of_nonneg_right
  (c.ctx.Q_mono _ _ (Test.pull_mono (Test.dil_mono _ E.D_pos.le h) _)) E.Z_pos.le
lemma dil (T:Exact E.Ω) {r:ℝ} (h:0≤ r):
  c.q none (r*u) (T.dil r)= r* c.q none u T:=by
 have ha:(fun _:c.ctx.I=>E.D* (r*u))= r• (fun _:c.ctx.I=>E.D* u):=
  funext fun _=>mul_left_comm E.D r u
 have ht:((T.dil r).dil E.D).pull c.emb= ((T.dil E.D).pull c.emb).dil r:=by
  simp only [Test.pull_dil,Test.dil_dil,mul_comm E.D r]
 have he:=Kit.cold_scale c.ctx (fun _=>E.D* u) ((T.dil E.D).pull c.emb) h
 have hq:=congrArg₂ (fun b (Z:Exact c.ctx.Ω)=>c.ctx.Q none b Z) ha ht
 exact (congrArg (· / E.Z) (hq.trans he)).trans (mul_div_assoc' _ _ _).symm
lemma stitch {Y:Exact E.Ω} (b) (h:X.Stitch Y T):
  c.q v (u+b) T≤ c.q v u X+ c.q none b Y:=by
 unfold q; rw [mul_add,← add_div]
 exact div_le_div_of_nonneg_right
  (Kit.Q_stitch c.ctx v ((h.dil E.D_pos.le).pull _) _ _) E.Z_pos.le
def e (f:E.Ω→ A):=c.ctx.ent (f∘ c.emb)* (E.D/ E.Z)
lemma convex (f:E.Ω→ A) (T):
  ConvexOn ℝ Set.univ (fun d=>c.q v u (T+ .exact d f)):=by
 refine ⟨convex_univ,?_⟩
 intro x _ y _ p s hp hs h
 obtain rfl:=eq_sub_of_add_eq h
 unfold q
 rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
   ← mul_div_assoc,← mul_div_assoc,← add_div]
 apply div_le_div_of_nonneg_right _ E.Z_pos.le
 let a:c.ctx.I→ ℝ:=fun _=>E.D* u
 simp only [Test.add_dil,Test.add_pull,Test.exact_dil,Test.exact_pull,
  mul_add E.D,mul_left_comm E.D (1-s),mul_left_comm E.D s]
 change c.ctx.Q v a _≤ _
 conv_lhs=>rw [show a= (1-s)• a+ s• a by rw [← add_smul,sub_add_cancel,one_smul]]
 exact Kit.Q_mix c.ctx v ⟨hs,sub_nonneg.mp hp⟩ (.add (.refl _)
  (.read (.exact _) _ _ _)) _ _
lemma cap (f:E.Ω→ A) (T) {d} (h:u≤ d):
  c.q v u (T+ .exact d f)≤ c.q v u T+ (d-u)* c.e f:=by
 let x:=E.D* d- E.D* u
 unfold q e
 rw [show (d-u)* (_* _)= (x* c.ctx.ent (f∘ c.emb))/ E.Z by dsimp [x]; ring,← add_div]
 simp only [Test.add_dil,Test.add_pull,Test.exact_dil,Test.exact_pull]
 apply div_le_div_of_nonneg_right _ E.Z_pos.le
 apply c.ctx.Q_add_le _ _ _ le_rfl (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h E.D_pos.le))
 rw [Test.exact_shift,show E.D*d+ -x= E.D*u by dsimp [x]; ring]
 exact (c.ctx.le_reveals (fun _=>le_rfl) (by simp)).trans Test.snd_le
lemma saturated (f:E.Ω→ A) (T) {d z r} (h:u< d) (hz:d≤ z) (cap:c.e f≤ r)
  (sat:c.q v u T+ (d-u)*r≤ c.q v u (T+ .exact d f)):
  c.q v u (T+ .exact z f)= c.q v u T+ (z-u)*r:=by
 refine le_antisymm ((c.cap _ _ _ _ (h.le.trans hz)).trans (by
  gcongr; exact sub_nonneg.mpr (h.le.trans hz))) ?_
 rcases hz.eq_or_lt with rfl | lt
 · exact sat
 have i:=(c.convex v u f T).slope_mono_adjacent trivial trivial h lt
 have j:r≤ (c.q v u (T+ .exact d f)- c.q v u (T+ .exact u f))/ (d-u):=by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  linarith only [sat,c.cap v u f T le_rfl]
 have k:=(le_div_iff₀ (sub_pos.mpr lt)).mp (j.trans i)
 linarith only [sat,k]
def atQ (s:E.Spot→ ℝ) (T:Test (E.port v) E.Ω):ℝ:=
 c.ctx.Q v (fun i=>E.D* s i.val) ((T.dil E.D).pull c.emb)/ E.Z
@[simp] lemma atQ_const (T):c.atQ v (fun _=>u) T= c.q v u T:=rfl
lemma ready (T) {s:E.Spot→ ℝ} (h: ∀ p∈ c,u≤ s p):
  c.q v u (T+ ∑ p∈ c,Test.exact (s p) p.sym)=
   c.atQ v s T+ ∑ p∈ c,(s p- u)* p.e:=by
 have reveals:
   ∑ p∈ c,Test.exact (E.D* s p) (p.sym∘ c.emb)=
   c.ctx.reveals (P:=E.port v) (fun i=>E.D* s i.val):=by
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun p _=> ?_
  rw [show p.val.sym∘ c.emb= c.ctx.sym p from funext (Chart.emb_at p.2)]
  rfl
 simp only [q,Test.add_dil,Test.sum_dil,Test.exact_dil,
  Test.add_pull,Test.sum_pull,Test.exact_pull,reveals]
 have l:(fun _:c.ctx.I=>E.D*u)≤ (fun i=>E.D*s i.val):=
  fun i=>mul_le_mul_of_nonneg_left (h _ i.2) E.D_pos.le
 rw [Kit.ready c.ctx v l,add_div,
  Finset.sum_div,← Finset.sum_attach c]
 unfold atQ
 congr 1
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [← i.val.rate_eq]
 change (_* E.flow.e i.val.bundle)/ _= _
 ring
lemma single_price (p:E.Spot) {d} (h:u≤ d):
  q {p} v u (.exact d p.sym)= (d-u)* p.e:=by
 simpa using ready {p} v u 0 (s:=fun _=>d) (fun _ _=>h)
end Chart
end Env
end EllipticRank.LEX
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
def τ:=factor b.bar* b.L.res b.L.v
theorem v_pos:0< b.L.res b.L.v:=by
 apply lt_of_lt_of_le (zero_lt_one)
 rw [← b.L.res_one]
 exact (Scale.res_le_iff b.L.mod_one (show b.L≤ b.L from le_rfl)).mpr
  (AlmostLE.of_le (one_le_two.trans b.L.two_le))
theorem τ_nonneg:0≤ b.τ:=mul_nonneg (factor_nonneg _) b.v_pos.le
def limit (a:b.W):=b.τ* (b.s.spool.roof b.t a).dim+ 1
theorem legal_limit:Legal b.limit:=by
 refine legal_fun fun I _ a=>?_
 have h:=(Zone.legal_dim.map a).app ((b.s.spool.legal_roof (t:=b.t)).map a)
 exact (Scale.legal_add.map ((Scale.legal_mul.map (legal_auto b.τ I)).app h)).app (legal_auto (1:b.L.R) I)
def cost (V:Film b.cold a):=b.t.clip (b.limit a) (b.total V)
def ask (u:b.C.Zone a) (V:Film b.cold a) (v:b.C.Zone a):=
 b.cost V+ b.τ* rink u v
def token {P:Probe} {A:P→ b.W} (m:b.s.spool.Shelf A) (p)
  (u:b.C.Zone (A p)) (k:m.T):=
 b.ask u (m.give p k) (b.s.spool.project b.t _ (m.cheap p k).dubs)
theorem token_beats {P:Probe} {A:P→ b.W} (m:b.s.spool.Shelf A) (p)
  (u:b.C.Zone (A p)) {V:Film b.cold (A p)} {v} (hV:b.s.spool.Cheap V)
  (e:Screens V (s:=b.s.spool) (t:=b.t) v):
  ∃ k,b.token m p u k≤ b.ask u V v:=by
 obtain ⟨k,w⟩:=m.get_lag p hV
 have s:=b.s.spool.screens b.t _ (m.cheap p k).dubs
 refine ⟨k,?_⟩
 rw [token,s.unique (w.symm ▸ e.lag hV.script),w]
 exact add_le_add (Tune.clip_mono (b.total_nonneg _) (b.total_lag V)) le_rfl
theorem penalty_ask {I:NSA.Obj.{3}} {P:Probe} (g:I→ P) (A:P→ b.W)
  {u v: ∀ i,b.C.Zone (A (g i))} {V: ∀ i,Film b.cold (A (g i))}
  (hu:b.C.rplot u) (hV:b.s.spool.Stock V) (e: ∀ i,Screens (V i) (v i))
  (hg:IsInternal g) (hA:Legal A):
  Penalty (fun i=>b.ask (u i) (V i) (v i)):=by
 have f:=hV.fed g A hg hA
 refine Penalty.add ?_ (Penalty.mul_left ?_ (.const b.τ) (fun _=>b.τ_nonneg))
 · obtain ⟨_,fast⟩:=f
   exact Tune.penalty_clip b.s.low b.s.thin
    (b.pair.price (a:=fun p=>(b.cold.box (A p)).wire) g hg (legal_fun fun _ _ i=>Obj.legal_wire.map (b.cold.legal_box.map (hA.map i))) fast)
    (fun _=>b.total_nonneg _)
    ((show Legal (fun p=>b.limit (A p)) from legal_fun fun _ _ i=>b.legal_limit.map (hA.map i)).global.pull g hg)
 obtain ⟨U,hU,w⟩:=Screens.rplot.mp hu
 refine (Fed.penalty (t:=b.t) g A (hU.fed g A hg hA) f b.s.low hg hA).congr fun i=> ?_
 rw [rink,Zone.leak,Zone.leak,(w i).size,(e i).size,((w i).inf (e i)).size,((e i).inf (w i)).size]
 rfl
theorem penalty_token {I:NSA.Obj.{3}} {P:Probe} (g:I→ P) {A:P→ b.W}
  (m:b.s.spool.Shelf A) {u: ∀ i,b.C.Zone (A (g i))} (k:I→ m.T)
  (hu:b.C.rplot u) (hg:IsInternal g) (hA:Legal A) (hk:IsInternal k):
  Penalty (fun i=>b.token m (g i) (u i) (k i)):=
 b.penalty_ask g A hu (m.stock g k hg hk) (fun _=>b.s.spool.screens ..) hg hA
theorem auction (u:b.C.Zone a):
  ∃ x,(∀ {V v},b.s.spool.Cheap V→ Screens V v→ x≤ b.ask u V v)∧
   (∃ V v,b.s.spool.Cheap V∧ Screens V v∧ x= b.ask u V v):=by
 obtain ⟨m⟩:=b.s.shelf (A:=fun _:Probe.solo=>a) (by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app])
 let p:Probe.solo:=std PUnit.unit
 have:=m.ne
 obtain ⟨_,cheap,w⟩:=Screens.cheap u
 obtain ⟨k,hk⟩:=Reward.exists_max (b.penalty_token (fun _=>p) m (fun k=>k)
  (Screens.rplot.mpr ⟨_,cheap.stock,fun _=>w⟩) ⟨iconst _ p,funext fun i=>(iconst_apply p i).symm⟩ (legal_fun fun I _ _=>legal_auto a I) ⟨iid _,funext fun i=>(iid_apply i).symm⟩)
 refine ⟨b.token m p u k,fun {_ _} h e=> ?_,_,_,m.cheap p k,b.s.spool.screens ..,rfl⟩
 obtain ⟨_,w⟩:=b.token_beats m p u h e
 exact (neg_le_neg_iff.mp (hk _)).trans w
def ht (u:b.C.Zone a):=(b.auction u).choose
theorem ht_le (u:b.C.Zone a) {V v} (hV:b.s.spool.Cheap V) (e:Screens V v):
 b.ht u≤ b.ask u V v:=(b.auction u).choose_spec.1 hV e
theorem sold (u:b.C.Zone a):
  ∃ V v,b.s.spool.Cheap V∧ Screens V v∧ b.ht u= b.ask u V v:=
 (b.auction u).choose_spec.2
theorem penalty_ht {I:NSA.Obj.{3}} {P:Probe} (g:I→ P) (A:P→ b.W)
  {u: ∀ i,b.C.Zone (A (g i))}
  (hu:b.C.rplot u) (hg:IsInternal g) (hA:Legal A):
  Penalty (fun i=>b.ht (u i)):=by
 obtain ⟨m⟩:=b.s.shelf hA
 have le (i k):b.ht (u i)≤ b.token m (g i) (u i) k:=
  b.ht_le _ (m.cheap ..) (b.s.spool.screens ..)
 obtain ⟨g,rfl⟩:=hg
 refine Reward.is_max (fun i k=>neg_le_neg (le i k)) (fun i=> ?_)
  (b.penalty_token (fun z=>g (ifst z)) m isnd
   (Wealth.pull ifst (hA.petit.pull g ⟨g,rfl⟩) hu first_internal)
   (IsInternal.comp (show IsInternal (fun i=>g i) from ⟨g,rfl⟩) first_internal) hA second_internal)
 obtain ⟨_,_,cheap,e,w⟩:=b.sold (u i)
 obtain ⟨k,v⟩:=b.token_beats m (g i) (u i) cheap e
 exact ⟨k,neg_inj.mpr (le_antisymm (v.trans_eq w.symm) (le i k))⟩
theorem legal_ht:Legal (@ht b):=by
 apply legal_fun;intro I₀ A hA;apply plot_fun;intro P ρ3 u hu;have hA:=(hA.reindex ρ3);let A:=fun i=>A (ρ3 i)
 exact plot_iff_legal.mpr (b.penalty_ht (fun i=>i) A
  ((Wealth.probe (plot_iff_legal.mp hA)).mpr (plot_iff_legal.mp hu))
  (by (apply Legal.internal;solve_by_elim [legal_auto,Legal.app,legal_fun,Plot.app])) (plot_iff_legal.mp hA)).legal
end Booth
end EllipticRank.Low
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
variable {p:b.P} {U:b.Q.H.Zone (core a)} {V:b.Q.H.Zone (core c)}
abbrev amber (p:b.P) (a:b.W):=b.bake p (b.room a)
theorem amber_n (p) (a c:b.W):
  (b.amber p (Knobs.prod a c)).n= (b.amber p a).n.prod (b.amber p c).n:=by
 change b.Q.red p (b.room _).n= _
 rw [b.n_prod];exact b.Q.red_prod ..
theorem amber_d (p) (a c:b.W):
  (b.amber p (Knobs.prod a c)).d= (b.amber p a).d.prod (b.amber p c).d:=by
 change b.Q.red p (b.room _).d= _
 rw [b.d_prod];exact b.Q.red_prod ..
def glint (p:b.P) (U:b.Q.H.Zone (core a)):=
 b.emit p (fun _=>(b.lane a p).hull U) (by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app])
theorem legal_glint:Legal (@glint b):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ j _ p=>plot_fun fun _ k _ u=>?_
 have w:=(a.reindex j).reindex k
 have v:=p.reindex k
 unfold glint
 exact b.plot_emit w v (plot_fun fun _ r _ _=>
  (Obj.legal_hull.map (((b.legal_lane.map w).app v).reindex r)).app (u.reindex r))
open Classical in
theorem frame_glint (k:(b.amber p a).Has U) (j):
  (b.glint p U).frame j= if p= b.label j then U else (b.amber (b.label j) a).d:=by
 rw [glint,frame_emit]
 split
 · exact Band.zone_hull k
 · rfl
theorem amber_pair (k:(b.amber p a).Has U) (w:(b.amber p c).Has V):
  (b.amber p (Knobs.prod a c)).Has (U.prod V):=
 ⟨by rw [amber_d];exact Band.prod_mono k.1 w.1,
   by rw [amber_n];exact Band.prod_mono k.2 w.2⟩
abbrev ruby (p:b.P):Lamp b where
 h:=b.hot
 s:=Hot.spool b.q
 room:=b.amber p
 prod_n:=b.amber_n p
 prod_d:=b.amber_d p
 desc f:=b.descLane f p
 pad a:=b.pad a p
 mono a:=b.mono_pad a p
 natural f:=b.shift_pad f p
 echo:=b.glint p
 montage {a U} k:=by
  rw [glint,montage_emit,show (b.lane a p).hull U= Band.box k from
   Sub.zone_injective (Band.zone_hull k)]
  rfl
 product k w:=Film.byFrame (fun j=>by
  rw [b.frame_glint (b.amber_pair k w),Film.frame_prod,b.frame_glint k,b.frame_glint w]
  split_ifs with h
  · exact if_pos h
  · exact (if_neg h).trans (b.amber_d ..))
def melt (p:b.P) (U:b.Q.H.Zone (core a)):b.H.Zone a:=
 b.q.showFilm b.t (b.glint p U)
theorem hit_melt (k:(b.amber p a).Has U):(b.ruby p).Hit U (b.melt p U):=
 ⟨k,b.q.screen ..⟩
theorem legal_melt:Legal (@melt b):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ j _ p=>plot_fun fun _ k _ u=>?_
 have w:=(a.reindex j).reindex k
 exact ((b.q.legal_showFilm (t:=b.t)).map w).app (((b.legal_glint.map w).app (p.reindex k)).app u)
theorem hit_red (p) {W:b.Q.C.Zone (core a)} {w:b.C.Zone a} (e:b.pale.Hit W w):
  (b.ruby p).Hit (b.Q.red p W) (b.red p w):=by
 have k:(b.amber p a).Has (b.Q.red p W):=⟨b.Q.red_mono p e.has.1,b.Q.red_mono p e.has.2⟩
 refine ⟨k,?_⟩
 have eq:(b.ruby p).echo (b.Q.red p W)= b.dye p (b.white W):=by
  change b.glint _ _= _
  apply Film.byFrame
  intro j
  rw [b.frame_glint k,b.frame_dye,b.frame_white e.has]
 rw [eq]
 exact b.red_screen p e.screens
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Collision Ballet
variable {ε:(fixed Real)} (p:Pace ε) (d:Recipe) (q:Strip)
namespace Cab
variable (F:Cab z) (G:Gear z.rankR) (χ:Window.Color)
def ghost (ε:(fixed Real)) (i):=F.mark d q (d.number i) ε (q.slot ε)
def starting (ε:(fixed Real)) (i):=F.ghost d q ε i• F.lamp (q.slot ε) G.ex
def resting (ε:(fixed Real)) (i):=F.ghost d q ε i• F.lamp (q.slot ε) y₀
def ending (ε:(fixed Real)):d.Reg→ (z.main.X (q.slot ε)).Flag
 | none=>if d.rank then F.ghost d q ε none• F.move (q.slot ε) ε G.ex
  else F.starting d q G ε none
 | some j=>F.starting d q G ε (some j)
def score (ε:(fixed Real)) (i) (R T:(z.main.X (q.slot ε)).Flag):=
 tally G ε (F.starting d q G ε i) (F.ending d q G ε i) R T
def Entrance (R:d.Reg→ ((z.main.X (q.slot ε))).Flag):=
 ∀ i,(R i).Fits deskScale∧ Much (2) (((R i).nd ((Cab.resting d q F ε) i)).val) (ε)
def Exit (K:ℝ) (R T:d.Reg→ ((z.main.X (q.slot ε))).Flag):=
 (∀ i,(T i).Nudged (R i) (ε* std (d.radius q i)/12))∧
 (∀ j,Much (2) (((T (some j)).nd (target d q F χ ε j)).val) (ε))∧
 Capped (-(∑ i,F.score d q G ε i (R i) (T i))) (K* q.loss d)
include p
lemma ghost_unit (i) (y:HParam) {m}:
  (F.mark d q (no i) ε ((q.slot ε))).move (F.base ε y (q.slot ε))=
   (F.ghost d q ε i• F.lamp (q.slot ε) y).scale ε⁻¹ m:=by
 rw [F.base_eq p.eps,Iso.move_scale]
 cases i<;> rfl
lemma center_unit (i) {m}:((F.dance G d q ε)).center i= ((Cab.resting d q F ε) i).scale ε⁻¹ m:=
 ghost_unit p d q F i y₀
lemma ante_unit (i) {m}:((F.dance G d q ε)).ante i= ((Cab.starting d q F G ε) i).scale ε⁻¹ m:=
 ghost_unit p d q F i G.ex
lemma post_unit (i) {m}:((F.dance G d q ε)).post i= ((Cab.ending d q F G ε) i).scale ε⁻¹ m:=by
 cases i with
 | some j=>exact ante_unit p d q F G (some j)
 | none=>
  rw [Play.post,ending]
  split
  · change (F.mark d q 0 ε ((q.slot ε))).move ((F.stage ε G.ex ((q.slot ε))).run _)= _
    rw [F.run_scalar p.eps,Iso.move_scale]
    rfl
  · exact ante_unit p d q F G none
lemma change_eq (i) (R T:((z.main.X (q.slot ε))).Flag) (m):
  changeOne d q F G i (R.scale ε⁻¹ m) (T.scale ε⁻¹ m)=
   - F.score d q G ε i R T:=by
 rw [changeOne,post_unit p d q F G i (m:=m),ante_unit p d q F G i (m:=m),
  unit_cost p,unit_cost p,score,tally,sub_div,neg_sub]
variable [Passage]
set_option maxHeartbeats 900000 in
theorem exists_exit (K) (k:((F.dance G d q ε)).Perform ((z.torque.body (q.slot ε) 0)) G.m K)
  (R:d.Reg→ ((z.main.X (q.slot ε))).Flag) (r:Entrance d q F R):
  ∃ T,Exit d q F G χ (K+overhead z) R T:=by
 have a:deskScale≤ z.main.G:=(QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)
 have m:=p.2.2.mono a
 have n:z.main.G.Mod ε:=Grow.weaken p.2.1.grow
 let S:=fun i=>(R i).scale ε⁻¹ m
 have h:Ready d q F G S:=by
  intro i
  refine ⟨(r i).1.scale p.2.2,?_⟩
  rw [center_unit p d q F G i (m:=m)]
  exact (close_scale p a m).mpr (r i).2
 obtain ⟨B,b,g,c⟩:=perform_tw p d q F G χ K k S h
 let T:=fun i=>(B i).scale ε n
 have e' (i):(T i).scale ε⁻¹ m= B i:=
  scale_cancel _ p.1 (inv_pos.mpr p.1) (inv_mul_cancel₀ p.1.ne')
 have er (i):(S i).scale ε n= R i:=
  scale_cancel _ (inv_pos.mpr p.1) p.1 (mul_inv_cancel₀ p.1.ne')
 refine ⟨T,fun i=> ?_,fun j=> ?_,?_⟩
 · rw [← er i]
   refine ((b i).scale ε n).mono ?_
   rw [max_eq_left p.1.le,mul_div_assoc]
   exact mul_le_mul_of_nonneg_left
    (by simpa only [std_div,std_ofNat] using std_strictMono.monotone (budget_ok d q i).2) p.1.le
 · apply (close_scale p a m).mp
   rw [e']
   exact g j
 · rw [← Finset.sum_neg_distrib]
   simp_rw [← change_eq p d q F G _ _ _ m,e']
   exact c
end Cab
end RankCircuits.Assembly
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Chart
variable [DecidableEq E.Spot]
variable {c d:E.Chart} (g:Disjoint c d)
include g
def sumUnion:c⊕ d≃ (↑(c∪ d:E.Chart):Type):=
 let f:c⊕ d→ ↥(c∪ d:E.Chart):=Sum.elim
  (fun p=> ⟨p.val,Finset.mem_union_left _ p.2⟩)
  (fun p=> ⟨p.val,Finset.mem_union_right _ p.2⟩)
 Equiv.ofBijective f (by
  refine ⟨?_,?_⟩
  · rintro (⟨p,h⟩|⟨p,h⟩) (⟨q,k⟩|⟨q,k⟩) e
    all_goals obtain rfl:p= q:=congrArg Subtype.val e
    · rfl
    · exact (Finset.disjoint_left.mp g h k).elim
    · exact (Finset.disjoint_left.mp g k h).elim
    · rfl
  · rintro ⟨p,h⟩
    rcases Finset.mem_union.mp h with l|r
    · exact ⟨.inl ⟨p,l⟩,rfl⟩
    · exact ⟨.inr ⟨p,r⟩,rfl⟩)
def join:(c.ctx.prod d.ctx).Rename (ctx (c∪ d)) where
 key:=sumUnion g
 agrees:=by rintro (_|_)<;> rfl
lemma join_fst:c.read∘ (emb (c∪ d)∘ (join g).send)= Prod.fst:=by
 funext x p
 change p.val.sym (emb _ _)= _
 rw [emb_at (Finset.mem_union_left _ p.2)]
 exact ((join g).apply (Sum.inl p) x).symm
lemma pull_join_fst {P} {T:Test P E.Ω} (h:Scoped c T):
  (T.pull (emb (c∪ d))).pull (join g).send= (T.pull c.emb).pull Prod.fst:=by
 rw [← join_fst g,← Test.pull_pull (T.pull c.emb),h.emb,Test.pull_pull]
lemma join_snd:d.read∘ (emb (c∪ d)∘ (join g).send)= Prod.snd:=by
 funext x p
 change p.val.sym (emb _ _)= _
 rw [emb_at (Finset.mem_union_right _ p.2)]
 exact ((join g).apply (Sum.inr p) x).symm
lemma pull_join_snd {P} {T:Test P E.Ω} (h:Scoped d T):
  (T.pull (emb (c∪ d))).pull (join g).send= (T.pull d.emb).pull Prod.snd:=by
 rw [← join_snd g,← Test.pull_pull (T.pull d.emb),h.emb,Test.pull_pull]
lemma starts_join (s:E.Spot→ ℝ):
  (fun i=>s i.val)∘ (join g).key=
  Sum.elim (fun i:c.ctx.I=>s i.val) (fun j:d.ctx.I=>s j.val):=by
 funext i
 cases i<;> rfl
lemma union_atQ (v:E.Mode) (s)
  {X Y:Test (E.port v) E.Ω} (h:Scoped c X) (j:Scoped d Y):
  atQ (c∪ d) v s (X+ Y)= c.atQ v s X+ d.atQ v s Y:=by
 unfold atQ
 rw [← (join g).reindex,starts_join g (fun p=>E.D* s p),
  Test.add_dil,Test.add_pull,Test.add_pull,pull_join_fst g (Scoped.dil_iff.mpr h),
  pull_join_snd g (Scoped.dil_iff.mpr j),Kit.prod_add,add_div]
lemma union_q (v:E.Mode) (u)
  {X Y:Test (E.port v) E.Ω} (h:Scoped c X) (j:Scoped d Y):
  q (c∪ d) v u (X+ Y)= c.q v u X+ d.q v u Y:=
 union_atQ g v (fun _=>u) h j
omit g
lemma insert_q (v:E.Mode) {u} {p} (m:p∉ c) {T:Test (E.port v) E.Ω}
  (h:Scoped c T) {b} (hu:u≤ b):
  q (insert p c) v u (T+ .exact b p.sym)= c.q v u T+ (b-u)*p.e:=by
 rw [← Finset.union_singleton,union_q (by simpa) _ _ h
  (Scoped.exact_iff.mpr (Uses.spot (by simp))),single_price _ _ _ hu]
end Chart
lemma Chart.q_sub (v:E.Mode) (u) {c d:E.Chart} (l:c⊆ d)
  {T:Test (E.port v) E.Ω} (h:Scoped c T):
  d.q v u T= c.q v u T:=by
 classical
 have g:Disjoint c (d \ c):=Finset.disjoint_sdiff
 simpa [Finset.union_sdiff_of_subset l] using union_q g v u h Scoped.zero
end Env
end EllipticRank.LEX
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
theorem offered (u:b.C.Zone a) {v:b.C.Zone a} {x} (h:b.Bid v x):
  b.ht u≤ x+ b.τ* rink u v:=
 let ⟨_,cheap,e,s⟩:=h
 (b.ht_le u cheap e).trans (add_le_add (Tune.clip_le_of (b.total_nonneg _) s) le_rfl)
theorem below (u:b.C.Zone a):b.ht u< b.limit a:=by
 have bot:b.Bid (⊥ :b.C.Zone a) 0:=⟨_,b.s.spool.cheap_bot,Screens.bot,by
  rw [total_bot];exact b.t.zero⟩
 apply (b.offered u bot).trans_lt
 rw [zero_add,rink,Zone.leak_bot,Zone.bot_leak,add_zero]
 exact (mul_le_mul_of_nonneg_left (Zone.dim_mono (Spool.roof_all u))
  b.τ_nonneg).trans_lt (lt_add_of_pos_right _ zero_lt_one)
abbrev pool:Pool b.bar b.τ b.pct where
 Bid:=b.Bid
 ht:=b.ht
 legal_ht:=b.legal_ht
 lip_nn:=b.τ_nonneg
 pct_nn:=b.pct_nonneg
 minimum u:=
  let ⟨V,v,cheap,e,w⟩:=b.sold u
  have h:b.cost V< b.limit _:=
    (le_add_of_nonneg_right (mul_nonneg b.τ_nonneg (rink_nonneg u v))).trans_lt
     (w.ge.trans_lt (b.below u))
  ⟨v,b.cost V,⟨V,cheap,e,Tune.clip_span (b.total_nonneg _) h⟩,w⟩
 offered:=b.offered
 nonneg:=b.bid_nonneg
 prod:=b.bid_prod
 grade:=b.bid_grade
abbrev gauge:QGauge b.L b.P b.labels b.d b.reel.sig:=
 b.pool.gauge (max b.pct (b.L.res b.L.v)⁻¹) (le_max_left ..) (by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) b.τ_nonneg)
  rw [τ,mul_comm (factor _),← mul_assoc,inv_mul_cancel₀ b.v_pos.ne',one_mul])
theorem ht_vs (U:Film b.cold a) (hU:b.s.spool.Cheap U)
  {u:b.C.Zone a} (e:Screens U u):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.L.v) ((b.gauge.ht u).val) ((b.total U/ b.t.unit).val)):=by
 have h:=b.ht_le u hU e
 rw [ask,rink_self,mul_zero,add_zero] at h
 exact le_trans' h (Tune.clip_le (b.total_nonneg _))
where
 le_trans' {x y:b.L.R} {z:(fixed Real)} (h:x≤ y)
  (k:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.L.v) (y.val) (z))):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.L.v) (x.val) (z)):=AlmostLE.trans (Scale.R.le_iff.mp h) k
end Booth
end EllipticRank.Low
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
variable {p:b.P} {X:Band b.Q.H (core a)} {Y:Band b.Q.H (core c)}
 {x:Band b.H a} {y:Band b.H c}
variable (i:(b.ruby p).Lit X x) (j:(b.ruby p).Lit Y y)
open Classical
variable {W:X.obj.Sub} {w:x.obj.Sub} {T:b.G.R} {t:b.L.R}
theorem gate_roll (e:i.gate.Matches W w) (k:b.t.Fix T t):
  i.gate.Matches (W.roll T) (w.roll t):=by
 replace e:=i.test.mp e
 apply i.test.mpr
 refine ⟨i.has _,?_⟩
 have eq:b.glint p (W.roll T).zone=
    (b.glint p W.zone).roll T⊔ b.glint p X.d:=by
  refine Film.byFrame fun j=> ?_
  rw [b.frame_glint (i.has _),Film.frame_sup,Film.frame_roll (h:=b.hot),b.frame_glint e.has,
    b.frame_glint i.d.has,sup_assoc]
  split
  · subst p
    rw [sup_eq_right.mpr i.d.has.1]
    exact W.zone_roll T
  · let D:=(b.amber (b.label j) a).d
    change D= D.roll T⊔ (D⊔ D)
    rw [sup_idem,sup_eq_right.mpr]
    intro s y h
    obtain ⟨_,g,rfl⟩:=Zone.mem_roll.mp h
    exact D.roll_mem T g
 change Screens (b.glint _ _) _
 rw [eq,Sub.zone_roll]
 exact (e.screens.roll k).sup i.d.screens
theorem gate_back (e:i.gate.Matches W w) (k:b.t.Fix T t):
  i.gate.Matches (W.back T) (w.back t):=by
 replace e:=i.test.mp e
 apply i.test.mpr
 refine ⟨i.has _,?_⟩
 have eq:b.glint p (W.back T).zone=
    b.glint p X.n⊓ (b.glint p W.zone).back T:=by
  refine Film.byFrame fun j=> ?_
  rw [b.frame_glint (i.has _),Film.frame_inf_back (h:=b.hot),b.frame_glint e.has,b.frame_glint i.n.has]
  split
  · rfl
  · apply Zone.ext; intro x
    rw [Zone.mem_rollPre]
    exact (and_iff_left_of_imp (Zone.roll_mem _ T)).symm
 change Screens (b.glint _ _) _
 rw [eq]
 exact i.n.screens.rollPre e.screens k
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St Filter SQ Collision Ballet
namespace Cab
def Stadium (F:Cab z) (G:Gear z.rankR) (ε:(fixed Real)) (K:ℝ):Prop:=
 ∀ d q χ R,Entrance (ε:=ε) d q F R→
  ∃ T,Exit d q F G χ K R T
variable {ε:(fixed Real)} {F:Cab z} (G:Gear z.rankR) (d:Recipe) (q:Strip)
lemma quota_mono {k K} (i:k≤ K)
  (h:(F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) k):
  (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) K:=by
 have e:=mul_le_mul_of_nonneg_right i (q.premium_pos d).le
 exact ⟨fun j lo hi=>let ⟨R,g,c⟩:=h.gate j lo hi;⟨R,g,c.mono e⟩,
  fun j lo hi=>(h.ramp j lo hi).mono e,
  fun j s hi f=>(h.jitter j s hi f).mono e⟩
lemma dance_packs (F:Cab z) (p:Pace ε):
  (F.dance G d q ε).Packs (z.main.G.res gS.v):=
 F.showPlay_packs d q
  ⟨p.eps,ns_std _,Slot.good37 (Pace.site q p) (QS_strictMono.monotone (by decide:30000≤1000000))⟩
  ⟨p.eps,ns_std _,Slot.good37 (Pace.site q p) (QS_strictMono.monotone (by decide:30000≤1000000))⟩
lemma dance_floor (z:Archive) (p:Pace ε):
   Ballet.Floor z.torque.roof (z.main.X (q.slot ε)) ε:=by
 have a:=Pace.site q p
 have l:=z.main.live (Slot.later35 a.1 (QS_strictMono.monotone (by decide:30000≤200000000)))
 have r:deskScale≤ z.main.h:=QS_strictMono.monotone (by decide:30000≤400000000)
 have g:z.main.h≤ z.main.G:=z.main.gaps.2.2.2.2.2.le
 have x:=(Slot.mu35 a.1).mono r
 have y:=(Slot.miMu37 a).mono r
 have e:z.main.G.res (q.slot ε).mu⁻¹*z.main.G.res (q.slot ε).mu=1:=by
   rw [← Scale.res_mul (y.mono g) (x.mono g),inv_mul_cancel₀ (q.slot ε).mu_pos.ne',Scale.res_one]
 refine ⟨p.1,p.2.1.grow,p.2.2.mono r,(QS_strictMono (by decide:400000<1000000)).trans_le (gS_G z),?_,?_,?_⟩<;>
   rw [z.main.dim_X l]
 · refine lt_of_le_of_ne (B35.nonneg (x.mono g) (q.slot ε).mu_pos.le) fun u=>?_
   rw [← u,mul_zero] at e
   exact zero_ne_one e
 · exact (C38.changeG g).mpr (B35.resMod g x)
 · have m:=Grow.mul (show Grow (z.main.G.res z.main.h.v) (z.main.G.res (q.slot ε).mu⁻¹) 1 from
    (C38.changeG g).mpr (B35.resMod g y)) (Grow.refl (z.main.G.res (q.slot ε).mu))
   rwa [e,one_mul] at m
theorem Lit.stadium [Passage] [PassagePlus] (b:Ballet.Theorem)
  (r:F.Lit) (c:F.Choreography):
  ∀ᶠ ε in Slow,∃ K:ℝ,1≤ K∧ F.Stadium G ε K:=by
 have choreo:=c G
 filter_upwards [r.flight,choreo] with ε f h
 obtain ⟨k,pk,h⟩:=h
 obtain ⟨K,pK,t⟩:=b G.m (one_pos.trans_le G.hm) (max k wingK)
  (pk.trans (le_max_left ..))
 refine ⟨K+overhead z,by linarith [(over_bounds z).1],?_⟩
 intro d q χ R r₀
 have per:=t (F.dance G d q ε) (z.torque.body (q.slot ε) 0)
  (dance_floor q z f.pace) (dance_packs G d q F f.pace)
  (f.angle q d G (le_max_right ..)) (quota_mono G d q (le_max_left ..) (h d q))
 exact exists_exit f.pace d q F G χ K per R r₀
end Cab
end RankCircuits.Assembly
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Collision Prism
variable {ε:(fixed Real)} (d:Recipe) (q:Strip)
def Strut (ε):=Pace ε∧ (QS 1000).Mod ε⁻¹
namespace Strip
omit [PlaceAPI]
lemma strut_slow: ∀ᶠ ε in Slow,Strut ε:=by
 filter_upwards [slow_pace,slow_lt (QS 1000) (bot_le.trans_lt (QS_strictMono (by decide:0<1000)))] with ε p h
 exact ⟨p,Grow.base_of_le ((Grow.trans_much (Grow.base_of_le le_rfl) h).abs_lt.le)⟩
def grain:=d.η/ Real.sqrt q.s
lemma grain_pos:0< q.grain d:=div_pos d.jitter (Real.sqrt_pos.mpr q.s_pos)
lemma grain_waste:q.grain d≤ q.waste d:=by
 refine le_add_of_nonneg_of_le (div_nonneg q.blemish_pos.le q.vol_pos.le)
  (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
 exact (Real.le_sqrt d.jitter.le d.jitter.le).mpr (by nlinarith only [d.jitter,d.small])
lemma grain_kindling (r:Strut ε):Kindling (ε* std (q.grain d)):=by
 have l:0< std (q.grain d):=by rw [← std_zero];exact std_strictMono (q.grain_pos d)
 have m:(QS 1000).Mod (ε* std (q.grain d))⁻¹:=by
  rw [mul_inv,← std_inv]
  exact r.2.mul ((QS 1000).mod_std _)
 have h:=((Grow.change m (QS_cmp 1000).1).trans_much (Q_gap (by decide:1000<1600))).abs_lt
 rw [abs_of_pos (Q_pos _),abs_of_pos (inv_pos.mpr (mul_pos r.1.1 l))] at h
 exact ⟨(inv_le_comm₀ (Q_pos _) (mul_pos r.1.1 l)).mpr h.le,B35.mul1 r.1.2.1.grow (grow_std _)⟩
lemma grain_phase (p:Pace ε) (rk:d.rank= true) (i):
  |phase ((q.slot ε)).a (marker d q 0 ε i)| ≤ ε* std (q.grain d):=by
 have b:=marker_bound d q 0 p.1.le i
 have u: |(beat d 0:ℝ)| + d.η= d.η:=by simp [beat,rk]
 rw [u] at b
 rw [phase,slot_a,abs_div,abs_div,abs_of_pos (show 0< shearBase from (expU_large _).1)]
 rw [grain,std_div,← Cash.NSARules.real_sqrt]
 have h:0< std (Real.sqrt q.s):=std_strictMono (Real.sqrt_pos.mpr q.s_pos)
 rw [abs_of_pos h,mul_div_assoc']
 apply div_le_div_of_nonneg_right _ h.le
 rw [div_le_iff₀ (show 0< shearBase from (expU_large _).1),mul_right_comm ε]
 exact b.trans (mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg p.1.le (expU_large _).1.le)
  (std_strictMono.monotone d.casts)) (std_strictMono.monotone d.jitter.le))
end Strip
namespace Cab
variable (F:Cab z)
def brace (ε:(fixed Real)):=
 F.torch.girder (q.slot ε) (ε* std (q.grain d)) (F.word d q 0 ε)
lemma brace_freight (r:Strut ε) (rk:d.rank= true):
   z.main.Freight (q.slot ε) (F.brace d q ε).hom
    (std (coarseK z.E* q.grain d)* (((q.slot ε)).mu* ε)):=by
 have h:=q.grain_kindling d r
 apply (F.torch.girder_freight h
   (Slot.later35 (Pace.site q r.1).1 (QS_strictMono.monotone (by decide:30000≤1000000)))
   (θ:=ε* std (q.grain d)) (Grow.weaken h.2) ?_).relax
 · rw [std_mul,sq,← mul_assoc,mul_div_cancel_right₀ _ ((inv_pos.mpr (Q_pos _)).trans_le h.1).ne']
   apply AlmostLE.of_le <| le_of_eq _
   ring
 · intro i
   rw [word_eq,icomp_apply]
   exact q.grain_phase d r.1 rk _
section
omit [PlaceAPI]
lemma normalize_limit {G:Scale} {x:G.R} {a:ℝ} {k b:(fixed Real)}
  (hk:Grow (G.v) (k) (1)) (bp:0< b) (m:Grow (k) (b) (1)) (n:Grow (k) (1) (b))
  (h:AlmostLE (k) (x.val) (std a* b)):
  Capped (x/ G.res b) a:=by
 change AlmostLE (2) ((x/ G.res b).val) (std a)
 have d:Grow k b⁻¹ 1:=by
  simpa only [one_mul,mul_inv_cancel₀ bp.ne'] using n.mul (Grow.refl b⁻¹)
 have t:=h.mul_right_nonneg (inv_nonneg.mpr bp.le) d
 rw [mul_inv_cancel_right₀ bp.ne',← div_eq_mul_inv] at t
 have u:G.Mod (x.val/b):=by
  rw [div_eq_mul_inv]
  exact x.mod.mul (d.change hk)
 have e:=(Scale.res_approx u).symm.le
 rw [Scale.res_div x.mod (m.change hk) (fun l=>l (n.change hk)),Scale.res_val] at e
 exact AlmostLE.trans (fun w=>e (Grow.weaken w)) (fun w=>t (Grow.weaken w))
private lemma pole98 {G g:Scale} {x y:G.R} {a b:fixed ℝ} {l t:ℝ}
   (u:g≤G) (m:g.Mod a) (n:g.Mod b) (w:g.Mod (a*b)⁻¹) (p:0<a*b)
   (r:2*l≤t) (f:AlmostLE g.v x.val (std l*(a*b))) (h:AlmostLE g.v y.val (std l*(a*b))):
   Capped ((x+y)/G.res a/G.res b) t:=by
 rw [div_div,←Scale.res_mul (m.mono u) (n.mono u)]
 refine Capped.mono (a:=2*l) (normalize_limit (Scale.le_def.mp u) p (m.mul n) ?_ ?_) r
 · simpa only [inv_mul_cancel₀ p.ne',one_mul] using Grow.mul w (Grow.refl (a*b))
 rw [Scale.R.val_add,two_mul,std_add,add_mul]
 exact f.add h
end
set_option maxHeartbeats 500000 in
lemma brace_pole (r:Strut ε) (rk:d.rank= true):
   Capped ((((z.torque.body (q.slot ε) 0)).pole ((z.torque.body (q.slot ε) 0)) (F.brace d q ε).hom+
    ((z.torque.body (q.slot ε) 0)).pole ((z.torque.body (q.slot ε) 0)) (F.brace d q ε).symm.hom)/(z.main.G.res (Slot.mu (q.slot ε)))/(z.main.G.res ε))
    (2* coarseK z.E* q.waste d):=by
 have f:=F.brace_freight d q r rk
 have g:=Pace.site q r.1
 have du:deskScale≤ z.main.u:=QS_strictMono.monotone (by decide:30000≤200000000)
 have u:z.main.u≤ z.main.G:=(show z.main.u≤ z.main.h from
   QS_strictMono.monotone (by decide:200000000≤400000000)).trans z.main.gaps.2.2.2.2.2.le
 have m:=(Slot.mu35 g.1).mono du
 have n:z.main.u.Mod ε:=Grow.weaken r.1.2.1.grow
 have p:=mul_pos (q.slot ε).mu_pos r.1.1
 have w:z.main.u.Mod ((q.slot ε).mu*ε)⁻¹:=by
   rw [mul_inv]
   exact ((Slot.miMu37 g).mul r.1.2.2).mono du
 refine pole98 (l:=coarseK z.E*q.grain d) u m n w p ?_ ?_ ?_
 · rw [←mul_assoc]
   exact mul_le_mul_of_nonneg_left (q.grain_waste d) (mul_nonneg zero_le_two (coarseK_pos z.E).le)
 · exact (f.sq z.torque z.main.u.mod_zero z.torque.ready_coat).pole
 exact ((Station.Freight.inverse (a:=F.brace d q ε) f).sq z.torque z.main.u.mod_zero z.torque.ready_coat).pole
end Cab
end RankCircuits.Assembly
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Chart
variable {c d:E.Chart} {v:E.Mode} {u w z:ℝ} {A:Type}
lemma Sound.lead (g:c.Sound) (w z):Scoped c (c.lead w z):=by
 refine Scoped.sum_iff.mpr ?_
 rintro (r|a) m
 · exact Scoped.exact_iff.mpr (.root m)
 · exact Scoped.exact_iff.mpr ((g _ m).2.res m)
lemma union_inc [DecidableEq E.Spot] (g:Disjoint c d)
  (l:c.Sound) (r:d.Sound) (v:E.Mode) (w z)
  {X Y:Test (E.port v) E.Ω} (h:Scoped c X) (j:Scoped d Y):
  inc (c∪ d) v w z (X+ Y)= c.inc v w z X+ d.inc v w z Y:=by
 unfold inc lead tax
 rw [Finset.sum_union g,Finset.sum_union g,map_add,add_add_add_comm,
  ← lead,← lead,
  union_q g _ _ ((Scoped.widen_iff.mpr (l.lead w z)).add h)
    ((Scoped.widen_iff.mpr (r.lead w z)).add j),add_sub_add_comm]
lemma part {p} (m:p∈ c) (w z):p.lead w z≤ c.lead w z:=
 Test.le_sum m
def Gift (c:E.Chart) (v:E.Mode) (u:ℝ) (B X:Test (E.port v) E.Ω):=
 ∀ T,B≤ T→ c.q v u (T+ X)≤ c.q v u T
namespace Gift
variable {B X Y:Test (E.port v) E.Ω}
lemma le (h:X≤ B):c.Gift v u B X:=
 fun _ t=>c.mono _ _ (Test.add_le.mpr ⟨le_rfl,h.trans t⟩)
lemma up (h:c.Gift v u B X) (l:B≤ Y):c.Gift v u Y X:=
 fun _ t=>h _ (l.trans t)
lemma down (h:c.Gift v u B X) (l:Y≤ X):c.Gift v u B Y:=
 fun _ t=>(c.mono _ _ (add_le_add le_rfl l)).trans (h _ t)
lemma bind (h:c.Gift v u B X) (j:c.Gift v u (B+X) Y):c.Gift v u B Y:=
 fun _ t=>(c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans
  ((j _ (add_le_add t le_rfl)).trans (h _ t))
lemma add (h:c.Gift v u B X) (j:c.Gift v u B Y):c.Gift v u B (X+Y):=by
 intro T t
 rw [← add_assoc]
 exact (j _ (t.trans Test.fst_le)).trans (h _ t)
lemma sum {ι:Type*} {s:Finset ι} {X:ι→ Test (E.port v) E.Ω}
  (h: ∀ i∈ s,c.Gift v u B (X i)):
  c.Gift v u B (∑ i∈ s,X i):=
 Finset.sum_induction _ _ (fun _ _=>add) (le Test.nonneg) h
lemma uses {f:E.Ω→ A} {b} (h:Uses d f)
  (k: ∀ p∈ d,c.Gift v u B (.exact b p.sym)):
  c.Gift v u B (.exact b f):=
 (sum k).down (Test.exact_le.mpr fun _ _ j=>h fun _ m=>j.eq (Test.le_sum (T:=fun p=>Test.exact b p.sym) m))
lemma pad (g:c.Sound) {a} (m:Spot.key a∈ c) {b}
  (arg:c.Gift v u B (.exact b a.arg))
  (res:c.Gift v u B (.exact b a.res)):c.Gift v u B (.exact b a.pad):=by
 intro T t
 have h:c.q v u (T+ .exact b a.arg+ .exact b a.res+ .exact b a.pad)≤
   c.q v u (T+ .exact b a.arg+ .exact b a.res):=by
  unfold q
  simp only [Test.add_dil,Test.exact_dil,Test.add_pull,Test.exact_pull]
  exact div_le_div_of_nonneg_right
   ((g _ m).1.recover c (g _ m).2 m v _ _ _) E.Z_pos.le
 exact (c.mono _ _ (add_le_add (Test.fst_le.trans Test.fst_le) le_rfl)).trans
  (h.trans ((res _ (t.trans Test.fst_le)).trans (arg _ t)))
lemma floorSpot (g:c.Sound) (gd:d.Sound) (sub:d⊆ c) (hz: -w≤ z)
  (v:E.Mode) (u) (p) (m:p∈ d):
  c.Gift v u (widen (d.lead w z)) (.exact (-w) p.sym):=by
 induction p using (measure (Spot.level (E:=E))).wf.induction with
 | h p ih=>
  cases p with
  | root r=>exact le (Test.widen_mono (part m w z))
  | key a=>
   change Gift _ _ _ _ (.exact _ a.pad)
   apply pad g (sub m) _ (le ((Test.exact_mono hz).trans (Test.widen_mono (part m w z))))
   let d' :=d.filter fun p=>p.level≤ a.n
   have arg:Uses d' a.arg:=
    (gd _ m).2.level fun _ t l=>Finset.mem_filter.mpr ⟨t,l⟩
   refine uses arg fun p m'=> ?_
   obtain ⟨t,l⟩:=Finset.mem_filter.mp m'
   exact ih p (Nat.lt_succ_of_le l) t
end Gift
section
variable [DecidableEq E.Spot]
lemma insert_q_lead {p} (m:p∉ c)
  (g:c.Sound) (g' :Sound (insert p c))
  (hw:0< w) (hz: -w≤ z) (v:E.Mode)
  {T:Test (E.port v) E.Ω} (h:Scoped c T)
  (l:widen (c.lead w z)≤ T):
  q (insert p c) v (-(2*w)) (T+ widen (p.lead w z))=
    c.q v (-(2*w)) T+ p.tax w z:=by
 have lo: -(2*w)< -w:=by linarith only [hw]
 have j:=insert_q v m h lo.le
 cases p with
 | root r=>
  rw [show-w- -(2*w)= w by ring] at j
  exact j
 | key a=>
  let d:E.Chart:=insert (.key a) c
  have m' :Spot.key a∈ d:=Finset.mem_insert_self ..
  have sub:c⊆ d:=Finset.subset_insert ..
  simp only [Spot.lead,Spot.tax,← q_sub v (-(2*w)) sub h]
  change d.q v (-(2*w)) (T+ .exact z a.res)= d.q v (-(2*w)) T+ (z+ 2*w)*a.e
  rw [← sub_neg_eq_add z]
  obtain ⟨leg,arg⟩:=g' a m'
  have cap:d.e a.res≤ a.e:=
    mul_le_mul_of_nonneg_right (leg.capacity d arg m') (div_pos E.D_pos E.Z_pos).le
  apply d.saturated _ _ _ _ lo hz cap
  have u:Uses c a.arg:=by
    refine arg.level fun p mp lp=> ?_
    rcases Finset.mem_insert.mp mp with rfl | t
    · exact False.elim ((Nat.not_succ_le_self _) lp)
    · exact t
  have free:d.Gift v (-(2*w)) (T+ .exact (-w) a.res) (.exact (-w) a.pad):=
    Gift.pad g' m'
      ((Gift.uses u (Gift.floorSpot g' g sub hz v _)).up (l.trans Test.fst_le))
      (Gift.le Test.snd_le)
  rw [q_sub _ _ sub h]
  exact j.symm.le.trans ((d.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (free _ le_rfl))
lemma insert_inc {p} (m:p∉ c)
  (g:c.Sound) (g' :Sound (insert p c))
  (hw:0< w) (hz: -w≤ z) (v:E.Mode)
  {T:Test (E.port v) E.Ω} (h:Scoped c T):
  inc (insert p c) v w z T= c.inc v w z T:=by
 unfold inc
 rw [show lead (insert p c) w z= p.lead w z+ c.lead w z from Finset.sum_insert m,
  map_add,add_assoc,add_comm,insert_q_lead m g g' hw hz v
    ((Scoped.widen_iff.mpr (g.lead w z)).add h) Test.fst_le,
  tax,Finset.sum_insert m,tax]
 ring
end
lemma inc_sub (sub:c⊆ d) (g:c.Sound) (k:d.Sound)
  (hw:0< w) (hz: -w≤ z) (v:E.Mode)
  {T:Test (E.port v) E.Ω} (h:Scoped c T):
  d.inc v w z T= c.inc v w z T:=by
 classical
 induction c using (measure (fun c:E.Chart=>d.card- c.card)).wf.induction with
 | h c ih=>
  by_cases l:d⊆ c
  · rw [Finset.Subset.antisymm sub l]
  obtain ⟨p,m,min⟩:=(d \ c).exists_min_image Spot.level (Finset.sdiff_nonempty.mpr l)
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp m
  have s:c⊆ insert p c:=Finset.subset_insert ..
  have t:=Finset.insert_subset m sub
  have ok:Sound (insert p c):=by
    intro a ma
    rcases Finset.mem_insert.mp ma with e | b
    · obtain rfl:=e.symm
      refine ⟨(k _ m).1,(k _ m).2.level fun q mq lq=>s ?_⟩
      by_contra n
      exact (Nat.not_succ_le_self _) ((min q (Finset.mem_sdiff.mpr ⟨mq,n⟩)).trans lq)
    · exact ⟨(g _ b).1,(g _ b).2.mono s⟩
  refine (ih _ ?_ t ok (h.mono s)).trans (insert_inc n g ok hw hz v h)
  have:=Finset.card_le_card t
  show d.card- _< d.card- _
  rw [Finset.card_insert_of_notMem n] at this ⊢
  omega
end Chart
end Env
end EllipticRank.LEX
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open NSA.ShelfModel NSA.Transfer
variable {r:Reel} (q:Cold r.C) {a:r.K.Wire}
def Cold.stamp (n:ℕ):=q.A* (n:(fixed Real))
theorem Cold.future {I:NSA.Obj} (f:I→ r.C.Zone a) (hf:Legal f:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
  ∀ᶠ n in Filter.atTop,∀ i,Quick (r:=r) q.toCompiler (q.stamp n) (f i):=by
 suffices h: ∃ n,∀ i,Quick (r:=r) q.toCompiler (q.stamp n) (f i) by
  obtain ⟨n,k⟩:=h
  refine Filter.eventually_atTop.mpr ⟨n,fun m hm i=>q.mono (k i) (fun _=> ?_)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) q.pos.le
 by_contra! bad
 choose v hv using bad
 obtain ⟨g,hg⟩:=extend_seq v
 obtain ⟨P,r',u,e⟩:=Testable.exists_retract (A:=HFin horizonN)
 have hv98:Legal (@hval horizonN):=by
  refine legal_fun fun _ _ i=>?_
  unfold hval
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push
  · exact (legal_all _).plot
  · exact i
 obtain ⟨n,w⟩:=q.supply (Z:=fun p=>f (g (hval (r' p)))) (legal_fun fun I _ _=>legal_auto a I)
  (legal_fun fun _ _ i=>hf.map ((legal_ieval_const g).map (hv98.map ((legal_ieval_const r').map i))))
 -- Adapted from idx_std in ClosureErVerbatimHxArchiveW28P757Part1Reserve V002
 obtain ⟨j,hj⟩:∃j:HFin horizonN,hval j=std n:=by
  obtain ⟨b,d,hd⟩:=exists_rep_hy horizonN
  obtain ⟨s,_,hr⟩:=reindex_of_eventually ((plt (rep_std b n) hd).mp (horizonN_gt n))
  obtain ⟨i,hi⟩:=(rep_hfin (hd.reidx s)).exists_represented (fun k=>⟨n,hr k⟩)
  exact ⟨i,(rep_hval (hd.reidx s) hi).unique (rep_std s.stage n)⟩
 apply hv n
 rw [← hg,← hj,← e j]
 exact w.pull (fun _=>u j)
namespace Cold
theorem single (U:r.C.Zone a):
  ∀ᶠ n in Filter.atTop,Quick (r:=r) q.toCompiler (q.stamp n) U:=
 (q.future (fun _:Probe.solo=>U)).mono fun _ h=>h (std PUnit.unit)
theorem future2 {I J:NSA.Obj.{0}}
  (f:I→ J→ r.C.Zone a) (hf:Legal f:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
  ∀ᶠ n in Filter.atTop,∀ i j,Quick (r:=r) q.toCompiler (q.stamp n) (f i j):=
 (q.future (fun x:(NSA.ProdObj (I) (J))=>
  f (ifst x) (isnd x)) (legal_fun fun _ _ i=>(hf.map (legal_ifst.map i)).app (legal_isnd.map i))).mono fun _ h i j=>
   by simpa using h (ipair i j)
theorem future3 {I J K:NSA.Obj.{0}}
  (f:I→ J→ K→ r.C.Zone a) (hf:Legal f:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
  ∀ᶠ n in Filter.atTop,∀ i j k,Quick (r:=r) q.toCompiler (q.stamp n) (f i j k):=
 (q.future (fun x:(NSA.ProdObj (I) ((NSA.ProdObj (J) (K))))=>
  f (ifst x) (ifst (isnd x)) (isnd (isnd x))) (legal_fun fun _ _ i=>((hf.map (legal_ifst.map i)).app (legal_ifst.map (legal_isnd.map i))).app (legal_isnd.map (legal_isnd.map i)))).mono fun _ h i j k=>
   by simpa using h (ipair i (ipair j k))
theorem future4 {I J K L:NSA.Obj.{0}}
  (f:I→ J→ K→ L→ r.C.Zone a) (hf:Legal f:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
  ∀ᶠ n in Filter.atTop,∀ i j k l,Quick (r:=r) q.toCompiler (q.stamp n) (f i j k l):=
 (q.future (fun x:(NSA.ProdObj (I) ((NSA.ProdObj (J) ((NSA.ProdObj (K) (L))))))=>
  f (ifst x) (ifst (isnd x)) (ifst (isnd (isnd x))) (isnd (isnd (isnd x)))) (legal_fun fun _ _ i=>(((hf.map (legal_ifst.map i)).app (legal_ifst.map (legal_isnd.map i))).app (legal_ifst.map (legal_isnd.map (legal_isnd.map i)))).app (legal_isnd.map (legal_isnd.map (legal_isnd.map i))))).mono fun _ h i j k l=>
   by simpa using h (ipair i (ipair j (ipair k l)))
end Cold
open Obj Cable
namespace Booth
variable (b:Booth) {w:b.W} {U:b.Q.C.Zone (core w)}
structure Fresh (b:Booth) {w:b.W} (U:b.Q.C.Zone (core w)):Prop where
 has:(b.room w).Has U
 quick:Quick (r:=b.reel) b.pair.cold.toCompiler b.s.start U
theorem fresh_cheap (k:b.Fresh U):b.s.spool.Cheap (b.white U):=by
 constructor
 · intro _ i j _
   exact le_rfl
 · intro _ _ _ j _
   simp only [b.frame_white k.has]
   refine k.quick.fast.relax (fun i=> ?_)
   change b.s.start≤ b.s.budget (j i)
   unfold Shoot.budget
   linarith [(Shoot.bounds (j i)).1]
def ice (U:b.Q.C.Zone (core w)) (k:b.Fresh U):b.C.Zone w:=
 b.s.spool.project b.t (b.white U) (b.fresh_cheap k).dubs
theorem hit_ice (k:b.Fresh U):b.pale.Hit U (b.ice U k):=
 ⟨k.has,b.s.spool.screens ..⟩
theorem legal_ice:Legal (@ice b):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ j _ v=>plot_fun fun _ k t _=>?_
 have w:=(a.reindex j).reindex k
 have h:=(b.legal_white.map w).app (v.reindex k)
 exact (((b.s.spool.legal_project (t:=b.t)).map w).app h).app
  (plot_proof (fun i=>(b.fresh_cheap (t i)).dubs))
theorem beat (k:b.Fresh U) {u:b.C.Zone w} (e:b.pale.Hit U u):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.L.v) ((b.gauge.ht u).val) ((b.Q.ht U/ b.s.unit).val)):=by
 have h:=b.ht_vs _ (b.fresh_cheap k) e.screens
 rw [total_sum] at h
 simp only [b.frame_white k.has] at h
 rw [b.s.sum_const] at h
 rw [← mul_div_mul_left _ _ b.s.count_pos.ne']
 exact h
theorem beat_zero (k:b.Fresh U) {u:b.C.Zone w} (e:b.pale.Hit U u) (h:b.Q.ht U= 0):
  b.gauge.ht u= 0:=by
 have w:=b.beat k e
 rw [h,zero_div] at w
 refine le_antisymm (Scale.R.le_iff.mpr ?_) (b.gauge.ht_nonneg u)
 rw [Scale.R.val_zero] at w ⊢
 exact w
end Booth
end EllipticRank.Low
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
variable {p:b.P} {X:Band b.Q.H (core a)} {Y:Band b.Q.H (core c)}
 {x:Band b.H a} {y:Band b.H c}
variable (i:(b.ruby p).Lit X x) (j:(b.ruby p).Lit Y y)
private theorem via_graph {G:Scale} {K:Sig G} {C:HX G K} {X:C.Obj}
  (F:(HX.Hom (X) (X))) (U:X.Sub):
  F.image U≤ U↔
   (F.graph.zone⊓ U.zone.prod X.num).image (Knobs.snd ..)≤ U.zone:=by
 have eq:F.image U= (Hom.snd X X).image (F.graph⊓ U.prod ⊤):=by
  apply Sub.ext;intro x
  rw [Hom.mem_image,Hom.mem_image,El.exists_pair]
  simp [Hom.mem_graph,Hom.snd_apply,Sub.mem_prod,Sub.mem_inf,Sub.mem_top]
  all_goals aesop
 rw [eq,← Sub.zone_le]
 change ((Descends.snd X X).hom.image _).zone≤ U.zone↔ _
 rw [Descends.zone_image,sup_le_iff,and_iff_left U.lo]
 rfl
open Classical
theorem stable {F:(HX.Hom (X.obj) (X.obj))} {f:(HX.Hom (x.obj) (x.obj))} (e:i.gate.Maps i.gate F f)
   (h: ∀ U,F.image U≤ U) (w:x.obj.Sub):f.image w≤ w:=by
 have g:=e.graph
 rw [i.gate_prod] at g
 replace g:=(i.prod i).test.mp g
 have bottom:Screens (b.glint p X.d) x.d:=i.d.screens
 have top:Screens (b.glint p X.n) x.n:=i.n.screens
 obtain ⟨W,r,k⟩:=bottom.between top
   (fun j=>by
    rw [b.frame_glint i.d.has,b.frame_glint i.n.has]
    split;exact X.le;exact le_rfl) w.lo w.hi
 rw [via_graph]
 have gh:Screens (b.glint (a:=Knobs.prod a a) p F.graph.zone) f.graph.zone:=g.screens
 apply ((gh.inf (r.prod top)).image (Knobs.snd a a)).le r
 intro j
 rw [Film.frame_image,sup_le_iff,and_iff_left (W.lo j),
   Film.frame_inf,Film.frame_prod,b.frame_glint g.has,b.frame_glint i.n.has]
 split
 · have s:=k j
   rw [b.frame_glint i.d.has,b.frame_glint i.n.has,ite_eq_left ‹_›,ite_eq_left ‹_›] at s
   exact (via_graph F ⟨_,s.1,s.2⟩).mp (h _)
 · apply le_trans _ (W.lo j)
   exact (Zone.image_mono _ inf_le_left).trans (b.descLane (Knobs.snd a a) _).den_image
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Collision Prism
variable {ε:(fixed Real)} (d:Recipe) (q:Strip)
namespace Cab
variable (F:Cab z) (r:Strut ε)
include r
lemma brace_comm:
  Commute (F.glide (q.slot ε) ε) ((F.ghost d q ε none))∧ Commute (F.glide (q.slot ε) ε) ((F.brace d q ε)):=by
 have hs:z.main.Live (q.slot ε):=z.main.live (Slot.later35 (Pace.site q r.1).1 (QS_strictMono.monotone (by decide:30000≤200000000)))
 have t:=F.torch.trio hs
 have h:=q.grain_kindling d r
 have k:=F.word_load d q 0 ε r.1.eps
 have f:Pas.hpFree F.air.home (F.word d q 0 ε):=by
  rw [word_eq]
  exact (F.air.orth_mix_wing _ _).symm.get.map _
 have b:Pas.Ready F.air.home (Pas.tickMany (iconst _ ε)):=
  .tick Pas.vol_volLong (.const ..) (fun _=>by rw [iconst_apply]; exact Grow.weaken r.1.2.1.grow)
 exact ⟨t.mast.move_fire t.gun_mast b k f,(F.torch.tuned_girder hs h).move_fire
  (F.torch.girder_gun hs h).symm b k f⟩
omit r
def cushionVal (z:Archive) (p:Param):=
 std (coarseK z.E)* (HParam.dome z.E (std p)).swap.charge
def cushion (G:Gear z.rankR):=
 max 1 (max (sts (cushionVal z (G.east 0))+ 1) (sts (cushionVal z (Param.y 0))+ 1))
omit [PlaceAPI] in
lemma one_cushion (G:Gear z.rankR):1≤ cushion G:=le_max_left ..
omit [PlaceAPI] in
lemma cushion_bound (p:Param) (K) (h:sts (cushionVal z p)+ 1≤ K):
  Grow (2) (cushionVal z p) (1)∧ cushionVal z p≤ std K:=by
 have i:=charge_rate (HParam.ns_dome z.E (ns_std p)).pan_swap
 have m:Grow 2 (cushionVal z p) 1:=B35.mul1 (grow_std (coarseK z.E)) i.1
 have a:=std_strictMono.monotone h
 rw [std_add,std_one] at a
 have l:=Much.abs_lt (has_sts m)
 change |cushionVal z p-std (sts (cushionVal z p))| < |(1:fixed ℝ)| at l
 rw [abs_one] at l
 exact ⟨m,(sub_le_iff_le_add'.mp ((le_abs_self _).trans l.le)).trans a⟩
include r
lemma brace_distance (p:Param) (K) (h:sts (cushionVal z p)+ 1≤ K):
   Capped ((((F.brace d q ε))• F.lamp (q.slot ε) (std p)).nd₁ (((F.ghost d q ε none))• F.lamp (q.slot ε) (std p))/(z.main.G.res ε))
    (K*d.η/ Real.sqrt q.s):=by
 have i:=cushion_bound p K h
 let δ:=ε* std (q.grain d)
 have j:Kindling δ:=q.grain_kindling d r
 have hq:z.main.G.Mod (Q 1000000):=Grow.change (QS_cmp _).2 (Scale.le_def.mp (gS_G z))
 have g:deskScale≤ gS:=QS_strictMono.monotone (by decide:30000≤1000000)
 have m:z.main.G.Mod (cushionVal z p* δ):=Grow.weaken (B35.mul1 i.1 j.2)
 rw [Flag.nd₁_comm,mul_div_assoc,← Strip.grain]
 refine normalize_limit hq r.1.1 (Grow.weaken r.1.2.1.grow) ?_ ?_
 · have w:=Grow.change (r.1.2.2.mono g) (QS_cmp _).1
   simpa only [inv_mul_cancel₀ r.1.1.ne',one_mul] using w.mul (Grow.refl ε)
 rw [std_mul,mul_right_comm,mul_assoc]
 let x:=(((F.ghost d q ε none))• F.lamp (q.slot ε) (std p)).nd₁ (((F.brace d q ε))• F.lamp (q.slot ε) (std p))
 have k:AlmostLE (z.main.G.res (Q 1000000)) (x) (z.main.G.res (cushionVal z p* δ)):=
   F.girder_nd₁ (Slot.good37 (Pace.site q r.1) g) j (ns_std p) (F.word_load d q 0 ε r.1.eps)
 refine AlmostLE.trans (((Foam.Matches.of_val _ x).iff_ale (Foam.Matches.of_res _ _ m)
   (Foam.Matches.of_res _ _ hq)).mp k) (.of_le (mul_le_mul_of_nonneg_right i.2 ?_))
 exact (inv_pos.mpr (Q_pos _)).le.trans j.1
omit r [PlaceAPI] in
private lemma slide_off {H:Scale} {κC:HX.Sig H} {C:HX H κC} {W:C.Obj}
  (u v:W.Aut) (A B:W.Flag) {w:H.R} (p:0< w) (n:Much (2) (A.nd B) (w)):
  AlmostLE (2) ((u.move A).nd₁ (v.move A)/w) ((u.move B).nd₁ (v.move B)/w):=by
 have t:=div_le_div_of_nonneg_right
  (((u.move A).nd₁_triangle (u.move B) (v.move A)).trans
   (add_le_add le_rfl ((u.move B).nd₁_triangle (v.move B) (v.move A)))) p.le
 rw [u.nd₁_move,v.nd₁_move,B.nd₁_comm A,add_div,add_div] at t
 have a:Much 2 (A.nd₁ B) w:=Grow.trans_much (Grow.of_abs_le (by
  rw [abs_of_nonneg (A.nd₁_nonneg B)]; exact (A.nd₁_le_nd B).trans (le_abs_self _))) n
 have b:AlmostEq 2 (A.nd₁ B/w) 0:=by
  unfold AlmostEq
  rw [sub_zero]
  intro h
  apply a
  simpa only [one_mul,div_mul_cancel₀ _ p.ne'] using h.mul (Grow.refl w)
 have j:=b.le.add ((AlmostLE.refl ((u.move B).nd₁ (v.move B)/w)).add b.le)
 rw [add_zero,zero_add] at j
 exact (AlmostLE.of_le t).trans j
variable (G:Gear z.rankR)
lemma brace_y:
   Capped ((((F.brace d q ε)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0)))).nd₁ (((F.ghost d q ε none)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0))))/(z.main.G.res ε)) (cushion G* d.η/ Real.sqrt q.s):=by
 apply (brace_distance d q F r (Param.y 0) (cushion G)
   ((le_max_right ..).trans (le_max_right ..))).down
 have m:z.main.G.Mod ε:=Grow.weaken r.1.2.1.grow
 have u:Grow gS.v 1 ε:=by
   simpa only [inv_mul_cancel₀ r.1.1.ne',one_mul] using Grow.mul r.1.eps.2.2 (Grow.refl ε)
 have v:¬z.main.G.Tiny ε:=fun h=>h (u.change (Scale.le_def.mp (gS_G z)))
 refine slide_off _ _ _ _ ((B35.nonneg m r.1.1.le).lt_of_ne ?_) ?_
 · intro h
   rw [← z.main.G.res_zero] at h
   have e:=(Scale.res_eq_iff z.main.G.mod_zero m).mp h
   apply v
   have k:=e.symm
   unfold AlmostEq at k
   rwa [sub_zero] at k
 refine ((Foam.Matches.of_val _ _).iff_much (Foam.Matches.of_res _ _ m)
   (Foam.Matches.ofNat _ 2) v).mpr ?_
 have l:=F.land_lamp (Slot.good37 (Pace.site q r.1)
   (QS_strictMono.monotone (by decide:30000≤1000000))) (Param.y 0)
 exact fun h=>l (u.trans (Grow.weaken h))
lemma brace_s:
  Capped ((((F.brace d q ε)).move ((F.move (q.slot ε) ε (std (G.east 0))))).nd₁ (((F.ghost d q ε none)).move ((F.move (q.slot ε) ε (std (G.east 0)))))/(z.main.G.res ε)) (cushion G* d.η/ Real.sqrt q.s):=by
 have c:=brace_comm d q F r
 change Capped ((((F.brace d q ε))• ((F.move (q.slot ε) ε (std (G.east 0))))).nd₁ (((F.ghost d q ε none))• ((F.move (q.slot ε) ε (std (G.east 0)))))/_) _
 rw [move,← mul_smul,←c.2.eq]
 rw [← mul_smul ((F.ghost d q ε none)) _ _,←c.1.eq,mul_smul,mul_smul]
 change Capped (((F.glide (q.slot ε) ε).move _).nd₁ ((F.glide (q.slot ε) ε).move _)/_) _
 rw [Iso.nd₁_move]
 exact brace_distance d q F r _ _ ((le_max_left ..).trans (le_max_right ..))
end Cab
end RankCircuits.Assembly
end OAI.NumberTheory
end
end
